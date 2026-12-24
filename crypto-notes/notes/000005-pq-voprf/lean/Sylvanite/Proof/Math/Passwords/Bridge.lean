import Sylvanite.Proof.Math.Passwords.BridgeDefs
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Oracle.Sim
/-! A linear game is its environment in the real world of Spec/Uc; the ideal world is `hybrid`. -/
open ENNReal
namespace Sylvanite

/-- Two programs with the same calls and related results. -/
inductive Bis {Q : Type} {R : Q → Type} {α β : Type} (Φ : α → β → Prop) : Comp Q R α → Comp Q R β → Prop
  | pure {a b} : Φ a b → Bis Φ (.pure a) (.pure b)
  | query (q : Q) {k : R q → Comp Q R α} {k' : R q → Comp Q R β} : (∀ r, Bis Φ (k r) (k' r)) → Bis Φ (.query q k) (.query q k')
  | sample {γ : Type} (p : PMF γ) {k : γ → Comp Q R α} {k' : γ → Comp Q R β} : (∀ r, Bis Φ (k r) (k' r)) → Bis Φ (.sample p k) (.sample p k')

namespace Bis
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β γ δ σ τ : Type} {Φ : α → β → Prop}

theorem bind {Ψ : γ → δ → Prop} {c : Comp Q R α} {c' : Comp Q R β} {f f'} (h : Bis Φ c c')
    (hf : ∀ a b, Φ a b → Bis Ψ (f a) (f' b)) : Bis Ψ (c >>= f) (c' >>= f') := by
  induction h with
  | pure h => exact hf _ _ h
  | query q _ ih => exact .query q ih
  | sample p _ ih => exact .sample p ih

theorem refl (c : Comp Q R α) : Bis Eq c c := by
  induction c with
  | pure a => exact .pure rfl
  | query q k ih => exact .query q ih
  | sample p k ih => exact .sample p ih

theorem mono {Ψ : α → β → Prop} {c : Comp Q R α} {c' : Comp Q R β} (h : Bis Φ c c')
    (hΦ : ∀ a b, Φ a b → Ψ a b) : Bis Ψ c c' := by
  simpa using h.bind (Ψ := Ψ) (f := Comp.pure) (f' := Comp.pure) fun a b e => .pure (hΦ a b e)

theorem map {Ψ : γ → δ → Prop} {c : Comp Q R α} {c' : Comp Q R β} {f f'} (h : Bis Φ c c')
    (hf : ∀ a b, Φ a b → Ψ (f a) (f' b)) : Bis Ψ (f <$> c) (f' <$> c') :=
  h.bind fun a b e => .pure (hf a b e)

/-- One program, two ways of using its result. -/
theorem both {Ψ : γ → δ → Prop} (c : Comp Q R α) {f : α → γ} {f' : α → δ} (hf : ∀ a, Ψ (f a) (f' a)) :
    Bis Ψ (f <$> c) (f' <$> c) := (refl c).map fun a _ e => e ▸ hf a

theorem eq {c c' : Comp Q R α} (h : Bis Eq c c') : c = c' := by
  induction h with
  | pure h => rw [h]
  | query q _ ih => rw [funext ih]
  | sample p _ ih => rw [funext ih]

theorem subst {c : Comp Q R α} {c' : Comp Q R β} (h : Bis Φ c c') (g : ∀ q, Comp Q' R' (R q)) :
    Bis Φ (c.subst g) (c'.subst g) := by
  induction h with
  | pure h => exact .pure h
  | query q _ ih => exact (refl (g q)).bind fun a _ e => e ▸ ih a
  | sample p _ ih => exact .sample p ih

theorem sim {h : ∀ q, σ → Comp Q' R' (R q × σ)} {h' : ∀ q, τ → Comp Q' R' (R q × τ)} (I : σ → τ → Prop)
    (step : ∀ q s t, I s t → Bis (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (h q s) (h' q t))
    (c : Comp Q R α) {s t} (hs : I s t) : Bis (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (c.sim h s) (c.sim h' t) := by
  induction c generalizing s t with
  | pure a => exact .pure ⟨rfl, hs⟩
  | query q k ih => exact (step q s t hs).bind fun a b e => by rw [e.1]; exact ih _ e.2
  | sample p k ih => exact .sample p fun r => ih r hs
end Bis

namespace Pw
open Final Final.Model
variable {Leak G α β : Type} {RG : G → Type} (hard : Stretch → Bytes → Bytes → Bytes) {M : Model Bytes H}
  (S : Scheme Bytes H Leak)

/-- The table describes the real parties' state. -/
structure Fits (T : Tab S.CK S.St S.SK) (l : List Leak) (c : Cnt Leak) (u : S.Servers × S.Clients) : Prop where
  leaks : c.leaks = l
  sks : u.1.keys.map (Option.map Prod.fst) = T.sks
  ks : u.2.keys = T.ks
  nk : c.nk = T.sks.length
  nl : c.nl = T.ks.length
  ns : c.ns = T.sts.length
  len : u.2.sessions.length = T.sts.length
  sts : ∀ st j, T.IsSt st j → ∃ a, u.2.sessions[j]? = some (some (a, st))

theorem Lin.sound {Φ : α → β → Tab S.CK S.St S.SK → Prop} {T c c'} (h : Lin Φ T c c') :
    ∀ l n u, Fits S T l n u →
      Bis (fun o o' => ∃ T', Φ o.1 o'.1.1 T' ∧ Fits S T' o.2 o'.1.2 o'.2)
        (hon (M := M) (c.sim (world S hard) l)) (serve (Uc.parties S ⊤) (c'.sim (lower hard) n) u) := by
  induction h with
  | pure h => intro l n u f; exact .pure ⟨_, h, f⟩
  | sample p _ ih => intro l n u f; exact .sample p fun r => ih r l n u f
  | block s _ ih =>
    intro l n u f
    simp only [Comp.sim_query, world, lower, ucall, hon_bind, serve_bind, serve_map, serve_call, Uc.parties,
      hon_map, map_bind, bind_map_left]
    exact (Bis.refl _).bind fun a _ e => e ▸ ih a l n u f
  | rand k _ ih =>
    intro l n u f
    simp only [Comp.sim_query, world, lower, hon_bind, serve_bind, serve_map, serve_coin, hon_coin,
      hon_map, bind_map_left]
    exact (Bis.refl _).bind fun a _ e => e ▸ ih a l n u f
  | hard k s y _ ih => intro l n u f; exact ih _ l n u f
  | gen _ ih =>
    intro l n u f
    simp only [Comp.sim_query, world, scheme, lower, ucall, hon_bind, serve_bind, serve_map, serve_call, Uc.parties,
      hon_map, bind_map_left, Scheme.servers, Scheme.newSeed, bind_assoc, hon_coin, Comp.pure_def, hon_pure,
      Comp.pure_bind', map_bind]
    refine (Bis.refl _).bind fun a _ e => e ▸ (Bis.refl _).bind fun b _ e => e ▸ ?_
    have := ih (b.2.map fun k => (k.1, k.2, S.ref k.1)) (b.1 :: l) ⟨n.nk + 1, n.nl, n.ns, b.1 :: n.leaks⟩
      ({ u.1 with keys := u.1.keys ++ [b.2] }, u.2)
      ⟨by simp [f.leaks], by simp [Tab.addSK, f.sks, Function.comp_def], f.ks, by simp [Tab.addSK, f.nk], f.nl, f.ns, f.len, f.sts⟩
    convert this using 3
    · simp [f.nk, Function.comp_def]
    · rfl
  | @corrupt T sk j k k' hj _ ih =>
    intro l n u f
    obtain ⟨pk, e⟩ : ∃ pk, u.1.keys[j]? = some (some (sk, pk)) := by
      have := hj; rw [Tab.IsSK, ← f.sks] at this
      simpa [Option.map_eq_some_iff] using this
    simp only [Comp.sim_query, world, scheme, lower, ucall, serve_bind, serve_map, serve_call, Uc.parties,
      Scheme.servers, Scheme.onKey, e, Comp.pure_def, Comp.pure_bind', map_pure, hon_map, hon_pure]
    exact ih _ l n u f
  | @evaluate T sk j t req k k' hj _ ih =>
    intro l n u f
    obtain ⟨pk, e⟩ : ∃ pk, u.1.keys[j]? = some (some (sk, pk)) := by
      have := hj; rw [Tab.IsSK, ← f.sks] at this
      simpa [Option.map_eq_some_iff] using this
    simp only [Comp.sim_query, world, scheme, lower, ucall, serve_bind, serve_map, serve_call, Uc.parties,
      Scheme.servers, Scheme.onKey, e, hon_map, hon_bind, bind_map_left, Functor.map_map]
    exact (Bis.refl _).bind fun a _ e => e ▸ ih _ _ _ u { f with leaks := by simp [f.leaks] }
  | validate pk kref _ ih =>
    intro l n u f
    simp only [Comp.sim_query, world, scheme, lower, ucall, serve_bind, serve_map, serve_call, Uc.parties,
      Scheme.clients, hon_map, hon_bind, bind_map_left, bind_assoc, map_bind, Comp.pure_def, map_pure,
      hon_pure, Comp.pure_bind']
    refine (Bis.refl _).bind fun b _ e => e ▸ ?_
    rw [Option.map_map, f.nl]
    refine ih b.2 _ _ _ ⟨by simp [f.leaks], f.sks, by simp [Tab.addK, f.ks], f.nk, by simp [Tab.addK], f.ns, f.len, f.sts⟩
  | @blind T ck j t x k k' hj _ ih =>
    intro l n u f
    have e : u.2.keys[j]? = some (some ck) := f.ks ▸ hj
    simp only [Comp.sim_query, world, scheme, lower, ucall, serve_bind, serve_map, serve_call, Uc.parties,
      Scheme.clients, e, hon_map, hon_bind, bind_map_left, bind_assoc, map_bind, Comp.pure_def, map_pure,
      hon_pure, Comp.pure_bind']
    refine (Bis.refl _).bind fun b _ e => e ▸ ?_
    rw [Option.map_map, f.ns]
    refine ih b.2 _ _ _ ⟨by simp [f.leaks], f.sks, f.ks, f.nk, f.nl, by simp [Tab.addSt],
      by simp [Tab.addSt, f.len], fun st i hi => ?_⟩
    simp only [Tab.IsSt, Tab.addSt, List.getElem?_append, f.len] at hi ⊢
    split_ifs at hi ⊢ with h
    · exact f.sts st i hi
    · rcases b with ⟨_, _ | b⟩ <;> cases hh : i - T.sts.length <;> simp_all
  | @finalize T st j r k k' hj _ ih =>
    intro l n u f
    obtain ⟨a, e⟩ := f.sts _ _ hj
    simp only [Comp.sim_query, world, scheme, lower, ucall, serve_bind, serve_map, serve_call, Uc.parties,
      Scheme.clients, e, hon_map, hon_bind, bind_map_left, bind_assoc, map_bind, Comp.pure_def, map_pure,
      hon_pure, Comp.pure_bind', top_le_iff, ENat.natCast_ne_top, if_false]
    refine (Bis.refl _).bind fun b _ e => e ▸ ?_
    refine ih _ _ _ _ ⟨by simp [f.leaks], f.sks, f.ks, f.nk, f.nl, by simp [Tab.close, f.ns],
      by simp [Tab.close, f.len], fun st' i hi => ?_⟩
    simp only [Tab.IsSt, Tab.close, List.getElem?_set] at hi ⊢
    split_ifs at hi ⊢ with h h'
    · simp at hi
    · simp at hi
    · exact f.sts st' i hi

theorem play_eq_real {g : Game G RG α} (hg : g.Linear) (A : Adv M Leak G RG α) :
    g.play S hard A = Uc.real S ⊤ (envOf hard g A) := by
  obtain ⟨R, hi, hs, ht, hj⟩ := hg S.CK S.St S.SK
  unfold Game.play Uc.real envOf
  congr 1
  apply Bis.eq
  simp only [serve_bind, serve_map, map_bind, Functor.map_map]
  refine (hi.sound hard S [] ⟨0, 0, 0, []⟩ ({}, {}) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Tab.IsSt]⟩).bind ?_
  rintro ⟨s, l⟩ ⟨⟨s', n⟩, u⟩ h0
  rw [serve, Comp.sim_sim, Functor.map_map]
  refine (Bis.sim (fun (x : g.σ S.CK S.St S.SK × List Leak) (y : (g.σ ℕ ℕ ℕ × Cnt Leak) × _) =>
    ∃ T, R x.1 y.1.1 T ∧ Fits S T x.2 y.1.2 y.2) ?_ A h0).map ?_
  · rintro (q | q | q) ⟨s, l⟩ ⟨⟨s', n⟩, u⟩ ⟨T, hR, f⟩
    · change Bis _ _ (_ <$> serve (Uc.parties S ⊤) _ u)
      simp only [envStep, serve_map, serve_alone, Functor.map_map]
      exact Bis.both _ fun a => ⟨rfl, T, ht _ _ _ _ hR, f⟩
    · change Bis _ _ (_ <$> serve (Uc.parties S ⊤) _ u)
      simp only [envStep, serve_map, hon_map, Functor.map_map]
      exact ((hs q s s' T hR).sound hard S l n u f).map fun a b ⟨T', h1, h2⟩ => ⟨h1.1, T', h1.2, h2⟩
    · exact .pure ⟨f.leaks.symm, T, hR, f⟩
  · rintro a b ⟨e, T, hR, -⟩
    rw [hj _ _ _ _ hR, e]

section
variable {O : Type} {W : Uc.World Bytes H O} (X : Uc.Simulator M W Leak) (ver : Bool)

/-- If on every path the result satisfies `P`, then two uses of the result that are related under `P` are related. -/
theorem Bis.self_iff {Q R α} {c : Comp Q R α} {P : α → Prop} (h : Bis (fun a b => a = b ∧ P a) c c)
    {β γ} {Ψ : β → γ → Prop} {f : α → β} {f' : α → γ} (hf : ∀ a, P a → Ψ (f a) (f' a)) :
    Bis Ψ (f <$> c) (f' <$> c) := h.map fun a _ e => e.1 ▸ hf a e.2

/-- The lengths of the functionality's lists. -/
def lens (f : Uc.Fn) : ℕ × ℕ × ℕ := (f.keys.length, f.held.length, f.sessions.length)

theorem spend_lists {f g : Uc.Fn} {i t n} (h : f.spend i t n = some g) :
    g.keys = f.keys ∧ g.held = f.held ∧ g.sessions = f.sessions ∧ g.answers = f.answers ∧ g.corrupt = f.corrupt := by
  unfold Uc.Fn.spend at h
  split_ifs at h <;> cases h <;> simp

/-- A step of the simulator keeps the functionality's keys, held keys, sessions, answers and corrupt keys. -/
theorem sim_lists (q) (s : X.σ × Uc.Fn) : Bis (fun a b => a = b ∧ a.2.2.keys = s.2.keys ∧ a.2.2.held = s.2.held ∧
    a.2.2.sessions = s.2.sessions ∧ a.2.2.answers = s.2.answers ∧ a.2.2.corrupt = s.2.corrupt)
    (Uc.sim X q s) (Uc.sim X q s) := by
  refine (Bis.sim (fun f g : Uc.Fn => f = g ∧ f.keys = s.2.keys ∧ f.held = s.2.held ∧
    f.sessions = s.2.sessions ∧ f.answers = s.2.answers ∧ f.corrupt = s.2.corrupt) ?_ _ (by simp)).map ?_
  · rintro ((e | q | p) | ⟨i, t, x⟩) f _ ⟨rfl, h⟩
    · exact Bis.both _ fun _ => ⟨rfl, rfl, h⟩
    · exact Bis.both _ fun _ => ⟨rfl, rfl, h⟩
    · simp only [Uc.access]; split_ifs
      · exact .pure ⟨rfl, rfl, h⟩
      · exact Bis.both _ fun _ => ⟨rfl, rfl, h⟩
    · simp only [Uc.access]; split
      · rename_i g e
        have := spend_lists e
        exact Bis.both _ fun _ => ⟨rfl, rfl, by simp_all⟩
      · exact .pure ⟨rfl, rfl, h⟩
  · rintro ⟨a, f⟩ ⟨b, g⟩ ⟨e, e', h⟩
    cases e; cases e'; exact ⟨rfl, h⟩

theorem settle_lists {f g : Uc.Fn} {id v s r o is} (h : f.settle id v s r o = some (is, g)) :
    g.keys = f.keys ∧ g.held = f.held ∧ g.sessions = f.sessions ∧ g.answers = f.answers ∧ g.corrupt = f.corrupt := by
  simp only [Uc.Fn.settle, Option.bind_eq_bind] at h
  split_ifs at h
  all_goals
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨ls, -, _, -, h⟩ := h
    split at h
    · split_ifs at h
      · simp at h; simp [← h.2]
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨g', e, h⟩ := h
        simp at h; rw [← h.2]; exact spend_lists e
    · simp at h; simp [← h.2]

def grow : Uc.Call free → ℕ × ℕ × ℕ
  | .key _ => (1, 0, 0) | .cli (.load _) => (0, 1, 0) | .cli (.start ..) => (0, 0, 1) | _ => 0

/-- The calls that parties make. -/
def Used : Uc.Call free → Prop
  | .key _ | .corrupt _ | .eval .. | .cli _ => True
  | _ => False

theorem fn_lens (q : Uc.Call free) (hq : Used q) (s : X.σ × Uc.Fn) : Bis (fun a b => a = b ∧ lens a.2.2 = lens s.2 + grow q)
    (Uc.functionality S X ver ⊤ q s) (Uc.functionality S X ver ⊤ q s) := by
  obtain ⟨t, f⟩ := s
  cases q <;> try exact hq.elim
  case' cli q => cases q
  all_goals simp only [Uc.functionality]
  rotate_left 3
  · exact (sim_lists X _ _).bind fun a _ ⟨e, h⟩ => e ▸ .pure ⟨rfl, by simp [lens, grow, h]⟩
  · split_ifs
    · exact .pure ⟨rfl, rfl⟩
    · rename_i i _
      have := (sim_lists X (.inr (.corrupt i)) (t, { f with corrupt := i :: f.corrupt })).mono
        (Ψ := fun a b => a = b ∧ lens a.2.2 = lens f + 0) fun a _ h => ⟨h.1, by simp [lens, h.2.1, h.2.2.1, h.2.2.2.1]⟩
      exact this
  · split_ifs
    · exact .pure ⟨rfl, rfl⟩
    · refine (sim_lists X _ _).bind fun a _ ⟨e, h⟩ => e ▸ ?_
      split_ifs
      · exact .pure ⟨rfl, by simp [lens, grow, h]⟩
      · refine (sim_lists X _ _).bind fun b _ ⟨e, h'⟩ => e ▸ .pure ⟨rfl, ?_⟩
        simp only [Uc.Fn.grant] at h'
        split_ifs at h' <;> simp [lens, grow, h, h']
  · exact (sim_lists X _ _).bind fun a _ ⟨e, h⟩ => e ▸ .pure ⟨rfl, by simp [lens, grow, h]⟩
  · split
    · exact .pure ⟨rfl, by simp [lens, grow]⟩
    · exact (sim_lists X _ _).bind fun a _ ⟨e, h⟩ => e ▸ .pure ⟨rfl, by simp [lens, grow, h]⟩
  · split
    · exact .pure ⟨rfl, rfl⟩
    · split
      · exact .pure ⟨rfl, rfl⟩
      · refine (sim_lists X _ _).bind fun a _ ⟨e, h⟩ => e ▸ ?_
        split
        · exact .pure ⟨rfl, by simp [lens, grow, h]⟩
        · rename_i e'
          split_ifs at e'
          have := settle_lists e'
          exact Bis.both _ fun _ => ⟨rfl, by simp [lens, grow, h, this]⟩

/-- The ideal world's handler for an environment. -/
noncomputable abbrev idealH : ∀ q : (M.E ⊕ Bytes) ⊕ Uc.Call free, X.σ × Uc.Fn →
    W.M.Prog (SumR (SumR M.RE H) (Uc.Call.Ans H Leak) q × (X.σ × Uc.Fn))
  | .inl q, s => Uc.sim X (.inl q) s
  | .inr q, s => Uc.functionality S X ver ⊤ q s

def Counts (n : Cnt Leak) (u : X.σ × Uc.Fn) (s : HS X) : Prop :=
  s = (n.leaks, u) ∧ (n.nk, n.nl, n.ns) = lens u.2

theorem lower_ideal (q : Call ℕ ℕ ℕ) (n u s) (h : Counts X n u s) :
    Bis (fun o o' => o.1.1 = o'.1 ∧ Counts X o.1.2 o.2 o'.2)
      ((lower hard q n).sim (idealH S X ver) u) (hcall hard S X ver q s) := by
  obtain ⟨rfl, h⟩ := h
  have h' := h
  simp only [lens, Prod.mk.injEq] at h'
  rcases q with b | k | ⟨c, a, y⟩ | q
  · simp only [lower, hcall, ucall, Model.call, Comp.sim_map, Comp.sim_ask, idealH, Uc.functionality, Functor.map_map]
    exact Bis.both _ fun _ => ⟨rfl, rfl, h⟩
  · simp only [lower, hcall, Comp.sim_map, Comp.sim_coin, Functor.map_map]
    exact Bis.both _ fun _ => ⟨rfl, rfl, h⟩
  · exact .pure ⟨rfl, rfl, h⟩
  · cases q <;> simp only [lower, hcall, ucall, Model.call, Comp.sim_map, Comp.sim_ask, idealH] <;>
      refine Bis.self_iff (fn_lens S X ver _ (by trivial) _) fun a e =>
        ⟨by simp [h'], rfl, by rw [e, ← h]; simp [grow]⟩

theorem party_ideal (c : Hon ℕ ℕ ℕ β) (n u s) (h : Counts X n u s) :
    Bis (fun o o' => o.1.1 = o'.1 ∧ Counts X o.1.2 o.2 o'.2)
      ((c.sim (lower hard) n).sim (idealH S X ver) u) (c.sim (hcall hard S X ver) s) := by
  induction c generalizing n u s with
  | pure a => exact .pure ⟨rfl, h⟩
  | sample p k ih => exact .sample p fun r => ih r n u s h
  | query q k ih =>
    simp only [Comp.sim_query, Comp.sim_bind]
    exact (lower_ideal hard S X ver q n u s h).bind fun a b e => e.1 ▸ ih _ _ _ _ e.2

theorem hybrid_eq (g : Game G RG α) (A : Adv M Leak G RG α) :
    Uc.ideal S X ver ⊤ (envOf hard g A) = hybrid hard S X ver g A := by
  have e : ∀ Z : Uc.Env M free Leak Bool, Uc.ideal S X ver ⊤ Z =
      W.M.run (Prod.fst <$> Z.sim (idealH S X ver) (X.init, {})) := fun Z => by
    unfold Uc.ideal; congr 3; funext q s; cases q <;> rfl
  rw [e]; unfold hybrid hybProg envOf
  congr 1
  apply Bis.eq
  simp only [Comp.sim_bind, Comp.sim_map, map_bind, Functor.map_map]
  refine (party_ideal hard S X ver _ _ _ _ ⟨rfl, rfl⟩).bind ?_
  rintro ⟨⟨s, n⟩, u⟩ ⟨s', h⟩ ⟨e, h0⟩
  cases e
  rw [Comp.sim_sim, Functor.map_map]
  refine (Bis.sim (fun (y : (g.σ ℕ ℕ ℕ × Cnt Leak) × _) (x : g.σ ℕ ℕ ℕ × HS X) =>
    y.1.1 = x.1 ∧ Counts X y.1.2 y.2 x.2) ?_ A ⟨rfl, h0⟩).map ?_
  · rintro (q | q | q) ⟨⟨s, n⟩, u⟩ ⟨s', h⟩ ⟨e, f⟩ <;> cases e
    · obtain ⟨rfl, f⟩ := f
      simp only [envStep, hybStep, alone, Comp.subst_ask, Comp.sim_map, Comp.sim_ask, Functor.map_map, idealH]
      exact Bis.self_iff (sim_lists X _ _) fun a e => ⟨rfl, rfl, rfl, by simpa [lens, e] using f⟩
    · simp only [envStep, hybStep, Comp.sim_map, Functor.map_map]
      exact (party_ideal hard S X ver _ _ _ _ f).map fun a b e => by simp [e]
    · exact .pure ⟨(congrArg Prod.fst f.1).symm, rfl, f⟩
  · rintro a b ⟨e, e', -⟩
    rw [e, e']

theorem play_adv {g : Game G RG α} (hg : g.Linear) (A : Adv M Leak G RG α) :
    adv (g.play S hard A) (hybrid hard S X ver g A) = Uc.ucAdv S X ver ⊤ (envOf hard g A) := by
  rw [play_eq_real hard S hg, ← hybrid_eq]; rfl

theorem adv_triangle (p q r : PMF Bool) : adv p r ≤ adv p q + adv q r :=
  sup_le (tsub_le_tsub_add_tsub.trans (add_le_add le_sup_left le_sup_left))
    (tsub_le_tsub_add_tsub.trans ((add_le_add le_sup_right le_sup_right).trans_eq (add_comm ..)))

end

end Pw
end Sylvanite
