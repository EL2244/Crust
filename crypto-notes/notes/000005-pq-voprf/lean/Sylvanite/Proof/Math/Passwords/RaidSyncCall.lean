import Sylvanite.Proof.Math.Passwords.RaidSyncBase
/-! The two modes of the raid under fixed functions: the parties' calls, and a logic for pairs of programs. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Sync
open Final Final.Uc Final.Model Sylvanite.Comp
open Harden (Par OkS Nm U₂ Z ins₁ ins₂ isOwn)
open Harden.Sync (spend_fn grant_fn settle_fn closed)
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {π : Par} {α β γ δ : Type}

def _root_.Sylvanite.Pw.Raid.Aux.Bad (a : Aux) : Prop := a.Clash ∨ a.spent
/-- Session `j` runs under this reference and tag on this input, with this request. -/
def Ses (f : Uc.Fn) (j : ℕ) (ref tag x req : Bytes) : Prop :=
  ∃ s, f.sessions[j]?.join = some s ∧ s.ref = ref ∧ s.tag = tag ∧ s.inputs = [x] ∧ s.req = req

/-- What every call keeps. -/
structure Ext (s s' : Uc.Fn × Aux) : Prop where
  keys : s.1.keys <+: s'.1.keys
  held : s.1.held <+: s'.1.held
  ses : ∀ j r t x q, Ses s.1 j r t x q → Ses s'.1 j r t x q
  answers : s.1.answers ⊆ s'.1.answers
  x : s'.2.x = s.2.x
  second : s'.2.second = s.2.second
  used : s.2.used ⊆ s'.2.used
  hlog : s.2.hlog ⊆ s'.2.hlog
  plog : s.2.plog ⊆ s'.2.plog
  spent : s.2.spent → s'.2.spent

theorem Ext.refl (s) : Ext s s :=
  ⟨List.prefix_rfl, List.prefix_rfl, fun _ _ _ _ _ => id, fun _ => id, rfl, rfl, fun _ => id, fun _ => id, fun _ => id, id⟩
theorem Ext.trans {a b c} (h : Ext a b) (h' : Ext b c) : Ext a c :=
  ⟨h.keys.trans h'.keys, h.held.trans h'.held, fun _ _ _ _ _ e => h'.ses _ _ _ _ _ (h.ses _ _ _ _ _ e),
    fun _ e => h'.answers (h.answers e), h'.x.trans h.x, h'.second.trans h.second, fun _ e => h'.used (h.used e),
    fun _ e => h'.hlog (h.hlog e), fun _ e => h'.plog (h.plog e), fun e => h'.spent (h.spent e)⟩
theorem Ext.clash {a b} (h : Ext a b) (e : a.2.Clash) : b.2.Clash :=
  e.imp (fun ⟨u, m, v, m', k⟩ => ⟨u, h.hlog m, v, h.hlog m', k⟩) (Or.imp (fun ⟨u, m, v, m', k⟩ => ⟨u, h.plog m, v, h.plog m', k⟩) fun ⟨u, m, k⟩ => ⟨u, h.hlog m, k⟩)
theorem ExtA.ext {a b} (h : ExtA a b) : Ext a b :=
  ⟨by rw [h.fn], by rw [h.fn], fun _ _ _ _ _ e => by rw [h.fn]; exact e, by rw [h.fn],
    by rw [h.aux], by rw [h.aux], by rw [h.aux], by rw [h.aux],
    by rw [h.aux], h.spent⟩
theorem Ext.fn {f g : Uc.Fn} (a : Aux) (k : f.keys <+: g.keys) (h : f.held <+: g.held)
    (e : ∀ j r t x q, Ses f j r t x q → Ses g j r t x q) (n : f.answers ⊆ g.answers := by exact fun _ => id) :
    Ext (f, a) (g, a) := ⟨k, h, e, n, rfl, rfl, fun _ => id, fun _ => id, fun _ => id, id⟩
theorem Ext.aux (f : Uc.Fn) {a b : Aux} (x : b.x = a.x) (e : b.second = a.second) (u : a.used ⊆ b.used)
    (h : a.hlog ⊆ b.hlog) (p : a.plog ⊆ b.plog) (k : a.spent → b.spent) : Ext (f, a) (f, b) :=
  ⟨List.prefix_rfl, List.prefix_rfl, fun _ _ _ _ _ => id, fun _ => id, x, e, u, h, p, k⟩
theorem Ext.owner {a b} (h : Ext a b) {r i} (e : a.1.owner r = some i) : b.1.owner r = some i := by
  obtain ⟨l, h⟩ := h.keys
  unfold Fn.owner at e ⊢
  rw [← h, List.idxOf?, List.findIdx?_append, ← List.idxOf?, e]; rfl
theorem Ext.holds {a b} (h : Ext a b) {k : ℕ} {r} (e : a.1.held[k]? = some r) : b.1.held[k]? = some r := by
  obtain ⟨l, h⟩ := h.held
  rw [← h, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]

theorem ses_append {f : Uc.Fn} (o) (j r t x q) (h : Ses f j r t x q) : Ses { f with sessions := f.sessions ++ [o] } j r t x q := by
  obtain ⟨s, e, h⟩ := h
  refine ⟨s, ?_, h⟩
  have := Option.join_eq_some_iff.1 e
  simp only [List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1, e]
theorem ses_close {f : Uc.Fn} {i s} (e : f.sessions[i]?.join = some s) (j r t x q) (h : Ses f j r t x q) :
    Ses { f with sessions := f.sessions.set i (some { s with isOpen := false }) } j r t x q := by
  obtain ⟨s', e', h⟩ := h
  by_cases c : i = j
  · subst c
    rw [e] at e'; cases e'
    have := Option.join_eq_some_iff.1 e
    exact ⟨{ s with isOpen := false }, by simp [List.getElem?_set_self (List.getElem?_eq_some_iff.1 this).1], h⟩
  · exact ⟨s', by simp [List.getElem?_set_ne c, e'], h⟩
theorem Ext.tickets {f g : Uc.Fn} (a : Aux) (e : g = { f with tickets := g.tickets }) : Ext (f, a) (g, a) :=
  .fn a (by rw [e]) (by rw [e]) (fun _ _ _ _ _ h => by rw [e]; exact h) (by rw [e])
theorem recount_re (a : Aux) (e c) : (a.re e).recount π c = (a.recount π c).re e := rfl
theorem recount_spent {a : Aux} {c} (h : a.spent) : (a.recount π c).spent := by simp [Aux.recount, h]

variable (S ver) in
/-- Finalize after the simulator's call. -/
noncomputable def fin2 (sym : Bool) (s : Uc.Session) (resp : Bytes) (v : Option (List (Option Bytes))) (l : List Leak)
    (t : X.σ) (f : Uc.Fn) (a : Aux) : MA ef blank (Option Bytes × TS ef ob blank X) :=
  match if s.isOpen then f.settle S.reqId ver s resp v else none with
  | none => Pure.pure (none, l, t, { f with rejected := f.rejected + 1 }, a)
  | some (is, f) => if sym then Pure.pure (is.head?.map code, l, t, f, a) else
    (fun ys => (ys.head?.map Prod.snd, l, t, f, { a with plog := ys ++ a.plog })) <$>
      (is.zip s.inputs).mapM fun p => (fun y => ((p.1, s.tag, p.2), ob y)) <$> rdP ef blank (p.1, s.tag, p.2)

theorem tcall_fin (sym) {j resp l t} {f : Uc.Fn} {a s} (e : f.sessions[j]?.join = some s) :
    tcall ef ob blank hard S X ver π sym (.oprf (.finalize (.inl j) resp)) (l, t, f, a) =
      simA ef ob blank X π sym (.inr (.finish j resp)) t (f, a) >>= fun o =>
        fin2 S ver sym s resp o.1.2 (o.1.1 ++ l) o.2.1 (closed o.2.2.1 j s) o.2.2.2 := by
  simp only [tcall, e]; rfl

theorem after_ext (sym s resp v l t f a) : (fin2 (X := X) S ver sym s resp v l t f a).All fun o => Ext (f, a) o.2.2.2 := by
  unfold fin2; split
  · exact .pure _ (.fn _ List.prefix_rfl List.prefix_rfl fun _ _ _ _ _ => id)
  · rename_i is g e
    have k := Ext.tickets a (g := g) (settle_fn (by split_ifs at e; exact e))
    split_ifs
    · exact .pure _ k
    · exact .map (.of_forall _ fun _ => k.trans (.aux _ rfl rfl (fun _ => id) (fun _ => id) (List.subset_append_right ..) id))

theorem tcall_ext (sym q s) : (tcall ef ob blank hard S X ver π sym q s).All fun o => Ext s.2.2 o.2.2.2 := by
  obtain ⟨l, t, f, a⟩ := s
  have same : ∀ {b : Aux}, b.x = a.x → b.second = a.second → b.used = a.used → b.hlog = a.hlog → b.plog = a.plog →
      b.spent = a.spent → Ext (f, a) (f, b) := fun h₁ h₂ h₃ h₄ h₅ h₆ =>
    .aux _ h₁ h₂ (h₃ ▸ fun _ => id) (h₄ ▸ fun _ => id) (h₅ ▸ fun _ => id) (h₆ ▸ id)
  rcases q with _ | _ | _ | _ | i | ⟨i, tag, req⟩ | ⟨pk, kref⟩ | ⟨k, tag, x⟩ | ⟨j | ⟨nm, z⟩ | y | ⟨i, x, y⟩ | ⟨i, r⟩, resp⟩
  case oprf.finalize.inl =>
    cases e : f.sessions[j]?.join with
    | none => simp only [tcall, e]; exact .pure _ (.refl _)
    | some s =>
      rw [tcall_fin sym e]
      refine (simA_ext ..).bind fun o h => (after_ext ..).mono fun _ k => ?_
      have e' : o.2.2.1.sessions[j]?.join = some s := by rw [h.fn]; exact e
      exact h.ext.trans ((Ext.fn (f := o.2.2.1) (g := closed o.2.2.1 j s) o.2.2.2 List.prefix_rfl List.prefix_rfl (ses_close e')).trans k)
  all_goals simp only [tcall]
  · exact .map (.of_forall _ fun _ => .aux _ rfl rfl (fun _ => id) (List.subset_cons_self ..) (fun _ => id) id)
  · split_ifs
    · exact .map (.of_forall _ fun _ => same rfl rfl rfl rfl rfl rfl)
    · exact .map (.of_forall _ fun _ => .refl _)
  · exact .pure _ (.refl _)
  · exact (simA_ext ..).bind fun o h => .pure _ (h.ext.trans (.fn _ (List.prefix_append ..) List.prefix_rfl fun _ _ _ _ _ => id))
  · split_ifs
    · exact .pure _ (.refl _)
    · exact .map ((simA_ext ..).mono fun o h => Ext.trans (b := ({ f with corrupt := i :: f.corrupt }, a.recount π (i :: f.corrupt)))
        ⟨List.prefix_rfl, List.prefix_rfl, fun _ _ _ _ _ => id, fun _ => id, rfl, rfl,
        fun _ => id, fun _ => id, fun _ => id, recount_spent⟩ h.ext)
  · split_ifs
    · exact .pure _ (.refl _)
    · refine (simA_ext ..).bind fun o h => ?_
      split_ifs
      · exact .pure _ h.ext
      · exact (simA_ext ..).bind fun o' h' => .pure _ (h.ext.trans ((Ext.tickets _ (grant_fn ..)).trans
          (h'.ext.trans (.fn _ List.prefix_rfl List.prefix_rfl (fun _ _ _ _ _ => id) (List.subset_cons_self ..)))))
  · exact (simA_ext ..).bind fun o h => .pure _ (h.ext.trans (.fn _ List.prefix_rfl (List.prefix_append ..) fun _ _ _ _ _ => id))
  · split
    · exact .pure _ (.fn _ List.prefix_rfl List.prefix_rfl (ses_append _))
    · exact (simA_ext ..).bind fun o h => .pure _ (h.ext.trans (.fn _ List.prefix_rfl List.prefix_rfl (ses_append _)))
  · split
    · split_ifs
      · exact .pure _ (.refl _)
      · exact .map (.of_forall _ fun _ => .refl _)
    · exact .pure _ (.refl _)
  · exact .pure _ (same rfl rfl rfl rfl rfl rfl)
  · exact .pure _ (.refl _)
  · split
    · split_ifs
      · exact .map (.of_forall _ fun _ => .refl _)
      · exact .pure _ (.refl _)
    · exact .pure _ (.refl _)

variable (ef ob blank hard S X ver π) (ω : Fns O fun _ : ℕ => Block)
abbrev aq (q : Pw.Call ℕ St' ℕ) : Hon ℕ St' ℕ q.Ans := Comp.ask q
abbrev St2 := TS ef ob blank X × ef.τ
/-- A party's call under fixed functions. -/
noncomputable def pc (sym : Bool) : ∀ q : Pw.Call ℕ St' ℕ, St2 ef ob blank X → PMF (q.Ans × St2 ef ob blank X) :=
  compose (tcall ef ob blank hard S X ver π sym) (hd ef ob blank hard ω)

variable {ef ob blank X} in
def reT (s : TS ef ob blank X) (e : Extra) : TS ef ob blank X := (s.1, s.2.1, s.2.2.1, s.2.2.2.re e)
variable {ef ob blank X} in
def re2 (s : St2 ef ob blank X) (e : Extra) : St2 ef ob blank X := (reT s.1 e, s.2)
abbrev Idx := List (Bytes × ℕ)

/-- The left run clashes, both exceed the budget, or they end in the same state up to the logs. The right side
starts with the list `I` of records. -/
def PX (I : Idx) (Φ : α → β → Uc.Fn × Aux → Idx → Prop) (c : Hon ℕ St' ℕ α) (c' : Hon ℕ St' ℕ β) (s : St2 ef ob blank X) : Prop :=
  ∀ h p, Lift (fun o o' => (o.2.1.2.2.2.Clash ∨ o.2.1.2.2.2.spent ∧ o'.2.1.2.2.2.spent) ∨
      ∃ e, o'.2 = re2 o.2 e ∧ ¬ o.2.1.2.2.2.Bad ∧ Ext s.1.2.2 o.2.1.2.2 ∧ Φ o.1 o'.1 o.2.1.2.2 e.2.2) 0
    (c.run (pc ef ob blank hard S X ver π ω false) s) (c'.run (pc ef ob blank hard S X ver π ω true) (re2 s (h, p, I)))
/-- The same when the list stays. -/
abbrev PR (I : Idx) (Φ : α → β → Uc.Fn × Aux → Prop) (c : Hon ℕ St' ℕ α) (c' : Hon ℕ St' ℕ β) (s : St2 ef ob blank X) : Prop :=
  PX ef ob blank hard S X ver π ω I (fun a b t J => J = I ∧ Φ a b t) c c' s

variable {ef ob blank hard S X ver π ω}

theorem pc_ext (sym q s) : ∀ o ∈ (pc ef ob blank hard S X ver π ω sym q s).support, Ext s.1.2.2 o.2.1.2.2 := fun o ho => by
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
  exact (tcall_ext ..).run _ _ a ha
theorem run_ext (sym) (c : Hon ℕ St' ℕ α) (s) : ∀ o ∈ (c.run (pc ef ob blank hard S X ver π ω sym) s).support, Ext s.1.2.2 o.2.1.2.2 :=
  run_inv _ (fun t : St2 ef ob blank X => Ext s.1.2.2 t.1.2.2) (fun q t h o ho => h.trans (pc_ext sym q t o ho)) c s (.refl _)

namespace PX
variable {Φ Φ' : α → β → Uc.Fn × Aux → Idx → Prop} {c : Hon ℕ St' ℕ α} {c' : Hon ℕ St' ℕ β} {s : St2 ef ob blank X} {I : Idx}
theorem of_bad (h : s.1.2.2.2.Bad) : PX ef ob blank hard S X ver π ω I Φ c c' s := fun _ _ =>
  .of_forall fun o ho o' ho' => .inl (h.imp (run_ext _ _ _ o ho).clash fun h =>
    ⟨(run_ext _ _ _ o ho).spent h, (run_ext _ _ _ o' ho').spent h⟩)
theorem good (h : ¬ s.1.2.2.2.Bad → PX ef ob blank hard S X ver π ω I Φ c c' s) : PX ef ob blank hard S X ver π ω I Φ c c' s := by
  by_cases e : s.1.2.2.2.Bad; exacts [of_bad e, h e]
theorem mono (h : PX ef ob blank hard S X ver π ω I Φ c c' s) (e : ∀ a b t J, Ext s.1.2.2 t → ¬ t.2.Bad → Φ a b t J → Φ' a b t J) : PX ef ob blank hard S X ver π ω I Φ' c c' s :=
  fun u v => Lift.mono (h u v) (fun _ _ k => k.imp_right fun ⟨z, a, b, x, y⟩ => ⟨z, a, b, x, e _ _ _ _ x b y⟩) le_rfl
theorem pure {a b} (h : Φ a b s.1.2.2 I) : PX ef ob blank hard S X ver π ω I Φ (Pure.pure a) (Pure.pure b) s :=
  good fun e _ _ => Lift.pure (.inr ⟨_, rfl, e, .refl _, h⟩)
theorem bind {Ψ : γ → δ → Uc.Fn × Aux → Idx → Prop} {k : α → Hon ℕ St' ℕ γ} {k' : β → Hon ℕ St' ℕ δ} (h : PX ef ob blank hard S X ver π ω I Φ c c' s)
    (hk : ∀ a b t J, Ext s.1.2.2 t.1.2.2 → ¬ t.1.2.2.2.Bad → Φ a b t.1.2.2 J → PX ef ob blank hard S X ver π ω J Ψ (k a) (k' b) t) :
    PX ef ob blank hard S X ver π ω I Ψ (c >>= k) (c' >>= k') s := fun u v => by
  rw [run_bind, run_bind]
  refine zero_add (0 : ℝ≥0∞) ▸ Lift.bind (h u v) ?_
  rintro ⟨a, t⟩ - ⟨b, t'⟩ - ((x | ⟨x, y⟩) | ⟨e, rfl, x, y, z⟩)
  · exact .of_forall fun o ho o' ho' => .inl (.inl ((run_ext _ _ _ o ho).clash x))
  · exact .of_forall fun o ho o' ho' => .inl (.inr ⟨(run_ext _ _ _ o ho).spent x, (run_ext _ _ _ o' ho').spent y⟩)
  · exact Lift.mono (hk a b t _ y x z e.1 e.2.1) (fun _ _ k => k.imp_right fun ⟨e, a, b, x, z⟩ => ⟨e, a, b, y.trans x, z⟩) le_rfl
theorem map {Ψ : γ → δ → Uc.Fn × Aux → Idx → Prop} {k : α → γ} {k' : β → δ}
    (h : PX ef ob blank hard S X ver π ω I (fun a b t => Ψ (k a) (k' b) t) c c' s) : PX ef ob blank hard S X ver π ω I Ψ (k <$> c) (k' <$> c') s :=
  h.bind fun _ _ _ _ _ _ e => pure e
/-- Adds a fact about the left run. -/
theorem fact (h : PX ef ob blank hard S X ver π ω I Φ c c' s) {T : α → Uc.Fn × Aux → Prop}
    (e : ∀ o ∈ (c.run (pc ef ob blank hard S X ver π ω false) s).support, o.2.1.2.2.2.Clash ∨ T o.1 o.2.1.2.2) :
    PX ef ob blank hard S X ver π ω I (fun a b t J => Φ a b t J ∧ T a t) c c' s := fun u v =>
  Lift.mono_support (h u v) fun o ho _ _ k => k.imp_right fun ⟨z, a, b, x, y⟩ =>
    ⟨z, a, b, x, y, (e o ho).resolve_left fun c => b (.inl c)⟩
/-- From a coupling of the handlers' runs. -/
theorem of_lift {q q' : Pw.Call ℕ St' ℕ} {Φ : q.Ans → q'.Ans → Uc.Fn × Aux → Idx → Prop}
    (h : ∀ u v, Lift (fun o o' => (o.1.2.2.2.2.spent ∧ o'.1.2.2.2.2.spent) ∨ ∃ e, o'.1.2 = reT o.1.2 e ∧ o.2 = o'.2 ∧
        Φ o.1.1 o'.1.1 o.1.2.2.2 e.2.2) 0
      ((tcall ef ob blank hard S X ver π false q s.1).run (hd ef ob blank hard ω) s.2)
      ((tcall ef ob blank hard S X ver π true q' (reT s.1 (u, v, I))).run (hd ef ob blank hard ω) s.2)) :
    PX ef ob blank hard S X ver π ω I Φ (aq q) (aq q') s := fun u v => by
  rw [run_ask, run_ask]
  refine .map_iff ((h u v).mono_support ?_)
  rintro ⟨⟨a, t⟩, u⟩ ho ⟨⟨b, t'⟩, u'⟩ - (e | ⟨e, rfl, rfl, k⟩)
  · exact .inl (.inr e)
  · by_cases x : t.2.2.2.Bad
    exacts [.inl (x.imp_right fun x => ⟨x, x⟩), .inr ⟨e, rfl, x, (tcall_ext ..).run _ _ _ ho, k⟩]
end PX

theorem simA_bind {Ψ : (α × TS ef ob blank X) × ef.τ → (β × TS ef ob blank X) × ef.τ → Prop} {q t f a u} {e : Extra} {k k'}
    (hΨ : ∀ o o', o.1.2.2.2.2.spent ∧ o'.1.2.2.2.2.spent → Ψ o o')
    (hb : ∀ o, o.2.2.2.spent → (k o).All fun r => r.2.2.2.2.spent) (hb' : ∀ o, o.2.2.2.spent → (k' o).All fun r => r.2.2.2.2.spent)
    (h : ∀ o u, ExtA (f, a) o.2.2 → Lift Ψ 0 ((k o).run (hd ef ob blank hard ω) u)
      ((k' (o.1, o.2.1, o.2.2.1, o.2.2.2.re e)).run (hd ef ob blank hard ω) u)) :
    Lift Ψ 0 ((simA ef ob blank X π false q t (f, a) >>= k).run (hd ef ob blank hard ω) u)
      ((simA ef ob blank X π true q t (f, a.re e) >>= k').run (hd ef ob blank hard ω) u) := by
  rw [simA_re, bind_map_left, run_bind, run_bind]
  refine zero_add (0 : ℝ≥0∞) ▸ Lift.bind (simA_both q t _ u) ?_
  rintro o ho o' - (⟨x, y⟩ | rfl)
  · exact .of_forall fun r hr r' hr' => hΨ _ _ ⟨(hb _ x).run _ _ r hr, (hb' (_, _, _, o'.1.2.2.2.re e) y).run _ _ r' hr'⟩
  · exact h _ _ ((simA_ext ..).run _ _ _ ho)

theorem tcall_re (sym) (q : Pw.Call ℕ St' ℕ) (hq : ∀ j r, q ≠ .oprf (.finalize j r)) (hb : ∀ b, q ≠ .block b) (s) (e : Extra) :
    tcall ef ob blank hard S X ver π sym q (reT s e) =
      (fun o => (o.1, reT o.2 e)) <$> tcall ef ob blank hard S X ver π sym q s := by
  obtain ⟨l, t, f, a⟩ := s
  change tcall ef ob blank hard S X ver π sym q (l, t, f, a.re e) = _
  rcases q with b | n | _ | _ | i | ⟨i, tag, req⟩ | ⟨pk, kref⟩ | ⟨k, tag, x⟩ | ⟨j, resp⟩ <;> simp only [tcall]
  · exact (hb _ rfl).elim
  · by_cases c : a.second ∧ n ≤ 136
    · rw [if_pos c]; erw [if_pos c]; rw [Functor.map_map]; rfl
    · rw [if_neg c]; erw [if_neg c]; rw [Functor.map_map]; rfl
  · rfl
  · rw [simA_re, bind_map_left, map_bind]; rfl
  · split_ifs
    · rfl
    · rw [recount_re, simA_re, Functor.map_map, Functor.map_map]; rfl
  · split_ifs
    · rfl
    · rw [simA_re, bind_map_left, map_bind]
      refine congrArg _ (funext fun o => ?_)
      dsimp only
      split_ifs
      · rfl
      · rw [simA_re, bind_map_left, map_bind]; rfl
  · rw [simA_re, bind_map_left, map_bind]; rfl
  · split
    · rfl
    · rw [simA_re, bind_map_left, map_bind]; rfl
  · exact (hq _ _ rfl).elim

theorem simA_bind₀ {Ψ : (α × TS ef ob blank X) × ef.τ → (β × TS ef ob blank X) × ef.τ → Prop} {q t s u} {k k'}
    (hΨ : ∀ o o', o.1.2.2.2.2.spent ∧ o'.1.2.2.2.2.spent → Ψ o o')
    (hb : ∀ o, o.2.2.2.spent → (k o).All fun r => r.2.2.2.2.spent) (hb' : ∀ o, o.2.2.2.spent → (k' o).All fun r => r.2.2.2.2.spent)
    (h : ∀ o u, Lift Ψ 0 ((k o).run (hd ef ob blank hard ω) u) ((k' o).run (hd ef ob blank hard ω) u)) :
    Lift Ψ 0 ((simA ef ob blank X π false q t s >>= k).run (hd ef ob blank hard ω) u)
      ((simA ef ob blank X π true q t s >>= k').run (hd ef ob blank hard ω) u) := by
  rw [run_bind, run_bind]
  refine zero_add (0 : ℝ≥0∞) ▸ Lift.bind (simA_both q t s u) ?_
  rintro o ho o' - (⟨x, y⟩ | rfl)
  · exact .of_forall fun r hr r' hr' => hΨ _ _ ⟨(hb _ x).run _ _ r hr, (hb' _ y).run _ _ r' hr'⟩
  · exact h _ _

theorem tcall_both (q : Pw.Call ℕ St' ℕ) (hq : ∀ j r, q ≠ .oprf (.finalize j r)) (s u) :
    Lift (fun o o' => (o.1.2.2.2.2.spent ∧ o'.1.2.2.2.2.spent) ∨ o = o') 0
      ((tcall ef ob blank hard S X ver π false q s).run (hd ef ob blank hard ω) u)
      ((tcall ef ob blank hard S X ver π true q s).run (hd ef ob blank hard ω) u) := by
  obtain ⟨l, t, f, a⟩ := s
  rcases q with _ | _ | _ | _ | i | ⟨i, tag, req⟩ | ⟨pk, kref⟩ | ⟨k, tag, x⟩ | ⟨j, resp⟩ <;> simp only [tcall]
  · exact .refl _ fun _ _ => .inr rfl
  · exact .refl _ fun _ _ => .inr rfl
  · exact .refl _ fun _ _ => .inr rfl
  · exact simA_bind₀ (fun _ _ => .inl) (fun _ e => .pure _ e) (fun _ e => .pure _ e) fun _ _ => .refl _ fun _ _ => .inr rfl
  · split_ifs
    · exact .refl _ fun _ _ => .inr rfl
    · exact simA_bind₀ (fun _ _ => .inl) (fun _ e => .pure _ e) (fun _ e => .pure _ e) fun _ _ => .refl _ fun _ _ => .inr rfl
  · split_ifs
    · exact .refl _ fun _ _ => .inr rfl
    · refine simA_bind₀ (fun _ _ => .inl) (fun o e => ?_) (fun o e => ?_) fun o _ => ?_
      iterate 2
        split_ifs
        · exact .pure _ e
        · exact (simA_ext ..).bind fun _ h => .pure _ (h.spent e)
      split_ifs
      · exact .refl _ fun _ _ => .inr rfl
      · exact simA_bind₀ (fun _ _ => .inl) (fun _ e => .pure _ e) (fun _ e => .pure _ e) fun _ _ => .refl _ fun _ _ => .inr rfl
  · exact simA_bind₀ (fun _ _ => .inl) (fun _ e => .pure _ e) (fun _ e => .pure _ e) fun _ _ => .refl _ fun _ _ => .inr rfl
  · split
    · exact .refl _ fun _ _ => .inr rfl
    · exact simA_bind₀ (fun _ _ => .inl) (fun _ e => .pure _ e) (fun _ e => .pure _ e) fun _ _ => .refl _ fun _ _ => .inr rfl
  · exact (hq _ _ rfl).elim

theorem tcall_fit (sym q s) : (tcall ef ob blank hard S X ver π sym q s).All fun o => q.fit o.1 := by
  rcases q with _ | n | _ | _
  case rand =>
    simp only [tcall]; split_ifs with c
    exacts [.map (.of_forall _ fun _ => first_length c.2 _), .map (.coin fun _ e => length_bytes e)]
  all_goals exact .of_forall _ fun _ => trivial

/-- A call other than Finalize. -/
theorem ask_same (I) (q : Pw.Call ℕ St' ℕ) (hq : ∀ j r, q ≠ .oprf (.finalize j r)) (s) :
    PR ef ob blank hard S X ver π ω I (fun a b _ => a = b ∧ q.fit a) (aq q) (aq q) s := by
  refine .of_lift fun h p => ?_
  by_cases hb : ∃ b, q = .block b
  · obtain ⟨b, rfl⟩ := hb
    obtain ⟨⟨l, t, f, a⟩, u⟩ := s
    simp only [tcall, reT, run_map, run_blk, PMF.pure_map]
    exact .pure (.inr ⟨(_, p, I), rfl, rfl, rfl, rfl, trivial⟩)
  · rw [tcall_re true q hq (fun b e => hb ⟨b, e⟩), run_map]
    refine .map_right ((tcall_both q hq s.1 s.2).mono_support ?_)
    rintro o ho _ - (e | rfl)
    exacts [.inl e, .inr ⟨(h, p, I), rfl, rfl, rfl, rfl, (tcall_fit ..).run _ _ _ ho⟩]

/-- A program without Finalize. -/
theorem same (I) {P : α → Prop} {c : Hon ℕ St' ℕ α} (h : Sp { fin := 1 } P c 0) (s) :
    PR ef ob blank hard S X ver π ω I (fun a b _ => a = b ∧ P a) c c s := by
  induction c generalizing s with
  | pure a => exact .pure ⟨rfl, rfl, h⟩
  | sample p k ih => exact fun u v => Lift.bind_same p fun b e => ih b (h b e) s u v
  | query q k ih =>
    refine (ask_same I q (by rintro j r rfl; exact absurd h.1 (by simp [Price.of])) s).bind (k := k) (k' := k) ?_
    rintro a _ t _ - - ⟨rfl, rfl, e⟩
    exact ih a (by simpa using h.2 a e) t

/-- A fact about one call on the left. -/
theorem ask_fact {q : Pw.Call ℕ St' ℕ} {T : q.Ans → Uc.Fn × Aux → Prop} {s : St2 ef ob blank X}
    (h : (tcall ef ob blank hard S X ver π false q s.1).All fun o => T o.1 o.2.2.2) :
    ∀ o ∈ ((aq q).run (pc ef ob blank hard S X ver π ω false) s).support, o.2.1.2.2.2.Clash ∨ T o.1 o.2.1.2.2 := fun o ho => by
  rw [run_ask] at ho
  obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
  exact .inr (h.run _ _ _ ho')

theorem blind_same (I k tag x) (s : St2 ef ob blank X) {ref} (hk : s.1.2.2.1.held[k]? = some (some ref)) :
    PR ef ob blank hard S X ver π ω I (fun a b t => a = b ∧ ∀ r ∈ a, ∃ j, r.2 = .inl j ∧ Ses t.1 j ref tag x r.1)
      (aq (.oprf (.blind k tag x))) (aq (.oprf (.blind k tag x))) s := by
  refine ((ask_same I _ (by simp) s).fact (T := fun a t => ∀ r ∈ a, ∃ j, r.2 = .inl j ∧ Ses t.1 j ref tag x r.1)
    (ask_fact (q := .oprf (.blind k tag x)) (T := fun a t => ∀ r ∈ a, ∃ j, r.2 = .inl j ∧ Ses t.1 j ref tag x r.1) ?_)).mono fun _ _ _ _ _ _ e => ⟨e.1.1, e.1.2.1, e.2⟩
  obtain ⟨⟨l, t, f, a⟩, u⟩ := s
  simp only [tcall, show f.held[k]?.join = some ref by simp [show f.held[k]? = _ from hk]]
  refine (simA_ext ..).bind fun o h => .pure _ fun r e => ?_
  obtain ⟨req, e', rfl⟩ := Option.map_eq_some_iff.1 e
  refine ⟨_, rfl, ⟨ref, tag, req, [x], true⟩, ?_, rfl, rfl, rfl, rfl⟩
  have : o.2.2.1.sessions = f.sessions := by rw [h.fn]
  simp only [e', this]
  simp

theorem validate_same (I pk kref) (s : St2 ef ob blank X) :
    PR ef ob blank hard S X ver π ω I (fun a b t => a = b ∧ ∀ k ∈ a, t.1.held[k]? = some (some kref))
      (aq (.oprf (.validate pk kref))) (aq (.oprf (.validate pk kref))) s := by
  refine ((ask_same I _ (by simp) s).fact (T := fun a t => ∀ k ∈ a, t.1.held[k]? = some (some kref))
    (ask_fact (T := fun a t => ∀ k ∈ a, t.1.held[k]? = some (some kref)) ?_)).mono fun _ _ _ _ _ _ e => ⟨e.1.1, e.1.2.1, e.2⟩
  obtain ⟨⟨l, t, f, a⟩, u⟩ := s
  simp only [tcall]
  refine (simA_ext ..).bind fun o h => .pure _ fun r e => ?_
  obtain ⟨r, e₁, rfl⟩ := Option.map_eq_some_iff.1 e
  have : o.2.2.1.held = f.held := by rw [h.fn]
  have e' := (Option.filter_eq_some_iff.1 e₁).2
  simp only [Fn.wanted, Option.toList_some, List.all_append, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at e'
  simp only [e₁, this]
  simp [e'.1.1]

theorem gen_same (I) (s : St2 ef ob blank X) :
    PR ef ob blank hard S X ver π ω I (fun a b t => a = b ∧ ∀ k ∈ a, t.1.owner k.2.2 = some k.1)
      (aq (.oprf .gen)) (aq (.oprf .gen)) s := by
  refine ((ask_same I _ (by simp) s).fact (T := fun a t => ∀ k ∈ a, t.1.owner k.2.2 = some k.1)
    (ask_fact (q := .oprf .gen) (T := fun a t => ∀ k ∈ a, t.1.owner k.2.2 = some k.1) ?_)).mono fun _ _ _ _ _ _ e => ⟨e.1.1, e.1.2.1, e.2⟩
  obtain ⟨⟨l, t, f, a⟩, u⟩ := s
  simp only [tcall]
  refine (simA_ext ..).bind fun o h => .pure _ fun r e => ?_
  obtain ⟨r, e₁, rfl⟩ := Option.map_eq_some_iff.1 e
  have : o.2.2.1.keys = f.keys := by rw [h.fn]
  have e' := (of_decide_eq_true (Option.filter_eq_some_iff.1 e₁).2).1
  rw [this] at e'
  simp only [e₁, Fn.owner, Option.map_some]
  rw [this, List.idxOf?, List.findIdx?_append,
    List.findIdx?_eq_none_iff.2 fun x m => by simpa using fun e : x = some r.2 => e' (e ▸ m)]
  simp

theorem settle_one {f g : Uc.Fn} {pre v s r o is x} (e : f.settle pre v s r o = some (is, g)) (hx : s.inputs = [x]) :
    ∃ ι, is = [ι] ∧ ∀ i, f.owner s.ref = some i → v ∨ ((i, s.tag, s.req), r) ∈ f.answers → ι = .own i := by
  have key : ∀ ls : List (Option Bytes), ((guard (ls.length = s.inputs.length ∧ (v → ls.all (· = none))) : Option Unit).bind fun _ =>
      match f.owner s.ref with
      | some i => if f.served pre i s.tag (pre s.req) then (some f).bind fun g => Pure.pure (ls.map (f.index s.ref), g)
        else (f.spend i s.tag (ls.count none)).bind fun g => Pure.pure (ls.map (f.index s.ref), g)
      | none => (some f).bind fun g => Pure.pure (ls.map (f.index s.ref), g)) = some (is, g) →
      ∃ y, ls = [y] ∧ is = [f.index s.ref y] ∧ (v → y = none) := fun ls e => by
    obtain ⟨_, e₁, e⟩ := Option.bind_eq_some_iff.1 e
    have l : ls.length = 1 := by
      have := (by simpa [guard] using e₁ : ls.length = s.inputs.length ∧ _).1
      simpa [hx] using this
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 l
    refine ⟨y, rfl, ?_, fun c => by simpa using (by simpa [guard] using e₁ : _ ∧ (v = true → _)).2 c⟩
    split at e
    · split_ifs at e
      · cases e; rfl
      · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
        cases e; rfl
    · cases e; rfl
  simp only [Fn.settle, Option.bind_eq_bind] at e
  split_ifs at e with c
  · obtain ⟨y, hy, rfl, -⟩ := key _ e
    rw [hx] at hy; cases hy
    exact ⟨_, rfl, fun i hi _ => by simp [Fn.index, hi]⟩
  · obtain ⟨ls, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, -, rfl, z⟩ := key _ e
    exact ⟨_, rfl, fun i hi ha => ha.elim (fun a => by simp [z a, Fn.index, hi]) fun ha => absurd (by simp [hi, ha]) c⟩

/-- Finalize fails on both sides, or gives a logged value on the left and the name of its function on the right. -/
theorem finalize_pair (I) {j ref tag x req} (resp) (s : St2 ef ob blank X) (h : Ses s.1.2.2.1 j ref tag x req) :
    PR ef ob blank hard S X ver π ω I (fun a b t => a = none ∧ b = none ∨ ∃ ι, a = some (ob (fP ω (ι, tag, x))) ∧ b = some (code ι) ∧
        ((ι, tag, x), ob (fP ω (ι, tag, x))) ∈ t.2.plog ∧
        ∀ i, s.1.2.2.1.owner ref = some i → ver ∨ ((i, tag, req), resp) ∈ s.1.2.2.1.answers → ι = .own i)
      (aq (.oprf (.finalize (.inl j) resp))) (aq (.oprf (.finalize (.inl j) resp))) s := by
  refine PX.of_lift (q := .oprf (.finalize (.inl j) resp)) (q' := .oprf (.finalize (.inl j) resp)) fun u v => ?_
  obtain ⟨⟨l, t, f, a⟩, w⟩ := s
  obtain ⟨s, e, rfl, rfl, hx, rfl⟩ := h
  dsimp only [reT]
  rw [tcall_fin false e, tcall_fin true e]
  refine simA_bind (fun _ _ => .inl)
    (fun o e => (after_ext _ _ _ _ _ _ _ _).mono fun _ k => k.spent e)
    (fun o e => (after_ext _ _ _ _ _ _ _ _).mono fun _ k => k.spent e) fun o w k => ?_
  have k₁ : (closed o.2.2.1 j s).owner s.ref = f.owner s.ref := by rw [k.fn]; rfl
  have k₂ : (closed o.2.2.1 j s).answers = f.answers := by rw [k.fn]; rfl
  dsimp only
  generalize closed o.2.2.1 j s = g at *
  unfold fin2
  split
  · exact .pure (.inr ⟨(u, v, I), rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩)
  · rename_i is g' e'
    obtain ⟨ι, rfl, hι⟩ := settle_one (f := g) (by split_ifs at e'; exact e') hx
    simp only [if_true, hx, Bool.false_eq_true, if_false, List.zip_cons_cons, List.zip_nil_left,
      List.mapM_cons, List.mapM_nil, run_map, run_bind, run_rdP, PMF.pure_map, PMF.pure_bind]
    erw [run_pure, run_pure]
    simp only [PMF.pure_bind]
    erw [run_pure]
    rw [PMF.pure_map]
    exact .pure (.inr ⟨(u, v, I), rfl, rfl, rfl, .inr ⟨ι, rfl, rfl, .head _, fun i a b => hι i (k₁ ▸ a) (k₂ ▸ b)⟩⟩)

variable (ω) in
/-- The hash of this string is in the log. -/
def Lg (a : Aux) (s : Bytes) : Prop := (domain ++ s, fH ω s) ∈ a.hlog
omit [Fintype O] [Nonempty O] in
theorem Lg.clash {a : Aux} {s s'} (h : Lg ω a s) (h' : Lg ω a s') (e : s ≠ s') (k : first num(digestBytes) (fH ω s) = first num(digestBytes) (fH ω s')) :
    a.Clash := .inl ⟨_, h, _, h', fun x => e (List.append_cancel_left x), k⟩

variable (ω) in
/-- A cache entry is the answer to a request whose identifier was logged. -/
def Entered (t : Uc.Fn × Aux) (e : Bytes × Bytes) : Prop :=
  ∃ kref tag req i, t.1.owner kref = some i ∧ ((i, tag, req), e.2) ∈ t.1.answers ∧
    e.1 = hashF (fH ω) num(digestBytes) "seen" [kref, tag, req] ∧ Lg ω t.2 (frame "seen" [kref, tag, req])
omit [Fintype O] [Nonempty O] in
theorem Entered.ext {a b e} (x : Ext a b) (h : Entered ω a e) : Entered ω b e :=
  let ⟨k, t, q, i, h₁, h₂, h₃, h₄⟩ := h; ⟨k, t, q, i, x.owner h₁, x.answers h₂, h₃, x.hlog h₄⟩

/-- The reply is made of the honest responses to the requests of the message. -/
def Honest (shape : Bytes → Option Shape) (f : Uc.Fn) (tenant msg resp : Bytes) : Prop :=
  ∀ h kref reqs tg sh, Harden.readMsg.all msg = .ok (h, kref, reqs) → tag "harden" tenant h = .ok tg → shape kref = some sh →
    ∃ i rs, f.owner kref = some i ∧ resp = List.flatten rs ∧
      List.Forall₂ (fun q r => r.length = sh.resp ∧ ((i, tg, q), r) ∈ f.answers) reqs rs

end Sylvanite.Pw.Raid.Sync
