import Sylvanite.Proof.Math.Passwords.RaidDefs
import Sylvanite.Proof.Math.Passwords.RaidLin
import Sylvanite.Proof.Math.Passwords.HardenLogEq
/-! The record changes nothing in the raid, and the nonce cells are fresh coins. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model
variable [Channel]
namespace LogEq
open Harden (Par isOwn Waiting Opened)

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α β : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par}

/-- A program of the ideal world among those that may call for cells. -/
noncomputable abbrev up (c : (ef.world ob blank).M.Prog α) : MA ef blank α := alone (M := ef.model blank) c

theorem up_sim {Q σ : Type} {R : Q → Type} (h : ∀ q, σ → (ef.world ob blank).M.Prog (R q × σ)) (c : Comp Q R α) (s) :
    up (c.sim h s) = c.sim (fun q s => up (h q s)) s := Comp.subst_sim ..
theorem up_map (f : α → β) (c : (ef.world ob blank).M.Prog α) : up (f <$> c) = f <$> up c := Comp.subst_map ..
theorem up_bind (c : (ef.world ob blank).M.Prog α) (f : α → (ef.world ob blank).M.Prog β) :
    up (c >>= f) = up c >>= fun a => up (f a) := Comp.subst_bind ..

theorem acc_bis (q) (s : Uc.Fn × Aux) : Bis (fun o o' => o.1 = o'.1 ∧ o.2.1 = o'.2 ∧ o.2.2.ctr = s.2.ctr)
    (acc ef ob blank π false q s) (up (access q s.1)) := by
  rcases q with (e | q | p) | ⟨i, t, x⟩
  · simp only [acc, access, up_map]
    rw [show (fun p => (s.1.locked p ∨ (false && s.2.spent) = true ∧ isOwn p) ∨ e.2 p) =
      fun p => s.1.locked p ∨ e.2 p from funext fun p => by simp]
    exact Bis.both _ fun _ => ⟨rfl, rfl, rfl⟩
  · simp only [acc, access, up_map]; exact Bis.both _ fun _ => ⟨rfl, rfl, rfl⟩
  · simp only [acc, access]
    split_ifs
    · exact .pure ⟨rfl, rfl, rfl⟩
    · rw [up_map]
      rcases p with ⟨i | _, t⟩
      · exact Bis.both _ fun _ => ⟨rfl, rfl, rfl⟩
      · exact Bis.both _ fun _ => ⟨rfl, rfl, rfl⟩
  · simp only [acc, access]
    cases s.1.spend i t 1
    · exact .pure ⟨rfl, rfl, rfl⟩
    · simp only [up_map, readOwn, Bool.false_and, Bool.false_eq_true, if_false, Functor.map_map]
      exact Bis.both _ fun _ => ⟨rfl, rfl, rfl⟩

theorem simA_bis (q t f a) : Bis (fun o o' => o.1 = o'.1 ∧ (o.2.1, o.2.2.1) = o'.2 ∧ o.2.2.2.ctr = a.ctr)
    (simA ef ob blank X π false q t (f, a)) (up (Uc.sim X q (t, f))) := by
  rw [simA, Uc.sim, up_map, up_sim]
  refine (Bis.sim (fun (s : Uc.Fn × Aux) g => s.1 = g ∧ s.2.ctr = a.ctr) (fun q s g e => e.1 ▸
    (acc_bis q s).mono fun _ _ h => ⟨h.1, h.2.1, h.2.2.trans e.2⟩) _ ⟨rfl, rfl⟩).map ?_
  rintro ⟨⟨_, _⟩, _, _⟩ ⟨_, _⟩ ⟨rfl, rfl, e⟩
  exact ⟨rfl, rfl, e⟩

abbrev toSt : Maps ℕ ℕ ℕ ℕ St' ℕ := ⟨id, .inl, id⟩
def forget (s : TS ef ob blank X) : HS X := (s.1, s.2.1, s.2.2.1)
def ctr (s : TS ef ob blank X) : ℕ := s.2.2.2.ctr

theorem reads_bis (t : Bytes) (l : List (Index × Bytes)) : Bis (fun ys zs => ys.map Prod.snd = zs)
    (l.mapM fun p => (fun y => (((p.1, t, p.2) : Point), ob y)) <$> rdP ef blank (p.1, t, p.2))
    (up (ob := ob) (l.mapM fun p => (ef.world ob blank).bytes <$> Uc.read (p.1, t, p.2))) := by
  induction l with
  | nil => exact .pure rfl
  | cons x l ih =>
    simp only [List.mapM_cons, up_bind, up_map]
    refine (Bis.both (Ψ := fun (a : Point × Bytes) b => a.2 = b) _ fun _ => rfl).bind fun a b e => ih.bind fun ys zs e' => .pure ?_
    rw [← e, ← e']; rfl

theorem tcall_bis (q : Pw.Call ℕ ℕ ℕ) (s : TS ef ob blank X)
    (hq : ∀ n, q = .rand n → ¬ (s.2.2.2.second ∧ n ≤ 136)) :
    Bis (fun o o' => o.1 = q.ans toSt o'.1 ∧ forget o.2 = o'.2 ∧ ctr o.2 = ctr s)
      (tcall ef ob blank hard S X ver π false (q.map toSt) s) (up (hcall hard S X ver q (forget s))) := by
  obtain ⟨l, t, f, a⟩ := s
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals simp only [Call.map, tcall, hcall, fcall, functionality, forget, ctr, up_map, id]
  · exact Bis.both _ fun _ => ⟨rfl, rfl, rfl⟩
  · rw [if_neg (hq _ rfl)]; exact Bis.both _ fun _ => ⟨rfl, rfl, rfl⟩
  · exact .pure ⟨rfl, rfl, rfl⟩
  · rw [up_bind, map_bind]
    refine (simA_bis _ t f a).bind ?_
    rintro ⟨_, _, _, _⟩ ⟨_, _⟩ ⟨rfl, rfl, e⟩
    exact .pure ⟨by simp [Call.ans], rfl, e⟩
  · rename_i i
    by_cases c : f.keys[i]?.join = none
    · simp only [c, if_true]; exact .pure ⟨rfl, rfl, rfl⟩
    · simp only [c, if_false]
      refine (simA_bis _ t _ _).map ?_
      rintro ⟨_, _, _, _⟩ ⟨_, _⟩ ⟨rfl, rfl, e⟩
      exact ⟨rfl, rfl, e⟩
  · split_ifs
    · exact .pure ⟨rfl, rfl, rfl⟩
    · rw [up_bind, map_bind]
      refine (simA_bis _ t f a).bind ?_
      rintro ⟨⟨_, ok⟩, _, _, _⟩ ⟨_, _⟩ ⟨rfl, rfl, e⟩
      cases ok
      · exact .pure ⟨rfl, rfl, ‹_›⟩
      · simp only [Bool.not_true, Bool.false_eq_true, if_false, up_bind, map_bind]
        refine (simA_bis ..).bind ?_
        rintro ⟨_, _, _, _⟩ ⟨_, _⟩ ⟨rfl, rfl, e'⟩
        exact .pure ⟨rfl, rfl, e'.trans e⟩
  · rw [up_bind, map_bind]
    refine (simA_bis _ t f a).bind ?_
    rintro ⟨_, _, _, _⟩ ⟨_, _⟩ ⟨rfl, rfl, e⟩
    exact .pure ⟨by simp [Call.ans], rfl, e⟩
  · rename_i k _ _
    cases f.held[k]?.join
    · exact .pure ⟨rfl, rfl, rfl⟩
    · simp only [up_bind, map_bind]
      refine (simA_bis _ t f a).bind ?_
      rintro ⟨⟨_, _⟩, _, g, b⟩ ⟨_, _⟩ ⟨rfl, rfl, e⟩
      exact .pure ⟨by simp [Call.ans, Function.comp_def], rfl, e⟩
  · rename_i j _
    cases f.sessions[j]?.join
    · exact .pure ⟨rfl, rfl, rfl⟩
    · simp only [top_le_iff, ENat.natCast_ne_top, if_false, up_bind, map_bind]
      refine (simA_bis _ t f a).bind ?_
      rintro ⟨⟨_, _⟩, _, g, b⟩ ⟨_, _⟩ ⟨rfl, rfl, e⟩
      dsimp only
      split
      · rename_i e₀; simp only [e₀]; exact .pure ⟨rfl, rfl, ‹_›⟩
      · rename_i e₀; simp only [e₀, Bool.false_eq_true, if_false, Functor.map_map, up_map]
        refine (reads_bis _ _).map ?_
        rintro ys _ rfl
        exact ⟨by simp [Call.ans, List.head?_map], rfl, e⟩

/-! ### Cells from a table -/

abbrev Tb := Log ℕ fun _ => Block
def Fresh (n : ℕ) (L : Tb) : Prop := ∀ m, n ≤ m → L.get m = none

variable (ob hard) in
noncomputable def inl (c : MA ef blank α) (L : Tb) : (ef.model blank).Prog (α × Tb) :=
  serve (fun p L => Comp.coin (ro (unif fun _ => Block) p L)) (via (realEnv ef ob blank hard) c) L

theorem inl_bind (c : MA ef blank α) (f : α → MA ef blank β) (L) :
    inl ob hard (c >>= f) L = inl ob hard c L >>= fun o => inl ob hard (f o.1) o.2 := by
  simp only [inl, via, serve, Comp.subst_bind, Comp.sim_bind]
theorem inl_up (c : (ef.world ob blank).M.Prog α) (L) : inl ob hard (up c) L = (·, L) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query _) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem inl_up' (f : Block → α) (s L) : inl ob hard (f <$> (blk (ef.model blank) s : MA ef blank _)) L =
    (fun x => (f x, L)) <$> Comp.ask (R := SumR (ef.model blank).RE (RX O)) (.inr (.inl s)) := rfl

variable {τ : Type} (k : ∀ q, τ → PMF (SumR (ef.model blank).RE (RX O) q × τ))

variable (ob hard) in
/-- The program on cells from number `n` on, against one that tosses coins. -/
def Sem (n : ℕ) (Φ : ℕ → α → β → Prop) (c : MA ef blank α) (c' : (ef.world ob blank).M.Prog β) : Prop :=
  ∀ L t, Fresh n L → Lift (fun o o' => o.2 = o'.2 ∧ ∃ m, Φ m o.1.1 o'.1 ∧ Fresh m o.1.2) 0
    ((inl ob hard c L).run k t) (c'.run k t)

variable {k}
theorem Sem.bind {γ δ n} {Φ : ℕ → α → β → Prop} {Ψ : ℕ → γ → δ → Prop} {c c' f f'} (h : Sem ob hard k n Φ c c')
    (hf : ∀ m a b, Φ m a b → Sem ob hard k m Ψ (f a) (f' b)) : Sem ob hard k n Ψ (c >>= f) (c' >>= f') := fun L t hL => by
  rw [inl_bind, Comp.run_bind]
  erw [Comp.run_bind]
  refine zero_add (0 : ℝ≥0∞) ▸ (h L t hL).bind ?_
  rintro ⟨⟨a, L'⟩, t'⟩ - ⟨b, _⟩ - ⟨rfl, m, e, fr⟩
  exact hf m a b e L' t' fr
theorem Sem.pure {n} {Φ : ℕ → α → β → Prop} {a b} (h : Φ n a b) : Sem ob hard k n Φ (pure a) (pure b) :=
  fun _ _ hL => .pure ⟨rfl, n, h, hL⟩
theorem Sem.mono {n} {Φ Ψ : ℕ → α → β → Prop} {c c'} (h : Sem ob hard k n Φ c c') (e : ∀ m a b, Φ m a b → Ψ m a b) :
    Sem ob hard k n Ψ c c' := fun L t hL => (h L t hL).mono (fun _ _ ⟨x, m, y, z⟩ => ⟨x, m, e _ _ _ y, z⟩) le_rfl
theorem Sem.sample {γ n} {Φ : ℕ → α → β → Prop} (p : PMF γ) {f f'} (h : ∀ r, Sem ob hard k n Φ (f r) (f' r)) :
    Sem ob hard k n Φ (.sample p f) (.sample p f') := fun L t hL => .bind_same _ fun r _ => h r L t hL
theorem Sem.of_bis {n} {Φ : α → β → Prop} {c c'} (h : Bis Φ c (up c')) :
    Sem ob hard k n (fun m a b => m = n ∧ Φ a b) c c' := fun L t hL => by
  have b : ∀ {d : MA ef blank β}, Bis Φ c d → Bis (fun o o' => Φ o.1 o'.1 ∧ o.2 = o'.2) (inl ob hard c L) (inl ob hard d L) := by
    clear hL h
    intro d h
    induction h generalizing L with
    | pure h => exact .pure ⟨h, rfl⟩
    | query q _ ih =>
      rw [← Comp.ask_bind, ← Comp.ask_bind, inl_bind, inl_bind]
      exact (Bis.refl _).bind fun a _ e => e ▸ ih _ _
    | sample p _ ih => exact .sample p fun r => ih r L
  have := Harden.Bis.lift (b h) k t
  rw [inl_up] at this
  erw [Comp.run_map] at this
  have e : c'.run k t = ((c'.run k t).map fun o => ((o.1, L), o.2)).map fun o => (o.1.1, o.2) := by
    rw [PMF.map_comp]; exact (PMF.map_id _).symm
  rw [e]
  refine .map_right (this.mono_support ?_)
  rintro o - o' ho' ⟨⟨x, y⟩, z⟩
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho'
  exact ⟨z, n, ⟨rfl, x⟩, y ▸ hL⟩

theorem Sem.cell {n m} (hm : m ≤ 136) {γ δ} {Φ : ℕ → γ → δ → Prop} {f : Block → γ} {g : Bytes → δ}
    (h : ∀ r, Φ (n + 1) (f r) (g (first m r))) :
    Sem ob hard k n Φ (f <$> Model.call (RG := EnvR) (.inr n)) (g <$> Comp.coin (bytes m)) := fun L t hL => by
  have e : inl ob hard (f <$> Model.call (M := ef.model blank) (RG := EnvR) (.inr n)) L =
      (fun o => (f o.1, o.2)) <$> Comp.coin (ro (unif fun _ : ℕ => Block) n L) := rfl
  rw [e, ro_of_none _ (hL n le_rfl), ← map_first hm]
  simp only [Comp.map_def, Comp.coin_bind, Comp.run_sample, Comp.run_pure]
  erw [Comp.run_sample]
  rw [PMF.bind_map, PMF.bind_map]
  refine .bind_same _ fun r _ => .pure ⟨rfl, n + 1, h r, fun j hj => ?_⟩
  exact (Log.get_cons_ne (by omega) _ _).trans (hL j (by omega))

theorem tcall_sem (q : Pw.Call ℕ ℕ ℕ) (s : TS ef ob blank X) :
    Sem ob hard k (ctr s) (fun m o o' => o.1 = q.ans toSt o'.1 ∧ forget o.2 = o'.2 ∧ ctr o.2 = m)
      (tcall ef ob blank hard S X ver π false (q.map toSt) s) (hcall hard S X ver q (forget s)) := by
  by_cases hq : ∀ n, q = .rand n → ¬ (s.2.2.2.second ∧ n ≤ 136)
  · exact (Sem.of_bis (tcall_bis q s hq)).mono fun _ _ _ ⟨a, b, c, d⟩ => ⟨b, c, d.trans a.symm⟩
  · push Not at hq
    obtain ⟨n, rfl, h⟩ := hq
    obtain ⟨l, t, f, a⟩ := s
    simp only [Call.map, tcall, hcall, if_pos h]
    exact Sem.cell h.2 fun _ => ⟨rfl, rfl, rfl⟩

theorem nat_sim {γ δ} {m : γ → δ} {c : Hon ℕ ℕ ℕ γ} {c' : Hon ℕ St' ℕ δ} (h : Nat' toSt m c c') (s : TS ef ob blank X) :
    Sem ob hard k (ctr s) (fun n o o' => o.1 = m o'.1 ∧ forget o.2 = o'.2 ∧ ctr o.2 = n)
      (c'.sim (tcall ef ob blank hard S X ver π false) s) (c.sim (hcall hard S X ver) (forget s)) := by
  induction c generalizing c' s with
  | pure a => cases h; exact .pure ⟨rfl, rfl, rfl⟩
  | sample p k ih => obtain ⟨k', rfl, h⟩ := h; exact .sample p fun r => ih r (h r) s
  | query q k ih =>
    obtain ⟨k', rfl, h⟩ := h
    rw [Comp.sim_query, Comp.sim_query]
    refine (tcall_sem q s).bind ?_
    rintro n ⟨x, u⟩ ⟨r, w⟩ ⟨e₁, e₂, e₃⟩
    dsimp only at e₁ e₂ e₃ ⊢
    rw [e₁, ← e₂, ← e₃]
    exact ih r (h r) u

theorem Sem.sim {Q σ σ' : Type} {R : Q → Type} {h : ∀ q, σ → MA ef blank (R q × σ)}
    {h' : ∀ q, σ' → (ef.world ob blank).M.Prog (R q × σ')} (I : ℕ → σ → σ' → Prop)
    (step : ∀ q n s s', I n s s' → Sem ob hard k n (fun m o o' => o.1 = o'.1 ∧ I m o.2 o'.2) (h q s) (h' q s'))
    (c : Comp Q R α) {n s s'} (hs : I n s s') :
    Sem ob hard k n (fun m o o' => o.1 = o'.1 ∧ I m o.2 o'.2) (c.sim h s) (c.sim h' s') := by
  induction c generalizing n s s' with
  | pure a => exact .pure ⟨rfl, hs⟩
  | query q f ih => exact (step q n s s' hs).bind fun m a b e => by rw [e.1]; exact ih _ e.2
  | sample p f ih => exact .sample p fun r => ih r hs

theorem nat_all (b) (q : Op) (s : Site ℕ ℕ ℕ) : Nat' toSt (Prod.map id (Site.by toSt))
    (Site.step shape rates b q s) (Site.step shape rates b q (s.by toSt)) := by
  by_cases hq : q.plain
  · exact nat_step shape rates b q hq s
  cases q
  case key =>
    refine ⟨_, rfl, fun r => ?_⟩
    rcases r with _ | ⟨sk, pk, kref⟩
    · rfl
    refine ⟨_, rfl, fun r => ?_⟩
    cases r <;> exact congrArg Comp.pure (by simp [Site.map, Call.ans])
  case load =>
    refine ⟨_, rfl, fun r => ?_⟩
    cases r <;> exact congrArg Comp.pure (by simp [Site.map, Call.ans])
  all_goals exact (hq trivial).elim

theorem before_ctr (q s f a) : (before shape π false q s f a).ctr = a.ctr := by
  have x : ∀ k t, (exposeAt π false f k t a).ctr = a.ctr := fun k t => by unfold exposeAt; split <;> rfl
  cases q <;> simp only [before]
  case steal i => cases s.made[i]? <;> [rfl; (simp only [Option.elim]; split_ifs <;> simp [x])]
  all_goals split <;> (try split_ifs) <;> simp [x]

theorem after_eq (q s s') (u : TS ef ob blank X) : forget (after ef ob blank X π false q s s' u) = forget u ∧
    ctr (after ef ob blank X π false q s s' u) = ctr u := by
  unfold after
  split
  iterate 2
    split
    · split_ifs <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

theorem Sem.map {γ δ n} {Φ : ℕ → α → β → Prop} {Ψ : ℕ → γ → δ → Prop} {c c'} {f : α → γ} {g : β → δ}
    (h : Sem ob hard k n Φ c c') (e : ∀ m a b, Φ m a b → Ψ m (f a) (g b)) : Sem ob hard k n Ψ (f <$> c) (g <$> c') :=
  h.bind fun m a b x => .pure (e m a b x)

variable {A : Adv M Leak Op Op.Ans α} {b : Bool}

theorem top_sem (hk : ∀ s t, ∃ x, k (.inr (.inl s)) t = PMF.pure (x, t)) (win : ∀ {K St SK}, α → Site K St SK → Prop) :
    Sem ob hard k 0 (fun m o o' => o.1 = o'.1 ∧ o.2.1 = o'.2.1.by toSt ∧ forget o.2.2 = o'.2.2 ∧ ctr o.2.2 = m)
      (top ef ob blank hard S X ver shape rates π false b A) (hybProg hard S X ver (raid shape rates b win) A) := by
  refine Sem.sim (h' := hybStep hard S X ver (raid shape rates b win))
    (fun m (x : GS ef ob blank X) (y : Site ℕ ℕ ℕ × HS X) => x.1 = y.1.by toSt ∧ forget x.2 = y.2 ∧ ctr x.2 = m)
    ?_ A (s' := ({}, [], X.init, {})) ⟨rfl, rfl, rfl⟩
  intro q n ⟨_, l, u, f, a⟩ ⟨s, _⟩ ⟨e₁, e₂, e₃⟩
  dsimp only at e₁ e₂ e₃
  subst e₁ e₂ e₃
  rcases q with q | q | q
  · refine (Sem.of_bis (simA_bis (π := π) (.inl q) u f a)).map ?_
    rintro _ ⟨_, _, _, _⟩ ⟨_, _⟩ ⟨rfl, rfl, rfl, e⟩
    exact ⟨rfl, rfl, rfl, e⟩
  · simp only [tstep, hybStep, Bool.false_eq_true, if_false]
    have h := nat_sim (k := k) (hard := hard) (S := S) (ver := ver) (π := π)
      (nat_all (shape := shape) (rates := rates) b q s) (l, u, f, before shape π false q (s.by toSt) f a)
    rw [show ctr (l, u, f, before shape π false q (s.by toSt) f a) = ctr (l, u, f, a) from before_ctr ..] at h
    refine h.bind ?_
    rintro m ⟨_, w⟩ ⟨⟨r, s'⟩, _⟩ ⟨d₁, d₂, d₃⟩
    dsimp only at d₁ d₂ d₃
    subst d₁ d₂ d₃
    obtain ⟨e₁, e₂⟩ := after_eq (π := π) q (s.by toSt) (s'.by toSt) w
    simp only [Prod.map, id, drawn]
    split
    · intro L t hL
      obtain ⟨x, hx⟩ := hk (domain ++ frame "input" [_]) t
      rw [Functor.map_map]
      erw [inl_up', Comp.run_map, Comp.run_ask, hx, PMF.pure_map]
      exact .pure ⟨rfl, _, ⟨rfl, rfl, e₁, e₂⟩, hL⟩
    · exact .pure ⟨rfl, rfl, e₁, e₂⟩
  · exact .pure ⟨rfl, rfl, rfl, rfl⟩

end LogEq
open LogEq
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Harden.Par} {A : Adv M Leak Op Op.Ans α} {b : Bool}

theorem logd_eq (win : ∀ {K St SK}, α → Site K St SK → Prop) :
    ((ef.world ob blank).M.run (hybProg hard S X ver (raid shape rates b win) A)).map
      (fun o => (o.1, o.2.1.view, o.2.1.failed)) =
      (runReal ef ob blank hard (top ef ob blank hard S X ver shape rates π false b A)).map
        fun o => (o.1, o.2.1.view, o.2.1.failed) := by
  have e : ∀ {γ} (c d : (ef.model blank).Prog γ), (∀ ω : Fns O fun _ : Empty => Unit,
      (c.run (fun q => ef.stepAt blank ω (.inl q)) ef.t₀).map Prod.fst =
        (d.run (fun q => ef.stepAt blank ω (.inl q)) ef.t₀).map Prod.fst) →
      (ef.model blank).run c = (ef.model blank).run d := fun c d h => by
    rw [← runP_alone (RP := fun _ : Empty => Unit), ← runP_alone (RP := fun _ : Empty => Unit)]
    refine runP_congr fun ω => ?_
    simpa [Effect.ev, alone, Comp.run_subst] using h ω
  rw [runReal, runP, ← Model.run_map', ← Model.run_map']
  refine e _ _ fun ω => ?_
  erw [Comp.run_map, Comp.run_map, Comp.run_map, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  refine (close_zero ((top_sem (k := fun q => ef.stepAt blank ω (.inl q)) (fun s t => ⟨ω (.inl (.inl s)), by
    simp [Effect.stepAt, Effect.lower, PMF.pure_map]⟩) win [] _ fun _ _ => rfl).close ?_)).symm
  rintro ⟨⟨⟨_, _, _⟩, _⟩, _⟩ ⟨⟨_, s, _⟩, _⟩ ⟨-, _, ⟨d₁, d₂, -⟩, -⟩
  dsimp only at d₁ d₂
  subst d₁ d₂
  have (s : Site ℕ ℕ ℕ) : (s.by toSt).view = s.view := by simp [Site.view, Site.by, Site.map]
  exact Prod.ext rfl (Prod.ext (this s) rfl)

end Sylvanite.Pw.Raid
