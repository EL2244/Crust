import Proof.ManyKeys.Descent
import Proof.ManyKeys.Rare
/-! The classical bound of Appendix G: the three steps, for all keys at once. -/
open Sylvanite Classical ENNReal Function
noncomputable section
namespace Upgrade.ManyKeys
open Key Key.Cells Scheme
variable {V U : Type} {K : U → Key V}

abbrev St (K : U → Key V) := ∀ u, (K u).Past
abbrev Om (K : U → Key V) := ∀ u, (K u).Cells
def step (s : St K) (q : Call K) (a : Answer K q) : St K := update s q.1 (⟨q.2, a⟩ :: s q.1)
def lift (f : ∀ u, (K u).Past → ∀ c, (K u).Answer c) (s : St K) (q : Call K) : Answer K q := f q.1 (s q.1) q.2
theorem step_all {P : ∀ u, (K u).Past → Prop} {s q a} :
    (∀ u, P u (step s q a u)) ↔ P q.1 (⟨q.2, a⟩ :: s q.1) ∧ ∀ u ≠ q.1, P u (s u) := forall_update_iff s P
theorem all_split {P : U → Prop} (v) : (∀ u, P u) ↔ P v ∧ ∀ u ≠ v, P u :=
  ⟨fun h => ⟨h v, fun u _ => h u⟩, fun h u => if e : u = v then e ▸ h.1 else h.2 u e⟩
theorem cost_eq (q : Call K) : cost q = weight q.2 := by obtain ⟨u, c⟩ := q; cases c <;> rfl

theorem many_bad [Finite U] [Finite V] [Inhabited V] {α} (ans : ∀ u, (K u).Cells → (K u).Past → ∀ c, (K u).Answer c)
    (bad : ∀ u, (K u).Cells → (K u).Past → (K u).Call → Prop) (rel : ∀ u, (K u).Past → (K u).Cells → (K u).Cells → Prop)
    (lam : ∀ u, (K u).Cells → ℝ≥0∞) (Λ : Om K → ℝ≥0∞) (le : ∀ ω u, lam u (ω u) ≤ Λ ω) (eqv : ∀ u s, Equivalence (rel u s))
    (anti : ∀ u s e x y, rel u (e :: s) x y → rel u s x y) (ind : ∀ u s c a b, rel u (⟨c, a⟩ :: s) = rel u (⟨c, b⟩ :: s))
    (same : ∀ u s c a x y, rel u (⟨c, a⟩ :: s) x y → Ok (bad u x) (⟨c, a⟩ :: s) → Ok (bad u y) (⟨c, a⟩ :: s) →
      ans u x s c = ans u y s c)
    (rare : ∀ u s c (g : (K u).Cells → ℝ≥0∞), (∀ x y, rel u s x y → g x = g y) →
      Ex (uniform _) (fun ω => if Ok (bad u ω) s ∧ bad u ω s c then g ω else 0) ≤ weight c * Ex (uniform _) fun ω => g ω * lam u ω)
    {c : Comp (Call K) (Answer K) α} {n : ℕ} (hc : c.Cost cost n) :
    Ex (uniform (Om K)) (fun ω => ev step (lift fun u => ans u (ω u)) c (fun _ => [])
      fun o => if ∀ u, Ok (bad u (ω u)) (o.2 u) then 0 else 1) ≤ n * Ex (uniform _) Λ := by
  have := bad_le (step := step) (uniform (Om K)) (fun ω => lift fun u => ans u (ω u)) (fun ω s => ∀ u, Ok (bad u (ω u)) (s u))
    (fun ω s q => bad q.1 (ω q.1) (s q.1) q.2) (fun s x y => ∀ u, rel u (s u) (x u) (y u)) cost Λ
    (fun s => ⟨fun x u => (eqv ..).refl _, fun h u => (eqv ..).symm (h u), fun h g u => (eqv ..).trans (h u) (g u)⟩)
    (fun ω s q a => by
      rw [step_all (P := fun u s => Ok (bad u (ω u)) s), all_split (P := fun u => Ok (bad u (ω u)) (s u)) q.1, Ok]; tauto)
    (fun s q a x y h => by
      rw [step_all (P := fun u s => rel u s (x u) (y u))] at h
      exact (all_split q.1).2 ⟨anti _ _ _ _ _ h.1, h.2⟩)
    (fun s q a b => funext₂ fun x y => by simp only [step_all (P := fun u s => rel u s (x u) (y u)), ind _ _ _ a b])
    (fun s q a x y h ox oy => same _ _ _ a _ _ ((step_all (P := fun u s => rel u s (x u) (y u))).1 h).1
      ((step_all (P := fun u s => Ok (bad u (x u)) s)).1 ox).1 ((step_all (P := fun u s => Ok (bad u (y u)) s)).1 oy).1)
    (fun s q g hg => ?_) hc (fun _ => []) (fun _ => 1) fun _ _ _ => rfl
  · simpa [Ok] using this
  rw [ex_update q.1, ex_update q.1 fun ω => g ω * Λ ω, ← ex_mul, cost_eq]
  refine ex_le _ fun ω => le_trans (ex_le _ fun v => ?_) ((rare q.1 (s q.1) q.2 (fun v => g (update ω q.1 v))
    fun x y r => hg _ _ fun u => ?_).trans ?_)
  · split_ifs with a b
    exacts [le_rfl, (b (by simpa using And.intro (a.1 q.1) a.2)).elim, zero_le, le_rfl]
  · by_cases e : u = q.1
    · subst e; simpa using r
    · simpa [update_of_ne e] using (eqv ..).refl _
  · gcongr
    refine ex_le _ fun v => ?_
    gcongr; simpa using le (update ω q.1 v) q.1

section
variable {K : Key V} [Nonempty K.Draw] {ω : K.Cells} {s s' : K.Past}
omit [Nonempty K.Draw] in
theorem Key.Ok.suffix {bad : K.Past → K.Call → Prop} (h : Ok bad s) (k : s' <:+ s) : Ok bad s' := by
  obtain ⟨l, rfl⟩ := k
  induction l with
  | nil => exact h
  | cons e l ih => exact ih h.1
theorem good_cons {α e} {c : Comp K.In K.toScheme.Out α} {a} (n : (∀ m, e.1 ≠ .signL m) ∧ ∀ p m, e.1 ≠ .signF p m)
    (h : Good ω (e :: s) c a) : Good ω s c a := by
  have h1 : slotL (e :: s) = slotL s := funext fun m => by simp [slotL, n.1]
  have h2 : SlotF (e :: s) = SlotF s := funext₂ fun p m => by simp [SlotF, n.2]
  have a : (fun i => ω.ansI (e :: s) (.query i)) = fun i => ω.ansI s (.query i) :=
    funext fun i => by cases i <;> simp only [ansI, h1]
  have b : ω.BadAt (e :: s) = ω.BadAt s := funext fun i => by cases i <;> simp only [BadAt, h1, h2]
  simpa only [Good, a, b] using h
end

variable [∀ u, Nonempty (K u).Draw]
theorem tail {α} (ω : Om K) (u : U) (c : Comp (K u).In (K u).toScheme.Out α) (s : St K) {F G : α × St K → ℝ≥0∞}
    (h : ∀ a s', s u <:+ s' u → (Ok (ω u).Bad₂ (s' u) → ¬ Demanded (s' u) → Good (ω u) (s u) c a) → F (a, s') ≤ G (a, s')) :
    ev step (lift fun u => (ω u).ansT) (c.subst fun i => Comp.ask (R := Answer K) ⟨u, .query i⟩) s F ≤
      ev step (lift fun u => (ω u).ansT) (c.subst fun i => Comp.ask (R := Answer K) ⟨u, .query i⟩) s G := by
  induction c generalizing s with
  | pure a => simp only [Comp.subst, ev_pure]; exact h a s List.suffix_rfl fun _ _ => .pure a
  | sample p k ih =>
    simp only [Comp.subst, ev_sample]
    exact ex_le _ fun b => ih b s fun a s' x y => h a s' x fun o d => .sample b (y o d)
  | query i k ih =>
    refine (ev_query ..).trans_le (le_of_le_of_eq ?_ (ev_query ..).symm)
    refine ih _ _ fun a s' x y => ?_
    simp only [step, update_self] at x y
    refine h a s' ((List.suffix_cons ..).trans x) fun o d => ?_
    have o' := o.suffix x
    have d' := fun k => d (Demanded.suffix k x)
    refine .query (fun b => o'.2 ⟨fun k => d' (dem_cons.2 (.inr k)), i, rfl, b⟩) ?_
    rw [← ansT_eq o' d']
    exact good_cons (by simp) (y o d)

variable [Inhabited V]
/-- When the digests are drawn in advance, a win needs a bad query. -/
theorem no_win (ω : Om K) (A : Attacker K) :
    ev step (lift fun u => (ω u).ansT) (play A) (fun _ => []) (fun o => if Wins o then 1 else 0) ≤
      ev step (lift fun u => (ω u).ansT) (play A) (fun _ => []) fun o => if ∀ u, Ok (ω u).Bad₂ (o.2 u) then 0 else 1 := by
  unfold play
  rw [ev_bind, ev_bind]
  refine ev_congr_inv (fun s => ∀ u, Kept (ω u) (s u)) (fun s q h => (step_all (P := fun u s => Kept (ω u) s) (s := s)).2
    ⟨(h _).cons _, fun u _ => h u⟩) ?_ _ (fun _ => []) fun u => show Kept (ω u) [] from fun _ _ =>
      ⟨fun _ _ h => (by cases h), fun _ _ h => False.elim h⟩
  rintro ⟨⟨u, m, σ⟩, s⟩ kept
  simp only [check, Comp.ask_bind, ev_query]
  rw [ev_bind, ev_bind]
  refine tail ω u _ _ fun a s' x y => ?_
  refine (ev_pure ..).trans_le (le_of_le_of_eq ?_ (ev_pure ..).symm)
  split_ifs with w o
  · obtain ⟨rfl, d, n⟩ := w
    simp only [step, update_self] at x y
    have x' := (List.suffix_cons ..).trans x
    have g := good_cons (by simp) (y (o u) d)
    rw [show lift (fun u => (ω u).ansT) s ⟨u, .pub⟩ = (ω u).roots from ansT_eq ((o u).suffix x) fun k => d (k.suffix x)] at g
    exact (n ((issued (kept u) ((o u).suffix x') (fun k => d (k.suffix x')) g).imp
      (fun ⟨b, h⟩ => ⟨b, x'.subset h⟩) fun ⟨b, h⟩ => ⟨b, x'.subset h⟩)).elim
  exacts [le_rfl, le_rfl, zero_le]

omit [Inhabited V] [∀ u, Nonempty (K u).Draw] in
theorem drawn [Finite U] [Finite V] [Inhabited V] {α} (c : Comp (Call K) (Answer K) α) (F : α × St K → ℝ≥0∞) :
    Ex (uniform (Om K)) (fun ω => ev step (lift fun u => (ω u).ansN) c (fun _ => []) F) =
      Ex (uniform (Om K)) fun ω => ev step (lift fun u => (ω u).ansT) c (fun _ => []) F := by
  have := moved (step := step) (F := F) (uniform (Om K)) (fun ω => lift fun u => (ω u).ansN) (fun s ω u => eff (s u) (ω u))
    (fun s q ω => update (fun u => eff (s u) (ω u)) q.1 (swap (s q.1) q.2 (eff (s q.1) (ω q.1))))
    (fun s x y => ∀ u, RelA (s u) (x u) (y u))
    (fun s f => ex_inj (f := fun (ω : Om K) u => eff (s u) (ω u)) (fun x y h => funext fun u => eff_inj _ (congrFun h u)) f)
    (fun s q a => funext₂ fun ω u => by
      by_cases e : u = q.1
      · subst e; simp only [step, update_self, eff]
      · simp only [step, update_of_ne e])
    (fun s q a x y h => by
      rw [step_all (P := fun u s => RelA s (x u) (y u))] at h
      exact ⟨(all_split q.1).2 ⟨h.1.anti, h.2⟩, h.1.same⟩)
    (fun s q ω u => by
      by_cases e : u = q.1
      · subst e; simp only [update_self]; exact fresh ..
      · simp only [update_of_ne e]; exact fresh .pub _)
    c (fun _ => []) (fun _ => 1) fun _ _ _ => rfl
  simp only [one_mul, lift, update_self] at this
  exact this

theorem many_keys [Fintype V] [Finite U] (A : Attacker K) (q : ℕ)
    (h : ∀ u, Fintype.card V ≤ Fintype.card (K u).RF ∧ Fintype.card V ≤ Fintype.card (K u).DF) (hc : (play A).Cost cost q) :
    Pr (game A) Wins ≤ q * (sigma K + eps K) + Pr (game A) Abandons := by
  have real : ∀ E, Pr (game A) E = Ex (uniform (Om K)) fun ω =>
      ev step (lift fun u => answer (ω u).world) (play A) (fun _ => []) fun o => if E o then 1 else 0 := fun E => by
    rw [(Proj.pi fun u => proj_world).ex fun w => ev step (lift fun u => answer (w u)) (play A) (fun _ => []) _, game, pr_bind_ex]
    exact ex_congr _ fun w _ => pr_eq_ex ..
  have one := many_bad (fun u ω => answer ω.world) (fun u => Bad₁) (fun u _ x y => x.world = y.world) _ (fun _ => sigma K)
    (fun _ u => le_iSup (fun u => ⨆ _ : (∃ d, (K u).Usable d) ∧ ∃ d, ¬ (K u).Usable d, (Fintype.card (K u).RL : ℝ≥0∞)⁻¹) u)
    (fun _ _ => ⟨fun _ => rfl, .symm, .trans⟩) (fun _ _ _ _ _ => id) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ e _ _ => by rw [e])
    (fun u s c g hg => le_trans (ex_le _ fun ω => by split_ifs with a b; exacts [le_rfl, (b a.2).elim, zero_le, le_rfl])
      (rare₁ s c g hg)) hc
  have two := many_bad (fun u => ansT) (fun u => Bad₂) (fun u => RelB) _
    (fun ω => max (2 / (Fintype.card V : ℝ≥0∞)) (⨆ u, exposure (ω u).draw))
    (fun ω u => max_le_max_left _ (le_iSup (fun u => exposure (ω u).draw) u)) (fun _ => relB_eqv)
    (fun _ _ _ _ _ => RelB.anti) (fun _ _ _ => relB_ind) (fun _ _ _ _ _ _ => RelB.same) (fun u => rare₂ (h u).1 (h u).2) hc
  rw [(Proj.pi fun u => proj_draw).ex fun D => max (2 / (Fintype.card V : ℝ≥0∞)) (⨆ u, exposure (D u))] at two
  rw [ex_const] at one
  rw [real, real, mul_add, add_right_comm]
  refine le_trans ?_ (add_le_add (add_le_add_left one _) ((ex_le _ fun ω => no_win ω A).trans two))
  rw [← drawn, ← ex_add, ← ex_add]
  refine ex_le _ fun ω => le_trans ?_ (add_le_add_right (until_le (ans := lift fun u => answer (ω u).world) _
    (fun s => ∀ u, Ok (ω u).Bad₁ (s u) ∧ ¬ Abandoned (s u)) (fun s q a i => ?_) (fun s q i => ?_) _ _) _)
  · simp only [ev, ← ex_add]
    refine ex_le _ fun o => ?_
    by_cases a : ∀ u, Ok (ω u).Bad₁ (o.2 u)
    · by_cases b : Abandons o
      · rw [ite_eq_left b]; exact le_add_right (le_add_left (by split_ifs <;> simp))
      · rw [ite_eq_left (c := ∀ u, _ ∧ _) fun u => ⟨a u, fun k => b ⟨u, k⟩⟩]; exact le_add_self
    · rw [ite_eq_right a]; exact le_add_right (le_add_right (by split_ifs <;> simp))
  · rw [step_all (P := fun u s => Ok (ω u).Bad₁ s ∧ ¬ Abandoned s)] at i
    exact (all_split q.1).2 ⟨⟨i.1.1.1, fun ⟨m, σ, k⟩ => i.1.2 ⟨m, σ, List.mem_cons_of_mem _ k⟩⟩, i.2⟩
  · rw [step_all (P := fun u s => Ok (ω u).Bad₁ s ∧ ¬ Abandoned s)] at i
    exact same₁ _ _ _ i.1.1.2 i.1.2

end Upgrade.ManyKeys
