import Model.PP.ValEq
set_option linter.unusedSectionVars false
namespace E2E.PP.Val
open MM.Index hiding nA base
open Lean.Grind MM MM.Packed MM.Packed.Lay MM.Packed.Layout Classical

variable {F E : Type} [Field F] [Field E] {ι : Type} [DecidableEq ι] {T : Task} (L : Layout F E ι T)

structure Shape : Prop where
  rm : ∀ i, L.rm i ≤ 10
  msk : ∀ i, L.SpecOk (L.rm i) (L.msk i)
  mxd : ∀ p, L.SpecOk 5 (L.mxd p)
  non : ∀ p, L.SpecOk 6 (L.non p)
  fin : ∀ j, L.SpecOk 11 (L.fin j)
  inv : L.c0 * (2 : F) ^ 8 = 1
  live : T.Live L.live
  usp : ∀ t, ∀ p ∈ L.usp t, ∀ x ∈ p.1 ++ p.2, match x.2 with | .nc p g => p < T.b ∧ g < T.κ | .sh j => j < 3840

def I (τ : Nat → Nat → F) (r : Nat) (x : Atom) (g : Nat) : F := ideal T.c L.msk L.mxd τ r x g
def clear (τ : Nat → Nat → F) (r : Nat) (s : RelSpec F) (g : Nat) : F := evalS (fun z => τ z g) (fun x => I L τ r x g) s
def wat (b : Nat → F) : WAtom → F | .nc p g => ncV L b p g | .sh j => b (oS T + j)

theorem uV_eq (b : Nat → F) (t : Nat) : uV L b t = lsum (L.usp t) fun p =>
    lsum p.1 (fun x => x.1 * wat L b x.2) * lsum p.2 fun x => x.1 * wat L b x.2 := by
  have w : ∀ l, (L.wform l).fn (fun n _ => b n) 0 = lsum l fun x => x.1 * wat L b x.2 := fun l => by
    simp only [wform, Aff.fn, lsum_flatMap, Semiring.add_zero]
    refine lsum_congr fun x _ => ?_
    cases x.2 <;> simp only [watom, wat, ncV, lsum_cons, lsum_nil] <;> grind
  show lsum ((L.usp t).map _) _ = _
  rw [lsum_map]; exact lsum_congr fun p _ => by rw [← w, ← w]

variable {L} (h : Shape L)
include h

theorem uV_congr {b b' : Nat → F} (e1 : ∀ p g, p < T.b → g < T.κ → ncV L b' p g = ncV L b p g)
    (e2 : ∀ j, j < 3840 → b' (oS T + j) = b (oS T + j)) (t : Nat) : uV L b' t = uV L b t := by
  have w : ∀ p ∈ L.usp t, ∀ x ∈ p.1 ++ p.2, wat L b' x.2 = wat L b x.2 := fun p hp x hx => by
    have := h.usp t p hp x hx
    revert this; cases x.2 <;> intro this
    · exact e1 _ _ this.1 this.2
    · exact e2 _ this
  rw [uV_eq, uV_eq]
  exact lsum_congr fun p hp => by
    rw [lsum_congr fun x hx => by rw [w p hp x (List.mem_append_left _ hx)],
      lsum_congr (l := p.2) fun x hx => by rw [w p hp x (List.mem_append_right _ hx)]]

theorem I_stable (τ : Nat → Nat → F) (r : Nat) : ∀ r', r ≤ r' → ∀ x, L.AtomOk r x → ∀ g, I L τ r x g = I L τ r' x g := by
  unfold I
  induction r with
  | zero => intro _ _ a ha; cases a <;> exact absurd ha.2 (Nat.not_lt_zero _)
  | succ r ih =>
    intro r' hr a ha g
    obtain ⟨r', rfl⟩ : ∃ s, r' = s + 1 := ⟨r' - 1, by omega⟩
    cases a with
    | res i => exact evalS_congr (h.msk i) (fun _ _ => rfl) fun a e => ih r' (by omega) a (e.mono (Nat.le_of_lt_succ ha.2)) g
    | mres p =>
      simp only [ideal]
      congr 1
      funext e
      exact evalS_congr (h.mxd _) (fun _ _ => rfl) fun a e' => ih r' (by omega) a (e'.mono (Nat.le_of_lt_succ ha.2)) _

theorem I_congr {τ τ' : Nat → Nat → F} (e : ∀ z g, z < T.R → g < T.κ → τ z g = τ' z g) (r : Nat) :
    ∀ x, L.AtomOk r x → ∀ g, g < T.κ → I L τ r x g = I L τ' r x g := by
  unfold I
  induction r with
  | zero => intro _ _ _ _; rfl
  | succ r ih =>
    intro x hx g hg
    cases x with
    | res i => exact evalS_congr (h.msk i) (fun t ht => e _ _ ((h.msk i).1 t ht) hg) fun a y => ih a (y.mono (Nat.le_of_lt_succ hx.2)) g hg
    | mres p =>
      simp only [ideal]
      refine mix_congr cover' _ (fun y hy => ?_) (divmod_lt (Nat.mod_lt _ T.c_pos) hg)
      have h2 : y / T.c < T.κ := div_lt_of_lt_mul' hy
      exact evalS_congr (h.mxd _) (fun t ht => e _ _ ((h.mxd _).1 t ht) h2) fun a z => ih a (z.mono (Nat.le_of_lt_succ hx.2)) _ h2
theorem clear_congr {τ τ' : Nat → Nat → F} (e : ∀ z g, z < T.R → g < T.κ → τ z g = τ' z g) {r : Nat} {s : RelSpec F}
    (hs : L.SpecOk r s) {g : Nat} (hg : g < T.κ) : clear L τ r s g = clear L τ' r s g :=
  evalS_congr hs (fun t ht => e _ _ (hs.1 t ht) hg) fun x hx => I_congr h e r x hx g hg

omit h in
theorem unit_lt' {p : Nat} (hp : p < T.b) (y : Nat) : T.c * (p / T.c) + y % T.c < T.b := by
  have hu : p / T.c < 15 * T.K := div_lt_of_lt_mul' (T.b_eqc ▸ hp)
  rw [T.b_eqc]; exact divmod_lt (Nat.mod_lt _ T.c_pos) hu

variable {a a' : Nat → Nat → F} {b b' : Nat → F}
theorem av_ideal (e : Eqs L a b) (r : Nat) : ∀ x, L.AtomOk r x → ∀ g, g < T.κ → av T a g x = I L (sg T a) r x g := by
  unfold I
  induction r with
  | zero => intro a ha; cases a <;> exact absurd ha.2 (Nat.not_lt_zero _)
  | succ r ih =>
    intro x hx g hg
    cases x with
    | res i =>
      rw [← e.msk i hx.1 g hg]
      exact evalS_congr (h.msk i) (fun _ _ => rfl) fun y hy => ih y (hy.mono (Nat.le_of_lt_succ hx.2)) g hg
    | mres p =>
      have hr : p % T.c < T.c := Nat.mod_lt _ T.c_pos
      simp only [ideal]
      rw [mix_congr cover' 1 (b := mix 8 L.c0 (unitAt T a (p / T.c))) (fun y hy => ?_) (divmod_lt hr hg),
        mix_mix _ _ _ (by have := h.inv; grind)]
      · simp only [unitAt, divmod_div _ hr, divmod_mod _ hr, Nat.div_add_mod]
      · have h1 : y % T.c < T.c := Nat.mod_lt _ T.c_pos
        have h2 : y / T.c < T.κ := div_lt_of_lt_mul' hy
        have := e.mxd _ (unit_lt' hx.1 y) _ h2
        rw [divmod_div _ h1, divmod_mod _ h1, Nat.div_add_mod] at this
        rw [← this]
        exact (evalS_congr (h.mxd _) (fun _ _ => rfl) fun z hz => ih z (hz.mono (Nat.le_of_lt_succ hx.2)) _ h2).symm
theorem rel_clear (e : Eqs L a b) {r : Nat} {s : RelSpec F} (hs : L.SpecOk r s) {g : Nat} (hg : g < T.κ) :
    rel T a s g = clear L (sg T a) r s g := evalS_congr hs (fun _ _ => rfl) fun x hx => av_ideal h e r x hx g hg
omit h in
theorem sg_sq (e : Eqs L a b) {n g : Nat} (hn : n < T.R) (hg : g < T.κ) :
    sg T a n g * sg T a n g = 1 ∧ a (isrc T n) g = sg T a n g * a (iρ T n) g := by
  have := e.sq n hn g hg; have := e.inv n hn g hg; unfold sg; constructor <;> grind

theorem of_ideal {τ : Nat → Nat → F} (e1 : ∀ z g, z < T.R → g < T.κ → sg T a z g = τ z g)
    (e2 : ∀ x, L.AtomOk 11 x → ∀ g, g < T.κ → av T a g x = I L τ 11 x g) :
    (∀ r s g, r ≤ 11 → L.SpecOk r s → g < T.κ → rel T a s g = clear L τ r s g) ∧
    (∀ i, i < PM T → ∀ g, g < T.κ → rel T a (L.msk i) g = av T a g (.res i)) ∧
    ∀ p, p < T.b → ∀ g, g < T.κ → rel T a (L.mxd p) g = mix 8 L.c0 (unitAt T a (p / T.c)) (T.c * g + p % T.c) := by
  have k : ∀ r r' s g, r ≤ r' → r' ≤ 11 → L.SpecOk r s → g < T.κ → rel T a s g = clear L τ r' s g := fun r r' s g h1 h2 hs hg =>
    evalS_congr hs (fun t ht => e1 _ _ (hs.1 t ht) hg) fun x hx => by
      rw [e2 x (hx.mono (by omega)) g hg, ← I_stable h τ r' 11 h2 x (hx.mono h1)]
  refine ⟨fun r s g hr => k r r s g (Nat.le_refl _) hr, fun i hi g hg => ?_, fun p hp g hg => ?_⟩
  · rw [k _ 10 _ g (h.rm i) (by omega) (h.msk i) hg, e2 (.res i) ⟨hi, by have := h.rm i; omega⟩ g hg]; rfl
  · have hr : p % T.c < T.c := Nat.mod_lt _ T.c_pos
    rw [mix_congr cover' L.c0 (b := mix 8 1 fun y => clear L τ 10 (L.mxd (T.c * (p / T.c) + y % T.c)) (y / T.c))
      (fun y hy => ?_) (divmod_lt hr hg), mix_mix _ _ _ (by have := h.inv; grind), divmod_div _ hr, divmod_mod _ hr,
      Nat.div_add_mod, k 5 10 _ g (by omega) (by omega) (h.mxd p) hg]
    have h1 : y % T.c < T.c := Nat.mod_lt _ T.c_pos
    rw [unitAt, e2 (.mres _) ⟨unit_lt' hp y, by omega⟩ _ (div_lt_of_lt_mul' hy)]
    simp only [I, ideal, clear, divmod_div _ h1, divmod_mod _ h1, Nat.div_add_mod]

omit h in
theorem places (T : Task) : oU T = oS T + 3840 ∧ (oX T = oU T + 648 * T.K ∧ oE T = oX T + nExt T.K T.w) ∧ oE T ≤ baseW T ∧ nW T = baseW T + T.κ * T.b ∧
    base T + 12 = T.n0 ∧ T.n0 = T.wd * T.nmx + T.R + PM T + 36 ∧ oS T = T.wd * T.κ * T.nun := by
  have := baseW_eq (T := T)
  refine ⟨rfl, ⟨rfl, rfl⟩, by omega, rfl, ?_, by simp only [Task.n0, PM], rfl⟩
  simp only [base, Task.n0]; omega
theorem un6_lt {p g : Nat} (hp : p < T.b) (hg : g < T.κ) : T.un (T.n6 L.live p) g < oS T :=
  T.un_lt (by have := T.n6_lt h.live hp; have := T.nun_cover; omega) hg
omit h in
theorem un11_lt {j g : Nat} (h1 : 2 * T.G ≤ j) (h2 : j < 248 * T.G) (hg : g < T.κ) : T.un (T.n11 j) g < oS T :=
  T.un_lt (n11_lt' h1 h2) hg

theorem unique (e : Eqs L a b) (e' : Eqs L a' b') (rS : ∀ n, base T ≤ n → n < nS T → a' n = a n)
    (rW : ∀ n, baseW T ≤ n → n < nW T → b' n = b n) (s : ∀ z g, z < T.R → g < T.κ → sg T a' z g = sg T a z g)
    (sh : ∀ j, j < 3840 → b' (oS T + j) = b (oS T + j))
    (fS : ∀ n g, n < T.wd * T.nmx → (∀ p, p < T.b → T.mx p ≠ n) → g < T.κ → a' n g = a n g)
    (fW : ∀ n, n < oS T → (∀ r j g, T.IsUnp r j → g < T.κ → T.un (T.unp L.live r j) g ≠ n) → b' n = b n) :
    (∀ n g, n < T.n0 - 36 → g < T.κ → a' n g = a n g) ∧ ∀ n, n < oX T → b' n = b n := by
  have pl := places T
  have av' : ∀ x, L.AtomOk 11 x → ∀ g, g < T.κ → av T a' g x = av T a g x := fun x hx g hg => by
    rw [av_ideal h e' 11 x hx g hg, av_ideal h e 11 x hx g hg, I_congr h s 11 x hx g hg]
  have rl : ∀ r t, L.SpecOk r t → ∀ g, g < T.κ → rel T a' t g = rel T a t g := fun r t ht g hg => by
    rw [rel_clear h e' ht hg, rel_clear h e ht hg, clear_congr h s ht hg]
  have nc : ∀ p g, p < T.b → g < T.κ → ncV L b' p g = ncV L b p g := fun p g hp hg => by
    rw [← e'.non p hp g hg, ← e.non p hp g hg, rl 6 _ (h.non p) g hg]
  have c : ∀ x y x' y' : F, x' + y' = x + y → y' = y → x' = x := fun _ _ _ _ _ _ => by grind
  refine ⟨fun n g hn hg => ?_, fun n hn => ?_⟩
  · by_cases c1 : n < T.wd * T.nmx
    · by_cases c2 : ∃ p, p < T.b ∧ T.mx p = n
      · obtain ⟨p, hp, rfl⟩ := c2
        have x := idx (PM_pos (T := T)) hp (R_pos (T := T))
        exact c _ _ _ _ (av' (.mres p) ⟨hp, by omega⟩ g hg) (congrFun (rS _ (by omega) (by omega)) g)
      · exact fS n g c1 (fun p hp y => c2 ⟨p, hp, y⟩) hg
    by_cases c2 : n < T.wd * T.nmx + T.R
    · obtain ⟨z, rfl⟩ : ∃ z, n = isrc T z := ⟨n - T.wd * T.nmx, by unfold isrc; omega⟩
      have hz : z < T.R := by unfold isrc at c2; omega
      have x := idx (PM_pos (T := T)) (b_pos T) hz
      rw [(sg_sq e' hz hg).2, (sg_sq e hz hg).2, s z g hz hg, rS _ (by omega) (by omega)]
    · obtain ⟨i, rfl⟩ : ∃ i, n = imask T i := ⟨n - (T.wd * T.nmx + T.R), by unfold imask; omega⟩
      have hi : i < PM T := by unfold imask at hn; omega
      have x := idx hi (b_pos T) (R_pos (T := T))
      exact c _ _ _ _ (av' (.res i) ⟨hi, by have := h.rm i; omega⟩ g hg) (congrFun (rS _ (by omega) (by omega)) g)
  · by_cases c1 : n < oS T
    · by_cases c2 : ∃ r j g, T.IsUnp r j ∧ g < T.κ ∧ T.un (T.unp L.live r j) g = n
      · obtain ⟨r, j, g, u, hg, rfl⟩ := c2
        rcases u with ⟨rfl, hj⟩ | ⟨rfl, h1, h2⟩
        · have w := divmod_lt hg hj
          exact c _ _ _ _ (nc j g hj hg) (rW _ (by omega) (by omega))
        · have := (e'.fin j h2 g hg).symm.trans ((rl 11 _ (h.fin j) g hg).trans (e.fin j h2 g hg))
          simp only [tdV, if_neg (show ¬ j < 2 * T.G by omega)] at this
          exact c _ _ _ _ this rfl
      · exact fW n c1 fun r j g u hg y => c2 ⟨r, j, g, u, hg, y⟩
    by_cases c2 : n < oU T
    · have := sh (n - oS T) (by omega); rwa [show oS T + (n - oS T) = n by omega] at this
    · have := (e'.u (n - oU T) (by omega)).symm.trans ((uV_congr h nc sh _).trans (e.u (n - oU T) (by omega)))
      rw [show oU T + (n - oU T) = n by omega] at this
      exact c _ _ _ _ this rfl

theorem eqs_ext (e : Eqs L a b) (hb : ∀ n, ¬ (oX T ≤ n ∧ n < oE T) → b' n = b n) : Eqs L a b' := by
  have pl := places T
  have nc : ∀ p g, p < T.b → g < T.κ → ncV L b' p g = ncV L b p g := fun p g hp hg => by
    have := un6_lt h hp hg
    rw [ncV, ncV, hb _ (by omega), hb _ (by omega)]
  refine ⟨e.sq, e.inv, e.msk, e.mxd, fun p hp g hg => (e.non p hp g hg).trans (nc p g hp hg).symm, fun j hj g hg => ?_, fun t ht => ?_⟩
  · rw [e.fin j hj g hg, tdV, tdV]
    split
    · rfl
    · have := un11_lt (by omega : 2 * T.G ≤ j) hj hg
      rw [hb _ (by omega)]
  · rw [uV_congr h nc (fun j hj => hb _ (by omega)) t, e.u t ht, hb _ (by omega)]

end E2E.PP.Val
