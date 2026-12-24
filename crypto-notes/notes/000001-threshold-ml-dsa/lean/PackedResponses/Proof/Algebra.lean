import PackedResponses.Proof.Runs
/-! # The sums that the simulator reads, and affine messages -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 2048
noncomputable section
namespace PackedResponses.Proof
open Classical Finset Function Common
variable {P : Type} [Fintype P] [LinearOrder P] {ρ : Row P} {L : Labels ρ} (G : Setting L) (K : Secrets L) (ω : Streams L)

theorem piece_mix (i n U) : (G.mix ω).piece i n U = if G.C ⊆ U.1 then ω.piece i n U else G.κ.piece i n U := rfl
theorem lasting_mix (ν U) : (G.mix ω).lasting ν U = if G.C ⊆ U.1 then ω.lasting ν U else G.κ.lasting ν U := rfl
theorem openMask_mix (ν W) : (G.mix ω).openMask ν W = pair G.C (ω.openMask ν W) (G.κ.openMask ν W) := rfl
theorem highMask_mix (x) : (G.mix ω).highMask x = pair G.C (ω.highMask x) (G.κ.highMask x) := rfl
theorem cover_mix (x) : (G.mix ω).cover x = pair G.C (ω.cover x) (G.κ.cover x) := rfl
theorem mix_aff : Aff G.mix := fun a b c => by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · funext i n U; simp only [Setting.mix, Streams.piece, Streams.lasting, Streams.openMask, Streams.highMask, Streams.cover, Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply]; split_ifs <;> simp
  · funext ν U; simp only [Setting.mix, Streams.piece, Streams.lasting, Streams.openMask, Streams.highMask, Streams.cover, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply]
    split_ifs <;> simp
  all_goals
    ext1; ext1; ext1; (try funext)
    simp only [Setting.mix, Streams.piece, Streams.lasting, Streams.openMask, Streams.highMask, Streams.cover, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply]
    split_ifs <;> simp

theorem classOf_mix (i n) : (G.mix ω).classOf i n = ∑ U with G.C ⊆ U.1 ∧ i ∉ U.1, ω.piece i n U + (G.mix 0).classOf i n := by
  simp only [Streams.classOf, piece_mix, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases a : G.C ⊆ U.1 <;> by_cases b : i ∈ U.1 <;> simp [a, b]
theorem sums_hidden (x) {U : ρ.Sets} (h : G.C ⊆ U.1) : (G.mix ω).sums x U =
    ∑ i ∈ L.W x \ U.1, ω.piece i (L.cls x i) U - scale (L.c x) (ω.lasting (L.mask x) U) := by
  simp only [Streams.sums, piece_mix, lasting_mix, if_pos h]
theorem sums_known (x) {U : ρ.Sets} (h : ¬ G.C ⊆ U.1) : (G.mix ω).sums x U = (G.mix 0).sums x U := by
  simp only [Streams.sums, piece_mix, lasting_mix, if_neg h]
/-- The sum h of a name. -/
def hOf (ν : L.Mask) : ρ.Low := res _ K.s + ∑ U with G.C ⊆ U.1, ω.lasting ν U
theorem hidden_edges {β : Type} [AddCommGroup β] (W : Finset P) (v : P → ρ.Sets → β) :
    ∑ U : ρ.Sets with G.C ⊆ U.1, ∑ i ∈ W \ U.1, v i U = ∑ i ∈ W \ G.C, ∑ U with G.C ⊆ U.1 ∧ i ∉ U.1, v i U := by
  simp only [sdiff_eq_filter, sum_filter]
  rw [sum_congr rfl fun U _ => ite_sum_zero _ _ _, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases c : i ∈ G.C
  · rw [if_neg (not_not.2 c)]
    exact sum_eq_zero fun U _ => by by_cases a : G.C ⊆ U.1; exacts [by simp [a c], if_neg a]
  · rw [if_pos c]; exact sum_congr rfl fun U _ => by rw [ite_and]
theorem cast_res {p m : ℕ} (h : p ∣ m) (v : Vec 5 ℤ) : (fun ι => ZMod.cast (res m v ι) : Vec 5 (ZMod p)) = res p v :=
  funext fun ι => ZMod.cast_intCast h (v ι)
variable {G K}
theorem sum_opened (h : ρ.Fits) (hs : G.Shares K) (ν) {W : Finset P} (w : L.workers W) :
    ∑ g ∈ W \ G.C, (G.mix ω).opened (K.share W g) ν W g =
      hOf G K ω ν + ρ.frac _ (G.known W) + ∑ g ∈ W \ G.C, (G.mix 0).opened 0 ν W g := by
  have e := sum_first (L.many W w) (W \ G.C) sdiff_subset (fun U => if G.C ⊆ U.1 then ω.lasting ν U else 0)
    fun U c => if_neg fun a => c (sdiff_subset_sdiff Subset.rfl a)
  have s U : (G.mix ω).lasting ν U = (if G.C ⊆ U.1 then ω.lasting ν U else 0) + (G.mix 0).lasting ν U := by
    simp only [lasting_mix]; split_ifs <;> simp [Streams.lasting]
  simp only [Streams.opened, sum_add_distrib, s, e, openMask_mix, frac_zero, ← frac_sum, hs W w, frac_add, frac_smul (cop₁ h),
    hOf, sum_filter (p := fun U : ρ.Sets => G.C ⊆ U.1)]
  rw [sum_pair]
  simp only [sum_const_zero]
  abel
theorem sum_high (h : ρ.Fits) (hs : G.Shares K) {x} (ok : L.Ok x) :
    ∑ g ∈ L.W x \ G.C, ((G.mix ω).response (K.y (g, L.cls x g)) (K.share (L.W x) g) x g).1 =
      (fun ι => ZMod.cast (G.shown K x ι)) + scale (L.c x) (ρ.frac _ (G.known (L.W x))) +
        ∑ g ∈ L.W x \ G.C, pairs ((G.mix 0).highMask x) (L.W x) g := by
  rw [Setting.shown, cast_res (dvd_mul_left _ _)]
  simp only [Streams.response, sum_add_distrib, highMask_mix, ← scale_sum, ← frac_sum, hs _ ok.1, frac_add, frac_smul (cop₂ h),
    res_add, res_sum, res_scale, scale_add]
  rw [sum_pair]
  abel
theorem sum_sums {x} (cl : ∀ g ∈ L.W x \ G.C, res _ (K.y (g, L.cls x g)) = (G.mix ω).classOf g (L.cls x g)) :
    ∑ U with G.C ⊆ U.1, (G.mix ω).sums x U = (fun ι => ZMod.cast (G.shown K x ι)) - scale (L.c x) (hOf G K ω (L.mask x)) -
      ∑ g ∈ L.W x \ G.C, (G.mix 0).classOf g (L.cls x g) := by
  rw [Setting.shown, cast_res (dvd_mul_right _ _), sum_congr rfl fun U hU => sums_hidden G ω x (mem_filter.1 hU).2,
    sum_sub_distrib, hidden_edges, res_add, res_sum, sum_congr rfl cl]
  simp only [classOf_mix G ω, sum_add_distrib, hOf, scale_add, res_scale, scale_sum]
  abel

/-! ## The simulator, step by step -/
variable (G) (φ : Fresh L)
def simCover (x : L.Lab) (l g : P) : ρ.Point := if l ∉ G.C ∧ g ∉ G.C then φ.2.2.2.2.1 x l g else (G.mix 0).cover x l g
def simTotal (x : L.Lab) (v : Vec 5 (ZMod (ρ.p₁ * ρ.p₂))) : ρ.Low :=
  (fun ι => ZMod.cast (v ι)) - scale (L.c x) (φ.1 (L.mask x)) - ∑ g ∈ L.W x \ G.C, (G.mix 0).classOf g (L.cls x g)
def simSums (x : L.Lab) (v : Vec 5 (ZMod (ρ.p₁ * ρ.p₂))) (U : ρ.Sets) : ρ.Low :=
  if U = G.U₀ then simTotal G φ x v - ∑ U' with G.C ⊆ U'.1 ∧ U' ≠ G.U₀, φ.2.2.2.2.2 x U'
  else if G.C ⊆ U.1 then φ.2.2.2.2.2 x U else (G.mix 0).sums x U
theorem sim_open (ν W i v) : G.simulate φ (.openMask ν W i) v = if ∀ g ∈ W \ G.C, g ≤ i then φ.1 ν + ρ.frac _ (G.known W) +
    ∑ g ∈ W \ G.C, (G.mix 0).opened 0 ν W g - ∑ g ∈ (W \ G.C).erase i, φ.2.1 ν W g else φ.2.1 ν W i := rfl
theorem sim_carry (x l v) : G.simulate φ (.carry x l) v = φ.2.2.2.1 x l := rfl
theorem sim_none (x i) : G.simulate φ (.respond x i) none =
    (φ.2.2.1 x i, fun l => if l ∈ (L.O x).erase i then simCover G φ x l i else 0, φ.2.2.2.1 x i) := rfl
theorem sim_some (x i v) : G.simulate φ (.respond x i) (some v) =
    ((fun ι => ZMod.cast (v ι)) + scale (L.c x) (ρ.frac _ (G.known (L.W x))) +
        ∑ g ∈ L.W x \ G.C, pairs ((G.mix 0).highMask x) (L.W x) g - ∑ g ∈ (L.W x \ G.C).erase i, φ.2.2.1 x g,
      fun l => if l ∈ (L.O x).erase i then (if l ∈ G.C then (G.mix 0).cover x l i else φ.2.2.2.1 x l -
        ρ.point (simSums G φ x v) l - ∑ g ∈ ((L.W x).erase l).erase i, simCover G φ x l g) else 0,
      ρ.point (simSums G φ x v) i + ∑ g ∈ (L.W x).erase i, simCover G φ x i g) := rfl
theorem sum_simSums (x v) : ∑ U with G.C ⊆ U.1, simSums G φ x v U = simTotal G φ x v := by
  rw [← add_sum_erase _ _ (a := G.U₀) (by simpa using G.holds), simSums, if_pos rfl, show ({U' | G.C ⊆ U'.1 ∧ U' ≠ G.U₀} : Finset ρ.Sets) =
      ({U | G.C ⊆ U.1} : Finset ρ.Sets).erase G.U₀ by ext; simp [and_comm], sum_congr (s₁ := erase _ _) (f := simSums G φ x v) rfl fun U hU => by
      rw [simSums, if_neg (mem_erase.1 hU).1, if_pos (mem_filter.1 (mem_erase.1 hU).2).2], sub_add_cancel]

theorem Aff.same {A B : Type} [AddCommGroup A] [AddCommGroup B] {T : A → B} (h : Aff T) {a b c : A} (e : T a = T b) :
    T (a + c - b) = T c := by rw [h, e]; abel
theorem code_same (K : Secrets L) (a b c : Streams L) (s : Log L) (x : Call L) (e : G.code K a s x = G.code K b s x) :
    G.code K (a + c - b) s x = G.code K c s x := by
  have sums x : Aff fun τ : Streams L => τ.sums x := fun a b c => by
    funext U
    simp only [Streams.sums, Streams.piece, Streams.lasting, Streams.openMask, Streams.highMask, Streams.cover, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, sum_add_distrib,
      sum_sub_distrib, scale_add, scale_sub]
    abel
  have locked x l : Aff fun τ : Streams L => τ.locked x l := fun a b c => by
    have := sums x a b c
    simp only at this
    simp only [Streams.locked, this, point_add, point_sub, Streams.piece, Streams.lasting, Streams.openMask, Streams.highMask, Streams.cover, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply,
      sum_add_distrib, sum_sub_distrib]
    abel
  cases x with
  | openMask ν W i =>
    refine Aff.same (T := fun ω => (G.mix ω).opened (K.share W i) ν W i) (fun a b c => ?_) e
    simp only [mix_aff G a b c, Streams.opened, Streams.piece, Streams.lasting, Streams.openMask, Streams.highMask, Streams.cover, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Pi.add_apply,
      Pi.sub_apply, sum_add_distrib, sum_sub_distrib, pairs_add, pairs_sub]
    abel
  | carry x l => exact Aff.same (T := fun ω => (G.mix ω).locked x l) (fun a b c => by
      simp only [mix_aff G a b c]; exact locked x l _ _ _) e
  | respond x i =>
    refine Aff.same (T := fun ω => (G.mix ω).response (K.y (i, L.cls x i)) (K.share (L.W x) i) x i) (fun a b c => ?_) e
    simp only [mix_aff G a b c]
    refine Prod.ext ?_ (Prod.ext ?_ (locked x i _ _ _))
    · simp only [Streams.response, Streams.piece, Streams.lasting, Streams.openMask, Streams.highMask, Streams.cover, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, pairs_add,
        pairs_sub]
      abel
    · funext l
      simp only [Streams.response, Streams.piece, Streams.lasting, Streams.openMask, Streams.highMask, Streams.cover, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply]
      split_ifs <;> simp
theorem simulate_same (a b c : Fresh L) (x : Call L) (v) (e : G.simulate a x v = G.simulate b x v) :
    G.simulate (a + c - b) x v = G.simulate c x v := by
  have cover x l g : Aff fun φ => simCover G φ x l g := fun a b c => by simp only [simCover]; split_ifs <;> simp
  have sums x v : Aff fun φ => simSums G φ x v := fun a b c => by
    funext U
    simp only [simSums, simTotal, Streams.piece, Streams.lasting, Streams.openMask, Streams.highMask, Streams.cover, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply,
      sum_add_distrib, sum_sub_distrib, scale_add, scale_sub]
    split_ifs <;> abel
  simp only [Aff] at cover sums
  cases x with
  | openMask ν W i =>
    refine Aff.same (B := ρ.Low) (T := fun φ => G.simulate φ (.openMask ν W i) v) (fun a b c => ?_) e
    simp only [sim_open, Streams.piece, Streams.lasting, Streams.openMask, Streams.highMask, Streams.cover, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, sum_add_distrib,
      sum_sub_distrib]
    split_ifs <;> abel
  | carry x l => exact Aff.same (B := ρ.Point) (T := fun φ => G.simulate φ (.carry x l) v) (fun a b c => rfl) e
  | respond x i =>
    refine Aff.same (B := ρ.High × (P → ρ.Point) × ρ.Point) (T := fun φ => G.simulate φ (.respond x i) v) (fun a b c => ?_) e
    cases v with
    | none =>
      simp only [sim_none, cover]
      refine Prod.ext rfl (Prod.ext (funext fun l => ?_) rfl)
      simp only [Streams.piece, Streams.lasting, Streams.openMask, Streams.highMask, Streams.cover, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply]
      split_ifs <;> simp
    | some v =>
      simp only [sim_some, cover, sums, point_add, point_sub]
      refine Prod.ext ?_ (Prod.ext (funext fun l => ?_) ?_) <;>
        simp only [Streams.piece, Streams.lasting, Streams.openMask, Streams.highMask, Streams.cover, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, sum_add_distrib,
          sum_sub_distrib]
      · abel
      · split_ifs <;> abel
      · abel
end PackedResponses.Proof
