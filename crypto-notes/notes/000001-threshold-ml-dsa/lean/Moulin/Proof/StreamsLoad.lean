import Moulin.Proof.StreamsMask
/-! # Mask streams: the start of loading -/
noncomputable section
namespace Moulin.Streams
open Classical Common Finset Function
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {n N : ℕ} [Nonempty (Fin N)]

def Ideal.started (t : Ideal n N) (size : ℕ) (H : Finset (Fin N)) (a : Fin n) (x : Fin N → Digits) (f : (Fin N → Bits 512) × Digits) : Ideal n N :=
  { t with p := update t.p a { t.p a with size := size, H := H, first := some f }, x := update t.x a x }
section
variable {t : Ideal n N} {size : ℕ} {H : Finset (Fin N)} {a : Fin n} {x : Fin N → Digits} {f : (Fin N → Bits 512) × Digits}
theorem started_rec (b) : ((t.started size H a x f).p b).loaded = (t.p b).loaded ∧ ((t.started size H a x f).p b).sent = (t.p b).sent := by
  by_cases e : b = a
  · subst e; simp only [Ideal.started, update_self, and_self]
  · simp only [Ideal.started, update_of_ne e, and_self]
theorem started_on (b i d) : ((t.started size H a x f).p b).On i d ↔ (t.p b).On i d := by simp only [Record.On, (started_rec b).2]
theorem started_self : ((t.started size H a x f).p a).first = some f := by simp only [Ideal.started, update_self]
theorem started_other {b} (e : b ≠ a) : (t.started size H a x f).p b = t.p b ∧ (t.started size H a x f).x b = t.x b :=
  ⟨update_of_ne e .., update_of_ne e ..⟩
theorem started_H : ((t.started size H a x f).p a).H = H ∧ ((t.started size H a x f).p a).size = size := by
  simp only [Ideal.started, update_self, and_self]
theorem started_at (d i) : (t.started size H a x f).at d i = t.at d i := Ideal.at_congr fun b => started_on b i d
theorem started_parts (ν) : (t.started size H a x f).parts ν = t.parts ν := funext fun _ => by rw [Ideal.parts, Ideal.parts, started_at]; rfl
variable (no : ∀ i d, ¬ (t.p a).On i d)
include no
theorem started_shows (b i) : ((t.started size H a x f).p b).Shows i ↔ (t.p b).Shows i := by
  by_cases e : b = a
  · subst e; exact iff_of_false (fun ⟨_, _, o, _⟩ => no _ _ ((started_on ..).1 o)) fun ⟨_, _, o, _⟩ => no _ _ o
  · rw [(started_other e).1]
theorem started_seed (ν) : (t.started size H a x f).seed ν = t.seed ν := funext fun _ => if_congr (started_shows no ..) rfl rfl
theorem started_gate (ν) : (t.started size H a x f).gateOf ν = t.gateOf ν := funext fun z => by
  refine if_congr (exists_congr fun b => ?_) (by rw [started_seed no, started_at]; rfl) rfl
  rw [started_at]
  refine and_congr_right fun h => ?_
  have e : b ≠ a := fun e => no _ _ (e ▸ Ideal.at_on h)
  simp only [Ideal.gk, started_parts, (started_other e).1]
end

theorem couples_load (a : Fin n) (size : ℕ) (H : Finset (Fin N)) (x : Fin N → Digits) :
    Couples 0 (fun ω p => answer ω (.load a size H x) p) (simulate (.load a size H x)) := by
  refine couples_of fun t G => ?_
  by_cases c₀ : (t.p a).Loads size H
  swap
  · refine ⟨0, 0, fun V V1 => ?_, fun m r hr => ?_⟩
    · simp only [simulate, answer, if_neg c₀, mean_pure, after_good G]; exact le_self_add
    · simp only [simulate, if_neg c₀, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨le_rfl, by rw [add_zero, add_zero]⟩
  obtain ⟨c, -, hH, lt⟩ := id c₀
  let cut (u : Fin N → Bits 512) : Fin N → Bits 512 := fun i => if i ∈ H then u i else 0
  have e : simulate (.load a size H x) t = (unif ((Fin N → Bits 512) × Digits)).map fun u =>
      (some (cut u.1, u.2), t.started size H a x (cut u.1, u.2)) := by simp only [simulate, if_pos c₀]; rfl
  have nl : (t.p a).loaded = none := by
    by_contra h; have := G.began a (Option.ne_none_iff_isSome.1 h); rw [c] at this; cases this
  have no (i d) : ¬ (t.p a).On i d := fun ⟨k, e⟩ => by have := (G.sent a i (by rw [e]; rfl)).2; rw [nl] at this; cases this
  have ns (i) : ¬ (t.p a).Shows i := fun s => by have := G.first s; rw [c] at this; cases this
  have nr (i) : t.s.str a i = none := by
    by_contra h; exact ns i (G.read a i (Option.ne_none_iff_isSome.1 h))
  have un (f) : (t.started size H a x f).unread a = H := by
    rw [Ideal.unread, started_H.1]; exact filter_true_of_mem fun i _ => nr i
  obtain ⟨E, memE⟩ : ∃ E : Fin N → Finset (Bits 512), ∀ i w, w ∈ E i ↔ t.s.M (a, i, w) ≠ none :=
    ⟨fun i => {w | t.s.M (a, i, w) ≠ none}, fun i w => by simp only [mem_filter, mem_univ, true_and]⟩
  obtain ⟨B, memB, cardB⟩ : ∃ B : Fin N → Finset (Bits 512), (∀ i w, w ∈ E i → ((t.s.M (a, i, w)).getD 0).1 ∈ B i) ∧
      ∀ i, #(B i) ≤ #(E i) :=
    ⟨fun i => (E i).image fun w => ((t.s.M (a, i, w)).getD 0).1, fun i w h => mem_image_of_mem _ h, fun i => card_image_le⟩
  have good (u : (Fin N → Bits 512) × Digits) (hu : ¬ ∃ i ∈ H, u.1 i ∈ B i) : (t.started size H a x (cut u.1, u.2)).Good := by
    refine ⟨fun b h => ?_, fun b i h => ?_, fun b i h => (started_shows no b i).2 (G.read b i h), fun b h => ?_, fun b i hi f hf w v hv => ?_,
      fun b j hj h => G.apart b j ?_ (by rwa [(started_rec b).1] at h), fun b l hl => ?_, fun b => ?_,
      fun ⟨a, b, i, j, d, ne, o, o'⟩ => G.alone ⟨a, b, i, j, d, ne, (started_on ..).1 o, (started_on ..).1 o'⟩⟩
    · by_cases e : b = a
      · subst e; rw [started_self]; rfl
      · rw [(started_other e).1] at h ⊢; exact G.began b h
    · by_cases e : b = a
      · subst e; rw [(started_rec b).2] at h; have := (G.sent b i h).2; rw [nl] at this; cases this
      · rw [(started_other e).1] at h ⊢; exact G.sent b i h
    · by_cases e : b = a
      · subst e; rw [un]; exact fun h => absurd h hH.ne_empty
      · rw [(started_other e).1] at h
        simp only [Ideal.unread, Ideal.left, started_other e]; exact G.all b h
    · by_cases e : b = a
      · subst e
        rw [started_self] at hf; cases hf
        rw [started_H.1] at hi
        have hv : t.s.M (b, i, w) = some v := hv
        have := memB i w ((memE i w).2 (by rw [hv]; nofun))
        rw [hv, Option.getD_some] at this
        exact fun k => hu ⟨i, hi, (k.trans (if_pos hi) : v.1 = u.1 i) ▸ this⟩
      · rw [(started_other e).1] at hf hi; exact G.own b i hi f hf w v hv
    · by_cases e : b = a
      · subst e; rw [(G.fit b).1 c]; exact notMem_empty _
      · rwa [(started_other e).1] at hj
    · by_cases e : b = a
      · subst e; rw [(started_rec b).1, nl] at hl; cases hl
      · rw [(started_other e).1] at hl ⊢; exact G.fixed b l hl
    · by_cases e : b = a
      · subst e; rw [started_self, started_H.1, started_H.2]; exact ⟨nofun, fun _ => hH, lt⟩
      · rw [(started_other e).1]; exact G.fit b
  refine ⟨2 * ∑ i ∈ H, #(E i), 0, fun V V1 => ?_, fun m r hr => ?_⟩
  · let g (ν : Noise n N) (i : Fin N) : Mask := ν.1.2.1 (a, i, ν.1.1 (a, i))
    let K (f : (Fin N → Bits 512) × Digits) (S : Fin N → Digits) (ν : Noise n N) :=
      V (some f) ((t.started size H a x f).plusS ν (update (t.streams ν) a S)) (t.started size H a x f).p
    let W (v : Fin N → Mask) (ν : Noise n N) := K (cut fun i => (v i).1, ∑ i ∈ H, x i + ∑ i ∈ H, (v i).2)
      (fun k => if k ∈ H then (v k).2 else (t.s.str a k).getD 0) ν
    have sd (ν : Noise n N) (i) : t.seed ν (a, i) = ν.1.1 (a, i) := if_neg (ns i)
    have nh (ν w i) : ¬ t.Hid ν (a, i, w) := fun h => by have := h.2.1; rw [c] at this; cases this
    have b1 : mean (unif (Noise n N)) (fun ν => ind (∃ i ∈ H, ν.1.1 (a, i) ∈ E i)) ≤ (∑ i ∈ H, #(E i) : ℕ) * ε := by
      refine (mean_ind_exists_le ..).trans ?_
      rw [Nat.cast_sum, sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [(lSeed.at (a, i)).redraw]
      refine mean_le _ fun ν _ => le_of_eq_of_le ?_ (mean_mem (E i))
      simp only [Lens.at, lSeed, update_self]
    have b2 : mean (unif ((Fin N → Bits 512) × Digits)) (fun u => ind (∃ i ∈ H, u.1 i ∈ B i)) ≤ (∑ i ∈ H, #(E i) : ℕ) * ε := by
      refine (mean_ind_exists_le ..).trans ?_
      rw [Nat.cast_sum, sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [mean_unif_prod]; simp only [mean_const]
      rw [mean_update i]; simp only [update_self, mean_const]
      exact (mean_mem (B i)).trans (mul_le_mul_left (Nat.cast_le.2 (cardB i)) _)
    refine (mean_le_add_bad _ (g' := fun ν => W (g ν) ν) (B := fun ν => ∃ i ∈ H, ν.1.1 (a, i) ∈ E i) (fun _ => V1 ..)
      fun ν _ h => le_of_eq ?_).trans ?_
    · have fresh (i) (hi : i ∈ H) : t.s.M (a, i, ν.1.1 (a, i)) = none := by
        by_contra k; exact h ⟨i, hi, (memE ..).2 k⟩
      have gv (i) (hi : i ∈ H) : (t.plus ν).2.1 (a, i, (t.plus ν).1 (a, i)) = g ν i := by
        show t.maskOf ν (a, i, t.seed ν (a, i)) = _
        rw [Ideal.maskOf, if_neg (nh _ _ _), sd, fresh i hi]; rfl
      have ef : ((fun i => if i ∈ H then ((t.plus ν).2.1 (a, i, (t.plus ν).1 (a, i))).1 else 0,
          ∑ i ∈ H, (x i + ((t.plus ν).2.1 (a, i, (t.plus ν).1 (a, i))).2)) : (Fin N → Bits 512) × Digits) =
          (cut fun i => (g ν i).1, ∑ i ∈ H, x i + ∑ i ∈ H, (g ν i).2) := by
        refine Prod.ext (funext fun i => ?_) ?_
        · by_cases hi : i ∈ H
          · simp only [cut, if_pos hi, gv i hi]
          · simp only [cut, if_neg hi]
        · rw [← sum_add_distrib]; exact sum_congr rfl fun i hi => by rw [gv i hi]
      simp only [answer, if_pos c₀, ef]
      refine congrArg (V _ · _) (Prod.ext (started_seed no ν).symm (Prod.ext (funext fun z => ?_)
        (Prod.ext (started_gate no ν).symm (started_parts ν).symm)))
      obtain ⟨b, i, w⟩ := z
      by_cases e : b = a
      · subst e
        show t.maskOf ν _ = ite _ _ _
        rw [Ideal.maskOf, if_neg (nh _ _ _)]
        split_ifs with k
        · have hw : w = ν.1.1 (b, i) := k.2.2.trans ((congrFun (started_seed no ν) _).trans (sd ν i))
          have hi : i ∈ H := by have := k.1; rwa [started_H.1] at this
          subst hw
          simp only [fresh i hi, started_self, update_self, Option.getD_some, Option.getD_none, cut, if_pos hi]; rfl
        · rfl
      · exact if_congr (by simp only [Ideal.Hid, started_seed no, started_other e])
          (by simp only [started_other e, update_of_ne e]) rfl
    rw [Nat.cast_mul, Nat.cast_zero, zero_mul, add_zero, Nat.cast_two, mul_assoc, two_mul, ← add_assoc]
    refine add_le_add ?_ b1
    rw [e, mean_map]
    refine le_trans (le_of_eq ?_) ((mean_le_add_bad _ (g := fun u => (t.started size H a x (cut u.1, u.2)).avg fun ω =>
      V (some (cut u.1, u.2)) ω (t.started size H a x (cut u.1, u.2)).p) (B := fun u => ∃ i ∈ H, u.1 i ∈ B i)
      (fun _ => avg_le_one _ fun _ => V1 ..) fun u _ hu => (after_good (V := V) (a := some (cut u.1, u.2)) (good u hu)).ge).trans (add_le_add le_rfl b2))
    rw [lMask.resample (fun ν i => (a, i, ν.1.1 (a, i))) (fun _ i j h => congrArg (·.2.1) h) (fun _ _ => rfl) (· ∈ H)]
    trans mean (unif (Fin N → Mask)) fun v => mean (unif (Noise n N)) (W v)
    · refine congrArg (mean _) (funext fun v => congrArg (mean _) (funext fun ν => ?_))
      have inj : Injective fun i => ((a, i, ν.1.1 (a, i)) : MaskIn n N) := fun i j h => congrArg (·.2.1) h
      have gv (i) (hi : i ∈ H) : g (lMask.set ν (patch (lMask.get ν) (fun i => (a, i, ν.1.1 (a, i))) (· ∈ H) v)) i = v i :=
        patch_at inj v hi
      have e1 : (cut fun i => (g (lMask.set ν (patch (lMask.get ν) (fun i => (a, i, ν.1.1 (a, i))) (· ∈ H) v)) i).1) =
          cut fun i => (v i).1 := funext fun i => by
        by_cases hi : i ∈ H
        · simp only [cut, if_pos hi, gv i hi]
        · simp only [cut, if_neg hi]
      have e2 : (fun k => if k ∈ H then (g (lMask.set ν (patch (lMask.get ν) (fun i => (a, i, ν.1.1 (a, i))) (· ∈ H) v)) k).2
          else (t.s.str a k).getD 0) = fun k => if k ∈ H then (v k).2 else (t.s.str a k).getD 0 := funext fun i => by
        by_cases hi : i ∈ H
        · simp only [if_pos hi, gv i hi]
        · simp only [if_neg hi]
      simp only [W, e1, e2, sum_congr rfl fun i hi => congrArg Prod.snd (gv i hi)]
      refine congrArg (V _ · _) (Prod.ext rfl (Prod.ext (funext fun z => ?_) rfl))
      show ite _ _ _ = ite _ _ _
      by_cases k : (t.started size H a x (cut fun i => (v i).1, ∑ i ∈ H, x i + ∑ i ∈ H, (v i).2)).Hid ν z
      · exact (if_pos k).trans (if_pos k).symm
      · refine (if_neg k).trans ((congrArg _ ?_).trans (if_neg k).symm)
        refine patch_off v fun i hi e => k ?_
        subst e
        exact ⟨by rw [started_H.1]; exact hi, by rw [started_self]; rfl, ((congrFun (started_seed no ν) _).trans (sd ν i)).symm⟩
    rw [← mean_unif_congr (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => Bits 512) fun _ => Digits).symm, mean_unif_prod, mean_unif_prod]
    refine congrArg (mean _) (funext fun u => ?_)
    rw [mean_comm]
    trans mean (unif (Noise n N)) fun ν => mean (unif Digits) fun Y => mean (unif (Fin N → Digits)) fun τ =>
      K (cut u, Y) (fill H (Y - ∑ i ∈ H, x i) (t.s.str a) τ) ν
    · exact congrArg (mean _) (funext fun ν => mean_fill_new hH _ (t.s.str a) fun Y S => K (cut u, Y) S ν)
    rw [mean_comm]
    refine congrArg (mean _) (funext fun Y => ?_)
    rw [Ideal.avg, (lStr a).redraw fun ν => V _ ((t.started size H a x (cut u, Y)).plus ν) _]
    refine congrArg (mean _) (funext fun ν => congrArg (mean _) (funext fun τ => ?_))
    have : (t.started size H a x (cut u, Y)).streams ((lStr a).set ν τ) =
        update (t.streams ν) a (fill H (Y - ∑ i ∈ H, x i) (t.s.str a) τ) := funext fun b => by
      by_cases e : b = a
      · subst e
        rw [update_self, Ideal.streams, un, Ideal.left, started_self]
        simp [Ideal.started, lStr, nr]
      · rw [update_of_ne e]; simp only [Ideal.streams, Ideal.unread, Ideal.left, lStr, update_of_ne e, started_other e]; rfl
    exact congrArg (V _ · _) (congrArg ((t.started size H a x (cut u, Y)).plusS ν) this.symm)
  · rw [e, PMF.mem_support_map_iff] at hr
    obtain ⟨u, -, rfl⟩ := hr
    have t1 : (t.started size H a x (cut u.1, u.2)).cT = t.cT := by simp only [Ideal.cT, started_at]; rfl
    have t2 : (t.started size H a x (cut u.1, u.2)).cM + ∑ i ∈ H, #(E i) ≤ t.cM := by
      rw [← card_sigma, ← card_image_of_injective (H.sigma E) (f := fun z => ((a, z.1, z.2) : MaskIn n N))
        (fun z z' h => by obtain ⟨_, _⟩ := z; obtain ⟨_, _⟩ := z'; cases h; rfl), Ideal.cM, ← card_union_of_disjoint]
      · refine card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, ?_⟩
        rcases mem_union.1 hz with h | h
        · obtain ⟨-, h1, h3⟩ := mem_filter.1 h
          refine ⟨h1, ?_⟩
          by_cases e : z.1 = a
          · rw [e]; exact c
          · rwa [(started_other e).1] at h3
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
          exact ⟨(memE ..).1 (mem_sigma.1 hy).2, c⟩
      · refine disjoint_left.2 fun z hz h => ?_
        obtain ⟨y, -, rfl⟩ := mem_image.1 h
        have := (mem_filter.1 hz).2.2
        rw [started_self] at this; cases this
    refine ⟨?_, by dsimp only; omega⟩
    show m * t.sM + _ + _ + 2 * (t.started size H a x (cut u.1, u.2)).cM + _ ≤ m * t.sM + m.choose 2 + 2 * m + _
    omega
end Moulin.Streams
