import Common.KeyOnly.Statement.Together
import Common.KeyOnly.Proof.Bare
import Common.KeyOnly.Proof.Matrix
import Common.KeyOnly.Proof.Shared
/-! # The extensions side by side: proof -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
open scoped ENNReal

/-! ## The counter -/
section Counter
variable {F : Signer} {C : Caps} {good : Key → Prop} {S α : Type} (g : Bytes → Out)
theorem write_same (pk : PK) (p : Prog (Ask S) Ask.Ans α) (h : Only C.Fit p) (l) :
    fixed (V := fun _ => Out) g (p.serve (writes C pk) l) = fixed (V := fun _ => Out) g (p.serve (writesAll C pk) l) := by
  induction p generalizing l with
  | ret a => rfl
  | draw p k ih => exact bind_congr_support p fun b hb => ih b (h b hb) l
  | ask y k ih =>
    have e : fixed (V := fun _ => Out) g (writes C pk y l) = fixed (V := fun _ => Out) g (writesAll C pk y l) := by
      rcases y with ct | ⟨msg, p⟩
      · rfl
      · rw [writesAll, writes]
        by_cases a : l.1.length < C.Q
        · rw [if_pos a, if_pos (h.1 _ a)]
          simp only [fixed_bind, fixed_sample]
          refine congrArg _ (funext fun mu => bind_congr_support p fun z hz => ?_)
          exact congrArg (fun l' : List High => (unif (Fin l'.length → Out)).bind fun y => fixed (V := fun _ => Out) g
            (pure (some (List.ofFn fun i => (l'[i], y i), z.2), msg :: l.1, put l.2 mu (List.ofFn fun i => (l'[i], y i))) :
              P ((Ask.attempt msg p).Ans × List Bytes × Table))) (List.take_of_length_le ((h.1 _ a).2.1 z hz).2).symm
        · rw [if_neg a, if_neg fun b => a b.1]
    rw [Prog.serve, Prog.serve, ← bind_eq, ← bind_eq, fixed_bind, fixed_bind, e]
    exact congrArg _ (funext fun r => ih r.1 (h.2 r.1) r.2)
theorem writing_same (fresh : Fresh F C good) {k : Key} (hk : good k)
    (A : Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) α) (s) :
    fixed (V := fun _ => Out) g (A.serve (writing F C k) s) = fixed (V := fun _ => Out) g (A.serve (writingAll F C k) s) := by
  induction A generalizing s with
  | ret a => rfl
  | draw p f ih => exact congrArg p.bind (funext fun b => ih b s)
  | ask x f ih =>
    rw [Prog.serve, Prog.serve, ← bind_eq, ← bind_eq, fixed_bind, fixed_bind]
    refine congrArg₂ _ ?_ (funext fun r => ih r.1 r.2)
    rcases x with x | c
    · rfl
    · rw [writingAll, writing, fixed_map, fixed_map, write_same g _ _ (fresh k c s.1 hk)]
end Counter
theorem byCount : ByCount := fun _ _ _ A fresh => off_good _ fun g k hk => by
  simp only [fixed_bind]
  rw [writing_same g fresh hk]

/-! ## Any distribution of seed and matrix -/
theorem pr_onMatrix (W : World) (m p) : ({ W with matrix := m } : World).env.Pr p = W.Pr p := rfl
theorem forgedOn_eq (seeds χ B) : Pr (forgedOn (idealOn seeds χ) B) = (romOn seeds).nma true χ 55 B := by
  refine Eq.trans ?_ (Ladder.nma_eq (W := romOn seeds) true χ 55 B).symm
  rw [← Ladder.rom_pr]
  refine (pr_onMatrix World.rom (sample seeds) _).symm.trans (Ladder.Same.pr ?_ _)
  refine Ladder.Same.trans (Ladder.Same.sample_bind _ _ _) (Ladder.Same.right _ fun a => ?_)
  exact Ladder.Same.trans (Ladder.Same.sample_bind _ _ _) (Ladder.Same.right _ fun s => Ladder.Same.sample_pure _ _)
theorem lastStep : LastStep := by
  intro F seeds χ A v N w light sends bounds
  set ι := idealOn seeds χ
  have h := Whole.lift (fun _ : Bytes => unif Out) (simulatedOn F seeds χ A) (OnKeys.forging F ι A) (OnKeys.clashing F ι A)
    (OnKeys.looping ι) 1 0 fun g => by
      rw [one_mul, add_zero, OnKeys.fixed_forging, OnKeys.fixed_clashing, OnKeys.fixed_looping, ← mean_add, ← mean_add]
      simp only [simulatedOn, fixed_bind, fixed_sample, bind_true, fixed_accepts (fixed_read g _), PMF.pure_bind, fixed_pure, pure_true]
      exact mean_mono _ fun k _ => sim_le F A g k.pub
  simp only [← Ladder.law_eq_lazy, one_mul, add_zero] at h
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨law_top _, law_top _⟩, law_top _⟩) h
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨law_top _, law_top _⟩) (law_top _), ENNReal.toReal_add (law_top _) (law_top _)] at h
  have clash := OnKeys.clash_le A ι (F.simStart, [], fun _ => none) (simHost F) (·.2.1) (·.2.2) (fun _ _ _ => rfl) rfl
    (spends_simHost light.sim) sends bounds
  rw [← forgedOn_eq]
  exact h.trans (add_le_add (add_le_add_right clash _) (OnKeys.looping_le (ι := ι)))
theorem bareOn : BareOn := fun seeds χ _ _ _ hp bounds => forgedOn_eq seeds χ _ ▸ bare_on (idealOn seeds χ) hp bounds

variable {Z : Type} {V : Z → Type}
def forgedWith (ι : PMF Key) (B : Public → PW V (Bytes × Sig)) : PW V Prop := do
  let k ← sample ι; let a ← B k.pub
  onHash (accepts call 55 k.pub.pk a.1 a.2)
theorem forgedWith_eq (ν : (z : Z) → PMF (V z)) (seeds χ) (B : Public → PW V (Bytes × Sig)) :
    (World.romWith ν).Pr (forgedWith (idealOn seeds χ) B) = (romWithOn seeds ν).nma true χ 55 B := by
  refine Eq.trans ?_ (Ladder.nma_eq (W := romWithOn seeds ν) true χ 55 B).symm
  have e : forgedWith (idealOn seeds χ) B = sample (idealOn seeds χ) >>= fun k => B k.pub >>= fun a =>
      accepts (fun x => call (R := Two (fun _ => Out) V) (Sum.inl x)) 55 k.pub.pk a.1 a.2 := by simp only [forgedWith, onHash, via_accepts', via_call]
  rw [e]
  refine (pr_onMatrix (World.romWith ν) (sample seeds) _).symm.trans (Ladder.Same.pr ?_ _)
  refine Ladder.Same.trans (Ladder.Same.sample_bind _ _ _) (Ladder.Same.right _ fun a => ?_)
  exact Ladder.Same.trans (Ladder.Same.sample_bind _ _ _) (Ladder.Same.right _ fun s => Ladder.Same.sample_pure _ _)
theorem fix_forgedWith (g : (z : Z) → V z) (ι) (B : Public → PW V (Bytes × Sig)) :
    fix g (forgedWith ι B) = forgedOn ι fun k => fix g (B k) := by
  have e' {α} (p : P α) := fix_onHash g p
  unfold fix at e' ⊢
  simp only [forgedWith, forgedOn, via_bind, via_sample, e']
/-- A program on the hash alone has the same chance beside further oracles. -/
theorem pr_onHash (ν : (z : Z) → PMF (V z)) (p : P Prop) : (World.romWith ν).Pr (onHash p) = Pr p := by
  have e (p : PW V Prop) : (World.romWith ν).Pr p = (lazy ν (veiled p fun _ => none) (fun _ => none) True).toReal :=
    congrArg (fun q : PMF Prop => (q True).toReal) ((Ladder.law_random _ p).trans
      (lazy_veiled ν _ (fun _ => rfl) (fun _ => rfl) p _ _ _ (fun _ => rfl) fun _ => rfl).symm)
  have (p : P Prop) (T : Table) (U) : lazy ν (veiled (onHash p) T) U = law p T := by
    induction p generalizing T with
    | ret a => rfl
    | draw p k ih => exact congrArg p.bind (funext fun b => ih b T)
    | ask x k ih =>
      show lazy ν (veiled (.ask (.inl x) fun v => onHash (k v)) T) U = _
      rw [veiled, law]
      cases T x with
      | some v => exact ih v T
      | none =>
        show PMF.bind (unif Out) (fun v => lazy ν (veiled (onHash (k v)) (update T x (some v))) U) = _
        exact congrArg (PMF.bind (unif Out)) (funext fun v => (ih v _).trans (by congr!))
  rw [e, this]; rfl
theorem sameBeside : SameBeside := by
  intro Z V _ ν seeds χ B
  refine (forgedOn_eq seeds χ B).symm.trans ((pr_onHash ν _).symm.trans
    (Eq.trans (congrArg _ ?_) (forgedWith_eq ν seeds χ fun k => onHash (B k))))
  simp only [forgedOn, forgedWith, onHash, via_bind, via_sample]
theorem sharedOn : SharedOn := by
  intro Z V _ ν F C seeds χ good l κ y A v N w ok prem hκ ratio hε sends bounds hy bound n hX hE
  obtain ⟨pos, -, c, d, hc, hd, line, touch⟩ := tangent ok hy
  set ι := idealOn seeds χ
  set bad := (F.key.toOuterMeasure {k | ¬ good k}).toReal
  have hbad : 0 ≤ bad := ENNReal.toReal_nonneg
  set X := v.freshX 1 n C.Q C.ε
  set E := v.freshE 1 n C.Q C.ε
  set u := v.collide 1 (N * (4 * w) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512 with hu
  set b := chain l y + bad + E
  have hb : 0 < b := by positivity
  have r := Real.sqrt_pos.2 hb
  have clash (g) := OnKeys.clash_le (F := F.at g) (A.via (settle g F)) ι (F.simStart, [], fun _ => none) (simHost (F.at g)) (·.2.1)
    (·.2.2) (fun _ _ _ => rfl) rfl (spends_simHost (prem g).2.sim) (settled g F sends bounds).1 (settled g F sends bounds).2
  have hu0 : 0 ≤ u := by
    obtain ⟨g⟩ : Nonempty ((z : Z) → V z) := ⟨fun z => (ν z).support_nonempty.some⟩
    exact add_nonneg (le_trans ENNReal.toReal_nonneg (clash g)) (by positivity)
  have all := lift_side ν (p := F.game C A) (p' := forgedWith ι (F.toNma A)) (a := (1 + X / √b) * (c * κ))
    (b := (1 + X / √b) * (c * (κ * u) + d + bad + E) + (X * √b + X ^ 2)) (by positivity) (by positivity) fun g => by
      have e : fix g (forgedWith ι (F.toNma A)) = OnKeys.forging (F.at g) ι (A.via (settle g F)) := by
        rw [fix_forgedWith]; simp only [fix_toNma]; rfl
      rw [fix_game, e]
      have near := near_bare (F := F.at g) C (A.via (settle g F))
        (p := fun b => if b then written (F.at g) C (A.via (settle g F)) else game (F.at g) C (A.via (settle g F))) false
        (fun b g => by cases b; exacts [played_false .., played_true ..]) (some_key.map (·, F.start, []))
        (profile_relaying C (toRedraw (F.at g) C).last) (steps_relaying C (prem g).2.step _ fun a s =>
          (Prog.Calls.accepts calls_look ..).map.mono (by omega)) hε (settled g F sends bounds).1 (settled g F sends bounds).2
      have w1 := lift_real (key := F.key) (good := good) hc hκ hd fun H =>
        OnKeys.fixed_swap (F := F.at g) (A.via (settle g F)) H (prem g).1 ratio hc hd line
      have w2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (clash g) (OnKeys.looping_le (ι := ι))) hκ) hc
      have w3 := near_line ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg hE) hb hX near
      have w4 : Pr (written (F.at g) C (A.via (settle g F))) + E ≤
          c * κ * Pr (OnKeys.forging (F.at g) ι (A.via (settle g F))) + (c * (κ * u) + d + bad + E) := by
        change c * (κ * (Pr (OnKeys.clashing (F.at g) ι (A.via (settle g F))) + _)) ≤ c * (κ * u) at w2
        linarith
      refine le_trans w3 ((add_le_add_left (mul_le_mul_of_nonneg_left w4 (by positivity)) _).trans (le_of_eq (by ring)))
  rw [forgedWith_eq] at all
  have w5 : c * κ * (romWithOn seeds ν).nma true χ 55 (F.toNma A) + (c * (κ * u) + d + bad + E) ≤ b := by
    have := mul_le_mul_of_nonneg_left bound hc
    rw [add_assoc, ← hu] at this
    simp only [b]; linarith
  have w6 := mul_le_mul_of_nonneg_left w5 (show 0 ≤ 1 + X / √b by positivity)
  have w7 : (1 + X / √b) * b + (X * √b + X ^ 2) = (√b + X) ^ 2 := by
    have := Real.sq_sqrt hb.le
    field_simp; nlinarith
  exact Real.sqrt_le_iff.2 ⟨by positivity, by rw [← w7]; linarith⟩
end Common.KeyOnly
