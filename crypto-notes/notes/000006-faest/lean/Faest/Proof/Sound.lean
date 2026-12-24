import Faest.Proof.SoundStep
import Faest.Proof.SoundFinal
/-! Soundness with straight-line extraction. -/
namespace Faest
namespace Ctx
variable {C : Ctx}

theorem enc04_inj (x y : C.D04) (h : C.enc04 x = C.enc04 y) : x = y := by
  cases x <;> cases y <;> simp only [enc04, Query.mk.injEq] at h
  · rw [toBits_injective h.2]
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · obtain ⟨h1, h2⟩ := zH4_inj h.2
    rw [Prod.ext h1 h2]

theorem enc5_inj (x y : C.D5) (h : C.enc5 x = C.enc5 y) : x = y := by
  simp only [enc5, Query.mk.injEq, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := toBits_append_inj h.2
  obtain ⟨h2, h3⟩ := toBits_append_inj h2
  exact Prod.ext h1 (Prod.ext h2 (toBits_injective h3))

/-- Average over the completions of `H₀, H₄, H₅`. -/
noncomputable def avg2 (c : Cache C.P.M) (f : C.F04 → C.F5 → Rat) : Rat :=
  avgFun C.enc04 c fun G => avgFun C.enc5 c (f G)

theorem avg2_fresh {c : Cache C.P.M} {q : Query} (hq : c.lookup q = none) (f : C.F04 → C.F5 → Rat) :
    avg (fun a => avg2 ((q, a) :: c) f) = avg2 c f := by
  unfold avg2
  by_cases h5 : q.tag = .H5
  · have h : ∀ x, C.enc04 x ≠ q := fun x e => by subst e; cases x <;> simp [enc04] at h5
    simp only [avgFun_cons_junk h]
    rw [← avgFun_avg_comm (fun G a => avgFun C.enc5 ((q, a) :: c) (f G))]
    simp only [avgFun_cons_fresh enc5_inj hq]
  · have h : ∀ x, C.enc5 x ≠ q := fun x e => h5 (e ▸ rfl)
    simp only [avgFun_cons_junk h]
    exact avgFun_cons_fresh enc04_inj hq _

theorem avg2_junk {c : Cache C.P.M} {q : Query} (h0 : q.tag ≠ .H0) (h4 : q.tag ≠ .H4) (h5 : q.tag ≠ .H5)
    (a) (f : C.F04 → C.F5 → Rat) : avg2 ((q, a) :: c) f = avg2 c f := by
  have h : ∀ x, C.enc04 x ≠ q := fun x e => by subst e; cases x <;> simp [enc04] at h0 h4
  have h' : ∀ x, C.enc5 x ≠ q := fun x e => h5 (e ▸ rfl)
  simp only [avg2, avgFun_cons_junk h, avgFun_cons_junk h']

variable (top : C.Top) (pk : PK C.P)

noncomputable def Pot (c : Cache C.P.M) : Rat := avg2 c fun G H => ind (BadIn (C.bad top pk G H) c)

theorem le_pot {c : Cache C.P.M} {x : Rat} (h : ∀ G H, Consistent C.enc04 c G → Consistent C.enc5 c H →
    x ≤ ind (BadIn (C.bad top pk G H) c)) : x ≤ Pot top pk c := by
  unfold Pot avg2
  exact le_avgFun fun G hG => le_avgFun fun H hH => h G H hG hH

theorem pot_step_quiet {c : Cache C.P.M} {q : Query} (hq : c.lookup q = none)
    (hb : ∀ G H a, ¬ C.bad top pk G H q a c) :
    avg (fun a => Pot top pk ((q, a) :: c)) = Pot top pk c := by
  have : ∀ a, Pot top pk ((q, a) :: c) =
      avg2 ((q, a) :: c) fun G H => ind (BadIn (C.bad top pk G H) c) := fun a => by
    unfold Pot; congr 1; funext G H
    exact ind_congr ⟨fun h => h.resolve_left (hb G H a), Or.inr⟩
  simp only [this]; exact avg2_fresh hq _

theorem pot_step {c : Cache C.P.M} {q : Query} (h0 : q.tag ≠ .H0) (h4 : q.tag ≠ .H4) (h5 : q.tag ≠ .H5)
    {ε : Rat} (hb : ∀ G, avgFun C.enc5 c (fun H => avg fun a => ind (C.bad top pk G H q a c)) ≤ ε) :
    avg (fun a => Pot top pk ((q, a) :: c)) ≤ Pot top pk c + ε := by
  simp only [Pot, avg2_junk h0 h4 h5]
  unfold avg2
  rw [← avgFun_avg_comm (fun G a => avgFun C.enc5 c fun H => ind (BadIn (C.bad top pk G H) ((q, a) :: c))),
    ← avgFun_const (enc := C.enc04) (c := c) ε, ← avgFun_add]
  refine avgFun_mono fun G _ => ?_
  rw [← avgFun_avg_comm (fun H a => ind (BadIn (C.bad top pk G H) ((q, a) :: c)))]
  have h1 : avgFun C.enc5 c (fun H => avg fun a => ind (BadIn (C.bad top pk G H) ((q, a) :: c))) ≤
      avgFun C.enc5 c (fun H => ind (BadIn (C.bad top pk G H) c) +
        avg fun a => ind (C.bad top pk G H q a c)) := avgFun_mono fun H _ => by
    have := avg_ind_or_le (fun a => C.bad top pk G H q a c) fun _ => BadIn (C.bad top pk G H) c
    rw [avg_const] at this
    exact Rat.le_trans this (step_le_of_eq (Rat.add_comm _ _))
  rw [avgFun_add] at h1
  have := hb G
  grind

/-- Cost of one fresh query. -/
def stepEps (C : Ctx) (h : Tag → Nat) : Tag → Rat
  | .H1 => (h .H1 + h .H21) / 2 ^ (2 * C.P.lam)
  | .H21 => (h .H21 + h .H22) / 2 ^ (8 * C.P.lam + 64) + C.epsV * 2 ^ (3 * C.P.nD)
  | .H22 => (h .H22 + h .H23) / 2 ^ (3 * C.P.lam + 64) + C.epsZK
  | .H23 => (7 + C.P.tau / 2 ^ (4 * C.P.w)) / 2 ^ C.P.lam
  | _ => 0

theorem stepEps_nonneg (h : Tag → Nat) (t : Tag) : 0 ≤ C.stepEps h t := by
  have n (t) : (0 : Rat) ≤ h t := Rat.natCast_nonneg
  have s (t t') : (0 : Rat) ≤ h t + h t' := Rat.add_nonneg (n t) (n t')
  cases t <;> simp only [stepEps, Rat.le_refl]
  · exact step_div_nn (s _ _) (step_two_pow_pos _)
  · exact Rat.add_nonneg (step_div_nn (s _ _) (step_two_pow_pos _))
      (Rat.mul_nonneg epsV_nn (Rat.le_of_lt (step_two_pow_pos _)))
  · exact Rat.add_nonneg (step_div_nn (s _ _) (step_two_pow_pos _)) epsZK_nn
  · exact step_div_nn (Rat.add_nonneg (by decide) (step_div_nn Rat.natCast_nonneg (step_two_pow_pos _)))
      (step_two_pow_pos _)

theorem div_add_le {a b a' b' : Nat} {N : Rat} (hN : 0 < N) (ha : a ≤ a') (hb : b ≤ b') :
    (a : Rat) / N + b / N ≤ (a' + b') / N := by
  have h1 : (a : Rat) ≤ a' := Rat.natCast_le_natCast.2 ha
  have h2 : (b : Rat) ≤ b' := Rat.natCast_le_natCast.2 hb
  have := div_le_div_right' (Rat.le_of_lt hN) (show (a : Rat) + b ≤ a' + b' by grind)
  exact Rat.le_trans (step_le_of_eq (by grind)) this

variable {top}

theorem pot_fresh (hC : C.OK) (hcs : C.CSOK top) (h : Tag → Nat) (c : Cache C.P.M) (q : Query)
    (hk : KeysNodup c) (hq : c.lookup q = none) (hQ : ∀ t, count t c ≤ h t) :
    avg (fun a => Pot top pk ((q, a) :: c)) ≤ Pot top pk c + C.stepEps h q.tag := by
  have quiet : (∀ G H a, ¬ C.bad top pk G H q a c) → C.stepEps h q.tag = 0 →
      avg (fun a => Pot top pk ((q, a) :: c)) ≤ Pot top pk c + C.stepEps h q.tag := fun hb he => by
    rw [pot_step_quiet top pk hq hb, he, Rat.add_zero]; exact Rat.le_refl
  have m1 : 2 * C.P.lam ≤ C.P.M := by unfold Params.M; omega
  have m2 : 8 * C.P.lam + 64 ≤ C.P.M := Nat.le_refl _
  have m3 : 3 * C.P.lam + 64 ≤ C.P.M := by unfold Params.M; omega
  obtain ⟨t, inp⟩ := q
  cases t
  case H1 =>
    refine pot_step top pk (by simp) (by simp) (by simp) fun G => avgFun_le fun H _ => ?_
    have a1 := hitAns_bound m1 .H1 c
    have a2 := late_bound hC.params hk (q := ⟨.H1, inp⟩) rfl hq
    have a3 := avg_ind_or_le (fun a => HitAns .H1 (2 * C.P.lam) a c) fun a => C.Late ⟨.H1, inp⟩ a c
    have a4 := div_add_le (step_two_pow_pos (2 * C.P.lam)) (hQ .H1) (hQ .H21)
    simp only [bad, stepEps]; grind
  case H21 =>
    refine pot_step top pk (by simp) (by simp) (by simp) fun G => avgFun_le fun H _ => ?_
    have a1 := hitAns_bound m2 .H21 c
    have a2 := hitPre_bound m2 .H22 c
    have a3 := bad1_bound hC G H inp c
    have a4 := avg_ind_or_le (fun a => HitAns .H21 (8 * C.P.lam + 64) a c)
      fun a => HitPre .H22 (8 * C.P.lam + 64) a c ∨ C.Bad1 G H inp a c
    have a5 := avg_ind_or_le (fun a => HitPre .H22 (8 * C.P.lam + 64) a c) fun a => C.Bad1 G H inp a c
    have a6 := div_add_le (step_two_pow_pos (8 * C.P.lam + 64)) (hQ .H21) (hQ .H22)
    simp only [bad, stepEps]; grind
  case H22 =>
    refine pot_step top pk (by simp) (by simp) (by simp) fun G => avgFun_le fun H _ => ?_
    have a1 := hitAns_bound m3 .H22 c
    have a2 := hitPre_bound m3 .H23 c
    have a3 := bad2_bound hC hcs pk G H inp c
    have a4 := avg_ind_or_le (fun a => HitAns .H22 (3 * C.P.lam + 64) a c)
      fun a => HitPre .H23 (3 * C.P.lam + 64) a c ∨ C.Bad2 top pk G H inp a c
    have a5 := avg_ind_or_le (fun a => HitPre .H23 (3 * C.P.lam + 64) a c)
      fun a => C.Bad2 top pk G H inp a c
    have a6 := div_add_le (step_two_pow_pos (3 * C.P.lam + 64)) (hQ .H22) (hQ .H23)
    simp only [bad, stepEps]; grind
  case H23 =>
    exact pot_step top pk (by simp) (by simp) (by simp) fun G => bad3_bound hC hcs pk G inp c
  all_goals exact quiet (fun _ _ _ hb => hb) rfl

theorem soundness (hC : C.OK) (pk : PK C.P) {α : Type} {p : Prog C.O α} {h} (hp : C.QB p h) :
    wp p [] (fun r => ind (C.Unsound pk r.2)) ≤ C.epsSnd h := by
  obtain ⟨top, hcs⟩ := hC.cs
  have hnil : KeysNodup ([] : Cache C.P.M) := List.nodup_nil
  have h1 : wp p [] (fun r => ind (C.Unsound pk r.2)) ≤ wp p [] fun r => Pot top pk r.2 :=
    wp_mono_on (run_keysNodup p hnil) fun r hk => ind_le_of
      (le_pot top pk fun _ _ _ _ => ind_nonneg _) fun hu => le_pot top pk fun G H hG hH =>
        step_le_of_eq (ind_true (unsound_bad hC top pk hk hu hG hH)).symm
  have h2 := potential_ro (Pot top pk) h (C.stepEps h) (stepEps_nonneg h)
    (fun c q hk hq hQ _ => pot_fresh pk hC hcs h c q hk hq hQ) hp hnil fun t => by simp [count]
  have h3 : Pot top pk [] = 0 := by
    have : ∀ G H, ind (BadIn (C.bad top pk G H) []) = 0 := fun _ _ => ind_false id
    simp only [Pot, avg2, this, avgFun_const]
  refine Rat.le_trans h1 (Rat.le_trans h2 (step_le_of_eq ?_))
  simp only [h3, allTags, lsum_cons, lsum_nil, stepEps, epsSnd, epsV, epsZK]
  grind

end Ctx
end Faest
