import Model.AX.BoxPush
/-! Encapsulation with a log of coins, on both stores. -/
namespace E2E.AX
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB E2E.AK
attribute [local irreducible] unifT
variable {K : Kem1} {nk cm : Nat} {cd : Codec} {h : SB.BH K} {s : ISt K} {g : Gh K} {k : KS K} {c o N M : Nat} {B : Rat}

def entry (p : Party) (e : K.EK) (m : Ky) : Made K := ⟨p, (K.encI e m).1, m, (K.encI e m).2⟩
theorem KX_enc (k : KS K) (lg : List (Made K)) (p : Party) (Ψ) : (kemX K nk cm (k, lg) (.enc p)).E Ψ = (wk nk k p).E fun y =>
    if cm ≤ y.1.cnt p then 0 else (unifT Ky).E fun m => (unifT Ky).E fun κ =>
      Ψ (.ct (K.encI y.2.1 m).1 κ, { bump y.1 p with made := (p, (K.encI y.2.1 m).1, κ) :: y.1.made }, entry p y.2.1 m :: lg) := by
  show (withKey K.toKem nk k p _).E Ψ = _; rw [E_withKey]
  exact E_congr _ fun y => by split <;> simp [bump, entry]
theorem X_enc (kem : Bool) (bx : ISt K → BQ K → KP K (BA K × ISt K)) (s : ISt K) (k : KS K) (lg : List (Made K)) (sv tk i j p)
    (e : bx s (.enc sv tk i j p) = boxI cd kem s (.enc sv tk i j p)) (Ψ : BAX K × (ISt K × KX K) → Rat) :
    (xstep bx nk cm (s, k, lg) (.q (.enc sv tk i j p))).E Ψ =
    if ∃ e, look s.encs ((s.name sv, tk), i, j, .inr e) ≠ none then 0 else match look s.encs ((s.name sv, tk), i, j, .inl p) with
    | some c => Ψ (.a (.ct c.1 s.names.length), s.push c.2, k, lg)
    | none => (wk nk k p).E fun y => if cm ≤ y.1.cnt p then 0 else (unifT Ky).E fun m =>
      if (K.encI y.2.1 m).1 ∈ s.made.map (·.2.1) ∨ (K.encI y.2.1 m).1 ∈ s.decd then 0 else (unifT Ky).E fun κ =>
        Ψ (.a (.ct (K.encI y.2.1 m).1 s.names.length), withEnc s ((s.name sv, tk), i, j, .inl p) p (K.encI y.2.1 m).1
          (if kem then .base s.names.length else .val (bytesOf κ)),
          { bump y.1 p with made := (p, (K.encI y.2.1 m).1, κ) :: y.1.made }, entry p y.2.1 m :: lg) := by
  simp only [xstep, boxX]
  split
  · exact E_zero_dist _
  rw [E_map, e]; simp only [boxI]
  cases look s.encs ((s.name sv, tk), i, j, .inl p) with
  | some c => simp only [ISt.again, Prog.run, E_pure]
  | none =>
    simp only [Prog.run, E_bind]; rw [KX_enc]
    refine E_congr _ fun y => ?_
    split
    · rfl
    · refine E_congr _ fun m => ?_
      by_cases c : (K.encI y.2.1 m).1 ∈ s.made.map (·.2.1) ∨ (K.encI y.2.1 m).1 ∈ s.decd
      · simp only [if_pos c, E_fail, E_zero]
      · simp only [if_neg c, ISt.again, Prog.run, E_pure]; rfl
variable {F : BAX K → List (Made K) → RS K → Rat} {X : BAX K × (ISt K × KX K) → Rat}
theorem L_enc (lg sv tk i j p) (r : RS K) : stepL cd nk cm (.q (.enc sv tk i j p)) F lg r =
    (xstep (boxJ cd) nk cm (r.1, r.2, lg) (.q (.enc sv tk i j p))).E fun y => F y.1 y.2.2.2 (y.2.1, y.2.2.1) := rfl
theorem fn_enc (hF : ∀ a l, Fn (F a l)) (lg sv tk i j p) : Fn (stepL cd nk cm (.q (.enc sv tk i j p)) F lg) := by
  refine ⟨fun r r' a => ?_, fun _ => E_nonneg _ fun _ => (hF _ _).nn _, fun _ => E_le_const _ (by decide) fun _ _ => (hF _ _).le _⟩
  rw [L_enc, L_enc, X_enc (cd := cd) false (boxJ cd) _ _ _ _ _ _ _ _ rfl, X_enc (cd := cd) false (boxJ cd) _ _ _ _ _ _ _ _ rfl,
    ← a.name, ← a.names, ← a.made, ← a.decd, ← a.kem]
  simp only [← a.encs]
  split
  · rfl
  cases look r.1.encs ((r.1.name sv, tk), i, j, .inl p) with
  | some c => exact (hF _ _).resp _ _ ((a.kem' r.2).pushN _)
  | none =>
    refine E_congr _ fun y => ?_
    split
    · rfl
    · refine E_congr _ fun m => ?_
      split
      · rfl
      · exact E_congr _ fun κ => (hF _ _).resp _ _ (a.withEnc _ _ _ _ _)

theorem U_encX {sv tk i j p} {δ γ : Rat} (hK : K.toKem.Good δ γ) (hγ : 0 ≤ γ) (lg : List (Made K))
    (C : ∀ l, Ctx cd h s g k c o N M (.enc sv tk i j p) (fun a => F (.a a) l) (fun y => X (.a y.1, y.2.1, y.2.2, l)) B) :
    U s g k (stepL cd nk cm (.q (.enc sv tk i j p)) F lg) ≤
      (xstep (boxI cd true) nk cm (s, k, lg) (.q (.enc sv tk i j p))).E X + B + cO γ N := by
  rw [X_enc (cd := cd) true (boxI cd true) _ _ _ _ _ _ _ _ rfl]
  have D := C lg
  have t : isTree (s.name sv) := D.full.shape sv _ D.fair.1
  have H := D.full.inv; have z2 := cast_nn N w384_nn; have z3 := D.hB
  have z1 := Rat.mul_nonneg (cast_nn N hγ) w256_nn
  have t1 : cB N ≤ cO γ N ∧ 2 * (N * γ * w256) ≤ cO γ N ∧ 0 ≤ B + cO γ N := by
    clear C D H t; unfold cO cB; generalize (N : Rat) * γ * w256 = u at *; generalize (N : Rat) * w384 = y at *; grind
  split
  · next z =>
    rw [Rat.zero_add]
    refine Rat.le_trans (U_mono (F' := fun _ => 0) fun G _ r hr => le_of_eq' ?_) (U_le_const t1.2.2 fun _ => t1.2.2)
    rw [L_enc, X_enc (cd := cd) false (boxJ cd) _ _ _ _ _ _ _ _ rfl, hr.name_tree t, if_pos ((rel_guard hr _).2 z)]
  rename_i z0
  cases e : look s.encs ((s.name sv, tk), i, j, .inl p) with
  | some x =>
    exact lemE (D.again (Nat.le_refl _) rfl (fun _ _ z => nomatch z) e (Z := stepL cd nk cm (.q (.enc sv tk i j p)) F lg) fun G r hr => by
      rw [L_enc, X_enc (cd := cd) false (boxJ cd) _ _ _ _ _ _ _ _ rfl, hr.name_tree t, if_neg fun y => z0 ((rel_guard hr _).1 y), hr.encs, e]; rfl) t1.1
  | none =>
    let y0 : (KN K × Tk) × Id × Id × (Party ⊕ K.EK) := ((s.name sv, tk), i, j, .inl p)
    let A : Made K → RS K → Rat := fun u r => (unifT Ky).E fun κ =>
      F (.a (.ct u.ct s.names.length)) (u :: lg) (withEnc r.1 y0 p u.ct (.val (bytesOf κ)), { r.2 with made := (p, u.ct, κ) :: r.2.made })
    have hA : ∀ u, Fn (A u) := fun u =>
      ⟨fun r r' h => E_congr _ fun κ => by rw [h.kem]; exact ((C _).fn _).resp _ _ (h.withEnc _ _ _ _ _),
       fun _ => E_nonneg _ fun _ => ((C _).fn _).nn _, fun _ => E_le_const _ (by decide) fun _ _ => ((C _).fn _).le _⟩
    let bad : K.CT → Prop := fun ct => ct ∈ s.made.map (·.2.1) ∨ ct ∈ s.decd
    let A1 : Made K → RS K → Rat := fun u r => if bad u.ct then 0 else A u r
    have f0 : Fn (K := K) fun _ => 0 := ⟨fun _ _ _ => rfl, fun _ => Rat.le_refl, fun _ => by decide⟩
    have hA1 : ∀ u, Fn (A1 u) := fun u => by
      by_cases z : bad u.ct <;> simp only [A1, z, if_true, if_false]
      · exact f0
      · exact hA u
    let A2 : KS K × (K.EK × K.DK) → RS K → Rat := fun y r => if cm ≤ y.1.cnt p then 0 else (unifT Ky).E fun m => A1 (entry p y.2.1 m) r
    have hA2 : ∀ y, Fn (A2 y) := fun y => by
      by_cases z : cm ≤ y.1.cnt p <;> simp only [A2, z, if_true, if_false]
      · exact f0
      · exact ⟨fun r r' h => E_congr _ fun x => (hA1 _).resp _ _ h, fun _ => E_nonneg _ fun _ => (hA1 _).nn _,
          fun _ => E_le_const _ (by decide) fun _ _ => (hA1 _).le _⟩
    have h1 := U_bind (s := s) (g := g) (k := k) (F := stepL cd nk cm (.q (.enc sv tk i j p)) F lg)
      (wk nk k p) (fun _ => s) (fun _ => g) (fun _ => rfl) (fun y => bump y.1 p) A2 hA2
      fun G hg r hr => ⟨fun y => (r.1, kemOf s (bump y.1 p) G), by
        rw [L_enc, X_enc (cd := cd) false (boxJ cd) _ _ _ _ _ _ _ _ rfl, hr.name_tree t, if_neg fun y => z0 ((rel_guard hr _).1 y), hr.encs, e]
        simp only [Option.map_none]
        rw [hr.kem, wk_kemOf, hr.len, hr.made, hr.decd]; exact Rat.le_refl, fun y _ => ⟨hg, rel_kem hr _⟩⟩
    have z4 := t1.2.2
    rw [Rat.add_assoc]
    refine Rat.le_trans h1 (E_le_add _ z4 fun y hy => ?_)
    obtain ⟨w1, w2, w3⟩ := wk_supp D.full.keys hy
    by_cases cc : cm ≤ y.1.cnt p
    · simp only [A2, cc, if_true]
      exact Rat.le_trans (U_le_const Rat.le_refl fun _ => Rat.le_refl) (by rw [Rat.zero_add]; exact z4)
    simp only [A2, cc, if_false]
    have h2 := U_coin (s := s) (g := g) (k := bump y.1 p) (unifT Ky) (F := fun m => A1 (entry p y.2.1 m)) fun _ => hA1 _
    let Z : Made K → Rat := fun u => if bad u.ct then 0 else (unifT Ky).E fun κ => X (.a (.ct u.ct s.names.length),
      withEnc s y0 p u.ct (.base s.names.length), { bump y.1 p with made := (p, u.ct, κ) :: y.1.made }, u :: lg)
    have one : ∀ u, U s g (bump y.1 p) (A1 u) ≤ Z u + (((SB.named s).filter (· = u.ct)).length : Rat) * w256 + B := fun u => by
      have z5 := cast_nn ((SB.named s).filter (· = u.ct)).length w256_nn
      by_cases hx : bad u.ct
      · have : U s g (bump y.1 p) (A1 u) ≤ 0 := U_le_const Rat.le_refl fun _ => by simp only [A1, hx, if_true]; exact Rat.le_refl
        simp only [Z, hx, if_true]; exact Rat.le_trans this (by rw [Rat.zero_add]; exact Rat.add_nonneg z5 z3)
      · have hct := fun z => hx (.inl z)
        have b1 := U_enc (k := bump y.1 p) H ((C (u :: lg)).fn (.ct u.ct s.names.length)) y0 p u.ct hct
        have b := D.bd; have b0 := D.full.bd.names
        have b3 := E_le_add (unifT Ky) (A := fun _ => U (withEnc s y0 p u.ct (.base s.names.length))
            (g.addS (.base s.names.length, none)) (bump y.1 p) (F (.a (.ct u.ct s.names.length)) (u :: lg)))
            (Z := fun κ => X (.a (.ct u.ct s.names.length), withEnc s y0 p u.ct (.base s.names.length),
              { bump y.1 p with made := (p, u.ct, κ) :: y.1.made }, u :: lg)) z3 fun κ _ =>
          Rat.le_trans (U_made ((C _).fn _) ((p, u.ct, κ) :: y.1.made)) ((C (u :: lg)).ih _ _ _ _ (D.full.one rfl (H.enc y0 p u.ct hct)
            (D.full.calm.enc y0 p u.ct _) rfl
            ⟨by show (s.names ++ [_]).length ≤ o + 1; simp; omega, b.ro, b.seen, b.oc⟩ rfl
            (fun kd z => by cases z; exact .inr trivial) nofun (congrArg ((p, u.ct) :: ·) (w1 ▸ D.full.kmade)) w3
            (fun _ h => List.mem_cons_of_mem _ h) fun _ _ z => by
              rcases car_one z with e | ⟨⟨_, e⟩, _⟩ <;> cases e
              exact ⟨rfl, fun _ _ => ⟨_, List.mem_cons_self, rfl, rfl⟩⟩))
        rw [PF.E_one PF.unifT_mass] at b3
        simp only [A1, Z, A, hx, if_false]; exact lemH b1 b3
    have h3 := E_le_add (unifT Ky) z3 fun m _ => one (entry p y.2.1 m)
    have h5 : (unifT Ky).E (fun m => (((SB.named s).filter (· = (entry p y.2.1 m).ct)).length : Rat) * w256) ≤ 2 * (N * γ * w256) := by
      have b1 := named_len s; have b2 := D.full.bd.ro; have b3 := D.cN.1; have := H.op_le; have := D.full.bd.names; have := D.full.bd.oc
      have b4 := Rat.le_trans (E_count (hK.spread _ w2) (SB.named s)) (cast_le (show (SB.named s).length ≤ 2 * N by omega) hγ)
      rw [K.enc_eq, E_map] at b4
      have b5 := Rat.mul_le_mul_of_nonneg_right b4 w256_nn
      rw [E_congr _ fun x => Rat.mul_comm _ _, E_mul_left, Rat.mul_comm]
      refine Rat.le_trans b5 (le_of_eq' ?_)
      rw [Rat.natCast_mul, Rat.mul_assoc, Rat.mul_assoc, Rat.mul_assoc]; rfl
    rw [E_add] at h3
    exact lemI h2 h3 (Rat.le_trans h5 t1.2.1)
theorem stEnc : StEnc K := fun _ _ hK hγ _ _ _ _ _ _ _ _ _ _ _ _ l _ _ _ _ _ _ _ C =>
  U_encX hK hγ l fun u => ⟨C.full, fun _ => C.fn _ _, fun _ => C.hX _, C.hB, C.hc, C.ho, C.fair.1, fun a s' g' k' H => C.ih (.a a) u s' g' k' H⟩

end E2E.AX
