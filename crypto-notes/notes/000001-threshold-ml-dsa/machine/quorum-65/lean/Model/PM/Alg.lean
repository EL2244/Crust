import Model.PM.AlgA
/-! Two signatures at offsets of one commitment. -/
namespace E2E.PM.Al
open Lean.Grind Sig Sig.Pack Sig.Encode Sig.Assemble PF2
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo tab Lighter.Level.enc Lighter.Layer.cand high

theorem off_eq {ν l : Nat} (h : ν < 2 ^ 15) : polysQ (offV ν) l = Assemble.offset ν l := by
  refine coef_ext fun j hj => ?_
  unfold polysQ Assemble.offset offV
  rw [coef_ofInts _ hj]
  by_cases a : l = 0
  · rw [if_pos a, coef_X_pow]; repeat' split
    all_goals omega
  · rw [if_neg a]
    by_cases b : l = 1
    · rw [if_pos b, coef_X_pow]; repeat' split
      all_goals omega
    · rw [if_neg b, coef_zero, if_neg (by omega), if_neg (by omega)]; rfl
theorem off_le (ν n : Nat) : -1 ≤ offV ν n ∧ offV ν n ≤ 1 := by unfold offV; repeat' split
                                                                all_goals omega
theorem rd_err (x : Int) : -8380417 < 16760834 * rd' x - 32768 * x ∧ 16760834 * rd' x - 32768 * x ≤ 8380417 := by unfold rd'; omega
theorem high_eq (r a b : Int) : ∃ m e : Int, 0 ≤ e ∧ e < 1024 ∧ r + a + b + 512 = 16384 * m + 1024 * high ((r + a % 2 ^ 14 + b % 2 ^ 14) % 2 ^ 14) + e :=
  ⟨(r + a + b + 512) / 16384, (r + a + b + 512) % 1024, by omega, by omega, by unfold high; omega⟩
theorem arc {s u m d e : Int} (h1 : -33521668 < 16760834 * s - 32768 * u ∧ 16760834 * s - 32768 * u < 33521668) (h2 : s = 16384 * m + 1024 * d + e)
    (h3 : -1024 < e ∧ e < 1024) (h4 : -16 < d ∧ d < 16) : -524289 ≤ u - 8380417 * m - 523776 * d ∧ u - 8380417 * m - 523776 * d ≤ 524289 := by
  subst h2; omega
theorem near (r x y x' y' : Int) : ∃ m : Int, let d := high ((r + rd x + rd y) % 2 ^ 14) - high ((r + rd x' + rd y') % 2 ^ 14)
    (-524289 ≤ x + y - x' - y' - 8380417 * m - 523776 * d ∧ x + y - x' - y' - 8380417 * m - 523776 * d ≤ 524289) := by
  obtain ⟨m, e, a1, a2, a3⟩ := high_eq r (rd' x) (rd' y)
  obtain ⟨m', e', b1, b2, b3⟩ := high_eq r (rd' x') (rd' y')
  have c1 := rd_err x; have c2 := rd_err y; have c3 := rd_err x'; have c4 := rd_err y'
  have d1 := high_range ((r + rd x + rd y) % 2 ^ 14); have d2 := high_range ((r + rd x' + rd y') % 2 ^ 14)
  unfold rd at *
  generalize high ((r + rd' x % 2 ^ 14 + rd' y % 2 ^ 14) % 2 ^ 14) = w at *
  generalize high ((r + rd' x' % 2 ^ 14 + rd' y' % 2 ^ 14) % 2 ^ 14) = w' at *
  exact ⟨m - m', arc (s := rd' x + rd' y - rd' x' - rd' y') (e := e - e') (by omega) (by omega) (by omega) (by omega)⟩
theorem w1_cand {A : Mat} {W : Lighter.Vq} {ν : Nat} {w : Nat → Nat → Int} (r : ∀ i j, 0 ≤ w i j ∧ w i j < 16)
    (h : w1Encode w = KL.enc (KL.cand (cutA A) W ν)) {i j : Nat} (hi : i < 6) (hj : j < 256) : w i j = w1Of A (wtOfV W) ν i j := by
  have e : KL.enc (KL.cand (cutA A) W ν) = w1Encode (w1Of A (wtOfV W) ν) := LF.enc_eq _ (fun n hn => by
    have := LF.cand_eq A W ν hn; have : w1Of A (wtOfV W) ν (n / 256) (n % 256) < 16 := (high_range _).2; omega) _
    fun n hn => by rw [← LF.cand_eq A W ν hn]; exact Int.toNat_natCast _
  exact w1Encode_inj r (fun _ _ => high_range _) (h.trans e) i j hi hj
theorem ofInts_add (f g : Nat → Int) : ofInts (fun j => f j + g j) = ofInts f + ofInts g :=
  coef_ext (fun j hj => by rw [coef_add, coef_ofInts _ hj, coef_ofInts _ hj, coef_ofInts _ hj]; omega)
theorem matVec_add (A : Nat → Nat → Rq) (y u : Nat → Rq) (i : Nat) : matVec A (fun l => y l + u l) i = matVec A y i + matVec A u i := by
  unfold matVec; rw [← sumTo_add]; exact sumTo_congr (fun _ _ => by grind)
theorem coeff_sub (a b : NP Int) (n : Nat) : (a - b).coeff n = a.coeff n - b.coeff n := rfl
theorem ofInts_diff (a b : NP Int) : ofInts (a - b).coeff = toq a - toq b :=
  coef_ext fun j hj => by rw [coef_ofInts _ hj, coef_sub, coef_toq, coef_toq, coeff_sub]; omega
def Cg (a : Rq) (j : Nat) (x : Int) : Prop := coef a j % 8380417 = x % 8380417
theorem Cg.add {a b j x y} (h : Cg a j x) (g : Cg b j y) : Cg (a + b) j (x + y) := by unfold Cg at *; rw [coef_add]; omega
theorem Cg.sub {a b j x y} (h : Cg a j x) (g : Cg b j y) : Cg (a - b) j (x - y) := by unfold Cg at *; rw [coef_sub]; omega
theorem Cg.of (f : Nat → Int) {j} (h : j < 256) : Cg (ofInts f) j (f j) := by unfold Cg; rw [coef_ofInts _ h]; omega
theorem Cg.me (a j) : Cg a j (coef a j) := rfl
theorem Cg.move {a j x y} (h : Cg a j x) (m : Int) (e : y = x - 8380417 * m) : coef a j % 8380417 = y % 8380417 := by unfold Cg at h; omega
theorem wide {E : Env} {k : Key} {σ σ' : Bytes} {w w'} (b : IsBytes σ) (b' : IsBytes σ') (ne : σ ≠ σ') (h : sigW1 E k σ = some w)
    (h' : sigW1 E k σ' = some w') (W : Lighter.Vq) {ν ν' : Nat} (l : ν < 2 ^ 15) (l' : ν' < 2 ^ 15) (e : w1Encode w = KL.enc (KL.cand (cutA (E.xa k.ρ)) W ν))
    (e' : w1Encode w' = KL.enc (KL.cand (cutA (E.xa k.ρ)) W ν')) (c : if ν = ν' then sigC σ = sigC σ' else E.sib (sigC σ) ≠ E.sib (sigC σ')) :
    (sisOf E k σ σ' ν ν').Ok sisWide (E.xa k.ρ) k.t := by
  obtain ⟨r1, -, r3, r4⟩ := PK.solOf_ok E k σ h fun _ => 0
  obtain ⟨s1, -, s3, s4⟩ := PK.solOf_ok E k σ' h' fun _ => 0
  unfold sisOf Sis.Ok
  dsimp only
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, ?_, fun i _ => ?_⟩
  · have := flat_le h hn; have := flat_le h' hn; have := off_le ν n; have := off_le ν' n; show _ ≤ 1048184; omega
  · obtain ⟨_, -, x, -⟩ := PK.sib_challenge E (sigC σ)
    obtain ⟨_, -, y, -⟩ := PK.sib_challenge E (sigC σ')
    have := x n hn; have := y n hn
    rw [coeff_sub]; show _ ≤ 2; omega
  · have hi : n / 256 < 6 := by omega
    have hj : n % 256 < 256 := by omega
    have z : polysQ (fun n => sigFlat σ n - sigFlat σ' n - offV ν n + offV ν' n) =
        fun l => polysQ (sigFlat σ) l - polysQ (sigFlat σ') l - Assemble.offset ν l + Assemble.offset ν' l := funext fun p => by
      rw [← off_eq l, ← off_eq l']; unfold polysQ; rw [ofInts_add, ofInts_sub, ofInts_sub]
    have a1 : matVec (E.xa k.ρ) (polysQ (sigFlat σ)) (n / 256) - _ + _ = ofInts fun j => 523776 * w (n / 256) j := r4 _ hi
    have a2 : matVec (E.xa k.ρ) (polysQ (sigFlat σ')) (n / 256) - _ + _ = ofInts fun j => 523776 * w' (n / 256) j := s4 _ hi
    have a3 := r3 n hn
    have a4 := s3 n hn
    have a5 := w1_cand r1 e hi hj
    have a6 := w1_cand s1 e' hi hj
    rw [z, matVec_add, matVec_sub, matVec_sub, matVec_offset, matVec_offset, ofInts_diff]
    unfold w1Of pk at a5 a6
    generalize (solOf E k σ w fun _ => 0).e = p at *
    generalize (solOf E k σ' w' fun _ => 0).e = p' at *
    generalize NP.X ^ (ν % 512) * E.xa k.ρ (n / 256) 0 = u at *
    generalize NP.X ^ (ν / 512) * E.xa k.ρ (n / 256) 1 = v at *
    generalize NP.X ^ (ν' % 512) * E.xa k.ρ (n / 256) 0 = u' at *
    generalize NP.X ^ (ν' / 512) * E.xa k.ρ (n / 256) 1 = v' at *
    obtain ⟨m, hm⟩ := near (wtOfV W (n / 256) (n % 256)) (coef u (n % 256)) (coef v (n % 256)) (coef u' (n % 256)) (coef v' (n % 256))
    dsimp only at hm
    have a7 : w (n / 256) (n % 256) = _ := a5
    have a8 : w' (n / 256) (n % 256) = _ := a6
    rw [← a7, ← a8] at hm
    have id : ∀ c c' t x x' y y' o o' : Rq, x - c * t + y = o → x' - c' * t + y' = o' →
        (c - c') * t - (x - x' - (u + v) + (u' + v')) = y - y' - (o - o') + (u + v - (u' + v')) := fun _ _ _ _ _ _ _ _ _ _ _ => by grind
    rw [id _ _ _ _ _ _ _ _ _ a1 a2]
    refine cmod_le (β := 1973251) (u := p n - p' n + (coef u (n % 256) + coef v (n % 256) - coef u' (n % 256) - coef v' (n % 256) - 8380417 * m -
      (523776 * w (n / 256) (n % 256) - 523776 * w' (n / 256) (n % 256)))) ?_ (by omega) (by omega)
    refine ((((Cg.of _ hj).sub (Cg.of _ hj)).sub ((Cg.of _ hj).sub (Cg.of _ hj))).add
      (((Cg.me _ _).add (Cg.me _ _)).sub ((Cg.me _ _).add (Cg.me _ _)))).move m ?_
    rw [Nat.div_add_mod]
    clear hm a3 a4 a7 a8 a5 a6
    omega
  · split at c
    · next q =>
      subst q
      obtain ⟨n, n1, n2⟩ := z_ne b b' ne h h' (e.trans e'.symm) c
      exact .inl ⟨n, n1, by omega⟩
    · refine .inr (Classical.byContradiction fun g => c (NP.ext_coeff fun j hj => Classical.byContradiction fun x => g ⟨j, hj, ?_⟩))
      rw [coeff_sub]; omega
  · rw [polys_cmod fun i => ofInts (E.sib (sigC σ) - E.sib (sigC σ')).coeff * polyQ (fun x => k.t.getD x 0) 0 i - matVec (E.xa k.ρ) _ i]
    grind
end Al
theorem stAlg : StAlg := fun _ _ _ _ _ _ b b' ne h h' => ⟨fun W _ _ l l' => Al.wide b b' ne h h' W l l', Al.twin b b' ne h h'⟩

end E2E.PM
