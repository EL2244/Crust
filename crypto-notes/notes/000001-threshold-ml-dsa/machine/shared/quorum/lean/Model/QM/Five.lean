import Model.QM.Join
set_option exponentiation.threshold 400
namespace E2E.QM
open MM Fields Classical Skel Skel.Q Skel.Dist Skel.Prog
attribute [local irreducible] unifT
variable {R : HReg} {α : Type}

theorem to_fun (U : Setup) (cap : Caps) (named : Bool) (A : QAdv R α) (fin : α → World → Prog VQ VA Bool)
    (hA : ∀ E, ((prog U cap named A.den fin E).out (vaultSys E engI cap.run)).Pr id ≤
      Skel.lsum (List.range cap.kg) fun j => wonAt E cap (vaultSys E engI cap.run) j (prog U cap named A.den fin E)) :
    play U cap named A.den (fun _ => fin) eng ≤ (Skel.lsum (List.range cap.kg) fun j => envLaw.E fun E =>
      succFH E cap.blk ((simQ E j (progQ U cap named A fin E)).den liftHH)) + cap.run * (1 / 2 ^ 384) := by
  refine Rat.le_trans (hopE hops.EB hops.EP hops.EK hops.ER U cap named α A.den fun _ => fin) (add2 ?_ Rat.le_refl)
  rw [← E_lsum]
  refine E_mono _ fun E => Rat.le_trans (hA E) (lsum_le fun j _ => ?_)
  rw [← simAdv_den, ← prog_den]
  exact hops.B hops.Z E cap j _ _

section
variable (hQ : StmtHidQ) (hF : StmtFQ) {H : AnaL} (hH : H.Holds) {N : Nat} {κ₀ a₀ κ a : Rat} (Tr : Fig.Tier H N κ₀ a₀)
  (k1 : 1 ≤ κ₀) (k2 : 31 / 30 * κ₀ ≤ κ) (k3 : 31 / 30 * a₀ ≤ a)
include hQ hF hH Tr k1 k2 k3
section
variable {v : {R : HReg} → QForger R → Rat} (hv : ∀ (R : HReg) (B : QForger R), succKLq B ≤ v B)
include hv
theorem uf_tier (U : Setup) (cap : Caps) {qH qH' qM : Nat} (hn : cap.blk ≤ N) (hM : qM ≤ 2 ^ 100) (h3 : qH' ≤ qH + 3) (named : Bool)
    (A : QAdv R (Key × Bytes × Bytes)) (hA : Within A qH' qM) {u : Nat} (hu : Sup A u) : succUF U cap named (Signed U) A.den ≤
      cap.kg * (κ * (v (forgerQ U cap H named A (forged (Signed U))) + coll cap.blk u qH qM) + a) + cap.run * (1 / 2 ^ 384) :=
  tier_bound hQ hF hH Tr k1 k2 k3 hn (by omega) hM _
    (fun j E => both_bud U cap named E j A _ (fun a b g => PG.forged_bud a b g _) hA) (fun j E => sim_sup U cap named E j _ hu)
    (to_fun U cap named A _ fun E => (hops.A2 U cap named E _ (hopA1 E cap)).1 A.den) (hv R _)
theorem share_tier (U : Setup) (cap : Caps) {qH qM : Nat} (hn : cap.blk ≤ N) (hM : qM ≤ 2 ^ 100) (A : QAdv R (Party × Vec)) (hA : Within A qH qM) {u : Nat} (hu : Sup A u) :
    succShare U cap A.den ≤ cap.kg * (κ * (v (forgerQ U cap H false A guessed) + coll cap.blk u qH qM) + a) + cap.run * (1 / 2 ^ 384) :=
  tier_bound hQ hF hH Tr k1 k2 k3 hn (by omega) hM _ (fun j E => both_bud U cap false E j A _ PG.guessed_bud hA)
    (fun j E => sim_sup U cap false E j _ hu)
    (to_fun U cap false A _ fun E => (hops.A2 U cap false E _ (hopA1 E cap)).2 A.den) (hv R _)
theorem five : Five v H N κ a :=
  fun _ U cap _ qH qM hn _ hM =>
  ⟨fun named A hA hu => uf_tier hQ hF hH Tr k1 k2 k3 hv U cap (qH := qH) hn hM (by omega) named A hA hu,
   fun A hA hu => share_tier hQ hF hH Tr k1 k2 k3 hv U cap hn hM A hA hu,
   fun A hA hu => Rat.le_trans (hopKey hops.Z U cap A.den).1 (by
      rw [keyToForge_den]
      exact uf_tier hQ hF hH Tr k1 k2 k3 hv U cap hn hM (Nat.le_refl _) false _ (within_key hA) (key_sup hu))⟩
end
theorem both (hK : StHardQ) : Both H N κ a := ⟨five hQ hF hH Tr k1 k2 k3 fun _ _ => Rat.le_refl, five hQ hF hH Tr k1 k2 k3 hK⟩
end

theorem final_of (hQ : StmtHidQ) (hF : StmtFQ) (hK : StHardQ) : Final :=
  both hQ hF Fig.holds1025 Fig.tier62 (by decide +kernel) (by decide +kernel) (by decide +kernel) hK

theorem solvers_bud {B : QForger R} {n : Nat} (h : ∀ sb M, (B sb M).Budget isH 1 n) (E : Env) (M : Mat) (t : List Fq) :
    (mlweQ B E M t).Budget (fun _ => 1) 1 (n + 1) ∧ (stmQ B E M t).Budget (fun _ => 1) 1 (n + 1) :=
  ⟨(QP.Budget.via _ (LF.feed_bud _) (h _ _) _).bind fun _ => QP.Budget.ofProg ⟨Nat.le_refl 1, fun _ => trivial⟩,
   ((QP.Budget.via _ (LF.feed_bud _) (h _ _) _).map _).mono (by omega)⟩
theorem forgerQ_bud (hU : StmtHidQ) (hQ : StAsksQ) (U : Setup) (cap : Caps) (H : AnaL) (named : Bool) (A : QAdv R α) (fin : α → World → Prog VQ VA Bool)
    (hf : ∀ a b g o s, Budget (PG.cv a b g) (fin o s) g) {qH qM : Nat} (hA : Within A qH qM) (sb : Sb) (M : Mat) :
    (forgerQ U cap H named A fin sb M).Budget isH 1 (qH + 1120 * qM + 5) := fun j _ =>
  (hQ R H cap.blk _ _ _ (fun E => (hU R E 0 _ _ _ (both_bud U cap named E j A fin hf hA)).1) sb M).mono (by omega)

theorem calls_of (hU : StmtHidQ) (hQ : StAsksQ) : Calls := fun _ U cap H named qH qM E M t =>
  ⟨fun A hA =>
      have b := solvers_bud (forgerQ_bud hU hQ U cap H named A _ (fun a b g => PG.forged_bud a b g (Signed U)) hA) E M t
      ⟨b.1.mono (by omega), b.2.mono (by omega)⟩,
   fun A hA =>
      have b := solvers_bud (forgerQ_bud hU hQ U cap H named A _ PG.guessed_bud hA) E M t
      ⟨b.1.mono (by omega), b.2.mono (by omega)⟩,
   fun _ hA =>
      have b := solvers_bud (forgerQ_bud hU hQ U cap H named _ _ (fun a b g => PG.forged_bud a b g (Signed U)) (within_key hA)) E M t
      ⟨b.1.mono (by omega), b.2.mono (by omega)⟩⟩

end E2E.QM
