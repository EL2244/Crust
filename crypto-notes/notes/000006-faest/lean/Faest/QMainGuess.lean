import Faest.QMainSuf
import Faest.QProof.GuessHop
namespace Faest
open Prog Ctx
variable {C : Ctx} {q : Tag → Nat} {qs d : Nat} {rt : Rat → Rat}
section
variable {α : Type} {F : C.QFam d α} {fin : C.Final α}

theorem guessAdvOf_eq (n) : C.advQGuess (C.qGuessAdv F n) = EK C fun k pk => probQROM (GS.gRun k pk (F (· == k) pk) n) := by
  unfold advQGuess qGuessAdv
  rw [QProg.bind_assoc, hk_keyGen]; rfl

theorem guessAdvOf_nn : 0 ≤ C.guessAdvOf F q qs := hk_nonneg _

theorem qR2G_nn (hrt : IsRoot rt) {g : Rat} (hg : C.guessAdvOf F q qs ≤ g) : 0 ≤ C.qR2 rt q qs g :=
  have n : ∀ k : Nat, (0 : Rat) ≤ k := fun _ => Rat.natCast_nonneg
  Rat.mul_nonneg (Rat.mul_nonneg (by decide) (n _))
    (Rat.add_nonneg (Rat.add_nonneg (rt_pos hrt (qdiv_nn (Rat.mul_nonneg (n _) (Rat.le_trans guessAdvOf_nn hg)) _))
      (rt_pos hrt (qdiv_nn (n _) _))) (rt_pos hrt (qdiv_nn (n _) _)))

theorem gs_alg {s x v : Rat} (h : x / 2 ^ 128 ≤ v * v) :
    s * (2 / 2 ^ 64) * (s * (2 / 2 ^ 64)) * x ≤ 2 * s * v * (2 * s * v) * 1 := by
  have k := Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg (show (0 : Rat) ≤ 4 by decide) (sq_pos s))
  have c : (2 : Rat) / 2 ^ 64 * (2 / 2 ^ 64) = 4 * ((2 : Rat) ^ 128)⁻¹ := by decide +kernel
  rw [Rat.div_def x] at k
  generalize (2 : Rat) / 2 ^ 64 = u at *
  generalize ((2 : Rat) ^ 128)⁻¹ = i at *
  have : s * u * (s * u) = s * s * (u * u) := by grind
  rw [this, c]; grind

theorem gs_combo {a x b s m v r2 r3 : Rat} (h1 : Tri a x (s * (2 / 2 ^ 64)) m) (h2 : Tri x b (2 * s * (r2 + r3)) 1)
    (hv : m / 2 ^ 128 ≤ v * v) (v0 : 0 ≤ v) (s0 : 0 ≤ s) (p2 : 0 ≤ r2) (p3 : 0 ≤ r3) (x0 : 0 ≤ x) (b0 : 0 ≤ b) :
    Tri a b (2 * s * (v + r2 + r3)) 1 := by
  have s2 : 0 ≤ 2 * s := Rat.mul_nonneg (by decide) s0
  have a' : Tri a x (2 * s * v) 1 := h1.scale (gs_alg hv)
  exact (a'.trans' h2 (Rat.mul_nonneg s2 v0) (Rat.mul_nonneg s2 (Rat.add_nonneg p2 p3)) (by decide) x0 b0).scale
    (HC.le_eq' (by grind))

theorem chal_avg (hC : C.OK) (hF : ∀ sel pk, C.QBnd (F sel pk) q qs) (hrt : IsRoot rt) {g : Rat}
    (hg : C.guessAdvOf F q qs ≤ g) :
    Tri (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (fin pk)))
      (EK C fun k pk => probQROM (C.G2 k pk (F (· == k) pk) (fin pk))) (C.qR2 rt q qs g) 1 := by
  have n : ∀ k : Nat, (0 : Rat) ≤ k := fun _ => Rat.natCast_nonneg
  have h := fun kp : C.Key × PK C.P => GS.hop_chalG hC (hF (· == kp.1) kp.2) hrt (fin kp.2) kp.1 kp.2
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice h
  have a := Tri.expect (C.keyGen (S := Sig.empty)) fun kp => (hx kp).2.1
  have b := Tri.expect (C.keyGen (S := Sig.empty)) (h := fun _ => 1) fun kp => (hx kp).2.2
  rw [expect_const] at b
  rw [expect_mul_left] at a
  have r := hrt _ (qdiv_nn (Rat.mul_nonneg (n (q .H21 + 2 * qs)) (Rat.le_trans guessAdvOf_nn hg)) 128)
  have e : C.guessAdvOf F q qs = (C.keyGen (S := Sig.empty)).expect fun kp =>
      probQROM (GS.gRun kp.1 kp.2 (F (· == kp.1) kp.2) (q .H21 + 2 * qs)) := guessAdvOf_eq (F := F) (q .H21 + 2 * qs)
  rw [← e] at a
  exact gs_combo a b (Rat.le_trans (div_le_div_right' (Rat.pow_nonneg (by decide))
    (Rat.mul_le_mul_of_nonneg_left hg (n _))) r.2) (Rat.le_of_lt r.1) (n _) (rt_pos hrt (qdiv_nn (n _) _)) (rt_pos hrt (qdiv_nn (n _) _))
    (expect_nonneg _ fun kp => (hx kp).1) (EK_nn _)

theorem omega_of_simG (hC : C.OK) (hF : ∀ sel pk, C.QBnd (F sel pk) q qs) (hrt : IsRoot rt)
    {mode} (hm : mode = .prp → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128)
    {η w5 g : Rat} (h0 : 0 ≤ η) (hg : C.guessAdvOf F q qs ≤ g)
    (t5 : (EK C fun k pk => probQROM (C.qSimGame (C.override (· == k)) pk (F (· == k) pk) (fin pk))) ≤ w5) :
    let ω := rt (C.treeStep qs mode η (C.qTreeAdv F fin)
        (C.qEpsK + qs / 2 ^ C.P.lam + (rt w5 + C.qR5 rt q qs) ^ 2)) + C.qR2 rt q qs g
    0 < ω ∧ (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (fin pk))) ≤ ω ^ 2 := by
  intro ω
  have t3 : Tri ((EK C fun k pk => probQROM (C.G3 k pk (F (· == k) pk) (fin pk))) - (C.qEpsK + qs / 2 ^ C.P.lam))
      (EK C fun k pk => probQROM (C.qSimGame (C.override (· == k)) pk (F (· == k) pk) (fin pk)))
      (C.qR5 rt q qs) 1 := by
    intro t ht
    have := expect_mono_on (p := C.keyGen (S := Sig.empty)) keyGen_valid
      (f := fun kp => probQROM (C.G3 kp.1 kp.2 (F (· == kp.1) kp.2) (fin kp.2)))
      (g := fun kp => (1 + t) * probQROM (C.qSimGame (C.override (· == kp.1)) kp.2 (F (· == kp.1) kp.2) (fin kp.2))
        + ((C.qEpsK + qs / 2 ^ C.P.lam) + (1 + 1 / t) * (C.qR5 rt q qs * C.qR5 rt q qs * 1))) fun kp hk => by
        obtain ⟨x, h1, h2⟩ := hop_gate (fin := fin kp.2) hC (hF (· == kp.1) kp.2) hrt hk
        have := h2 t ht
        rw [hop_sim hC hk] at this
        grind
    rw [expect_add, expect_mul_left, expect_const] at this
    unfold EK; grind
  have b3 := t3.root hrt (EK_nn _) t5 (qR5_nn hrt)
  have t1 : Tri (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (fin pk)))
      (EK C fun k pk => probQROM (C.G2 k pk (F (· == k) pk) (fin pk))) (C.qR2 rt q qs g) 1 := by
    exact chal_avg hC hF hrt hg
  have := treeStep_le hC.params hm h0 (qTreeAdv_trees (fin := fin) hF) (w := C.qEpsK + qs / 2 ^ C.P.lam + (rt w5 + C.qR5 rt q qs) ^ 2)
    (by rw [tree_lift]; unfold G3 at b3; grind)
  rw [tree_lift] at this
  have p := (hrt _ (Rat.le_trans (EK_nn _) this)).1
  have p2 := qR2G_nn (F := F) (q := q) (qs := qs) hrt hg
  exact ⟨by show 0 < _ + _; grind, t1.root hrt (EK_nn _) this p2⟩

theorem omega_boundG (hC : C.OK) (hF : ∀ sel pk, C.QBnd (F sel pk) q qs) (hrt : IsRoot rt)
    {mode} (hm : mode = .prp → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128)
    {η ε g : Rat} (h0 : 0 ≤ η) (hρ : (1 + η) * C.qRho < 1) (hg : C.guessAdvOf F q qs ≤ g)
    (hε : avg (fun x => avg fun y => ind (∀ k, C.validKey ⟨x, y⟩ k = false) *
      probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (fin ⟨x, y⟩))) ≤ ε) :
    0 < C.qOmega rt q qs mode η g F fin ε ∧
    (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (fin pk))) ≤
      C.qOmega rt q qs mode η g F fin ε ^ 2 :=
  omega_of_simG hC hF hrt hm h0 hg (sim_bound hC hF h0 hρ hε)

end

theorem omegaEuf_boundG (hC : C.OK) {F : C.QFam d (Bits × Bits)} (hF : ∀ sel pk, C.QBnd (F sel pk) q qs)
    (hrt : IsRoot rt) {mode} (hm : mode = .prp → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128)
    {η g : Rat} (h0 : 0 ≤ η) (hρ : (1 + η) * C.qRho < 1) (hg : C.guessAdvOf F q qs ≤ g) :
    0 < C.qOmegaEuf rt q qs mode η g F ∧
    (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (C.finEuf pk))) ≤
      C.qOmegaEuf rt q qs mode η g F ^ 2 := by
  refine omega_boundG hC hF hrt hm h0 hρ hg ?_
  have fs0 : 0 ≤ C.qEpsFS rt q qs := pow_two_nonneg _
  have a : avg (fun x => avg fun y => ind (∀ k, C.validKey ⟨x, y⟩ k = false) *
      probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finEuf ⟨x, y⟩))) ≤
      avg (fun x => avg fun y => C.qEpsFS rt q qs +
        probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finAmb C.finEuf ⟨x, y⟩))) := by
    refine avg_mono fun x => avg_mono fun y => ?_
    by_cases h : ∀ k, C.validKey ⟨x, y⟩ k = false
    · rw [ind_true h, Rat.one_mul]; exact hop_fs hC (hF _ _) hrt h
    · rw [ind_false h, Rat.zero_mul]; exact Rat.add_nonneg fs0 (hk_nonneg _)
  simp only [avg_add, avg_const] at a
  refine Rat.le_trans a (Rat.add_le_add_left.2 ?_)
  cases hem : C.P.em
  · exact avg_le fun x => avg_le fun y => hop_amb hC hem (hF _ _) hrt _
  · exact hop_amb_em hC hem

theorem omegaFind_boundG (hC : C.OK) {F : C.QFam d Bool} (hF : ∀ sel pk, C.QBnd (F sel pk) q qs)
    (hrt : IsRoot rt) {mode} (hm : mode = .prp → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128)
    {η g : Rat} (h0 : 0 ≤ η) (hρ : (1 + η) * C.qRho < 1) (hg : C.guessAdvOf F q qs ≤ g)
    (hz : ∀ pk, probQROM (C.G6 pk (F (fun _ => false) pk) (C.finBit pk)) = 0) :
    0 < C.qOmega rt q qs mode η g F C.finBit 0 ∧
    (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (C.finBit pk))) ≤
      C.qOmega rt q qs mode η g F C.finBit 0 ^ 2 :=
  omega_boundG hC hF hrt hm h0 hρ hg (avg_le fun x => avg_le fun y => by rw [hz, Rat.mul_zero]; exact Rat.le_refl)

theorem omegaSuf_boundG (hC : C.OK) {F : C.QFam d (Bits × Bits)} (hF : ∀ sel pk, C.QBnd (F sel pk) q qs)
    (hrt : IsRoot rt) {mode} (hm : mode = .prp → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128)
    {η g : Rat} (h0 : 0 ≤ η) (hρ : (1 + η) * C.qRho < 1) (hg : C.guessAdvOf F q qs ≤ g) :
    0 < C.qOmegaSuf rt q qs mode η g F ∧
    (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (C.finSuf pk))) ≤
      C.qOmegaSuf rt q qs mode η g F ^ 2 := by
  refine omega_boundG hC hF hrt hm h0 hρ hg ?_
  have fs0 : 0 ≤ C.qEpsFSSuf rt q qs := qEpsFSSuf_nn
  have a : avg (fun x => avg fun y => ind (∀ k, C.validKey ⟨x, y⟩ k = false) *
      probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finSuf ⟨x, y⟩))) ≤
      avg (fun x => avg fun y => C.qEpsFSSuf rt q qs +
        probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finSpr ⟨x, y⟩)) +
        probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finAmb C.finSuf ⟨x, y⟩))) := by
    refine avg_mono fun x => avg_mono fun y => ?_
    by_cases h : ∀ k, C.validKey ⟨x, y⟩ k = false
    · rw [ind_true h, Rat.one_mul]; exact suf_fs hC (hF _ _) hrt h
    · rw [ind_false h, Rat.zero_mul]
      exact Rat.add_nonneg (Rat.add_nonneg fs0 (hk_nonneg _)) (hk_nonneg _)
  simp only [avg_add, avg_const] at a
  have s := suf_spr (F := F) hC
  have b : avg (fun x => avg fun y =>
      probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (C.finAmb C.finSuf ⟨x, y⟩))) ≤
      if C.P.em then C.advQInj (C.qInjAdv F C.finSuf) else C.qEpsAmb rt q qs := by
    cases hem : C.P.em
    · exact avg_le fun x => avg_le fun y => suf_amb hC hem (hF _ _) hrt _
    · exact hop_amb_em hC hem
  grind

theorem qCmaG : QCmaG := fun s T b hT A q qs hA mode hm η h0 h8 rt hrt qrep hq g hg => by
  have hC := faest_OK s T b hT
  have hρ := qRho_lt s T b h0 h8
  generalize faest s T b = C at *
  have w := omegaEuf_boundG hC (qbnd_famRand hA) hrt hm h0 hρ hg
  have ws := omegaSuf_boundG hC (qbnd_famRand hA) hrt hm h0 hρ hg
  have f := fun hg' : C.guessAdvOf (C.famPick A (q .H3)) q qs ≤ g =>
    omegaFind_boundG hC (qbnd_famPick hA (q .H3)) hrt hm h0 hρ hg' fun pk => find_zero_pick _
  have t := EK_tri (C := C) (e := C.qEpsColl rt q qs)
    (f := fun k pk => probQROM (C.qEufWith (bits _) A k pk)) fun k pk =>
      ⟨_, hop_coll hC hA hrt (bits _) (fun _ => trivial) k pk,
        hop_h3 hC (hA.bnd pk) hrt (hq pk) (noH3_finEuf pk) (setFin_finEuf pk) k pk⟩
  have ts := EK_tri (C := C) (e := C.qEpsColl rt q qs)
    (f := fun k pk => probQROM (C.qSufWith (bits _) A k pk)) fun k pk =>
      ⟨_, suf_coll hC hA hrt (bits _) (fun _ => trivial) k pk,
        hop_h3 hC (hA.bnd pk) hrt (hq pk) noH3_finSuf setFin_finSuf k pk⟩
  have e : C.advQEUF A = EK C fun k pk => probQROM (C.qEufWith (bits _) A k pk) := hk_keyGen _
  have es : C.advQSUF A = EK C fun k pk => probQROM (C.qSufWith (bits _) A k pk) := hk_keyGen _
  have z := zeta_nn hrt (q .H3) (Rat.natCast_nonneg (a := qrep)) C.P.lam
  have r1 := t.finish (y := 1) (EK_nn _) w.1 w.2 z (by decide) (Rat.le_trans (expect_le _ fun _ => (qProbRange _ _ _).2) (by decide +kernel))
  have r2 := fun h => t.finish (EK_nn _) w.1 w.2 z (Rat.le_of_lt (f h).1) (f h).2
  have r3 := ts.finish (y := 1) (EK_nn _) ws.1 ws.2 z (by decide) (Rat.le_trans (expect_le _ fun _ => (qProbRange _ _ _).2) (by decide +kernel))
  have r4 := fun h => ts.finish (EK_nn _) ws.1 ws.2 z (Rat.le_of_lt (f h).1) (f h).2
  rw [Rat.mul_one] at r1 r3
  rw [← e] at r1 r2; rw [← es] at r3 r4
  have c : ∀ {a e x : Rat}, a - e ≤ x → a ≤ e + x := fun h => by grind
  exact ⟨⟨c r1, c r3⟩, fun h => ⟨c (r2 h), c (r4 h)⟩⟩

theorem qCmaDetG : QCmaDetG := fun s T b hT A q qs hA mode hm η h0 h8 rt hrt ρ g hg hg' => by
  have hC := faest_OK s T b hT
  have hρ := qRho_lt s T b h0 h8
  generalize faest s T b = C at *
  have w := omegaEuf_boundG hC (qbnd_famPunct hA) hrt hm h0 hρ hg
  have ws := omegaSuf_boundG hC (qbnd_famPunct hA) hrt hm h0 hρ hg
  have f := omegaFind_boundG hC (qbnd_famFind hA) hrt hm h0 hρ hg' fun pk => find_zero_punct
  have t := EK_tri (C := C) (e := C.qEpsColl rt q qs)
    (f := fun k pk => probQROM (C.qEufWith (.pure ρ) A k pk)) fun k pk =>
      ⟨_, hop_coll hC hA hrt (.pure ρ) trivial k pk,
        hop_h3_det hC (hA.bnd pk) hrt (noH3_finEuf pk) (setFin_finEuf pk) ρ k pk ([], [])⟩
  have ts := EK_tri (C := C) (e := C.qEpsColl rt q qs)
    (f := fun k pk => probQROM (C.qSufWith (.pure ρ) A k pk)) fun k pk =>
      ⟨_, suf_coll hC hA hrt (.pure ρ) trivial k pk,
        hop_h3_det hC (hA.bnd pk) hrt noH3_finSuf setFin_finSuf ρ k pk ([], [])⟩
  have e : C.advQEUFDet ρ A = EK C fun k pk => probQROM (C.qEufWith (.pure ρ) A k pk) := hk_keyGen _
  have es : C.advQSUFDet ρ A = EK C fun k pk => probQROM (C.qSufWith (.pure ρ) A k pk) := hk_keyGen _
  have r := t.finish (EK_nn _) w.1 w.2 (rt_pos hrt Rat.natCast_nonneg) (Rat.le_of_lt f.1) f.2
  have rs := ts.finish (EK_nn _) ws.1 ws.2 (rt_pos hrt Rat.natCast_nonneg) (Rat.le_of_lt f.1) f.2
  rw [← e] at r; rw [← es] at rs
  have c : ∀ {a e x : Rat}, a - e ≤ x → a ≤ e + x := fun h => by grind
  exact ⟨c r, c rs⟩

theorem qCmaSecretG : QCmaSecretG := fun s T b hT A q qs hA mode hm η h0 h8 rt hrt g hg => by
  have hC := faest_OK s T b hT
  have hρ := qRho_lt s T b h0 h8
  generalize faest s T b = C at *
  have w := omegaEuf_boundG hC (qbnd_famFixed hA) hrt hm h0 hρ hg
  have ws := omegaSuf_boundG hC (qbnd_famFixed hA) hrt hm h0 hρ hg
  have t := EK_tri (C := C) (e := C.qEpsColl rt q qs) (h := fun _ _ => 1)
    (f := fun k pk => avg fun ρ : C.Key => probQROM (C.qEufWith (.pure ρ) A k pk)) fun k pk =>
      ⟨_, by
        have h1 := avg_mono fun ρ : C.Key => hop_coll hC hA hrt (.pure ρ) trivial k pk
        rwa [avg_add, avg_const] at h1,
        hop_h3_secret hC (hA.bnd pk) hrt (noH3_finEuf pk) (setFin_finEuf pk) k pk⟩
  have ts := EK_tri (C := C) (e := C.qEpsColl rt q qs) (h := fun _ _ => 1)
    (f := fun k pk => avg fun ρ : C.Key => probQROM (C.qSufWith (.pure ρ) A k pk)) fun k pk =>
      ⟨_, by
        have h1 := avg_mono fun ρ : C.Key => suf_coll hC hA hrt (.pure ρ) trivial k pk
        rwa [avg_add, avg_const] at h1,
        hop_h3_secret hC (hA.bnd pk) hrt noH3_finSuf setFin_finSuf k pk⟩
  have e : C.advQEUFSecret A =
      EK C fun k pk => avg fun ρ : C.Key => probQROM (C.qEufWith (.pure ρ) A k pk) := by
    unfold advQEUFSecret
    rw [hk_keyGen]
    exact congrArg _ (funext fun kp => hk_bits _ _)
  have es : C.advQSUFSecret A =
      EK C fun k pk => avg fun ρ : C.Key => probQROM (C.qSufWith (.pure ρ) A k pk) := by
    unfold advQSUFSecret
    rw [hk_keyGen]
    exact congrArg _ (funext fun kp => hk_bits _ _)
  have r := t.finish (y := 1) (EK_nn _) w.1 w.2 (zeta_nn hrt _ (by decide) _) (by decide)
    (Rat.le_trans (expect_le _ fun _ => Rat.le_refl) (by decide +kernel))
  have rs := ts.finish (y := 1) (EK_nn _) ws.1 ws.2 (zeta_nn hrt _ (by decide) _) (by decide)
    (Rat.le_trans (expect_le _ fun _ => Rat.le_refl) (by decide +kernel))
  rw [← e, Rat.mul_one] at r; rw [← es, Rat.mul_one] at rs
  have c : ∀ {a e x : Rat}, a - e ≤ x → a ≤ e + x := fun h => by grind
  exact ⟨c r, c rs⟩

theorem qGuessLe : QGuessLe := fun C g hg d B => by
  have g0 := unguess_nn hg
  unfold advQGuess
  obtain ⟨N, hN⟩ := probQROM_large (B.bind fun g => .ofProg ((C.hash .H4 (C.zH4 g.1 g.2.1) 128).bind fun iv =>
    (bits C.P.lam).bind fun r => .pure (C.firstCorr r iv == g.2.2)))
  obtain ⟨L, _, hL⟩ := exists_covers N
  rw [hN L hL]
  refine Es_le fun H => ?_
  rw [run_bind]
  refine Rat.le_trans (runK_le_mul H B g0 (fun a ψ => ?_) _) ?_
  · rw [run_ofProg]
    refine Rat.mul_le_mul_of_nonneg_right ?_ (qnorm_nonneg _)
    have := hg ((H ⟨.H4, C.zH4 a.1 a.2.1⟩).setWidth 128) a.2.2
    rw [prob_eq, expect_bind, expect_bits] at this
    simpa [Prog.ev_bind, Ctx.ev_hash, ev_bits, Prog.expect, b2r_eq] using this
  · have := Rat.mul_le_mul_of_nonneg_left (qnorm_init_le d) g0
    rwa [Rat.mul_one] at this

theorem guess_q {α : Type} {F : C.QFam d α} (hF : ∀ sel pk, C.QBnd (F sel pk) q qs) (n) :
    QCounts (fun t (x : Query) => x.tag = t)
      (fun t => q t + (if t = .H23 then 2 ^ 32 else 2 * C.P.nmult + C.P.tau + 2) * qs) q (C.qGuessAdv F n) := fun t =>
  ⟨(QProg.atMost_ofProg (atMost_keyGen _ _)).bind0 fun kp _ =>
      (GS.stop_atMost _ _ _ (GS.gf_count kp.1 kp.2 (hF _ _) t)).map _,
   (QProg.cl0 _).bind0 fun kp _ => (GS.stop_atMost _ _ _ (by
      rw [qlift_eq]; exact (QProg.atMost_sim_q ((hF _ _).1 t) ()).map _)).map _⟩

theorem qGuessResources : QGuessResources := fun s T b _ A q qs hA _ _ _ _ _ _ _ n => by
  refine ⟨fun F hF => ?_, fun F hF => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl
    · exact guess_q (qbnd_famRand hA) n
    · exact guess_q (qbnd_famFixed hA) n
    · exact guess_q (qbnd_famPunct hA) n
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl
    · exact guess_q (qbnd_famPick hA _) n
    · exact guess_q (qbnd_famFind hA) n

end Faest
