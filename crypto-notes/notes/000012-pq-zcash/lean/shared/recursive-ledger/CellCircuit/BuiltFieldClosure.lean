import CellCircuit.CellRowsBlake3
import TowerProofs.NlLeafSubfields
import TowerProofs.UniformCellCoins
import TowerProofs.KeccakLaneJoin
/-! nlS closed over the 128-bit binary field Q at the built tables, coins and shape (cb ≤ 1): the extracted table satisfies the rows of the cell circuit with true BLAKE3 calls. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.CellTableRel
open TowerField BlockPlanes IP
attribute [local irreducible] instFintypeQ
abbrev F16 := fix Q 16
def thQ : Q := Q.of 0xda7b3ea2b391b4698187d87b4f75eff8
theorem th_root : thQ ^ 64 = thQ ^ 4 + thQ ^ 3 + thQ + 1 := by
  have : ∀ x : Q, x ^ 64 = (fun y => y * y)^[6] x ∧ x ^ 4 = x * x * x * x ∧ x ^ 3 = x * x * x := fun x => ⟨by simp only [Function.iterate_succ, Function.comp, Function.iterate_zero, id]; ring, by ring, by ring⟩
  simp only [this]; decide +kernel
theorem io_fix (a) : io thQ a ∈ fix Q 64 := by
  have : ∀ n (x : Q), @Eq Q (x ^ 2 ^ n) (Q.ksq n x) := fun n => by
    induction n with
    | zero => exact pow_one
    | succ n ih => intro x; rw [pow_succ' 2, pow_mul, ih, sq, mul_k]; rfl
  exact sum_mem fun i _ => by split; exacts [pow_mem (mem_fix.mpr ((this 64 _).trans (show Q.ksq 64 0xda7b3ea2b391b4698187d87b4f75eff8#128 = 0xda7b3ea2b391b4698187d87b4f75eff8#128 by decide +kernel))) _, zero_mem _]
theorem x_pow : ∀ i < 64, Q.of 2 ^ i = Q.of (2 ^ i)
  | 0, _ => rfl
  | i + 1, h => by rw [pow_succ, x_pow i (by omega)]; exact (by decide +kernel : ∀ i < 64, Q.of (2 ^ i) * Q.of 2 = Q.of (2 ^ (i + 1))) i (by omega)
def lgb (a : ℕ) : ℕ := Nat.clog 2 a + 4
/-- nlOK at margin 4 + x: the seed round and the query round err at most 2^-(132 + x) -/
def nlX (x n w H ρ A t gq : ℕ) : Prop := 16 * H + 3 * (ρ - 1) + 1 ≤ A ∧ t ∣ n ∧ n ≤ 2 ^ 16 ∧ w ^ ρ * n.choose (16 * H + 2 * (ρ - 1) + 1) * 2 ^ (132 + x) ≤ (2 ^ 64) ^ ρ * (A - ρ).choose (16 * H + (ρ - 1)) ∧
  ((max A (16 * H + 127 + (ρ - 1)) - 1) ^ t * 2 ^ 128 + t * n ^ t) * 2 ^ (132 + x) ≤ 2 ^ gq * (n ^ t * 2 ^ 128)
theorem nlX0 {n w H ρ A t gq} : nlX 0 n w H ρ A t gq ↔ nlOK n w H ρ A t gq := by simp only [nlX, nlOK, add_zero]
theorem dx (g x : ℕ) {a : ℝ} (h : a ≤ 2 ^ g) : a / Fintype.card Q ≤ 2 ^ (g + 4 + x) * (1 / 2 ^ (132 + x)) := by
  have := Coin.dd g (4 + x) h; rwa [← add_assoc, ← add_assoc] at this
noncomputable def rad : Rad Q := radL (om cbQ) fun m d => if m % 2 = 1 ∨ d + 2 < m then 1 else om cbQ (4 + d - m)
theorem rad_ok : rad.OK 4 ∧ rad.OK 5 ∧ rad.OK 2 := by
  have i : ∀ m ≤ 8, Set.InjOn (om cbQ) (range m) := fun m h a x b y => om_inj cantorQ 3 (by omega) a (by simp at x; omega) b (by simp at y; omega)
  have z : ∀ a < 8, a ≠ 0 → om cbQ a ≠ 0 := fun a h n e => n (om_inj cantorQ 3 (by omega) a h 0 (by omega) (e.trans (by simp [om])))
  refine ⟨radL_ok (i 4 (by omega)) ?_ fun d h => ?_, radL_ok (i 5 (by omega)) ?_ fun d h => by simp, radL_ok (i 2 (by omega)) ?_ fun d h => by rw [if_neg (by omega)]; exact z _ (by omega) (by omega)⟩
  · simp [sum_range_succ, om, Nat.testBit_succ, cantorQ.1]; linear_combination (1 + cbQ 1) * two0 (K := Q)
  · split; exacts [one_ne_zero, z _ (by omega) (by omega)]
  · simp; linear_combination 2 * two0 (K := Q)
  · simp [sum_range_succ, om, Nat.testBit_succ, cantorQ.1]; linear_combination cbQ 1 * two0 (K := Q)
def a5 (y : ℕ) : ℕ := 64 * (y % 5) + 16 * (y / 5 % 4) + 4 * (y / 20 % 4) + y / 80
/-- the row of symbol k of block u in a column of 2^cb blocks; four more rows go with block 0 -/
def row (cb nr u k : ℕ) : Option ℕ := if k < 8 * nr then some (8 * nr * u + k) else if u = 0 ∧ k < 8 * nr + 4 then some (8 * (nr * 2 ^ cb) + (k - 8 * nr)) else none
variable {Cell Msg S : Type} [Fintype Cell] (c : Coin Cell)
/-- NI instance bits, ZN zone columns, 16 H columns, 2^cb blocks a column, nr cells a block; every algebraic coin lies behind mx more zero bits -/
noncomputable def nlQ (cb NI ZN H nr : ℕ) (inst : ℕ → ℕ) (G : ℕ → ℕ → ℕ → Lc) (o xq mx : ℕ) : NL F16 Q Cell where
  NI := NI
  cb := cb
  off := ZN
  kd := 16 * H
  dp := 2
  nc := 8
  nt := 1 + (NI + 6) / 8
  P0 := 4095
  RD := [5, 4, 4, 4]
  MU := if cb = 0 then [] else [2 ^ cb]
  bs := cbQ
  xj := (Q.of 2 ^ ·)
  cd := (cd16 cantorQ).choose
  ro u y := row cb nr u (a5 y)
  rp := (8 * (nr * 2 ^ cb) + 4 + ·)
  rm := (8 * (nr * 2 ^ cb) + 4 + 8 + ·)
  pc i := if i = 0 then ZN - 1 else ZN + i
  Mw l k x y c := toK (φ l k x (· = .inl (y, c)))
  Mt l k x q := if l < 4 then toK (φ l k x (· = .inr q)) else 0
  gl k η I x J y c := if s4 x / 64 = 62 then ((G k (s4 x % 64) I).map fun e => ev thQ η e.2 * wf thQ inst e.1 J y c).sum else 0
  chk l x := l ≠ 0 && chkP (l - 1) (s4 x)
  uw h x := if h < 62 then (if s4 x / 64 = h then Q.of 2 ^ (s4 x % 64) else 0) else if 64 ≤ h ∧ h < 80 ∧ s4 x / 64 = 62 ∧ s4 x % 64 ∈ grp (h - 64) then 1 else 0
  pf i := if i < 8 + xq then wf thQ inst (o + i) else 0
  R := rad
  ch a := c.rd (lgb a + mx) (· 0)
  c2 := c.rd (6 + mx) fun w => (w 0, w 1)
  ct := c.rd (8 + mx) fun w i => w i
  ca := c.rd (6 + mx) fun w => (fun i => w (3 + i), fun i => w (i + i / 3 * 3))
  cs := c.rd (5 + mx) fun w => (fun i => w i, fun i => w (4 + i))
variable {c} {cb NI ZN H nr inst G o xq mx}
theorem built (col : ∀ c, (∃ k s I, c ∈ (G k s I).map (·.1)) ∨ (o ≤ c ∧ c < o + 6) → inst (c / 256) < 2 ^ NI ∧ c % 256 < 200) : Built (nlQ c cb NI ZN H nr inst G o xq mx) thQ (Q.of 2) inst G o where
  num := ⟨rfl, rfl, by show NI + 7 ≤ 8 * (1 + (NI + 6) / 8); omega⟩
  Mw _ _ _ _ _ _ := rfl
  Mt _ h _ _ _ := if_pos h
  gl _ _ _ _ _ _ _ := rfl
  chk _ _ := rfl
  uw _ _ := rfl
  pf _ _ := if_pos (by omega)
  th := th_root
  xw b h i l := by
    obtain ⟨x, e⟩ := bit_surj fun j => b j
    replace e : ∀ j < 128, x.bit j = b j := fun j m => congrFun e ⟨j, m⟩
    have := Q.apl_bit x i 64 (by omega)
    rw [KL.apl_eq, sum_congr rfl fun j m => by rw [← x_pow j (mem_range.mp m), e j (by have := mem_range.mp m; omega)], h, e i (by omega)] at this
    simpa [l, Q.bit] using this.symm.trans BitVec.getLsbD_zero
  card := by rw [card_Q]; norm_num
  col := col
theorem s4_top : s4 4095 = 4095 := by decide +kernel
theorem ch_ok (m : 8 ≤ c.n) (hx : mx ≤ 8) {a : ℕ} (h : a ≤ 2 ^ 20) : Draw (1 / 2 ^ (132 + mx)) (a / Fintype.card Q) (c.rd (lgb a + mx) (· 0)) :=
  c.one (by omega) (by have := (Nat.clog_le_iff_le_pow one_lt_two).mpr h; unfold lgb; omega) (by positivity) (dx _ mx (by exact_mod_cast Nat.le_pow_clog one_lt_two a))
theorem nl_ok (m : 8 ≤ c.n) (hx : mx ≤ 8) (b : cb ≤ 1 ∧ cb ≤ NI) : (nlQ c cb NI ZN H nr inst G o xq mx).OK (1 / 2 ^ (132 + mx)) where
  e0 := by positivity
  ch a h := ch_ok m hx (by omega)
  c2 := c.draw (π := fun w => (w 0, w 1)) (fun i : Fin 2 => i.1) (piFinTwoEquiv _) (fun _ => rfl) Fin.val_injective (fun i => by omega) (by omega) (by positivity) (dx 2 mx (by norm_num))
  ct := c.draw (π := fun w (i : Fin 8) => w i) (fun i : Fin 8 => i.1) (Equiv.refl _) (fun _ => rfl) Fin.val_injective (fun i => by omega) (by omega) (by positivity) (dx 4 mx (show ((8 : ℕ) : ℝ) ≤ _ by norm_num))
  ca := c.draw2 (a := 3) (b := 4) (3 + ·) (fun i => i + i / 3 * 3) (by decide) ⟨fun _ _ => by omega, fun _ _ => by omega⟩ (by omega) (by positivity) (dx 2 mx (by norm_num))
  cs := c.draw2 (a := 4) (b := 4) id (4 + ·) (by decide) ⟨fun _ _ => by simp; omega, fun _ _ => by omega⟩ (by omega) (by positivity) (dx 1 mx (by norm_num))
  R m h := by
    obtain rfl | rfl | rfl : m = 4 ∨ m = 5 ∨ m = 2 := by obtain rfl | rfl : cb = 0 ∨ cb = 1 := by omega
                                                         all_goals simp [nlQ] at h; omega
    exacts [⟨rad_ok.1, by omega⟩, ⟨rad_ok.2.1, le_rfl⟩, ⟨rad_ok.2.2, by omega⟩]
  ni := ⟨b.2, by show NI ≤ 8 * (1 + (NI + 6) / 8); omega, by simp only [nlQ]; split <;> simp [*]⟩
  p0 := ⟨fun h => by simp only [nlQ, s4_top]; split_ifs <;> first | omega | rfl, fun l k p => by
    simp only [nlQ]; split_ifs with h; swap; rfl
    rw [φ_add h k p (a := fun _ => false) (b := fun _ => false) (fun _ _ _ _ => rfl) fun q y => decide_eq_false fun e => by
      have := (s4_inv q (by omega)).2; rw [Sum.inr.inj e, s4_top] at this; omega, Bool.xor_self]; rfl, fun l => by simp [nlQ, chkP, s4_top]⟩
  gl k I p J y d := by
    simp only [nlQ]; split_ifs; swap; exact Deg.const _
    induction G k (s4 p % 64) I with
    | nil => exact Deg.const _
    | cons e l ih => simp only [List.map_cons, List.sum_cons, ev, sq] at ih ⊢; exact ((((Deg.const _).add ((Deg.id.mulc _).le one_le_two)).add ((Deg.id.mul Deg.id).mulc _)).mulc _).add ih
  cd := (cd16 cantorQ).choose_spec
  bs A B e := by
    have k : ∀ A : Finset (Fin 16), ∑ i ∈ A, cbQ i = om cbQ (Nat.ofBits fun i => i ∈ A) := fun A => by
      rw [om, ← sum_subset (range_mono (show 16 ≤ 32 by omega)) fun i _ n => if_neg (by simp [Nat.testBit_ofBits, mt mem_range.mpr n]), ← Fin.sum_univ_eq_sum_range fun i => if (Nat.ofBits fun i => i ∈ A).testBit i then cbQ i else 0]
      simp [Nat.testBit_ofBits]
    have := om_inj cantorQ 16 (by omega) _ (Nat.ofBits_lt_two_pow _) _ (Nat.ofBits_lt_two_pow _) ((k A).symm.trans (e.trans (k B)))
    ext i; simpa [Nat.testBit_ofBits] using congrArg (·.testBit i) this
  xj e h j l := by
    obtain ⟨b, hb⟩ := basis8 cantorQ card_Q X_out
    refine Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => e i) ?_ ⟨j, l⟩
    rw [← h, ← Fin.sum_univ_eq_sum_range fun j => (nlQ c cb NI ZN H nr inst G o xq mx).xj j * algebraMap F16 Q (e j)]
    exact sum_congr rfl fun i _ => by rw [hb, Algebra.smul_def, mul_comm]; rfl
theorem f16_64 (a : F16) : algebraMap F16 Q a ∈ fix Q 64 := by have := fix_mul 4 a.2; rwa [show 16 * 4 = 64 from rfl] at this
theorem seed_le {w N ρ a b M : ℕ} (n : 0 < N) (y : 0 < b) (x : w ^ ρ * a * 2 ^ M ≤ N ^ ρ * b) : ((w : ℝ) / N) ^ ρ * a / b ≤ 2 ^ 0 * (1 / 2 ^ M) := by
  rw [div_pow, div_mul_eq_mul_div, div_div, pow_zero, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast x
def s5 (x : ℕ) : ℕ := s4 (4 * x)
theorem s5_sum (f : ℕ → Q) : ∑ i ∈ range 1024, f (s5 i) = ∑ i ∈ range 1024, f i := by
    have : ∀ x < 1024, s5 x < 1024 ∧ s5 (s5 x) = x := fun x h => by
      have := (by decide +kernel : ∀ a < 32, ∀ b < 32, s5 (b + 32 * a) < 1024 ∧ s5 (s5 (b + 32 * a)) = b + 32 * a) (x / 32) (by omega) (x % 32) (by omega)
      rwa [Nat.mod_add_div] at this
    generalize 1024 = n at this ⊢
    exact sum_nbij' s5 s5 (fun p m => mem_range.mpr (this p (mem_range.mp m)).1) (fun p m => mem_range.mpr (this p (mem_range.mp m)).1) (fun p m => (this p (mem_range.mp m)).2) (fun p m => (this p (mem_range.mp m)).2) fun _ _ => rfl
def Sd := Fin (2 ^ 64)
@[irreducible] noncomputable instance : Fintype Sd := Fin.fintype _
theorem card_Sd : Fintype.card Sd = 2 ^ 64 := (Fintype.card_congr (show Sd ≃ Fin (2 ^ 64) from Equiv.refl _)).trans (Fintype.card_fin _)
@[irreducible] def halves : Q ≃ Sd × Sd := (BitVec.equivFin.toEquiv.trans (finProdFinEquiv (m := 2 ^ 64) (n := 2 ^ 64)).symm).trans (Equiv.prodComm _ _)
variable (c) (c' : Coin Cell) (dK : Msg → ℕ → Q) (dG : Msg → ℕ → TowerField.K) (dF : Msg → ℕ → F16) (dU : S → ℕ → F16) (d0 : S → fix Q 64)
/-- t strata of 2^nb points; c' reads the seeds; the decoders are arbitrary (with the key in the cap they depend on it) -/
noncomputable def spQ (t nb w H r As gq mx : ℕ) (h : t * 2 ^ nb ≤ 2 ^ 16) : SP F16 Q Sd (Fin 4 → Q) Msg Cell S :=
  { n := t * 2 ^ nb, w, H, r, As, t, nh := 2, pt x := ⟨_, om16 cantorQ (x.2.trans_le h)⟩, B := XP, e a := io thQ (.ofFin a), χ := Q.of 2, kk := fix Q 64, dU, d0 s := d0 s, dK, dG m i := io thQ (dG m i), dF,
    seed := c'.rd 0 fun w j => halves (w j), ch a := c.rd (lgb a + mx) (· 0), R := rad, good := (· ∉ fix Q 64), crd := (crd8 cantorQ card_Q).choose, qch := c.rd gq fun w => (fun i => w (1 + i), w 0),
    ps w j := finProdFinEquiv (j, ⟨Nat.ofBits fun b : Fin nb => (w (.ofNat 4 (j / 8))).bit (16 * (j % 8) + b), Nat.ofBits_lt_two_pow _⟩), ix := s5, zm i := i < (w + 255) / 256 * 256 }
variable {c c'} {t nb w r As gq : ℕ}
theorem sp_ok (k : nlX mx (t * 2 ^ nb) w H (r + 1) As t gq) (m : 8 ≤ c.n ∧ r < c'.n) (hx : mx ≤ 8) (b : 0 < t ∧ t ≤ 32 ∧ nb ≤ 16 ∧ gq ≤ 128 ∧ 0 < w ∧ w ≤ 2048 ∧ 16 * H + max r 127 ≤ 2048) :
    (spQ c c' dK dG dF dU d0 t nb w H r As gq mx k.2.2.1).OK (1 / 2 ^ (132 + mx)) where
  e0 := by positivity
  pt x y e := Fin.ext (om_inj cantorQ 16 (by omega) _ (x.2.trans_le k.2.2.1) _ (y.2.trans_le k.2.2.1) (congrArg Subtype.val e))
  mon := XP_mon
  comp := XP_comp
  gram z i a j b := by simp only [SP.BK, spQ, XP_map]; exact XP_gram z i a j b
  e x y e := congrArg BitVec.toFin (BitVec.xor_eq_zero_iff.mp (congrArg T.c0 (io_inj th_root (t := ⟨_, 0#64, 0#64⟩) ⟨(io_xor _ CharTwo.two_eq_zero _ _).trans (CharTwo.add_eq_zero.mpr e), io_zero _, io_zero _⟩)))
  kk := by dsimp only [spQ]; exact ⟨X_out, f16_64, fun _ => io_fix _, fun s => (d0 s).2, fun _ _ => io_fix _⟩
  crd := (crd8 cantorQ card_Q).choose_spec
  As := k.1
  nh := by simp only [spQ, decide_eq_true_eq]; exact ⟨by omega, by omega, by omega, fun _ _ => by omega⟩
  ix := s5_sum
  R := ⟨rad_ok.1, ch_ok m.1 hx (by omega)⟩
  ze := ch_ok m.1 hx (show r + H ≤ _ by omega)
  w0 := ⟨b.2.2.2.2.1, by rw [card_Sd]; positivity⟩
  seed := by
    dsimp only [spQ]
    refine c'.draw (fun i : Fin (r + 1) => i.1) (Equiv.piCongrRight fun _ => halves) (fun _ => rfl) Fin.val_injective (fun i => by omega) (by omega) (by positivity) ?_
    rw [card_Sd]; exact seed_le (Nat.two_pow_pos _) (Nat.choose_pos (by have := k.1; omega)) k.2.2.2.1
  q := by
    refine ⟨((max As (16 * H + 127 + r) - 1 : ℕ) / (t * 2 ^ nb : ℕ)) ^ t, by positivity, fun I hI => ?_, c.draw (π := fun w => ((fun i : Fin 4 => w (1 + i)), w 0)) (Sum.elim (fun i : Fin 4 => 1 + i.1) fun _ : Unit => 0)
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.funUnique _ _))) (fun _ => rfl) (by decide) (by rintro (i | i) <;> simp <;> omega) b.2.2.2.1 (by positivity) ?_⟩
    · have := q_strata (show 1 < max As (16 * H + 127 + r) by omega) (fun _ : Unit => t) (fun _ => 2 ^ nb) (fun _ => rfl) (Nat.mul_pos b.1 (by positivity)) (fun _ => finProdFinEquiv) (fun _ => finProdFinEquiv.injective) I hI
      let E : (Fin t × Fin nb → Bool) → Unit → Fin t → Fin (2 ^ nb) := fun x _ j => ⟨Nat.ofBits fun i => x (j, i), Nat.ofBits_lt_two_pow _⟩
      have bi : Function.Bijective E := ⟨fun x y z => funext fun ⟨j, i⟩ => by simpa [E] using congrArg (fun v => (v () j).1.testBit i) z,
        fun v => ⟨fun x => (v () x.1).1.testBit x.2, funext fun _ => funext fun j => Fin.ext ((Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt (v () j).2))⟩⟩
      rw [Fintype.sum_unique, ← pr_equiv (Equiv.ofBijective E bi), ← unif_bits (fun x => (Fin.ofNat 4 (x.1 / 8), ⟨16 * (x.1 % 8) + x.2, by omega⟩))] at this
      · exact (pr_mono fun w z _ j => z j).trans this
      · rintro ⟨j, i⟩ ⟨j', i'⟩ z
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at z ⊢; omega
    · have x := k.2.2.2.2; have y : 0 < t * 2 ^ nb := Nat.mul_pos b.1 (by positivity)
      simp only [spQ, Nat.add_sub_cancel, card_Q] at x ⊢
      rw [div_pow, div_add_div _ _ (by positivity) (by positivity), mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (t : ℝ)]; exact_mod_cast x
/-- rows with true calls give cellValid, and every listed gate is a true call -/
theorem sat_valid {Cert : Type} (ce : Cert) {Lg o zb cap g w} (h : Leaf.Sat Lg o zb cap g w) : ∃ y : ℕ → Rows.Out, BlakeCipher.cellValid o zb cap g (Leaf.d4 w (o + 1)) (w, fun b => (y b, ce)) ∧
    ∀ u ∈ BlakeCipher.cellGates zb cap (w, fun b => (y b, ce)), ∃ t lf k p q lo hi, Lg t lf k p q lo hi ∧ BlakeCipher.LgOf (· = u.1) t lf k p q lo hi := by
  have : ∀ b, ∃ hi, zb ≤ b → b < cap → (RowChecker.blk w b 167).getLsbD 56 → let z := RowChecker.blk w b
      Lg (z 166) (z 167 &&& 0xff000000ff) (Leaf.d4 z 176) (Leaf.d4 z 168) (Leaf.d4 z 172) (Leaf.d4 z 184) hi ∧ ((z 167).getLsbD 63 = true → Leaf.d4 z 180 = hi) := fun b => by
    by_cases x : zb ≤ b ∧ b < cap ∧ (RowChecker.blk w b 167).getLsbD 56
    · exact ((h.2.1 b x.1 x.2.1).1 x.2.2).imp fun _ y _ _ _ => y
    · exact ⟨default, fun p q r => (x ⟨p, q, r⟩).elim⟩
  choose hi e using this
  refine ⟨fun b => (BlakeCipher.outp (BlakeCipher.cvI (Leaf.d4 (RowChecker.blk w b) 176))).symm ⟨BlakeCipher.cvI (Leaf.d4 (RowChecker.blk w b) 184), BlakeCipher.cvI (hi b)⟩, ⟨h.1, rfl, h.2.2, fun b p q => ⟨fun on => ?_, (h.2.1 b p q).2⟩⟩, fun u m => ?_⟩
  · simp only [Equiv.apply_symm_apply]; exact ⟨rfl, (e b p q on).2⟩
  · obtain ⟨b, m', rfl⟩ := List.mem_map.mp m
    have m := List.mem_filter.mp m'; have l := List.mem_range'_1.mp m.1
    exact ⟨_, _, _, _, _, _, _, (e b l.1 (by omega) m.2).1, _, rfl, Equiv.apply_symm_apply ..⟩
/-- The main theorem at the built tables. x = the statement, id = the circuit number, z = min xq 8 more public words. -/
theorem nlS (k : nlX mx (t * 2 ^ nb) (8 * (nr * 2 ^ cb) + 4 + 16) H (r + 1) As t gq) (m : 8 ≤ c.n ∧ r < c'.n) (hx : mx ≤ 8) (b : 0 < t ∧ t ≤ 32 ∧ nb ≤ 16 ∧ gq ≤ 128 ∧ (nr ≤ 39 ∧ cb ≤ 1 ∧ cb ≤ NI) ∧ 16 * H + max r 127 ≤ 2048)
    (col : ∀ c, (∃ k s I, c ∈ (G k s I).map (·.1)) ∨ (o ≤ c ∧ c < o + 16) → inst (c / 256) < 2 ^ NI ∧ c % 256 < 200) {zb cap n} (hn : n ≤ 2 ^ NI) (hb : ∀ b < cap, inst b < 2 ^ NI) (lin : ∀ I s, 36 ≤ s → G 0 s I = [])
    (x : Leaf.Dg) (id : TowerField.K) (z : List TowerField.K) : let N := nlQ c cb NI ZN H nr inst G o xq mx; let P := spQ c c' dK dG dF dU d0 t nb (8 * (nr * 2 ^ cb) + 4 + 16) H r As gq mx k.2.2.1
    IOP.Safe (1 / 2 ^ (132 + mx)) (fun T a => let w := wd inst (N.bits P.w (P.ex T a)); Leaf.Sat Leaf.RealLg o zb cap (glue n G) w ∧ Leaf.d4 w (o + 1) = x ∧ w (o + 5) = id ∧ ∀ i < 8, i < xq → w (o + (8 + i)) = z.getD i 0#64)
      (P.V (N.front dK fun i => io thQ ((1#64 :: x.l ++ [id, 0#64, 0#64] ++ z).getD i 0#64))) [] := by
  intro N P
  have ok := nl_ok (NI := NI) (ZN := ZN) (H := H) (nr := nr) (inst := inst) (G := G) (o := o) (xq := xq) m.1 hx b.2.2.2.2.1.2
  have c16 := fun c x => col c (.inr x); replace col := fun c (x : _ ∨ o ≤ c ∧ c < o + 6) => col c (x.imp_right fun _ => by omega)
  have cc : cb = 0 ∧ 2 ^ cb = 1 ∨ 2 ^ cb = 2 := by obtain rfl | rfl : cb = 0 ∨ cb = 1 := by omega
                                                   exacts [.inl ⟨rfl, rfl⟩, .inr rfl]
  refine IOP.Safe.mono le_rfl (fun T a _ y => ?_) (NL.sound dK _ ok (sp_ok dK dG dF dU d0 k m hx (by obtain ⟨-, e⟩ | e := cc <;> rw [e] <;> omega)) rfl fun i (l : i < 8 * (nr * 2 ^ cb) + 4 + 16) => ?_)
  · have p := fun i l x e => pub (W := N.bits P.w (P.ex T a)) (built col) (fun _ _ _ => ok.cd.1 _ _) y (i := i) l (x := x) e
    refine ⟨sat (built col) (fun _ _ _ => ok.cd.1 _ _) y hn hb lin (io_one _), ?_, p 5 (by omega) _ rfl, fun i l u => pub' (built col) (fun _ _ _ => ok.cd.1 _ _) y (by omega) (if_pos (by omega)) (c16 _ (by omega)) (by rw [add_comm]; rfl)⟩
    rw [Leaf.d4, p 1 (by omega) _ rfl, add_assoc, add_assoc, add_assoc, p 2 (by omega) _ rfl, p 3 (by omega) _ rfl, p 4 (by omega) _ rfl]; rfl
  · have t : ∀ u < 2 ^ cb, ∀ a < 320, row cb nr u a = some i → ∃ u < 2 ^ cb, ∃ y < 320, row cb nr u (a5 y) = some i := fun u p a q e =>
      have := (by decide +kernel : ∀ a < 320, t5 a < 320 ∧ a5 (t5 a) = a) a q; ⟨u, p, _, this.1, this.2.symm ▸ e⟩
    by_cases z : i < 8 * nr; exact .inl (t 0 (Nat.two_pow_pos _) i (by omega) (by simp [row, z]))
    by_cases y : i < 8 * (nr * 2 ^ cb)
    · obtain ⟨-, e⟩ | e := cc <;> rw [e] at y; omega
      exact .inl (t 1 (by omega) (i - 8 * nr) (by omega) (by rw [row, if_pos (by omega)]; congr 1; omega))
    by_cases x : i < 8 * (nr * 2 ^ cb) + 4
    · exact .inl (t 0 (Nat.two_pow_pos _) (8 * nr + (i - 8 * (nr * 2 ^ cb))) (by omega) (by rw [row, if_neg (by omega), if_pos (by omega)]; congr 1; omega))
    · exact .inr ⟨(i - (8 * (nr * 2 ^ cb) + 4)) % 8, by omega, by simp only [nlQ]; omega⟩
/-- a built shape: 11 instance bits, 1,568 columns, 316 + 16 rows -/
example : nlOK (26 * 2 ^ 11) (316 + 16) 98 (192 + 1) 2347 26 15 := nl_shapes.2.2.1
#print axioms nlS
#print axioms sat_valid
end TowerProofs.CellTableRel
