import MoulinMajority.Counted.Proof.Forgery.AnsStub
import MoulinMajority.Counted.Proof.Forgery.Close
import MoulinMajority.Counted.Proof.Forgery.Kem
import MoulinMajority.Counted.Proof.Forgery.LawStub
import MoulinMajority.Counted.Proof.Forgery.Up
import MoulinMajority.Counted.Proof.Programs.TopCover
open Cost Cost.Circuit MoulinMajority.Counted.Forgery.Close MoulinMajority.Counted.Programs
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Forgery
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Common (Nothing)
open Moulin.Proof.Box (X)
open MoulinMajority.Counted (Prices price)
open MoulinMajority.Counted.Forgery.Close (costed More upView upHeld up_holds up_later)
variable {G : Setup} {α : Type}

theorem kem_total {n s l f q M B π T : ℕ}
    (h : s + l + l + 2 ^ 27 + 0 * π + B + n * (s + 2 ^ 27 + 0 * π) + M * (f + 14 + 0 * π + q + B) ≤ T) :
    (n + 1) * s + l + 2 ^ 26 * (n + 1) + 1 + 8 + (2 ^ 20 + 2 ^ 16 * n) + M * (f + q + 1 + 13 + B) + (l + 6 + B + 2) ≤ T := by
  rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.mul_add n, Nat.add_right_comm f] at h
  rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc (f + q) 1]
  have key (r a b w : ℕ) (ha : a + 9 + (2 ^ 20 + 2 ^ 16 * n) + 8 ≤ 2 ^ 27 + b) (h : s + l + l + 2 ^ 27 + B + (r + b) + w ≤ T) :
      r + s + l + a + 1 + 8 + (2 ^ 20 + 2 ^ 16 * n) + w + (l + 6 + B + 2) ≤ T := by omega
  exact key _ _ _ _ (by clear h; norm_num; omega) h
theorem up_total {n s a l u f q M B π T b : ℕ} (hb : b ≤ 2 ^ 16)
    (h : s + a + l + (u + u + 2 ^ 21 + 0 * π) + B + n * (s + 2 ^ 16 + 0 * π) + M * (f + 134 + 0 * π + q + B) ≤ T) :
    (n + 1) * s + a + (u + 300) + 12 + 1 + 100 + 8 + (2 ^ 20 + 2 ^ 16 * n) + M * (f + q + 21 + 100 + 13 + B) +
      (l + (u + 6) + 12 + 6 + B + b) ≤ T := by
  rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.add_zero, Nat.mul_add n, Nat.add_right_comm f] at h
  rw [Nat.add_mul, Nat.one_mul, show f + q + 21 + 100 + 13 = f + q + 134 from rfl]
  generalize n * s = r at *
  generalize M * (f + q + 134 + B) = w at *
  omega

def KemCovers (c : ℕ → ℕ) (size : ℕ) (P : KemPrices) : Prop :=
  Programs.Covers false c size (((P.seat.plus P.last).plus P.last).add (2 ^ 27) 0) (P.seat.add (2 ^ 27) 0) (P.move.add 14 0) P.square ∧
    2 ≤ c 3 ∧ 1 ≤ c 4 ∧ 1 ≤ c 6 ∧ P.ora.z = 0 ∧ P.whole.z = 0
instance {c size P} : Decidable (KemCovers c size P) := by unfold KemCovers; infer_instance
theorem kem_of {c : ℕ → ℕ → ℕ} [Data α] {last : ∀ G : Setup, α → State G → X Bool} {r : ℕ → Cost.Rep α} (P : KemPrices) {s₁ s₂ s₃ s₄ s₅ : ℕ}
    (hr : ∀ β a, (code a).size ≤ β → r β a (code a))
    (W : ∀ G (k : Kit G), WireTwo k s₁ P.square P.wireSeat P.wire P.wire') (V : ∀ G (k : Kit G), VaultCert k false s₂ P.vault)
    (C : ∀ G (k : Kit G), CoreCut k (last G) r s₃ P.core P.coreEnd) (S : ∀ G (k : Kit G), SafeCert k s₄ P.safeSeat P.safe)
    (T : ∀ G (k : Kit G), ManyCert k s₅ P.manyStart P.many) (O : ∀ G (k : Kit G), OraRoutes k P.ora)
    (F : ∀ G (k : Kit G), FunRoutes k P.whole P.head)
    (cov : KemCovers (c 0) (s₁ + 3 * (s₂ + s₃ + s₄ + s₅) + 2 ^ 24) P) (ans : More kemNums (c 0)) : Kem c α last := by
  intro G k D x ok e s cap home t len
  have h := meets ok e s cap home t len
  obtain ⟨Y, size, C⟩ := kem_chain k P (W G k) (V G k) (C G k) (S G k) (T G k) (O G k) (F G k) cov.2.2.2.2 (M := x.M) (by omega)
  obtain ⟨a, sa, plain, A⟩ := kem_ans
  refine ⟨wrapped Y clip_made.code (.num 0) a, fun y 𝒜 => ?_⟩
  intro E h𝒜
  have L : Lends E G k (bits x) (price x y) := Counted.lends y h _
  obtain ⟨R, C⟩ := C E (bits x) (price x y) y.g (far (bits x) y.g) y.ζ le_rfl
  have own := cov.1.own G x y
  simp only [Lin.add_at, Lin.plus_at, show other false y = y.ζ from rfl] at own
  have sp := Sized.out (c := clip_made.code)
  have fin := costed C (L := kemChain k x.M (last G)) (e := kemAt) (n := kemOf) (p := clip_made.code) (pre := clip k)
    (ans := fun _ => kemAns) (c := c 0) (c' := kemNums) (x := x) (y := y) (below := false) (b := 0)
    (view := fun _ => num 0) (v := .num 0) (m' := 1) (φ := nought') (Φ := fun _ => 0) (d := 0) (T := spent x y (c 0) G)
    (lands_top fun z => by cases z <;> exact le_rfl) kemAt_inj (kemAt_law k _ (bits x) (price x y) x.M (last G))
    (fun a ha => hr _ a (ha.trans (bits_ge x))) (bits_ge x) (fun i hi => clip_made.spec G k _ i hi (by omega))
    (fun _ _ _ _ => ⟨1, le_rfl, rfl⟩) (fun j s t _ => A G _ _ _ y 0 _)
    (fun j s t u => ⟨rfl, trivial, cov.2.2.1.trans (Nat.le_add_right ..), Later.nought C u⟩) plain (fun _ e => e) (Nat.zero_le _) ans
    (le_trans (by simp only [Code.size, Shape.text, Val.size, Nat.size_zero]; omega) cov.1.1) cov.1.2.1 cov.1.2.2.1 cov.2.1
    cov.2.2.2.1 (kem_total own) h𝒜
  exact ⟨fin.1, cca_close ok (fun s => (len s).1) fun i hi hs =>
    ((Close.of_same' (ε := 0) (kem_same ok (last G) h𝒜.1 i hi)).trans' (fin.2 i hs)).mono' (by simp)⟩

def UpCovered (c : ℕ → ℕ) (size : ℕ) (P : UpPrices) (p : Prices4) (e : Price) : Prop := let low := (p.on hashed).up
  Programs.Covers true c size ((((P.seat low).plus (P.start low)).plus (P.last low)).plus (((e.on hashed).plus (e.on hashed)).add (2 ^ 21) 0))
    ((P.seat low).add (2 ^ 16) 0) ((P.move low).add 134 0) P.square ∧ 2 ≤ c 3 ∧ 11 * 2 ^ 40 + 4 ≤ c 4 ∧ 11 * 2 ^ 40 ≤ c 5 ∧ 4 ≤ c 6
instance {c size P p e} : Decidable (UpCovered c size P p e) := by unfold UpCovered; infer_instance
def seen (t : Val) : Val := upView (names (shelfOf t.fst)) (streams (shelfOf t.fst)) t.fst.snd.snd.fst (cells t.snd.snd)
def stock (b : ℕ) (t : Val) : ℕ := upHeld b 520 25600 (2 ^ 13) (names (shelfOf t.fst)) (streams (shelfOf t.fst)) (cells t.snd.snd)
abbrev fieldC (i : ℕ) : Code :=
  .comp .snd (ap .get (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))))) (.num i))
def seenC : Code := .pair (fieldC 15) (.pair (fieldC 16) (.pair (.comp .fst (.comp .snd (.comp .snd .fst)))
  (.comp .snd (.comp .snd (.comp .fst (.comp .snd .snd))))))
theorem run_seen (E : Library) (t : Val) : ∃ i ≤ 100, run E seenC t = pure (seen t, i) := by
  refine ⟨_, ?_, rfl⟩
  simp only [Val.snd, Val.size]; decide
theorem size_seen : seenC.size ≤ 100 := by decide
theorem wide {M : ℕ} (h : M < 2 ^ 256) : 1 ≤ (2 ^ 19 * (M + 2) + 1).size ∧ (2 ^ 19 * (M + 2) + 1).size ≤ 300 :=
  ⟨Nat.size_pos.2 (Nat.succ_pos _), Nat.size_le.2 (by omega)⟩
theorem text_form {b : ℕ} (h : b ≤ 300) : (upForm b).text ≤ 30 := by
  have one (w : ℕ) (l : w < 2 ^ 64) : (Shape.bits w).text ≤ 3 := by
    cases w <;> simp only [Shape.bits, Shape.text, Val.size, Nat.size_zero] <;> omega
  have := one b (by omega); have := one (2 ^ 28 + 1) (by norm_num); have := one 2049 (by norm_num)
  simp only [upForm, Shape.text, Val.size, Nat.size_zero]; omega
theorem stock_lt {x : Caps} {c : ℕ → ℕ} {b i j : ℕ} {t₁ t₂ t₃ : Val} (hb : b ≤ 300) (c4 : 11 * 2 ^ 40 + 4 ≤ c 4)
    (c5 : 11 * 2 ^ 40 ≤ c 5) (hi : i ≤ 2 ^ 19 * (x.M + 2)) (hj : j ≤ 2 ^ 22 * (x.M + 2)) (h₁ : Tab 520 b i t₁)
    (h₂ : Tab 25600 (2 ^ 28 + 1) (35784 * x.M) t₂) (h₃ : Tab (2 ^ 13) 2049 (16 * j) t₃) :
    upHeld b 520 25600 (2 ^ 13) t₁ t₂ t₃ < room x c := by
  obtain ⟨⟨n₁, l₁, e₁⟩, -⟩ := h₁
  obtain ⟨⟨n₂, l₂, e₂⟩, -⟩ := h₂
  obtain ⟨⟨n₃, l₃, e₃⟩, -⟩ := h₃
  have := Nat.mul_le_mul_right (x.M + 1) c5
  have a₁ : n₁ * (4 * 520 + b + 8) ≤ 2 ^ 19 * (x.M + 2) * 2388 := Nat.mul_le_mul (l₁.trans hi) (by omega)
  have a₂ : n₂ * (4 * 25600 + (2 ^ 28 + 1) + 8) ≤ 35784 * x.M * 268537865 := Nat.mul_le_mul l₂ (by norm_num)
  have a₃ : n₃ * (4 * 2 ^ 13 + 2049 + 8) ≤ 16 * (2 ^ 22 * (x.M + 2)) * 34825 :=
    Nat.mul_le_mul (l₃.trans (Nat.mul_le_mul_left _ hj)) (by norm_num)
  have key (p q r s m w : ℕ) (a₁ : p ≤ 2 ^ 19 * (m + 2) * 2388) (a₂ : q ≤ 35784 * m * 268537865)
      (a₃ : r ≤ 16 * (2 ^ 22 * (m + 2)) * 34825) (c4 : 11 * 2 ^ 40 + 4 ≤ s) (c5 : 11 * 2 ^ 40 * (m + 1) ≤ w) :
      p + q + r + 3 < s + w := by omega
  rw [upHeld, e₁, e₂, e₃]
  exact key _ _ _ _ _ _ a₁ a₂ a₃ c4 this
theorem room_ge {x : Caps} {c : ℕ → ℕ} (c4 : 11 * 2 ^ 40 + 4 ≤ c 4) (c5 : 11 * 2 ^ 40 ≤ c 5) :
    (2 ^ 19 * (x.M + 2) + 1).size ≤ (room x c).size := by
  have := Nat.mul_le_mul_right (x.M + 1) c5
  exact Nat.size_le_size (by rw [room]; omega)
end MoulinMajority.Counted.Forgery
