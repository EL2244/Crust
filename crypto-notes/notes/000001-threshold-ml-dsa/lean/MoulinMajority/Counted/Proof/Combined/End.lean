import MoulinMajority.Counted.Proof.Combined.Kem
import MoulinMajority.Counted.Proof.Combined.LawStub
import MoulinMajority.Counted.Proof.Combined.Nums
import MoulinMajority.Counted.Proof.Coordinator.PlanLast
import MoulinMajority.Counted.Proof.Coordinator.TopEnd
import MoulinMajority.Counted.Proof.Forgery.AnsStub
import MoulinMajority.Counted.Proof.Programs.TopCover
import MoulinMajority.Counted.Proof.Programs.TopUp
open Cost Cost.Circuit MoulinMajority.Approvals MoulinMajority.Counted.Cheaters MoulinMajority.Counted.Forgery MoulinMajority.ManyKeys
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Combined
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Common (Nothing)
open MoulinMajority.OnBytes (End)
open MoulinMajority.Counted.Cheaters (Above HubCert GateCert ProbeCert LastCert CoreWith Prices searching spare scale scale_at lastLins endOf moves told lost' lends searches search wide_le paid second)

def Fitting (Q : Cheaters.Above) (c₀ c : ℕ → ℕ) : Prop := (∀ j < 5, c₀ (48 + 16 * j) + 6 ≤ Q.a ∧ c₀ (49 + 16 * j) ≤ Q.b ∧
    c₀ (50 + 16 * j) ≤ 300 + 2 * if 2 < j then 2 ^ 17 else 0) ∧
  More c₀ c ∧ Q.gateEnd.move = 0 ∧ 2 ≤ c 3 ∧ 1 ≤ c 4 ∧ 2 ^ 16 ≤ c 46
instance {Q c₀ c} : Decidable (Fitting Q c₀ c) := by unfold Fitting More; infer_instance
def KemCovers (c : ℕ → ℕ) (size : ℕ) (Q : Cheaters.Above) (P : KemPrices) (e a b : Price) : Prop :=
  let B := b.on (lastLins P); let f := (Cheaters.moveOf P B).add 14 0
  Cheaters.Covers false spare kemBits c size ((((P.seat.plus (lastL Q ⟨0, 0, 2, 0⟩ f)).plus (endOf P B e)).plus ((a.on (lastLins P)).plus (Cheaters.scale (2 ^ 8) B))).add (2 ^ 27) 0)
    (P.seat.add (2 ^ 27) 0) ((moveL Q ⟨0, 0, 2, 0⟩ f).plus (Cheaters.scale (2 ^ 8) B)) (Q.times * P.square) Q.seat (Q.search + 2 ^ 9)
instance {c size Q P e a b} : Decidable (KemCovers c size Q P e a b) := by unfold KemCovers; infer_instance
theorem kem_sum {n M B S V L E A Z ψ s r V' L' q T : ℕ} (m₁ : V ≤ V' + q) (m₂ : L ≤ L')
    (own : S + L' + E + (A + 2 ^ 8 * Z) + 2 ^ 27 + B + n * (S + 2 ^ 27) + M * (V' + 2 ^ 8 * Z + q + B) + (M + 1) * (s * n + (r + 2 ^ 9) * ψ) ≤ T) :
    (n + 1) * S + 2000 + 2 ^ 26 * (n + 1) + 1 + 2 ^ 21 + 2 ^ 16 * n + M * (V + s * n + r * ψ + B) +
      (L + (E + (A + 2 ^ 9 * ψ + (M + 2 ^ 7 * (M + 2)) * Z)) + B + 2) ≤ T := by
  have u := Nat.mul_le_mul_left M m₁
  refine le_trans ?_ own
  have e₁ : (n + 1) * S + 2000 + 2 ^ 26 * (n + 1) + 1 + 2 ^ 21 + 2 ^ 16 * n + M * (V + s * n + r * ψ + B) +
      (L + (E + (A + 2 ^ 9 * ψ + (M + 2 ^ 7 * (M + 2)) * Z)) + B + 2) = n * S + S + 67174400 * n + M * V + M * (s * n) + M * (r * ψ) + M * B +
      L + E + A + 512 * ψ + 129 * (M * Z) + 256 * Z + B + 69208019 := by ring
  have e₂ : S + L' + E + (A + 2 ^ 8 * Z) + 2 ^ 27 + B + n * (S + 2 ^ 27) + M * (V' + 2 ^ 8 * Z + q + B) + (M + 1) * (s * n + (r + 2 ^ 9) * ψ) =
      n * S + S + 134217728 * n + M * (V' + q) + M * (s * n) + M * (r * ψ) + M * B + L' + E + A + 512 * ψ + 256 * (M * Z) + 256 * Z + B +
      134217728 + s * n + r * ψ + 512 * (M * ψ) := by ring
  rw [e₁, e₂]; omega
theorem near_le (β π g ζ : ℕ) : near g ≤ Lin.at ⟨0, 0, 2, 0⟩ π (Forgery.far β g) ζ := by
  have := Nat.mul_le_mul_left g (show 2 ^ 18 + 400 ≤ 2 * (big β / 1088 + 300) by simp only [big]; omega)
  simp only [near, Forgery.far, Lin.at, Nat.mul_left_comm g 2] at *; omega
theorem kem_of {c : ℕ → ℕ → ℕ} (Q : Cheaters.Above) {sH sG : ℕ} {K : ∀ G (k : Kit G), ℕ → ℕ → _root_.Cost.Rep (Approvals.Hosts G)}
    (H : ∀ G (k : Kit G), HubCert k sH Q.hub Q.seat Q.search) (T : ∀ G (k : Kit G), GateCert k (K G k) sG Q.gate Q.gateEnd)
    (P : KemPrices) (e a b : Price) {s₁ s₂ s₃ s₄ s₅ s₆ : ℕ}
    (W : ∀ G (k : Kit G), ProbeCert k s₁ P.square P.wireSeat P.wire P.wire' e) (V : ∀ G (k : Kit G), VaultCert k false s₂ P.vault)
    (C : ∀ G (k : Kit G), CoreWith k s₃ P.core) (S : ∀ G (k : Kit G), SafeCert k s₄ P.safeSeat P.safe)
    (M : ∀ G (k : Kit G), ManyCert k s₅ P.manyStart P.many) (O : ∀ G (k : Kit G), OraRoutes k P.ora)
    (F : ∀ G (k : Kit G), FunRoutes k P.whole P.head) (L : ∀ G (k : Kit G), LastCert k (K G k) lost' s₆ a b)
    (flat : P.ora.z = 0 ∧ P.whole.z = 0)
    (cov : KemCovers (c 0) (sH + 3 * sG + 3 * s₁ + 9 * (s₂ + s₃ + s₄ + s₅ + s₆) + 2 ^ 26) Q P e a b) (fit : Fitting Q kemNums (c 0)) :
    Kem c := by
  intro G k D x ok ε s cap home t len caps n hn level
  have h := meets ok ε s cap home t len
  have hM : x.M ≤ 2 ^ 73 := by unfold OnBytes.Caps at caps; tauto
  obtain ⟨g₀, L, sg⟩ := L G k level
  obtain ⟨Y, size, C⟩ := probed_chain (α := LayerOutput G (End G)) k P e (b.on (lastLins P)) (W G k) (V G k) (C G k) (S G k) (M G k) (O G k)
    (F G k) flat (M := moves x.M) (by simp only [moves]; omega) g₀
  obtain ⟨r, sa, plain, A⟩ := kem_ans
  have sp := Sized.out (c := clip_made.code)
  obtain ⟨Z, sZ, top⟩ := top_costed (K := 0) (I' := ManyKeys.Hosts k → Bytes) (R' := Ask.Reply (ι := ManyKeys.Hosts k)) (α' := Bool)
    (α := LayerOutput G (End G)) Q (H G k) (T G k) hn hM Y clip_made.code (.num 0) r .id (by decide)
  refine ⟨Z, fun z y 𝒜 => ?_⟩
  intro E h𝒜
  have both : Costed x (Cheaters.paid z k D y) (c 0) 𝒜 Z (ManyKeys.Hosts k → Bytes) (Ask.Reply (ι := ManyKeys.Hosts k)) Bool (spent x y (c 0) G)
      (fun u => Forgery.steps y.toPrices (c 0) u.kind (code u).size) false ∧ ∀ i, (code i).size ≤ 2 ^ 20 + 2 ^ 16 * G.n →
      _root_.Cost.Close (2 ^ 14) (0 * (spent x y (c 0) G : ℕ)) ((kemTop z k n x.M (lost' level)).run 𝒜 i) (runs (Cheaters.paid z k D y) 𝒜 Z _ _ _ i) := by
    have l := Cheaters.lends z y h
    have sr : Searches (Cheaters.paid z k D y) z x.B (search x y) := searches z (x := x) y _
    have own := Covers.top cov G x y
    have big := l.large
    obtain ⟨g, eg⟩ : ∃ g, Forgery.far (Cheaters.bits x) y.g = g := ⟨_, rfl⟩
    have ns : near y.g ≤ Lin.at ⟨0, 0, 2, 0⟩ (Cheaters.price x y) g y.ζ := eg ▸ near_le ..
    simp only [eg, second, Bool.false_eq_true, if_false] at own
    obtain ⟨R, C⟩ := C (Cheaters.paid z k D y) (Cheaters.bits x) (Cheaters.price x y) y.g g y.ζ eg.le (lost' level)
      (told (K G k) x.B (Cheaters.bits x) x.M (2 ^ 7 * (x.M + 2)))
      ((a.on (lastLins P)).at (Cheaters.price x y) g y.ζ + 2 ^ 9 * search x y +
        (x.M + 2 ^ 7 * (x.M + 2)) * (b.on (lastLins P)).at (Cheaters.price x y) g y.ζ)
      fun j o u wo wu hj ho hu => (L _ (Cheaters.bits x) (Cheaters.price x y) 0 ((lastLins P).at (Cheaters.price x y) g y.ζ) z x.B (search x y) x.M _ j o u
        wo wu (by omega) (wide_le x) ho hu).mono (fun _ _ => id) (by rw [Price.on_at, Price.on_at]; exact le_of_eq (by ring))
    have m₁ := move_le Q ⟨0, 0, 2, 0⟩ ((Cheaters.moveOf P (b.on (lastLins P))).add 14 0) (g := g) (ζ := y.ζ) (Q := P.square * Cheaters.bits x * Cheaters.bits x) big.2.1
    have m₂ := last_le Q ⟨0, 0, 2, 0⟩ ((Cheaters.moveOf P (b.on (lastLins P))).add 14 0) (g := g) (ζ := y.ζ) (Q := P.square * Cheaters.bits x * Cheaters.bits x) big.2.1
      fit.2.2.1
    have e₀ : ((Cheaters.moveOf P (b.on (lastLins P))).add 14 0).at (Cheaters.price x y) g y.ζ + P.square * Cheaters.bits x * Cheaters.bits x =
        (Cheaters.moveOf P (b.on (lastLins P))).at (Cheaters.price x y) g y.ζ + P.square * Cheaters.bits x * Cheaters.bits x + 1 + 13 := by
      rw [Lin.add_at]; omega
    rw [e₀] at m₁ m₂
    have c4 := fit.2.2.2.2.1
    have c6 := cov.2.2.2.1
    have fin := top z y _ (Cheaters.bits x) (Cheaters.price x y) (search x y) 0 (wide_le x) _ g ns eg.le (probedChain k (moves x.M) (lost' level)) (clip k)
      (fun _ => kemAns) kemAt kemOf _ R _ _ 0 2 _ _ _ _ 1 0 (c 0) kemNums id (fun _ => num 0) nought' (fun _ => 0) false
      C (lands_top fun u => by cases u <;> exact le_rfl) (fun o v ho => ⟨v, 1, rfl, ho, by omega⟩)
      (fun i hi => clip_made.spec G k _ i hi (by omega)) (fun _ _ _ _ => ⟨1, le_rfl, rfl⟩) (fun j s t _ => A G _ _ _ y.toPrices 0 _)
      (fun j s t u => ⟨rfl, trivial, c4.trans (Nat.le_add_right ..), R, j, Cert'.void C hostKeys, u,
        fun j' _ _ v => ⟨⟨j', v⟩, 0, trivial, le_rfl⟩⟩) fit.1 fit.2.1 (Nat.zero_le _) (kemTop_inj _)
      (kemTop_law z k _ _ (Cheaters.bits x) (Cheaters.price x y) n x.M (lost' level)) _ 2 plain (fun _ e => e)
      (le_trans (by simp only [Code.size, Shape.text, Val.size, Nat.size_zero] at sZ ⊢; omega) cov.1)
      cov.2.1 cov.2.2.1 fit.2.2.2.1 (by omega) fit.2.2.2.2.2 (spent x y (c 0) G) (kem_sum m₁ m₂ (by
        simpa only [Lin.add_at, Lin.plus_at, scale_at, Nat.mul_assoc Q.times, Nat.zero_mul, add_zero] using own)) 𝒜 h𝒜
    exact fin
  refine ⟨both.1, ?_⟩
  exact cca_close ok (fun s => (len s).1) fun i hi hs =>
    ((Close.of_same' (ε := 0) (kemTop_same z ok h𝒜.1 level i hi)).trans' (both.2 i hs)).mono' (by simp)

def UpCovers (c : ℕ → ℕ) (size : ℕ) (Q : Cheaters.Above) (P : UpPrices) (p : Prices4) (e : Price) : Prop :=
  let low := (p.on Programs.hashed).up; let f := (P.move low).add 134 0
  Cheaters.Covers true spare kemBits c size (((((P.seat low).plus (P.start low)).plus (P.last low)).plus (lastL Q ⟨0, 0, 0, 1⟩ f)).plus
    (((e.on Programs.hashed).plus (e.on Programs.hashed)).add (2 ^ 22) 0)) ((P.seat low).add (2 ^ 16) 0) (moveL Q ⟨0, 0, 0, 1⟩ f) (Q.times * P.square) Q.seat Q.search ∧
  258 * (11 * 2 ^ 40) + 4 ≤ c 4 ∧ 256 * (11 * 2 ^ 40) ≤ c 5
instance {c size Q P p e} : Decidable (UpCovers c size Q P p e) := by unfold UpCovers; infer_instance
def least (i : ℕ) : ℕ := if i = 4 then 11 * 2 ^ 40 + 4 else 11 * 2 ^ 40
theorem room_le {x : Caps} {c : ℕ → ℕ} (c4 : 258 * (11 * 2 ^ 40) + 4 ≤ c 4) (c5 : 256 * (11 * 2 ^ 40) ≤ c 5) :
    room { x with M := moves x.M } least ≤ room x c := by
  have := Nat.mul_le_mul_right (x.M + 1) c5
  have key (K m p q : ℕ) (a : 258 * K + 4 ≤ p) (b : 256 * K * (m + 1) ≤ q) : K + 4 + K * (2 ^ 8 * (m + 2) + 1) ≤ p + q := by
    have : K + 4 + K * (2 ^ 8 * (m + 2) + 1) = 258 * K + 4 + 256 * K * (m + 1) := by ring
    omega
  exact key _ _ _ _ c4 this
theorem up_sum {n M B S a l u V L V' L' q s r ψ π b T : ℕ} (hb : b ≤ 2 ^ 16) (m₁ : V ≤ V' + q) (m₂ : L ≤ L')
    (own : S + a + l + L' + (u + u + 2 ^ 22 + 0 * π) + B + n * (S + 2 ^ 16 + 0 * π) + M * (V' + q + B) + (M + 1) * (s * n + r * ψ) ≤ T) :
    (n + 1) * S + a + (u + 300) + 12 + 1 + 100 + 2 ^ 21 + 2 ^ 16 * n + M * (V + s * n + r * ψ + B) + (L + (l + (u + 6) + 12) + B + b) ≤ T := by
  have w := Nat.mul_le_mul_left M m₁
  refine le_trans ?_ own
  have e₁ : (n + 1) * S + a + (u + 300) + 12 + 1 + 100 + 2 ^ 21 + 2 ^ 16 * n + M * (V + s * n + r * ψ + B) + (L + (l + (u + 6) + 12) + B + b) =
      n * S + S + a + 2 * u + 65536 * n + M * V + M * (s * n) + M * (r * ψ) + M * B + L + l + B + b + 2097583 := by ring
  have e₂ : S + a + l + L' + (u + u + 2 ^ 22 + 0 * π) + B + n * (S + 2 ^ 16 + 0 * π) + M * (V' + q + B) + (M + 1) * (s * n + r * ψ) =
      n * S + S + a + 2 * u + 65536 * n + M * (V' + q) + M * (s * n) + M * (r * ψ) + M * B + L' + l + B + 4194304 + s * n + r * ψ := by ring
  rw [e₁, e₂]; omega
end MoulinMajority.Counted.Combined
