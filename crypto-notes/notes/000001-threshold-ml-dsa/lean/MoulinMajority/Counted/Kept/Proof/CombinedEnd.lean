import MoulinMajority.Counted.Kept.Proof.CombinedClaims
import MoulinMajority.Counted.Kept.Proof.CombinedMain
import MoulinMajority.Counted.Proof.Combined.End
open Cost Cost.Circuit MoulinMajority.Approvals MoulinMajority.Counted.Cheaters MoulinMajority.Counted.Combined MoulinMajority.Counted.Forgery MoulinMajority.Counted.Programs MoulinMajority.ManyKeys
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Kept.Combined
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs MoulinMajority.Counted.Combined
open Cost.Data (code)
open Common (Nothing)
open MoulinMajority.OnBytes (End)
open MoulinMajority.Counted.Cheaters (Above HubCert GateCert ProbeCert LastCert CoreWith Prices searching spare scale scale_at lastLins endOf moves told lost' lends searches search wide_le paid second)

def KemAns (c : ℕ → ℕ) : Prop := ∃ a : Code, a.size ≤ 2 ^ 14 ∧ Cost.Plain (fun _ => false) a 2 ∧ ∃ N, text N ≤ 2 ^ 22 ∧
  ∀ (G : Setup) (Q' : Type) [Data Q'] (R' : Q' → Type) [∀ x, Data (R' x)] x E (y : Prices) [Throws E] [Tolls E y.g],
    Forgery.Answers (G := G) (R' := R') E y kemNums 0 kemAt kemOf kemAns a false nought' (num 0) ∧
      Served G x E c R' false N a nought' (num 0)
def KeyAns (c : ℕ → ℕ) : Prop := ∃ a : Code, a.size ≤ 2 ^ 14 ∧ Cost.Plain (fun _ => false) a 2 ∧ ∀ b, 1 ≤ b → b ≤ 300 → ∃ N, text N ≤ 2 ^ 22 ∧
  ∀ (G : Setup) x E (y : Prices) [Throws E] [Tolls E y.g] (shelf : Programs.Shelf G) rho A set v, b ≤ (room x c).size →
    Forgery.Reads shelf rho A set b v → Forgery.Answers (R' := Nothing) E y keyNums b Forgery.keyAt keyRead
      (upAns (fun y => call (R := Two Nothing (Two UpV fun _ : Bytes => Out)) (.inr (.inr y))) shelf rho A set) a false (upForm b) v ∧
      Served G x E c Nothing false N a (upForm b) v
def SisAns (c : ℕ → ℕ) : Prop := ∃ a : Code, a.size ≤ 2 ^ 14 ∧ Cost.Plain anyCall a 2 ∧ ∀ b, 1 ≤ b → b ≤ 300 → ∃ N, text N ≤ 2 ^ 22 ∧
  ∀ (G : Setup) x E (y : Prices) [Throws E] [Tolls E y.g] (shelf : Programs.Shelf G) rho A set v, b ≤ (room x c).size →
    Forgery.Reads shelf rho A set b v → Forgery.Answers (R' := fun _ : Bytes => Out) E y sisNums b sisAt sisOf
      (upAns (fun y => call (R := Two (fun _ : Bytes => Out) (Two UpV Nothing)) (.inl y)) shelf rho A set) a true (upForm b) v ∧
      Served G x E c (fun _ : Bytes => Out) true N a (upForm b) v
theorem kem_of {c : ℕ → ℕ → ℕ} (Q : Cheaters.Above) {sH sG : ℕ} {K : ∀ G (k : Kit G), ℕ → ℕ → Cost.Rep (Approvals.Hosts G)}
    (H : ∀ G (k : Kit G), HubCert k sH Q.hub Q.seat Q.search) (T : ∀ G (k : Kit G), GateCert k (K G k) sG Q.gate Q.gateEnd)
    (P : KemPrices) (e a b : Price) {s₁ s₂ s₃ s₄ s₅ s₆ : ℕ}
    (W : ∀ G (k : Kit G), ProbeCert k s₁ P.square P.wireSeat P.wire P.wire' e) (V : ∀ G (k : Kit G), VaultCert k false s₂ P.vault)
    (C : ∀ G (k : Kit G), CoreWith k s₃ P.core) (S : ∀ G (k : Kit G), SafeCert k s₄ P.safeSeat P.safe)
    (M : ∀ G (k : Kit G), ManyCert k s₅ P.manyStart P.many) (O : ∀ G (k : Kit G), OraRoutes k P.ora)
    (F : ∀ G (k : Kit G), FunRoutes k P.whole P.head) (L : ∀ G (k : Kit G), LastCert k (K G k) lost' s₆ a b)
    (flat : P.ora.z = 0 ∧ P.whole.z = 0)
    (cov : KemCovers (c 0) (sH + 3 * sG + 3 * s₁ + 9 * (s₂ + s₃ + s₄ + s₅ + s₆) + 2 ^ 26) Q P e a b) (fit : Combined.Fitting Q kemNums (c 0))
    (ans : KemAns (c 0)) : Kem c := by
  intro G k D x ok ε s cap home t len caps n hn level
  have h := meets ok ε s cap home t len
  have hM : x.M ≤ 2 ^ 73 := by unfold OnBytes.Caps at caps; tauto
  obtain ⟨g₀, L, sg⟩ := L G k level
  obtain ⟨Y, size, C⟩ := probed_chain (α := LayerOutput G (End G)) k P e (b.on (lastLins P)) (W G k) (V G k) (C G k) (S G k) (M G k) (O G k)
    (F G k) flat (M := moves x.M) (by simp only [moves]; omega) g₀
  obtain ⟨r, sa, plain, N, sN, A⟩ := ans
  have sp := Sized.out (c := clip_made.code)
  obtain ⟨Z, sZ, top⟩ := top_costed (K := 0) (I' := ManyKeys.Hosts k → Bytes) (R' := Ask.Reply (ι := ManyKeys.Hosts k)) (α' := Bool)
    (α := LayerOutput G (End G)) Q (H G k) (T G k) hn hM Y clip_made.code (.num 0) r .id (by decide)
  refine ⟨Z, fun z y 𝒜 => ?_⟩
  intro E h𝒜
  have both : (Combined.Fast x y (Cheaters.paid z k D y) (c 0) 𝒜 Z (ManyKeys.Hosts k → Bytes) (Ask.Reply (ι := ManyKeys.Hosts k)) Bool false ∧
      Linked x y (Cheaters.paid z k D y) (c 0) 𝒜 Z (ManyKeys.Hosts k → Bytes) (Ask.Reply (ι := ManyKeys.Hosts k)) Bool false) ∧ ∀ i, (code i).size ≤ 2 ^ 20 + 2 ^ 16 * G.n →
      Cost.Close (2 ^ 14) (0 * (Combined.spent x y (c 0) G : ℕ)) ((kemTop z k n x.M (lost' level)).run 𝒜 i) (Combined.runs (Cheaters.paid z k D y) 𝒜 Z _ _ _ i) := by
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
      (fun _ => kemAns) kemAt kemOf _ R _ _ 0 2 _ _ _ _ 1 0 (c 0) kemNums id (fun _ => num 0) nought' (fun _ => 0) false N
      C (lands_top fun u => by cases u <;> exact le_rfl) (fun o v ho => ⟨v, 1, rfl, ho, by omega⟩)
      (fun i hi => clip_made.spec G k _ i hi (by omega)) (fun _ _ _ _ => ⟨1, le_rfl, rfl⟩) (fun j s t _ => (A G _ _ x _ y.toPrices).1)
      (fun j s t _ => (A G _ _ x _ y.toPrices).2)
      (fun j s t u => ⟨rfl, trivial, c4.trans (Nat.le_add_right ..), R, j, Cert'.void C hostKeys, u,
        fun j' _ _ v => ⟨⟨j', v⟩, 0, trivial, le_rfl⟩⟩) fit.1 fit.2.1 (Nat.zero_le _) (kemTop_inj _)
      (kemTop_law z k _ _ (Cheaters.bits x) (Cheaters.price x y) n x.M (lost' level)) _ 2 plain (fun _ e => e)
      (le_trans (by simp only [Code.size, Shape.text, Val.size, Nat.size_zero] at sZ ⊢; omega) cov.1)
      cov.2.1 cov.2.2.1 fit.2.2.2.1 (by omega) fit.2.2.2.2.2 (kem_sum m₁ m₂ (by
        simpa only [Lin.add_at, Lin.plus_at, scale_at, Nat.mul_assoc Q.times, Nat.zero_mul, add_zero] using own)) 𝒜 h𝒜
    exact fin
  refine ⟨both.1, ?_⟩
  exact cca_close ok (fun s => (len s).1) fun i hi hs =>
    ((Close.of_same' (ε := 0) (kemTop_same z ok h𝒜.1 level i hi)).trans' (both.2 i hs)).mono' (by simp)
end MoulinMajority.Counted.Kept.Combined
