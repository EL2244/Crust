import MoulinMajority.Adaptive.OnBytes.Counted.Proof.TopBill
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.TopUp
import MoulinMajority.Adaptive.OnBytes.Counted.Numbers
/-! # The five programs for each key -/
noncomputable section
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4000
namespace MoulinMajority.Adaptive.OnBytes.Code
attribute [local instance] Bad.none
open Classical Function Common Cost Cost.Val Moulin.Proof
open Cost.Data (code)
open MoulinMajority.Counted (Caps Prices bits Forgery.steps)
open MoulinMajority.Counted.Join (along run_along coreFees askFees)
open MoulinMajority.Counted.Join.Keyed (chain_same)
open MoulinMajority.Counted.Programs (lift size_below lands_hash Lin.at Lin.add_at Lin.plus_at Lins Lins.up Lins.at Lins.up_at Price.on_at Prices4.on_at)
open MoulinMajority.Counted.Programs.Box (onePrices innerPrices)
open MoulinMajority.Counted.Forgery.Lattice (prices)
open MoulinMajority.Counted.Programs.Flat (step_comp)
open MoulinMajority.Counted.Forgery (hashTo Tolls far hash_far)
open MoulinMajority.Counted.Forgery.Close (wrapped size_wrapped)
open Adaptive.Code (BookCert Lower Bottoms Probes Holding bookPrices bookFees hashFee endPrice finding toMlwe toSis toSign toStock hashAt within_of mlwe_run sis_run
  sign_run stock_run lands_signed)
open MoulinMajority.Adaptive.OnBytes.Counted (Call)
open scoped MoulinMajority.Adaptive.Counted
variable {G : Setup} {k : Kit G} {x : Caps} {y : Prices} {η : ℕ} {c c' : ℕ → ℕ}

/-! ## The fees as linear forms in the price π, the fee τ for a call of a hash and the price g of a permutation -/
def askL : Lins := (prices.on ⟨.zero, .zero, .zero, ⟨2 ^ 30, 16, 1, 0⟩⟩).up
def coreL : Lins := ⟨askL.move.add (2 ^ 29) 8, .zero, .zero, (askL.ora.add (2 ^ 29) 8).plus ⟨2 ^ 29 + 2 ^ 14, 16, 1, 0⟩⟩
def bookL : Lins := bookPrices.on (onePrices.on (innerPrices.on coreL).up).up
def actL : Lins := Lins.up ⟨actPrice.on bookL, .zero, .zero, lookPrice.on bookL⟩
def cellL : Lins := ⟨actL.move.add (2 ^ 46) 32, .zero, ⟨wholeFee 0, 0, 0, wholeFee 1 - wholeFee 0⟩, (actL.ora.add (2 ^ 29 + 2 ^ 30) 40).plus ⟨0, 0, 1, 0⟩⟩
def vaultL : Lins := vaultPrices.on (relayPrices.on cellL).up
theorem fees (π τ g : ℕ) : let ψ := bookFees π τ
    bookL.at π τ g = ψ ∧ cellL.at π τ g = cellFees π g τ ψ ∧ vaultL.at π τ g = vaultFees π g τ ψ := by
  have z : Lin.at .zero π τ g = 0 := by simp [Lin.at, MoulinMajority.Counted.Programs.Lin.zero]
  have a : askL.at π τ g = askFees π (hashFee π τ) := by
    rw [askL, Lins.up_at, Prices4.on_at, Lins.at, z]; congr 3; simp only [Lin.at, hashFee]; omega
  have c : coreL.at π τ g = coreFees π (hashFee π τ) (2 ^ 29 + 2 ^ 14 + 16 * π + τ) := by
    rw [coreFees, ← a]; simp only [coreL, Lins.at, Lin.add_at, Lin.plus_at, z]; congr 2; simp only [Lin.at]; omega
  have b : bookL.at π τ g = bookFees π τ := by simp only [bookL, Lins.up_at, Prices4.on_at, c]; rfl
  have d : actL.at π τ g = (actFees π (bookFees π τ)).up := by rw [actL, Lins.up_at, Lins.at, Price.on_at, Price.on_at, z, b]; rfl
  have e : cellL.at π τ g = cellFees π g τ (bookFees π τ) := by
    rw [cellFees, ← d]; simp only [cellL, Lins.at, Lin.add_at, Lin.plus_at, z]; congr 1 <;> simp only [Lin.at, wholeFee] <;> omega
  exact ⟨b, e, by rw [vaultL, Prices4.on_at, Lins.up_at, Prices4.on_at, e]; rfl⟩

/-! ## What a table must cover -/
/-- The last layer has a steps, b uses of the price π, t calls of a hash, and u and v uses of the solver and of the stock signer. -/
def Covers (c : ℕ → ℕ) (a b t u v : ℕ) : Prop := 49 * 2 ^ 29 ≤ c 0 ∧ (9 * 2 ^ 73 ≤ c 1 ∧ 9 * 2 ^ 36 ≤ c 2 ∧ 2 ^ 18 ≤ c 3 ∧ 2 ^ 38 ≤ c 7) ∧
  Under c 8 ((((seatPrice.on vaultL).plus (relayStart.on cellL)).plus (endPrice.on bookL)).plus ⟨2 ^ 37 + a, 3 + b, t, 0⟩) ∧
  Under c 16 ((seatPrice.on vaultL).plus (relaySeat.on cellL)) ∧ Under c 24 ((wirePrice.on vaultL).add (2 ^ 36) 1) ∧
  Under c 40 (placePrice.on vaultL) ∧ u ≤ c 32 ∧ v ≤ c 33
theorem covers : Covers (Counted.Numbers.c 0) 0 0 0 0 0 ∧ Covers (Counted.Numbers.c 1) (2 ^ 60 + 2 ^ 38) (2 ^ 19) (2 ^ 19) 0 0 ∧
    Covers (Counted.Numbers.c 2) (2 ^ 78) 0 (2 ^ 38) (2 ^ 56) (2 ^ 38) ∧ Covers (Counted.Numbers.c 3) (2 ^ 40) (2 ^ 20) 4 0 0 := by
  unfold Covers Under; decide +kernel
theorem Covers.total {a b t u v f s o b'} (h : Covers c a b t u v) : let π := price x y η; let τ := far (bits x) y.g; let ψ := bookFees π τ
    f ≤ moveBill k π y.g τ ψ + 84 → s + o + b' ≤ startBill π y.g τ ψ G x.M + endPrice.at π ψ + 2 ^ 33 + 2 * π + a + b * π + t * τ + u * y.κ + v * y.ζ →
    s + 47 + 10 + 2 ^ 20 + x.M * (f + 47 + 13 + x.B) + (o + 6 + x.B + b') ≤ Counted.spent k x y η c := by
  intro π τ ψ hf ho
  obtain ⟨-, -, h₁, h₂, h₃, h₆, h₄, h₅⟩ := h
  have b₁ : Lin.at _ π τ _ ≤ Counted.bill x y η c 8 := h₁.le; have b₂ : Lin.at _ π τ _ ≤ Counted.bill x y η c 16 := h₂.le
  have b₃ : Lin.at _ π τ _ ≤ Counted.bill x y η c 24 := h₃.le; have b₆ : Lin.at _ π τ _ ≤ Counted.bill x y η c 40 := h₆.le
  have e : x.B ≤ π := by simp only [π, price, Adaptive.Code.price, MoulinMajority.Counted.bits]; omega
  simp only [Lin.plus_at, Lin.add_at, Price.on_at, fees π τ y.g] at b₁ b₂ b₃ b₆
  simp only [moveBill, lift, startBill, pointBits, ψ] at hf ho
  have := Nat.mul_le_mul_left (Counted.width k) b₆
  have := Nat.mul_le_mul (Nat.le_add_right x.M 1)
    (show f + 47 + 13 + x.B + 2 ^ 35 ≤ Counted.bill x y η c 24 + Counted.width k * Counted.bill x y η c 40 by omega)
  have := Nat.mul_le_mul_left G.n b₂
  have := Nat.mul_le_mul_right y.κ h₄; have := Nat.mul_le_mul_right y.ζ h₅
  rw [Lin.at, Nat.add_mul 3] at b₁
  rw [Nat.mul_succ, Nat.mul_comm _ G.n, Nat.mul_comm _ G.n] at ho
  simp only [Nat.mul_add _ _ (2 ^ 35), Nat.mul_add G.n] at *
  unfold Counted.spent; omega

/-! ## The closing step -/
def viewing (p : List Bool) : Code := .pair (along (p ++ [false, false, false, false, false, true, true, false]))
  (.pair (.num 0) (.pair (along (p ++ [false, true, true, false])) (along (p ++ [true, true, false, true, true]))))
theorem run_viewing (E : Library) (p : List Bool) (t : Val) :
    run E (viewing p) t = pure (viewAt p t, 6 * p.length + 41) ∧ (viewing p).size = 6 * p.length + 41 := by
  refine ⟨?_, by simp only [viewing, Code.size, (run_along E _ t).2, Nat.size_zero, List.length_append, List.length_cons, List.length_nil]; omega⟩
  simp only [viewing, run, (run_along E _ t).1, pure_bind, Nat.size_zero, List.length_append, List.length_cons, List.length_nil]
  exact congrArg (fun n => Prog.ret (_, n)) (by omega)
theorem Built.finish {I' Q' α' : Type} {R' : Q' → Type} [Data I'] [Data Q'] [∀ z, Data (R' z)] [Data α'] [Nonempty α'] [Inj Q'] [Inj α']
    {E Y f start out p} {L : Layer (Party G → Bytes) (Call.Reply (G := G)) Win I' R' α'} {W hash b' ρ a u₁ u₂ u₃ u₄ u₅} {A : Counted.Adversary G Win}
    (C : Built E x.ε (bits x) x.M Y L W (fun i w => w = code i) (sized b') hash f start out 0 p) (hp : p.length ≤ 1)
    (hW : ∀ e n, Lands (ontoPort E W 64 e n) (Port.low (V := L.V) E R' ρ e n))
    (ha : ∀ e n ora cell (s : HiddenStore G) m rho A set v, Holding (V := L.V) e n ora → Celled e n cell → Reads s m rho A set v →
      Answers E y c' ρ e n (ansOf hash ora cell s m rho A set) a v) (more : More c' c) (cov : Covers c u₁ u₂ u₃ u₄ u₅)
    (size : Y.size + a.size + 2 ^ 10 ≤ 49 * 2 ^ 29)
    (hT : start + 47 + 10 + 2 ^ 20 + x.M * (f + 47 + 13 + x.B) + (out + 6 + x.B + b') ≤ Counted.spent k x y η c) (hA : Counted.Brief x A) :
    Counted.Timed k x y η E c A (wrapped Y .id (viewing p) a) I' R' α' ρ ∧ ∀ i : I', (code i).size ≤ 2 ^ 20 →
      Adaptive.Counted.Within ρ (x.ε * Counted.spent k x y η c) (L.run A i) (Counted.runs E A (wrapped Y .id (viewing p) a) I' R' α' i) := by
  obtain ⟨e, n, S, ora, o, cell, g, safe, key, set, r, v, s, inj, law, u, u'⟩ := C
  obtain ⟨c₀, ⟨c₁, c₂, c₃, c₇⟩, -⟩ := cov
  have b : 2 ^ 17 * (shownBits (bits x) x.M + 300) + 8 ≤ (c 1 + c 2 * x.B) * (x.M + 1) := by
    refine le_trans ?_ (Nat.mul_le_mul_right (x.M + 1) (add_le_add c₁ (Nat.mul_le_mul_right x.B c₂)))
    unfold shownBits pointBits leakBits MoulinMajority.Counted.bits; nlinarith
  have b' : 2 ^ 38 ≤ (c 1 + c 2 * x.B) * (x.M + 1) := le_trans (by unfold shownBits pointBits; omega) b
  have := Nat.mul_le_mul_right G.n c₃
  obtain ⟨h1, h2⟩ := r.close (good := fun z => (code z).size ≤ x.B) (w := x.B) (b := (c 1 + c 2 * x.B) * (x.M + 1) + c 3 * G.n) (b₀ := 2 ^ 18)
    (ι := 2 ^ 20) (B := x.B) (T := Counted.spent k x y η c) (N := x.M) (a := a) (τ := fun z => Forgery.steps y c z.kind (code z).size) (A := A) (m := 47)
    (v := viewing p) (view := viewAt p) (hW e n) inj law
    (fun z o t => ⟨⟨rfl, o, t.trans (Nat.le_add_right ..)⟩, t, fun _ _ h => reply_sized h (b'.trans (Nat.le_add_right ..)) fun _ => b.trans (Nat.le_add_right ..)⟩)
    (fun _ _ h => ⟨(keys_sized h).1, (keys_sized h).2.trans (by omega)⟩) (fun _ h => ⟨rfl, h.trans (Nat.le_add_right ..)⟩) (by omega)
    (fun t => ⟨_, by omega, (run_viewing E p t).1⟩)
    (fun j s t h z q => (ha e n _ _ _ _ _ _ _ _ (fun z => ⟨_, o z, (u z).1, (u z).2, rfl⟩) (fun z => ⟨_, g z, (u' z).1, (u' z).2, rfl⟩) (v j s t h) z q).mono
      fun _ _ _ h => ⟨h.1, by have := more.steps (y := y) (of_decide_eq_true q) (code z).size; omega⟩) s.twin
    (fun i => Within.of_calls (bad := fun z => !z.isOra ∧ x.B < (code z).size) (fun z h h' => by simpa [h] using h') (hA.1 i) (hA.2 i).1 (hA.2 i).2) hT
  refine ⟨⟨?_, h1 _ fun s q w => ⟨q, fun z o n t => (w z o t).mono fun _ _ ⟨_, h⟩ => (reply_sized h c₇ fun e => absurd e n).2⟩⟩, h2⟩
  have := size_wrapped Y .id (viewing p) a; have := (run_viewing E p (num 0)).2
  simp only [Code.size] at *; omega

theorem programs (w : ∀ G (k : Kit G), WireCert k) (v : ∀ G (k : Kit G), VaultCert k true) (r : ∀ G (k : Kit G), RelayCert k)
    (s : ∀ G, ActCert (G := G)) (b : ∀ G, BookCert (G := G) ⟨⟩) (cells : CellRoutes) (low : ∀ G, Lower (G := G) ⟨⟩) (lent : Lent)
    (bot : ∀ G, Bottoms (G := G) ⟨⟩) (probe : ∀ G, Probes (G := G) ⟨⟩) (l₁ : ∀ G (k : Kit G), Stored.RelayLaw k) (l₂ : ∀ G (k : Kit G), Stored.OnceLaw k)
    (l₃ : ∀ G (k : Kit G), ChunkLaw k) (l₄ : ∀ G (k : Kit G), Stored.ActsLaw k) (count : ∀ G (k : Kit G), Counts k) (ans : Answered c')
    (more : ∀ i < 4, More c' (Counted.Numbers.c i)) : Programs Counted.Numbers.c := by
  intro G k D x pre S h
  have hM : x.M < 2 ^ 256 := by have := h.1.2.2.2.1; omega
  obtain ⟨one, core, core', hand, find, route⟩ := low G
  have : Nonempty Reduction := ⟨⟨.id, .id, .id, .id⟩⟩
  choose! Y z hY using fun all κ hκ => built (w G k) (v G k) (r G k) (s G) (b G) cells one route (first := (KeyOnly.coreFor G.caps).first) core
    (hand.imp fun _ h => ⟨h.1.trans (by norm_num), h.2⟩) all (κ := κ) hκ hM
  choose! Y' z' hY' using fun κ hκ => built (w G k) (v G k) (r G k) (s G) (b G) cells one route (first := (Reduction.keyFree G.caps).first) core' find
    true (κ := κ) hκ hM
  obtain ⟨⟨M₁, z₁, b₁⟩, ⟨M₂, z₂, b₂⟩, b₃⟩ := bot G
  obtain ⟨M₃, z₃, b₃⟩ := b₃ pre h.1.2.2.2.2.2.2
  obtain ⟨M₄, z₄, b₄⟩ := probe G pre S h.1.2.2.2.2.2.2
  obtain ⟨⟨a, za, ha⟩, a', za', ha'⟩ := ans
  let under (Y M : Reduction) := wrapped (Lay.below Y M) .id (viewing [false])
  refine ⟨⟨fun all κ => wrapped (Y all κ) .id (viewing []) a, fun κ => under (Y' κ) M₃ a, fun κ => under (Y false κ) M₄ a',
    fun κ => under (Y false κ) M₁ a, fun κ => under (Y false κ) M₂ a⟩, fun y η A => ?_⟩
  intro E hA
  obtain ⟨L, gauss, T⟩ := lent G k D S x pre y η h
  obtain ⟨c₀, c₁, c₂, c₃⟩ := covers
  have cut : (1 : ENNReal) / 2 ^ 1000 ≤ x.ε := by simpa using gauss.slack
  have le : bits x ≤ price x y η := L.large.2.1
  have mat (u) : E.law 2 u = (unif Mat).map code ∧ E.fee 2 u ≤ 7680 * 25 := ⟨rfl, le_rfl⟩
  have size {Y M : Reduction} {a : Code} (h : Y.size ≤ 3 * 2 ^ 33 + 2 ^ 28 + 2 ^ 26) (h' : M.size ≤ 2 ^ 22) (h'' : a.size ≤ 2 ^ 16) :
    (Lay.below Y M).size + a.size + 2 ^ 10 ≤ 49 * 2 ^ 29 := by have := size_below Y M; omega
  have up (all) := upper_same (l₁ G k) (l₂ G k) (l₃ G k) (l₄ G k) (count G k) h.2.1 h.2.2.2.1 all hA.1
  have same (all κ i) := Moulin.Counted.Same.trans (.of_eq (p := forgerFalls G all κ (reduced (k := k) (Counted.onWire A)) i) (by
    rw [forgerFalls, seenFrom, ← run_trimmedFalls]; exact MoulinMajority.Counted.KeyOnly.forger_run ..))
    (chain_same (N := 2 ^ 24 * (x.M + 2)) (first := (KeyOnly.coreFor G.caps).first) (up all).1 (by omega) (up all).2 (fun _ _ _ => trivial) i)
  have same' (κ i) := Moulin.Counted.Same.trans (.of_eq (p := KeyOnly.finder G.caps (seenFrom G true κ (reduced (k := k) (Counted.onWire A))) i) (by
    rw [seenFrom, ← run_trimmedFalls]; rfl))
    (chain_same (N := 2 ^ 24 * (x.M + 2)) (C := G.caps) (κ := κ) (first := (Reduction.keyFree G.caps).first)
      (fin := fun o s => (o.2.find? (Box.Finds s.A s.T ·)).getD 0) (first' := (finding G.caps).first) (up true).1 (by omega) (up true).2 (fun _ _ _ => trivial) i)
  obtain ⟨_, b₁⟩ := b₁ E _ _ x.ε (far (bits x) y.g) 0 0 0 cut trivial
  obtain ⟨_, b₂⟩ := b₂ E _ _ x.ε (far (bits x) y.g) 0 0 0 cut trivial
  obtain ⟨_, b₃⟩ := b₃ E _ _ x.ε (far (bits x) y.g) 0 0 0 cut trivial
  obtain ⟨_, b₄⟩ := b₄ E _ _ x.ε (far (bits x) y.g) y.ζ y.κ 0 cut fun l => MoulinMajority.Counted.ev_lent (f := fun l => modq (S.solve l)) rfl le_rfl rfl
  dsimp only [hashAt] at b₁ b₂ b₃ b₄
  dsimp only [hashFee] at hY hY'
  have land {Z V f e n} (h : far (bits x) y.g ≤ f) := lands_hash (Z := Z) (V := V) (E := E) (m := 64) (e := e) (n := n) fun w hw => (hash_far w hw).trans h
  have f₀ (κ hκ all) := (hY all κ hκ E _ _ x.ε gauss y.g 0).finish (k := k) (η := η) (by decide) (fun _ _ => land (by omega))
    (fun e n o q s m r A u v => ha G _ _ E y e n o q s m r A u v mat) (more 0 (by omega)) c₀ (by have := z all κ hκ; omega)
    (c₀.total (by omega) (by omega)) hA
  have f₁ (κ hκ) := ((hY' κ hκ E _ _ x.ε gauss y.g _).bottom b₃ le_rfl id (fun _ r => r) rfl).finish (k := k) (η := η) (by decide) (fun _ _ => land le_rfl)
    (fun e n o q s m r A u v => ha G _ _ E y e n o q s m r A u v mat) (more 1 (by omega)) c₁ (size (z' κ hκ) z₃ za) (c₁.total (s := _ + 12) (f := _ + 21) (by omega) (by omega)) hA
  have f₃ (κ hκ) := ((hY false κ hκ E _ _ x.ε gauss y.g _).bottom b₁ le_rfl id (fun _ r => r) rfl).finish (k := k) (η := η) (by decide) (fun _ _ => land le_rfl)
    (fun e n o q s m r A u v => ha G _ _ E y e n o q s m r A u v mat) (more 3 (by omega)) c₃ (size (z false κ hκ) (z₁.trans (by norm_num)) za)
    (c₃.total (s := _ + 12) (f := _ + 21) (by omega) (by omega)) hA
  have f₄ (κ hκ) := ((hY false κ hκ E _ _ x.ε gauss y.g _).bottom b₂ le_rfl id (fun _ r => r) rfl).finish (k := k) (η := η) (by decide) (fun _ _ => land le_rfl)
    (fun e n o q s m r A u v => ha G _ _ E y e n o q s m r A u v mat) (more 3 (by omega)) c₃ (size (z false κ hκ) (z₂.trans (by norm_num)) za)
    (c₃.total (s := _ + 12) (f := _ + 21) (by omega) (by omega)) hA
  have f₂ (κ hκ) := ((hY false κ hκ E _ _ x.ε gauss y.g _).bottom b₄ le_rfl .inl (fun _ r => r) rfl).finish (k := k) (η := η) (a := a') (by decide)
    (fun _ _ => lands_signed (G := G) (D := D) (S := S) (T := ⟨T.bits, T.mat, T.hash⟩) le_rfl)
    (fun e n o q s m r A u v => ha' G _ _ E y e n o q s m r A u v mat fun _ => rfl) (more 2 (by omega)) c₂ (size (z false κ hκ) z₄ za')
    (c₂.total (f := _ + 21) (by omega) (by omega)) hA
  refine ⟨fun κ hκ => ⟨fun all => (f₀ κ hκ all).1, (f₁ κ hκ).1, (f₂ κ hκ).1, (f₃ κ hκ).1, (f₄ κ hκ).1⟩, fun κ hκ i => ?_⟩
  have hi := MoulinMajority.Counted.KeyOnly.size_instance i
  exact ⟨fun all => within_of (same all κ i) ((f₀ κ hκ all).2 i hi),
    within_of (.trans (.of_eq (sign_run ..)) (step_comp (L := toSign pre) (same' κ) (fun _ => .refl _) i)) ((f₁ κ hκ).2 i hi),
    within_of (.trans (.of_eq (stock_run ..)) (step_comp (L := toStock pre S) (same false κ) (fun _ => .refl _) i)) ((f₂ κ hκ).2 i hi),
    within_of (.trans (.of_eq (mlwe_run ..)) (step_comp (L := toMlwe) (same false κ) (fun _ => .refl _) i)) ((f₃ κ hκ).2 i hi),
    within_of (.trans (.of_eq (sis_run ..)) (step_comp (L := toSis) (same false κ) (fun _ => .refl _) i)) ((f₄ κ hκ).2 i hi)⟩
end MoulinMajority.Adaptive.OnBytes.Code
