import Refine.Nunatak.Proof.Dealer.Defs
import Refine.Nunatak.Proof.Relations
/-! # The tables of a proof are the model's -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Adder (Bit bit Slot Local carryAt)

/-- A table of bytes as a sequence of bits, zero past its end. -/
def bitsSeq (l : List U8) : ℕ → ZMod 2 := fun i => (l[i]?).elim 0 fun b => (b.val : ZMod 2)
abbrev Rel := (side : Side) → Fin Engine.cap → Fin side.coords → List (List Bit × Bit)
/-- The relations of each coordinate, by the crate's side. -/
def rustRel (proof : nunatak.adder.Proof) (rel : Rel) : nunatak.adder.Side → ℕ → List (List Bit × Bit)
  | .Nonce => flat .nonce (rel .nonce)
  | .Commit => flat .commit (rel .commit)
  | side => fun _ => (products side proof).map fun n => (List.replicate n 0, 0)
theorem rustRel_band (proof rel c) : (rustRel proof rel .BandNonce c).map (·.1.length) = products .BandNonce proof ∧
    (rustRel proof rel .BandCommit c).map (·.1.length) = products .BandCommit proof := by
  simp [rustRel, Function.comp_def]
/-- Each coordinate has the products of the proof. -/
def Sized (proof : nunatak.adder.Proof) (rel : Rel) : Prop := ∀ side c, (rustRel proof rel side c).map (·.1.length) = products side proof

theorem bitsSeq_of {l : List U8} {T : List Bit} (h : nats l = T.map (·.val)) : bitsSeq l = seqOf T := by
  funext i
  have := congrArg (·[i]?) h
  simp only [nats, List.getElem?_map] at this
  unfold bitsSeq seqOf
  rw [List.getD_eq_getElem?_getD]
  cases a : l[i]? <;> cases b : T[i]? <;> simp only [a, b, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at this ⊢
  · rfl
  · simp only [Option.elim, Option.getD_some, this, ZMod.natCast_zmod_val]
theorem filter_mod (n : ℕ) {x : ℕ} (hx : x < 16) :
    (List.range (16 * n)).filter (· % 16 = x) = (List.range n).map (x + 16 * ·) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, List.range_add, List.filter_append, ih, List.range_succ (n := n), List.map_append, List.filter_map]
    congr 1
    have : ((fun y => decide (y % 16 = x)) ∘ fun y => 16 * n + y) = fun y => decide (y % 16 = x) := by
      funext y; simp [Nat.mul_add_mod]
    rw [this, show (List.range 16).filter (fun y => decide (y % 16 = x)) = [x] by interval_cases x <;> rfl]
    simp [Nat.add_comm]
variable {rq : Request} {rel : Rel} {proof : nunatak.adder.Proof}
theorem lane_eq {f K x : ℕ} (hx : x < 16) :
    lane (flat .nonce (rel .nonce)) f (flat .commit (rel .commit)) K x = proofLane (rustRel proof rel) f K x := by
  rw [lane, show f * Side.coords .nonce = 16 * (80 * f) by simp only [Side.coords]; omega,
    show K * Side.coords .commit = 16 * (96 * K) by simp only [Side.coords]; omega, filter_mod _ hx, filter_mod _ hx,
    List.flatMap_map, List.flatMap_map]
  rfl
theorem lane_out {a b : ℕ → List (List Bit × Bit)} {f K x : ℕ} (hx : 16 ≤ x) : lane a f b K x = [] := by
  have e (n : ℕ) : (List.range n).filter (· % 16 = x) = [] := List.filter_eq_nil_iff.2 fun y _ => by simp; omega
  simp only [lane, e, List.flatMap_nil, List.append_nil]
theorem batchTables_eq : batchTables rq rel =
    tablesOf (lane (flat .nonce (rel .nonce)) rq.plan.fresh (flat .commit (rel .commit)) rq.plan.attempts.length) := rfl
theorem batchTables_fst (h : Sized proof rel) :
    (batchTables rq rel).1 = laneProducts proof rq.plan.fresh rq.plan.attempts.length := by
  rw [batchTables_eq, tablesOf]
  dsimp only
  rw [lane_eq (by norm_num), proofLane_products h]
theorem laneProducts_sum (f K : ℕ) : (laneProducts proof f K).sum =
    80 * f * (products .Nonce proof).sum + 96 * K * (products .Commit proof).sum := by
  simp [laneProducts, List.sum_flatten]
theorem laneProducts_length (f K : ℕ) : (laneProducts proof f K).length =
    80 * f * (products .Nonce proof).length + 96 * K * (products .Commit proof).length := by
  simp [laneProducts, List.length_flatten]
theorem products_dealer' : (products .Nonce .Dealer).sum = 70 ∧ (products .Commit .Dealer).sum = 64 ∧
    (products .Nonce .Dealer).length = 35 ∧ (products .Commit .Dealer).length = 32 := by decide
theorem products_first : (products .Nonce .First).sum = 40 ∧ (products .Commit .First).sum = 39 ∧
    (products .Nonce .First).length = 16 ∧ (products .Commit .First).length = 15 := by decide
theorem products_le : 0 < (products .Commit proof).sum ∧ 0 < (products .Commit proof).length ∧
    (products .Nonce proof).sum ≤ 70 ∧ (products .Commit proof).sum ≤ 70 ∧ (products .Nonce proof).length ≤ 70 ∧
    (products .Commit proof).length ≤ 70 := by cases proof <;> decide
theorem dealer_slots (p : Plan) : (laneProducts .Dealer p.fresh p.attempts.length).sum = dealerSlots p := by
  rw [laneProducts_sum, products_dealer'.1, products_dealer'.2.1, dealerSlots]; omega
theorem signer_slots (p : Plan) : (laneProducts .First p.fresh p.attempts.length).sum = signerSlots p := by
  rw [laneProducts_sum, products_first.1, products_first.2.1, signerSlots]; omega
/-- The lanes of a batch have under 2^20 products and relations. -/
theorem lane_le {p : Plan} (ok : p.Ok) : (laneProducts proof p.fresh p.attempts.length).sum ≤ 2 ^ 20 ∧
    (laneProducts proof p.fresh p.attempts.length).length ≤ 2 ^ 20 := by
  obtain ⟨a, -, b, -⟩ := ok
  obtain ⟨-, -, c, d, e, f⟩ := products_le (proof := proof)
  rw [laneProducts_sum, laneProducts_length]
  simp only [Engine.cap] at a b
  exact ⟨by nlinarith, by nlinarith⟩
theorem sized_dealer₁ (L : (side : Side) → Fin Engine.cap → Fin side.coords → Local side.n) :
    Sized .Dealer fun side k i => Adder.dealerRel₁ side.shape (L side k i) := by
  intro side c; cases side
  exacts [dealerRels_two false _ rfl, dealerRels_two false _ rfl, (rustRel_band ..).1, (rustRel_band ..).2]
theorem sized_dealer₂ (L : (side : Side) → Fin Engine.cap → Fin side.coords → Local side.n) :
    Sized .Dealer fun side k i => Adder.dealerRel₂ side.shape (L side k i) := by
  intro side c; cases side
  exacts [dealerRels_two true _ rfl, dealerRels_two true _ rfl, (rustRel_band ..).1, (rustRel_band ..).2]
theorem sized_signer₁ (j : Signer) (L : (side : Side) → Fin Engine.cap → Fin side.coords → Local side.n) :
    Sized .First fun side k i => Adder.signerRel₁ side.shape j (L side k i) := by
  intro side c; cases side
  exacts [signerRel₁_products rfl j _, signerRel₁_products rfl j _, (rustRel_band ..).1, (rustRel_band ..).2]
theorem sized_signer₂ (j : Signer) (r e t : (side : Side) → Fin Engine.cap → Fin side.coords → ℕ → Bit) :
    Sized .First fun side k i => Adder.signerRel₂ side.shape j (r side k i) (e side k i) (t side k i) := by
  intro side c; cases side
  exacts [signerRel₂_products rfl j _ _ _, signerRel₂_products rfl j _ _ _, (rustRel_band ..).1, (rustRel_band ..).2]
theorem dealer_shape {A s seedA seedB} (ok : rq.plan.Ok) : (dealerTable A rq s seedA seedB 0).1.sum = dealerSlots rq.plan ∧
    (dealerTable A rq s seedA seedB 0).1.sum ≤ 2 ^ 20 ∧ (dealerTable A rq s seedA seedB 0).1.length ≤ 2 ^ 20 := by
  have e : (dealerTable A rq s seedA seedB 0).1 = _ := batchTables_fst (sized_dealer₁ (localAtDealer A rq s seedA seedB 0))
  rw [e]; exact ⟨dealer_slots _, lane_le ok⟩
theorem seq_eq {T : List Bit} {G : ℕ → List Bit} {m : ℕ} (hm : 0 < m) (len : T.length = 16 * m)
    (h : ∀ x < 16, ∀ s < m, seqOf T (x * m + s) = (G x).getD s 0) (out : ∀ x, 16 ≤ x → G x = []) :
    seqOf T = fun p => (G (p / m)).getD (p % m) 0 := by
  funext p
  by_cases e : p / m < 16
  · rw [← h _ e _ (Nat.mod_lt _ hm), Nat.div_add_mod']
  · rw [out _ (by omega), seqOf, List.getD_eq_default _ _ (len ▸ (Nat.le_div_iff_mul_le hm).1 (by omega))]; rfl
theorem tableOf_length {n : Option nunatak.adder.Planes} {c : nunatak.adder.Planes} {cn cc wn wc : ℕ}
    (hn : ∀ P ∈ n, P.words.val = wn) (h0 : n = none → wn = 0) (hc : c.words.val = wc) :
    (tableOf (n.map (·, cn)) (c, cc)).length = 16 * (4 * wn * cn + 4 * wc * cc) := by
  cases n with
  | none => simp [tableOf, laneOf, h0 rfl, hc, List.length_flatMap]; ring
  | some P => simp [tableOf, laneOf, hn P rfl, hc, List.length_flatMap]; ring

/-- **The tables.** On parts that hold the relations of each coordinate, engine.tables gives the model's tables. -/
theorem tables_spec (ok : rq.plan.Ok) (h : Sized proof rel) {n : Option nunatak.adder.Part} {c : nunatak.adder.Part}
    (hn : n.isSome ↔ 0 < rq.plan.fresh) (pn : ∀ P ∈ n, IsPart P (20 * rq.plan.fresh) (flat .nonce (rel .nonce)))
    (pc : IsPart c (24 * rq.plan.attempts.length) (flat .commit (rel .commit))) :
    nunatak.engine.tables n c ⦃ t => bitsSeq t.1.val.val = (batchTables rq rel).2.1 ∧ bitsSeq t.2.val.val = (batchTables rq rel).2.2 ∧
      t.1.val.val.length = 16 * (batchTables rq rel).1.sum ∧ t.2.val.val.length = 16 * (batchTables rq rel).1.length ⦄ := by
  obtain ⟨a, -, b, b', -⟩ := id ok
  have K : 0 < rq.plan.attempts.length := List.length_pos_iff.2 b'
  obtain ⟨s₀, l₀, s₁, s₂, l₁, l₂⟩ := products_le (proof := proof)
  simp only [Engine.cap] at a b
  have cnt (side : nunatak.adder.Side) : (factorsOf (rustRel proof rel side 0)).length = (products side proof).sum ∧
      (rustRel proof rel side 0).length = (products side proof).length :=
    ⟨by rw [factorsOf_length, h], by rw [← h side 0, List.length_map]⟩
  have z : n = none → 20 * rq.plan.fresh = 0 := by rintro rfl; simp at hn; omega
  refine WP.spec_mono (relations.tables n c (products .Nonce proof).sum (products .Nonce proof).length
    (products .Commit proof).sum (products .Commit proof).length (20 * rq.plan.fresh) (24 * rq.plan.attempts.length)
    (by omega) (by omega) (by omega) (by nlinarith) (by nlinarith) (fun P hP => ⟨?_, (cnt .Nonce).1 ▸ (pn P hP).1,
      (cnt .Nonce).2 ▸ (pn P hP).2.1⟩) ((cnt .Commit).1 ▸ pc.1) ((cnt .Commit).2 ▸ pc.2.1)) fun t ⟨e₁, e₂⟩ => ?_
  · have := hn.1 (by rw [Option.mem_def.1 hP]; rfl); omega
  have len₁ : (tableOf (n.map (·.factors, (products .Nonce proof).sum)) (c.factors, (products .Commit proof).sum)).length =
      16 * (laneProducts proof rq.plan.fresh rq.plan.attempts.length).sum := by
    have := tableOf_length (n := n.map (·.factors)) (cn := (products .Nonce proof).sum) (cc := (products .Commit proof).sum)
      (fun P hP => by obtain ⟨Q, hQ, rfl⟩ := Option.mem_map.1 hP; exact (pn Q hQ).1.1) (fun e => z (by simpa using e)) pc.1.1
    rw [Option.map_map] at this
    rw [laneProducts_sum]; refine this.trans ?_; ring
  have len₂ : (tableOf (n.map (·.linear, (products .Nonce proof).length)) (c.linear, (products .Commit proof).length)).length =
      16 * (laneProducts proof rq.plan.fresh rq.plan.attempts.length).length := by
    have := tableOf_length (n := n.map (·.linear)) (cn := (products .Nonce proof).length)
      (cc := (products .Commit proof).length)
      (fun P hP => by obtain ⟨Q, hQ, rfl⟩ := Option.mem_map.1 hP; exact (pn Q hQ).2.1.1) (fun e => z (by simpa using e))
      pc.2.1.1
    rw [Option.map_map] at this
    rw [laneProducts_length]; refine this.trans ?_; ring
  have fst := batchTables_fst (rq := rq) h
  have at' (x) (hx : x < 16) := tables_at (r := rustRel proof rel) hn pn pc h hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bitsSeq_of e₁, seq_eq (G := fun x => (lane (flat .nonce (rel .nonce)) rq.plan.fresh (flat .commit (rel .commit))
      rq.plan.attempts.length x).flatMap (·.1)) (by rw [laneProducts_sum]; positivity) len₁
      (fun x hx s hs => by rw [(at' x hx).1 s hs, lane_eq hx, List.flatMap_def]; rfl) (fun x hx => by rw [lane_out hx]; rfl), ← fst]
    rfl
  · rw [bitsSeq_of e₂, seq_eq (G := fun x => (lane (flat .nonce (rel .nonce)) rq.plan.fresh (flat .commit (rel .commit))
      rq.plan.attempts.length x).map (·.2)) (by rw [laneProducts_length]; positivity) len₂
      (fun x hx s hs => by rw [(at' x hx).2 s hs, lane_eq hx]; rfl) (fun x hx => by rw [lane_out hx]; rfl), ← fst]
    rfl
  · rw [fst, ← len₁]; simpa [nats] using congrArg List.length e₁
  · rw [fst, ← len₂]; simpa [nats] using congrArg List.length e₂

end Refine.Nunatak.Engine
