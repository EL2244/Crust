import Aggregate.Counted.Statement.FlatDigest
import Aggregate.Counted.Proof.Fits
import Aggregate.Flat3.Main
import Cost.Proof.BytesFn
/-! # The flat forms with a digest fit the counted claims -/
noncomputable section
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
namespace Aggregate.Planted.OnRing
open Classical Common Cost Form Fips204 Aggregate.Flat Digest.Family Forgers
open Aggregate.Iop (Word)
open Aggregate.Iop.Compile (Cell)
open Aggregate.Iop.CompileOuter (Words)
open Cost.Data (code)

/-! ## Short codes -/
variable {α β : Type} [Data α] [Data β] {a a' n : ℕ}
theorem wider (h : Short a α) (e : a ≤ a') : Short a' α := ⟨h.1, fun x => (h.2 x).trans e⟩
theorem both (h : Short a α) (h' : Short a' β) : Short (a + a' + 1) (α × β) :=
  have : Inj α := ⟨h.1⟩; have : Inj β := ⟨h'.1⟩
  ⟨Inj.out, fun x => Nat.succ_le_succ (Nat.add_le_add (h.2 x.1) (h'.2 x.2))⟩
theorem row (n : ℕ) (h : Short a α) : Short (n * (a + 1) + 1) (Fin n → α) :=
  have : Inj α := ⟨h.1⟩
  ⟨Inj.out, fun f => by have := size_list h.2 (List.ofFn f); rwa [List.length_ofFn] at this⟩
theorem left_le (y : α × β) : (code y.1).size ≤ (code y).size := (Nat.le_add_right _ _).trans (Nat.le_succ _)
theorem bit : Short 2 Bool := ⟨Inj.out, Small.out⟩
theorem unit : Short 1 Unit := ⟨Inj.out, Small.out⟩
theorem word : Short 65 Word := ⟨Inj.out, size_word⟩
theorem residue : Short 42 (ZMod Flat.Ring.p) := ⟨Inj.out, fun x =>
  Nat.succ_le_succ (Nat.size_le.2 ((ZMod.val_lt x).trans (by decide)))⟩
theorem element : Short 176129 (RP flatRing) := row 4096 residue
theorem coins (η : ℕ) : Short (4096 * (η * 6 + 1 + 1) + 1) (Coins flatRing η) := row 4096 (row η (both bit bit))
theorem stream : Short 361285 Flat.Ring.Stream := row 5474 word
theorem address : Short 66 Addr := ⟨Inj.out, Small.out⟩
theorem planted : Short (2 ^ 22) ((Fin 1 → (Fin 1 → RP flatRing) × (Fin 1 → Coins flatRing 128)) × Flat.Ring.Stream) :=
  wider (both (row 1 (both (row 1 element) (row 1 (coins 128)))) stream) (by decide)
theorem size_signature (pk M : Bytes) (D) : (code (signatureOf real pk M D)).size ≤ 8 * 3309 + 2 :=
  (size_bytes _).trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (signatureOf_length _ _ _)) 2)
theorem secret : Short (2 ^ 22) (Fin 1 → Secret flatRing) := wider (row 1 (row 1 (coins 8))) (by decide)

/-! ## The setting and the roles -/
variable {b : Bound} {S : ProofSystem (Table × Flat.Shown)} {words : List Word → S.Pf} [Data S.In] [Data S.Out] {c : ℕ}
theorem ite_cases {α : Type} {P : α → Prop} {c : Prop} {_ : Decidable c} {x y : α} (h : P x) (h' : P y) : P (if c then x else y) := by
  split_ifs <;> assumption
theorem few_le (y : Said) : (code (few y)).size ≤ (code y).size := by
  unfold few; split_ifs
  · exact le_rfl
  · have (v : Val) : 1 ≤ v.size := by cases v <;> simp [Val.size]
    exact Nat.succ_le_succ (Nat.add_le_add (this _) (Nat.succ_le_succ (Nat.add_le_add_right (this _) _)))
theorem setting (cells : Short (2 ^ 25) S.In) (values : Short (2 ^ 14) S.Out)
    (calls : ∀ x π, (S.verify x π).Calls (fun _ => true) c) : (flatDigest b S words).Fits (2 ^ 22) c (2 ^ 25) (2 ^ 14) where
  codes := ⟨Inj.out (α := Bytes), Inj.out (α := Bytes), Inj.out (α := Bytes), Inj.out (α := Said × List Word), fun e => e.elim⟩
  short := ⟨wider values (by decide), wider address (by decide), wider stream (by decide), wider unit (by decide), cells.1⟩
  values := ⟨values.2, (wider unit (by decide)).2⟩
  keys ξ := ((fits agrees b).keys ξ).trans (by decide)
  signed sk m rnd := ((fits agrees b).signed sk m rnd).trans (by decide)
  calls _ _ _ := calls_map _ (calls _ _)
  cells _ _ _ := calls_none (fun x => decide_eq_false (Nat.not_lt.2 (cells.2 x))) _
  pairs y := by
    have h := pairs_fit (b := b) (few y.1)
    have e := (few_le y.1).trans (left_le (α := Said) (β := List Word) y)
    exact ⟨h.1.trans e, fun x hx => (h.2 x hx).trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 e))⟩
  named y := by
    have e : (few y.1).2.1.length ≤ 1024 := by unfold few; split_ifs with h; exacts [h, Nat.zero_le _]
    refine (List.length_map _).trans_le ((Finset.length_sort _).trans_le (le_trans ?_ e))
    change (claimed (few y.1)).signers.card ≤ _
    unfold claimed
    refine ite_cases (P := fun x : Claim => x.signers.card ≤ (few y.1).2.1.length) ?_ (Nat.zero_le _)
    exact (List.toFinset_card_le ((few y.1).2.1.map Prod.fst)).trans_eq (List.length_map _)
  placed _ _ := rfl
theorem forger_fits : (Planted.forger (flatDigest b S words)).Fits (2 ^ 22) (2 ^ 16) where
  short := ⟨secret, planted, wider unit (by decide)⟩
  codes := Inj.out (α := Bytes × Bytes)
  ends z T log := by
    obtain ⟨y, e, s, k⟩ := z
    cases e with
    | none =>
      change (code (([], []) : Bytes × Bytes)).size ≤ _
      rw [size_pair, size_bytes]; exact le_trans (by decide) (Nat.le_add_left _ _)
    | some e =>
      change (code (α := Bytes) e.2).size + (code (signatureOf real e.1 e.2 _)).size + 1 ≤
        _ + (Nat.size 1 + 1 + ((code (α := Bytes) e.1).size + (code (α := Bytes) e.2).size + 1) + 1) + _
      exact le_trans (Nat.succ_le_succ (Nat.add_le_add_left (size_signature _ _ _) _)) (by omega)
theorem tester_fits (good) (r : Fin flatRing.width) : (ringTester b S words good r).Fits (2 ^ 22) (2 ^ 16) where
  short := ⟨secret, wider (both (row 1 (row 1 (both (coins 128) element))) stream) (by decide),
    wider (row 1 (both (row 1 element) element)) (by decide)⟩
  codes := Inj.out (α := Prop)
  ends _ _ _ := (Small.out (α := Prop) _).trans (le_trans (by decide) (Nat.le_add_left _ _))

/-! ## The bounds -/
theorem reader_hashes {X : Setting} {U : ℕ} (B : Planted.Player X U) {n : ℕ} (h : ∀ i, (B i).Calls (·.isRight) n) :
    Hashes (reader B).whole n := fun pk T s => by
  have := h (pk, s)
  unfold Lazy.Reader.whole reader
  clear h
  generalize B (pk, s) = p at this
  induction p generalizing n with
  | ret _ => trivial
  | draw _ _ ih => exact fun x => ih x (this x)
  | ask x _ ih =>
    rcases x with ((x | x | x) | x) | x
    exacts [⟨this.1, fun r => ih r (this.2 r)⟩, ⟨this.1, fun r => ih r (this.2 r)⟩, ⟨this.1, fun r => ih r (this.2 r)⟩,
      ih (T x) (this.2 (T x)), ⟨this.1, fun r => ih r (this.2 r)⟩]
section
variable {ι : Type} {S : ι → ProofSystem (Table × Flat.Shown)} {words : ∀ e, List Word → (S e).Pf} [∀ e, Data (S e).In]
  [∀ e, Data (S e).Out] {ok : ι → Prop} {ε : ℕ → ℝ}
theorem byDigest_of (hF : Planted.Forger) (hT : Tester) (fit : ∀ e b, (flatDigest b (S e) (words e)).Fits (2 ^ 22) c (2 ^ 25) (2 ^ 14))
    (bound : ∀ e b, ok e → DigestOnDemand b (S e) ε) : ByDigest S words ok c ε := fun U => by
  choose M size rest using hF U
  choose T size' rest' using fun u => hT U u 1
  refine ⟨M, T, fun u => ⟨(size u).trans (by omega), (size' u).trans (by rw [Nat.size_one]; omega)⟩, fun e b he =>
    ⟨⟨fit e b, forger_fits, tester_fits⟩, fun p x B hB => ?_⟩⟩
  have one (u) := rest u (flatDigest b (S e) (words e)) _ _ _ _ _ (fit e b) forger_fits p x B hB
  have two (u good r) := rest' u (flatDigest b (S e) (words e)) flatRing Flat.Ring.source.write good r _ _ _ _ _ rfl
    (fit e b) (tester_fits good r) p x B hB
  have K := bound e b he U x.n 0 (reader B) (reader_hashes B fun i => (hB i).2.2.1)
  refine ⟨fun u => ⟨(one u).1, fun good r => (two u good r).1, (one u).2, fun good r => (two u good r).2⟩,
    K.1.trans_eq ?_, K.2.1.trans_eq ?_⟩
  · exact congrArg (ε x.n + ·) (Finset.sum_congr rfl fun u _ => congrArg (· + _) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun r _ => (two u (S e).rel r).2.symm) (one u).2.symm))
  · exact Finset.sum_congr rfl fun u _ => congrArg (· + _) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun r _ => (two u ⊤ r).2.symm) (one u).2.symm)
theorem priced_by (s : DigestSteps) (hc : c ≤ 4096) (h : ByDigest S words ok c ε) (d : ℕ) : PricedBy S words ok c ε d := by
  obtain ⟨M, T, size, rest⟩ := h 1024
  have z : 2 ^ 13 + 2 ^ 5 * Nat.size 1024 ≤ 2 ^ 14 := by decide
  refine ⟨M, T, fun u => ⟨(size u).1.trans z, (size u).2.trans z⟩, fun e he => ⟨(rest e priced he).1, fun ζ x B hB ho => ?_⟩⟩
  have low := (rest e priced he).2 (digestPrices (2 ^ 44) ζ) x B hB
  have high := (rest e priced he).2 (digestPrices d ζ) x B hB
  refine ⟨fun u => ⟨⟨costs_mono (low.1 u).1 ((s.1 _ ζ _ x c hc 0 (Nat.zero_le _) ho).trans_eq (by simp)),
    fun r => costs_mono ((low.1 u).2.1 ⊤ r) ((s.1 _ ζ _ x c hc 1 le_rfl ho).trans_eq (by simp)),
    fun r => costs_mono ((high.1 u).2.1 _ r) ((s.1 _ ζ _ x c hc 1 le_rfl ho).trans_eq (by simp))⟩,
    (low.1 u).2.2.1, (low.1 u).2.2.2 ⊤, (high.1 u).2.2.2 _⟩, high.2.1.trans_eq ?_, low.2.2⟩
  exact congrArg (ε x.n + ·) (Finset.sum_congr rfl fun u _ => congrArg (· + _) (congrArg (_ + ·)
    ((high.1 u).2.2.1.trans (low.1 u).2.2.1.symm)))
end
theorem size_cell3 (x : Option (Fin 8 → Word) × Cell (Outer.Named Flat3.Srt (Fin 8 → Word))) : (code x).size ≤ 2 ^ 25 := by
  obtain ⟨o, c⟩ := x
  cases c with
  | leaf t i r => exact size_cell (o, .leaf t i r)
  | keys l => exact size_cell (o, .keys l)
  | round c i v m => exact size_cell (o, .round c i v m)
  | node p l r =>
    have := size_maybe (b := 8 * 66 + 1) o fun f _ => size_words f
    have := size_fin (k := 8) le_rfl p.tree; have := size_fin (k := 8) le_rfl p.height; have := size_fin (k := 32) le_rfl p.index
    have := size_words (n := 6) l; have := size_words (n := 6) r
    have : (code (1 : ℕ)).size ≤ 2 := by decide
    rw [size_pair]
    change _ + (code ((1 : ℕ), p.tree, p.height, p.index, (l : Fin 6 → Word), (r : Fin 6 → Word))).size + 1 ≤ _
    simp only [size_pair]; omega
end Aggregate.Planted.OnRing
namespace Aggregate.Planted
section
open OnRing Forgers Aggregate.Flat
theorem digest_fits (e b) : (flatDigest b (digestBy e) id).Fits (2 ^ 22) 2048 (2 ^ 25) (2 ^ 14) :=
  setting ⟨(fits agrees .least).codes.2.2.2.1, size_cell⟩ (wider (row 110 word) (by decide)) fun x π =>
    ⟨show 1 ≤ 2048 by decide, fun _ => ⟨show 1 ≤ 2047 by decide, fun u => ⟨show 1 ≤ 2046 by decide, fun _ =>
      calls_via _ (calls_via _ (((digest_fails ringOwes Flat.digestMeaning x.1).1 x π).2 u))⟩⟩⟩
theorem whole_fits (e b) : (flatDigest b (wholeBy e) id).Fits (2 ^ 22) 4096 (2 ^ 25) (2 ^ 14) :=
  setting ⟨Cost.Inj.out (α := Option (Fin 8 → Iop.Word) × Iop.Compile.Cell (Outer.Named Flat3.Srt (Fin 8 → Iop.Word))), size_cell3⟩
    (wider (row 216 word) (by decide)) fun x π =>
    ⟨show 1 ≤ 4096 by decide, fun _ => ⟨show 1 ≤ 4095 by decide, fun u => ⟨show 1 ≤ 4094 by decide, fun _ =>
      calls_via _ (calls_via _ (Flat3.verify_calls Flat3.frontShaped π u))⟩⟩⟩
theorem clash_congr {T : Iop.Compile.Sorts} {G G' : Iop.Compile.Game T} (hd : G.dig = G'.dig) (hc : G.cv = G'.cv) {D}
    (h : G.system.sys.ST D) : G'.system.sys.ST D := by
  have key : G.key = G'.key := by funext c u; cases c <;> simp only [Iop.Compile.Game.key, hd, hc]
  obtain ⟨c, c', u, u', h1, h2, h3, h4, h5⟩ := h
  exact ⟨c, c', u, u', h1, h2, h3, h4, show G'.key c u = G'.key c' u' from key ▸ h5⟩
theorem fails_by {T : Iop.Compile.Sorts} {St : Type} (X : Outer.Check T St) (e) {c bad} {clash : (Iop.Compile.Cell T → Option T.Val) → Prop}
    (F : X.plain.Fails c bad) (he : ∀ R D x π, ¬ clash D → e R D x π = X.extract R D x π) (hb : ∀ R D, clash D → bad R D) :
    ({ X with extract := e } : Outer.Check T St).plain.Fails c bad := ⟨F.1, fun x π R D h1 h2 h3 => by
  by_cases k : clash D
  exacts [hb R D k, F.2 x π R D h1 h2 fun u => h3 (show X.rel x (e R D x π) from he R D x π k ▸ u)]⟩
theorem digest_extracts_by {e} (he : DigestAgrees e) (T : Table) : ((digestBy e).on (Under T)).Extracts Flat.error := by
  have h : (Outer.Check.named { coreAt T with extract := e } (·.2.hashes) Reader.cv).Bounds (Iop.CompileOuter.nums 378) 2048 :=
    Outer.Proof.compileNamed Reader.Srt _ (withDigest T).game _ _ _ _ Reader.cv 2046
      (rules (digest_numbers T) (digest_sound ringOwes T)) (Iop.CompileOuter.nums_ok 378)
      (fails_by (coreAt T) e (digest_fails ringOwes Flat.digestMeaning T) he fun R D k => .inr (clash_congr
        (show Reader.dig = Reader.dig from rfl) (show Reader.cv = Reader.cv from rfl) k))
  exact fun n P hP => (h.1 n P hP).trans (le_of_eq (by simp [Flat.error, Iop.CompileOuter.nums]; ring))
theorem whole_extracts_by {e} (he : WholeAgrees e) (T : Table) : ((wholeBy e).on (Under T)).Extracts Flat3.error := by
  have h : (Outer.Check.named { Flat3.coreAt T with extract := e } (·.2.hashes) Flat3.cv).Bounds Flat3.nums 4096 :=
    Outer.Proof.compileNamed Flat3.Srt _ (Flat3.gameAt T) _ _ _ _ Flat3.cv 4094
      (Flat3.rules_at Flat3.frontShaped Flat3.frontSound T) ⟨by simp [Flat3.numsOf], by simp [Flat3.numsOf],
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by decide)), le_rfl⟩
      (fails_by (Flat3.coreAt T) e (Flat3.fails Flat3.frontShaped Flat3.frontSound Flat.meaning Flat.digestMeaning T) he
        fun R D k => .inr (clash_congr (show Flat3.dig = Flat3.dig from rfl) (show Flat3.cv = Flat3.cv from rfl) k))
  exact fun n P hP => (h.1 n P hP).trans (le_of_eq (by simp [Flat3.error, Flat3.numsOf, show Flat3.Frame.hw = 6 from rfl]; ring))
theorem digest_of (hF : Planted.Forger) (hT : Tester) : Planted.DigestBound := ⟨⟨fun _ _ _ _ _ => rfl, rfl⟩,
  byDigest_of hF hT digest_fits fun e _ he => digestOnDemand (S := digestBy e) (read := id) (fun _ _ h => h) (digest_extracts_by he)⟩
theorem whole_of (hF : Planted.Forger) (hT : Tester) : WholeBound := ⟨⟨fun _ _ _ _ _ => rfl, rfl⟩,
  byDigest_of hF hT whole_fits fun e _ he => digestOnDemand (S := wholeBy e) (read := id) (fun _ _ h => h) (whole_extracts_by he)⟩
end
theorem digestSteps_le : DigestSteps := by
  refine ⟨fun d ζ a x c hc m hm ho => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have s : Nat.size 1024 = 11 := by decide
  have e : x.o * x.o ≤ 2 ^ 32 * x.o := Nat.mul_le_mul_right _ ho
  unfold steps digestRounded digestPrices
  rw [s]
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  all_goals
    dsimp only
    ring_nf at *
    omega
theorem digestPriced_of (h : DigestBound) (h' : WholeBound) : DigestPriced :=
  ⟨OnRing.priced_by digestSteps_le (by decide) h.2 _, OnRing.priced_by digestSteps_le le_rfl h'.2 _⟩
end Aggregate.Planted
