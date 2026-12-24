import Proof.Dsa.Claims.Layers
/-! # The routines that end in a forward NTT -/
namespace PQ.Dsa
open Isa Spec Spec.Dsa Math.Dsa Lanes
open Spec.Keccak (little)

/-- The first 128 words are the NTT whose entries are the variables from v on. -/
def transformed (π : Nat → Nat) (scale : Int) (bound v : Nat) : List Fact :=
  (List.range 256).flatMap fun k => [.range (piece 0 32 k true) (-bound) bound, .cong (piece 0 32 k true) ⟨0, [(scale, v + π k)]⟩]

def below (π : Nat → Nat) : Bool := (List.range 256).all fun k => Nat.blt (π k) 256

theorem transformed_holds {π scale bound v} {ν : Nat → Int} {y : List W} {f : Poly} (hπ : below π = true)
    (h : ∀ p ∈ transformed π scale bound v, p.Holds q ν y) (e : Same (view ν v) (nttZ (Math.Dsa.cast f))) :
    Transform π scale bound (bytesOf y 1024) f := fun k hk => by
  have m := List.mem_range.2 hk
  have a := h _ (List.mem_flatMap.2 ⟨k, m, List.mem_cons_self ..⟩)
  have b := h _ (List.mem_flatMap.2 ⟨k, m, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)
  have p : π k < 256 := by simpa using List.all_eq_true.1 hπ k m
  simp only [Fact.Holds, lane_field y 0 hk, List.drop_zero, Lin.eval, sumTerms] at a b
  refine ⟨by omega, ?_⟩
  have := (e _ p).trans (ntt_cast (fun _ _ => rfl) _ p).symm
  simp only [view, Math.Dsa.cast] at this
  have c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8380417).2 b
  refine mod_of_cast ?_
  push_cast at c ⊢
  linear_combination c + (scale : Z) * this

/-- States the precondition and postcondition of a contract on strings of the given sizes. -/
macro "cuts " m:ident a:term:max b:term:max : tactic => `(tactic| (
  rw [show Sig.inSizes (Meaning.sig _) = $a from rfl, show Sig.outSizes (Meaning.sig _) = $b from rfl]
  simp only [$m:ident, cut, List.getElem!_cons_zero, List.getElem!_cons_succ, List.drop_drop, Nat.reduceAdd, Nat.reduceDiv]))

/-! ## From signed bytes -/

def bytesClaim (π : Nat → Nat) (scale : Int) (bound w size : Nat) (more : List Fact) : Claim where
  q := q
  free := 256 + w
  small := []
  lines := block 256 (fun i => .lin ⟨0, [(1, i)]⟩ false false) ++ layers fwdLine (256 + w) lens
  words := [⟨w, 64, false, 0, (2 ^ 64 : Nat) - 1⟩, ⟨32, 8, true, -(size : Int), size⟩]
  pre := named (256 + w) fun v => if v < 256 then piece w 8 v true else piece 0 64 (v - 256)
  post := transformed π scale bound (256 + w + 2048) ++ more

theorem bytes_gives {π scale bound w} {size : Nat} {more} (o : ordered (256 + w) (bytesClaim π scale bound w size more).lines = true)
    (hπ : below π = true) (x : List W) (h : Below (size + 1) (small (bytesOf (x.drop w) 256))) :
    ∃ ν, (bytesClaim π scale bound w size more).Pre ν x ∧ (∀ j < w, ν (256 + j) = (piece 0 64 j).of x) ∧
      ∀ y, (bytesClaim π scale bound w size more).Post ν y →
        Transform π scale bound (bytesOf y 1024) (small (bytesOf (x.drop w) 256)) ∧ ∀ p ∈ more, p.Holds q ν y := by
  obtain ⟨ν, a, d, p⟩ := named_values (bytesClaim π scale bound w size more) rfl o x
  refine ⟨ν, p (inRange_cons (r := 1) rfl (fun i _ => piece_full x 0 64 i) (inRange_cons (r := 8) rfl (fun i hi => ?_) trivial)) nofun,
    fun j hj => ?_, fun y hy => ⟨transformed_holds hπ (fun p hp => hy p (List.mem_append_left _ hp)) (forward_view (fun i hi => ?_)
      (d.right (length_block ..))), fun p hp => hy p (List.mem_append_right _ hp)⟩⟩
  · have := h i hi
    rw [Nat.zero_add, byte_field x w hi]; omega
  · rw [a _ (show 256 + j < 256 + w by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  · have := d.left.at hi
    simp only [Line.eval, Lin.eval, sumTerms] at this
    rw [view, Math.Dsa.cast, ← byte_field x w hi]
    erw [this, a i (show i < 256 + w by omega), ite_eq_left hi]; simp

def nttSmallClaim (S : Shape) : Claim := bytesClaim S.π S.hatScale S.hatBound 0 4 []

theorem nttSmall_done {S : Shape} {s f} (ok : (ordered 256 (nttSmallClaim S).lines && below S.π && fits (nttSmall S.target s)) = true)
    (m : (nttSmallClaim S).Met f) : Done (nttSmall S.target s) f := by
  simp only [Bool.and_eq_true] at ok
  refine done_of (fun x => ?_) ok.2 m
  cuts nttSmall [256, 64] [1024]
  intro h
  obtain ⟨ν, p, -, k⟩ := bytes_gives (w := 0) (size := 4) ok.1.1 ok.1.2 x (by rwa [List.drop_zero])
  rw [List.drop_zero] at k
  exact ⟨ν, p, fun y hy => (k y hy).1⟩

def verifyCClaim (S : Shape) : Claim := bytesClaim id S.cScale S.cBound 2 1 [.is (piece 0 64 128) 257]

theorem verifyC_done {S : Shape} {s f} (ok : (ordered 258 (verifyCClaim S).lines && below id && fits (verifyC S.target s)) = true)
    (m : (verifyCClaim S).Met f) : Done (verifyC S.target s) f := by
  simp only [Bool.and_eq_true] at ok
  refine done_of (fun x => ?_) ok.2 m
  cuts verifyC [8, 8, 256] [1024, 8]
  intro h
  obtain ⟨ν, p, a, k⟩ := bytes_gives (w := 2) (size := 1) ok.1.1 ok.1.2 x h
  refine ⟨ν, p, fun y hy => ⟨(k y hy).1, ?_⟩⟩
  have e : (piece 0 64 128).of y = (piece 0 64 1).of x := ((k y hy).2 _ (List.mem_cons_self ..)).trans (a 1 (by decide))
  have e : (little (bytesOf (y.drop 128) 8) : Int) = little (bytesOf (x.drop 1) 8) := (word_little y 128).symm.trans (e.trans (word_little x 1))
  exact eq_of_little (a := bytesOf (y.drop 128) 8) (b := bytesOf ((x.drop 1)) 8) (by simp) (by omega)

/-! ## From fields of u·r bits -/

def fieldsClaim (π : Nat → Nat) (scale : Int) (bound u r : Nat) (c sign : Int) (more : List Fact) : Claim where
  q := q
  free := 256 * r
  small := []
  lines := block 256 (fun i => .lin ⟨c, (joined u r 0 i).map fun t => (sign * t.1, t.2)⟩ true true) ++ layers fwdLine (256 * r) lens
  words := [⟨4 * (u * r), u, false, 0, (2 ^ u : Nat) - 1⟩]
  pre := named (256 * r) (piece 0 u ·)
  post := transformed π scale bound (256 * r + 2048) ++ more

theorem sumTerms_scale (ν : Nat → Int) (s : Int) : ∀ l : List (Int × Nat), sumTerms ν (l.map fun t => (s * t.1, t.2)) = s * sumTerms ν l
  | [] => by simp [sumTerms]
  | t :: l => by simp only [List.map_cons, sumTerms, sumTerms_scale ν s l]; ring

theorem fields_gives {π scale bound u r c sign more} (hu : u = 2 ∨ u = 4)
    (o : ordered (256 * r) (fieldsClaim π scale bound u r c sign more).lines = true) (hπ : below π = true) (x : List W) {f : Poly}
    (hf : ∀ i < 256, f.at i = c + sign * digit (u * r) (little (bytesOf x (32 * (u * r)))) i) :
    ∃ ν, (fieldsClaim π scale bound u r c sign more).Pre ν x ∧ (∀ i < 256, ν (256 * r + i) = f.at i) ∧
      ∀ y, (fieldsClaim π scale bound u r c sign more).Post ν y →
        Transform π scale bound (bytesOf y 1024) f ∧ ∀ p ∈ more, p.Holds q ν y := by
  obtain ⟨ν, a, d, p⟩ := named_values (fieldsClaim π scale bound u r c sign more) rfl o x
  have e : ∀ i < 256, ν (256 * r + i) = f.at i := fun i hi => by
    have := d.left.at hi
    simp only [Line.eval, Lin.eval, sumTerms_scale] at this
    rw [joined_eq (x := x) (w := 0) (fun j => by rcases hu with rfl | rfl <;> omega) hi fun j hj => by rw [Nat.zero_add]; exact a j hj] at this
    rw [hf i hi]; exact this
  refine ⟨ν, p (inRange_cons (r := 64 / u) (by rcases hu with rfl | rfl <;> rfl) (fun i _ => piece_full x 0 u i) trivial) nofun, e,
    fun y hy => ⟨transformed_holds hπ (fun p hp => hy p (List.mem_append_left _ hp)) (forward_view (fun i hi => ?_)
      (d.right (length_block ..))), fun p hp => hy p (List.mem_append_right _ hp)⟩⟩
  rw [view, Math.Dsa.cast]; exact congrArg _ (e i hi)

def prepareT1Claim (S : Shape) : Claim := fieldsClaim S.π S.t1Scale S.t1Bound 2 5 0 1 []

theorem prepareT1_done {S : Shape} {s f} (ok : (ordered 1280 (prepareT1Claim S).lines && below S.π && fits (prepareT1 S.target s)) = true)
    (m : (prepareT1Claim S).Met f) : Done (prepareT1 S.target s) f := by
  simp only [Bool.and_eq_true] at ok
  refine done_of (fun x => ?_) ok.2 m
  cuts prepareT1 [320] [1024]
  intro h
  obtain ⟨ν, p, -, k⟩ := fields_gives (.inl rfl) ok.1.1 ok.1.2 x (f := simpleBitUnpack (bytesOf x 320) t1Max) fun i hi => by
    rw [simpleBitUnpack_at _ _ hi, widths.1]; simp
  exact ⟨ν, p, fun y hy => (k y hy).1⟩

/-- Fields of 18 bits are nine pieces of two bits, and fields of 20 bits five pieces of four. -/
def maskClaim (S : Shape) (log : Nat) (more : List Fact) : Claim :=
  fieldsClaim S.π S.hatScale S.hatBound (if log = 17 then 2 else 4) (if log = 17 then 9 else 5) (2 ^ log : Nat) (-1) more
def firstEntry (log : Nat) : Nat := 256 * if log = 17 then 9 else 5

theorem mask_gives {S : Shape} {log more} (hl : log = 17 ∨ log = 19) (o : ordered (firstEntry log) (maskClaim S log more).lines = true)
    (hπ : below S.π = true) (x : List W) : let f := bitUnpack (bytesOf x (zBytes (2 ^ log))) (2 ^ log - 1) (2 ^ log)
    ∃ ν, (maskClaim S log more).Pre ν x ∧ (∀ i < 256, ν (firstEntry log + i) = f.at i) ∧
      ∀ y, (maskClaim S log more).Post ν y → S.target.Hat (bytesOf y 1024) f ∧ ∀ p ∈ more, p.Holds q ν y := by
  rcases hl with rfl | rfl
  · exact fields_gives (.inl rfl) o hπ x fun i hi => by
      rw [bitUnpack_at _ _ _ hi, widths.2.2.2.2.2.1]; simp only [Int.neg_mul, Int.one_mul, Int.sub_eq_add_neg]; rfl
  · exact fields_gives (.inr rfl) o hπ x fun i hi => by
      rw [bitUnpack_at _ _ _ hi, widths.2.2.2.2.2.2.1]; simp only [Int.neg_mul, Int.one_mul, Int.sub_eq_add_neg]; rfl

def maskNttClaim (S : Shape) (log : Nat) : Claim := maskClaim S log []

theorem maskNtt_gives {S : Shape} {s log} (ok : (decide (log = 17 ∨ log = 19) && ordered (firstEntry log) (maskNttClaim S log).lines &&
    below S.π && fits (maskNtt S.target s (2 ^ log))) = true) : (maskNttClaim S log).Gives (maskNtt S.target s (2 ^ log)) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  intro x
  cuts maskNtt [zBytes (2 ^ log), zBytes (2 ^ log) + 64 - zBytes (2 ^ log)] [1024]
  intro h
  obtain ⟨ν, p, -, k⟩ := mask_gives ok.1.1.1 ok.1.1.2 ok.1.2 x
  exact ⟨ν, p, fun y hy => (k y hy).1⟩

theorem maskNtt_done {S : Shape} {s log f} (ok : (decide (log = 17 ∨ log = 19) && ordered (firstEntry log) (maskNttClaim S log).lines &&
    below S.π && fits (maskNtt S.target s (2 ^ log))) = true) (m : (maskNttClaim S log).Met f) : Done (maskNtt S.target s (2 ^ log)) f :=
  done_of (maskNtt_gives ok) (Bool.and_eq_true _ _ ▸ ok).2 m

def zNttClaim (S : Shape) (P : Params) : Claim :=
  maskClaim S P.γ1.log2 [.within ⟨128, 0, 64, false⟩ ((List.range 256).map fun i =>
    (firstEntry P.γ1.log2 + i, 1 - ((P.γ1 - P.β : Nat) : Int), ((P.γ1 - P.β : Nat) : Int) - 1))]

theorem zNtt_done {S : Shape} {s P f} (ok : (decide ((P.γ1.log2 = 17 ∨ P.γ1.log2 = 19) ∧ P.γ1 = 2 ^ P.γ1.log2) &&
    ordered (firstEntry P.γ1.log2) (zNttClaim S P).lines && below S.π && fits (zNtt S.target s P)) = true)
    (m : (zNttClaim S P).Met f) : Done (zNtt S.target s P) f := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  refine done_of (fun x => ?_) ok.2 m
  cuts zNtt [zBytes P.γ1] [1024, 8]
  intro h
  obtain ⟨ν, p, e, k⟩ := mask_gives ok.1.1.1.1 ok.1.1.2 ok.1.2 x
  rw [← ok.1.1.1.2] at e k
  refine ⟨ν, p, fun y hy => ⟨(k y hy).1, ?_⟩⟩
  have := (k y hy).2 _ (List.mem_cons_self ..)
  simp only [Fact.Holds, word_little, List.forall_mem_map, List.mem_range, Int.natCast_eq_zero] at this
  refine this.trans (forall_congr' fun i => forall_congr' fun hi => ?_)
  rw [e i hi]
  omega

end PQ.Dsa
