import Proof.Dsa.Claims.Pieces
import Proof.Routine.Acts
/-! # Claims for pack_eta, windows, aim, hint_c and prepare_t0 -/
namespace PQ.Dsa
open Isa Spec Spec.Dsa Math.Dsa Lanes
open Spec.Keccak (little)

def Eta (η : Nat) : Prop := η = 2 ∨ η = 4

theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]

/-! ## pack_eta -/

def packEtaClaim (η : Nat) : Claim :=
  claim 256 (piece 0 8 · true) (block 256 fun i => .lin ⟨η, [(-1, i)]⟩ true false) [⟨32, 8, true, -η, η⟩] (packed 0 (bitlen (2 * η)) 256)

theorem packEta_gives (T : Target) (s : Nat) {η : Nat} (hη : Eta η) : (packEtaClaim η).Gives (packEta T s η) := fun x h => by
  have sz : (packEta T s η).sig.inSizes = [256, 64] := rfl
  have so : (packEta T s η).sig.outSizes = [32 * bitlen (2 * η)] := rfl
  rw [sz] at h ⊢; rw [so]
  obtain ⟨ν, a, d, p⟩ := claim_values (place := (piece 0 8 · true)) (ordered_block (n := 256) (base := 256)
    (g := fun i => .lin ⟨η, [(-1, i)]⟩ true false) (by simp [Line.vars])) [] x
  have v : ∀ i < 256, (piece 0 8 i true).of x = (small (bytesOf x 256)).at i := fun i hi => by
    rw [small, at_poly _ hi]; exact piece_field x 0 256 8 i true (by omega) (by omega)
  have b : ∀ i < 256, ((small (bytesOf x 256)).at i).natAbs < η + 1 := h
  refine ⟨ν, p (inRange_cons (r := 8) rfl (fun i hi => ?_) trivial) nofun, fun y hy => ?_⟩
  · have := b i hi; rw [v i hi]; omega
  · have hb : 2 * η < 2 ^ bitlen (η + η) := by rcases hη with rfl | rfl <;> decide
    show bytesOf y _ = bitPack (small (bytesOf x 256)) η η
    rw [bitPack_eq (x := fun i => (η - (small (bytesOf x 256)).at i).toNat) fun i hi => by have := b i hi; omega, ← Nat.two_mul]
    refine packed_bytes (w := 0) (fun i hi => ?_) hy
    have := b i hi
    have e := d.at hi
    simp only [Line.eval, Lin.eval, sumTerms, a i hi, v i hi] at e
    exact e.trans (by omega)

/-! ## aim, hint_c -/

def aimClaim (τ step : Nat) : Claim :=
  claim 65 (fun v => if v < 64 then piece 0 16 v else piece 16 64 0) [] [⟨16, 16, false, 0, 65535⟩, ⟨1, 64, false, 0, 2 ^ 64 - 1⟩]
    ((List.range τ).map fun j => .wraps (piece 0 64 j) 64 ⟨0, [(1, 64), (step, j)]⟩)

theorem aim_gives {μ : Meaning} {τ step : Nat} (hτ : τ ≤ 64) (sz : μ.sig.inSizes = [128, 8]) (so : μ.sig.outSizes = [8 * τ])
    (hp : μ.post = Aims τ step) : (aimClaim τ step).Gives μ := fun x _ => by
  rw [sz, so, hp]
  obtain ⟨ν, a, -, p⟩ := claim_values (free := 65) (lines := []) (place := fun v => if v < 64 then piece 0 16 v else piece 16 64 0) rfl [] x
  refine ⟨ν, p (inRange_cons (r := 4) rfl (fun i _ => piece_full x 0 16 i) (inRange_cons (r := 1) rfl (fun i _ => piece_full x 16 64 i) trivial))
    nofun, fun y hy j hj => ?_⟩
  have e := hy _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
  have a1 := a 64 (by decide)
  have a2 := a j (show j < 65 by omega)
  simp only [show j < 64 by omega, ite_true, Nat.lt_irrefl, ite_false] at a1 a2
  simp only [Fact.Holds, Lin.eval, sumTerms, a1, a2] at e
  have r := piece_full y 0 64 j
  rw [piece_field y 0 (8 * τ) 64 j false (by omega) (by omega)] at e r
  rw [piece_field x 0 128 16 j false (by omega) (by omega), show (piece 16 64 0).of x = _ from word_little x 16] at e
  show field 64 false (bytesOf y (8 * τ)) j = ((little (bytesOf (x.drop 16) 8) : Nat) + step * field 16 false (bytesOf x 128) j) % 2 ^ 64
  simp only [List.drop_zero] at e r
  generalize (step : Int) * field 16 false (bytesOf x 128) j = z at *
  omega

/-! ## prepare_t0 -/

/-- Fields of r pieces of u bits. -/
def fields (u r : Nat) (cut : Bool) : List Line := block 256 fun i => .lin ⟨0, joined u r 0 i⟩ true cut

theorem ordered_fields (u r : Nat) (cut : Bool) : ordered (256 * r) (fields u r cut) = true :=
  ordered_block fun i hi v hv => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
    simpa using (joined_lt hi t ht).2

def prepareT0Claim (S : Shape) : Claim :=
  claim (256 * 13) (piece 0 1 ·) (fields 1 13 true) [⟨52, 1, false, 0, 1⟩] ((List.range 768).map fun t => .wraps (piece 0 16 t) 16
    (let m := sign S.tailFlip * if t / 256 = 1 then 1 else -1; ⟨m * 4096, [(-m, 256 * 13 + t % 256)]⟩))

theorem spread_eq (f : Poly) {t : Nat} (h : t < 768) : spread f t = if t / 256 = 1 then f.at (t % 256) else -f.at (t % 256) := by
  unfold spread; split
  · rw [ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
  · split
    · rw [ite_eq_left (by omega), show t % 256 = t - 256 by omega]
    · rw [ite_eq_right (by omega), show t % 256 = t - 512 by omega]

theorem tail_toNat (S : Shape) (f : Poly) (t : Nat) :
    (S.target.tail f (2 * t)).toNat = (sign S.tailFlip * spread f t % 65536).toNat % 256 ∧
    (S.target.tail f (2 * t + 1)).toNat = (sign S.tailFlip * spread f t % 65536).toNat / 256 % 256 := by
  simp only [Shape.target, show (2 * t + 1) / 2 = t by omega, show (2 * t + 1) % 2 = 1 by omega, show 2 * t / 2 = t by omega,
    Nat.mul_mod_right]
  generalize (sign S.tailFlip * spread f t % 65536).toNat = n
  simp only [integerToBytes, List.getD_cons_zero, List.getD_cons_succ, BitVec.toNat_ofNat]
  omega

theorem prepareT0_gives (S : Shape) (s : Nat) : (prepareT0Claim S).Gives (prepareT0 S.target s) := fun x _ => by
  obtain ⟨ν, a, df, p⟩ := claim_values (place := (piece 0 1 ·)) (ordered_fields 1 13 true) [] x
  refine ⟨ν, p (inRange_cons (r := 64) rfl (fun i _ => piece_full x 0 1 i) trivial) nofun, fun y hy => ?_⟩
  rw [show (prepareT0 S.target s).sig.inSizes = [416] from rfl, show (prepareT0 S.target s).sig.outSizes = [1536] from rfl]
  simp only [prepareT0, cut, List.getElem!_cons_zero, show 2 ^ (d - 1) = 4096 from rfl, Nat.reduceSub]
  rw [prepareT0Claim, claim_post, List.forall_mem_map] at hy
  generalize hf : bitUnpack (bytesOf x 416) 4095 4096 = f
  have v : ∀ i < 256, ν (256 * 13 + i) = 4096 - f.at i := fun i hi => by
    have e := df.at hi
    simp only [Line.eval, Lin.eval] at e
    rw [joined_eq (w := 0) (x := x) (by omega) hi fun j hj => by rw [Nat.zero_add]; exact a j hj] at e
    rw [← hf, bitUnpack_at _ _ _ hi, e, show bitlen (4095 + 4096) = 1 * 13 by decide]
    simp
  have w : ∀ t < 768, digit 16 (little (bytesOf y 1536)) t = (sign S.tailFlip * spread f t % 65536).toNat := fun t ht => by
    have e := hy t (List.mem_range.2 ht)
    have r := digit_lt 16 (little (bytesOf y 1536)) t
    simp only [Fact.Holds, piece_of y 0 1536 16 t (by omega) (by omega), List.drop_zero, Lin.eval, sumTerms,
      v _ (Nat.mod_lt t (by decide))] at e
    rw [spread_eq f ht]
    generalize digit 16 _ t = D at *
    rcases sign_cases S.tailFlip with c | c <;> by_cases c' : t / 256 = 1 <;>
      simp only [c, c', ite_true, ite_false, Int.reduceMul, Int.reduceNeg, Int.neg_neg, Int.reducePow] at e ⊢ <;> omega
  refine bytes_ext (length_bytesOf ..) fun t ht => ?_
  have e := w (t / 2) (by omega)
  have u := tail_toNat S f (t / 2)
  have r0 := digit_lt 8 (little (bytesOf y 1536)) (2 * (t / 2))
  have r1 := digit_lt 8 (little (bytesOf y 1536)) (2 * (t / 2) + 1)
  rw [digit_16] at e
  rcases (show t = 2 * (t / 2) ∨ t = 2 * (t / 2) + 1 by omega) with c | c <;> rw [c] <;> omega

/-! ## windows -/

/-- Fields of η − s come in r pieces of u bits. -/
def etaPieces (η : Nat) : Nat × Nat := if η = 2 then (1, 3) else (4, 1)

/-- m times entry t of a window, with η − s from variable `base` on. -/
def windowEntry (flip : Bool) (η base t : Nat) (m : Int) : Int × (Int × Nat) :=
  if (t / 256 = 1) = (flip = false) then (m * (2 * η), (-m, base + t % 256)) else (0, (m, base + t % 256))

def windowsClaim (η : Nat) : Claim :=
  let u := (etaPieces η).1; let r := (etaPieces η).2
  claim (256 * r) (piece 0 u ·) (fields u r true) [⟨4 * (u * r), u, false, 0, (2 ^ u : Nat) - 1⟩]
    [.within ⟨80, 0, 64, false⟩ ((List.range 256).map fun i => (256 * r + i, 0, 2 * η))]

def windowsClaim' (S : Shape) (η : Nat) : Claim :=
  let u := (etaPieces η).1; let r := (etaPieces η).2
  claim (256 * r) (piece 0 u ·) (fields u r false) [⟨4 * (u * r), u, false, 0, if r = 1 then 2 * η else (2 ^ u : Nat) - 1⟩]
    ((List.range 640).map fun t => .wraps (piece 0 8 t) 8 <|
      let a := windowEntry S.windowFlip η (256 * r) t 1
      let b := windowEntry S.windowFlip η (256 * r) (t + 128) 16
      ⟨a.1 + b.1, [a.2, b.2]⟩)
    (if r = 1 then [] else (List.range 256).map fun i => ((joined u r 0 i).map fun t => (t.1, piece 0 u t.2), 0, 2 * η))

theorem windows_gives (S : Shape) (s : Nat) {η : Nat} (hη : Eta η) :
    Gives₂ (windowsClaim η) (windowsClaim' S η) (windows S.target s η) := fun x _ => by
  obtain ⟨u, r, hur, hc, hu, k, hk⟩ : ∃ u r, etaPieces η = (u, r) ∧ bitlen (η + η) = u * r ∧ (∀ j, u * j % 64 + u ≤ 64) ∧
      ∃ k, u * k = 64 ∧ 4 * (u * r) * k = 256 * r := by
    rcases hη with rfl | rfl
    · exact ⟨1, 3, rfl, rfl, by omega, 64, rfl, rfl⟩
    · exact ⟨4, 1, rfl, rfl, by omega, 16, rfl, rfl⟩
  have sz : (windows S.target s η).sig.inSizes = [32 * (u * r)] := by rw [← hc, ← Nat.two_mul]; rfl
  have so : (windows S.target s η).sig.outSizes = [640, 8] := rfl
  rw [sz, so]
  simp only [windowsClaim, windowsClaim', hur]
  generalize hf : bitUnpack (bytesOf x (32 * (u * r))) η η = f
  have vals : ∀ ν : Nat → Int, (∀ v < 256 * r, ν v = (piece 0 u v).of x) → ∀ i < 256,
      sumTerms ν (joined u r 0 i) = η - f.at i ∧ 0 ≤ η - f.at i := fun ν a i hi => by
    rw [joined_eq (w := 0) (x := x) hu hi (fun j hj => by rw [Nat.zero_add]; exact a j hj), ← hf, bitUnpack_at _ _ _ hi, hc, List.drop_zero]
    omega
  have line : ∀ b (ν : Nat → Int), (∀ v < 256 * r, ν v = (piece 0 u v).of x) →
      Def q [] ν (256 * r) (fields u r b) → ∀ i < 256, ν (256 * r + i) = η - f.at i := fun b ν a d i hi => by
    have := vals ν a i hi
    rw [d.at hi]; simp only [Line.eval, Lin.eval]; omega
  obtain ⟨ν, a, d, p⟩ := claim_values (place := (piece 0 u ·)) (ordered_fields u r true) [] x
  refine ⟨ν, p (inRange_cons hk.1 (fun i _ => piece_full x 0 u i) trivial) nofun, fun y hy more => ?_⟩
  simp only [windows, cut, List.getElem!_cons_zero, List.getElem!_cons_succ, hf, show S.target.windowSize = 640 from rfl, Nat.reduceAdd, Nat.reduceDiv]
  refine ⟨?_, fun b => ?_⟩
  · have e := hy _ (List.mem_cons_self ..)
    simp only [Fact.Holds, word_little, List.forall_mem_map, List.mem_range, Int.natCast_eq_zero] at e
    rw [e]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    have := vals ν a i hi
    rw [line _ ν a d i hi]; omega
  obtain ⟨ν', a', d', p'⟩ := claim_values (place := (piece 0 u ·)) (ordered_fields u r false) [] x
  have post := more ν' (p' (inRange_cons hk.1 (fun i hi => ?_) trivial) ?_)
  · refine bytes_ext (length_bytesOf ..) fun t ht => ?_
    have l := line _ ν' a' d'
    have sh : ∀ t < 768, ∀ m, (windowEntry S.windowFlip η (256 * r) t m).1 + (windowEntry S.windowFlip η (256 * r) t m).2.1 *
        ν' (windowEntry S.windowFlip η (256 * r) t m).2.2 = m * (sign S.windowFlip * spread f t + η) := fun t ht m => by
      rw [spread_eq f ht, windowEntry, sign]
      cases S.windowFlip <;> by_cases c : t / 256 = 1 <;>
        simp only [c, l _ (Nat.mod_lt t (by decide)), eq_self, reduceCtorEq, ite_true, ite_false, eq_iff_iff,
          iff_true, iff_false, not_true, Bool.false_eq_true] <;> ring
    rw [claim_post, List.forall_mem_map] at post
    have e := post t (List.mem_range.2 ht)
    have r8 := digit_lt 8 (little (bytesOf y 640)) t
    have s1 := sh t (by omega) 1
    have s2 := sh (t + 128) (by omega) 16
    simp only [Fact.Holds, piece_of y 0 640 8 t (by omega) (by omega), List.drop_zero, Lin.eval, sumTerms] at e
    simp only [Shape.target, BitVec.toNat_ofInt]
    omega
  · split
    · rename_i c; subst c
      have hi : i < 256 := by omega
      have := vals ν' a' i hi
      have := b i hi
      have := a' i (by omega)
      simp [joined, sumTerms] at *; omega
    · exact piece_full x 0 u i
  · split
    · nofun
    · simp only [List.forall_mem_map, List.mem_range]
      intro i hi
      rw [sumFields_map (ν := ν') (place := (piece 0 u ·)) fun t ht => a' _ (by simpa using (joined_lt hi t ht).2)]
      have := vals ν' a' i hi
      have := b i hi; omega

variable {S : Shape} {s η : Nat} {P : Params} {f : Fn}

instance : Decidable (Eta η) := by unfold Eta; infer_instance

theorem packEta_done (h : Eta η ∧ fits (packEta S.target s η) = true) (m : (packEtaClaim η).Met f) : Done (packEta S.target s η) f :=
  (packEta_gives _ s h.1).use m (of_decide_eq_true h.2) _

theorem windows_done (h : Eta η ∧ fits (windows S.target s η) = true) (m : (windowsClaim η).Met f) (m' : (windowsClaim' S η).Met f) :
    Done (windows S.target s η) f := (windows_gives S s h.1).use m m' (of_decide_eq_true h.2) _

theorem prepareT0_done (h : fits (prepareT0 S.target s) = true) (m : (prepareT0Claim S).Met f) : Done (prepareT0 S.target s) f :=
  (prepareT0_gives S s).use m (of_decide_eq_true h) _

theorem part_field (b : Bytes) (n j : Nat) : (little (aims.part b (n * j) n) : Int) = field (8 * n) false b j := by
  have h : ∀ l : Bytes, ∀ x ∈ l.map (·.toNat), x < 2 ^ 8 := fun l x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact y.isLt
  rw [field_digit, aims.part, little_eq, List.map_take, (join_take_drop (h _) n).1, List.map_drop, (join_take_drop (h _) _).2, ← little_eq,
    digit, Nat.mul_assoc]

theorem aims_done {a τ step size more} (h : τ ≤ 64 ∧ (aims a s τ step size more).sig.inSizes = [128, 8] ∧
      (aims a s τ step size more).sig.outSizes = [8 * τ] ∧ fits (aims a s τ step size more) = true)
    (m : (aimClaim τ step).Met f) : Done (aims a s τ step size more) f := fun x p => by
  have := (aim_gives (μ := { aims a s τ step size more with post := Aims τ step }) h.1 h.2.1 h.2.2.1 rfl).use m
    (of_decide_eq_true h.2.2.2) noCalls x p
  refine ⟨this.1, fun j hj => Int.ofNat_inj.1 ?_⟩
  rw [part_field _ 8, Int.natCast_emod, Int.natCast_add, Int.natCast_mul, part_field _ 2]
  exact this.2 j hj

end PQ.Dsa
