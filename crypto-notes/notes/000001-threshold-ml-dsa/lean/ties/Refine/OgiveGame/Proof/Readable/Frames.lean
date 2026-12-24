import Refine.OgiveGame.Statement
import Refine.OgiveGame.Proof.Bytes
/-! # Framed inputs fix their tags and parts, and streams with chosen bytes -/
noncomputable section
namespace Refine.Ogive.Play.Reading
open Classical Function Common
open Rust (le number fix number_le le_length)
open Refine.Mldsa (read)
open Rime.Encoding (frame le64)

/-- The names of the hash. -/
inductive Tag | tPool | tToken | tCommit | tContent | tList | tShift | tOpened | tAsked | tStage | tClaim | tCall | tBlind | tMask | tAcross | tKey | tStart | tBegin | tChain | tShow | tBody | tSlot | tCommon | tNonce | tFirst | tRound | tScorePad | tDither | tAccept | tHalf | tLink | tHide | tCancel | tZero | tRow | tVeil | tCover | tMate | tFill
  deriving DecidableEq
def Tag.s : Tag → String
  | tPool => "pool"
  | tToken => "token"
  | tCommit => "commit"
  | tContent => "content"
  | tList => "list"
  | tShift => "shift"
  | tOpened => "opened"
  | tAsked => "asked"
  | tStage => "stage"
  | tClaim => "claim"
  | tCall => "call"
  | tBlind => "blind"
  | tMask => "mask"
  | tAcross => "across"
  | tKey => "key"
  | tStart => "start"
  | tBegin => "begin"
  | tChain => "chain"
  | tShow => "show"
  | tBody => "body"
  | tSlot => "slot"
  | tCommon => "common"
  | tNonce => "nonce"
  | tFirst => "first"
  | tRound => "round"
  | tScorePad => "score-pad"
  | tDither => "dither"
  | tAccept => "accept"
  | tHalf => "half"
  | tLink => "link"
  | tHide => "hide"
  | tCancel => "cancel"
  | tZero => "zero"
  | tRow => "row"
  | tVeil => "veil"
  | tCover => "cover"
  | tMate => "mate"
  | tFill => "fill"
def Tag.all : List Tag := [.tPool, .tToken, .tCommit, .tContent, .tList, .tShift, .tOpened, .tAsked, .tStage, .tClaim, .tCall, .tBlind, .tMask, .tAcross, .tKey, .tStart, .tBegin, .tChain, .tShow, .tBody, .tSlot, .tCommon, .tNonce, .tFirst, .tRound, .tScorePad, .tDither, .tAccept, .tHalf, .tLink, .tHide, .tCancel, .tZero, .tRow, .tVeil, .tCover, .tMate, .tFill]
theorem Tag.mem_all (t : Tag) : t ∈ Tag.all := by cases t <;> decide
def headOf (F : Form) (t : Tag) : Bytes := Rime.ascii (F.head ++ t.s) ++ List.replicate (64 - (F.head ++ t.s).length) 0
def forms : List Form := [.three, .pairs, .slots]
theorem heads : (∀ F ∈ forms, ∀ t ∈ Tag.all, (headOf F t).length = 64) ∧
    ∀ F ∈ forms, ∀ F' ∈ forms, ∀ t ∈ Tag.all, ∀ t' ∈ Tag.all, (headOf F t).drop 12 = (headOf F' t').drop 12 → t = t' := by decide +kernel
theorem mem_forms (F : Form) : F ∈ forms := by cases F <;> decide
/-- Each part is short. -/
def Short (p : List Bytes) : Prop := ∀ x ∈ p, x.length < 2 ^ 64
theorem parts_inj : ∀ {p p' : List Bytes}, Short p → Short p' →
    (p.flatMap fun x => le64 x.length ++ x) = (p'.flatMap fun x => le64 x.length ++ x) → p = p'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simpa [le64] using congrArg List.length h
  | x :: p, y :: p', hp, hq, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨a, b⟩ := List.append_inj h (by simp [le64])
    have e : x.length = y.length := le_inj (n := 8) (hp x (by simp)) (hq y (by simp)) a
    obtain ⟨rfl, c⟩ := List.append_inj b e
    rw [parts_inj (fun z k => hp z (by simp [k])) (fun z k => hq z (by simp [k])) c]
theorem frame_inj {F F' : Form} {t t' : Tag} {p p' : List Bytes} (hp : Short p) (hq : Short p')
    (h : frame (F.head ++ t.s) p = frame (F'.head ++ t'.s) p') : t = t' ∧ p = p' := by
  have l (F t) := heads.1 F (mem_forms F) t t.mem_all
  obtain ⟨a, b⟩ := List.append_inj (s₁ := headOf F t) (s₂ := headOf F' t') h ((l _ _).trans (l _ _).symm)
  exact ⟨heads.2 _ (mem_forms F) _ (mem_forms F') _ t.mem_all _ t'.mem_all (by rw [a]), parts_inj hp hq b⟩
/-- A hash that gives each owner of an input the stream that it chose. -/
theorem some_hash {Z : Type} (Owns : Z → Tag → Form → List Bytes → Prop) (short : ∀ {z t F p}, Owns z t F p → Short p)
    (one : ∀ {z z' t F F' p}, Owns z t F p → Owns z' t F' p → z = z') (X : Z → Tag → List Bytes → Stream) :
    ∃ h : Bytes → Stream, ∀ z t F p, Owns z t F p → h (frame (F.head ++ t.s) p) = X z t p := by
  refine ⟨fun M => if e : ∃ y : Z × Tag × Form × List Bytes, Owns y.1 y.2.1 y.2.2.1 y.2.2.2 ∧ M = frame (y.2.2.1.head ++ y.2.1.s) y.2.2.2 then
    X e.choose.1 e.choose.2.1 e.choose.2.2.2 else 0, fun z t F p o => ?_⟩
  have e : ∃ y : Z × Tag × Form × List Bytes, Owns y.1 y.2.1 y.2.2.1 y.2.2.2 ∧
    frame (F.head ++ t.s) p = frame (y.2.2.1.head ++ y.2.1.s) y.2.2.2 := ⟨(z, t, F, p), o, rfl⟩
  simp only [dif_pos e]
  obtain ⟨a, b⟩ := e.choose_spec
  obtain ⟨c, d⟩ := frame_inj (short o) (short a) b
  rw [← c, ← d] at a ⊢
  rw [one a o]

/-! ## Streams -/
/-- The stream that begins with b, and the stream of the strings c m of n bytes each. -/
def flowOf (b : Bytes) : Stream := fun i => b.getD i 0
def cells (n : ℕ) (c : ℕ → Bytes) : Stream := fun i => (c (i / n)).getD (i % n) 0
theorem read_flow (b : Bytes) {n : ℕ} (h : n ≤ b.length) : read (flowOf b) 0 n = b.take n :=
  List.ext_getElem (by simp [Mldsa.read, h]) fun i h1 _ => by
    have : i < n := by simpa [Mldsa.read] using h1
    simp [Mldsa.read, flowOf, List.getElem?_eq_getElem (this.trans_le h)]
theorem read_all (b : Bytes) {n : ℕ} (h : b.length = n) : read (flowOf b) 0 n = b := by rw [read_flow b h.ge, ← h, List.take_length]
theorem read_cells {n : ℕ} (c : ℕ → Bytes) (m : ℕ) (h : (c m).length = n) : read (cells n c) (n * m) n = c m :=
  List.ext_getElem (by simp [Mldsa.read, h]) fun i h1 h2 => by
    have k : i < n := h ▸ h2
    simp [Mldsa.read, cells, Nat.mul_add_div (Nat.zero_lt_of_lt k), Nat.div_eq_of_lt k, Nat.mod_eq_of_lt k, List.getElem?_eq_getElem h2]
theorem cell_cells {n : ℕ} (c : ℕ → Rime.B n) (m : ℕ) : cell (cells n fun m => List.ofFn (c m)) n m = c m := by
  rw [cell, read_cells _ _ (by simp), Rust.fix_ofFn]
/-- The stream that holds b and then x. -/
def after (b : Bytes) (x : Stream) : Stream := fun i => if i < b.length then b.getD i 0 else x (i - b.length)
theorem read_before (b : Bytes) (x : Stream) {n : ℕ} (h : b.length = n) : read (after b x) 0 n = b :=
  List.ext_getElem (by simp [Mldsa.read, h]) fun i _ h2 => by simp [Mldsa.read, after, h2]
theorem read_after (b : Bytes) (x : Stream) {n : ℕ} (h : b.length = n) (a k : ℕ) : read (after b x) (n + a) k = read x a k := by
  subst h
  simp only [Mldsa.read, after]
  congr 1; funext j
  rw [if_neg (by omega)]; congr 1; omega
end Refine.Ogive.Play.Reading
