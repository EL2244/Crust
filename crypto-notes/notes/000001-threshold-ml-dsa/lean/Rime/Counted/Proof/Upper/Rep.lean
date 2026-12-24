import Rime.Counted.Proof.Protocol.Rec
import Rime.Counted.Proof.Signing.Rep
import Rime.Counted.Proof.Upper.Op
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Upper
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Protocol
variable {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {v w : Val} {c c' c'' : Code} {a b j k m m' m'' n : ℕ} {α β : Type}

abbrev parcels : _root_.Cost.Rep (List (Parcel x.G)) := many (sized (α := B 1568 × List Key) 16433) 4
abbrev keyList : _root_.Cost.Rep (List Key) := many (sized 258) 15
def runParts (R : Keygen.Run x.G) := (R.ms, R.e₁, R.two, R.e₂, R.three, R.rest, R.e₃, R.shown, R.e₄, R.sealed, R.named)
abbrev runOf := both (listed (sized (α := ℕ) 301) : _root_.Cost.Rep (Party x.G → ℕ)) <| both (listed one : _root_.Cost.Rep (Party x.G → FirstEntry)) <|
  both (table (maybe (sized 12805)) : _root_.Cost.Rep (Party x.G → Option (SecondEntry x.G))) <| both (maybe (sized (α := Party x.G → SecondEntry x.G) 64031)) <|
  both (table (maybe (both third parcels)) : _root_.Cost.Rep (Party x.G → Option (ThirdEntry x.G × List (Parcel x.G)))) <|
  both (table (table keyList) : _root_.Cost.Rep (Party x.G → Party x.G → List Key)) <| both (maybe (listed third : _root_.Cost.Rep (Party x.G → ThirdEntry x.G))) <|
  both (sized (α := Bool) 2) <| both (maybe (sized (α := Party x.G → Option Seed) 1951)) <|
  both (table (maybe (sized 403080)) : _root_.Cost.Rep (Party x.G → Option (Dig × Dig × Public x.G × Box))) (sized (α := Bool) 2)
def runAt : _root_.Cost.Rep (Keygen.Run x.G) := via runParts runOf
section
variable {R : Keygen.Run x.G}
instance [h : Ev E v R runAt c m] : Ev E v (runParts R) runOf c m := h.as fun _ => id
theorem evBoth {y : α} {z : β} {r r'} (h : Ev E v y r c m) (h' : Ev E v z r' c' m') : Ev E v (y, z) (both r r') (.pair c c') (m + m' + 1) :=
  inferInstance
instance subListed' {r r' : _root_.Cost.Rep α} [s : _root_.Cost.Sub r r'] : _root_.Cost.Sub (listed r : _root_.Cost.Rep (Fin n → α)) (listed r') :=
  ⟨fun _ _ ⟨g, e, h⟩ => ⟨g, e, fun i => s.out _ _ (h i)⟩⟩
instance {r} [h : Ev E v (runParts R).1 r c m] : Ev E v R.ms r c m := h
instance {r} [h : Ev E v (runParts R).2.1 r c m] : Ev E v R.e₁ r c m := h
instance {r} [h : Ev E v (runParts R).2.2.1 r c m] : Ev E v R.two r c m := h
instance {r} [h : Ev E v (runParts R).2.2.2.1 r c m] : Ev E v R.e₂ r c m := h
instance {r} [h : Ev E v (runParts R).2.2.2.2.1 r c m] : Ev E v R.three r c m := h
instance {r} [h : Ev E v (runParts R).2.2.2.2.2.1 r c m] : Ev E v R.rest r c m := h
instance {r} [h : Ev E v (runParts R).2.2.2.2.2.2.1 r c m] : Ev E v R.e₃ r c m := h
instance {r} [h : Ev E v (runParts R).2.2.2.2.2.2.2.1 r c m] : Ev E v R.shown r c m := h
instance {r} [h : Ev E v (runParts R).2.2.2.2.2.2.2.2.1 r c m] : Ev E v R.e₄ r c m := h
instance {r} [h : Ev E v (runParts R).2.2.2.2.2.2.2.2.2.1 r c m] : Ev E v R.sealed r c m := h
instance {r} [h : Ev E v (runParts R).2.2.2.2.2.2.2.2.2.2 r c m] : Ev E v R.named r c m := h
end

def firstAt (l : List α) (y : α) : Option ℕ := if y ∈ l then some (l.idxOf y) else none
def Other (s : Keygen.Up x.T) : Prop := ∃ n, s.insts[n]?.map (·.1) = some x.G.W.h ∧ s.mine ≠ some n
def starts (s : Keygen.Up x.T) : ℕ := s.insts.countP (·.1 = x.G.W.h)
def instAt (s : Keygen.Up x.T) (n : ℕ) := s.insts[n]?
def signerAt (s : Keygen.Up x.T) (n : ℕ) := s.signers[n]?
def upParts (s : Keygen.Up x.T) := (s.params, s.insts.length, starts s, Other s, instAt s, firstAt s.firsts, s.mine, s.run, s.signers.length, signerAt s,
  s.links, s.log)
abbrev signer : _root_.Cost.Rep ((Group x.G × Rime.Held x.G) ⊕ Dig × Party x.G) := either (both group holder) (both (sized 514) (sized 4))
abbrev upOf (θ : Ghost x) (φ : Fees) (j : ℕ) := both (maybe (named θ φ)) <| both (sized (α := ℕ) 301) <| both (sized (α := ℕ) 301) <|
  both (sized (α := Prop) 2) <| both (table (maybe (both (sized 4) (maybe inst))) : _root_.Cost.Rep (ℕ → Option (Party x.G × Option (Run x.G)))) <|
  both (table (maybe (sized 301)) : _root_.Cost.Rep (Party x.G × FirstEntry → Option ℕ)) <| both (maybe (sized (α := ℕ) 301)) <| both (maybe (runAt (x := x))) <|
  both (sized (α := ℕ) 301) <| both (table (maybe (signer (x := x))) : _root_.Cost.Rep (ℕ → _)) <| both (table linked : _root_.Cost.Rep (ℕ × ℕ → x.T.Link)) (logAt (x := x) (2 * j))
def Kept (θ : Ghost x) (j : ℕ) (s : Keygen.Up x.T) : Prop :=
  s.vk = θ.vk ∧ s.away = [] ∧ s.firsts.length = s.insts.length ∧ s.insts.length ≤ j ∧ s.signers.length ≤ j
def state (θ : Ghost x) (φ : Fees) (j : ℕ) : _root_.Cost.Rep (Keygen.Up x.T) := fun s w => Kept θ j s ∧ upOf θ φ j (upParts s) w
section
variable {s : Keygen.Up x.T}
instance [h : Ev E v s (state θ φ j) c m] : Ev E v (upParts s) (upOf θ φ j) c m := h.as fun _ g => g.2
instance {r} [h : Ev E v (upParts s).1 r c m] : Ev E v s.params r c m := h
instance (priority := 1200) {r} [h : Ev E v (upParts s).2.1 r c m] : Ev E v s.insts.length r c m := h
instance {r} [h : Ev E v (upParts s).2.2.1 r c m] : Ev E v (starts s) r c m := h
instance {r} [h : Ev E v (upParts s).2.2.2.1 r c m] : Ev E v (Other s) r c m := h
instance {r} [h : Ev E v (upParts s).2.2.2.2.1 r c m] : Ev E v (instAt s) r c m := h
instance {r} [h : Ev E v (upParts s).2.2.2.2.2.1 r c m] : Ev E v (firstAt s.firsts) r c m := h
instance {r} [h : Ev E v (upParts s).2.2.2.2.2.2.1 r c m] : Ev E v s.mine r c m := h
instance {r} [h : Ev E v (upParts s).2.2.2.2.2.2.2.1 r c m] : Ev E v s.run r c m := h
instance (priority := 1200) {r} [h : Ev E v (upParts s).2.2.2.2.2.2.2.2.1 r c m] : Ev E v s.signers.length r c m := h
instance {r} [h : Ev E v (upParts s).2.2.2.2.2.2.2.2.2.1 r c m] : Ev E v (signerAt s) r c m := h
instance {r} [h : Ev E v (upParts s).2.2.2.2.2.2.2.2.2.2.1 r c m] : Ev E v s.links r c m := h
instance {r} [h : Ev E v (upParts s).2.2.2.2.2.2.2.2.2.2.2 r c m] : Ev E v s.log r c m := h
theorem ev_read [_root_.Cost.Data α] {f : α → β} {y : α} {r} (h : Ev E v f (table r) c m) (h' : Ev E v y (sized b) c' m') :
    Ev E v (f y) r (ap .get c c') (m + m' + 1 + 2 * b + 1) := h.op .get h' fun _ _ p p' => ⟨p'.1 ▸ p y, Nat.mul_le_mul_left 2 p'.2⟩
instance (priority := 1200) evInst {r} [h : Ev E v (instAt s) (table r) c m] [h' : Ev E v n (sized b) c' m'] :
    Ev E v s.insts[n]? r (ap .get c c') (m + m' + 1 + 2 * b + 1) := ev_read h h'
instance (priority := 1200) evSigner {r} [h : Ev E v (signerAt s) (table r) c m] [h' : Ev E v n (sized b) c' m'] :
    Ev E v s.signers[n]? r (ap .get c c') (m + m' + 1 + 2 * b + 1) := ev_read h h'
instance evFirst {y r} [h : Ev E v (firstAt s.firsts) (table r) c m] [h' : Protocol.Field E v y b c' m'] :
    Ev E v (firstAt s.firsts y) r (ap .get c c') (m + m' + 1 + 2 * b + 1) := ev_read h h'.out
instance (priority := 1200) evMemFirst {y} [h : Ev E v (¬ firstAt s.firsts y = none) (sized b) c m] : Ev E v (y ∈ s.firsts) (sized 2) c m :=
  h.test (by simp [firstAt])
theorem idx_end [i : BEq α] [j : LawfulBEq α] {y : α} {l : List α} (h : y ∉ l) : l.idxOf y = l.length := List.idxOf_eq_length h
instance (priority := 1200) evIdxFirst {y} {d : PLift (BEq (Party x.G × FirstEntry))} [@LawfulBEq _ d.down] [g : Ev E v s (state θ φ j) c' m']
    [h : Ev E v ((firstAt s.firsts y).getD s.insts.length) (sized b) c m] : Ev E v (@List.idxOf _ d.down y s.firsts) (sized b) c m := by
  obtain ⟨_, g, -⟩ := held_of g
  obtain ⟨i⟩ := d
  obtain rfl : i = @instBEqOfDecidableEq _ fun a b => propDecidable (a = b) := lawful_beq_subsingleton ..
  unfold firstAt at h; split_ifs at h with e
  · exact h
  · exact ((idx_end (i := (_)) (j := ‹_›) e).trans g.2.2.1).symm ▸ h
end

def IsOne : Run x.G → Prop | .one .. => True | _ => False
def twoOf : Run x.G → Option ((Party x.G → FirstEntry) × SecondEntry x.G) | .two _ _ _ e y => some (e, y.1) | _ => none
theorem ev_tag {y : Run x.G} (k : ℕ) (hk : k < 4) (h : Ev E v y inst c m) :
    Ev E v ((code y).fst = num k) (sized 2) (ap .eq (.comp .fst c) (.num k)) (m + 16) :=
  ((h.comp (c' := .fst) (m' := 1) (e' := ()) (r' := fun _ u => u = (code y).fst) fun _ g => ⟨_, _, rfl, by rw [g.1], le_rfl⟩).op .eq
    (y := ()) (r' := fun _ u => u = num k) (m' := 3) (k := 7) ⟨_, _, rfl, rfl, Nat.succ_le_succ (Nat.size_le.2 hk)⟩ (by
    rintro _ _ rfl rfl
    have := Nat.size_le.2 (show k < 2 ^ 2 from hk); have : Nat.size 4 = 3 ∧ Nat.size 3 = 2 ∧ Nat.size 2 = 2 := by decide +kernel
    refine ⟨⟨rfl, Small.out (α := Prop) _⟩, ?_⟩
    cases y <;> simp only [Op.run, code, Val.fst, Val.size, Nat.size_one] <;> omega)).le (by omega)
instance evIsOne {y : Run x.G} [h : Ev E v y inst c m] : Ev E v (IsOne y) (sized 2) (ap .eq (.comp .fst c) (.num 1)) (m + 16) :=
  (ev_tag 1 (by decide) h).test (by
    cases y <;> first | exact iff_of_true rfl trivial | exact iff_of_false (fun e => by have := Val.num.inj e; dsimp only at this; omega) id)
abbrev twoC : Code := .ite (ap .eq (.comp .fst .id) (.num 2)) (.pair (.num 1) (.comp (.pair .fst (.comp .fst .snd))
  (.comp .snd (.comp .snd (.comp .snd .snd))))) (.num 0)
instance evTwoOf [L : Lends E x φ] {y : Run x.G} [h : Ev E v y inst c m] :
    Ev E v (twoOf y) (maybe (both (listed one) (sized 12805))) (.comp twoC c) (m + 35) :=
  (h.comp (m' := 34) fun w g => ((ev_tag 2 (by decide) (ev_id g)).branch (p := (code y).fst = num 2) (fun _ => test_zero) (m' := 16) (m'' := 1)
    (fun e => by
      obtain ⟨rfl, g⟩ := g
      cases y <;> first | (have := Val.num.inj e; dsimp only at this; omega) | exact ⟨_, _, rfl, ⟨rfl, Protocol.listed_code fun j => ⟨rfl, g.1 j⟩, fits _⟩, by decide⟩)
    fun e => ⟨_, _, rfl, by cases y <;> first | rfl | exact absurd rfl e, le_rfl⟩).le (by omega)).le (by omega)
def Given (x : Caps) (P : (E : Library) → (φ : Fees) → Ghost x → ℝ≥0∞ → Port (Keygen.Op x.T) Keygen.Op.Reply → Prop) : Prop :=
  ∀ E φ [Lends E x φ] θ δ J [Under J θ φ], P E φ θ δ J
end Rime.Counted.Upper
