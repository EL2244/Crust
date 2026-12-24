-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ByteFieldTarget`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.ByteFieldRoute
namespace MoulinMajority.Adaptive.OnBytes.Code
namespace Byte
end Byte
export MoulinMajority.Adaptive.Code (erase_made)
export MoulinMajority.Adaptive.Code.Seats (Grants)
export MoulinMajority.Counted.Programs (call1 call2 exact)
end MoulinMajority.Adaptive.OnBytes.Code
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.OnBytes.Code.Byte
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Adaptive.Code.Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n x y N N' β π : ℕ} {t : Task G}
variable {f : Field G} {j : Party G}

theorem erase_eq (l : List (Party G)) (x : Party G) : l.erase x = l.take (l.idxOf x) ++ l.drop (l.idxOf x + 1) := by
  rw [← List.eraseIdx_eq_take_drop_succ, List.eraseIdx_idxOf_eq_erase]
theorem erase_made : Made 1024 fun g => ∀ (G : Setup) [Fair G] E (z : Held (_root_.Cost.both (many (seat (G := G)) 256) seat)),
    Ev E z.w (z.a.1.erase z.a.2) (many seat 256) g (2 ^ 20) := ⟨_, fun G _ E z => by
  have I : Ev E z.w (z.a.1.idxOf z.a.2) (upto 256) _ _ := Ev.want
  have I' : Ev E z.w (z.a.1.idxOf z.a.2) (sized (wd 256)) _ _ := I.as fun _ => upto_sized
  have T := (inferInstance : Ev E z.w z.a.1 _ _ _).firsts I' le_rfl (I.most.trans_lt (by decide))
  have A : Ev E z.w (z.a.1.take (z.a.1.idxOf z.a.2) ++ z.a.1.drop (z.a.1.idxOf z.a.2 + 1)) (many seat _) _ _ := inferInstance
  rw [← erase_eq] at A
  exact (A.fewer (List.length_erase_le.trans z.ok.1.1)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

abbrev Deal (G : Setup) := List (Party G) × List (Party G) × List (Party G) × ℕ
abbrev dealRep : _root_.Cost.Rep (Deal G) := _root_.Cost.both (many seat 128) (_root_.Cost.both (many seat 128) (_root_.Cost.both (many seat 128) (upto 63)))
def dealOf (t : Task G) (b : Bool) : Deal G := (t.partyList, t.dealers, t.holders b, t.degree b)
def seededOn (z : Deal G) (i : Party G) : List (Party G) :=
  ((if i ∈ z.2.2.1 then z.2.1 else z.2.2.1).rotate (z.2.1.idxOf i + 1)).take (z.2.2.2 + 1)
def others (S T : List (Party G)) (i : Party G) : List (Party G) := S.filter fun j => decide (¬ j = i ∧ ¬ j ∈ T)
def targetsOn (z : Deal G) (i : Party G) (f : Field G) : List (Party G) :=
  if tagOf f = 2 then (if i ∈ z.2.1 then others z.2.2.1 (seededOn z i) i else []) else (if tagOf f = 6 then z.1 else toOf f).erase i
theorem targets_eq (t : Task G) (i : Party G) (f : Field G) : f.targets t i = targetsOn (dealOf t (sideOf f)) i f := by
  cases f
  case deal b =>
    show (t.holders b).filter (t.Unseeded b i ·) = if i ∈ t.dealers then others (t.holders b) (t.seeded b i) i else []
    by_cases e : i ∈ t.dealers
    · rw [if_pos e]; exact List.filter_congr fun j h => by simp [Task.Unseeded, e, h]
    · simp [Task.Unseeded, e]
  all_goals simp [Field.targets, targetsOn, fieldParts, tagOf, toOf, dealOf]
theorem seededOn_made : Made 1200 fun g => ∀ (G : Setup) [Fair G] E (z : Held (_root_.Cost.both (dealRep (G := G)) seat)),
    Ev E z.w (seededOn z.a.1 z.a.2) (many seat 128) g (2 ^ 19) := ⟨_, fun G _ E z => by
  have h : Ev E z.w (if z.a.2 ∈ z.a.1.2.2.1 then z.a.1.2.1 else z.a.1.2.2.1) (many seat 128) _ _ := Ev.want
  have h' : Ev E z.w (z.a.1.2.1.idxOf z.a.2 + 1) (upto (128 + 1)) _ _ := Ev.want
  exact ((call2 (f := List.rotate) (Adaptive.Code.rotate_made.spec _ seat E) h h').firsts (i := z.a.1.2.2.2 + 1) Ev.wantCode (by decide)
    (by have := z.ok.1.2.2.2.2; omega)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem others_made : Made 300 fun g => ∀ (G : Setup) [Fair G] E (z : Held (_root_.Cost.both (many (seat (G := G)) 128) (_root_.Cost.both (many seat 128) seat))),
    Ev E z.w (others z.a.1 z.a.2.1 z.a.2.2) (many seat 128) g (2 ^ 24 - 2 ^ 21) :=
  ⟨_, fun G _ E z => by unfold others; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem targetsOn_made : Made 3000 fun g => ∀ (G : Setup) [Fair G] E (z : Held (_root_.Cost.both (dealRep (G := G)) (_root_.Cost.both seat field))),
    Ev E z.w (targetsOn z.a.1 z.a.2.1 z.a.2.2) (many seat 256) g (2 ^ 24 - 2 ^ 20) := ⟨_, fun G _ E z => by
  have := Ev.seats (inferInstance : Ev E z.w (toOf z.a.2.2) _ _ _)
  have I : Ev E z.w z.a.2.1 seat _ _ := inferInstance
  have := call2 (f := List.erase) (erase_made.spec G E)
    (Ev.want : Ev E z.w (if tagOf z.a.2.2 = 6 then z.a.1.1 else toOf z.a.2.2) (many seat 256) _ _) I
  have := call2 (f := seededOn) (seededOn_made.spec G E) (inferInstance : Ev E z.w z.a.1 _ _ _) I
  have := call1 (f := fun y : _ × _ × _ => others y.1 y.2.1 y.2.2) (others_made.spec G E)
    (inferInstance : Ev E z.w (z.a.1.2.2.1, seededOn z.a.1 z.a.2.1, z.a.2.1) _ _ _)
  dsimp only at this
  unfold targetsOn
  exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [Fair G] {z : Deal G} [h : Ev E v z dealRep c m] [h' : Ev E v j (sized a) c' m'] [h'' : Ev E v f field c'' m''] :
    Ev E v (targetsOn z j f) (many seat 256) (.comp targetsOn_made.code (.pair c (.pair c' c'')))
      (m + (m' + m'' + 1) + 1 + (2 ^ 24 - 2 ^ 20) + 1) :=
  have := h'.party
  call2 (f := fun D (y : _ × _) => targetsOn D y.1 y.2) (targetsOn_made.spec G E) h (inferInstance : Ev E v (j, f) (_root_.Cost.both seat field) _ _)
theorem dealOf_made (G : Setup) : Grants G (2 ^ 14) (_root_.Cost.both task field) (fun x : Task G × Field G => dealOf x.1 (sideOf x.2)) dealRep (2 ^ 18) 8 :=
  ⟨_, fun k E β π _ z => (inferInstance : Ev E z.w (z.a.1.partyList, z.a.1.dealers, z.a.1.holders (sideOf z.a.2), z.a.1.degree (sideOf z.a.2))
    dealRep _ _).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem targets_made (G : Setup) : Grants G (2 ^ 15) (_root_.Cost.both task (_root_.Cost.both seat field))
    (fun x : Task G × Party G × Field G => x.2.2.targets x.1 x.2.1) (many seat 256) (2 ^ 24) 8 :=
  ⟨_, fun k E β π _ z => by
    have := (dealOf_made G).ev₂ (inferInstance : Ev E z.w z.a.1 _ _ _) (inferInstance : Ev E z.w z.a.2.2 _ _ _)
    dsimp only at this
    simp only [targets_eq]; exact Ev.want.le (by omega), Sized.out.trans (by decide +kernel)⟩
def sourcesOn (z : Deal G) (S : List (Party G)) (j : Party G) (f : Field G) : List (Party G) :=
  if tagOf f = 11 then [j] else S.filter fun i => decide (j ∈ targetsOn z i f)
theorem sourcesOn_made : Made 4000 fun g => ∀ (G : Setup) [Fair G] E (z : Held (_root_.Cost.both (dealRep (G := G)) (_root_.Cost.both (many seat 256) (_root_.Cost.both seat field)))),
    Ev E z.w (sourcesOn z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2) (many seat 256) g (2 ^ 32 + 2 ^ 10) :=
  ⟨_, fun G _ E z => by unfold sourcesOn; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem sources_made (G : Setup) : Grants G (2 ^ 15) (_root_.Cost.both task (_root_.Cost.both seat field))
    (fun x : Task G × Party G × Field G => x.2.2.sources x.1 x.2.1) (many seat 256) (2 ^ 33) 11 :=
  ⟨_, fun k E β π _ z => by
    have := (dealOf_made G).ev₂ (inferInstance : Ev E z.w z.a.1 _ _ _) (inferInstance : Ev E z.w z.a.2.2 _ _ _)
    have := (senders_made G).ev₂ (inferInstance : Ev E z.w z.a.1 _ _ _) (inferInstance : Ev E z.w z.a.2.2 _ _ _)
    dsimp only at *
    have e : z.a.2.2.sources z.a.1 z.a.2.1 = sourcesOn (dealOf z.a.1 (sideOf z.a.2.2)) (z.a.2.2.senders z.a.1) z.a.2.1 z.a.2.2 := by
      simp only [Field.sources, sourcesOn, targets_eq]; cases z.a.2.2 <;> simp [tagOf, fieldParts]
    rw [e]
    exact (call1 (f := fun y : _ × _ × _ × _ => sourcesOn y.1 y.2.1 y.2.2.1 y.2.2.2) (sourcesOn_made.spec G E)
      (inferInstance : Ev E z.w (dealOf z.a.1 (sideOf z.a.2.2), z.a.2.2.senders z.a.1, z.a.2) _ _ _)).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.OnBytes.Code.Byte
