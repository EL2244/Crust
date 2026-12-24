import MoulinHelped.Counted.Proof.Programs.ByteFieldMake
import MoulinHelped.Counted.Proof.Programs.SeatPackSize
open Cost MoulinMajority.Check MoulinHelped.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n x y N N' β π : ℕ} {t : Task G}

theorem _root_.Cost.Ev.fewer' {α : Type} {l : List α} {r : _root_.Cost.Rep α} (h : Ev E v l (many r a) c m) (e : a ≤ b) : Ev E v l (many r b) c m :=
  h.fewer (h.long.trans e)
abbrev Sheet (G : Setup) := List (Party G) × List (Party G) × List (Party G) × ℕ × ℕ × ℕ × ℕ × List (Party G) × ℕ
abbrev sheetRep : _root_.Cost.Rep (Sheet G) :=
  _root_.Cost.both (many seat 128) (_root_.Cost.both (many seat 128) (_root_.Cost.both (many seat 128) (_root_.Cost.both (upto 63) (_root_.Cost.both (upto 32) (_root_.Cost.both (upto 3183) (_root_.Cost.both (upto 3183)
    (_root_.Cost.both (many seat 128) (upto 128))))))))
def checkOn (S D : List (Party G)) (k1 k2 : ℕ) : List (List (Field G)) :=
  [[.list [(false, 8), (true, 16)]], [.sum D [(false, 16 * k1 - 16)]], [.list [(false, 8)]], [.sum D [(false, 16 * k2)]],
   [.list [(false, 8)]], [.echo "gate" S S [(false, 8), (true, 16)] [(false, 24), (false, 8)]], [.echo "locked" S S]]
def makeOn (S D : List (Party G)) : List (List (Field G)) :=
  [[.nonces, .ciphertexts S S], [.deal false, .deal true], [.sum D [(false, 30984)], .echo "dealt" S S],
   [.sum D [(false, 5764)]], [.sum D [(false, 5758)]], [.sum D [(false, 4540)]], [.sum D [(false, 31)]], [.sum D [(false, 12)]],
   [.sum D [(false, 6)]], [.sum D [(false, 6)]], [.sum D [(false, 2)]], [.sum D [(false, 84)]], [.sum D [(false, 40)]],
   [.sum D [(false, 20)]], [.sum D [(false, 8)]], [.sum D [(false, 2)]]]
def madeOn (S : List (Party G)) (f : ℕ) : List (List (Field G)) :=
  [[.sum S [(false, 4269), (true, 2629)]], [.echo "omega" S S [(false, 12)]], [.batched "Tz" (false, 1536)],
   [.echo "T" S S [(false, ceilDiv 1536 (f + 1)), (false, 2), (false, 21), (true, 21)]], [.echo "coin" S S [(false, 8), (true, 16)]],
   [.echo "tag key" S S [(false, 8), (true, 16), (false, 8), (true, 16)]], [.echo "tag gap" S S [(false, 8), (true, 16)]],
   [.echo "tag test" S S [(false, 8), (true, 16)]], [.echo "stored" S S]]
def batchOn (S D R : List (Party G)) (K : ℕ) : List (List (Field G)) :=
  [[.nonces, .octets R], [.deal false, .deal true, .octets S, .word 64],
   [.sum D [(false, 62716 * K)], .echo "dealt" S S, .toCoordinator R [(true, 5632 * K)], .word 64],
   [.sum D [(false, 3136 * K)], .octets R, .toCoordinator S [(false, 40), (true, 40)], .image (1536 * K)],
   [.sum D [(false, 3168 * K)]], [.sum D [(false, 629 * K)]], [.sum D [(false, 75 * K)]], [.sum D [(false, 30 * K)]],
   [.sum D [(false, 15 * K)]], [.sum D [(false, 244 * K)]]]
def loadOn (S N : List (Party G)) (f K g : ℕ) : List (List (Field G)) :=
  [[.batched "load" (false, 2816)], [.echo "loaded" S S [(false, ceilDiv 2816 (f + 1))]],
   [.sum N [(false, 512 + 2788 * K), (true, (8 + 8 * g) * K)]]]
def handOn (S N A : List (Party G)) : List (List (Field G)) :=
  [[.nonces, .ciphertexts S N, .ciphertexts N A], [.deal true], [.echo "dealt" A A], [.sum A [(false, 5912), (true, 2608), (false, 16), (true, 32)]],
   [.echo "coin" N N [(false, 8), (true, 16)]], [.echo "tag key" N N [(false, 8), (true, 16), (false, 8), (true, 16), (false, 8), (true, 16)]],
   [.echo "tag gap" N N [(false, 8), (true, 16)]], [.echo "tag test" N N [(false, 8), (true, 16)]], [.echo "stored" N N]]
section
variable (z : Sheet G)
def checks := checkOn z.1 z.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2.1
def makes := makeOn z.1 z.2.1
def mades := madeOn z.1 z.2.2.2.1
def batches := batchOn z.1 z.2.1 z.2.2.1 z.2.2.2.2.1
def loads := loadOn z.1 z.2.2.2.2.2.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.2.2.2
end
abbrev Flies (s n : ℕ) (f : ∀ {G}, Sheet G → List (List (Field G))) : Prop :=
  Made s fun g => ∀ G E (z : Held (sheetRep (G := G))), Ev E z.w (f z.a) (many fields n) g (2 ^ 13)
theorem checks_made : Flies 2000 7 checks := ⟨_, fun G E z =>
  (flights_le (by unfold checks checkOn; infer_instance) (by decide) (by decide)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem makes_made : Flies 3000 16 makes := ⟨_, fun G E z =>
  (flights_le (by unfold makes makeOn; infer_instance) (by decide) (by decide)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem mades_made : Flies 3000 9 mades := ⟨_, fun G E z =>
  (flights_le (by unfold mades madeOn; infer_instance) (by decide) (by decide)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem batches_made : Flies 3000 10 batches := ⟨_, fun G E z =>
  (flights_le (by unfold batches batchOn; infer_instance) (by decide) (by decide)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem loads_made : Flies 1500 3 loads := ⟨_, fun G E z =>
  (flights_le (by unfold loads loadOn; infer_instance) (by decide) (by decide)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem hands_made : Made 3000 fun g => ∀ G E (z : Held (_root_.Cost.both (many (seat (G := G)) 128) (_root_.Cost.both (many seat 128) (many seat 256)))),
    Ev E z.w (handOn z.a.1 z.a.2.1 z.a.2.2) (many fields 32) g (2 ^ 13) := ⟨_, fun G E z =>
  (flights_le (by unfold handOn; infer_instance) (by decide) (by decide)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def runOn (batch : Prop) (z : Sheet G) := if batch then batches z ++ checks z ++ loads z else makes z ++ checks z ++ mades z
def sheet (t : Task G) : Sheet G := (t.partyList, t.dealers, t.dealers, t.f, t.attempts, t.plan.k1, t.plan.k2,
  t.partyList.filter (· ∉ t.signers), #t.signers)
def packOn (S D W : List (Party G)) (K : ℕ) (y : ℕ × ℕ × ℕ × ℕ) : List (List (Field G)) :=
  [[.nonces, .octets D], [.packed 2, .octets S, .word 64], [.packed 3, .echo "dealt" S W, .toCoordinator D [(true, 2816 * y.1)], .word 64],
   [.packed 4, .octets D, .toCoordinator W [(false, 40), (true, 40)]], [.packed 5], [.packed 6],
   [.sum D [(false, 256 * K)], .packed 7, .image (1536 * K)], [.packed 8], [.packed 9], [.packed 10],
   [.packed 11, .clear y.2.2.2, .echo "held" S W], [.list [(false, 8), (false, 8), (true, 16)]],
   [.sum S [(false, 16 * y.2.1 - 16)]], [.list [(false, 8)]], [.sum S [(false, 16 * y.2.2.1)]], [.list [(false, 8)]],
   [.echo "gate" S W [(false, 16), (false, 8)] [(false, 24), (false, 8), (true, 16)]], [.echo "locked" S W]]
def packNums (t : Task G) : ℕ × ℕ × ℕ × ℕ := (t.candidates, (plan t).k1, (plan t).k2, t.slots * openedIn t 11)
abbrev numsRep : _root_.Cost.Rep (ℕ × ℕ × ℕ × ℕ) := _root_.Cost.both (upto 64) (_root_.Cost.both (upto 2048) (_root_.Cost.both (upto 2049) (upto 22936)))
theorem flights_eq (t : Task G) : t.rounds = if ¬ t.slots = 0 then packOn t.partyList t.dealers (holds t) t.attempts (packNums t) else
    if t.cap.1 = 2 then handOn t.partyList t.receiverList (seats t) else runOn (t.cap.1 = 1) (sheet t) := by
  rcases t with ρ | ⟨S, key, K, _ | k, w, T⟩ | _
  · rw [if_neg (by simp [Task.slots]), if_neg (by simp [Task.cap]), runOn, if_neg (by simp [Task.cap])]; rfl
  · rw [if_neg (by simp [Task.slots]), if_neg (by simp [Task.cap]), runOn, if_pos (by simp [Task.cap]), sheet]
    simp only [Task.rounds, sort_rounders]; rfl
  · rw [if_pos (by simp [Task.slots])]; simp only [Task.rounds, sort_rounders]; rfl
  · rfl
theorem runOn_made : Made (2 ^ 14) fun g => ∀ G E (z : Held (_root_.Cost.both (sized (α := Prop) 2) (sheetRep (G := G)))),
    Ev E z.w (runOn z.a.1 z.a.2) (many fields 32) g (2 ^ 15) := ⟨_, fun G E z => by
  have S : Ev E z.w z.a.2 sheetRep _ _ := inferInstance
  have := call1 (checks_made.spec G E) S; have := call1 (makes_made.spec G E) S; have := call1 (mades_made.spec G E) S
  have := call1 (batches_made.spec G E) S; have := call1 (loads_made.spec G E) S
  unfold runOn
  exact (Ev.fewer' (inferInstance : Ev E z.w _ (many fields _) _ _) (by decide)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem packs_made : Made 4000 fun g => ∀ G E (z : Held (_root_.Cost.both (many (seat (G := G)) 128) (_root_.Cost.both (many seat 128) (_root_.Cost.both (many seat 128)
    (_root_.Cost.both (upto 32) numsRep))))), Ev E z.w (packOn z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2.1 z.a.2.2.2.2) (many fields 32) g (2 ^ 13) := ⟨_, fun G E z =>
  (flights_le (by unfold packOn; infer_instance) (by decide) (by decide)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem numsOf_made : Made 14000 fun g => ∀ G E (y : Held (dims (G := G))), Ev E y.w (packNums y.a) numsRep g 48000 :=
  ⟨_, fun G E y => by
    have := y.ok.1
    have B := Pk.lengths_made.spec G E y
    have C : Ev E y.w (y.a.slots * openedIn y.a 11) (upto 22936) _ _ := Ev.upto Ev.wantCode (Pk.clear_le y.ok.2.1)
    have D : Ev E y.w y.a.candidates (upto 64) _ _ := inferInstance
    exact ((D.two (B.two C)).comp (c' := .pair .fst (.pair (.comp .fst (.comp .fst .snd)) (.pair (.comp .snd (.comp .fst .snd)) (.comp .snd .snd))))
      (m' := 17) fun _ ⟨_, _, e, p, _, _, e', q, q'⟩ => e ▸ e' ▸ ⟨_, _, rfl, ⟨p, q.1, q.2, q'⟩, le_rfl⟩).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem nums_made (G : Setup) : Grants G (2 ^ 14) task (packNums (G := G)) numsRep (2 ^ 17) 2 :=
  ⟨_, fun k E β π _ z => (((dims_made G).spec k E β π z).once (numsOf_made.spec G E)).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem sheet_made (G : Setup) : Grants G (2 ^ 16) task (sheet (G := G)) sheetRep (2 ^ 29 + 2 ^ 27) 530 :=
  ⟨_, fun k E β π _ z => by
    have K : Ev E z.w (z.a.partyList, z.a.signers) (_root_.Cost.both (many seat 128) seatSet) _ _ := inferInstance
    have N := K.once (f := fun y => (y.1.filter (· ∉ y.2), #y.2)) (r' := _root_.Cost.both (many seat 128) (upto 256)) fun y => Ev.le (n := 2 ^ 26) Ev.want (by decide +kernel)
    replace N := N.as (e' := (z.a.partyList.filter (· ∉ z.a.signers), #z.a.signers)) (r' := _root_.Cost.both (many seat 128) (upto 128))
      fun _ u => ⟨u.1, u.2.1, card_keep z.ok.2.1⟩
    exact (inferInstance : Ev E z.w (z.a.partyList, z.a.dealers, z.a.dealers, z.a.f, z.a.attempts, z.a.plan.k1, z.a.plan.k2,
      z.a.partyList.filter (· ∉ z.a.signers), #z.a.signers) sheetRep _ _).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem flights_made (G : Setup) : Grants G (2 ^ 18) task (Task.rounds (G := G)) (many fields 32) (2 ^ 30) 530 :=
  ⟨_, fun k E β π _ z => by
    have S := (sheet_made G).spec k E β π z
    have A := call2 (f := runOn) (runOn_made.spec G E) (inferInstance : Ev E z.w (z.a.cap.1 = 1) _ _ _) S
    have B := call1 (f := fun y : _ × _ × _ => handOn y.1 y.2.1 y.2.2) (hands_made.spec G E)
      (inferInstance : Ev E z.w (z.a.partyList, z.a.receiverList, seats z.a) _ _ _)
    have N := (nums_made G).spec k E β π z
    have C := call1 (f := fun y : _ × _ × _ × _ × _ => packOn y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) (packs_made.spec G E)
      (inferInstance : Ev E z.w (z.a.partyList, z.a.dealers, holds z.a, z.a.attempts, packNums z.a) _ _ _)
    dsimp only at B C
    rw [flights_eq]
    exact Ev.want.le (by simp only [wd_eq, sizes]; omega), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Programs.Byte
