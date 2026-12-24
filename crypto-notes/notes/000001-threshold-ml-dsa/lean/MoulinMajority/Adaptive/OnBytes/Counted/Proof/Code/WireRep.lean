-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.WireRep`.
import MoulinMajority.Adaptive.Counted.Proof.Code.GameKey
import MoulinMajority.Adaptive.Counted.Proof.Code.GameLLate
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.ByteStub
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.Seat
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WirePay
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.WireShape
namespace MoulinMajority.Adaptive.OnBytes.Code
export MoulinMajority.Adaptive.Code (numbers)
export MoulinMajority.Counted.Programs (lt_of_size nonce picked size_le_of_lt strings)
end MoulinMajority.Adaptive.OnBytes.Code
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.OnBytes.Code.Wire
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {G : Setup} {E : Library} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b j k m m' m'' n β π : ℕ}

instance : Ev E v () any (.num 0) 1 := ⟨_, _, rfl, trivial, le_rfl⟩
theorem evBoth {x : X} {y : Y} {r r'} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') : Ev E v (x, y) (Cost.both r r') (.pair c c') (m + m' + 1) :=
  inferInstance
instance (priority := 950) : Ev E v (0 : ℕ) (upto 32) (.num 0) 1 := Ev.blank
def spot : Cost.Rep (ℕ ⊕ ℕ) := fun x w => sized 310 x w ∧ x.elim id id < 2 ^ 300
theorem cnt_lt {x : ℕ} (h : cnt x w) : x < 2 ^ 300 := lt_of_size (h.1 ▸ h.2)
theorem cnt_of {x : ℕ} (h : x < 2 ^ 300) : cnt x (num x) := ⟨rfl, size_le_of_lt h⟩
instance : AsEither spot cnt cnt := ⟨fun o w h => by
  cases o <;> exact h.1.1 ▸ ⟨rfl, cnt_of h.2⟩⟩
theorem evInl {x : ℕ} (h : Ev E v x cnt c m) : Ev E v (Sum.inl x) spot (.pair (.num 0) c) (m + 3) :=
  (codeInl (β := ℕ) (h := h)).as fun _ u => ⟨sized_le (by decide) u, let ⟨_, _, _, g, _⟩ := h.out; cnt_lt g⟩
theorem evInr {x : ℕ} (h : Ev E v x cnt c m) : Ev E v (Sum.inr x) spot (.pair (.num 1) c) (m + 3) :=
  (codeInr (α := ℕ) (h := h)).as fun _ u => ⟨sized_le (by decide) u, let ⟨_, _, _, g, _⟩ := h.out; cnt_lt g⟩
abbrev dig : Cost.Rep Bytes := sized 520
abbrev wrapped : Cost.Rep (Bytes × ℕ) := Cost.both (sized (2 ^ 14)) cnt
abbrev sentTo : Cost.Rep (Party G → Bytes × ℕ) := table (withDefault ([], 0) wrapped)
abbrev picking : Cost.Rep Bytes := sized (2 ^ 16 + 2)
def linkParts (l : Link G) := (l.party, l.task, l.parts, l.runBelow, l.first, l.keys, l.nonce, l.sid, l.digest, l.ditherSalt, l.seeds, l.sent, l.runs, l.apart,
  l.n, l.start, l.attempts, l.live, l.taken, l.last, l.audited, l.isOpen, l.picks, l.rid, l.wide, ())
abbrev linkRep (β : ℕ) : Cost.Rep (Party G × Task G × List Bytes × (ℕ ⊕ ℕ) × ℕ × (Party G → ℕ) × Bytes × Bytes × Bytes × Bytes × List ℕ ×
    (Party G → Bytes × ℕ) × (Party G → ℕ) × List (Party G) × ℕ × ℕ × ℕ × ℕ × ℕ × Message G × Finset ℕ × Bool × Bytes × Option (SessionId G) × Option ℕ × Unit) :=
  Cost.both seat (Cost.both task (Cost.both (strings β 8) (Cost.both spot (Cost.both cnt (Cost.both (table cnt) (Cost.both dig (Cost.both dig (Cost.both dig (Cost.both dig
    (Cost.both (many cnt 64) (Cost.both sentTo (Cost.both (fits (2 ^ 20) (table cnt)) (Cost.both (many cnt 768) (Cost.both cnt (Cost.both cnt (Cost.both (upto 32)
    (Cost.both (upto 32) (Cost.both (upto 32) (Cost.both body (Cost.both picked (Cost.both (sized 2) (Cost.both picking
    (Cost.both (maybe rid) (Cost.both (maybe cnt) any))))))))))))))))))))))))
def Sane (l : Link G) : Prop := (l.party ∈ seats l.task ∨ l.runBelow.isRight ∧ l.task.receivers = ∅) ∧ (l.n = 0 → l.attempts = 0 ∧ l.runBelow.isLeft) ∧
  (l.runBelow.isRight → l.task.slots = 0)
theorem Sane.early {l : Link G} (h : Sane l) (e : l.runBelow.isLeft) : l.party ∈ seats l.task :=
  h.1.resolve_right fun g => by revert e g; cases l.runBelow <;> simp
def wl (β : ℕ) : Cost.Rep (Link G) := fun l w => linkRep β (linkParts l) w ∧ Sane l
variable {l : Link G}
theorem evLink (s : Sane l) (h : Ev E v (linkParts l) (linkRep β) c m) : Ev E v l (wl β) c m := h.as fun _ u => ⟨u, s⟩
theorem mkLink {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24}
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 : Code}
    {m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 m18 m19 m20 m21 m22 m23 m24 : ℕ}
    (s : Sane (G := G) ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24⟩)
    [h0 : Want E v x0 seat c0 m0] [h1 : Want E v x1 task c1 m1] [h2 : Want E v x2 (strings β 8) c2 m2] [h3 : Want E v x3 spot c3 m3]
    [h4 : Want E v x4 cnt c4 m4] [h5 : Want E v x5 (table cnt) c5 m5] [h6 : Want E v x6 dig c6 m6] [h7 : Want E v x7 dig c7 m7]
    [h8 : Want E v x8 dig c8 m8] [h9 : Want E v x9 dig c9 m9] [h10 : Want E v x10 (many cnt 64) c10 m10]
    [h11 : Want E v x11 sentTo c11 m11] [h12 : Want E v x12 (fits (2 ^ 20) (table cnt)) c12 m12]
    [h13 : Want E v x13 (many cnt 768) c13 m13] [h14 : Want E v x14 cnt c14 m14] [h15 : Want E v x15 cnt c15 m15]
    [h16 : Want E v x16 (upto 32) c16 m16] [h17 : Want E v x17 (upto 32) c17 m17] [h18 : Want E v x18 (upto 32) c18 m18]
    [h19 : Want E v x19 body c19 m19] [h20 : Want E v x20 picked c20 m20] [h21 : Want E v x21 (sized 2) c21 m21]
    [h22 : Want E v x22 picking c22 m22] [h23 : Want E v x23 (maybe rid) c23 m23] [h24 : Want E v x24 (maybe cnt) c24 m24] :
    Ev E v (⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24⟩ : Link G) (wl β)
    (.pair c0 (.pair c1 (.pair c2 (.pair c3 (.pair c4 (.pair c5 (.pair c6 (.pair c7 (.pair c8 (.pair c9 (.pair c10 (.pair c11 (.pair
    c12 (.pair c13 (.pair c14 (.pair c15 (.pair c16 (.pair c17 (.pair c18 (.pair c19 (.pair c20 (.pair c21 (.pair c22 (.pair c23
    (.pair c24 (.num 0))))))))))))))))))))))))))
    (m0 + (m1 + (m2 + (m3 + (m4 + (m5 + (m6 + (m7 + (m8 + (m9 + (m10 + (m11 + (m12 + (m13 + (m14 + (m15 + (m16 + (m17 + (m18 + (m19 +
    (m20 + (m21 + (m22 + (m23 + (m24 + 1 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) :=
  evLink s (evBoth h0.out (evBoth h1.out (evBoth h2.out (evBoth h3.out (evBoth h4.out (evBoth h5.out (evBoth h6.out (evBoth h7.out (evBoth
    h8.out (evBoth h9.out (evBoth h10.out (evBoth h11.out (evBoth h12.out (evBoth h13.out (evBoth h14.out (evBoth h15.out (evBoth
    h16.out (evBoth h17.out (evBoth h18.out (evBoth h19.out (evBoth h20.out (evBoth h21.out (evBoth h22.out (evBoth h23.out
    (evBoth h24.out Ev.want)))))))))))))))))))))))))
theorem wl.fine (h : wl β l w) : Fine l :=
  ⟨h.1.2.1.2.1, h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2, h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2, fun e => (h.2.2.1 e).1,
    fun e => h.2.1.resolve_right fun g => e (h.2.2.2 g.1)⟩
section
variable [h : Ev E v l (wl β) c m]
instance : Ev E v l.party seat (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => u.1.1
instance : Ev E v l.task task (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ u => u.1.2.1
instance : Ev E v l.parts (strings β 8) (.comp (placeCode 2) c) (m + 6) := h.place 2 fun _ u => u.1.2.2.1
instance : Ev E v l.runBelow spot (.comp (placeCode 3) c) (m + 8) := h.place 3 fun _ u => u.1.2.2.2.1
instance : Ev E v l.first cnt (.comp (placeCode 4) c) (m + 10) := h.place 4 fun _ u => u.1.2.2.2.2.1
instance : Ev E v l.keys (table cnt) (.comp (placeCode 5) c) (m + 12) := h.place 5 fun _ u => u.1.2.2.2.2.2.1
instance : Ev E v l.nonce dig (.comp (placeCode 6) c) (m + 14) := h.place 6 fun _ u => u.1.2.2.2.2.2.2.1
instance : Ev E v l.sid dig (.comp (placeCode 7) c) (m + 16) := h.place 7 fun _ u => u.1.2.2.2.2.2.2.2.1
instance : Ev E v l.digest dig (.comp (placeCode 8) c) (m + 18) := h.place 8 fun _ u => u.1.2.2.2.2.2.2.2.2.1
instance : Ev E v l.ditherSalt dig (.comp (placeCode 9) c) (m + 20) := h.place 9 fun _ u => u.1.2.2.2.2.2.2.2.2.2.1
instance : Ev E v l.seeds (many cnt 64) (.comp (placeCode 10) c) (m + 22) := h.place 10 fun _ u => u.1.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v l.sent sentTo (.comp (placeCode 11) c) (m + 24) := h.place 11 fun _ u => u.1.2.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v l.runs (fits (2 ^ 20) (table cnt)) (.comp (placeCode 12) c) (m + 26) := h.place 12 fun _ u => u.1.2.2.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v l.apart (many cnt 768) (.comp (placeCode 13) c) (m + 28) := h.place 13 fun _ u => u.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v l.n cnt (.comp (placeCode 14) c) (m + 30) := h.place 14 fun _ u => u.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v l.start cnt (.comp (placeCode 15) c) (m + 32) := h.place 15 fun _ u => u.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v l.attempts (upto 32) (.comp (placeCode 16) c) (m + 34) := h.place 16 fun _ u => u.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v l.live (upto 32) (.comp (placeCode 17) c) (m + 36) := h.place 17 fun _ u => u.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v l.taken (upto 32) (.comp (placeCode 18) c) (m + 38) := h.place 18 fun _ u => u.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v l.last body (.comp (placeCode 19) c) (m + 40) := h.place 19 fun _ u => u.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v l.audited picked (.comp (placeCode 20) c) (m + 42) := h.place 20 fun _ u => u.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v l.isOpen (sized 2) (.comp (placeCode 21) c) (m + 44) := h.place 21 fun _ u => u.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v l.picks picking (.comp (placeCode 22) c) (m + 46) := h.place 22 fun _ u => u.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v l.rid (maybe rid) (.comp (placeCode 23) c) (m + 48) := h.place 23 fun _ u => u.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v l.wide (maybe cnt) (.comp (placeCode 24) c) (m + 50) := h.place 24 fun _ u => u.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v (origin l) task (onSome (.comp (placeCode 23) c) (.comp (placeCode 1) c) (.comp .fst .snd)) (2 * m + 70) :=
  (Ev.caseOption (r := rid) (fun o => o.elim l.task (·.1)) inferInstance (inferInstance : Ev E v l.task task _ _)
    fun z => ⟨_, 3, rfl, z.ok.2.2, le_rfl⟩).le (by omega)
end
instance {i : Party G} [h : Ev E v l (wl β) c m] [h' : Ev E v i (sized b) c' m'] : Ev E v (l.sent i) wrapped
    (onSome (ap .get (.comp (placeCode 11) c) c') (.pair (.num 1) (.num 0)) .snd) (m + m' + 2 * b + 50) := by
  have : Ev E v (([], 0) : Bytes × ℕ) wrapped (.pair (.num 1) (.num 0)) 4 := ⟨_, _, rfl, ⟨⟨rfl, by decide⟩, rfl, by decide⟩, le_rfl⟩
  exact Ev.le inferInstance (by omega)

variable {k : Kit G}
instance [L : Lends E G k β π] {i : Party G} [h : Ev E v i (sized b) c m] : Ev E v (k.host i) (sized 257) (.comp (.box 10) c) (m + π + 1) :=
  h.comp fun _ e => e.1 ▸ L.host i
def core (l : Link G) := (l.party, l.nonce, (l.parts, l.sent, l.first), origin l)
abbrev mateRep (β : ℕ) : Cost.Rep (List Bytes × (Party G → Bytes × ℕ) × ℕ) := Cost.both (strings β 8) (Cost.both sentTo cnt)
def mates (L : List (Link G)) (x : Party G × Bytes) := (L.find? fun b => b.party = x.1 ∧ x.2 = b.nonce).map fun b => (core b).2.2.1
abbrev Stored (G : Setup) := Party G × Bytes × KeyInfo × (Party G → ℕ)
def recsAt (L : List (Stored G)) (x : Bytes × ℕ) := (L.find? fun y => y.2.1 = x.1 ∧ y.2.2.1.committee = x.2).map (·.2.2)
def recsOf (L : List (Stored G)) (x : Bytes × ℕ × Party G) := (L.find? fun y => y.2.1 = x.1 ∧ y.2.2.1.committee = x.2.1 ∧ y.1 = x.2.2).map (·.2.2)
def homes (L : List (ℕ × Bytes × Bytes)) (y : Bytes) := (L.find? (·.2.2 = y)).map (·.1)
def datas (L : List (ℕ × Bytes × Bytes)) (ρ : ℕ) := (L.lookup ρ).map (·.1)
/-- The number of places that stand at a host with the key y. -/
def standing (k : Kit G) (pk : Party G → Bytes) (F : Finset (Party G)) (y : Bytes) : ℕ := #{i | i ∉ F ∧ pk (k.host i) = y}
/-- The numbers of the links whose sessions have a place of host h, the last first. -/
def nears (k : Kit G) (L : List (Link G)) (h : Party G) : List ℕ := numbers (fun l => Near k h (origin l)) L
def counters : Cost.Rep (List ℕ) := fun l w => many cnt l.length l w
def stateParts (k : Kit G) (s : Wires G) := (s.pk, standing k s.pk s.fallen, s.links.length, fun i : ℕ => s.links[i]?, mates s.links, datas s.committees,
  s.committees.map (·.2.1), homes s.committees, s.barred, recsAt s.stored, recsOf s.stored, s.stored, s.fallen, nears k s.links, ())
abbrev stored : Cost.Rep (KeyInfo × (Party G → ℕ)) := Cost.both record (table cnt)
def allRecs : Cost.Rep (List (Stored G)) := fun l w => many (Cost.both seat (Cost.both dig stored)) l.length l w
instance {x : Stored G} {l} [h : Ev E v x (Cost.both seat (Cost.both dig stored)) c m] [h' : Ev E v l allRecs c' m'] :
    Ev E v (x :: l) allRecs (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, u, u'⟩ => e ▸ many.cons u u'
abbrev stateRep (β : ℕ) : Cost.Rep ((Party G → Bytes) × (Bytes → ℕ) × ℕ × (ℕ → Option (Link G)) ×
    (Party G × Bytes → Option (List Bytes × (Party G → Bytes × ℕ) × ℕ)) × (ℕ → Option Bytes) × List Bytes × (Bytes → Option ℕ) × List Bytes ×
    (Bytes × ℕ → Option (KeyInfo × (Party G → ℕ))) × (Bytes × ℕ × Party G → Option (KeyInfo × (Party G → ℕ))) × List (Stored G) × Finset (Party G) ×
    (Party G → List ℕ) × Unit) :=
  Cost.both (table (sized (2 ^ 17))) (Cost.both (table cnt) (Cost.both cnt (Cost.both (table (maybe (wl β))) (Cost.both (table (maybe (mateRep β)))
    (Cost.both (table (maybe (sized β))) (Cost.both asSet (Cost.both (table (maybe (sized β))) (Cost.both asSet (Cost.both (table (maybe stored))
    (Cost.both (table (maybe stored)) (Cost.both allRecs (Cost.both flags (Cost.both (table counters) any)))))))))))))
def held (k : Kit G) (β : ℕ) : Cost.Rep (Wires G) := fun s w => stateRep β (stateParts k s) w
def Aged (j : ℕ) (l : Link G) : Prop := l.n ≤ j + 17 ∧ (l.n = 0 ↔ l.rid = none)
def Grown (k : Kit G) (j : ℕ) (s : Wires G) : Prop := s.links.length ≤ j ∧
  (∀ l ∈ s.links, Aged j l ∧ l.nonce ≠ [] ∧ l.party ∈ seats (origin l)) ∧ s.stored.length ≤ j ∧ Firm k s.fallen
def wires (k : Kit G) (β j : ℕ) : Cost.Rep (Wires G) := fun s w => held k β s w ∧ Grown k j s
theorem Aged.mono (h : Aged j l) (e : j ≤ n) : Aged n l := ⟨h.1.trans (by omega), h.2⟩
theorem Grown.mono {s : Wires G} (h : Grown k j s) (e : j ≤ n) : Grown k n s :=
  ⟨h.1.trans e, fun l m => ⟨(h.2.1 l m).1.mono e, (h.2.1 l m).2⟩, h.2.2.1.trans e, h.2.2.2⟩
theorem wires.mono {s : Wires G} (h : wires k β j s w) (e : j ≤ n) : wires k β n s w := ⟨h.1, h.2.mono e⟩
variable {s : Wires G}
section
variable [h : Ev E v s (held k β) c m]
instance : Ev E v s.pk (table (sized (2 ^ 17))) (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => u.1
instance : Ev E v (standing k s.pk s.fallen) (table cnt) (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ u => u.2.1
instance : Ev E v s.links.length cnt (.comp (placeCode 2) c) (m + 6) := h.place 2 fun _ u => u.2.2.1
instance : Ev E v (fun i : ℕ => s.links[i]?) (table (maybe (wl β))) (.comp (placeCode 3) c) (m + 8) := h.place 3 fun _ u => u.2.2.2.1
instance : Ev E v (mates s.links) (table (maybe (mateRep β))) (.comp (placeCode 4) c) (m + 10) := h.place 4 fun _ u => u.2.2.2.2.1
instance : Ev E v (datas s.committees) (table (maybe (sized β))) (.comp (placeCode 5) c) (m + 12) := h.place 5 fun _ u => u.2.2.2.2.2.1
instance : Ev E v (s.committees.map (·.2.1)) asSet (.comp (placeCode 6) c) (m + 14) := h.place 6 fun _ u => u.2.2.2.2.2.2.1
instance : Ev E v (homes s.committees) (table (maybe (sized β))) (.comp (placeCode 7) c) (m + 16) := h.place 7 fun _ u => u.2.2.2.2.2.2.2.1
instance : Ev E v s.barred asSet (.comp (placeCode 8) c) (m + 18) := h.place 8 fun _ u => u.2.2.2.2.2.2.2.2.1
instance : Ev E v (recsAt s.stored) (table (maybe stored)) (.comp (placeCode 9) c) (m + 20) := h.place 9 fun _ u => u.2.2.2.2.2.2.2.2.2.1
instance : Ev E v (recsOf s.stored) (table (maybe stored)) (.comp (placeCode 10) c) (m + 22) := h.place 10 fun _ u => u.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v s.stored allRecs (.comp (placeCode 11) c) (m + 24) := h.place 11 fun _ u => u.2.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v s.fallen flags (.comp (placeCode 12) c) (m + 26) := h.place 12 fun _ u => u.2.2.2.2.2.2.2.2.2.2.2.2.1
instance : Ev E v (nears k s.links) (table counters) (.comp (placeCode 13) c) (m + 28) := h.place 13 fun _ u => u.2.2.2.2.2.2.2.2.2.2.2.2.2.1
end
theorem evRead {_ : Data X} {f : X → Y} {x : X} {r : Cost.Rep Y} (h : Ev E v f (table r) c m) (h' : Ev E v x (sized b) c' m') :
    Ev E v (f x) r (ap .get c c') (m + m' + 1 + 2 * b + 1) := have : Cost.Source v f := ⟨⟩; inferInstance
instance {i : ℕ} [h : Ev E v s (held k β) c m] [h' : Ev E v i (sized b) c' m'] :
    Ev E v s.links[i]? (maybe (wl β)) (ap .get (.comp (placeCode 3) c) c') (m + 8 + m' + 1 + 2 * b + 1) :=
  evRead (f := fun i : ℕ => s.links[i]?) inferInstance h'
instance (priority := 440) [h : Var v s (wires k β j) c m] : Ev E v s (held k β) c m := (h.out E).as fun _ u => u.1
theorem evState (h : Ev E v (stateParts k s) (stateRep β) c m) : Ev E v s (held k β) c m := h.as fun _ => id
theorem evPut {_ : Data X} [Inj X] {f g : X → Y} {x : X} {y : Y} {r : Cost.Rep Y} (h : Ev E v f (table r) c m) (h' : Ev E v x (sized b) c' m')
    (h'' : Ev E v y r c'' m'') (e : ∀ z, g z = if z = x then y else f z) :
    Ev E v g (table r) (ap .put c (.pair c' c'')) (m + (m' + m'' + 1) + 1 + 2 * b + 1) := by
  have : g = Function.update f x y := funext fun z => by rw [e, Function.update_apply]
  rw [this]; infer_instance

theorem mates_set : ∀ {L : List (Link G)} {i : ℕ}, L[i]?.map core = some (core l) → mates (L.set i l) = mates L
  | [], _, e => by simp at e
  | x :: L, 0, e => by
    have e : core x = core l := by simpa using e
    funext z; simp only [mates, List.set_cons_zero, List.find?_cons]
    rw [show l.party = x.party from (congrArg (·.1) e).symm, show l.nonce = x.nonce from (congrArg (·.2.1) e).symm]
    split <;> simp [e]
  | x :: L, i + 1, e => by
    funext z; have := congrFun (mates_set (L := L) (i := i) (by simpa using e)) z
    simp only [mates, List.set_cons_succ, List.find?_cons] at this ⊢
    split; exacts [rfl, this]
theorem mates_push (L : List (Link G)) (z) : mates (L ++ [l]) z =
    if z = (l.party, l.nonce) then some ((mates L (l.party, l.nonce)).getD (core l).2.2.1) else mates L z := by
  simp only [mates, List.find?_append, List.find?_cons, List.find?_nil]
  split_ifs with q
  · subst q; cases List.find? _ L <;> simp
  · rw [decide_eq_false fun g => q (Prod.ext g.1.symm g.2)]; simp
theorem homes_set {Y : Type} (f : Party G × Task G → Y) {L : List (Link G)} {i : ℕ} (e : L[i]?.map core = some (core l)) :
    (L.set i l).map (fun l => f (l.party, origin l)) = L.map fun l => f (l.party, origin l) :=
  let ⟨_, g, u⟩ := Option.map_eq_some_iff.1 e; Adaptive.Code.map_set_same _ g (congrArg (fun y => f (y.1, y.2.2.2)) u).symm
theorem nears_set {L : List (Link G)} {i : ℕ} (e : L[i]?.map core = some (core l)) : nears k (L.set i l) = nears k L :=
  funext fun h => Adaptive.Code.numbers_map origin (homes_set (·.2) e) (Near k h)
theorem pot_set {φ : Dues G} {i : ℕ} (e : s.links[i]?.map core = some (core l)) : φ.pot { s with links := s.links.set i l } ≤ φ.pot s + 0 :=
  (congrArg (φ.base s.fallen + ·.sum) (homes_set (fun y => φ.each s.fallen y.1 y.2) e)).le
theorem pot_push {φ : Dues G} (e : (seats (origin l)).length ≤ 256) : φ.pot { s with links := s.links ++ [l] } ≤ φ.pot s + φ.ahead := by
  have := φ.le s.fallen l.party _ e
  simp only [Dues.pot, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; omega
def such (r : Cost.Rep X) (P : X → Prop) : Cost.Rep X := fun x w => r x w ∧ P x
theorem evSuch {r : Cost.Rep X} {P : X → Prop} {x : X} (e : P x) (h : Ev E v x r c m) : Ev E v x (such r P) c m := h.as fun _ u => ⟨u, e⟩
variable (k)
theorem set_makes : Makes k 500 (fun β => such (Cost.both (held k β) (Cost.both (sized (α := ℕ) β) (wl (G := G) β))) fun x => x.1.links[x.2.1]?.map core = some (core x.2.2))
    (fun x => { x.1 with links := x.1.links.set x.2.1 x.2.2 }) (fun β _ => held k β) ⟨500, 2, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    have lt : x.2.1 < x.1.links.length := by by_contra g; simpa [List.getElem?_eq_none (not_lt.1 g)] using h.2
    have := evPut (E := E) (v := w) (f := fun i : ℕ => x.1.links[i]?) (g := fun k : ℕ => (x.1.links.set x.2.1 x.2.2)[k]?) (x := x.2.1)
      (y := some x.2.2) inferInstance Ev.wantCode Ev.want fun z => by
        rw [List.getElem?_set]; by_cases q : z = x.2.1
        · simp [q, lt]
        · simp [q, Ne.symm q]
    apply Ev.le
    · apply evState; simp only [stateParts, List.length_set, mates_set h.2, nears_set h.2]; exact Ev.want
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem push_makes : Makes k (2 ^ 12) (fun β => such (Cost.both (held k β) (wl (G := G) β)) fun x => x.1.links.length < 2 ^ 299)
    (fun x => { x.1 with links := x.1.links ++ [x.2] }) (fun β _ => held k β) ⟨2 ^ 19, 0, 0, 514, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h.1⟩
    have := evPut (E := E) (v := w) (f := fun i : ℕ => x.1.links[i]?) (g := fun k : ℕ => (x.1.links ++ [x.2])[k]?) (x := x.1.links.length)
      (y := some x.2) inferInstance Ev.wantCode Ev.want fun z => by
        rcases lt_trichotomy z x.1.links.length with q | q | q
        · simp [List.getElem?_append_left q, q.ne]
        · simp [q]
        · rw [if_neg q.ne', List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none q.le]
    have A : Ev E w (core x.2).2.2.1 (mateRep β) _ _ := Ev.want (e := (x.2.parts, x.2.sent, x.2.first))
    have B := evRead (E := E) (v := w) (f := mates x.1.links) (x := (x.2.party, x.2.nonce)) inferInstance Ev.wantCode
    have := evPut (E := E) (v := w) (f := mates x.1.links) inferInstance Ev.wantCode Ev.want (g := mates (x.1.links ++ [x.2])) (x := (x.2.party, x.2.nonce))
      (y := some ((mates x.1.links (x.2.party, x.2.nonce)).getD (core x.2).2.2.1)) fun z => by rw [mates_push]; congr
    have : Ev E w (x.1.links ++ [x.2]).length cnt _ _ := (Ev.wantCode (e := x.1.links.length + 1)).as fun _ u =>
      ⟨by simpa using u.1, u.1 ▸ size_le_of_lt (by have := h.2; omega)⟩
    have N : Ev E w (nears k x.1.links) (table counters) _ _ := inferInstance
    have : Ev E w (nears k (x.1.links ++ [x.2])) (table counters) _ _ := Ev.walk (fun d => table counters fun g =>
      if ∃ j ∈ d, k.host j = g then x.1.links.length :: nears k x.1.links g else nears k x.1.links g) (l := seats (origin x.2)) inferInstance N
      (fun _ p => by simpa using p) (fun d j _ _ u t q p => have : Has _ j u := ⟨q⟩
        (evPut (x := k.host j) (Ev.soFar p) Ev.wantCode (((Ev.want (e := x.1.links.length) (r := cnt)).two (evRead (x := k.host j) N.inRound.inRound Ev.wantCode)).as
          (e' := x.1.links.length :: nears k x.1.links (k.host j)) fun _ ⟨_, _, e, p, q⟩ => e ▸ many.cons p q) fun z => by
            by_cases e : z = k.host j <;> simp [e, eq_comm, or_and_right, exists_or]).as fun _ => id)
      fun _ p g => by have := p g; simp only [nears, Adaptive.Code.numbers_push, Near] at *; convert this
    apply Ev.le
    · apply evState; simp only [stateParts]; exact Ev.want
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem roster_makes : Makes k 1000 (fun β => Cost.both (held k β) (Cost.both (sized (α := ℕ) β) (Cost.both (sized (α := Bytes) β) dig)))
    (fun x => { x.1 with committees := x.2 :: x.1.committees }) (fun β _ => held k β) ⟨2 ^ 13, 4, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have := evPut (E := E) (v := w) (f := datas x.1.committees) (g := datas (x.2 :: x.1.committees)) (x := x.2.1) (y := some x.2.2.1)
      inferInstance Ev.wantCode Ev.want fun z => by
        rw [datas, show x.2 = (x.2.1, x.2.2) from rfl, List.lookup_cons]; by_cases q : z = x.2.1 <;> simp [datas, q, beq_false_of_ne]
    have := evPut (E := E) (v := w) (f := homes x.1.committees) (g := homes (x.2 :: x.1.committees)) (x := x.2.2.2) (y := some x.2.1)
      inferInstance Ev.wantCode Ev.want fun z => by by_cases q : z = x.2.2.2 <;> simp [homes, q, eq_comm]
    apply Ev.le
    · apply evState; simp only [stateParts, List.map_cons]; exact Ev.want
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem bar_makes : Makes k 1000 (fun β => Cost.both (held k β) (many (sized (α := Bytes) β) 2))
    (fun x => { x.1 with barred := x.2 ++ x.1.barred }) (fun β _ => held k β) ⟨2 ^ 13, 4, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply Ev.le
    · apply evState; simp only [stateParts]; exact Ev.want
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance {x : KeyInfo} [h : Ev E v x record c m] : Ev E v x.committee (sized (2 ^ 16)) (.comp (placeCode 2) c) (m + 6) :=
  h.place 2 fun _ u => u.1.1 ▸ ⟨rfl, (le_pair (le_pair (le_pair (u.1.1 ▸ u.1.2)).2).2).1⟩
theorem rec_makes : Makes k 1000 (fun β => Cost.both (held k β) (Cost.both (seat (G := G)) (Cost.both dig (stored (G := G)))))
    (fun x => { x.1 with stored := x.2 :: x.1.stored }) (fun β _ => held k β) ⟨2 ^ 19, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π _ x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    have := evPut (E := E) (v := w) (f := recsAt x.1.stored) (g := recsAt (x.2 :: x.1.stored)) (x := (x.2.2.1, x.2.2.2.1.committee)) (y := some x.2.2.2)
      inferInstance Ev.wantCode Ev.want fun z => by
        simp only [recsAt, List.find?_cons]; split_ifs with q
        · simp [q]
        · rw [decide_eq_false fun g => q (Prod.ext g.1.symm g.2.symm)]
    have := evPut (E := E) (v := w) (f := recsOf x.1.stored) (g := recsOf (x.2 :: x.1.stored)) (x := (x.2.2.1, x.2.2.2.1.committee, x.2.1))
      (y := some x.2.2.2) inferInstance Ev.wantCode Ev.want fun z => by
        simp only [recsOf, List.find?_cons]; split_ifs with q
        · simp [q]
        · rw [decide_eq_false fun g => q (Prod.ext g.1.symm (Prod.ext g.2.1.symm g.2.2.symm))]
    apply Ev.le
    · apply evState; simp only [stateParts]; exact Ev.want
    · exact paid₀ E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Wire
