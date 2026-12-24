import Block.Statement.ManyKeys
import MoulinUnaided.Proof.Many.Sim
import MoulinUnaided.Proof.Pick
/-! # A step of a party reads and writes one session -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

abbrev PCall := (Oracle ⊕ Ask) ⊕ Act rounds Val F
abbrev PAns : PCall → Type := Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds)
abbrev Names := ℕ → Option (Task × Named)
/-- What a machine holds of the session `o`. -/
def part (m : Machine) (o : ℕ) := (m.got o, m.stored o, m.loaded o, fun a : Slot => (o, a) ∈ m.spent)
def runSession : Run → Option ℕ
  | .keying sid .. | .joining sid .. | .batch sid .. | .online sid .. => sid
  | .gathering .. => none
/-- The call stays in the session `s`. -/
def Local (s : Option ℕ) (G : Task → Prop) : PCall → Prop
  | .inl (.inl _) | .inr (.follow _) => True
  | .inl (.inr (.fetch sid t _)) => s = some sid ∧ G t
  | .inl (.inr (.join sid)) => s = some (home sid)
  | .inl (.inr (.name ..)) | .inl (.inr (.coin _)) => False
  | .inr (.send a _) | .inr (.commit a _) | .inr (.release a) | .inr (.passes a) => s = some a.1.sid
/-- A fetch succeeds for the named task alone. -/
def Told (nm : Names) (i : ℕ) : (c : PCall) → PAns c → Prop
  | .inl (.inr (.fetch sid t new)), r => r.isSome → (∃ N, nm sid = some (t, N)) ∧ (new = false → i ∈ t.S)
  | _, _ => True
def Fed (nm : Names) (i sid : ℕ) (t : Task) (old : ℕ) : Prop := (∃ N, nm sid = some (t, N)) ∧ t.old = some old ∧ i ∈ t.S
structure Facts (nm : Names) (i : ℕ) (m : Machine) : Prop where
  loaded : ∀ sid l, m.loaded sid = some l → Fed nm i sid l.task l.old
  batch : ∀ n sid t old h L, m.runs n = some (.batch sid t old h L) → Fed nm i sid t old
def Edit (s : Option ℕ) (n : ℕ) (m₀ m : Machine) : Prop :=
  (∀ o, s ≠ some o → part m o = part m₀ o) ∧ ∀ n', n' ≠ n → m.runs n' = m₀.runs n'
/-- Two machines that have moved in step in the session `s` and the run `n`. -/
structure Both (nm : Names) (i : ℕ) (s : Option ℕ) (n : ℕ) (m₀ m₀' m m' : Machine) : Prop where
  left : Edit s n m₀ m
  right : Edit s n m₀' m'
  here : ∀ o, s = some o → part m' o = part m o
  run : m'.runs n = m.runs n
  facts : Facts nm i m
  within : ∀ ρ, m.runs n = some ρ → runSession ρ = s
variable {nm : Names} {i n : ℕ} {s : Option ℕ} {G : Task → Prop} {m₀ m₀' m m' : Machine} {sid : ℕ} {V : Prop}
theorem part_ext {o} (h₁ : m'.got o = m.got o) (h₂ : m'.stored o = m.stored o) (h₃ : m'.loaded o = m.loaded o)
    (h₄ : ∀ a, (o, a) ∈ m'.spent ↔ (o, a) ∈ m.spent) : part m' o = part m o := by
  simp only [part, h₁, h₂, h₃, h₄]
theorem part_got {o} (h : part m' o = part m o) : m'.got o = m.got o := congrArg (·.1) h
theorem part_stored {o} (h : part m' o = part m o) : m'.stored o = m.stored o := congrArg (·.2.1) h
theorem part_loaded {o} (h : part m' o = part m o) : m'.loaded o = m.loaded o := congrArg (·.2.2.1) h
theorem part_spent {o} (h : part m' o = part m o) (a) : (o, a) ∈ m'.spent ↔ (o, a) ∈ m.spent := (congrFun (congrArg (·.2.2.2) h) a).to_iff
theorem part_sh {o} (h : part m' o = part m o) : m'.sh o = m.sh o := by simp only [Machine.sh, part_got h, part_stored h]
theorem part_sq {o} (h : part m' o = part m o) : m'.sq o = m.sq o := by simp only [Machine.sq, part_got h, part_stored h]
theorem Edit.refl : Edit s n m m := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
namespace Both
variable (b : Both nm i s n m₀ m₀' m m')
include b
theorem old {o} (h : part m₀' o = part m₀ o) : part m' o = part m o := by
  by_cases e : s = some o
  exacts [b.here o e, (b.right.1 o e).trans (h.trans (b.left.1 o e).symm)]
theorem set (r : Option Run) (hs : ∀ ρ, r = some ρ → runSession ρ = s)
    (hb : ∀ sid t old h L, r = some (.batch sid t old h L) → Fed nm i sid t old) : Both nm i s n m₀ m₀' (m.set n r) (m'.set n r) := by
  refine ⟨⟨b.left.1, fun n' e => (update_of_ne e ..).trans (b.left.2 n' e)⟩, ⟨b.right.1, fun n' e => (update_of_ne e ..).trans (b.right.2 n' e)⟩,
    b.here, by simp only [Machine.set, update_self], ⟨b.facts.1, fun n' sid t old h L e => ?_⟩,
    fun ρ e => hs ρ (by simpa only [Machine.set, update_self] using e)⟩
  by_cases e' : n' = n
  · subst e'; exact hb _ _ _ _ _ (by simpa only [Machine.set, update_self] using e)
  · exact b.facts.2 n' _ _ _ _ _ ((update_of_ne e' ..).symm.trans e)
theorem clear : Both nm i s n m₀ m₀' (m.set n none) (m'.set n none) := b.set none nofun nofun
end Both
/-- A change of the data of the session itself. -/
theorem Both.change (b : Both nm i (some sid) n m₀ m₀' m m') {a a' : Machine} (l : ∀ o, o ≠ sid → part a o = part m o)
    (l' : ∀ o, o ≠ sid → part a' o = part m' o) (e : part a' sid = part a sid) (r : a.runs = m.runs) (r' : a'.runs = m'.runs)
    (f : ∀ x, a.loaded sid = some x → Fed nm i sid x.task x.old) : Both nm i (some sid) n m₀ m₀' a a' := by
  have ne {o} (h : some sid ≠ some o) : o ≠ sid := fun e => h (e ▸ rfl)
  refine ⟨⟨fun o h => (l o (ne h)).trans (b.left.1 o h), r ▸ b.left.2⟩, ⟨fun o h => (l' o (ne h)).trans (b.right.1 o h), r' ▸ b.right.2⟩,
    fun o h => by cases h; exact e, by rw [r, r']; exact b.run, ⟨fun o x h => ?_, r ▸ b.facts.2⟩, r ▸ b.within⟩
  by_cases e' : o = sid
  · subst e'; exact f x h
  · exact b.facts.1 o x ((part_loaded (l o e')).symm.trans h)
section
variable (b : Both nm i (some sid) n m₀ m₀' m m')
include b
theorem Both.store (x) : Both nm i (some sid) n m₀ m₀' (m.store n sid x) (m'.store n sid x) := by
  have e := b.here sid rfl
  refine b.clear.change (fun o h => part_ext rfl (update_of_ne h ..) rfl fun _ => .rfl) (fun o h => part_ext rfl (update_of_ne h ..) rfl fun _ => .rfl)
    (part_ext (part_got e :) (by simp only [Machine.store, update_self]) (part_loaded e :) (part_spent e :)) rfl rfl (b.facts.1 sid)
theorem Both.load (x : Loaded) (f : Fed nm i sid x.task x.old) : Both nm i (some sid) n m₀ m₀'
    { m.set n none with loaded := update m.loaded sid (some x) } { m'.set n none with loaded := update m'.loaded sid (some x) } := by
  have e := b.here sid rfl
  refine b.clear.change (fun o h => part_ext rfl rfl (update_of_ne h ..) fun _ => .rfl) (fun o h => part_ext rfl rfl (update_of_ne h ..) fun _ => .rfl)
    (part_ext (part_got e :) (part_stored e :) (by simp only [update_self]) (part_spent e :)) rfl rfl fun y h => ?_
  cases (update_self sid (some x) m.loaded).symm.trans h; exact f
theorem Both.spend (a) : Both nm i (some sid) n m₀ m₀' { m with spent := insert (sid, a) m.spent } { m' with spent := insert (sid, a) m'.spent } := by
  have e := b.here sid rfl
  refine b.change (fun o h => part_ext rfl rfl rfl fun _ => by simp [h]) (fun o h => part_ext rfl rfl rfl fun _ => by simp [h])
    (part_ext (part_got e :) (part_stored e :) (part_loaded e :) fun c => or_congr_right (part_spent e c)) rfl rfl (b.facts.1 sid)
theorem Both.take (new f) : Both nm i (some sid) n m₀ m₀' { m with got := update m.got sid (update (m.got sid) new f) }
    { m' with got := update m'.got sid (update (m'.got sid) new f) } := by
  have e := b.here sid rfl
  refine b.change (fun o h => part_ext (update_of_ne h ..) rfl rfl fun _ => .rfl) (fun o h => part_ext (update_of_ne h ..) rfl rfl fun _ => .rfl)
    (part_ext ?_ (part_stored e :) (part_loaded e :) (part_spent e :)) rfl rfl (b.facts.1 sid)
  simp only [update_self, part_got e]
end
end Block.Many
