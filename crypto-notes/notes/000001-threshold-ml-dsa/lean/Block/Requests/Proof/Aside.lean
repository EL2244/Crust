import Block.Requests.Proof.Pace
/-! # Steps outside the requests -/
noncomputable section
namespace Block.Requests
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Block.Many
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {nm : Names} {i k : ℕ} {m₀ m : Machine}

def Calm : PCall → Prop
  | .inl (.inr (.name ..)) | .inl (.inr (.coin _)) => False
  | .inr (.send a _) => a.1.attempt = none
  | _ => True
def Batch (nm : Names) (i sid : ℕ) (t : Task) (old : ℕ) (h : Holding τ) : Prop :=
  ((∃ N, nm sid = some (t, N)) ∧ i ∈ t.S) ∧ ∃ S k, t = .batch old h S k
structure Known (nm : Names) (i : ℕ) (m : Machine) : Prop where
  loaded : ∀ sid b, m.loaded sid = some b → Batch nm i sid b.task b.old b.hold
  batch : ∀ k sid t old h L, m.runs k = some (.batch sid t old h L) → Batch nm i sid t old h
def Offline (ρ : Option Run) : Prop := ∀ sid a msg c L, ρ ≠ some (.online sid a msg c L)
structure Kept (nm : Names) (i k : ℕ) (m₀ m : Machine) : Prop where
  known : Known nm i m
  spent : m.spent = m₀.spent
  runs : ∀ k', k' ≠ k → m.runs k' = m₀.runs k'
  off : Offline (m.runs k)
abbrev Solo (nm : Names) (i k : ℕ) (m₀ : Machine) (p : Machine.Result) : Prop :=
  Twin Calm (Told nm i) (fun r r' : Res => r = r' ∧ Kept nm i k m₀ r.2 ∧ ∀ y ∈ r.1.2, (note y).isSome) p p
theorem Kept.set (K : Kept nm i k m₀ m) (ρ : Option Run) (o : Offline ρ) (b : ∀ sid t old h L, ρ = some (.batch sid t old h L) → Batch nm i sid t old h) :
    Kept nm i k m₀ (m.set k ρ) := by
  refine ⟨⟨K.known.1, fun k' _ _ _ _ _ e => ?_⟩, K.spent, fun k' e => (set_other _ _ e).trans (K.runs k' e), (set_self ρ).symm ▸ o⟩
  by_cases c : k' = k
  · subst c; exact b _ _ _ _ _ ((set_self ρ).symm.trans e)
  · exact K.known.2 k' _ _ _ _ _ ((set_other _ _ c).symm.trans e)
theorem Kept.clear (K : Kept nm i k m₀ m) : Kept nm i k m₀ (m.set k none) := K.set none nofun nofun
theorem Kept.store (K : Kept nm i k m₀ m) (sid x) : Kept nm i k m₀ (m.store k sid x) := ⟨⟨K.clear.1.1, K.clear.1.2⟩, K.clear.2, K.clear.3, K.clear.4⟩
namespace Solo
variable {p : Machine.Result}
theorem quiet (K : Kept nm i k m₀ m) : Solo nm i k m₀ m.quiet := .ret ⟨rfl, K, nofun⟩
theorem act {y} (l : Calm (.inr y)) {f : y.Ans → Machine.Result} (h : ∀ r, Solo nm i k m₀ (f r)) : Solo nm i k m₀ (act y >>= f) := by
  refine .ask _ l fun r _ => ?_; exact h r
theorem ora {z} {f : z.Answer → Machine.Result} (h : ∀ r, Solo nm i k m₀ (f r)) : Solo nm i k m₀ (ora z >>= f) := by
  refine .ask _ trivial fun r _ => ?_; exact h r
theorem ite {c : Prop} [Decidable c] {q} (d : Solo nm i k m₀ p) (d' : Solo nm i k m₀ q) : Solo nm i k m₀ (if c then p else q) := by
  split_ifs; exacts [d, d']
theorem release {a} (K : Kept nm i k m₀ m) (d : Solo nm i k m₀ p) : Solo nm i k m₀ (m.given (Block.act (.release a)) p) :=
  act (y := .release a) trivial fun _ => ite d (quiet K)
theorem passes {a} (K : Kept nm i k m₀ m) (d : Solo nm i k m₀ p) : Solo nm i k m₀ (m.given (Block.act (.passes a)) p) :=
  act (y := .passes a) trivial fun _ => ite d (quiet K)
theorem plain {γ : Type} {q : Party γ} (c : q.Calls Tw.isOra 0) {f : γ → Machine.Result} (h : ∀ c, Solo nm i k m₀ (f c)) : Solo nm i k m₀ (q >>= f) :=
  Twin.plain c (fun x e => by rcases x with (_ | _) | _ <;> trivial) h
theorem fetch {sid t new} (K : Kept nm i k m₀ m) {f : Option Machine → Machine.Result} (no : Solo nm i k m₀ (f none))
    (yes : ∀ a, (∃ N, nm sid = some (t, N)) ∧ (new = false → i ∈ t.S) → Kept nm i k m₀ a → Solo nm i k m₀ (f (some a))) : Solo nm i k m₀ (m.fetch sid t new >>= f) :=
  .ask _ trivial fun r h => by cases r; exacts [no, yes _ (h rfl) ⟨⟨K.1.1, K.1.2⟩, K.2, K.3, K.4⟩]
end Solo
section
variable (K : Kept nm i k m₀ m)
include K
theorem solo_keying {sid t L} : Solo nm i k m₀ (m.keying i k sid t L) := by
  have next := K.set (Run.keying sid t L) nofun nofun
  unfold Machine.keying; dsimp only
  split
  · exact .act (by exact rfl) fun _ => .quiet next
  · exact .act (by exact rfl) fun _ => .quiet next
  · exact .act (by exact trivial) fun _ => .quiet next
  · exact .release K (.quiet next)
  · exact .passes K (.ora fun _ => .ora fun _ => .act (by exact rfl) fun _ => .ret ⟨rfl, next, nofun⟩)
  · exact .ora fun _ => .ora fun _ => .act (by exact trivial) fun _ => .quiet next
  · split
    · exact .passes K (.ora fun _ => .ite (.ret ⟨rfl, K.store _ _, by simp [note]⟩) (.quiet K))
    · exact .passes K (.quiet K.clear)
  · exact .quiet K
theorem solo_join {sid t h l L} : Solo nm i k m₀ (m.join k sid t h l L) := by
  unfold Machine.join
  split
  · exact .passes K (.fetch K (.quiet K) fun _ _ c => .ora fun _ => .ret ⟨rfl, c.set _ nofun nofun, nofun⟩)
  · exact .passes K (.ora fun _ => .ite (.ret ⟨rfl, K.store _ _, by simp [note]⟩) (.quiet K))
  · exact .quiet K
theorem solo_batch {sid t old h L} (f : Batch nm i sid t old h) : Solo nm i k m₀ (m.batch i k sid t old h L) := by
  have next := K.set (Run.batch sid t old h L) nofun fun _ _ _ _ _ e => by cases e; exact f
  unfold Machine.batch; dsimp only
  split
  · exact .ora fun _ => .act (by exact rfl) fun _ => .quiet next
  · exact .act (by exact trivial) fun _ => .quiet next
  · exact .release K (.quiet next)
  · refine .passes K (.quiet ⟨⟨fun s b e => ?_, K.clear.1.2⟩, K.clear.2, K.clear.3, K.clear.4⟩)
    by_cases c : s = sid
    · subst c; simp only [update_self] at e; cases e; exact f
    · exact K.1.1 s b ((update_of_ne c ..).symm.trans e)
  · exact .quiet K
theorem solo_gather {key msg pub W Z} : Solo nm i k m₀ (m.gather k key msg pub W Z) := by
  unfold Machine.gather
  refine .ora fun _ => .plain (calls_digest ..) fun _ => .plain (calls_pick (a := 0) (fun _ => Tw.calls_ora _) _ _ _) fun r => ?_
  split
  · exact .plain (Prog.Calls.bind_le (Prog.Calls.accepts (k := 0) (fun _ => Tw.calls_ora _) _ _ _ _) (fun _ => .pure _ 0) le_rfl) fun σ =>
      .ret ⟨rfl, K.clear, by cases σ <;> simp [note]⟩
  · exact .quiet K
theorem solo_step (x) (h : ∀ r, x ≠ .inl (.sign r)) : Solo nm i k m₀ (m.step i k x) := by
  cases x with
  | inl c =>
    simp only [Machine.step]; unfold Machine.start
    split
    · exact .fetch K (.quiet K) fun _ _ c => solo_keying c
    · exact .quiet (K.set _ nofun nofun)
    · exact .ite (.fetch K (.quiet K) fun _ _ c => solo_keying c) (.quiet K)
    · exact .ite (.ask _ trivial fun _ _ => .ret ⟨rfl, K, by simp [note]⟩) (.quiet K)
    · rename_i old _ _; cases m.stored old; exacts [.quiet K, .fetch K (.quiet K) fun _ g c => solo_batch c ⟨⟨g.1, g.2 rfl⟩, _, _, rfl⟩]
    · exact (h _ rfl).elim
    · exact .quiet (K.set _ nofun nofun)
    · exact .quiet K
  | inr y =>
    simp only [Machine.step]
    split
    · exact solo_keying K
    · exact solo_join K
    · rename_i v; exact solo_batch K (K.1.2 _ _ _ _ _ _ v)
    · rename_i v; exact (K.off _ _ _ _ _ v).elim
    · exact solo_gather K
    · exact .quiet K
end
end Block.Requests
