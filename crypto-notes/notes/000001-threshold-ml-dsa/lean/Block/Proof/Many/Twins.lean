import Block.Proof.Many.Local
/-! # The programs of two machines that agree on a session are twins -/
noncomputable section
namespace Block.Many
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {nm : Names} {i n : ℕ} {s : Option ℕ} {G : Task → Prop} {m₀ m₀' m m' : Machine} {sid : ℕ} {V : Prop}

abbrev Res := (Option (ℕ × LateSeed × (Fin 21 → Fq)) × List (Note τ)) × Machine
/-- The same output, machines that moved in step, and `V` if a release is noted. -/
def Ends (nm : Names) (i : ℕ) (s : Option ℕ) (n : ℕ) (m₀ m₀' : Machine) (V : Prop) (r r' : Res) : Prop :=
  r.1 = r'.1 ∧ Both nm i s n m₀ m₀' r.2 r'.2 ∧ ∀ y ∈ r.1.2, (∀ z, y = .release z → V) ∧ ∀ k, y = .key k → s ≠ none
abbrev Tw (nm : Names) (i : ℕ) (s : Option ℕ) (G : Task → Prop) (n : ℕ) (m₀ m₀' : Machine) (V : Prop) : Machine.Result → Machine.Result → Prop :=
  Twin (Local s G) (Told nm i) (Ends nm i s n m₀ m₀' V)
namespace Tw
variable {p p' : Machine.Result}
theorem quiet (b : Both nm i s n m₀ m₀' m m') : Tw nm i s G n m₀ m₀' V m.quiet m'.quiet := .ret ⟨rfl, b, nofun⟩
theorem act {y} (l : Local s G (.inr y)) {k k' : y.Ans → Machine.Result} (h : ∀ r, Tw nm i s G n m₀ m₀' V (k r) (k' r)) :
    Tw nm i s G n m₀ m₀' V (act y >>= k) (act y >>= k') := .ask _ l fun r _ => h r
theorem ora {z} {k k' : z.Answer → Machine.Result} (h : ∀ r, Tw nm i s G n m₀ m₀' V (k r) (k' r)) :
    Tw nm i s G n m₀ m₀' V (ora z >>= k) (ora z >>= k') := .ask _ trivial fun r _ => h r
theorem ite {c : Prop} [Decidable c] {q q'} (d : c → Tw nm i s G n m₀ m₀' V p p') (d' : Tw nm i s G n m₀ m₀' V q q') :
    Tw nm i s G n m₀ m₀' V (if c then p else q) (if c then p' else q') := by split_ifs with h; exacts [d h, d']
theorem release {a} (l : s = some a.1.sid) (b : Both nm i s n m₀ m₀' m m') (d : Tw nm i s G n m₀ m₀' V p p') :
    Tw nm i s G n m₀ m₀' V (m.given (Block.act (.release a)) p) (m'.given (Block.act (.release a)) p') :=
  act (y := .release a) l fun _ => ite (fun _ => d) (quiet b)
theorem passes {a} (l : s = some a.1.sid) (b : Both nm i s n m₀ m₀' m m') (d : Tw nm i s G n m₀ m₀' V p p') :
    Tw nm i s G n m₀ m₀' V (m.given (Block.act (.passes a)) p) (m'.given (Block.act (.passes a)) p') :=
  act (y := .passes a) l fun _ => ite (fun _ => d) (quiet b)
def isOra : PCall → Bool | .inl (.inl _) => false | _ => true
theorem plain {γ : Type} {q : Party γ} (c : q.Calls isOra 0) {k k' : γ → Machine.Result} (h : ∀ c, Tw nm i s G n m₀ m₀' V (k c) (k' c)) :
    Tw nm i s G n m₀ m₀' V (q >>= k) (q >>= k') :=
  Twin.plain c (fun x e => by rcases x with (_ | _) | _ <;> trivial) h
theorem calls_ora (z) : (Block.ora z).Calls isOra 0 := ⟨le_rfl, fun _ => trivial⟩
theorem fetch {t new} (g : G t) (b : Both nm i (some sid) n m₀ m₀' m m') {k k' : Option Machine → Machine.Result}
    (no : Tw nm i (some sid) G n m₀ m₀' V (k none) (k' none))
    (yes : ∀ a a', (∃ N, nm sid = some (t, N)) ∧ (new = false → i ∈ t.S) → Both nm i (some sid) n m₀ m₀' a a' →
      Tw nm i (some sid) G n m₀ m₀' V (k (some a)) (k' (some a'))) :
    Tw nm i (some sid) G n m₀ m₀' V (m.fetch sid t new >>= k) (m'.fetch sid t new >>= k') :=
  .ask _ ⟨rfl, g⟩ fun r h => by cases r; exacts [no, yes _ _ (h rfl) (b.take _ _)]
end Tw

section
variable (b : Both nm i (some sid) n m₀ m₀' m m')
include b
theorem tw_keying {t L} (h : L = [] → t.weight Fp i • m'.sh (t.old.getD 0) = t.weight Fp i • m.sh (t.old.getD 0)) :
    Tw nm i (some sid) G n m₀ m₀' V (m.keying i n sid t L) (m'.keying i n sid t L) := by
  have next := b.set (Run.keying sid t L) (fun _ e => by cases e; rfl) nofun
  unfold Machine.keying; dsimp only; rw [part_got (b.here sid rfl)]
  split
  · rw [h rfl]; exact .act (by exact rfl) fun _ => .quiet next
  · exact .act (by exact rfl) fun _ => .quiet next
  · exact .act (by exact rfl) fun _ => .quiet next
  · exact .release rfl b (.quiet next)
  · exact .passes rfl b (.ora fun _ => .ora fun _ => .act (by exact rfl) fun _ => .ret ⟨rfl, next, nofun⟩)
  · exact .ora fun _ => .ora fun _ => .act (by exact rfl) fun _ => .quiet next
  · split
    · exact .passes rfl b (.ora fun _ => .ite (fun _ => .ret ⟨rfl, b.store _, by simp⟩) (.quiet b))
    · exact .passes rfl b (.quiet b.clear)
  · exact .quiet b
/-- What follows the first check for a new party. -/
theorem tw_listing {t h sd} (g : G t) : Tw nm i (some sid) G n m₀ m₀' V
    (do let some m ← m.fetch sid t true | m.quiet
        pure ((some (sid, sd, listing (← ora (.weights (label sid) sd)) (m.got sid true).dealt.2), []), m.set n (Run.joining sid t h true)))
    (do let some m ← m'.fetch sid t true | m'.quiet
        pure ((some (sid, sd, listing (← ora (.weights (label sid) sd)) (m.got sid true).dealt.2), []), m.set n (Run.joining sid t h true))) :=
  .fetch g b (.quiet b) fun _ _ _ c => .ora fun _ => by
    rw [part_got (c.here sid rfl)]; exact .ret ⟨rfl, c.set _ (fun _ e => by cases e; rfl) nofun, nofun⟩
theorem tw_join {t h L} : Tw nm i (some sid) G n m₀ m₀' V (m.join n sid t h true L) (m'.join n sid t h true L) := by
  unfold Machine.join
  split
  · contradiction
  · exact .passes rfl b (.ora fun _ => .ite (fun _ => .ret ⟨rfl, b.store _, by simp⟩) (.quiet b))
  · exact .quiet b
theorem tw_batch {t old h L} (f : Fed nm i sid t old) (e : L = [] → m'.sh old = m.sh old) :
    Tw nm i (some sid) G n m₀ m₀' V (m.batch i n sid t old h L) (m'.batch i n sid t old h L) := by
  have next := b.set (Run.batch sid t old h L) (fun _ e => by cases e; rfl) fun _ _ _ _ _ e => by cases e; exact f
  unfold Machine.batch; dsimp only; rw [part_got (b.here sid rfl)]
  split
  · rw [e rfl]; exact .ora fun _ => .act (by exact rfl) fun _ => .quiet next
  · exact .act (by exact rfl) fun _ => .quiet next
  · exact .release rfl b (.quiet next)
  · exact .passes rfl b (.quiet (b.load _ f))
  · exact .quiet b
theorem tw_online {a msg c L} (e : ∀ t old, Fed nm i sid t old → part m₀' old = part m₀ old) (v : L = [] → V) :
    Tw nm i (some sid) G n m₀ m₀' V (m.online i n sid a msg c L) (m'.online i n sid a msg c L) := by
  have next (c) := b.set (Run.online sid a msg c L) (fun _ e => by cases e; rfl) nofun
  unfold Machine.online; rw [part_loaded (b.here sid rfl), part_got (b.here sid rfl)]
  cases hl : m.loaded sid with
  | none => exact .quiet b
  | some x =>
    refine .ora fun _ => ?_
    dsimp only
    split
    · exact .act (by exact trivial) fun _ => .act (by exact rfl) fun _ => .ret ⟨rfl, next _, by simp [v rfl]⟩
    · refine .plain (Prog.Calls.digest (k := 0) (fun _ => Tw.calls_ora _) _ _) fun _ => .plain
        (Prog.Calls.bind_le (calls_pick (a := 0) (fun _ => Tw.calls_ora _) _ _ _) (fun _ => .pure _ 0) le_rfl) fun r => ?_
      split
      · exact .act (by exact rfl) fun _ => .quiet (next _)
      · exact .quiet b.clear
    · exact .act (by exact rfl) fun _ => .quiet (next _)
    · rw [part_sq (b.old (e _ _ (b.facts.1 _ _ hl)))]; exact .act (by exact rfl) fun _ => .quiet b.clear
    · exact .quiet b
end
theorem tw_gather (b : Both nm i s n m₀ m₀' m m') {key msg pub W Z} :
    Tw nm i s G n m₀ m₀' V (m.gather n key msg pub W Z) (m'.gather n key msg pub W Z) := by
  unfold Machine.gather
  refine .ora fun _ => .plain (Prog.Calls.digest (k := 0) (fun _ => Tw.calls_ora _) _ _) fun _ =>
    .plain (calls_pick (a := 0) (fun _ => Tw.calls_ora _) _ _ _) fun r => ?_
  split
  · refine .plain (Prog.Calls.bind_le (Prog.Calls.accepts (k := 0) (fun _ => Tw.calls_ora _) _ _ _ _) (fun _ => .pure _ 0) le_rfl) fun σ =>
      .ret ⟨rfl, b.clear, by simp⟩
  · exact .quiet b
end Block.Many
