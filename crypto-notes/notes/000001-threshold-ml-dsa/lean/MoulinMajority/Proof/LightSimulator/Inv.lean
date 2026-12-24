import MoulinMajority.Proof.LightSimulator.Fair
import MoulinMajority.Proof.LightSimulator.Step
noncomputable section
namespace MoulinMajority.LightSimulator
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {Q σ α β : Type} {R : Q → Type}

theorem leaves_then {P : α → Prop} {T : β → Prop} {f : α → Prog Q R β} (h : ∀ a, P a → Leaves T (f a)) :
    ∀ {p : Prog Q R α}, Leaves P p → Leaves T (p.bind f)
  | .ret a, e => h a e | .draw .., e => fun b => leaves_then h (e b) | .ask .., e => fun b => leaves_then h (e b)
theorem leaves_any : ∀ p : Prog Q R α, Leaves (fun _ => True) p
  | .ret _ => trivial | .draw _ k => fun b => leaves_any (k b) | .ask _ k => fun b => leaves_any (k b)
theorem leaves_mono {P T : α → Prop} (u : ∀ a, P a → T a) : ∀ {p : Prog Q R α}, Leaves P p → Leaves T p
  | .ret a, e => u a e | .draw .., e => fun b => leaves_mono u (e b) | .ask .., e => fun b => leaves_mono u (e b)
theorem leaves_law {P : α → Prop} (g : (x : Q) → σ → PMF (R x × σ)) : ∀ {p : Prog Q R α}, Leaves P p → ∀ s, ∀ y ∈ (lawWith g p s).support, P y.1
  | .ret a, e, s, y, m => by rw [lawWith, PMF.mem_support_pure_iff] at m; subst m; exact e
  | .draw .., e, s, y, m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; leaves_law g (e b) s y m
  | .ask .., e, _, y, m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; leaves_law g (e b.1) b.2 y m

structure Good (K : Tabs G) (c : ℕ) (a : PrepRun G) : Prop where
  ok : a.transcript.task.Ok
  seat : a.party ∈ partiesOf a.transcript.task
  flow : ∀ k ∈ a.wait, ∀ r l, Local a.transcript.task (k r l)
  named : ∀ I ∈ a.transcript.sid, I.2.1 a.party = some (.inl c) ∧ (K.lookup I).isSome
def Inv (w : World G) : Prop := ∀ (c : ℕ) a, w.runs[c]? = some a → Good w.tables c a
variable {w w' : World G} {μ : Mode G (M G)} {a b : PrepRun G} {c : ℕ}
theorem Inv.seated (h : Inv w) : Seated w := fun b m => let ⟨c, e⟩ := List.mem_iff_getElem?.1 m; (h c b e).seat
theorem Inv.set (h : Inv w) (e : w'.runs = w.runs.set c b) (e' : w'.tables = w.tables) (g : Good w.tables c b) : Inv w' := by
  intro i x u
  rw [e, List.getElem?_set] at u
  rw [e']
  split_ifs at u with p q
  · cases u; exact p ▸ g
  · exact h i x u
theorem after_set (e : w'.runs = w.runs.set c b) (h : ∀ a, w.runs[c]? = some a → a.wait = none → b.wait = none) : After w w' := by
  intro i x u v
  rw [e, List.getElem?_set]
  split_ifs with p q
  · exact ⟨b, rfl, h x (p ▸ u) v⟩
  · exact (q (p ▸ (List.getElem?_eq_some_iff.1 u).1)).elim
  · exact ⟨x, u, v⟩
theorem Good.halt {K} (g : Good K c a) : Good K c { a with wait := none } := ⟨g.ok, g.seat, nofun, g.named⟩
theorem leaves_pass (w : World G) (a κ z) :
    Leaves (fun y => y.1.2.runs = w.runs ∧ y.1.2.tables = w.tables) ((World.commit w μ a κ).run z) := by
  cases e : a.transcript.sid with
  | none => unfold World.commit; rw [e]; exact ⟨rfl, rfl⟩
  | some I =>
    rw [pass_some e]
    split_ifs
    · exact leaves_then (fun _ _ => by exact ⟨rfl, rfl⟩) (leaves_any _)
    · exact leaves_then (fun _ _ => leaves_then (fun _ _ => by exact ⟨rfl, rfl⟩) (leaves_any _)) (leaves_any _)
theorem leaves_settle (w : World G) (g : Good w.tables c a) (n : a.wait = none) {f} (o : Local a.transcript.task f) (z) :
    Leaves (fun y => y.1.2.tables = w.tables ∧ ∃ b, y.1.2.runs = w.runs.set c b ∧ Good w.tables c b) ((w.settle μ c a f).run z) := by
  cases f with
  | send m k => exact ⟨rfl, _, rfl, g.ok, g.seat, fun _ u => Option.some.inj u ▸ o.2, g.named⟩
  | done κ => exact leaves_mono (fun y e => ⟨e.2, _, e.1, g.ok, g.seat, g.flow, g.named⟩) (leaves_pass _ _ _ _)
  | fail => exact ⟨rfl, _, rfl, g⟩
  | ask x k => exact x.elim
theorem leaves_rest (w : World G) {r p k I} (g : a.transcript.task.Ok ∧ a.party ∈ partiesOf a.transcript.task) (o : Local a.transcript.task k)
    (e : Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ = some I) (n : I.2.1 a.party = some (.inl c)) (t : (w.tables.lookup I).isSome) (z) :
    Leaves (fun y => y.1.2.tables = w.tables ∧ ∃ b, y.1.2.runs = w.runs.set c b ∧ Good w.tables c b) ((rest μ c r p a k w).run z) := by
  have u (x) : Good w.tables c { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none, own := x } :=
    ⟨g.1, g.2, nofun, fun J v => by obtain rfl : I = J := Option.some.inj (e.symm.trans v); exact ⟨n, t⟩⟩
  unfold rest
  dsimp only
  split_ifs
  all_goals first
    | exact leaves_settle w (u _) rfl (by exact o) z
    | exact leaves_then (fun _ _ => leaves_settle w (u _) rfl (by exact o) _) (leaves_any _)
theorem Good.nonce {K r I} (g : Good K c a) (n : a.transcript.past.length = 0 → r.nonces a.party = .inl c)
    (e : Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ = some I) : I.2.1 a.party = some (.inl c) := by
  cases u : a.transcript.past with
  | nil =>
    rw [u] at e n
    cases e
    exact (if_pos g.seat).trans (congrArg some (n rfl))
  | cons x l => exact (g.named I (by rw [Option.mem_def, ← e]; simp [Transcript.sid, u])).1
end MoulinMajority.LightSimulator
