import Refine.Yedoma.Statement.BatchSafe
import Refine.Yedoma.Proof.Builder.Follow
import Refine.Yedoma.Proof.Batch.Arith
import Refine.Yedoma.Proof.Batch.Lagrange
import Refine.Yedoma.Proof.Batch.Bits
/-! # What the proofs on batches share -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

/-- The claims on the calls below a batch. -/
structure Below : Prop where
  (words : SeedEngine.Words64) (profiles : OnProfiles) (codes : OnCodes) (sets : OnSets) (short : OnShort) (orders : OnOrders)
  (shapes : Shapes) (lanes : Deal.OnLanes) (plays : Deal.DealPlays) (pieces : Pieces.PiecesFollow) (replies : RepliesFollow)
  (layout : LayoutFollows)
/-- The claims that these steps return. -/
structure Return : Prop where
  (deal : Deal.DealPlayed) (pieces : Pieces.PiecesReturn) (layout : LayoutReturns) (replies : RepliesReturn)

/-- The state of the code holds b, whose lists are small. -/
structure Is (c : batch.Batch) (b : Mind) : Prop where
  is : IsBatch c ⟨c.run, b⟩
  formed : b.layout.Formed
  small : b.me < 32 ∧ b.layout.slots.length ≤ 32
theorem Is.run {c : batch.Batch} {b : Mind} (h : Is c b) (r : X.Run) : Is { c with run := r } b := ⟨⟨rfl, h.is.2⟩, h.formed, h.small⟩

theorem run_may {σ α : Type} {o : Option α} {s : σ} {r} : may o s = some r ↔ o = some r.1 ∧ r.2 = s := by
  obtain ⟨a, t⟩ := r
  cases o <;> simp [may, eq_comm]
theorem run_look {α : Type} {x : Plays α} {s r} : Mind.look x s = some r ↔ (∃ t, x s = some (r.1, t)) ∧ r.2 = s := by
  obtain ⟨a, t⟩ := r
  simp [Mind.look, eq_comm]
theorem forM_as_fold {σ α : Type} (f : α → Does σ Unit) (l : List α) : l.forM f = l.foldlM (fun _ a => f a) () := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.forM_cons, List.foldlM_cons, ← ih]; rfl

/-! ## Rules for steps on a run -/
section Rules
variable {E : Sight} {x : Seen} {α β : Type}
/-- The step s returns on runs that show x, leaves them showing x, and its value meets post. -/
def Stays (E : Sight) (x : Seen) (s : Plays α) (post : α → Prop) : Prop := E.Plays x s fun a r => E.Runs r x ∧ post a
theorem Stays.pure {a : α} {post : α → Prop} (h : post a) : Stays E x (pure a) post := fun r hr => ⟨a, r, rfl, hr, h⟩
theorem Stays.bind {s : Plays α} {f : α → Plays β} {mid post} (h : Stays E x s mid) (k : ∀ a, mid a → Stays E x (f a) post) :
    Stays E x (s >>= f) post := fun r hr => by
  obtain ⟨a, r', e, hr', ha⟩ := h r hr
  obtain ⟨b, r'', e', h'⟩ := k a ha r' hr'
  exact ⟨b, r'', run_bind.2 ⟨a, r', e, e'⟩, h'⟩
theorem Stays.mono {s : Plays α} {p p' : α → Prop} (h : Stays E x s p) (k : ∀ a, p a → p' a) : Stays E x s p' := fun r hr =>
  let ⟨a, r', e, hr', ha⟩ := h r hr; ⟨a, r', e, hr', k a ha⟩
theorem Stays.map {s : Plays α} {f : α → β} {post} (h : Stays E x s fun a => post (f a)) : Stays E x (f <$> s) post := by
  rw [← bind_pure_comp]; exact h.bind fun _ => Stays.pure
theorem Stays.of {s : Plays Unit} (h : E.Plays x s fun _ r => E.Runs r x) : Stays E x s fun _ => True := fun r hr =>
  let ⟨a, r', e, hr'⟩ := h r hr; ⟨a, r', e, hr', trivial⟩
theorem Stays.reads {s : Plays α} {post} (h : ∀ r, E.Runs r x → Reads s r post) : Stays E x s post := fun r hr =>
  let ⟨a, e, ha⟩ := h r hr; ⟨a, r, e, hr, ha⟩
theorem Stays.look {s : Plays α} {post} (h : ∀ r, E.Runs r x → Reads s r post) : Stays E x (Mind.look s) post := fun r hr =>
  let ⟨a, e, ha⟩ := h r hr; ⟨a, r, run_look.2 ⟨⟨r, e⟩, rfl⟩, hr, ha⟩
theorem Stays.need {p : Prop} (h : p) : Stays E x (need p) fun _ => True := fun r hr => ⟨(), r, run_need.2 ⟨h, rfl⟩, hr, trivial⟩
theorem Stays.may {o : Option α} {post} (h : ∃ a ∈ o, post a) : Stays E x (may o) post := fun r hr =>
  let ⟨a, e, ha⟩ := h; ⟨a, r, run_may.2 ⟨e, rfl⟩, hr, ha⟩
theorem Stays.entry {l : List α} {i : ℕ} (h : i < l.length) : Stays E x (entry l i) (· = l[i]) := fun r hr =>
  ⟨_, r, run_entry.2 ⟨h, rfl⟩, hr, rfl⟩
theorem Stays.shown (S : Serves E) (h : x.stage ≠ .joined) : Stays E x shown (·.Stand x.net x.done) := fun r hr =>
  ⟨_, r, rfl, hr, (S.state r x hr).2.2.2.2.2.2.2.2.2.2.2.2.2 h⟩
theorem Stays.foldlM {γ : Type} {f : α → γ → Plays α} (I : ℕ → α → Prop) {l : List γ} {a : α} (h0 : I 0 a)
    (hs : ∀ i (h : i < l.length) a, I i a → Stays E x (f a l[i]) (I (i + 1))) : Stays E x (l.foldlM f a) (I l.length) := by
  induction l generalizing I a with
  | nil => exact Stays.pure h0
  | cons c l ih =>
    rw [List.foldlM_cons]
    exact (hs 0 (by simp) a h0).bind fun b hb => ih (fun i => I (i + 1)) hb fun i h a ha => hs (i + 1) (by simpa using h) a ha
theorem Stays.forM {γ : Type} {f : γ → Plays Unit} {l : List γ} (hs : ∀ c ∈ l, Stays E x (f c) fun _ => True) :
    Stays E x (l.forM f) fun _ => True := by
  rw [forM_as_fold]; exact Stays.foldlM (fun _ _ => True) trivial fun i h _ _ => hs _ (List.getElem_mem h)
theorem Stays.mapM {γ : Type} {f : γ → Plays β} {l : List γ} (P : γ → β → Prop) (hs : ∀ c ∈ l, Stays E x (f c) (P c)) :
    Stays E x (l.mapM f) (List.Forall₂ P l) := by
  induction l with
  | nil => exact Stays.pure .nil
  | cons c l ih =>
    rw [List.mapM_cons]
    exact (hs c (by simp)).bind fun b hb => (ih fun c h => hs c (by simp [h])).bind fun m hm => Stays.pure (.cons hb hm)
end Rules

/-- The laws on calls that add to a program and on a run that has begun. -/
structure Both (E : Sight) : Prop where (builds : Builds E) (serves : Serves E)
/-- What the steps after a reply may rely on: these laws, the claims below, and a layout that stands against the net of the run. -/
structure Ground (E : Sight) (x : Seen) (b : Mind) (U : U32) (carried : List New) : Prop where
  laws : Both E
  below : Return
  stands : b.layout.Stands x.net U carried
  me : b.me = x.me
/-- The lists of held parts have their lengths, and the carried parts their forms. -/
def Shaped (b : Mind) : Prop := (b.held.length = 3 ∧ b.held[0]!.length = b.o.kept.length ∧ b.held[1]!.length = b.o.fresh.length) ∧
  List.Forall₂ (fun h x => h.Fits b.p x.2) b.held[2]! b.o.carried
/-- All new parts have their residues. -/
def Full (b : Mind) : Prop := (∀ h ∈ b.held[0]!, h.Fits b.p .Kept) ∧ ∀ h ∈ b.held[1]!, h.Fits b.p .Fresh

end Refine.Yedoma.Proof.Batch
