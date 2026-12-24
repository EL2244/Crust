import Common.Hops.Proof.Logged
import Graupel.Turns.Crew.Proof.RandomKeys
import Graupel.Turns.Crew.Statement.Costs
/-! # Graupel by turns: the directions that the reduction to the PRF for approvals names -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (leaves_then leaves_via)
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {P : Q → Prop} {P' : Q' → Prop}
theorem Only.after {J : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Only P p) (l : Leaves J p)
    (h' : ∀ a, J a → Only P (f a)) : Only P (p >>= f) := by
  induction p with
  | ret a => exact h' a l
  | draw q k ih => exact fun b => ih b (h b) (l b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) (l r)⟩
/-- A host that keeps J and answers each allowed call by allowed calls. -/
theorem Only.served {J : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} (o : Only P p)
    (step : ∀ x s, P x → J s → Only P' (h x s) ∧ Leaves (J ·.2) (h x s)) (s) (j : J s) : Only P' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (o b) s j
  | ask x k ih => exact (step x s o.1 j).1.after (step x s o.1 j).2 fun r u => ih r.1 (o.2 r.1) r.2 u
end
namespace Ways
variable {Y α β : Type} {V : Y → Type} {E : Evaluator} {h : Digest} {s : State E}
def gather (x : Approval) (D : Finset Direction) : Prog Approval (fun _ => Key) (Key × Finset Direction) :=
  (·, insert x.toDirection D) <$> call x
theorem leaves_gather {D : Finset Direction} {p : Prog Approval (fun _ => Key) β} (o : Only (·.toDirection ∈ D) p) (D₀) (sub : D₀ ⊆ D) :
    Leaves (#·.2 ≤ #D) (p.serve gather D₀) := by
  induction p generalizing D₀ with
  | ret a => exact card_le_card sub
  | draw q k ih => exact fun b => ih b (o b) D₀ sub
  | ask x k ih => exact fun r => ih r (o.2 r) _ (insert_subset o.1 sub)
/-- A call of the problem names a direction of D. -/
def Names (D : Finset Direction) : Approval ⊕ Y → Prop | .inl x => x.toDirection ∈ D | .inr _ => True
/-- The first part of a run calls private oracles alone, and fixes the directions of the rest. -/
theorem leaves_late {ν : (y : Y) → PMF (V y)} {p : Prog (Approval ⊕ Y) (Two (fun _ => Key) V) α} {k : α → Prog _ _ β} {n : ℕ}
    (quiet : Only (Names ∅) p) (rest : Leaves (fun a => ∃ D, #D ≤ n ∧ Only (Names D) (k a)) p) (T) :
    Leaves (#·.2 ≤ n) (((p >>= k).serve (keeps ν) T).serve gather ∅) := by
  induction p generalizing T with
  | ret a =>
    obtain ⟨D, few, o⟩ := rest
    refine leaves_imp (leaves_gather (o.served (J := fun _ => True) ?_ T trivial) ∅ (empty_subset D)) fun _ u => u.trans few
    rintro (x | y) T u -
    · exact ⟨⟨u, fun _ => trivial⟩, leaves_true _⟩
    · refine ⟨?_, leaves_true _⟩
      cases e : T y <;> simp only [keeps, e]
      exacts [fun _ => trivial, trivial]
  | draw q f ih => exact fun b => ih b (quiet b) (rest b) T
  | ask x f ih =>
    rcases x with x | y
    · exact absurd quiet.1 (notMem_empty _)
    · show Leaves _ (((keeps ν (.inr y) T).bind fun r => (f r.1 >>= k).serve (keeps ν) r.2).serve gather ∅)
      cases e : T y <;> simp only [keeps, e]
      exacts [fun v => ih v (quiet.2 v) (rest v) _, ih _ (quiet.2 _) (rest _) _]
/-- The directions between two unequal parties, for the digest h. -/
def between (h : Digest) : Finset Direction := (univ : Finset Party).offDiag.image fun p => ⟨min p.1 p.2, max p.1 p.2, h, p.2⟩
theorem card_between : #(between h) ≤ 16256 := card_image_le.trans (by rw [offDiag_card]; simp)
theorem mem_between {i j k : Party} (ne : i ≠ j) (u : k = i ∨ k = j) : (⟨min i j, max i j, h, k⟩ : Direction) ∈ between h := by
  rcases u with rfl | rfl
  · exact mem_image.2 ⟨(j, k), mem_offDiag.2 ⟨mem_univ _, mem_univ _, ne.symm⟩, by rw [min_comm, max_comm]⟩
  · exact mem_image.2 ⟨(i, k), mem_offDiag.2 ⟨mem_univ _, mem_univ _, ne⟩, rfl⟩

def InRun (i : Party) : Run E → Prop | .coinCommitted t .. | .coinOpened t .. => i ∈ t.signers | _ => True
def InBatch (i : Party) : Option (Batch E) → Prop | some (.committed t _) | some (.ready t ..) => i ∈ t.signers | _ => True
/-- The party holds the digest h, and it is a member of the crew of each batch that it prepares or holds. -/
def Member (h : Digest) (s : State E) : Prop :=
  s.secrets.handle = h ∧ (∀ r, InRun s.secrets.id (s.run r)) ∧ ∀ rid, InBatch s.secrets.id (s.batch rid)
theorem Member.put (m : Member h s) {r X} (u : InRun s.secrets.id X) : Member h (s.put r X) :=
  ⟨m.1, (forall_update_iff s.run fun _ => InRun s.secrets.id).2 ⟨u, fun r _ => m.2.1 r⟩, m.2.2⟩
theorem Member.store (m : Member h s) {rid X} (u : InBatch s.secrets.id (some X)) : Member h (s.store rid X) :=
  ⟨m.1, m.2.1, (forall_update_iff s.batch fun _ => InBatch s.secrets.id).2 ⟨u, fun r _ => m.2.2 r⟩⟩
theorem Member.batch (m : Member h s) {rid X} (e : s.batch rid = X) : InBatch s.secrets.id X := e ▸ m.2.2 rid
theorem Member.old (m : Member h s) (r x) : Leaves (Member h ·.2) (Graupel.step s r x) := by
  have run := m.2.1 r
  unfold Graupel.step
  dsimp only
  split
  all_goals try rw [‹s.run r = _›] at run
  all_goals repeat' first
    | exact m
    | exact m.put trivial
    | exact m.put run
    | exact m.put (And.left ‹_›)
    | exact (m.put (by exact trivial)).store (by exact trivial)
    | exact (m.put (by exact trivial)).store (by exact run)
    | exact (m.put (by exact trivial)).store (by have := m.batch ‹s.batch _ = some _›; exact this)
    | with_reducible refine leaves_map _ fun _ => ?_
    | with_reducible refine leaves_bind (leaves_true _) fun _ _ => ?_
    | split
/-- An approval value names a direction between two unequal parties, for the digest h. -/
def Aimed (h : Digest) : Call E ⊕ Extra → Prop | .inr (.approval _ x) => x.toDirection ∈ between h | _ => True
theorem Member.step (m : Member h s) (Z : Sizes) (r x) : Only (Aimed h) (step Z s r x) ∧ Leaves (Member h ·.2) (step Z s r x) := by
  have low {β : Type} (p : Graupel.Code E β) : Only (Aimed h) (Crew.old p) := (only_true p).via fun _ _ => only_call trivial
  obtain rfl := m.1
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  · unfold Crew.step; dsimp only; split
    swap; · exact ⟨trivial, m⟩
    next t _ _ _ _ e =>
    have mem : s.secrets.id ∈ t.signers := m.batch e
    split_ifs
    swap; · exact ⟨trivial, m⟩
    refine ⟨(low _).bind fun _ => (low _).bind fun _ => Only.bind ?_ fun _ => (only_among fun _ _ => only_call trivial).bind fun _ =>
      Only.bind (only_each fun a => ?_) fun _ => trivial, ?_⟩
    · exact (only_among fun _ _ => only_call trivial).bind fun _ => Only.map (only_among fun j u =>
        ⟨mem_between (fun c : s.secrets.id = j => (mem_sdiff.1 u).2 (c ▸ mem)) (.inl rfl), fun _ => trivial⟩)
    · exact Option.rec trivial (fun _ => Only.map (only_call trivial)) (ite ..)
    · iterate 5 refine leaves_bind (leaves_true _) fun _ _ => ?_
      exact (m.put (by exact trivial)).store (by exact mem)
  · unfold Crew.step; dsimp only; split_ifs with c
    swap; · exact ⟨trivial, m⟩
    exact ⟨(low _).bind fun _ => Only.map (only_among fun j u =>
      ⟨mem_between (fun e : s.secrets.id = j => c.2.2.2.1 (e ▸ u)) (.inr rfl), fun _ => trivial⟩),
      leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => m⟩
  · exact ⟨(low _).map, leaves_then (leaves_via (m.old r x) _) fun _ u => u⟩
end Ways
open Ways in
theorem directions_hold : Directions := fun E F Z C α win A => by
  have free {β : Type} (D) (p : Prog Oracle Oracle.Ans β) : Only (Names D) (p.via fun z => call (R := Two (fun _ : Approval => Key)
    (Two Oracle.Ans PrfCall.Ans)) (Sum.inr (Sum.inl z))) := (only_true p).via fun _ _ => only_call trivial
  refine leaves_then (P := (#·.2 ≤ 16256)) ?_ fun _ u => u
  refine (congrArg _ (Proof.Text.serve_map ..)).mpr (leaves_then (leaves_late ?_ ?_ _) fun _ u => u)
  · exact Only.map (Only.map ((only_true _).via fun _ _ => only_call trivial))
  refine leaves_then (leaves_opening F Z C _) ?_
  rintro y ⟨⟨-, share, K, e⟩, -⟩
  obtain ⟨h, start⟩ : ∃ h, ∀ i, Member h (y.2.state i) := ⟨_, fun i => by rw [e]; exact ⟨rfl, fun _ => trivial, fun _ => trivial⟩⟩
  refine ⟨between h, card_between, Only.bind ((only_true _).served
    (J := fun g : Conf F Z × Unit => ∀ i, Member h (g.1.state i)) ?_ _ start) fun _ => (free ..).map⟩
  rintro (z | ⟨i, r, x⟩ | i | ⟨_, x⟩) ⟨g, u⟩ - j
  · exact ⟨Only.map (Only.map (only_call trivial)), leaves_map _ fun _ => j⟩
  · dsimp only [toApprovalPrf, playing]
    rw [hosting_step]
    split_ifs
    swap; · exact ⟨trivial, j⟩
    have keep {y} (m : Member h y.2) (k) : Member h ((after F Z g i r x y).state k) := by
      by_cases c : k = i
      · subst c; exact (congrArg (Member h) (dif_pos rfl)).mpr m
      · exact (congrArg (Member h) (dif_neg c)).mpr (j k)
    cases input Z (g.state i : State E).secrets x with
    | none => exact ⟨trivial, keep (j i)⟩
    | some x =>
      refine ⟨Only.map (Only.map (((j i).step Z r x).1.via ?_)),
        leaves_then (leaves_then (P' := (Member h ·.1.2)) (leaves_via ((j i).step Z r x).2 _) fun _ u => u) fun _ => keep⟩
      rintro ((z | y | ⟨k, y⟩) | (q | ⟨k, y⟩)) u
      exacts [only_call trivial, trivial, Only.ite trivial (only_call trivial), only_call trivial, Only.ite trivial (only_call u)]
  · exact ⟨trivial, j⟩
  · exact x.elim
end Graupel.Turns.Crew
