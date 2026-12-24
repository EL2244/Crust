import Graupel.Turns.Crew.Proof.Directions
import Graupel.Turns.Whole.Proof.CostsSteps
/-! # Graupel with tokens: the keys that the two reductions to the PRFs name -/
noncomputable section
namespace Graupel.Turns.Whole.Ways
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (leaves_then leaves_via)
open Crew (Approval Only only_call only_true only_each)
open Crew.Ways (InBatch Names between mem_between card_between leaves_late)
variable {β : Type} {E : Evaluator} {h : Digest} {s : State E}

def InRun (i : Party) : Run E → Prop | .coinCommitted t .. | .coinOpened t .. => i ∈ t.signers | _ => True
/-- The party holds the digest h, and it is a member of the crew of each batch that it prepares or holds. -/
def Member (h : Digest) (s : State E) : Prop :=
  s.secrets.handle = h ∧ (∀ r, InRun s.secrets.id (s.run r)) ∧ ∀ rid, InBatch s.secrets.id (s.batch rid)
theorem Member.put (m : Member h s) {r X} (u : InRun s.secrets.id X) : Member h (s.put r X) :=
  ⟨m.1, (forall_update_iff s.run fun _ => InRun s.secrets.id).2 ⟨u, fun r _ => m.2.1 r⟩, m.2.2⟩
theorem Member.store (m : Member h s) {rid X} (u : InBatch s.secrets.id (some X)) : Member h (s.store rid X) :=
  ⟨m.1, m.2.1, (forall_update_iff s.batch fun _ => InBatch s.secrets.id).2 ⟨u, fun r _ => m.2.2 r⟩⟩
theorem Member.batch (m : Member h s) {rid X} (e : s.batch rid = X) : InBatch s.secrets.id X := e ▸ m.2.2 rid
theorem Member.keeps (m : Member h s) (Z : Sizes) (r x) : Leaves (Member h ·.2) (step Z s r x) := by
  have run := m.2.1 r
  unfold step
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
    | with_reducible refine leaves_old ?_
    | split
/-- An approval value names a direction between two unequal parties, for the digest h. -/
def Aimed (h : Digest) : Call E ⊕ Extra → Prop | .inr (.approval _ x) => x.toDirection ∈ between h | _ => True
theorem Member.aimed (m : Member h s) (Z : Sizes) (r x) : Only (Aimed h) (step Z s r x) := by
  have low {β : Type} (p : Graupel.Code E β) : Only (Aimed h) (old p) := (only_true p).via fun _ _ => only_call trivial
  obtain rfl := m.1
  by_cases o : Other x
  · exact (usual_step Z s r o).mono (by rintro (_ | _ | _ | _ | _) u <;> first | trivial | exact u.elim)
  unfold step
  dsimp only
  split <;> try exact (o trivial).elim
  · split_ifs with c
    swap; · trivial
    exact (low _).bind fun _ => Only.map (only_among fun j u =>
      ⟨mem_between (fun e : s.secrets.id = j => c.2.2.2.1 (e ▸ u)) (.inr rfl), fun _ => trivial⟩)
  · split
    swap; · trivial
    next t _ _ _ e =>
    have mem : s.secrets.id ∈ t.signers := m.batch e
    split_ifs
    swap; · trivial
    refine (low _).bind fun _ => (only_new trivial).bind fun _ => Only.bind ?_ fun _ => (only_among fun _ _ => only_call trivial).bind
      fun _ => Only.bind (only_each fun a => ?_) fun _ => trivial
    · exact (only_among fun _ _ => only_call trivial).bind fun _ => Only.map (only_among fun j u =>
        ⟨mem_between (fun c : s.secrets.id = j => (mem_sdiff.1 u).2 (c ▸ mem)) (.inl rfl), fun _ => trivial⟩)
    · exact Option.rec trivial (fun _ => Only.map (only_new trivial)) (ite ..)
  · trivial
theorem few {F : Primitives E} {Z : Sizes} {C α} (win : Goal (scheme F Z) α) (A : Adversary F Z α) :
    Leaves (#· ≤ 16256) (Crew.directions ((toApprovalPrf F Z C win).run A ())) := by
  have free {β : Type} (D) (p : Prog Oracle Oracle.Ans β) : Only (Names D) (p.via fun z => call (R := Two (fun _ : Approval => Key)
    Cell.Ans) (Sum.inr (Sum.inl z))) := (only_true p).via fun _ _ => only_call trivial
  refine leaves_then (P := (#·.2 ≤ 16256)) ?_ fun _ u => u
  refine (congrArg _ (Proof.Text.serve_map ..)).mpr (leaves_then (leaves_late ?_ ?_ _) fun _ u => u)
  · exact Only.map (Only.map ((only_true _).via fun _ _ => only_call trivial))
  refine leaves_then (leaves_opening F Z C _) ?_
  rintro y ⟨⟨-, share, s1, K, e⟩, -⟩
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
      refine ⟨Only.map (Only.map (((j i).aimed Z r x).via ?_)),
        leaves_then (leaves_then (P' := (Member h ·.1.2)) (leaves_via ((j i).keeps Z r x) _) fun _ u => u) fun _ => keep⟩
      rintro ((z | y | ⟨k, y⟩) | (q | y | ⟨k, y⟩ | ⟨k, y⟩)) u
      exacts [only_call trivial, trivial, Only.ite trivial (only_call trivial), only_call trivial, trivial,
        Only.ite trivial (only_call trivial), Only.ite trivial (only_call u)]
  · exact ⟨trivial, j⟩
  · exact x.elim
theorem calls_only {Q : Type} {R : Q → Type} {P : Q → Prop} {_ : ∀ x, Decidable (¬ P x)} {p : Prog Q R β} (h : Only P p) :
    Law.Calls (fun x => decide (¬ P x)) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨by simp [h.1], fun r => (Nat.zero_sub _).symm ▸ ih r (h.2 r)⟩
theorem named_pairs {F : Primitives E} {Z : Sizes} {C α} (win : Goal (scheme F Z) α) (A : Adversary F Z α) :
    Only (fun c : PairCall => c.1.1 ≤ c.1.2 ∧ c.1 = namedPair c.2) ((toPairPrf F Z C win).run A ()) := by
  let P : PairCall ⊕ Oracle → Prop := Sum.elim (fun c => c.1.1 ≤ c.1.2 ∧ c.1 = namedPair c.2) fun _ => True
  refine Only.map (Crew.Only.served (P := P) (J := fun _ => True) (Only.bind ?_ fun _ => Only.bind ((only_true _).served
    (J := fun _ => True) ?_ _ trivial) fun _ => ?_) ?_ _ trivial)
  · exact Only.map (Only.map ((only_true _).via fun _ _ => only_call trivial))
  · refine fun x ⟨g, u⟩ _ _ => ⟨?_, leaves_true _⟩
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    · exact Only.map (Only.map (only_call trivial))
    · dsimp only [toPairPrf, playing]
      rw [hosting_step]
      refine Only.ite (Only.map ?_) trivial
      cases input Z (g.state i : State E).secrets x with
      | none => trivial
      | some x =>
        refine Only.map ((paired_step Z (g.state i) r x).via ?_)
        rintro ((z | y | ⟨k, y⟩) | (q | y | ⟨k, y⟩ | ⟨k, y⟩)) u
        · exact only_call trivial
        · trivial
        · refine Only.ite trivial (only_call ⟨min_le_max, ?_⟩)
          cases y
          exacts [Prod.ext u.2.1.symm u.2.2.symm, Prod.ext u.1.symm u.2.symm, by simp [namedPair, u.1, u.2]]
        · exact only_call trivial
        · trivial
        · refine Only.ite trivial (only_call ⟨min_le_max, ?_⟩)
          cases y
          exacts [by simp [namedPair, u.1, u.2], Prod.ext u.2.1.symm u.2.2.symm, u.elim]
        · exact Only.ite trivial (Only.map (only_call ⟨min_le_max, Prod.ext u.1.symm u.2.symm⟩))
    · trivial
    · exact x.elim
  · exact Only.map ((only_true _).via fun _ _ => only_call trivial)
  · rintro (x | y) T u -
    · exact ⟨⟨u, fun _ => trivial⟩, leaves_true _⟩
    · refine ⟨?_, leaves_true _⟩
      cases e : T y <;> simp only [keeps, e]
      exacts [fun _ => trivial, trivial]
end Ways
theorem prfCosts : PrfCosts := fun _ _ _ _ _ win A _ _ b => have m := fun i => (b i).2
  ⟨Priced.asks_pairs win m, Ways.calls_only (Ways.named_pairs win A), Priced.asks_approvals win m, Ways.few win A⟩
end Graupel.Turns.Whole
