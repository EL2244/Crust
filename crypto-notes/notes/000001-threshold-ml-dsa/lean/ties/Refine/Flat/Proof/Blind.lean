import Aggregate.Flat.Statement
import Aggregate.Outer.Proof.Reader.RefWalk
/-! # After its first call the check hashes no list of keys -/
namespace Refine.Flat
open Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Reader

/-- The two hashes agree but on lists of keys. -/
def Alike (g g' : Cell Srt → Val) : Prop := ∀ x, (∀ l, x ≠ .keys l) → g x = g' x
/-- The step runs alike under such hashes. -/
def Blind {A : Type} (a : Act A) : Prop := ∀ g g', Alike g g' → ∀ t, a.on g t = a.on g' t

namespace Blind
variable {A B : Type}
theorem of_ret {a : Act A} (h : ∀ t, ∃ o, a t = .ret o) : Blind a := fun g g' _ t => by
  obtain ⟨o, e⟩ := h t
  simp only [Act.on, e, Calls.on]
theorem pure (x : A) : Blind (pure x : Act A) := of_ret fun _ => ⟨_, rfl⟩
theorem refuse : Blind (refuse : Act A) := of_ret fun _ => ⟨_, rfl⟩
theorem bind {a : Act A} {k : A → Act B} (ha : Blind a) (hk : ∀ x, Blind (k x)) : Blind (a >>= k) := fun g g' h t => by
  rw [Act.on_bind, Act.on_bind, ha g g' h]
  exact congrArg _ (funext fun y => hk _ g g' h _)
theorem need (p : Prop) : Blind (need p) := by
  unfold Aggregate.Reader.need
  split
  · exact pure _
  · exact refuse
theorem hint (n : ℕ) : Blind (hint n) := of_ret fun _ => ⟨_, rfl⟩
theorem absorb (w : List Word) : Blind (absorb w) := of_ret fun _ => ⟨_, rfl⟩
theorem recv {M : Type} (d : Decode M) : Blind (recv d) := (hint _).bind fun _ => (absorb _).bind fun _ => pure _
theorem nonce (gv : ℕ) : Blind (nonce gv) := of_ret fun t => by
  unfold Aggregate.Reader.nonce
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
theorem call {c : Tx → Cell Srt} (hc : ∀ t l, c t ≠ .keys l) (f : Tx → Val → Option (A × Tx)) :
    Blind (fun t => .call (c t) fun u => .ret (f t u) : Act A) := fun g g' h t => by
  simp only [Act.on, Calls.on, h _ (hc t)]
theorem draws {C : Type} (gv : ℕ) (d : Decode C) : Blind (draws gv d) := by
  refine (nonce gv).bind fun _ => ?_
  by_cases h : d.w ≤ 102
  · simp only [dif_pos h]
    exact call (c := fun t => t.link.next.last) (fun t l => by cases t.link.next <;> exact fun e => nomatch e) _
  · simp only [dif_neg h]
    exact refuse
theorem walk : ∀ (p : Aggregate.Circuit.Rounds.Prot A) (ss : List Step) (gs : List ℕ), Blind (walk p ss gs)
  | .done o, _, _ => by
    unfold Aggregate.Reader.walk
    cases o
    · exact refuse
    · exact pure _
  | .send M k, ss, gs => by
    rcases ss with _ | ⟨_ | _, ss⟩ <;> unfold Aggregate.Reader.walk <;> try exact refuse
    split
    · exact (recv _).bind fun _ => walk _ _ _
    · exact refuse
  | .chal C _ k, ss, gs => by
    rcases ss with _ | ⟨_ | _, ss⟩ <;> rcases gs with _ | ⟨gv, gs⟩ <;> unfold Aggregate.Reader.walk <;> try exact refuse
    split
    · exact (draws _ _).bind fun _ => walk _ _ _
    · exact refuse
theorem mapM {f : A → Act B} (h : ∀ x, Blind (f x)) : ∀ l : List A, Blind (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact pure _
  | x :: l => by rw [List.mapM_cons]; exact (h x).bind fun _ => (mapM h l).bind fun _ => pure _
theorem foldlM {f : B → A → Act B} (h : ∀ y x, Blind (f y x)) : ∀ (l : List A) (y : B), Blind (l.foldlM f y)
  | [], _ => by rw [List.foldlM_nil]; exact pure _
  | x :: l, y => by rw [List.foldlM_cons]; exact (h y x).bind fun _ => foldlM h l _
theorem beside (x : ℕ × Dig) : Blind (beside x) := (hint _).bind fun _ => pure _
theorem paired : ∀ l, Blind (paired l)
  | [] => pure _
  | [x] => (beside x).bind fun _ => pure _
  | x :: y :: l => by
    unfold Aggregate.Reader.paired
    split
    · exact (paired l).bind fun _ => pure _
    · exact (beside x).bind fun _ => (paired (y :: l)).bind fun _ => pure _
theorem hashLeaf (tree : Compile.Tree) (x) : Blind (hashLeaf tree x) :=
  call (c := fun _ => .leaf tree (CompileOuter.leaf x.1) (cut x.2)) (fun _ _ e => nomatch e) _
theorem hashNode (tree : Compile.Tree) (h x) : Blind (hashNode tree h x) :=
  call (c := fun _ => .node ⟨tree, Fin.ofNat _ h, CompileOuter.leaf x.1⟩ x.2.1 x.2.2) (fun _ _ e => nomatch e) _
theorem climb (tree : Compile.Tree) (depth : ℕ) (rows : List (ℕ × List Word)) (root : Dig) :
    Blind (climb tree depth rows root) :=
  (mapM (hashLeaf tree) _).bind fun _ =>
    (foldlM (fun _ h => (paired _).bind fun _ => mapM (hashNode tree h) _) _ _).bind fun _ => need _
theorem levels (cols : ℕ) (om0) : ∀ (lvs : List Lv) (i before : ℕ) (root : Dig) (st), Blind (levels cols om0 i before lvs root st)
  | [], _, _, _, _ => by unfold Aggregate.Reader.levels; exact refuse
  | [lv], _, _, _, _ => by
    unfold Aggregate.Reader.levels
    exact (walk _ _ _).bind fun _ => (recv _).bind fun _ => (draws _ _).bind fun _ => (need _).bind fun _ =>
      (mapM (fun _ => (hint _).bind fun _ => pure _) _).bind fun _ => (climb _ _ _ _).bind fun _ => walk _ _ _
  | lv :: lv' :: more, _, _, _, _ => by
    unfold Aggregate.Reader.levels
    exact (walk _ _ _).bind fun _ => (recv _).bind fun _ => (draws _ _).bind fun _ => (need _).bind fun _ =>
      (recv _).bind fun _ => (draws _ _).bind fun _ => (need _).bind fun _ =>
      (mapM (fun _ => (hint _).bind fun _ => pure _) _).bind fun _ => (climb _ _ _ _).bind fun _ => levels cols om0 _ _ _ _ _
end Blind

theorem afterKnown_blind (front steps grinds kd cols bits) :
    Blind (Aggregate.Flat.afterKnown front steps grinds kd cols bits) :=
  (Blind.recv _).bind fun _ => (Blind.recv _).bind fun _ => (Blind.draws _ _).bind fun _ => (Blind.need _).bind fun _ =>
    (Blind.recv _).bind fun _ => (Blind.walk _ _ _).bind fun _ => (Blind.levels _ _ _ _ _ _ _).bind fun _ g g' h t =>
      Blind.need _ g g' h t

end Refine.Flat
