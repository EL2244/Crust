import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Proof.Reader.RefPure
import Refine.Aggregate.Proof.Std
open Aggregate.Reader

namespace Refine.Aggregate.Check
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Fields (K E2 E4)

variable {A B : Type} {g : Cell Srt → Val}

def Keeps (g : Cell Srt → Val) (a : Act A) : Prop :=
  ∀ t, t.link.past.isSome → ∀ x ∈ a.on g t, x.2.link.past.isSome

def Ends (g : Cell Srt → Val) (a : Act A) : Prop := ∀ t, ∀ x ∈ a.on g t, x.2.link.past.isSome

theorem keeps_pure (x : A) : Keeps g (pure x) := fun t h y hy => by
  simp at hy; subst hy; exact h
theorem keeps_refuse : Keeps g (refuse : Act A) := fun t _ y hy => by simp at hy
theorem Keeps.bind {a : Act A} {k : A → Act B} (ha : Keeps g a) (hk : ∀ x, Keeps g (k x)) : Keeps g (a >>= k) := by
  intro t h y hy
  rw [Act.on_bind] at hy
  obtain ⟨x, hx, hy⟩ := Option.mem_bind_iff.1 hy
  exact hk x.1 x.2 (ha t h x hx) y hy
theorem Ends.left {a : Act A} {k : A → Act B} (ha : Ends g a) (hk : ∀ x, Keeps g (k x)) : Ends g (a >>= k) := by
  intro t y hy
  rw [Act.on_bind] at hy
  obtain ⟨x, hx, hy⟩ := Option.mem_bind_iff.1 hy
  exact hk x.1 x.2 (ha t x hx) y hy
theorem Ends.right {a : Act A} {k : A → Act B} (hk : ∀ x, Ends g (k x)) : Ends g (a >>= k) := by
  intro t y hy
  rw [Act.on_bind] at hy
  obtain ⟨x, _, hy⟩ := Option.mem_bind_iff.1 hy
  exact hk x.1 x.2 y hy
theorem Ends.keeps {a : Act A} (h : Ends g a) : Keeps g a := fun t _ => h t

theorem keeps_need (p : Prop) : Keeps g (need p) := by
  unfold need; split
  · exact keeps_pure _
  · exact keeps_refuse
theorem keeps_absorb (w) : Keeps g (absorb w) := fun t h y hy => by
  obtain rfl := Option.some.inj hy; exact h
theorem keeps_hint (n) : Keeps g (hint n) := fun t h y hy => by
  simp only [Act.on, hint, Calls.on, Option.mem_def] at hy
  split at hy
  · obtain rfl := Option.some.inj hy; exact h
  · cases hy
theorem keeps_recv {M : Type} (d : Decode M) : Keeps g (recv d) :=
  (keeps_hint _).bind fun _ => (keeps_absorb _).bind fun _ => keeps_pure _
theorem ends_draws {C : Type} (gv) (d : Decode C) : Ends g (draws gv d) := Ends.right fun _ t y hy => by
  simp only [Act.on, Option.mem_def] at hy
  split at hy
  · obtain rfl := Option.some.inj hy; rfl
  · cases hy

theorem keeps_walk : ∀ (p : Prot A) (ss : List Step) (gs : List ℕ), Keeps g (walk p ss gs) := by
  intro p ss gs
  induction p, ss, gs using walk.induct <;> rw [walk]
  all_goals first
    | (rename_i o _ _; cases o; exacts [keeps_refuse, keeps_pure _])
    | (rw [dif_pos rfl]; first
        | exact (keeps_recv _).bind (by assumption)
        | exact (ends_draws _ _).keeps.bind (by assumption))
    | (rw [dif_neg (by assumption)]; exact keeps_refuse)
    | exact keeps_refuse
    | assumption

theorem keeps_loop {f : A → Act B} (h : ∀ x, Keeps g (f x)) :
    ∀ (l : List A) (acc : List B), Keeps g (List.mapM.loop f l acc)
  | [], _ => keeps_pure _
  | a :: l, _ => (h a).bind fun _ => keeps_loop h l _
theorem keeps_mapM {f : A → Act B} (h : ∀ x, Keeps g (f x)) (l : List A) : Keeps g (l.mapM f) := keeps_loop h l []
theorem keeps_foldlM {f : B → A → Act B} (h : ∀ b x, Keeps g (f b x)) :
    ∀ (l : List A) (b : B), Keeps g (l.foldlM f b)
  | [], _ => keeps_pure _
  | a :: l, b => (h b a).bind fun _ => keeps_foldlM h l _

theorem keeps_leaf (tree x) : Keeps g (hashLeaf tree x) := fun t h y hy => by
  obtain rfl := Option.some.inj hy; exact h
theorem keeps_node (tree k x) : Keeps g (hashNode tree k x) := fun t h y hy => by
  obtain rfl := Option.some.inj hy; exact h
theorem keeps_beside (a) : Keeps g (beside a) := (keeps_hint _).bind fun _ => keeps_pure _
theorem keeps_paired : ∀ l, Keeps g (paired l)
  | [] => keeps_pure _
  | [a] => (keeps_beside a).bind fun _ => keeps_pure _
  | a :: b :: l => by
    rw [paired]; split
    · exact (keeps_paired l).bind fun _ => keeps_pure _
    · exact (keeps_beside a).bind fun _ => (keeps_paired (b :: l)).bind fun _ => keeps_pure _
theorem keeps_climb (tree depth rows root) : Keeps g (climb tree depth rows root) :=
  (keeps_mapM (keeps_leaf tree) rows).bind fun _ => (keeps_foldlM (fun b _ => (keeps_paired b).bind fun _ =>
    keeps_mapM (keeps_node _ _) _) _ _).bind fun _ => keeps_need _

theorem keeps_levels (cols om0) : ∀ (lvs : List Lv) (i before root st), Keeps g (Aggregate.Reader.levels cols om0 i before lvs root st)
  | [], _, _, _, _ => keeps_refuse
  | [_], _, _, _, _ => (keeps_walk _ _ _).bind fun _ => (keeps_recv _).bind fun _ => (ends_draws _ _).keeps.bind fun _ =>
      (keeps_need _).bind fun _ => (keeps_mapM (fun _ => (keeps_hint _).bind fun _ => keeps_pure _) _).bind fun _ =>
        (keeps_climb _ _ _ _).bind fun _ => keeps_walk _ _ _
  | _ :: lv' :: more, _, _, _, _ => (keeps_walk _ _ _).bind fun _ => (keeps_recv _).bind fun _ =>
      (ends_draws _ _).keeps.bind fun _ => (keeps_need _).bind fun _ => (keeps_recv _).bind fun _ =>
        (ends_draws _ _).keeps.bind fun _ => (keeps_need _).bind fun _ =>
          (keeps_mapM (fun _ => (keeps_hint _).bind fun _ => keeps_pure _) _).bind fun _ =>
            (keeps_climb _ _ _ _).bind fun _ => keeps_levels cols om0 (lv' :: more) _ _ _ _

theorem ends_after (S kd cols) : Ends g (afterStatement S kd cols) :=
  Ends.right fun _ => Ends.right fun _ => (ends_draws _ _).left fun _ => (keeps_need _).bind fun _ =>
    (keeps_recv _).bind fun _ => (keeps_walk _ _ _).bind fun _ => (keeps_levels _ _ _ _ _ _ _).bind fun _ t h =>
      keeps_need _ t h

theorem outerCheck_past {b S kd cols id st proof t} (h : (Aggregate.Reader.outerCheck b S kd cols id st proof).on g = some t) :
    t.link.past.isSome := by
  unfold Aggregate.Reader.outerCheck at h
  dsimp only at h
  split at h
  · rw [Calls.on_bind] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ends_after S kd cols _ x hx
  · cases h

end Refine.Aggregate.Check
