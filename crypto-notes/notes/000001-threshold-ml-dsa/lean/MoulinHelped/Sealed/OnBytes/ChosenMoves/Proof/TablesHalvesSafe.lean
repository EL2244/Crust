import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.TablesBase
import MoulinHelped.Sealed.OnBytes.Proof.TablesEcho
/-! # The machines read halves and keys only where it is safe -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Halves
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}

theorem tell_run (B : Caller (Prim.Ans (G := G))) : (learner G).run B () = (B ()).serve learning [] >>= fun r => pure r.1 := by
  refine Eq.trans ?_ (show Hop.play (pure ((), [])) learning (fun b _ => pure b) B = _ from rfl)
  rw [← aside_alone (learner G).ν (Hop.play ..), alone, via_play]; rfl
theorem thin_run (B : Caller (Svc.Ans (G := G))) : (thin G).run B () = .draw (unif (Keys G)) fun K => (B ()).serve thinning (K, []) >>= fun r => pure r.1 := by
  refine Eq.trans ?_ (show Hop.play ((fun K => ((), K, [])) <$> sample (unif (Keys G))) thinning (fun b _ => pure b) B = _ from rfl)
  rw [← aside_alone (thin G).ν (Hop.play ..), alone, via_play]; rfl
def Calm (s : List (Party G × Ct)) : Prim G → Prop
  | .send .. | .encaps .. | .reveal .. => False
  | .half a b _ => a ∈ G.corrupt ∨ b ∈ G.corrupt
  | .eval h u _ => Shut u.pair ∧ ∀ h' ∈ h, u.pair.1 < u.pair.2 ∧ ((u.pair.2, h'.2.1) ∈ s ∨ (u.pair.1, h'.2.2) ∈ s)
  | _ => True
variable {s m : List (Party G × Ct)} {l : Learnt G}
def Told (l : Learnt G) (m : List (Party G × Ct)) : Prop := ∀ y ∈ l, y.1.1 ∈ G.corrupt ∨ y.1 ∈ m
theorem calm (t : Told l m) {q : Prims G α} (a : Only (Calm s) q) {K : α × Learnt G → Prims G β} (h : ∀ r, Safe (K (r, l)) s m) :
    Safe (q.serve learning l >>= K) s m := by
  induction q with
  | ret x => exact h x
  | draw p k ih => exact fun b _ => ih b (a b)
  | ask x k ih =>
    have next (r) := ih r (a.2 r)
    show Safe ((learning x l >>= _) >>= K) s m
    cases x with
    | send | encaps | reveal => exact a.1.elim
    | half x y w => exact ⟨a.1.imp_right .inl, next⟩
    | eval w u => exact ⟨a.1, next⟩
    | more x =>
      cases x with
      | half y x z w =>
        rw [learning]; split_ifs with c
        exacts [⟨.inr (t _ c.2), next⟩, next]
      | _ => exact next
    | _ => exact next
theorem only_mapM {Z A : Type} {W : Z → Type} {P : Z → Prop} {f : A → Prog Z W α} (l : List A) (a : ∀ x ∈ l, Only P (f x)) : Only P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact (a x (.head _)).bind fun _ => (ih fun y u => a y (.tail _ u)).bind fun _ => trivial
theorem calm_locking (K : Keys G) {i j : Party G} (hi : i ∉ G.corrupt) {h : Option (Handle G)} (o : ∀ h' ∈ h, j ≠ i ∧ (j ∈ G.corrupt ∨ (j, h'.from i j) ∈ s)) {u : Locked G} {R}
    (e : u.pair = pairOf i j) : Only (Calm s) (locking K i j h R u) := by
  unfold locking; split_ifs with c
  · refine Only.bind ?_ fun _ => by rcases u with (_ | _ | _ | _) | ⟨⟨⟩⟩ <;> exact ⟨trivial, fun _ => trivial⟩
    cases h
    exacts [trivial, ⟨trivial, fun _ => ⟨.inl c, fun _ => trivial⟩⟩]
  refine ⟨⟨e ▸ shut_pair.2 (not_or.2 ⟨hi, c⟩), fun h' w => ?_⟩, fun _ => trivial⟩
  obtain ⟨ne, o⟩ := o h' w
  replace o := o.resolve_left c
  rw [e, Handle.from] at *
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [if_neg lt.not_gt] at o; simp [pairOf, lt.le, lt, o]
  · rw [if_pos lt] at o; simp [pairOf, lt.le, lt, o]
theorem calm_using (K : Keys G) {i j : Party G} (hi : i ∉ G.corrupt) {h : Option (Handle G)} (o : ∀ h' ∈ h, j ≠ i ∧ (j ∈ G.corrupt ∨ (j, h'.from i j) ∈ s)) {u : Keyed G} {R}
    (e : duo u = pairOf i j) : Only (Calm s) (using' K i j h R u) := calm_locking K hi o (u := .inl u) e
theorem calm_want (K : Keys G) {i : Party G} (hi : i ∉ G.corrupt) (κ : Ring G) (x : Want G) (o : ∀ j ∈ peers i x, ∀ h ∈ κ j, j ≠ i ∧ (j ∈ G.corrupt ∨ (j, h.from i j) ∈ s)) :
    Only (Calm s) (wantPrim i K κ x) := by
  cases x with
  | ora | hash | pub | nonce | seeds => exact ⟨trivial, fun _ => trivial⟩
  | runKey j | tag j => exact calm_using K hi (o j (.head _)) rfl
  | check j v e => exact (calm_using K hi (o j (.head _)) (u := .echo j i v e) (pair_swap ..)).map _
  | expects v j => exact (calm_using K hi (o j (.head _)) (u := .mark .view j i v) (pair_swap ..)).map _
  | due v => exact (only_mapM _ fun j w => calm_using K hi (o j w) (u := .mark .view j i v) (pair_swap ..)).map _
  | deposit _ v => exact (only_mapM _ fun j w => (calm_using K hi (o j w) (u := .pad v (pairOf i j)) (duo_pad ..)).map _).map _
  | padded v | verdict v => exact ((only_mapM _ fun j w => (calm_using K hi (o j w) (u := .pad v (pairOf i j)) (duo_pad ..)).map _).map _).map _
  | close l v S last y =>
    refine (only_mapM _ fun j w => calm_using K hi (o j w) (u := .mark l i j v) rfl).bind fun _ =>
      (only_mapM _ fun j w => calm_using K hi (o j w) (u := .mark l j i v) (pair_swap ..)).bind fun _ => ?_
    cases last
    · exact ⟨trivial, fun _ => trivial⟩
    · exact (only_mapM _ fun _ _ => by exact ⟨trivial, fun _ => trivial⟩).bind fun _ => ⟨trivial, fun _ => trivial⟩
theorem safe (K : Keys G) (p : Served G α) : ∀ own kn l s m, Law.Calls Svc.bad p 0 → Owned p own → (∀ y ∈ own, y.2 ∈ s) → (∀ y ∈ kn, y.2 ∈ m) → Told l m →
    Safe ((p.serve thinning (K, kn) >>= fun r => pure r.1).serve learning l >>= fun r => pure r.1) s m := by
  induction p with
  | ret a => intros; trivial
  | draw q k ih => exact fun own kn l s m c o a b t y hy => ih y own kn l s m (c y hy) (o y hy) a b t
  | ask x k ih =>
    intro own kn l s m c o a b t
    have nb : ¬ x.bad := by simpa using c.1
    have c' (r) : Law.Calls Svc.bad (k r) 0 := by simpa using c.2 r
    have plain (q : Prims G x.Ans) (e : thinning x (K, kn) = (·, K, kn) <$> q) (w : Only (Calm s) q) (o : ∀ r, Owned (k r) own) :
        Safe (((Prog.ask x k).serve thinning (K, kn) >>= fun r => pure r.1).serve learning l >>= fun r => pure r.1) s m := by
      show Safe (Prog.serve learning ((thinning x (K, kn) >>= _) >>= _) l >>= _) s m
      rw [e, bind_map_left, LawfulMonad.bind_assoc, serve_bind', LawfulMonad.bind_assoc]
      exact calm t w fun r => ih r own kn l s m (c' r) (o r) a b t
    cases x with
    | ora z => exact plain (prim (.ora z)) rfl ⟨trivial, fun _ => trivial⟩ o
    | side z => exact plain (prim (.side z)) rfl ⟨trivial, fun _ => trivial⟩ o
    | ask z => exact plain (prim (.ask z)) rfl ⟨trivial, fun _ => trivial⟩ o
    | more z => exact plain (prim (.more z)) rfl ⟨trivial, fun _ => trivial⟩ o
    | key | hedge => exact plain (pure _) rfl trivial o
    | kem w x =>
      cases x with
      | encaps j y =>
        exact fun r => ih r own ((w, j, r) :: kn) l s ((j, r) :: m) (c' r) (o r) a
          (List.forall_mem_cons.2 ⟨.head _, fun y u => .tail _ (b y u)⟩) (fun y u => (t y u).imp_right (.tail _))
      | secret j y =>
        by_cases u : w = some j ∨ (w, j, y) ∈ kn
        swap; · exact plain (pure 0) (if_neg u) trivial o
        show Safe (Prog.serve learning ((thinning _ (K, kn) >>= _) >>= _) l >>= _) s m
        rw [thinning, if_pos u]
        refine fun r => ih r own kn _ s m (c' r) (o r) a b (List.forall_mem_cons.2 ⟨u.imp (fun e => ?_) (b _), t⟩)
        subst e; simpa [Svc.bad] using nb
    | wish i x =>
      have hi : i ∉ G.corrupt := by simpa [Svc.bad] using nb
      cases x with
      | old κ x => exact plain _ rfl (calm_want K hi κ x fun j u h w => (o.1 j u h w).imp_right (Or.imp_right (a _))) o.2
      | cts | context | cohort => exact plain _ rfl ⟨trivial, fun _ => trivial⟩ o
      | wide => exact plain _ rfl ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩ o
      | flow j h rid out => exact plain _ rfl ((calm_using K hi (fun h' w => (o.1 h' w).imp_right (Or.imp_right (a _))) (u := .run rid (pairOf i j)) rfl).bind fun _ => ⟨trivial, fun _ =>
          (calm_locking K hi (fun h' w => (o.1 h' w).imp_right (Or.imp_right (a _))) (u := .inl (.pad rid _)) (by cases out; exacts [pair_swap .., rfl])).bind fun _ => trivial⟩) o.2
      | send u w j => exact fun r => ih r _ kn l _ m (c' r) (o r) (List.forall_mem_cons.2 ⟨.head _, fun y u => .tail _ (a y u)⟩) b t
theorem keptSafe : KeptSafe := fun G B c o => by
  rw [tell_run, thin_run]
  exact fun K _ => safe K (B ()) [] [] [] [] [] c o nofun nofun nofun
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Halves
