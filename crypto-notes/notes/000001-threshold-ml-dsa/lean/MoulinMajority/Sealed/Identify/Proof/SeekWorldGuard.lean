import MoulinMajority.Sealed.Identify.Proof.SeekWorldBase
import MoulinMajority.Sealed.Proof.NodesLog
/-! # The guard does not act on the last step -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Seek
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions (types pairOf mine corruptPairs serve_bind' serve_nest pair_swap pair_opened lookup_keys mem_opened Open)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α β γ : Type} {D : Form G V}
open Guard (fine_hash fine_close fine_one fine_desk on_until replied nest_eq runs_seen mute_opening leaves_fixed leaves_both leaves_served countable_below AllPlaced)
variable (g : Tbl G)
def served (b : Bool) (p : Served G α) (s : Mid G) : α × Mid G := eval g (p.serve (mid b false) s)
theorem served_bind (b) (p : Served G α) (f : α → Served G β) (s) : served g b (p >>= f) s = served g b (f (served g b p s).1) (served g b p s).2 := by
  unfold served; rw [serve_bind']; exact eval_bind ..
theorem served_wish (b i) (x : Want G) (s) : served g b (wish i x) s = runs g b false i (want x) s := rfl
/-- The run without the guard meets Q, and the guard does not change it if it ends with no collision. -/
def Level (p : Served G α) (s : Mid G) (Q : α → Mid G → Prop) : Prop := let r := served g false p s
  Guard.Ext s r.2 ∧ Q r.1 r.2 ∧ (r.2.Apart → served g true p s = r)
variable {g} {s : Mid G} {Q : α → Mid G → Prop} {Q' : β → Mid G → Prop}
theorem Level.ret {a : α} (h : Q a s) : Level g (pure a) s Q := ⟨.rfl, h, fun _ => rfl⟩
theorem Level.bind {p : Served G α} {f : α → Served G β} (h : Level g p s Q) (h' : ∀ a s', Guard.Ext s s' → Q a s' → Level g (f a) s' Q') : Level g (p >>= f) s Q' := by
  obtain ⟨a, b, c⟩ := h' _ _ h.1 h.2.1
  unfold Level; simp only [served_bind]
  exact ⟨h.1.trans a, b, fun A => by rw [h.2.2 (Heard.Apart.mono A a.seen)]; exact c A⟩
theorem Level.wish {i} {x : Want G} {Q : x.Ans → Mid G → Prop} (h : Guard.Fine g i (want x) s Q) : Level g (wish i x) s Q := h
theorem Level.mapM {f : γ → Served G α} {I : Mid G → Prop} (keep : ∀ s s', Guard.Ext s s' → I s → I s') (l : List γ)
    (h : ∀ a ∈ l, ∀ s, I s → Level g (f a) s fun _ _ => True) (i : I s) : Level g (l.mapM f) s fun _ _ => True := by
  induction l generalizing s with
  | nil => exact .ret trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a (.head _) s i).bind fun _ s' e _ => (ih (fun b m => h b (.tail _ m)) (keep _ _ e i)).bind fun _ _ _ _ => .ret trivial
theorem even_hashes (i) (L : Traces G) : Level g (L.mapM fun x => wish i (.hash x.1)) s fun y s' => y = L.map (·.2) → heard L ⊆ s'.seen := by
  induction L generalizing s with
  | nil => exact .ret fun _ => List.nil_subset _
  | cons a L ih =>
    rw [List.mapM_cons]
    refine (Level.wish (fine_hash a.1)).bind fun y s' _ m => ih.bind fun l s'' e u => .ret fun q => ?_
    obtain ⟨q₁, q₂⟩ := List.cons.inj q
    subst q₁
    exact List.cons_subset.2 ⟨e.seen m, u q₂⟩
theorem Named.grow {H H' : Heard G} {l v S} (h : Named H l v S) (u : H ⊆ H') : Named H' l v S :=
  h.imp (fun ⟨e, t, n, r, f, p, c, e'⟩ => ⟨e, t, n, r, f, p, c.mono u, e'⟩) fun ⟨e, t, n, c, e'⟩ => ⟨e, t, n, u c, e'⟩
theorem even_tested (f : Guard.Fair s) (R L) : Level g (tested R L) s fun _ _ => True := by
  unfold tested; dsimp only
  split
  · exact .ret trivial
  split_ifs with fair
  swap; · exact .ret trivial
  refine (even_hashes _ L).bind fun y s₁ e u => ?_
  split_ifs with q
  swap; · exact .ret trivial
  refine (Level.mapM (I := fun s => Guard.Fair s ∧ heard L ⊆ s.seen) (fun _ _ e i => ⟨e.fair i.1, List.Subset.trans i.2 e.seen⟩) _
    (fun x m s i => Level.bind (.wish (fine_close i.1 ((fair x m).2.2.1.grow i.2))) fun _ _ _ _ => .ret trivial) ⟨e.fair f, u q⟩).bind fun Z _ _ _ => ?_
  refine Level.bind (Level.mapM (I := fun _ => True) (fun _ _ _ _ => trivial) _ (fun z _ _ _ => ?_) trivial) fun _ _ _ _ => .ret trivial
  refine (Level.mapM (I := fun _ => True) (fun _ _ _ _ => trivial) _ (fun j _ _ _ => ?_) trivial).bind fun _ _ _ _ =>
    Level.bind (.wish (fine_one rfl)) fun _ _ _ _ => .ret trivial
  unfold tagOf; dsimp only; split_ifs
  exacts [Level.wish (fine_one rfl), .ret trivial]
theorem noDraw_mid (b) (x : Svc G) (s : Mid G) : NoDraw (mid b false x s) := by
  cases x with
  | want i x => exact noDraw_want ..
  | ask x => exact noDraw_map _ (noDraw_ask ..)
  | ora | side => exact fun _ => trivial
  | key | hedge => trivial
theorem fixed_tested (b R L) (s : Mid G) : fixed g ((tested R L).serve (mid b false) s) = .pure (served g b (tested R L) s) :=
  fixed_eval g (noDraw_serve (noDraw_tested R L) (noDraw_mid b) s)
theorem seen_grows (b) (p : Served G α) (s : Mid G) : Leaves (fun r => s.seen ⊆ r.2.seen) (p.serve (mid b false) s) :=
  Hop.leaves_serve (mid b false) (Inv := fun s' => s.seen ⊆ s'.seen) (fun x s' u => by
    have keep {δ : Type} (q : Low G δ) {f : δ → x.Ans × Mid G} (e : ∀ a, s'.seen ⊆ (f a).2.seen) : Leaves (fun r => s.seen ⊆ r.2.seen) (f <$> q) :=
      Rule.leaves_bind (Rule.leaves_true q) fun a _ => List.Subset.trans u (e a)
    cases x with
    | ora | side => exact fun _ => u
    | key | hedge => exact u
    | ask x => exact keep _ fun _ => List.Subset.refl _
    | want i x =>
      cases x with
      | ora => exact fun _ => u
      | hash | nonce => exact keep _ fun _ => List.subset_cons_self ..
      | pub | seeds | runKey | tag => exact keep _ fun _ => List.Subset.refl _
      | check | due | expects => simp only [mid, Mid.want]; split; all_goals first | exact u | exact keep _ fun _ => List.Subset.refl _
      | close =>
        simp only [mid, Mid.want]; split
        exacts [u, leaves_imp (keeps_close ..).1 fun _ e => e ▸ u]) p s (List.Subset.refl _)
theorem step_inv (x : Threshold.Move (layered D)) (s : Seats D × Mid G) (i : Guard.Inv s) :
    Guard.Inv (replied g false x s).2 ∧ ((replied g false x s).2.2.Apart → replied g true x s = replied g false x s) := by
  rcases x with (_ | _) | ⟨j, run, x⟩ | _ | ⟨_, x⟩
  · exact ⟨i, fun _ => rfl⟩
  · exact ⟨i, fun _ => rfl⟩
  rotate_left
  · exact ⟨i, fun _ => rfl⟩
  · exact x.elim
  simp only [replied]
  split
  swap; · exact ⟨i, fun _ => rfl⟩
  obtain ⟨e, p, u⟩ := fine_desk (g := g) (D := D) (l := mine s.1.recs j) i.1 (i.2 j) x
  refine ⟨⟨e.fair i.1, fun k => ?_⟩, fun c => by rw [u c]⟩
  by_cases c : k = j
  · subst c; simpa only [update_self] using p
  · simp only [update_of_ne c]; exact fun q a m => (i.2 k q a m).mono e
theorem guards : Guards := fun G V α D A => by
  have := countable_below (G := G)
  rw [logged, guarded, staged, staged, testing_on, testing_on]
  simp only [(mute_opening.serve _).1]
  have first : Leaves (fun y : Start D × Seats D × Mid G => Guard.Inv y.2) (((fun K => ((), ({ keys := K } : Mid G))) <$> sample (unif (Keys G)) : Low G _) >>= fun y =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (opening' D).serve (mid false false) y.2) := by
    refine Rule.leaves_bind (P := fun y : Unit × Mid G => y.2.formed = []) (fun _ => by exact rfl) fun y e => Rule.leaves_bind
      (P := fun r => r.2 = y.2 ∧ r.1.2.desk = fun _ => {}) ?_ fun r u => ⟨fun _ m => (by rw [show _ = y.2 from u.1, e] at m; cases m), fun i => by show AllPlaced (r.1.2.desk i) _ _; rw [u.2]; exact nofun⟩
    exact leaves_both (mute_opening.serve _).2 (leaves_served (P := fun r : Start D × Seats D => r.2.desk = fun _ => {}) (Rule.leaves_bind (Rule.leaves_true _) fun _ _ =>
      Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => by exact rfl) _ _)
  refine le_trans (on_le _ (fun _ s t => s = t ∧ Guard.Inv s) (fun g F F' h => avg_le_avg fun y m => h _ _ _ ⟨rfl, leaves_fixed first y m⟩)
    (fun g x s t F F' e h => ?_) (fun g a s t e => ?_) A) (on_until (h := Law.nest moving' (mid false false)) Guard.Inv (fun s => ¬ s.2.Apart) (fun g x s b r m => ?_) (fun g f s b => ?_) (fun g x s i => ?_) first A)
  · obtain ⟨rfl, i⟩ := e
    rw [nest_eq]; exact (avg_pure ..).trans_le ((h _ _ _ ⟨rfl, (step_inv x s i).1⟩).trans_eq (avg_pure ..).symm)
  · obtain ⟨rfl, i⟩ := e
    rw [fixed_bind, fixed_bind, fixed_tested, fixed_tested, PMF.pure_bind, PMF.pure_bind]
    by_cases u : (served g false (tested a.1.2 a.2) s.2).2.Apart
    · rw [(even_tested i.1 _ _).2.2 u]
    · exact le_of_eq_of_le (by simp [u]) zero_le
  · rw [nest_eq, PMF.mem_support_pure_iff] at m
    subst m
    refine fun u => b (Heard.Apart.mono u ?_)
    rcases x with (_ | _) | _ | _ | ⟨_, x⟩
    · exact List.Subset.refl _
    · exact List.Subset.refl _
    · rw [replied]; split
      exacts [runs_seen .., List.Subset.refl _]
    · exact List.Subset.refl _
    · exact x.elim
  · rw [fixed_bind, bind_true]
    refine le_antisymm ((avg_le_avg fun r m => ?_).trans (avg_const _ 0).le) zero_le
    have : ¬ r.2.Apart := fun u => b (Heard.Apart.mono u (leaves_fixed (seen_grows ..) r m))
    simp [this]
  · exact ⟨_, nest_eq .., (step_inv x s i).1, fun c => by rw [nest_eq, (step_inv x s i).2 (not_not.1 c)]⟩
end MoulinMajority.Sealed.Identify.Seek
