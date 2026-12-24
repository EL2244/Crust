import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvKeeps
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellJoinVal
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {S : Kept T}
theorem still_verdict {Q : Type} {R : Q → Type} {hash : Bytes → Prog Q R Out} (h : ∀ y, NoDraw (hash y)) (c k l ctx M a b) :
    NoDraw (verdict T c hash k l ctx M a b) := by
  have r (msg s) : NoDraw (recompute hash k msg s) :=
    noDraw_bind (noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial) fun _ => noDraw_bind (h _) fun _ => trivial
  have p (msg y) : NoDraw (pointOf hash k msg y) := by
    unfold pointOf
    cases Strong.sigDecode y with
    | none => trivial
    | some s => exact noDraw_bind (noDraw_bind (r ..) fun _ => noDraw_bind (h _) fun _ => trivial) fun _ => noDraw_bind (r ..) fun _ => trivial
  exact noDraw_bind (p ..) fun _ => noDraw_bind (p ..) fun _ => trivial
theorem last_eq (c : Win) (f : Forgery G) (s : State T) : raise ((game T c).last f s) = s.description.elim (pure false) fun p =>
    (check p f.recoveryData).run >>= fun y => y.elim (pure false) fun g =>
      verdict T c (fun y => call (Ora.f y)) g.pk (Rime.under s.log g.gid) f.ctx f.msg f.first f.second := raise_lower _
theorem still_ending (c : Win) (f : Forgery G) (s : Now T) : NoDraw (ending c f s) := by
  have b {α} {p : X T α} (h : NoDraw p) : NoDraw (p.via base) := noDraw_via h fun _ => noDraw_call _
  refine noDraw_bind ?_ fun _ => noDraw_bind (b ?_) fun _ => noDraw_bind (b ?_) fun _ => trivial
  · unfold found; cases s.2.forged
    · refine noDraw_map _ (b ?_); cases s.1.description; trivial; exact plain_noDraw (pl_seals ..)
    · trivial
  · rw [last_eq]; cases s.1.description; trivial
    exact noDraw_bind (plain_noDraw (pl_check ..)) fun | none => trivial | some _ => still_verdict (fun _ => noDraw_call _) ..
  · cases s.1.description; trivial; exact plain_noDraw (pl_check ..)
def ended (g : (z : Ora T ⊕ Cell G) → Below T z) (c : Win) (f : Forgery G) (S : Kept T) : Ending × Seen (Below T) :=
  Hop.eval g ((ending c f S.1).serve (logger watch) S.2)
theorem ended_inv (h : Inv g S) (c f) : Inv g (S.1, (ended g c f S).2) ∧ Ext S (S.1, (ended g c f S).2) := by
  rw [ended, eval_logger]; exact h.quiet (List.subset_append_right ..) (True'.add h.log _) id rfl
theorem ended_win (h : Inv g S) {c f} (w : (ended g c f S).1.win) (n : ¬ (ended g c f S).1.forged) (a : Apart mark (ended g c f S).2) :
    S.1.2.forged = none ∧ ∃ p, S.1.1.description = some p ∧ Checks (plainly g) p f.recoveryData ∧ (ended g c f S).1.gid = some (gidOf (plainly g) p f.recoveryData.view f.recoveryData.publicValues) ∧
    ∀ j, Honest j → ∃ (m : ℕ) (q : Past G), S.1.2.past[m]? = some q ∧ q.i = j ∧
      Sealed S.1 m (gidOf (plainly g) p f.recoveryData.view f.recoveryData.publicValues) f.recoveryData.view f.recoveryData.publicValues (f.recoveryData.certifications j).1 := by
  rw [ended, eval_logger] at w n a ⊢
  simp only [ending, eval_bind, eval_pure, eval_plainly, last_eq, asked_bind] at w n a ⊢
  cases fo : S.1.2.forged with
  | some y => simp [found, fo] at n
  | none =>
  cases hp : S.1.1.description with
  | none => rw [hp] at w; cases w
  | some p =>
  simp only [hp, Option.elim_some, eval_bind, eval_check] at w a ⊢
  have k : Checks (plainly g) p f.recoveryData := by by_contra k; rw [if_neg k] at w; cases w
  simp only [found, fo, hp, Option.elim_none, Option.elim_some, eval_map, eval_plainly, asked_map] at n a
  refine ⟨trivial, p, rfl, k, by rw [if_pos k]; rfl, fun j hj => certified h hp (List.subset_append_right ..) a
    (fun y m => List.mem_append_left _ (List.map_subset _ (List.filter_subset _ (List.subset_append_right ..)) m)) (by simpa using n) k hj⟩
theorem mine_seat {r m} {s : Now T} (h : mineOf r s = some m) : s.2.past[m]?.map (·.i) = some G.W.h := by
  simpa using (List.mem_filter.1 (List.mem_of_getElem? h)).2
theorem mine_of (h : Inv g S) {m : ℕ} {q : Past G} (e : S.1.2.past[m]? = some q) (i : q.i = G.W.h) : ∃ r < G.W.qG, mineOf r S.1 = some m := by
  obtain ⟨r, hr⟩ := List.getElem?_of_mem (List.mem_filter.2 ⟨List.mem_range.2 (List.getElem?_eq_some_iff.1 e).1,
    (by simp [e, i] : decide (S.1.2.past[m]?.map (·.i) = some G.W.h) = true)⟩ :
    m ∈ (List.range S.1.2.past.length).filter fun m => (S.1.2.past[m]?.map (·.i)) = some G.W.h)
  refine ⟨r, (List.getElem?_eq_some_iff.1 hr).1.trans_le (le_of_eq_of_le ?_ h.caps.2), hr⟩
  have k := congrArg (List.countP (· = G.W.h)) h.seats
  simp only [List.countP_map] at k
  refine Eq.trans ?_ k
  have (l : List (Past G)) : l = (List.range l.length).filterMap (l[·]?) := List.ext_getElem? fun n => by
    rw [show (List.range l.length).filterMap (l[·]?) = l from by
      induction l using List.reverseRecOn with
      | nil => rfl
      | append_singleton l a ih =>
        rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append, List.filterMap_congr (g := (l[·]?))
          fun k hk => List.getElem?_append_left (List.mem_range.1 hk), ih]; simp]
  rw [← List.countP_eq_length_filter]
  conv_rhs => rw [this S.1.2.past, List.countP_filterMap]
  exact List.countP_congr fun k _ => by cases S.1.2.past[k]? <;> simp
theorem fine_of_event (h : Inv g S) {r c f} (e : Event r (ended g c f S).1 S.1) (a : Apart mark (ended g c f S).2) :
    ∃ F, Ext S F ∧ Inv g F ∧ Fine r F := by
  refine ⟨_, (ended_inv h c f).2, (ended_inv h c f).1, a, ?_⟩
  unfold Event at e
  split_ifs at e ⊢
  · exact e.symm
  obtain ⟨w, n, t, m, hm, gid, hg, V, P, b, s⟩ := e
  obtain ⟨fo, p, -, -, k, all⟩ := ended_win h w n a
  cases k.symm.trans hg
  choose ms q x y z using all
  refine ⟨fo, t, fun j => if j = G.W.h then m else if hj : Honest j then ms j hj else 0, gidOf (plainly g) p f.recoveryData.view f.recoveryData.publicValues, by simp only [if_true]; exact hm, fun j hj => ?_⟩
  by_cases k : j = G.W.h
  · simp only [k, if_true]; exact ⟨mine_seat hm, V, P, b, s⟩
  · simp only [k, if_false, dif_pos hj]; exact ⟨by rw [x, Option.map_some, y], _, _, _, z j hj⟩
theorem fines : Fines := fun _ _ c _ _ _ g r f S _ h n d => by
  rw [leftLast, fixed_eval g (noDraw_map _ (noDraw_logged (still_ending ..) _)), eval_map] at n
  obtain ⟨e, a⟩ := of_decide_eq_true (by_contra fun k => n (PMF.pure_apply_of_ne _ _ (Ne.symm k)))
  obtain ⟨F, x, y, z⟩ := fine_of_event (c := c) (f := f) h e a
  exact d F x y z
theorem strays : Strays := by
  intro G T c C' ld w A fit
  have := fit.count
  have : ∀ z, Countable (Below T z) := by
    rintro ((x | _ | _ | _) | x)
    · cases x <;> first | infer_instance | (rename_i x; cases x <;> infer_instance)
    · infer_instance
    · infer_instance
    · infer_instance
    cases x <;> first | infer_instance | (rename_i x; cases x <;> infer_instance) | (rename_i st _; cases st <;> infer_instance)
  have e : (apart T c Stray).chance A = (Game.on (laws Ora.law Cell.law) (V := Below T)
      ((fun y => (y.1.1, y.1.2, y.2)) <$> (opening T).serve (logger watch) []) left fun f S => (fun r => decide (r.1 ∧ Apart mark r.2)) <$>
        ((fun e => decide (Stray e S.1)) <$> ending c f S.1).serve (logger watch) S.2).chance A := by
    unfold apart Game.logged noted Game.on left
    simp only [raise_lower]
    congr 2; funext f s; congr 3; funext r; congr
  rw [e, chance_on]
  refine (ENNReal.toReal_eq_zero_iff _).2 (.inl (le_antisymm ?_ zero_le))
  refine (lazy_le _ _ (pure false) (pure false) 0 0 fun g => le_trans (b := 0) ?_ zero_le).trans (by simp [lazy_pure])
  refine ((fixes _ _ _ _ _ _ _ (laws Ora.law Cell.law) _ _ _ A).1 g).trans_le ?_
  rw [fixed_map]
  refine (avg_le_avg (F' := fun _ => 0) fun y hy => ?_).trans (avg_const ..).le
  obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  refine (val_le_rel (h' := fun x S => fixed g (left x S)) (fin' := fun _ _ => 0) (fun S S' => Inv g S ∧ S = S') ?_ ?_ _ _ _
    ⟨inv_opening y' hy', rfl⟩).trans (avg_const ..).le
  · rintro f S _ ⟨h, rfl⟩
    rw [fixed_eval g (noDraw_map _ (noDraw_logged (noDraw_map _ (still_ending ..)) _)), eval_map, eval_logger, eval_map, asked_map]
    refine le_of_eq ((PMF.pure_apply_of_ne _ _ fun k => ?_))
    obtain ⟨k, a⟩ := of_decide_eq_true k.symm
    obtain ⟨u, n, k⟩ := of_decide_eq_true k
    have y : ended g c f S = _ := eval_logger ..
    obtain ⟨-, p, -, -, x, all⟩ := ended_win (c := c) (f := f) h (by rw [y]; exact u) (by rw [y]; exact n) (by rw [y]; exact a)
    obtain ⟨m, q, e, i, s⟩ := all _ fit.honest
    obtain ⟨r, hr, e'⟩ := mine_of h e i
    exact k r hr m e' _ (by rw [y] at x; exact x) _ _ _ s
  · rintro x S _ F F' ⟨h, rfl⟩ k
    exact avg_le_avg fun y hy => k _ _ _ ⟨(inv_left fit x h y hy).1, rfl⟩
end Rime.Estimates.Repair.Still.Keygen.Shell
