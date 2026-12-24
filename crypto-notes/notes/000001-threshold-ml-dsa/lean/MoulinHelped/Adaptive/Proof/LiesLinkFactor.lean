import MoulinHelped.Adaptive.Proof.LiesBase
/-! # The game with a buffer as a program over the box, for payoffs that read the formed messages -/
open Common.Hop MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief
open scoped ENNReal
variable {G : Setup} {α : Type}

theorem eager_marks (pay : α → Marks G → ℝ≥0∞) (A : Caller G α) (R : Ruled (fun l x => Ok l x ∧ Brief.Sums l x) A []) :
    Hop.val boxE (fun a b => pay a b.marks) A {} = Hop.val middle (fun a t => pay a t.1.marks) A ({}, []) := by
  refine Eq.trans ?_ (val_family_eq (h := boxE) (fin := fun a b => pay a b.marks) (fun t => (kern t.2).map (lift t.1.marks)) (fun _ _ => True)
    (fun a _ t _ => (Up.mean_map ..).trans (Up.mean_const _ (pay a t.1.marks))) (fun l t x _ o r hr => ⟨?_, trivial⟩)
    (fun l t x F _ o => ?_) A [] _ R trivial)
  · simp only [kern, Up.mean_map, Up.mean_pure]; rfl
  · rcases x with no | c
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
    · exact fits_middle o.1 r hr
  · rcases x with no | c
    · simp only [boxE, eager, middle, Up.mean_map, Up.mean_pure', Up.mean_const]
    have last (f) : (lift t.1.marks f).last c = t.1.last c := rfl
    simp only [boxE, eager, middle, Up.mean_map, last]
    split_ifs with h
    swap
    · simp only [Up.mean_pure']
    simp only [Up.mean_map]
    refine Eq.trans (Up.mean_congr _ fun f _ => ?_) (avg_redraw (H := Brief.honest c.dg) t.2 c.dg c.seat fun p f =>
      let y := c.own + nth p + c.named
      F (some (c.shown y), lift (update t.1.marks c.seat (update (t.1.marks c.seat) c.dg (some y))) f))
    have put (π : Table G) : Box.formed c { lift t.1.marks f with
        pads := update (lift t.1.marks f).pads c.dg (some fun j => padOver j (Brief.honest c.dg) (fun i => (π j i, π i j)) .online) }
        (c.own + padOver c.seat (Brief.honest c.dg) (fun i => (π c.seat i, π i c.seat)) .online + c.named) =
        let y := c.own + nth (pad π (Brief.honest c.dg) c.seat) + c.named
        (some (c.shown y), lift (update t.1.marks c.seat (update (t.1.marks c.seat) c.dg (some y))) (update f c.dg (some π))) := by
      rw [padOver_eq π o.1.1.seat.1]
      refine Prod.ext rfl ?_
      simp only [Box.formed, lift, Box.mk.injEq, and_true]
      funext d
      by_cases e : d = c.dg
      · subst e; simp only [update_self, Option.map_some]
      · simp only [update_of_ne e]
    rcases e : f c.dg with _ | π
    · simp only [lift, e, Option.map_none, Option.elim_none, Up.mean_map, Option.getD_none]
      exact Up.mean_congr _ fun π _ => congrArg F (put π)
    · simp only [lift, e, Option.map_some, Option.elim_some, Up.mean_pure', Option.getD_some, Up.mean_const]
      exact congrArg F (put π)
theorem lazy_marks (pay : α → Marks G → ℝ≥0∞) (A : Caller G α) (R : Ruled (fun l x => Ok l x ∧ Brief.Sums l x) A []) :
    Hop.val boxL (fun a b => pay a b.marks) A {} = Hop.val middle (fun a t => pay a t.1.marks) A ({}, []) := by
  refine Eq.trans ?_ (val_family_eq (h := boxL) (fin := fun a b => pay a b.marks) (fun t => .pure t.1) Brief.Kept
    (fun _ _ _ _ => Up.mean_pure ..) (fun l t x K o r hr => ?_) (fun l t x F K o => ?_) A [] _ R
    ⟨trivial, fun j d => by simp [Sent], fun d j => by simp [Sent, look], nofun⟩)
  · rw [Up.mean_pure]
  · rcases x with no | c
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨rfl, ⟨o.1, K.good⟩, fun j d => (K.marked j d).trans sent_open.symm, fun d j => (K.read d j).trans sent_open.symm,
        fun x hx => K.sent x ((List.mem_cons.1 hx).resolve_left nofun)⟩
    refine ⟨fits_middle o.1 r hr, ?_⟩
    rw [middle] at hr
    split_ifs at hr
    · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact K.send o.1 b
    · rw [(PMF.mem_support_pure_iff ..).1 hr]
      exact ⟨⟨o.1, K.good⟩, fun j d => (K.marked j d).trans (by simp [sent_cons]), fun d j => (K.read d j).trans (by simp [sent_cons]),
        fun x hx => K.sent x ((List.mem_cons.1 hx).resolve_left nofun)⟩
  · rcases x with no | c
    · simp only [boxL, Brief.lazy, middle, Up.mean_map, Up.mean_pure]
    simp only [boxL, Brief.lazy, middle, Up.mean_pure]
    split_ifs with h
    swap
    · simp only [Up.mean_pure']
    simp only [Up.mean_map]
    have sends (u : Vals) : t.1.sends c u 0 = t.1.puts c
      (if t.1.Last c then c.all + 0 - ∑ j ∈ (Brief.honest c.dg).erase c.seat, (t.1.pads c.dg).getD 0 j else u) := rfl
    have mine : c.seat ∉ (look t.2 c.dg).1 := fun e => o.1.fresh ((K.read _ _).1 e)
    simp only [sends]
    by_cases L : t.1.Last c
    · simp only [if_pos L, Up.mean_const]
      refine (Up.mean_const _ _).symm.trans (Up.mean_congr _ fun b _ => congrArg (fun y => F (t.1.puts c y)) ?_)
      have all := K.marked.last.1 L
      have : Nonempty (Call G) := ⟨c⟩
      choose! x hx using all
      have h0 := sum_pad (H := Brief.honest c.dg) (merge (look t.2 c.dg).1 (look t.2 c.dg).2 b)
      rw [← add_sum_erase _ _ o.1.1.seat.1, sum_congr rfl fun j hj => pad_merge _ _ ((K.read _ _).2 ⟨x j, hx j hj⟩)] at h0
      rw [o.2.2 x hx, eq_neg_of_add_eq_zero_left h0, nth_neg, nth_sum, sum_congr rfl fun j hj => show (t.1.pads c.dg).getD 0 j =
        (x j).own + nth (pad (look t.2 c.dg).2 (Brief.honest c.dg) j) by
          have := K.sent _ (hx j hj).1; rwa [(hx j hj).2.1, (hx j hj).2.2] at this, sum_add_distrib]
      abel
    · simp only [if_neg L]
      obtain ⟨z, hz, hn⟩ : ∃ z ∈ (Brief.honest c.dg).erase c.seat, ¬ Sent l z c.dg := by
        by_contra e; exact L (K.marked.last.2 fun z hz => not_not.1 fun n => e ⟨z, hz, n⟩)
      rw [avg_pad _ (mem_of_mem_erase hz) (ne_of_mem_erase hz) (fun e => hn ((K.read _ _).1 e)) mine
        fun p => F (t.1.puts c (c.own + nth p)), ← Up.mean_unif_add' (fun g : Fin (2 ^ 21) => c.own g) fun u => F (t.1.puts c (nth u))]
      exact Up.mean_congr _ fun p _ => by rw [nth_add, nth_cut, ← o.2.1]

open MoulinHelped.Adaptive.Gap MoulinHelped.Adaptive.Queue in
theorem factors : Factors := by
  intro G α g pay pay' A hG void void' seen
  have R := Queue.rules G α g false World.ideal A hG nofun
  refine Eq.trans ?_ ((eager_marks (fun r m => pay' r.1 r.2 m) _ R).trans (lazy_marks (fun r m => pay' r.1 r.2 m) _ R).symm)
  refine Eq.trans ?_ (val_caller g false World.ideal boxE (fun r b => pay' r.1 r.2 b.marks) A {}).symm
  have acts : Acts (G := G) g false State.padded boxE := acts_padded g
  refine val_eq_live (h := stepAt g (fun _ => drawWideMask) State.padded World.ideal)
    (fun (y : Queue.Stage G) (y' : Queue.Stage G × Brief.Box G) => y.2.lost = false ∧ ∃ u v, y' = ((y.1, bleached y.2 v), boxOf y.2.s u))
    (·.2.lost = true) (·.1.2.lost = true) (val_dead _ (fun a y d => void a _ d) (stepAt_lost _))
    (val_dead _ (fun a y d => void' a _ _ d) (kernel_lost false _ boxE)) ?_ ?_ A _ _ ⟨rfl, 0, [], rfl⟩
  · rintro a ⟨w, h⟩ _ ⟨l, u, v, rfl⟩
    exact seen a w h v l
  rintro x ⟨w, h⟩ _ F F' ⟨l, u, v, rfl⟩ dead dead' rel
  replace l : h.lost = false := l
  have l' : (bleached h v).lost = false := l
  rw [Queue.stepAt_eq, Queue.kernel_eq, Up.mean_bind, Up.mean_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [Queue.restOn, Up.mean_map]
  cases y with
  | said r w' => exact (Up.mean_pure ..).trans (Eq.symm ((ret_mean ..).trans (rel r (w', h) _ ⟨l, u, v, rfl⟩).symm))
  | late y f =>
    simp only [Queue.rest, Queue.restAt, l', Bool.false_eq_true, if_false]
    rw [lawWith_map, Up.mean_map, Up.mean_map]
    exact Queue.after_eq acts y u v _ _ fun r h₁ e => rel _ (w, h₁) _ ⟨e.trans l, u, v, rfl⟩
  | pass w' a κ f =>
    simp only [Queue.rest, Queue.restAt, l']
    rcases a.transcript.sid with _ | I
    · exact (Up.mean_pure ..).trans (Eq.symm ((ret_mean ..).trans (rel _ (w', h) _ ⟨l, u, v, rfl⟩).symm))
    simp only [Option.elim, Bool.false_eq_true, false_or]
    by_cases c : (w'.committed.lookup I).isSome
    · rw [if_pos c, if_pos c]
      exact (Up.mean_pure ..).trans (Eq.symm ((ret_mean ..).trans (rel _ (w', queue h _) _ ⟨l, u, v, rfl⟩).symm))
    rw [if_neg c, if_neg c]
    by_cases sd : w'.Sound Task.plan a.transcript
    · rw [if_pos sd, if_neg (not_not.2 sd)]
      refine Eq.symm ((Up.mean_bind ..).trans ((Up.mean_congr _ fun e he => ?_).trans (Up.mean_const ..)))
      obtain ⟨u', rfl⟩ := opens_eager _ _ e he
      rw [lawWith_sample, Up.mean_map, Up.mean_map, Up.mean_map]
      exact congrArg _ (funext fun o => (rel _ (w'.with I o, queue h _) _ ⟨l, u', v, rfl⟩).symm)
    · rw [if_neg sd, if_pos sd]
      exact (Up.mean_pure ..).trans ((dead _ _ rfl).trans ((ret_mean ..).trans (dead' _ _ rfl)).symm)
end MoulinHelped.Adaptive.Liar
