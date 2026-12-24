-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.BoxPads`.
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxBase
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxPadsBase
open Common.Hop MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Brief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α : Type} {l : Trail G} {c : Call G}

def Box.puts (c : Call G) (b : Box G) (y : Vals) : Option Vals × Box G :=
  Box.formed c { b with
    pads := update b.pads c.dg (some (update ((b.pads c.dg).getD 0) c.seat y))
    notes := if b.Last c then update b.notes c.dg (c.true' + 0) else b.notes } (y + c.named)
def middle : Hosts G (Box G × Drawn G)
  | .inl no, t => (unif Guards).map fun u => (none, { t.1 with guards := update t.1.guards no (nth u) }, t.2)
  | .inr c, t => if c.holds (t.1.last c) then (unif (Table G)).map fun b =>
      let π := merge (look t.2 c.dg).1 (look t.2 c.dg).2 b; let r := t.1.puts c (c.own + nth (pad π (honest c.dg) c.seat))
      (r.1, r.2, (c.dg, insert c.seat (look t.2 c.dg).1, π) :: t.2)
    else pure (none, t)
def lift (m : Party G → Transcript G → Option Vals) (f : Transcript G → Option (Table G)) : Box G where
  pads d := (f d).map fun π j => padOver j (honest d) (fun i => (π j i, π i j)) .online
  marks := m
theorem fits_middle (o : Ok l (.inr c)) {t} : ∀ r ∈ (middle (.inr c) t).support, Fits (.inr c) r.1 := by
  intro r hr k
  rw [middle, if_pos (by rw [o.1.holds, if_pos k]; trivial), PMF.mem_support_map_iff] at hr
  obtain ⟨_, -, rfl⟩ := hr; rfl
theorem eager_middle (pay : α → ℝ≥0∞) (A : Caller G α) (R : Ruled (fun l x => Ok l x ∧ Sums l x) A []) :
    worth boxE pay A = Hop.val middle (fun a _ => pay a) A ({}, []) := by
  refine Eq.trans ?_ (val_family_eq (h := boxE) (fin := fun a _ => pay a) (fun t => (kern t.2).map (lift t.1.marks)) (fun _ _ => True)
    (fun _ _ _ _ => Up.mean_const _ _) (fun l t x _ o r hr => ⟨?_, trivial⟩) (fun l t x F _ o => ?_) A [] _ R trivial)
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
    refine Eq.trans (Up.mean_congr _ fun f _ => ?_) (avg_redraw (H := honest c.dg) t.2 c.dg c.seat fun p f =>
      let y := c.own + nth p + c.named
      F (some (c.shown y), lift (update t.1.marks c.seat (update (t.1.marks c.seat) c.dg (some y))) f))
    have put (π : Table G) : Box.formed c { lift t.1.marks f with
        pads := update (lift t.1.marks f).pads c.dg (some fun j => padOver j (honest c.dg) (fun i => (π j i, π i j)) .online) }
        (c.own + padOver c.seat (honest c.dg) (fun i => (π c.seat i, π i c.seat)) .online + c.named) =
        let y := c.own + nth (pad π (honest c.dg) c.seat) + c.named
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

structure Kept (l : Trail G) (t : Box G × Drawn G) : Prop where
  good : Good l
  marked : Marked l t.1
  read : ∀ d j, j ∈ (look t.2 d).1 ↔ Sent l j d
  sent : ∀ x : Call G, (.inr x, true) ∈ l → (t.1.pads x.dg).getD 0 x.seat = x.own + nth (pad (look t.2 x.dg).2 (honest x.dg) x.seat)
theorem Kept.send {t} (K : Kept l t) (o : Ok l (.inr c)) (b : Table G) :
    let π := merge (look t.2 c.dg).1 (look t.2 c.dg).2 b
    Kept ((.inr c, true) :: l) ((t.1.puts c (c.own + nth (pad π (honest c.dg) c.seat))).2, (c.dg, insert c.seat (look t.2 c.dg).1, π) :: t.2) := by
  intro π
  refine ⟨⟨o, K.good⟩, fun j d => ?_, fun d j => ?_, fun x hx => ?_⟩
  · rw [sent_cons, ← K.marked j d]
    simp only [Box.puts, Box.formed]
    by_cases e : j = c.seat
    · subst e
      by_cases e' : d = c.dg
      · subst e'; simp
      · simp [update_of_ne e', Ne.symm e']
    · simp [update_of_ne e, Ne.symm e]
  · rw [sent_cons, ← K.read d j, look_cons]
    split_ifs with e
    · subst e; simp [eq_comm]
    · simp [e]
  · simp only [Box.puts, Box.formed, look_cons]
    rcases List.mem_cons.1 hx with e | hx
    · cases e; simp
    by_cases e : c.dg = x.dg
    · have ne : x.seat ≠ c.seat := fun e' => o.fresh ⟨x, hx, e', e.symm⟩
      rw [if_pos e, ← e, update_self, Option.getD_some, update_of_ne ne, e, K.sent x hx]
      have : x.seat ∈ (look t.2 c.dg).1 := (K.read _ _).2 ⟨x, hx, rfl, e.symm⟩
      rw [pad_merge _ _ this, e]
    · rw [if_neg e, update_of_ne (Ne.symm e), K.sent x hx]
theorem lazy_middle (pay : α → ℝ≥0∞) (A : Caller G α) (R : Ruled (fun l x => Ok l x ∧ Sums l x) A []) :
    worth boxL pay A = Hop.val middle (fun a _ => pay a) A ({}, []) := by
  refine Eq.trans ?_ (val_family_eq (h := boxL) (fin := fun a _ => pay a) (fun t => .pure t.1) Kept
    (fun _ _ _ _ => Up.mean_const _ _) (fun l t x K o r hr => ?_) (fun l t x F K o => ?_) A [] _ R
    ⟨trivial, fun j d => by simp [Sent], fun d j => by simp [Sent, look], nofun⟩)
  · rw [Up.mean_pure]; rfl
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
    · simp only [boxL, lazy, middle, Up.mean_map, Up.mean_pure]
    simp only [boxL, lazy, middle, Up.mean_pure]
    split_ifs with h
    swap
    · simp only [Up.mean_pure']
    simp only [Up.mean_map]
    have sends (u : Vals) : t.1.sends c u 0 = t.1.puts c
      (if t.1.Last c then c.all + 0 - ∑ j ∈ (honest c.dg).erase c.seat, (t.1.pads c.dg).getD 0 j else u) := rfl
    have mine : c.seat ∉ (look t.2 c.dg).1 := fun e => o.1.fresh ((K.read _ _).1 e)
    simp only [sends]
    by_cases L : t.1.Last c
    · simp only [if_pos L, Up.mean_const]
      refine (Up.mean_const _ _).symm.trans (Up.mean_congr _ fun b _ => congrArg (fun y => F (t.1.puts c y)) ?_)
      have all := K.marked.last.1 L
      have : Nonempty (Call G) := ⟨c⟩
      choose! x hx using all
      have h0 := sum_pad (H := honest c.dg) (merge (look t.2 c.dg).1 (look t.2 c.dg).2 b)
      rw [← add_sum_erase _ _ o.1.1.seat.1, sum_congr rfl fun j hj => pad_merge _ _ ((K.read _ _).2 ⟨x j, hx j hj⟩)] at h0
      rw [o.2.2 x hx, eq_neg_of_add_eq_zero_left h0, nth_neg, nth_sum, sum_congr rfl fun j hj => show (t.1.pads c.dg).getD 0 j =
        (x j).own + nth (pad (look t.2 c.dg).2 (honest c.dg) j) by
          have := K.sent _ (hx j hj).1; rwa [(hx j hj).2.1, (hx j hj).2.2] at this, sum_add_distrib]
      abel
    · simp only [if_neg L]
      obtain ⟨z, hz, hn⟩ : ∃ z ∈ (honest c.dg).erase c.seat, ¬ Sent l z c.dg := by
        by_contra e; exact L (K.marked.last.2 fun z hz => not_not.1 fun n => e ⟨z, hz, n⟩)
      rw [avg_pad _ (mem_of_mem_erase hz) (ne_of_mem_erase hz) (fun e => hn ((K.read _ _).1 e)) mine
        fun p => F (t.1.puts c (c.own + nth p)), ← Up.mean_unif_add' (fun g : Fin (2 ^ 21) => c.own g) fun u => F (t.1.puts c (nth u))]
      exact Up.mean_congr _ fun p _ => by rw [nth_add, nth_cut, ← o.2.1]
theorem pads : Pads := fun _ _ pay A R => (eager_middle pay A R).trans (lazy_middle pay A R).symm
end MoulinHelped.Adaptive.Brief
