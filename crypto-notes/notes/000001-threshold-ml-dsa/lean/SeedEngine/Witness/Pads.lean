import SeedEngine.Proof.Pads
/-! Pads at work, and what shows when a rule is dropped. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Common Proof

section General
variable {H : Type} [Fintype H] [LinearOrder H] (S : Padding H)

/-- The listed senders send their terms `t` at `p` under the label `g`, and the program adds the messages to `r`. -/
def addUp (p : S.Place) (g : S.Label) (t : H → S.V p) : List H → S.V p → Prog S.Send S.Ans (S.V p)
  | [], r => .ret r
  | j :: l, r => .ask ⟨p, j, g, t j⟩ fun m => addUp p g t l (r + m.getD 0)

/-- On a fixed table, senders that have not sent add their terms and pads. -/
theorem addUp_real (p g t) (w : S.Table) (l : List H) (nd : l.Nodup) (r : S.V p) (s : S.Log)
    (h : ∀ j ∈ l, j ∈ S.senders p ∧ s p j = none) :
    (lawWith S.real.answer (addUp S p g t l r) (w, s)).map Prod.fst = .pure (r + (l.map fun j => t j + Pad.pad w p g j).sum) := by
  induction l generalizing r s with
  | nil => simp [addUp, lawWith, PMF.pure_map]
  | cons j l ih =>
    have o : s.Open ⟨p, j, g, t j⟩ := h j (by simp)
    rw [addUp]
    erw [Hidden.ask_eq Pad.real_answer]
    rw [Pad.ans, if_pos o]
    refine (ih nd.of_cons _ _ fun k hk => ⟨(h k (by simp [hk])).1, ?_⟩).trans (by simp [add_assoc])
    have ne : k ≠ j := fun e => (List.nodup_cons.1 nd).1 (e ▸ hk)
    simpa [Padding.Log.note, ne] using (h k (by simp [hk])).2

/-- **A completed place shows the sum.** If all senders of a place send under one label, their messages add up to the sum of
their terms. -/
theorem complete_shows_sum (p : S.Place) (g : S.Label) (t : H → S.V p) :
    S.real.law (addUp S p g t (S.senders p).toList 0) = .pure (∑ j ∈ S.senders p, t j) := by
  refine (Hidden.law_table fun w => addUp_real S p g t w _ (nodup_toList _) 0 _ fun j hj => ⟨mem_toList.1 hj, rfl⟩).trans ?_
  simp only [sum_map_toList, sum_add_distrib, Pad.sum_pad, add_zero, zero_add]
  exact PMF.map_const _ _

/-- A control: the protocol with pads that do not read the label. -/
def blindPads : Env S.Send S.Ans where
  σ := ((p : S.Place) → Sym2 H → S.V p) × S.Log
  start := (unif _).map (·, fun _ _ => none)
  answer c s := .pure <| if s.2.Open c then
      let m := c.t + ∑ l ∈ (S.senders c.p).erase c.j, signed c.j l (s.1 c.p s(c.j, l))
      (some m, s.1, s.2.note c m)
    else (none, s)

/-- A control: the protocol in which a sender may send again. -/
def againPads : Env S.Send S.Ans where
  σ := S.Table
  start := unif S.Table
  answer c w := .pure (if c.j ∈ S.senders c.p then
    some (c.t + ∑ l ∈ (S.senders c.p).erase c.j, signed c.j l (w c.p c.g s(c.j, l))) else none, w)
end General

variable (V : Type) [AddCommGroup V] [Fintype V]

/-- One place with two senders, two labels and values in `V`. -/
abbrev padPair : Padding (Fin 2) where
  Place := Unit
  Label := Bool
  V _ := V
  senders _ := univ

variable {V}

/-- Sender `j` sends `a` under `g`, then sender `j'` sends `b` under `g'`. The program returns both answers. -/
def sendTwo (j j' : Fin 2) (g g' : Bool) (a b : V) : Prog (padPair V).Send (padPair V).Ans (Option V × Option V) :=
  .ask ⟨(), j, g, a⟩ fun x => .ask ⟨(), j', g', b⟩ fun y => .ret (x, y)

/-- **Unlike labels hide all.** Two senders on unlike labels give two uniform messages, whatever their terms. -/
theorem unlike_labels_hide (a b : V) :
    (padPair V).real.law (sendTwo 0 1 false true a b) = (unif (V × V)).map fun x => (some x.1, some x.2) := by
  rw [pads]
  refine ext_mean fun φ => ?_
  simp [Env.mean_law, sendTwo, lawWith, Padding.ideal, Padding.Log.Open, Padding.Log.Last, Padding.Log.note, mean_unif_prod]

/-- **Pads must read the label.** With pads that ignore it, two senders on unlike labels show the sum of their terms. -/
theorem blind_shows_sum (a b : V) :
    ((blindPads (padPair V)).law (sendTwo 0 1 false true a b)).map (fun x => x.1.getD 0 + x.2.getD 0) = .pure (a + b) := by
  refine ext_mean fun φ => ?_
  simp [Env.mean_law, sendTwo, lawWith, blindPads, Padding.Log.Open, Padding.Log.note, signed, Sym2.eq_swap, add_add_add_comm]

/-- So the claim on pads fails for pads that ignore the label. -/
theorem blind_fails : ¬ ∀ (H : Type) [Fintype H] [LinearOrder H] (S : Padding H) (α : Type) (A : Prog S.Send S.Ans α),
    (blindPads S).law A = S.ideal.law A := fun h => by
  have e (a b : ZMod 2) := blind_shows_sum a b
  simp only [h, ← pads _ (padPair (ZMod 2)), unlike_labels_hide] at e
  have := congrArg PMF.support ((e 0 0).symm.trans (e 0 1))
  simp at this

/-- **A second message is refused.** The first message of a sender is uniform, and the second gets no answer. -/
theorem second_refused (g : Bool) (a b : V) : (padPair V).real.law (sendTwo 0 0 g g a b) = (unif V).map fun m => (some m, none) := by
  rw [pads]
  refine ext_mean fun φ => ?_
  simp [Env.mean_law, sendTwo, lawWith, Padding.ideal, Padding.Log.Open, Padding.Log.Last, Padding.Log.note]

/-- **A sender must send once.** Two messages of one sender under one label show the difference of its terms. -/
theorem again_shows_difference (g : Bool) (a b : V) :
    ((againPads (padPair V)).law (sendTwo 0 0 g g a b)).map (fun x => x.1.getD 0 - x.2.getD 0) = .pure (a - b) := by
  refine ext_mean fun φ => ?_
  simp [Env.mean_law, sendTwo, lawWith, againPads]

/-- **The uniform MAC must stand in the sum.** If it does not, the sum meets a known reply with chance 1. -/
theorem join_needs_member {H M : Type} [AddCommGroup M] [Fintype M] (T : Finset H) (j : H) (hj : j ∉ T) (mac : H → M) :
    ((unif M).map fun z => ∑ l ∈ T, update mac j z l) (∑ l ∈ T, mac l) = 1 := by
  simp only [sum_update_of_notMem hj]
  exact (DFunLike.congr_fun (PMF.map_const (unif M) _) _).trans (PMF.pure_apply_self _)

end SeedEngine.Witness
