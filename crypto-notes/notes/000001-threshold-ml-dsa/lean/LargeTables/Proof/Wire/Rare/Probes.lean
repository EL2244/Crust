import LargeTables.Proof.Wire.Rare.Send

/-! # The chance that a logged test holds, and the cells that a sound test reads -/
noncomputable section
namespace LargeTables.Wire.Rare
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
open MoulinCores.Wire.Locks (Reads)
open MoulinTables.Wire.Locks (reads_off reads_each keeps_drawn)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {K : Cells R} {v : View p} {g : p.Party} {π : Proof R} {y : Numbers R}

theorem luck_eq (R : Rings p) : ENNReal.ofReal p.luck = (Fintype.card R.K : ℝ≥0∞)⁻¹ := by
  rw [Profile.luck, one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, Fintype.card_congr R.enc]
theorem lazy_mean {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} (q : Prog Z V Prop) (T : Tab V) :
    lazy ν q T True = mean (lawWith (ro ν) q T) fun r => ind r.1 := by rw [MoulinCores.Blur.lazy_ro, ← mean_ind_true, mean_map]
theorem key_le (c : KeyAt p) (k : R.K) (n : K (.table (.key c.use c.view c.pos c.owner)) = none) : lazy Cell.law ((Probe.key c k).check C C') K True ≤ .ofReal p.luck := by
  rw [lazy_mean, Probe.check, mean_lawWith_map, keyCell, cell_run, ro_none _ n, mean_map, luck_eq R]
  show mean (unif R.K) (fun x => ind (k = x)) ≤ _
  simp only [eq_comm (a := k)]
  rw [mean_ind_eq, unif_apply]
/-- The cells of the MACs in a test. -/
def tags (C : Finset p.Party) (π : Proof R) (v : View p) (g : p.Party) (y : Numbers R) (l : p.Party) : OnCells R R.K :=
  if l ∈ (v.list.signers \ C).erase g then cell (.table (.mac (numbered v) l g (π.at g y (R.long.pts.x l)))) else pure 0
theorem holds_eq : ∃ P P' : Prop, onTables (π.holds C v g y) = each p.N (tags C π v g y) >>= fun t => pure (P ∧ #π.senders = p.f ∧ π.sum = ∑ l, t l ∧ P') :=
  ⟨_, _, by simp only [onTables, Proof.holds, via_bind, via_each, via_ite, via_pure, look, via_call]; rfl⟩
theorem reads_holds {A : Cell R → Prop} (h : ∀ l ∈ (v.list.signers \ C).erase g, A (.table (.mac (numbered v) l g (π.at g y (R.long.pts.x l))))) :
    Reads A (onTables (π.holds C v g y)) := by
  obtain ⟨P, P', e⟩ := holds_eq (C := C) (π := π) (v := v) (g := g) (y := y)
  rw [e]
  refine (reads_each fun l => ?_).bind fun _ => trivial
  unfold tags; split_ifs with x; exacts [⟨h l x, fun _ => trivial⟩, trivial]
theorem holds_le {l₀ : p.Party} (m : l₀ ∈ (v.list.signers \ C).erase g) (n : K (.table (.mac (numbered v) l₀ g (π.at g y (R.long.pts.x l₀)))) = none) :
    mean (lawWith (ro Cell.law) (onTables (π.holds C v g y)) K) (fun r => ind r.1) ≤ .ofReal p.luck := by
  obtain ⟨P, P', e⟩ := holds_eq (C := C) (π := π) (v := v) (g := g) (y := y)
  rw [e, mean_lawWith_seq, luck_eq R]
  simp only [mean_lawWith_pure]
  refine le_trans (mean_mono _ fun r _ => ind_mono fun h => h.2.2.1) (each_fresh (tags C π v g y) l₀ (.table (.mac (numbered v) l₀ g (π.at g y (R.long.pts.x l₀))))
    id (by rw [tags, if_pos m, id_map]; rfl) (PMF.map_id _) (fun l hl => ?_) K n π.sum)
  unfold tags; split_ifs
  · exact ⟨fun e => hl (by injection e with e; injection e), fun _ => trivial⟩
  · trivial
variable {J : Job R} {chals : List Chal}
/-- No MAC of the view is drawn. -/
theorem keeper_shut {l₀ : p.Party} (m : l₀ ∈ (v.list.signers \ C).erase g) (n : ∀ y, K (.table (.mac (numbered v) l₀ g y)) = none) :
    lazy Cell.law ((Probe.keeper g v π J chals).check C C') K True ≤ .ofReal p.luck := by
  rw [lazy_mean, Probe.check, mean_lawWith_seq]
  refine mean_le _ fun r hr => holds_le m ((reads_off (A := fun c => ∃ κ, c = .cover κ) (reads_each fun i => ?_) hr fun ⟨_, e⟩ => nomatch e).trans (n _))
  split_ifs; exacts [⟨⟨_, rfl⟩, fun _ => trivial⟩, trivial]
/-- The covers are drawn. -/
theorem keeper_run {z} (h : Held K v z) : lawWith (ro Cell.law) ((Probe.keeper g v π J chals).check C C') K =
    lawWith (ro Cell.law) (onTables (π.holds C v g (J.numbersOf C' chals v (J.masked chals z) g))) K := by
  rw [Probe.check, lawWith_seq, show lawWith _ (coversWith _ v) K = _ from h.run, PMF.pure_bind]

end LargeTables.Wire.Rare
