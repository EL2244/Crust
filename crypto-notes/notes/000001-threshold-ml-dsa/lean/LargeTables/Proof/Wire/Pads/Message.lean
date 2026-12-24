import LargeTables.Proof.Wire.Pads.Cells
import LargeTables.Proof.Wire.Sums
import SeedEngine.Proof.Pads

/-! # One message under pads: an entry is uniform unless it completes its sum -/
noncomputable section
namespace LargeTables.Wire.Pads
open Common Common.KeyOnly SeedEngine SeedEngine.Proof LargeTables.Wire.Sums Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {α β γ : Type}

/-! ## Entries by their senders -/
/-- The entries that the signers send. -/
def keep : (l : Label p) → l.Msg R →+ l.Msg R
  | .number v => { toFun m := fun l => if l ∈ v.list.signers then m l else 0
                   map_zero' := by ext; simp
                   map_add' x y := by ext; simp only [Pi.add_apply]; split_ifs <;> simp }
  | .release v => { toFun m := fun i => (fun l => if Released v i ∧ l ∈ v.list.signers then (m i).1 l else 0,
                      fun l => if Released v i ∧ l ∈ v.list.signers ∧ p.chain then (m i).2 l else 0)
                    map_zero' := by ext <;> simp
                    map_add' x y := by ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> simp }
  | _ => .id _
theorem keep_keep (l : Label p) (m : l.Msg R) : keep l (keep l m) = keep l m := by
  cases l with
  | commit | list => rfl
  | number v => ext; simp only [keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; split_ifs <;> rfl
  | release v => ext <;> simp only [keep, AddMonoidHom.coe_mk, ZeroHom.coe_mk] <;> split_ifs <;> rfl
/-- The entries of a message whose senders are O. -/
def entry (O : Finset p.Party) : (l : Label p) → l.Msg R →+ l.Msg R
  | .commit a => { toFun x := (fun i => if p.wide a i = O then x.1 i else 0, fun i => if p.narrow a i = O then x.2 i else 0)
                   map_zero' := by ext <;> simp
                   map_add' x y := by ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> simp }
  | l => if l.signers = O then keep l else 0
/-- The party is a signer of the list that the label names. -/
def Signs (j : p.Party) : Label p → Prop | .commit _ => True | l => j ∈ l.signers
theorem one_sender {j : p.Party} (l : Label p) (hj : j ∈ l.signers) (g : Finset p.Party → l.Msg R) :
    ∑ O with j ∈ O, (if l.signers = O then keep l else 0 : l.Msg R →+ l.Msg R) (g O) = keep l (g l.signers) := by
  rw [sum_eq_single_of_mem l.signers (mem_filter.2 ⟨mem_univ _, hj⟩) fun O _ h => by rw [if_neg h.symm]; rfl, if_pos rfl]
theorem gather_eq {j : p.Party} {l : Label p} (hj : Signs j l) (g : Finset p.Party → l.Msg R) :
    l.gather j g = ∑ O with j ∈ O, entry O l (g O) := by
  cases l with
  | commit a =>
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp only [Label.gather, entry, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_ite_eq, mem_filter,
        mem_univ, true_and]
  | _ => exact (one_sender _ hj g).symm
theorem entry_entry (O O' : Finset p.Party) (l : Label p) (x : l.Msg R) : entry O l (entry O' l x) = if O = O' then entry O l x else 0 := by
  cases l with
  | commit a => refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp only [entry, AddMonoidHom.coe_mk, ZeroHom.coe_mk] <;>
      split_ifs <;> simp_all
  | _ => simp only [entry]; split_ifs <;> first | exact keep_keep _ _ | simp_all
theorem entry_gather {j : p.Party} {l : Label p} (hj : Signs j l) {O : Finset p.Party} (hO : j ∈ O) (g : Finset p.Party → l.Msg R) :
    entry O l (l.gather j g) = entry O l (g O) := by
  rw [gather_eq hj, map_sum]
  simp only [entry_entry]
  rw [sum_ite_eq, if_pos (by simpa using hO)]

theorem map_signed {A : Type} [AddCommGroup A] (φ : A →+ A) (j i : p.Party) (x : A) : φ (signed j i x) = signed j i (φ x) := by
  unfold signed; split_ifs <;> simp

theorem message_law {j : p.Party} (l : Label p) (hj : Signs j l) (W : Finset p.Party)
    (old : Sym2 p.Party → Option (l.Msg R)) (t rst : Finset p.Party → l.Msg R) (fresh : ∀ i, i ∉ W → old s(j, i) = none)
    (done : ∀ O, j ∈ O → (O \ C).erase j ⊆ W → ∀ ω : Sym2 p.Party → l.Msg R,
      entry O l (t O + ∑ i ∈ (O \ C).erase j, signed j i ((old s(j, i)).getD (ω s(j, i)))) = entry O l (rst O))
    (g : l.Msg R → ℝ≥0∞) :
    mean (unif (Sym2 p.Party → l.Msg R))
        (fun ω => g (l.gather j fun O => t O + ∑ i ∈ (O \ C).erase j, signed j i ((old s(j, i)).getD (ω s(j, i))))) =
      mean (unif (l.Msg R)) fun u => g (l.gather j fun O => if (O \ C).erase j ⊆ W then rst O else u) := by
  let I : Finset (Finset p.Party) := {O | j ∈ O ∧ ¬ (O \ C).erase j ⊆ W}
  have pick (O : Finset p.Party) : ∃ i, O ∈ I → i ∈ (O \ C).erase j ∧ i ∉ W := by
    by_cases h : O ∈ I
    · obtain ⟨i, a, b⟩ := not_subset.1 (mem_filter.1 h).2.2
      exact ⟨i, fun _ => ⟨a, b⟩⟩
    · exact ⟨j, fun k => (h k).elim⟩
  choose i₀ hi₀ using pick
  let x (O : Finset p.Party) (ω : Sym2 p.Party → l.Msg R) := t O + ∑ i ∈ (O \ C).erase j, signed j i ((old s(j, i)).getD (ω s(j, i)))
  let base : l.Msg R := ∑ O with j ∈ O ∧ (O \ C).erase j ⊆ W, entry O l (rst O)
  let Q (u : l.Msg R) : l.Msg R := ∑ O ∈ I, entry O l u
  have parts (y : Finset p.Party → l.Msg R) (h : ∀ O, j ∈ O → (O \ C).erase j ⊆ W → entry O l (y O) = entry O l (rst O)) :
      l.gather j y = base + ∑ O ∈ I, entry O l (y O) := by
    rw [gather_eq hj, ← sum_filter_add_sum_filter_not _ fun O => (O \ C).erase j ⊆ W, filter_filter, filter_filter]
    exact congrArg (· + _) (sum_congr rfl fun O k => h O (mem_filter.1 k).2.1 (mem_filter.1 k).2.2)
  have left (ω) : l.gather j (fun O => x O ω) = base + ∑ O ∈ I, entry O l (x O ω) := parts _ fun O a b => done O a b ω
  have right (u) : l.gather j (fun O => if (O \ C).erase j ⊆ W then rst O else u) = base + Q u :=
    (parts _ fun O _ b => by rw [if_pos b]).trans
      (congrArg _ (sum_congr rfl fun O k => by rw [if_neg (mem_filter.1 k).2.2]))
  let d (δ : l.Msg R) (s : Sym2 p.Party) : l.Msg R := ∑ O ∈ I, if s = s(j, i₀ O) then signed j (i₀ O) (entry O l δ) else 0
  have ed (δ s) {O} (k : O ∈ I) : entry O l (d δ s) = if s = s(j, i₀ O) then signed j (i₀ O) (entry O l δ) else 0 := by
    rw [map_sum, sum_eq_single_of_mem O k fun O' _ ne => ?_]
    · split_ifs
      · rw [map_signed, entry_entry, if_pos rfl]
      · exact map_zero _
    · split_ifs
      · rw [map_signed, entry_entry, if_neg ne.symm, Pad.signed_zero]
      · exact map_zero _
  have moves (δ ω) {O} (k : O ∈ I) : entry O l (x O (ω + d δ)) = entry O l (x O ω) + entry O l δ := by
    have one (i) (hi : i ∈ (O \ C).erase j) : entry O l (signed j i ((old s(j, i)).getD ((ω + d δ) s(j, i)))) =
        entry O l (signed j i ((old s(j, i)).getD (ω s(j, i)))) + if i = i₀ O then entry O l δ else 0 := by
      rcases e : old s(j, i) with _ | v
      · rw [Option.getD_none, Option.getD_none, Pi.add_apply, Pad.signed_add, map_add, map_signed _ j i (d δ _), ed δ _ k]
        by_cases a : i = i₀ O
        · rw [if_pos (by rw [a]), if_pos a, a, Pad.signed_signed]
        · rw [if_neg fun k => a (Sym2.congr_right.1 k), if_neg a, Pad.signed_zero]
      · have ne : i ≠ i₀ O := fun a => by rw [a, fresh _ (hi₀ O k).2] at e; cases e
        rw [if_neg ne, add_zero]; rfl
    simp only [x, map_add, map_sum]
    rw [sum_congr rfl one, sum_add_distrib, sum_ite_eq', if_pos (hi₀ O k).1, add_assoc]
  have fixed (ω δ) : ∑ O ∈ I, entry O l (x O ω) + Q δ = Q (∑ O ∈ I, entry O l (x O ω) + δ) := by
    simp only [Q, map_add, sum_add_distrib, map_sum, entry_entry]
    exact congrArg (· + _) (sum_congr rfl fun O k => by rw [sum_ite_eq, if_pos k])
  have one (δ) : mean (unif (Sym2 p.Party → l.Msg R)) (fun ω => g (l.gather j fun O => x O ω)) =
      mean (unif (Sym2 p.Party → l.Msg R)) fun ω => g (base + Q (∑ O ∈ I, entry O l (x O ω) + δ)) := by
    rw [← mean_unif_equiv (Equiv.addRight (d δ))]
    refine mean_congr _ fun ω _ => congrArg g ?_
    rw [Equiv.coe_addRight, left, ← fixed, sum_congr rfl fun O k => moves δ ω k, sum_add_distrib]
  show mean _ (fun ω => g (l.gather j fun O => x O ω)) = _
  simp only [right]
  rw [← mean_const (unif (l.Msg R)) (mean _ fun ω => g (l.gather j fun O => x O ω)), mean_congr _ fun δ _ => one δ, mean_comm,
    ← mean_const (unif (Sym2 p.Party → l.Msg R)) (mean (unif (l.Msg R)) fun u => g (base + Q u))]
  exact mean_congr _ fun ω _ => mean_unif_equiv (Equiv.addLeft _) fun u => g (base + Q u)

end LargeTables.Wire.Pads
