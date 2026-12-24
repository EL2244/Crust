import Pingo.Game.Inner.Attempts.Link
import Pingo.Game.Inner.Ledger.Unique
import Pingo.Relation.Main
import Pingo.Masks.Main
import Common.Tools.Ring

/-! # Pingo: facts behind a release -/
noncomputable section
namespace Pingo.Game.Attempts
open Classical Finset Function
open Common Coin Relation Ledger
variable {Γ : Family} {T : Tapes Γ} {L : Layout Γ} {pid : Dig} {b k : Serial} {l : Ledger Γ}

theorem pieces_masksAt (n : Name Γ) (p : Place Γ) : (masksAt T L n p).Pieces p (bitsAt T L n.pid n.b n.k p) :=
  ⟨fun _ _ _ => Masks.range _ _ _, fun _ _ _ => Masks.range _ _ _, fun _ _ _ => Masks.range _ _ _, fun _ _ _ => rfl⟩
theorem near_one {M O} (h : Near Squares.close M O) : Near 1 M O := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (by norm_num [Squares.close]) (norm_nonneg v))
/-- A true proof of a cheater proves an allowed score, which is the sent one plus the mask. -/
theorem cheater_sound (row : Lasting.OnLine Γ.row) (tw : Γ.tw.Fit) {x : Item Γ} {ct c'} (name : x.name = ⟨pid, b, L.S x.p, ct, k, c'⟩)
    {w : Γ.tw.W} (len : (⟨x.κ, x.π.leaf, x.π.later⟩ : Sent).Lengths Γ.row) (nv : ¬ Γ.tw.void w)
    (pub : x.P = publicOf x.P.c w x.P.sent) (holds : HoldsMod Γ.row x.P (x.values T L)) (fit : JointTest.Fit x.P.c) :
    (((x.values T L).score x.P : ℤ) : Score) = x.P.sent + Coin.mask x.p (bitsAt T L pid b k x.p) ∧
    (x.values T L).score x.P ∈ allowed Γ.row x.P.c (Γ.tw.matrix w) (Γ.tw.shift w) (early T L pid b x.p (some (x.κ, x.π.leaf))) := by
  have m : x.P.matrix = Γ.tw.matrix w := congrArg Relation.Public.matrix pub
  have σ : x.P.shift = Γ.tw.shift w := congrArg Relation.Public.shift pub
  have rg : x.P.Ranged := ⟨fit.2.2, m ▸ figures.2.2 _ _ (near_one ((tw w).2 nv)), σ ▸ (tw w).1⟩
  obtain ⟨-, e, a, -⟩ := sound Γ.row x.P x.p _ _ _ row.tuned rg (pieces_masksAt x.name x.p) len holds
  rw [m, σ] at a
  have bits : bitsAt T L x.name.pid x.name.b x.name.k x.p = bitsAt T L pid b k x.p := by rw [name]
  have er : early T L pid b x.p (some (x.κ, x.π.leaf)) = some (x.values T L).early := by
    rw [Item.values, name]; rfl
  rw [bits] at e
  rw [er]
  exact ⟨e, a⟩

/-- The scores that the simulator hands to a release. -/
def proofOf (T : Tapes Γ) (L : Layout Γ) (x : Scene Γ) (i : Party Γ) : ℤ :=
  ∑ p with L.S (x.item p).p = i, ((x.item p).values T L).score (x.item p).P
theorem proofOf_seat (row : Lasting.OnLine Γ.row) {x : Scene Γ} (seat : ∀ p, (x.item p).p = Γ.seat (x.item p).p b p) (p : Slot Γ) :
    proofOf T L x (L.S (x.item p).p) = ((x.item p).values T L).score (x.item p).P := by
  refine sum_eq_single_of_mem p (by simp) fun q hq n => (n ?_).elim
  have e : (x.item q).p = (x.item p).p := L.S.injective (mem_filter.1 hq).2
  exact (seat_inj row).1 ((seat q).symm.trans (e.trans (seat p)))
theorem entries_place (x : Place Γ → Fixed) (p : Place Γ) : entries T L pid b x (L.S p) = early T L pid b p (x p) := by
  have e : ∃ q, L.S q = L.S p := ⟨p, rfl⟩
  rw [entries, dif_pos e, L.S.injective e.choose_spec]

/-- Each view with a response has an entry of its own. -/
theorem card_le_answers (V : Finset Dig) (h : ∀ vw ∈ V, ∃ j, l.Has (.respond vw j)) : #V ≤ answers l := by
  induction l generalizing V with
  | nil => rw [eq_empty_of_forall_notMem (s := V) fun vw m => by simpa using h vw m]; simp
  | cons e l ih =>
    obtain ⟨x, a⟩ := e
    by_cases r : ∃ vw j, x = .respond vw j
    · obtain ⟨vw, j, rfl⟩ := r
      have := ih (V.erase vw) fun v m => by
        obtain ⟨i, m'⟩ := h v (mem_of_mem_erase m)
        exact ⟨i, (has_cons.1 m').resolve_left fun e => (mem_erase.1 m).1 (Inner.respond.inj e).1⟩
      have := pred_card_le_card_erase (s := V) (a := vw)
      simp only [answers, List.countP_cons, if_true] at *
      omega
    · refine (ih V fun v m => ?_).trans (List.Sublist.countP_le (List.sublist_cons_self ..))
      obtain ⟨i, m'⟩ := h v m
      exact ⟨i, (has_cons.1 m').resolve_left fun e => r ⟨_, _, e.symm⟩⟩
end Pingo.Game.Attempts
