import MoulinHelped.Proof.Combined.MetPace
import MoulinHelped.Proof.LinkCountField
open MoulinHelped.ByteBlame
noncomputable section
namespace MoulinHelped.OnBytes
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinHelped.ByteBlame
variable {G : Setup} {α β : Type} {w o m o' m' : ℕ} {l : Link G}

structure Sized (l : Link G) : Prop where
  (old : #l.task.parties ≤ 128) (new : l.task.receivers = ∅) (tries : l.task.attempts ≤ 32) (audited : #l.audited ≤ 32)
theorem Sized.olds (g : Sized l) : l.task.partyList.length ≤ 128 := by rw [Task.partyList, length_sort]; exact g.old
theorem Sized.partners (g : Sized l) (i : Party G) : (l.task.partners i).length ≤ 128 := by
  have a := Linking.Count.dealers_le (t := l.task); have b := g.olds
  have c : l.task.receiverList = [] := by rw [Task.receiverList, g.new, sort_empty]
  unfold Task.partners; split_ifs <;> refine List.length_erase_le.trans ?_ <;> (try rw [c, List.append_nil]) <;> omega
theorem Sized.rounders (g : Sized l) : (l.task.rounders.sort (· ≤ ·)).length ≤ 128 := by
  rw [length_sort]; exact (List.toFinset_card_le _).trans ((List.length_take_le' _ _).trans
    (by rw [length_sort]; exact (card_le_card l.task.holders_subset).trans g.old))
theorem tri_ite {t : Prop} [Decidable t] {p q : ByteBlame.Coordinator G α} {Q : α → Prop} (h : Tri w p o m o' m' Q) (u : Tri w q o m o' m' Q) :
    Tri w (if t then p else q) o m o' m' Q := by split_ifs <;> assumption
theorem sum_in (s : Finset (Party G)) (c : ℕ) : ∑ i, (if i ∈ s then c else 0) = #s * c := by simp
theorem tri_gather (g : Sized l) (v : ByteBlame.View G) (opens : Bool) (x : Party G → ByteMove G) :
    Tri w (ByteBlame.gather l v opens x) o 128 w 128 fun _ => True := by
  unfold ByteBlame.gather
  refine Tri.bind (o' := 0) (m' := 0) (Q := fun _ => True) ((costs_each (a := fun _ => 0)
    (b := fun j => if j ∈ l.task.parties \ G.corrupt then 1 else 0) (fun j => ?_) 0 0).mono (by simp) ?_ le_rfl le_rfl fun _ => id) fun y _ =>
    (tri_hear _).bind fun a _ => (costs_modify _).after le_rfl fun _ _ => tri_pure le_rfl le_rfl trivial
  · split_ifs
    · refine costs_count.bind (c' := 0) (d' := 1) fun c _ => ?_
      extract_lets jp
      have e (y) : Costs w (jp y) 0 0 :=
        costs_count.next (c' := 0) fun _ => (costs_modify _).next (c' := 0) fun _ => costs_pure trivial
      split
      iterate 4 exact (costs_move _).bind (c := 0) (d := 1) (c' := 0) (d' := 0) fun y _ => e y
      exact ((costs_pure trivial).next (c := 0) e le_rfl).mono le_rfl (Nat.zero_le _)
    · exact costs_pure trivial
  · rw [sum_in]; have := (card_le_card (sdiff_subset (t := G.corrupt))).trans g.old; omega
theorem costs_fails (h : ByteBlame.RoundLog G) (i : Party G) (seeds : List (ℕ × Bytes)) {n : ℕ} (hl : seeds.length ≤ n) :
    Costs w (h.fails l i seeds) n 0 := by
  unfold RoundLog.fails
  exact (costs_anyM (c := 1) (fun _ => (costs_gAt _ _).next (c' := 0) fun _ => costs_pure trivial) _ hl).mono (by omega)
theorem costs_dithers (i : Party G) (c : ℕ) (x : Bytes) : Costs w (dithers l i c x) 8 0 := by
  unfold dithers
  exact costs_ite (costs_pure trivial) (Costs.map _ ((costs_each fun _ => costs_gAt _ _).mono (by simp) (by simp)))
theorem costs_own (g : Sized l) (h : ByteBlame.RoundLog G) (i : Party G) (seeds : List Bytes) (hl : seeds.length ≤ 64) (keys : Party G → Bytes) :
    Costs w (h.own l i seeds keys) 19968 0 := by
  have one (o a b : Party G) (u : Use) (q : Bool) :
      Costs w ((l.streamId a b u q).input.elim (pure 0) fun y => gAt (G := G) y.1 (keys o :: y.2)) 1 0 := by
    cases (l.streamId a b u q).input
    exacts [costs_pure trivial, costs_gAt _ _]
  have len : uses.length ≤ 38 := by rw [uses, Finset.length_toList]; rfl
  unfold RoundLog.own
  refine Costs.next (c := 128 * (38 * (1 + 1) + 38 * (1 + 1))) (c' := 64 * 8) (costs_mapM (fun j => Costs.seq (Costs.map _ ?_) ?_) _ (g.partners i))
    fun _ => (costs_mapM (fun _ => costs_dithers _ _ _) _ (by simpa using hl)).next (c' := 0) fun _ => costs_pure trivial
  all_goals exact Costs.map _ (costs_mapM (fun u => ((one _ _ _ _ _).map _).seq (one _ _ _ _ _)) _ len)
theorem audited_le (s : Stream) (K : ℕ) (L : List ℕ) (n : ℕ) : #(audited s K L n).1 ≤ K := by
  induction K generalizing L n with
  | zero => exact le_rfl
  | succ K ih => exact (card_insert_le ..).trans (Nat.succ_le_succ (ih ..))
theorem audits_le {t : Task G} (h : t.attempts ≤ 32) : t.audits ≤ 32 := by
  unfold Task.audits; split_ifs
  · exact h
  · exact max_le (by norm_num) ((Nat.div_le_self _ _).trans h)
theorem costs_taking (g : Sized l) (v : ByteBlame.View G) : Costs w (taking l v) 3 0 fun y => Sized y.1 := by
  unfold taking
  extract_lets x jp
  have e (rid) : Costs w (jp rid) 2 0 fun y => Sized y.1 := by
    refine (costs_hashAt _ _).next (c' := 1) fun d => costs_ite ((costs_gAt _ _).next (c' := 0) fun a => costs_pure ?_)
      ((costs_pure trivial).next (c := 0) (c' := 0) fun a => costs_pure ?_)
    all_goals
      refine ⟨g.old, g.new, g.tries, ?_⟩
      dsimp only; split_ifs
      exacts [(audited_le ..).trans (audits_le g.tries), g.audited]
  exact costs_ite ((costs_hashAt _ _).next e) ((costs_pure trivial).next (c := 0) e)
end MoulinHelped.OnBytes
