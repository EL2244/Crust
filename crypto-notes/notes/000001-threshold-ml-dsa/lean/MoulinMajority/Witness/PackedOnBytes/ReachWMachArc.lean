import MoulinMajority.Witness.OnBytes.HandSec
import MoulinMajority.Witness.PackedOnBytes.ReachWMachSStop2
import MoulinMajority.Witness.PackedOnBytes.ReachZScriptTight
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit
open MoulinMajority.ByteMove.PkWit.R5.Script (Kind)
variable {h : Bytes → Dig} {l : Link Tri}
  (z : GameState Tri) (lo : (Lows kit).σ)

theorem arc_mapM {α β : Type} (tab : Wit.Tab kit) (f : α → Prog (StepCall Tri ⊕ SecretCall Tri) (Beneath Tri) β) (d : α → β) :
    ∀ L : List α, (∀ a ∈ L, VWalk kit tab (z, lo) (f a) (d a) (z, lo)) → VWalk kit tab (z, lo) (L.mapM f) (L.map d) (z, lo)
  | [], _ => vwalk_ret kit tab _ _
  | a :: L, hf => by
    rw [List.mapM_cons]
    exact machs_vwalk_bind tab (hf a (List.mem_cons_self ..))
      (machs_vwalk_bind tab (arc_mapM tab f d L fun b hb => hf b (List.mem_cons_of_mem _ hb)) (vwalk_ret kit tab _ _))

theorem arc_seq {α β γ : Type} (tab : Wit.Tab kit) (f : α → β → γ) {p : Prog (StepCall Tri ⊕ SecretCall Tri) (Beneath Tri) α}
    {p' : Prog (StepCall Tri ⊕ SecretCall Tri) (Beneath Tri) β} {a b} (ha : VWalk kit tab (z, lo) p a (z, lo))
    (hb : VWalk kit tab (z, lo) p' b (z, lo)) : VWalk kit tab (z, lo) (f <$> p <*> p') (f a b) (z, lo) := by
  rw [seq_eq_bind_map]
  exact machs_vwalk_bind tab (machs_vwalk_map tab f ha) (machs_vwalk_map tab _ hb)

def drawnOf (b : Bool) (u : Stream) : Drawn := fun i => u.draw (modulus b) i

theorem arc_late (tab : Wit.Tab kit) (n : ℕ) (y : List Bytes) (b : Bool) : VWalk kit tab (z, lo) (safely (.onlinePad n y b))
    (drawnOf b (prfV kit tab (lo.1.pairs.getD n []) "pad" (y ++ [le 8 (modulus b)]))) (z, lo) := by
  refine (PMF.mem_support_pure_iff _ _).2 ?_
  dsimp only [drawnOf, prfV, funAt, Function.comp]
  rfl

theorem arc_draws (tab : Wit.Tab kit) (n : ℕ) (x : StreamId) : VWalk kit tab (z, lo) (safely (.draws n x))
    (x.input.elim 0 fun y => drawnOf x.2.1 (gV kit tab y.1 (lo.1.names.getD n [] :: y.2))) (z, lo) := by
  obtain ⟨u, b, i, j⟩ := x
  cases u <;> cases b <;> refine (PMF.mem_support_pure_iff _ _).2 ?_ <;>
    dsimp only [drawnOf, gV, funAt, Function.comp, StreamId.input, Option.elim] <;> rfl

theorem arc_others (k : Kind l.task) {o : Sit} : o ∈ (l.task.partyList ++ l.task.receiverList).erase l.party ↔ o ≠ l.party := by
  have e : l.task.receiverList = [] := by simp [Task.receiverList, k.new]
  rw [e, List.append_nil, List.Nodup.mem_erase_iff (l := l.task.partyList) (sort_nodup ..)]
  exact and_iff_left (k.olds o)

theorem partners_quiet (k : Kind l.task) {o : Sit} (ho : o ≠ l.party) (hp : o ∉ l.task.partners l.party) : 3 ≤ l.party.val ∧ 3 ≤ o.val := by
  have hd (x : Sit) : x ∈ l.task.dealers ↔ x.val < 3 := by
    rw [k.dealers_eq]; simp only [Task.partyList, k.old, Fin.sort_univ]
    fin_cases x <;> decide
  unfold Task.partners at hp
  by_cases hs : l.party ∈ l.task.dealers
  · rw [if_pos (.inl hs)] at hp; exact absurd ((arc_others k).2 ho) hp
  · rw [if_neg (by rintro (h | h); exacts [hs h, h k.k])] at hp
    have ho' : o ∉ l.task.dealers := fun m => hp ((List.mem_erase_of_ne ho).2 m)
    exact ⟨by have := (hd _).not.1 hs; omega, by have := (hd _).not.1 ho'; omega⟩

theorem arc_lookup {β : Type} (f : Sit → β) (i : Sit) : ∀ L : List Sit,
    (L.map fun j => (j, f j)).lookup i = if i ∈ L then some (f i) else none
  | [] => by simp
  | a :: L => by
    by_cases e : i = a
    · simp [e]
    · simp [List.lookup_cons, beq_false_of_ne e, arc_lookup f i L, e]

end MoulinMajority.ByteMove.PkWit.R5
