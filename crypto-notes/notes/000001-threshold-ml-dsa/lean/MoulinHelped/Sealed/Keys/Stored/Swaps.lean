import MoulinHelped.Sealed.Keys.Stored.Bends
/-! # A key generation on changed ciphertexts -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open MoulinMajority
open MoulinHelped.Witness hiding honest Keys Ready Signs Hands Stored Named
open Shared.Games Moulin.Proof

theorem _root_.MoulinHelped.Sealed.Keys.swaps : Swaps := by
  obtain ⟨key, cy, W, dec, T, N, len, home, -, -, -, -, hW, made⟩ := made_with
  refine ⟨six, W, dec, table Chain.table T 0, N, key, ct₀, six_ok, rfl, hW, by decide,
    ⟨2 ^ 12, by norm_num, six_room, fun f c => ((pay_swapping (fun x => Bool.toNat_le _) dec N f).up (show (N + 21) * 20 ≤ _ by omega)).calls⟩, fun φ => ?_⟩
  intro changed
  refine (fun (P Q : Prop) (a : Q → P) (b : Q) => And.intro (a b) b) _ _ (fun h n => ?_) fun o like => ?_
  · obtain ⟨y, my, -, -, -, -, f⟩ := h _ fun _ _ => rfl
    exact reached my (f.trans (congrArg _ (eq_true n)))
  obtain ⟨x, c, d, P, b, E, r, ring, n⟩ := made o like (fun t rid => t = .keygen 0 ∧ rid = 0) ⟨rfl, rfl⟩ φ
  let i₀ : Party six := ⟨0, by decide⟩
  have h₀ : i₀ ∈ six.members 0 := by decide
  have run : ran o (swapping W dec N φ) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = ((), c) := (ran_then o r).trans rfl
  have bud : Budget c.log := fun t' rid w => by
    obtain ⟨rfl, -⟩ := n.tidy.marks t' rid w
    exact ⟨i₀, mem_union_left _ h₀, n.tidy.clear.clean _, (n.line i₀ rid).1⟩
  have one (P : Dig → Prop) (h : ∀ y, P y → y = 0) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {0}) h).trans (Set.ncard_singleton _).le
  have cap : Capped c.log := ⟨one _ fun y ⟨_, w⟩ => (n.tidy.marks _ y w).2, one _ fun y ⟨_, _, _, w⟩ => (n.tidy.marks _ y w).2⟩
  have has (i) (m : i ∈ six.members 0) : ∃ y ∈ (c.state i).2.records, (y.1, y.2.1) = (key, curve 1 cy (six.point i)) :=
    List.mem_map.1 (by rw [n.recs, if_pos m]; exact .head _)
  have only' (i y) (m : y ∈ (c.state i).2.records) : i ∈ six.members 0 ∧ y.1 = key := by
    have : (y.1, y.2.1) ∈ _ := n.recs i ▸ List.mem_map_of_mem (f := fun z : Record six => (z.1, z.2.1)) m
    split_ifs at this with v
    · exact ⟨v, congrArg Prod.fst (List.mem_singleton.1 this)⟩
    · cases this
  have name (i j y) (m : y ∈ (c.state i).2.records) (mj : j ∈ six.members 0) (ne : j ≠ i) :
      y.2.2 j = some (if i < j then (.keygen 0, ct₀, φ i ct₀) else (.keygen 0, φ i ct₀, ct₀)) := by
    rw [(ring i).2 y m, (only' i y m).2, home]
    exact (if_pos mj).trans (if_pos ⟨mem_union_left _ (only' i y m).1, mem_erase.2 ⟨ne, mj⟩⟩)
  have pair {i j y y'} (m : y ∈ (c.state i).2.records) (m' : y' ∈ (c.state j).2.records) (ne : j ≠ i) :
      (∃ h, y.2.2 j = some h ∧ y'.2.2 i = some h) ↔ φ i ct₀ = ct₀ ∧ φ j ct₀ = ct₀ := by
    rw [name i j y m (only' j y' m').1 ne, name j i y' m' (only' i y m).1 ne.symm]
    rcases lt_or_gt_of_ne ne with l | l
    · rw [if_neg l.not_gt, if_pos l]
      exact ⟨fun ⟨_, e, e'⟩ => have u := Option.some.inj (e.trans e'.symm); ⟨congrArg (·.2.1) u, (congrArg (·.2.2) u).symm⟩, fun ⟨a, b⟩ => ⟨_, rfl, by rw [a, b]⟩⟩
    · rw [if_pos l, if_neg l.not_gt]
      exact ⟨fun ⟨_, e, e'⟩ => have u := Option.some.inj (e.trans e'.symm); ⟨congrArg (·.2.2) u, (congrArg (·.2.1) u).symm⟩, fun ⟨a, b⟩ => ⟨_, rfl, by rw [a, b]⟩⟩
  have event : Unpaired c ↔ changed := by
    refine ⟨fun ⟨i, _, y, m, bad⟩ => by_contra fun w => ?_, fun ⟨i, mi, e⟩ => ?_⟩
    · have same (i) (m : i ∈ six.members 0) : φ i ct₀ = ct₀ := by_contra fun e => w ⟨i, m, e⟩
      rcases bad with bad | ⟨j, ne, -, y', m', -, bad⟩
      · exact bad (by rw [(only' i y m).2, home]; exact (only' i y m).1)
      · exact bad ((pair m m' ne).2 ⟨same i (only' i y m).1, same j (only' j y' m').1⟩)
    obtain ⟨j, mj, ne⟩ := exists_mem_ne (show 1 < #(six.members 0) by decide) i
    obtain ⟨y, m, -⟩ := has i mi
    obtain ⟨y', m', -⟩ := has j mj
    exact ⟨i, n.tidy.clear.clean _, y, m, .inr ⟨j, ne, n.tidy.clear.clean _, y', m', (only' j y' m').2.trans (only' i y m).2.symm, fun u => e ((pair m m' ne).1 u).1⟩⟩
  refine ⟨_, play_mem rfl _, ?_⟩
  rw [run]
  exact ⟨bud, cap, fun i m => ⟨_, mem_kept.2 ⟨n.tidy.clear.clean _, has i m⟩⟩, fun i y m => ⟨by rw [(only' i y m).2, home]; exact (only' i y m).1, (only' i y m).2, fun j mj ne => ⟨_, name i j y m mj ne, by
    rcases lt_or_gt_of_ne ne with l | l <;> simp [Handle.from, l, l.not_gt]⟩⟩, congrArg PMF.pure (propext ((and_iff_left ⟨bud, cap⟩).trans event))⟩
end MoulinHelped.Sealed.Keys.Seen
