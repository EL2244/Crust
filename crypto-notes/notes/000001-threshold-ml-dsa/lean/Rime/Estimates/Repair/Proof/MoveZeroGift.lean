import Rime.Estimates.Repair.Proof.MoveZeroJoin
import Rime.Estimates.Repair.Proof.MoveZeroPad
noncomputable section
namespace Rime.Estimates.Repair.Moves.Zeroed
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Moves.Lidded (Fix Wd Tb hostL KL mix sdOf Calm unit)
open scoped ENNReal
variable {G : Setting} {T : Signer G} [M : Caps]

omit M in
theorem within_prefix {β : Type} {l l' : List β} {x : β} {c : Prop} (h : within l x c = some l') : ∃ e, l' = l ++ e := by
  unfold within at h; split_ifs at h
  · cases h; exact ⟨[], by simp⟩
  · cases h; exact ⟨[x], rfl⟩
theorem Link.gift {s : Over G} {t : Still.State T} (h : Link s t) {x : Gift G} {l : List (Gift G)}
    (hl : addGift s.gifts x = some l) : Link { s with gifts := l } t := by
  obtain ⟨e, rfl⟩ := within_prefix (by unfold addGift at hl; exact hl)
  refine ⟨h.params, h.vk, h.away, h.count, h.signers, fun o ho => ?_, h.nodup, ⟨(addGift_some hl h.small.len).1, h.small.sent⟩⟩
  obtain ⟨q, a, hm, ek, g⟩ := h.sent o ho
  exact ⟨q, a, hm, ek, get_append g⟩
omit M in
theorem beq_parts {a x : Gift G} (h : (a == x) = true) : a.2.1 = x.2.1 ∧ a.2.2.1 = x.2.2.1 ∧ a.2.2.2.1 = x.2.2.2.1 := by
  rcases a with ⟨h₁, d₁, i₁, j₁, e₁⟩; rcases x with ⟨h₂, d₂, i₂, j₂, e₂⟩
  simp only [BEq.beq, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
omit M in
theorem idx_gift {l : List (Gift G)} {x : Gift G} (h : x ∈ l) :
    ∃ a, l[l.idxOf x]? = some a ∧ a.2.1 = x.2.1 ∧ a.2.2.1 = x.2.2.1 ∧ a.2.2.2.1 = x.2.2.2.1 := by
  have w := idxOf_lt h
  have b : (l[l.idxOf x]'w == x) = true := @List.findIdx_getElem _ (fun y => y == x) l w
  exact ⟨_, List.getElem?_eq_getElem w, beq_parts b⟩
theorem sent_match {s : Over G} {t : Still.State T} (h : Link s t) {x : Gift G} {l : List (Gift G)}
    (hl : addGift s.gifts x = some l) {o : Sent G} (ho : o ∈ s.sent) (hom : o.m = l.idxOf x) :
    o.gid = x.2.1 ∧ o.i = x.2.2.1 ∧ o.q = x.2.2.2.1 := by
  obtain ⟨e, el⟩ := within_prefix (by unfold addGift at hl; exact hl)
  obtain ⟨-, -, hm, ek, g⟩ := h.sent o ho
  obtain ⟨a, ha, e1, e2, e3⟩ := idx_gift (addGift_some hl h.small.len).2
  rw [← hom, el, get_append g] at ha
  cases ha; exact ⟨e1, e2, e3⟩

omit M in
theorem spared_none {t : Still.State T} {n : ℕ} {a : Group G × Held G} (h : t.signers[n]? = some a) (q : Party G) :
    t.spared True n none q = some ((common a.2.i q).map a.2.seed) := by
  simp [Still.State.spared, h]
omit M in
theorem spared_some {t : Still.State T} {n n₂ : ℕ} {a b : Group G × Held G} (h : t.signers[n]? = some a)
    (h₂ : t.signers[n₂]? = some b) (e : b.1.gid = a.1.gid) (e' : b.2.i = a.2.i) (q : Party G) :
    t.spared True n (some n₂) q = some ((common a.2.i q).map fun C => xor (a.2.seed C) (b.2.seed C)) := by
  simp [Still.State.spared, h, h₂, e, e']

omit M in
theorem common_le (i q : Party G) : (common i q).length ≤ G.width :=
  (List.length_filter_le ..).trans (Lidded.held_le i)
omit M in
theorem hide_self {x : List Key} (hx : x.length ≤ G.width) (p : Fin G.width → Key) : hide x p = x ↔ ¬ Live p x.length := by
  have len : (hide x p).length = x.length := by simp [hide, List.length_zipWith, hx]
  constructor
  · rintro e ⟨k, hk, nz⟩
    have := List.getElem_of_eq e (i := k) (by rw [len]; exact hk)
    simp only [hide, List.getElem_zipWith, List.getElem_ofFn] at this
    have h2 := congrArg (xor (x[k.val]'hk)) this
    rw [Rime.xor_xor_left, xor_self'] at h2
    exact nz h2
  · intro nl
    refine List.ext_getElem len fun k a b => ?_
    simp only [hide, List.getElem_zipWith, List.getElem_ofFn]
    have : p ⟨k, by omega⟩ = 0 := by by_contra n; exact nl ⟨⟨k, by omega⟩, b, n⟩
    rw [this, xor_zero']
omit M in
theorem xor_swap (a y b : Key) : xor a (xor y b) = xor y (xor a b) := by
  rw [← xor_assoc', Rime.xor_comm a y, xor_assoc']
omit M in
theorem parcel_repeat (cm : List (PieceSet G)) (hw : cm.length ≤ G.width) (fa fb : PieceSet G → Key) (y : Fin G.width → Key) :
    hide (cm.map fa) (xorPad y fun k => (cm.map fb).getD k 0) =
      List.zipWith xor ((List.ofFn y).take cm.length) (cm.map fun C => xor (fa C) (fb C)) := by
  refine List.ext_getElem (by simp [hide, List.length_zipWith, hw]) fun k a b => ?_
  simp only [hide, xorPad, List.getElem_zipWith, List.getElem_ofFn, List.getElem_take, List.getElem_map]
  have kl : k < cm.length := by simp [hide, List.length_zipWith] at a; omega
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, xor_swap]
omit M in
theorem parcel_first (cm : List (PieceSet G)) (hw : cm.length ≤ G.width) (fa : PieceSet G → Key) (y : Fin G.width → Key) :
    hide (cm.map fa) (xorPad y fun k => (cm.map fa).getD k 0) = (List.ofFn y).take cm.length := by
  refine List.ext_getElem (by simp [hide, List.length_zipWith, hw]) fun k a b => ?_
  simp only [hide, xorPad, List.getElem_zipWith, List.getElem_ofFn, List.getElem_take, List.getElem_map]
  have kl : k < cm.length := by simp [hide, List.length_zipWith] at a; omega
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, xor_swap, xor_self', xor_zero']
end Rime.Estimates.Repair.Moves.Zeroed
