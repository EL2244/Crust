-- Counterpart under static corruption: `MoulinHelped.Proof.LinkStepReads`.
import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinHelped.Adaptive.OnBytes.Statement
import MoulinHelped.Adaptive.Static.Proof.AlgSeats
open MoulinMajority MoulinMajority.Check MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.OnBytes.Linking.Step
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {t : Task G} {i j : Party G} {o o' : PartyState G}

def Same (t : Task G) (i j : Party G) (a a' : PairStreams) : Prop := a .online = a' .online ∧ (j ∈ t.partners i →
  (∀ b, a (.point b) = a' (.point b) ∧ a (.deal b) = a' (.deal b)) ∧ a .rounding = a' .rounding ∧ ∀ f n, (a (.opening f) n).1 = (a' (.opening f) n).1)
def KeysAlike (t : Task G) (i : Party G) (x x' : Party G → PairStreams × PairStreams) : Prop :=
  ∀ j ∈ (t.partyList ++ t.receiverList).erase i, Same t i j (x j).1 (x' j).1 ∧ Same t i j (x j).2 (x' j).2
def seedCount (t : Task G) (i : Party G) : ℕ := if i ∈ t.rounders then t.candidates else 0
structure Alike (t : Task G) (i : Party G) (o o' : PartyState G) : Prop where
  keys : KeysAlike t i o.streams o'.streams
  handed : o.received = o'.received
  dith : ∀ c < seedCount t i, o.dither c = o'.dither c

theorem mem_all (h : j ∈ t.parties ∨ j ∈ t.receivers) (ne : j ≠ i) : j ∈ (t.partyList ++ t.receiverList).erase i :=
  (List.mem_erase_of_ne ne).2 (by simpa [Task.partyList, Task.receiverList] using h)
theorem dealer_old (h : j ∈ t.dealers) : j ∈ t.parties := dealers_subset t (List.mem_toFinset.2 h)
theorem partner_of_dealer (h : j ∈ t.dealers) (ne : j ≠ i) : j ∈ t.partners i := by
  unfold Task.partners; split_ifs
  · exact mem_all (.inl (dealer_old h)) ne
  · exact (List.mem_erase_of_ne ne).2 h
theorem seat_all {b : Bool} (h : j ∈ t.dealtTo b) : j ∈ t.parties ∨ j ∈ t.receivers := by
  rw [← List.mem_toFinset, seats_toFinset] at h
  split_ifs at h
  exacts [.inl h, .inr h, .inl (dealers_subset t h)]
theorem partner_of_seat {b : Bool} (hi : i ∈ t.dealers) (h : j ∈ t.dealtTo b) (ne : j ≠ i) : j ∈ t.partners i := by
  unfold Task.partners; rw [if_pos (.inl hi)]; exact mem_all (seat_all h) ne
theorem partners_sub (h : j ∈ t.partners i) : j ∈ (t.partyList ++ t.receiverList).erase i := by
  unfold Task.partners at h; split_ifs at h with hi
  · exact h
  · have m := List.mem_of_mem_erase h
    exact mem_all (.inl (dealer_old m)) fun e => hi (.inl (e ▸ m))
theorem through_congr {s : Finset (Party G)} {v v' : Party G → Vals} {x : ℕ} (h : ∀ j ∈ s, v j = v' j) :
    MoulinMajority.through G.point s v x = MoulinMajority.through G.point s v' x := sum_congr rfl fun j hj => by rw [h j hj]
theorem pack_seat {b : Bool} (h : j ∈ dealtTo t b) : j ∈ t.parties := by
  have := (mem_sort _).1 h; split_ifs at this
  exacts [t.holders_subset this, this]
theorem pack_told {b : Bool} {g : ℕ} (h : j ∈ toldParties t b i g) : j ∈ t.parties ∧ j ≠ i := by
  have sub {x} (m : x ∈ openParties t b g) : x ∈ dealtTo t b := List.mem_rotate.1 (List.mem_of_mem_take m)
  have nd : (openParties t b g).Nodup := ((List.nodup_rotate.2 (sort_nodup _ _)).sublist (List.take_sublist _ _))
  unfold toldParties at h; dsimp only at h; split_ifs at h with c c'
  · exact ⟨pack_seat (sub (List.mem_of_mem_erase h)), (nd.mem_erase_iff.1 h).1⟩
  · exact ⟨pack_seat (sub (List.mem_of_mem_tail h)), fun e => c' (e ▸ List.mem_of_mem_tail h)⟩
  · exact ⟨pack_seat (sub h), fun e => c (e ▸ sub h)⟩
section Packed
variable (hk : t.slots ≠ 0) (h : Alike t i o o')
include hk h
theorem pack_keys (m : j ∈ t.parties) (ne : j ≠ i) : (∀ b, ((o.streams j).1 (.point b) = (o'.streams j).1 (.point b) ∧ (o.streams j).1 (.deal b) = (o'.streams j).1 (.deal b)) ∧
    (o.streams j).2 (.point b) = (o'.streams j).2 (.point b) ∧ (o.streams j).2 (.deal b) = (o'.streams j).2 (.deal b)) ∧
    ∀ f n, ((o.streams j).1 (.opening f) n).1 = ((o'.streams j).1 (.opening f) n).1 ∧ ((o.streams j).2 (.opening f) n).1 = ((o'.streams j).2 (.opening f) n).1 := by
  have p : j ∈ t.partners i := by unfold Task.partners; rw [if_pos (.inr hk)]; exact mem_all (.inl m) ne
  have u := h.keys j (mem_all (.inl m) ne)
  exact ⟨fun b => ⟨(u.1.2 p).1 b, (u.2.2 p).1 b⟩, fun f n => ⟨(u.1.2 p).2.2 f n, (u.2.2 p).2.2 f n⟩⟩
theorem pack_poly (b : Bool) : Adaptive.Packed.poly t i o b = Adaptive.Packed.poly t i o' b := by
  funext x g; unfold Adaptive.Packed.poly MoulinMajority.through
  refine sum_congr rfl fun j hj => ?_
  have m := mem_erase.1 (mem_sdiff.1 hj).1
  simp only [((pack_keys hk h (pack_seat (List.mem_toFinset.1 m.2)) m.1).1 b).1.1]
theorem pack_entry (b : Bool) : entry t i o b = entry t i o' b := by
  funext j; unfold entry; congr 1; funext g
  split_ifs with c
  · rw [pack_poly hk h, ((pack_keys hk h (pack_told c).1 (pack_told c).2).1 b).1.1]
  · rfl
omit hk h in
theorem outputs_congr {x x' : Party G → Vals} (e : ∀ j ∈ t.parties, x j = x' j) : outputs t x = outputs t x' :=
  funext fun _ => sum_congr rfl fun j hj => by rw [e j hj]
theorem pack_points (b : Bool) : MoulinHelped.Adaptive.Packed.points t i o b = MoulinHelped.Adaptive.Packed.points t i o' b := by
  unfold MoulinHelped.Adaptive.Packed.points
  rw [h.handed, pack_poly hk h, outputs_congr (x' := fun j => if j = i then poly t i o' b (G.point i) else nth ((o'.streams j).2 (.point b)))]
  intro j hj; split_ifs with e
  · rfl
  · rw [((pack_keys hk h hj e).1 b).2.1]
theorem pack_held : MoulinHelped.Adaptive.Packed.eval t i o = MoulinHelped.Adaptive.Packed.eval t i o' := by funext x; simp only [MoulinHelped.Adaptive.Packed.eval, pack_points hk h]
theorem pack_tie : tie t i o = tie t i o' := by funext g s; simp only [tie, pack_poly hk h]
theorem pack_cover (m : j ∈ t.parties) : MoulinHelped.Adaptive.Packed.cover t i o j = MoulinHelped.Adaptive.Packed.cover t i o' j := by
  unfold MoulinHelped.Adaptive.Packed.cover; dsimp only; split_ifs with e
  · rw [pack_tie hk h, sum_congr rfl fun j hj => by rw [((pack_keys hk h (mem_erase.1 hj).2 (mem_erase.1 hj).1).1 false).1.2]]
  · rw [((pack_keys hk h m e).1 false).1.2]
theorem pack_toldCovers : toldCovers t i o = toldCovers t i o' := by
  have e (x : ℕ) : through G.point t.parties (MoulinHelped.Adaptive.Packed.cover t i o) x = through G.point t.parties (MoulinHelped.Adaptive.Packed.cover t i o') x :=
    through_congr fun j hj => pack_cover hk h hj
  simp only [toldCovers, pack_tie hk h, e]
theorem pack_covers (hi : i ∈ t.parties ∨ MoulinHelped.Adaptive.Packed.cover t i o i = MoulinHelped.Adaptive.Packed.cover t i o' i) : covers t i o = covers t i o' := by
  funext n; unfold covers
  rw [outputs_congr (x' := fun j => if j = i then MoulinHelped.Adaptive.Packed.cover t i o' i else nth ((o'.streams j).2 (.deal false)))]
  intro j hj; split_ifs with e
  · exact hi.elim (pack_cover hk h) id
  · rw [((pack_keys hk h hj e).1 false).2.2]
theorem pack_showing (r n l) : covered t i r n l o = covered t i r n l o' := by
  have c : MoulinHelped.Adaptive.Packed.cover t i o i = MoulinHelped.Adaptive.Packed.cover t i o' i := by
    unfold MoulinHelped.Adaptive.Packed.cover; dsimp only
    rw [if_pos rfl, if_pos rfl, pack_tie hk h, sum_congr rfl fun j hj => by rw [((pack_keys hk h (mem_erase.1 hj).2 (mem_erase.1 hj).1).1 false).1.2]]
  simp only [covered, pack_held hk h, pack_covers hk h (.inr c)]
theorem pack_pad (f : Fin 32) (n : ℕ) (x : Vals) :
    cut (n, 0) (x + padOver i t.parties o.streams (.opening f)) = cut (n, 0) (x + padOver i t.parties o'.streams (.opening f)) := by
  have (m : ℕ) : (padOver i t.parties o.streams (.opening f) m).1 = (padOver i t.parties o'.streams (.opening f) m).1 := by
    unfold padOver; split_ifs
    · simp only [Finset.sum_apply, Prod.fst_sum]
      refine sum_congr rfl fun j hj => ?_
      have u := (pack_keys hk h (mem_erase.1 hj).2 (mem_erase.1 hj).1).2 f
      split_ifs <;> simp only [nth, Pi.neg_apply, Prod.fst_neg] <;> split_ifs <;> simp only [(u _).1, (u _).2]
    · rfl
  funext m; simp only [cut, Pi.add_apply, Prod.fst_add, this, Nat.not_lt_zero, if_false]
end Packed
section
variable (hG : G.Ok) (ht : t.Ok) (h : Alike t i o o') (P : Plan)
include hG ht h
omit hG ht h in
theorem count_none {b : Bool} (hd : ¬ (b = true ∨ t.receivers = ∅)) : P.count t b = (0, 0) := by
  cases t <;> cases b <;> simp_all [Plan.count, Task.receivers]
theorem curve_eq (hi : i ∈ t.dealers) (b : Bool) (hd : b = true ∨ t.receivers = ∅) (x : ℕ) : o.curve t i b x = o'.curve t i b x := by
  have e (j : Party G) (hj : j ∈ t.seeded b i) : (o.streams j).1 (.point b) = (o'.streams j).1 (.point b) := by
    have s : j ∈ t.dealtTo b := List.mem_toFinset.1 (seeded_subset hG ht b hi (List.mem_toFinset.2 hj))
    have ne : j ≠ i := by rintro rfl; exact not_mem_seeded hG ht b hd hi hj
    exact (((h.keys j (mem_all (seat_all s) ne)).1.2 (partner_of_seat hi s ne)).1 b).1
  unfold PartyState.curve
  exact through_congr fun j hj => by rw [e j (List.mem_toFinset.1 hj)]
theorem entry_eq (b : Bool) : P.entry t i o b = P.entry t i o' b := by
  funext j; unfold Plan.entry
  by_cases hd : b = true ∨ t.receivers = ∅
  swap
  · have z (w : ℕ) : ceilDiv 0 w = 0 := by unfold ceilDiv; rcases w with _ | w <;> simp
    have c (v : Vals) : cut (0, 0) v = 0 := by funext n; simp [cut]
    simp only [count_none P hd, z, c]
  split_ifs with u
  · rw [curve_eq hG ht h u.1 b hd,
      (((h.keys j (mem_all (seat_all u.2.1) u.2.2.1)).1.2 (partner_of_seat u.1 u.2.1 u.2.2.1)).1 b).2]
  · rfl
theorem points_eq (b : Bool) : P.points t i o b = P.points t i o' b := by
  unfold Plan.points; split_ifs
  · unfold Plan.outputs
    by_cases hd : b = true ∨ t.receivers = ∅
    swap; · rw [count_none P hd]; funext n; simp [cut]
    congr 1; funext n
    refine sum_congr rfl fun j hj => ?_
    have d := List.mem_toFinset.1 hj
    by_cases e : j = i
    · simp only [if_pos e, curve_eq hG ht h (e ▸ d) b hd]
    · have := ((h.keys j (mem_all (.inl (dealer_old d)) e)).2.2 (partner_of_dealer d e)).1 b
      simp only [if_neg e, this.1, this.2, h.handed]
  · rfl
theorem held_eq : P.eval t i o = P.eval t i o' := by funext x; simp only [Plan.eval, points_eq hG ht h]
theorem cx_eq : P.nonceMask t i o = P.nonceMask t i o' := by
  unfold Plan.nonceMask; split_ifs with c
  · exact points_eq hG ht h P true
  · unfold nonceMask; rw [pack_points c h]
theorem padded_eq (f n : ℕ) (x : ℕ → Moulin.Fp) : o.padded t i f n x = o'.padded t i f n x := by
  have (m : ℕ) : (padOver i t.dealers.toFinset o.streams (.opening (.ofNat 32 f)) m).1 =
      (padOver i t.dealers.toFinset o'.streams (.opening (.ofNat 32 f)) m).1 := by
    unfold padOver; split_ifs
    · simp only [Finset.sum_apply, Prod.fst_sum]
      refine sum_congr rfl fun j hj => ?_
      have d := List.mem_toFinset.1 (mem_of_mem_erase hj); have e := ne_of_mem_erase hj
      have u := h.keys j (mem_all (.inl (dealer_old d)) e)
      have u1 := (u.1.2 (partner_of_dealer d e)).2.2 (.ofNat 32 f); have u2 := (u.2.2 (partner_of_dealer d e)).2.2 (.ofNat 32 f)
      split_ifs <;> simp only [nth, Pi.neg_apply, Prod.fst_neg] <;> split_ifs <;> simp only [u1, u2]
    · rfl
  funext m; simp only [PartyState.padded, cut, Pi.add_apply, Prod.fst_add, this, Nat.not_lt_zero, if_false]
theorem round_eq : padOver i t.rounders o.streams .rounding = padOver i t.rounders o'.streams .rounding := by
  unfold padOver; split_ifs
  · refine sum_congr rfl fun j hj => ?_
    have d := List.mem_toFinset.1 (rounders_subset hG ht (mem_of_mem_erase hj)); have e := ne_of_mem_erase hj
    have u := h.keys j (mem_all (.inl (dealer_old d)) e)
    rw [(u.1.2 (partner_of_dealer d e)).2.1, (u.2.2 (partner_of_dealer d e)).2.1]
  · rfl
theorem late_eq : padOver i (t.padSet i) o.streams .online = padOver i (t.padSet i) o'.streams .online := by
  unfold padOver; split_ifs
  · refine sum_congr rfl fun j hj => ?_
    have m : j ∈ t.parties ∨ j ∈ t.receivers := by
      have := mem_of_mem_erase hj; unfold Task.padSet at this; split_ifs at this
      exacts [.inr this, .inl (t.holders_subset this)]
    have u := h.keys j (mem_all m (ne_of_mem_erase hj))
    rw [u.1.1, u.2.1]
  · rfl
theorem field_eq : P.roundingMessage t i o = P.roundingMessage t i o' := by
  unfold Plan.roundingMessage; split_ifs with r
  · have s : P.additiveShare t i o = P.additiveShare t i o' := by
      funext n; simp only [Plan.additiveShare, Plan.weightedMask, cx_eq hG ht h, round_eq hG ht h]
    funext n
    simp only [cut, Nat.not_lt_zero, if_false]
    split_ifs with l
    · have d : o.dither (n / 2816) = o'.dither (n / 2816) := h.dith _ (by rw [seedCount, if_pos r]; omega)
      simp only [Pi.add_apply, Pi.sub_apply, ofQ, Plan.roundedShare, s, d, Plan.weightedMask, cx_eq hG ht h, round_eq hG ht h]
    · rfl
  · rfl
theorem audit_eq (r : Broadcast G) (hr : r.audited ⊆ range t.candidates) : P.audit t i o r = P.audit t i o' r := by
  unfold Plan.audit
  simp only [cx_eq hG ht h]; congr 1; funext c
  split_ifs with u
  · rw [h.dith c (by rw [seedCount, if_pos u.1]; exact mem_range.1 (hr u.2))]
  · rfl
end

def Reads (t : Task G) (i : Party G) (fin : β → Prop) : PreCommit G β → Prop
  | .done b => fin b
  | .send m k => (∀ o o', Alike t i o o' → m.body o = m.body o') ∧ ∀ r l, Reads t i fin (k r l)
  | _ => True
theorem Reads.bind {p : PreCommit G α} {f : α → PreCommit G β} {fin : α → Prop} {fin' : β → Prop} (h : Reads t i fin p)
    (hf : ∀ a, fin a → Reads t i fin' (f a)) : Reads t i fin' (p >>= f) := by
  show Reads t i fin' (p.bind f)
  induction p with
  | done a => exact hf a h
  | fail => trivial
  | send m k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => trivial
theorem reads_true {p : PreCommit G β} {fin : β → Prop} (h : Reads t i fin p) : Reads t i (fun _ => True) p := by
  induction p with
  | send m k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | _ => trivial
theorem reads_flight {m : Outgoing G (PartyState G)} (h : ∀ o o', Alike t i o o' → m.body o = m.body o') :
    Reads t i (fun _ => True) (exchange m : PreCommit G _) := ⟨h, fun _ _ => trivial⟩
theorem reads_require (p : Prop) : Reads t i (fun _ => p) (require p : PreCommit G _) := by
  unfold require; split_ifs with h; exacts [h, trivial]
theorem reads_fitted (s : Finset (Party G)) (f : ℕ) (l) : Reads t i (fun _ => True) (fitted s f l : PreCommit G _) := by
  unfold fitted; cases fit G.point s f l <;> trivial
theorem reads_listing {s e : Finset (Party G)} {x : PartyState G → Vals} (h : ∀ o o', Alike t i o o' → x o = x o') :
    Reads t i (fun _ => True) (listing i s e x : PreCommit G _) := ⟨fun o o' a => by simp only [h o o' a], fun _ _ => trivial⟩
theorem reads_coin {x : PartyState G → Vals} (h : ∀ o o', Alike t i o o' → x o = x o') : Reads t i (fun _ => True) (openCoin t i x) :=
  (reads_listing h).bind fun _ _ => (reads_fitted ..).bind fun _ _ => trivial
variable (hG : G.Ok) (ht : t.Ok) (P : Plan)
include hG ht
theorem reads_summing {n R} {x : PartyState G → ℕ → _} (h : ∀ o o', Alike t i o o' → x o = x o') :
    Reads t i (fun _ => True) (foldRound t i n R x) :=
  (reads_flight fun o o' a => by simp only [h o o' a, padded_eq hG ht a]).bind fun _ _ => trivial
theorem reads_shows (p : Program Affine β) : ∀ at' seen n (x : PartyState G → Message G), (∀ o o', Alike t i o o' → x o = x o') →
    Reads t i (fun _ => True) (P.openings t i p at' seen n x) := by
  induction p with
  | done b => exact fun _ _ _ _ _ => trivial
  | fail => exact fun _ _ _ _ _ => trivial
  | step c k ih =>
    exact fun _ _ _ x h => ⟨fun o o' a => by simp only [h o o' a, padded_eq hG ht a, held_eq hG ht a],
      fun _ _ => ih _ _ _ _ _ fun _ _ _ => rfl⟩
theorem reads_check (l : List OpenedRelation) (n : ℕ) : Reads t i (fun _ => True) (P.check t i l n) := by
  unfold Plan.check
  refine (reads_coin fun o o' a => by simp only [held_eq hG ht a, points_eq hG ht a]).bind fun r₀ _ => ?_
  refine (reads_summing hG ht fun o o' a => by simp only [held_eq hG ht a]).bind fun τ₂ _ => ?_
  refine (reads_coin fun o o' a => by simp only [held_eq hG ht a]).bind fun r₁ _ => ?_
  refine (reads_summing hG ht fun o o' a => by simp only [held_eq hG ht a]).bind fun τ₄ _ => ?_
  refine (reads_coin fun o o' a => by simp only [held_eq hG ht a]).bind fun r₂ _ => ?_
  refine (reads_require _).bind fun _ _ => ?_
  refine (reads_listing fun o o' a => by simp only [held_eq hG ht a, points_eq hG ht a]).bind fun _ _ => ?_
  exact (reads_fitted ..).bind fun _ _ => (reads_require _).bind fun _ _ => (reads_fitted ..).bind fun _ _ => trivial
def Outs (t : Task G) (i : Party G) (κ : PrepResult G) : Prop := ∀ o o', Alike t i o o' → κ.out i o = κ.out i o'
theorem pack_shows (hk : t.slots ≠ 0) {r : Broadcast G} (hr : r.audited ⊆ range t.candidates) (p : Program Affine β) : ∀ n seen u,
    Reads t i (fun _ => True) (openings t i r p n seen u) := by
  induction p with
  | done b => exact fun _ _ _ => trivial
  | fail => exact fun _ _ _ => trivial
  | step c k ih =>
    intro n seen u; unfold openings
    by_cases c : n < 11
    · rw [if_pos c]
      exact ⟨fun o o' a => by simp only [audit_eq hG ht a t.plan r hr, pack_showing hk a, padded_eq hG ht a, pack_held hk a], fun _ _ => ih ..⟩
    · rw [if_neg c]
      refine ⟨fun o o' a => by simp only [pack_showing hk a], fun _ _ => ?_⟩
      dsimp only; split <;> trivial
omit hG ht in
theorem pack_check (hk : t.slots ≠ 0) (l l') : Reads t i (fun _ => True) (check t i l l') := by
  have sum {n R σ x x' m} (h : ∀ o o', Alike t i o o' → x o = x o' ∧ x' o = x' o' ∧ m o = m o') :
      Reads t i (fun _ => True) (MoulinHelped.Adaptive.Packed.foldRound t i n R σ x x' m) :=
    (reads_flight fun o o' a => by simp only [(h o o' a).1, (h o o' a).2.1, (h o o' a).2.2, pack_pad hk a]).bind fun _ _ => trivial
  unfold check
  refine (reads_listing fun o o' a => by simp only [pack_points hk a]).bind fun _ _ => (reads_fitted ..).bind fun _ _ => ?_
  refine (reads_require _).bind fun _ _ => ?_
  refine (sum fun o o' a => by simp only [pack_held hk a, pack_points hk a, and_self]).bind fun τ₂ _ => ?_
  refine (reads_coin fun o o' a => by simp only [pack_points hk a]).bind fun r₁ _ => ?_
  refine (sum fun o o' a => by simp only [pack_held hk a, pack_points hk a, and_self]).bind fun τ₄ _ => ?_
  refine (reads_coin fun o o' a => by simp only [pack_points hk a]).bind fun r₂ _ => ?_
  refine (reads_require _).bind fun _ _ => ?_
  refine (reads_listing fun o o' a => by simp only [fitOf, pack_held hk a, pack_points hk a]).bind fun _ _ => ?_
  exact (reads_fitted ..).bind fun _ _ => (reads_fitted ..).bind fun _ _ => reads_true (reads_require _)
theorem pack_engine (hk : t.slots ≠ 0) : Reads t i (Outs t i) (engine t i) := by
  unfold engine
  refine (reads_flight fun o o' a => by simp only [pack_entry hk a, pack_toldCovers hk a]).bind fun _ _ => ?_
  refine (reads_flight fun o o' a => by simp only [pack_showing hk a, field_eq hG ht a]).bind fun r _ => ?_
  refine (reads_require _).bind fun _ hr => (pack_shows hG ht hk hr.2 _ _ _ _).bind fun _ _ => ?_
  refine (pack_check hk _ _).bind fun _ _ => (reads_flight fun _ _ _ => rfl).bind fun _ _ => (reads_require _).bind fun _ _ o o' a => ?_
  simp only [pack_held hk a, pack_points hk a]
theorem reads_member : Reads t i (Outs t i) (P.party t i) := by
  unfold Plan.party
  refine (reads_flight fun _ _ _ => rfl).bind fun _ _ => ?_
  by_cases hk : t.slots ≠ 0
  · rw [if_pos hk]; exact pack_engine hG ht hk
  rw [if_neg hk]
  refine (reads_flight fun o o' a => by simp only [funext (entry_eq hG ht a P)]).bind fun _ _ => ?_
  split_ifs with hn
  · unfold Plan.engine
    refine (reads_flight fun o o' a => by simp only [padded_eq hG ht a, held_eq hG ht a, field_eq hG ht a]).bind fun r _ => ?_
    refine (reads_require _).bind fun _ hr => ?_
    refine (reads_shows hG ht P _ _ _ _ _ fun o o' a => by simp only [audit_eq hG ht a P _ (Task.cands_plain (not_not.1 hk) ▸ hr.2.2)]).bind fun _ _ => ?_
    refine (reads_check hG ht P _ _).bind fun _ _ => (reads_flight fun _ _ _ => rfl).bind fun _ _ o o' a => ?_
    simp only [held_eq hG ht a, points_eq hG ht a]
  · refine (reads_flight fun _ _ _ => rfl).bind fun _ _ o o' a => ?_
    funext x
    cases x <;> simp only [points_eq hG ht a]
    split_ifs with hi
    · have d : i ∈ t.dealers := by
        cases t with
        | reshare S k ρ => exact (mem_sort _).2 hi
        | _ => exact absurd rfl hn
      simp only [curve_eq hG ht a d true (.inl rfl)]
    · rfl
end MoulinHelped.Adaptive.OnBytes.Linking.Step
