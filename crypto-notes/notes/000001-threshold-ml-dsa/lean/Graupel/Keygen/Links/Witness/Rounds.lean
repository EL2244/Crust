import Graupel.Keygen.Links.Witness.Walk
/-! # Each round of the relay, for fixed answers -/
noncomputable section
namespace Graupel.Keygen.Links.Relay.Walk
open Classical Finset Function Common Common.Threshold Whole Store
open Whole.Relay (Path uploaders moves_pure through_node)
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi
variable {Λ : Tools} {W : Walk Λ} (h : W.Tied) {ι : ℕ} {j : Party}
include h

theorem moves (low : 23 ≤ ι) (high : ι ≤ 31) : Whole.Relay.Moves W.shown (W.view ι) ι ((W.part ι).reply 0 0 0 0 0) (W.view (ι + 1)) := by
  interval_cases ι
  · refine ⟨_, rfl, show _ = _ from ?_⟩
    rw [show W.shown (.inl (.expandA ((W.P.coin 0).bytes 10))) = _ from h.gives.a,
      show W.shown (.inl (.halvesSk ((W.P.coin 0).bytes 12))) = _ from h.gives.sk,
      show W.shown (.inl (.halvesOk ((W.P.coin 0).bytes 12))) = _ from h.gives.ok]
    rfl
  · exact moves_pure rfl
  · exact ⟨_, rfl, show _ = _ by rw [h.gives.bits]; rfl⟩
  · exact moves_pure rfl
  · exact ⟨_, rfl, show _ = _ by rw [h.gives.weights]; rfl⟩
  · exact moves_pure rfl
  · exact ⟨_, rfl, show _ = _ by rw [h.gives.factors]; rfl⟩
  · exact moves_pure rfl
  · exact moves_pure rfl

/-! ## Points -/
omit h in
theorem point_eq : W.path.point W.T W.N ∅ j = ∑ i ∈ uploaders W.T W.N ∅, W.deal i j :=
  sum_congr rfl fun i _ => congrArg (through W.T W.N i _ · j) (funext fun k => if_neg (notMem_empty k))
theorem sealed_eq (j : Party) : (fun k => (W.said 24 k).sealed j) = fun k => W.sealing k j := funext fun k => by
  by_cases c : k.val < W.N
  · rw [said, if_pos c]; rfl
  · rw [said, if_neg c, sealing, if_neg fun l => c (l.trans_le h.room)]
/-- Sealed points open, and the points of a party add up. -/
theorem gathered_eq (hj : j.val < W.N) {s : Seat Λ} (me : s.me = j) (points : s.points = (W.seat 28 j).points) (dealt : s.dealt = W.dealt)
    (sealed : s.sealed = fun k => W.sealing k j) : W.gathered W.T s = W.path.point W.T W.N ∅ j + 0 := by
  rw [add_zero, point_eq, ← sum_up h, ← add_sum_erase _ _ (mem_univ j), gathered, ← add_sum_erase _ _ (mem_univ j), me, points, dealt, sealed,
    pick_neg fun c => c.2 rfl, zero_add]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun k m => ?_)
  have ne := ne_of_mem_erase m
  by_cases c : k.val < W.T
  · have fair := h.fair j k hj (c.trans_le h.room)
    rw [pick_pos (c := fun k => k.val < W.T ∧ k ≠ j) ⟨c, ne⟩, if_pos c, fair, fair]
    split_ifs with f
    · rw [deal, through_node f, streams, pick_pos (c := (· ∈ follows W.T W.N k)) f]; rfl
    · dsimp only
      rw [sealing, if_pos c, pick_pos (c := fun j => Peer W.N k j ∧ j ∉ follows W.T W.N k) ⟨⟨hj, ne.symm⟩, f⟩]
      exact add_sub_cancel_right ..
  · rw [pick_neg fun e => c e.1, if_neg c]

/-! ## The tests -/
theorem checked_sum : ∑ j with j.val < W.N, W.checked W.T (W.bare 30 j) = 0 := by
  have all := Path.check_all (ρ := W.path) (fit h) (fun _ _ => rfl) h.coins
  rw [show (∑ j ∈ honest W.N ∅, (W.path.v31 W.T W.N ∅).check ((W.path.base W.N ∅).held j)) = _ from
    (map_sum (Path.checkHom _) (handed W.N ∅ 0 W.d.whole) _).symm, Path.sum_handed (fit h)] at all
  have e : ∑ j with j.val < W.N, ((W.bare 30 j).share W.T 31 + W.zero (W.bare 30 j).me 31 (W.bare 30 j).hist) = _ :=
    sum_add_distrib.trans (congrArg₂ (· + ·) (share_sum h 30 31) (zero_sum h.fair 31 (W.bare 30 0).hist))
  replace e := congrArg (·.2.2.2) e
  simp only [Prod.snd_sum, add_zero] at e
  unfold Store.checked
  refine e.trans (Eq.trans ?_ all)
  simp only [View.share, View.check, Path.checkHom, AddMonoidHom.mk'_apply]
  rfl
theorem tagged_at (hj : j.val < W.N) {e : Party → Echoed} (said : ∀ k, k.val < W.N → (W.spoken ι k).tags = W.tags (W.seat ι k) (e k)) :
    W.Tagged (W.seat ι j) e fun k => (W.said ι k).tags j :=
  tagged h.fair hj (W.seat ι) fun k l => ⟨rfl, rfl, by rw [Walk.said, if_pos l, said k l]; rfl⟩
/-- Commitments open. -/
theorem opens : ∃ x : Party → Moulin.F, ∑ k with k.val < W.N, x k = 0 ∧ ∀ k, k.val < W.N →
    let y := W.hash (Λ.sid W.name, k, W.openings k); W.vows k = (y.1, y.2 + MoulinUnaided.shareBits (x k)) :=
  ⟨_, checked_sum h, fun k l => by rw [openings, vows, if_pos l, if_pos l]; rfl⟩
theorem heard (low : 23 ≤ ι) (high : ι ≤ 31) (hj : j.val < W.N) : W.Heard (W.seat ι j) (fun k => (W.said ι k).tags j) (W.part ι) := by
  interval_cases ι
  iterate 5 trivial
  · exact tagged_at h hj fun _ _ => rfl
  · trivial
  · exact ⟨if_pos hj, tagged_at h hj fun k l => by rw [vows, if_pos l]; rfl⟩
  · exact ⟨if_pos hj, tagged_at h hj fun k l => by rw [openings, if_pos l]; rfl, opens h⟩
variable (W) in
/-- The other tests pass on the reply to round ι. -/
def Fine (ι : ℕ) : Prop := ∀ j : Party, j.val < W.N → (W.full W.T (W.seat ι j)).Passes W.T W.N (fun _ => True) (W.view (ι + 1)) ι
omit h in
theorem bit_eq (b) : (W.view 24).came (.bit b) = W.d.made.bit b := by
  show W.d.made.bit b - (W.path.own W.T W.N ∅ (.bit b) : ℤ) = _
  rw [Path.own, Finset.sum_apply, sum_eq_zero (f := fun i => (W.path.f i).own (.bit b)) fun _ _ => rfl, Int.cast_zero, sub_zero]
omit h in
theorem fine_bits (bit : W.d.made.bit = 1) : W.Fine 23 := fun _ _ b => (bit_eq b).trans (congrFun bit b)
theorem fine (bit : W.d.made.bit = 1) (sizes : W.path.Sizes W.T W.N ∅) (low : 23 ≤ ι) (high : ι ≤ 31) : W.Fine ι := by
  intro j hj
  interval_cases ι
  · exact fine_bits bit j hj
  · trivial
  · exact fun c => (congrArg (fun f : Draw => Fits (f.projected _)) (if_pos c)).mpr (sizes.2.1 j ((up h).2 c))
  · exact Path.lengths sizes
  · trivial
  · exact Path.k4_true (fit h) sizes (fun _ _ => rfl) fun _ => sum_eq_zero fun _ _ => mul_zero _
  · exact Whole.Relay.lists_plain (fit h) sizes (fun _ _ _ _ => rfl) rfl rfl (mem_all.2 hj)
  · trivial
  · trivial

/-! ## The steps -/
theorem does_first {t keys} : W.Does W.T t j (.begin W.name W.past (W.names j) keys) (W.start j) (W.spoken 23 j) (W.spot 23 j) := by
  have := does_begin (K := W.toStore) (T := W.T) (t := t) (c := none) (s := (W.start j).seat) (name := W.name) (past := W.past) (keys := keys)
    rfl rfl
  rwa [if_ctx_congr .rfl (h.masks _) fun _ => rfl] at this
theorem speak_deal {w : Ring Λ} (hw : w.names j = W.names j) : W.Gives w (Seat.speak W.T W.N
    { W.seat 24 j with draw := (W.seat 23 j).draw, points := 0 } 24) (W.spoken 24 j, W.seat 24 j) := by
  let s : Seat Λ := { W.seat 24 j with draw := (W.seat 23 j).draw, points := 0 }
  have := speak_rows (T := W.T) (s := s) hw
  by_cases c : j.val < W.T
  · have drawn : W.drawn s = W.f j := congrArg₂ (fun (f : Draw) x => { f with e := x }) (if_pos c) (h.errors j c)
    have deal : W.toStore.deal W.T s = W.deal j := by rw [Store.deal, drawn]; rfl
    rw [if_pos (c := s.me.val < W.T) c, Store.sealed, drawn, deal] at this
    refine this.mono fun _ _ e => ⟨e.1.trans (congrArg₂ Prod.mk ?_ ?_), e.2⟩
    · exact congrArg₂ (fun a b => ({ rows := a, sealed := b } : Message)) (if_pos c).symm (if_pos c).symm
    · exact congrArg₂ (fun a b => { W.seat 24 j with draw := a, points := b }) (if_pos c).symm (if_pos c).symm
  · rw [if_neg (c := s.me.val < W.T) c] at this
    refine this.mono fun _ _ e => ⟨e.1.trans (congrArg₂ Prod.mk ?_ ?_), e.2⟩
    · exact congrArg₂ (fun a b => ({ rows := a, sealed := b } : Message)) (if_neg c).symm (if_neg c).symm
    · exact congrArg₂ (fun a b => { W.seat 24 j with draw := a, points := b }) ((if_neg c).trans (if_neg c).symm) (if_neg c).symm
theorem does_round (low : 23 ≤ ι) (high : ι ≤ 31) (hj : j.val < W.N) (fine : W.Fine ι) :
    W.Does W.T (W.view 32).table j (.reply (W.part ι) (fun k => (W.said ι k).sealed j) fun k => (W.said ι k).tags j) (W.spot ι j)
      (W.spoken (ι + 1) j) (W.spot (ι + 1) j) := by
  have cut := cut_eq (W := W) low high; have moves := moves h low high; have heard := heard h low high hj; have pass := fine j hj
  have r : (W.seat ι j).round ≠ 22 := show ι ≠ 22 by omega
  have r' : ι ≠ 31 → (W.seat ι j).round ≠ 31 := id
  interval_cases ι
  · exact does_speak rfl r cut moves heard pass (r' (by decide)) fun w hw _ => speak_at rfl (speak_deal h hw)
  · rw [sealed_eq h]
    exact does_speak rfl r cut moves heard pass (r' (by decide)) fun w hw _ => speak_at rfl (speak_plain (s := W.seat 25 j) hw (.inr (.inl rfl)))
  · refine does_speak rfl r cut moves heard pass (r' (by decide)) fun w hw _ => speak_at rfl ((speak_shown (s := W.seat 26 j) hw).mono
      fun _ _ e => ⟨e.1.trans (congrArg (fun a => (({ padded := _, shown := a } : Message), _)) ?_), e.2⟩)
    exact if_ctx_congr .rfl (fun c => congrArg (Draw.projected · W.P.bits) (if_pos c)) fun _ => rfl
  · exact does_speak rfl r cut moves heard pass (r' (by decide)) fun w hw _ => speak_at rfl (speak_plain (s := W.seat 27 j) hw (.inr (.inr rfl)))
  · exact does_speak rfl r cut moves heard pass (r' (by decide)) fun w hw _ => speak_at rfl (speak_digits (s := W.seat 28 j) hw)
  · exact does_speak rfl r cut moves heard pass (r' (by decide)) fun w hw _ => speak_at
      (congrArg (fun x => { W.seat 29 j with points := x }) (gathered_eq h hj rfl rfl rfl rfl)) (speak_list (s := W.seat 29 j) hw)
  · exact does_vow rfl r cut moves heard pass rfl (s' := W.bare 30 j) rfl
  · exact does_speak rfl r cut moves heard pass (r' (by decide)) fun w hw hv => speak_at rfl
      (speak_opening (s := { W.seat 31 j with opening := 0 }) hw hv)
  · exact does_store rfl r cut moves heard pass rfl rfl
end Graupel.Keygen.Links.Relay.Walk
