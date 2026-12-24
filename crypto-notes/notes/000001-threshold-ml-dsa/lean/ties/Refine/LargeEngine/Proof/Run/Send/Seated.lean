import Refine.LargeEngine.Proof.Run.Send.Gate
/-! The messages of places by values. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test Code)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Proof
namespace Sends
variable {r : run.Run} {s : Party}

/-! ## Places of values among the new wires -/
section
variable {P : Plan} {st : Step} {a : To} {w : Words} (hk : st.kind = .Values a w)
include hk
theorem sent_le (h : Valid P.terms) : sentPlanes P st ≤ P.terms.slots.val * lanes st.ring ∧ heldPlanes st ≤ P.terms.slots.val * lanes st.ring := by
  have := values_le h st.ring
  cases a <;> simp only [sentPlanes, heldPlanes, hk] <;> omega
variable {n v i : ℕ} (hT : Takes a st.ring n) (hv : v < sentPlanes P st) (hi : i < n)
include hT hv hi
theorem spot_lt (h : ¬ (a = .Packed ∨ Widens a)) :
    (spot st.ring a n v i).1 < heldPlanes st ∧ (spot st.ring a n v i).2 < (gives a P.terms.slots.val st.ring n).2 := by
  have four : st.ring ≠ .Q → lanes st.ring = 4 := by cases st.ring <;> simp [lanes]
  have := index_lt hv hi
  cases a <;> simp only [sentPlanes, heldPlanes, hk, spot, gives, Takes] at hv hT this ⊢
  case Rows =>
    rw [four hT.1, Nat.mul_right_comm] at this ⊢
    omega
  case Slots =>
    rw [four hT] at hv ⊢
    exact ⟨by omega, index_lt (by omega) hi⟩
  all_goals first | omega | simp [Widens] at h
theorem seat_lt (h : a = .Packed ∨ Widens a) (y : List (Pt st.ring)) :
    (seat a n v i).1 < (seats P.terms st.ring a y).rows ∧ (seat a n v i).2 < (gives a P.terms.slots.val st.ring n).2 := by
  have four : st.ring ≠ .Q → lanes st.ring = 4 := by cases st.ring <;> simp [lanes]
  have four' : (wider st.ring).isSome → lanes st.ring = 4 := by cases st.ring <;> simp [lanes, wider]
  have := index_lt (Nat.mod_lt v (by omega : 0 < 4)) hi
  cases a <;> simp [sentPlanes, hk, seat, seats, gives, Takes, Widens] at hv hT h ⊢
  case Packed => rw [four hT] at hv; omega
  case Coordinates p =>
    rw [four' hT.1] at hv
    obtain ⟨-, e | e, d⟩ := hT <;> simp only [e, max_self, show max 8 1 = 8 from rfl] at d ⊢ <;> omega
  case Level => omega
end
theorem seats_cols (h : Seen r s) {ρ : Ring} (hq : ρ ≠ .Q) (a : To) : (seats s.plan.terms ρ a (weightsOf s.plan.terms ρ s.me)).cols = 8 := by
  have := Nat.div_self h.valid.slots.1
  have : coords ρ = 8 := by cases ρ <;> simp_all [coords]
  unfold seats
  dsimp only
  split <;> simp [weights_length, *]

section
variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ] (e : ρ ≠ .Huge)
include e
theorem minus_at (hq : ρ ≠ .Q) (x : Slice (UScalar ty)) {n : ℕ} {f : ℕ → ℤ} (hx : Plane ρ n x.val f) (i : Usize) (hi : i.val < n) :
    H.BaseInst.get x i ⦃ a => H.BaseInst.neg a ⦃ b => (b.val : ZMod (size ρ)) = -f i.val ⦄ ⦄ := by
  refine spec_mono (Calls.Base.get_spec H.BaseInst x i (hi.trans_le hx.room)) fun a ha => ?_
  have lt := hx.reduced i.val
  rw [Nat.mod_eq_of_lt (lt.trans_le (by cases ρ <;> simp_all [size]))] at ha
  have g : Good ρ a := by cases ρ <;> simp_all [Good, size]
  refine spec_mono (Calls.Base.neg_spec H.BaseInst a _ e (isScalar_self g)) fun b hb => ?_
  have := hb.down
  rw [scalar_of_ne e, scalar_of_ne e, ha] at this
  simpa [← hx.inside _ hi, see] using this
theorem seated_loop (hq : ρ ≠ .Q) (a : To) (ha : ∀ p, a = .Coordinates p → 1 ≤ p.val) (x m : Planes Self (UScalar ty)) (g k : Grid)
    (hx : Holds ρ x g) (hm : Holds ρ m k) (hs : ∀ v < g.planes, ∀ i < g.count, (seat a g.count v i).1 < k.planes ∧ (seat a g.count v i).2 < k.count)
    (n : Usize) (hn : n.val = g.planes * g.count) : run.Run.send_seated_loop H ⟨0#usize, n⟩ a x m ⦃ x' =>
      Holds ρ x' { g with val := fun v i => g.val v i - k.val (seat a g.count v i).1 (seat a g.count v i).2 } ⦄ := by
  unfold run.Run.send_seated_loop
  refine index_loop _ (fun j (y : Planes Self (UScalar ty)) => Holds ρ y ⟨g.planes, g.count, fun v i =>
    g.val v i - if v * g.count + i < j then k.val (seat a g.count v i).1 (seat a g.count v i).2 else 0⟩) _ _ _ _ (by simp)
    (hx.congr_int rfl rfl fun _ _ _ _ => by simp) ?_ ?_
  · intro j it it' y hj en h
    obtain ⟨v, hv, i, hi, ej⟩ := split_index (hn ▸ hj)
    have c : y.count.val = g.count := h.count
    have caps := hx.caps
    simp only [run.Run.send_seated_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v', hv'⟩
    step as ⟨i', hi'⟩
    rw [c, ej, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero] at hv'
    rw [c, ej, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi] at hi'
    subst hv' hi'
    step with (carried_holds.1 (Laws.words64 H.BaseInst)).2 a y.count v' i' ha (by omega) (by omega) (by omega) as ⟨p, u, hp⟩
    obtain ⟨b1, b2⟩ := hs _ hv _ hi
    rw [c] at hp
    have e1 : p.val = (seat a g.count v'.val i'.val).1 := congrArg Prod.fst hp
    have e2 : u.val = (seat a g.count v'.val i'.val).2 := congrArg Prod.snd hp
    step with Calls.Planes.plane_mut_spec H.BaseInst y _ h v' hv as ⟨z, back, hz, hback⟩
    step with Calls.Planes.plane_spec H.BaseInst m _ hm p (e1 ▸ b1) as ⟨z', hz'⟩
    step with minus_at H e hq z' hz' u (e2 ▸ b2) as ⟨b, hb⟩
    step with hb as ⟨d, hd⟩
    step with Calls.Base.put_spec H.BaseInst z i' d (hi.trans_le hz.room) as ⟨q, _, hq'⟩
    refine ⟨_, rfl, (hback q (fun i => g.val v'.val i - if v'.val * g.count + i < j.val + 1 then
      k.val (seat a g.count v'.val i).1 (seat a g.count v'.val i).2 else 0)
      (hz.add (hq' hz.reduced fun c => absurd c hq) (fun i _ => ?_) fun i c _ => if_neg ?_)).congr_int rfl rfl fun c hc i hi' => ?_⟩
    · by_cases c : i = i'.val
      · subst c; simp [ej, hd, e1, e2, sub_eq_add_neg]
      · simp only [if_neg c, add_zero, show v'.val * g.count + i < j.val + 1 ↔ v'.val * g.count + i < j.val by omega]
    · have : g.count ≤ i := c
      omega
    · rw [setPlane_val]
      split
      · subst_vars; rfl
      · have hi' : i < g.count := hi'
        have : c * g.count + i ≠ j.val := fun u => by
          rcases Nat.lt_or_gt_of_ne ‹c ≠ v'.val› with u | u <;> have := succ_mul_le (n := g.count) u <;> omega
        simp only [show c * g.count + i < j.val + 1 ↔ c * g.count + i < j.val by omega]
  · intro it it' y en h
    simp only [run.Run.send_seated_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h.congr_int rfl rfl fun c hc i hi => by simp only [hn, if_pos (index_lt hc hi)]⟩
end

theorem wideEq (a : To) : To.wide a = ok (decide (Widens a)) := by cases a <;> simp [To.wide, Widens]
theorem masks_spec [W : Fact Words64] (h : Seen r s) (st : Step) (a : To) (w : Words) {ρ : Ring} {n : ℕ} {σ : Shape}
    (ho : Has s.plan st.out (heldIn a ρ) n σ) (hw : Lies s.plan w (.Source (heldIn a ρ) σ) n) (hT : Widens a → (wider ρ).isSome) :
    run.Run.masks r st (a, w) ⦃ d => IsData d (some (ρ, wordsIn s.drafts w 0 n)) ∧
      (wordsIn s.drafts w 0 n).planes = coords (heldIn a ρ) ⦄ := by
  have one {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {τ : Ring} [HeldLaws H τ] (e : heldIn a ρ = τ) (c : Usize)
      (hc : c.val = n) : (do let p ← run.Run.draft H r w 0#usize c; H.hold p) ⦃ d => IsData d (some (heldIn a ρ, wordsIn s.drafts w 0 n)) ⦄ := by
    subst e
    step with draft_of H h hw 0#usize c rfl hc as ⟨p, hp, _⟩
    exact spec_mono (Calls.Held.hold_spec H p) fun d k => (k.2 _).2 hp
  obtain ⟨h1, h2, h3, -⟩ := ho
  rw [countAt, Build.nodeAt_lt h1] at h3
  rw [Build.nodeAt_lt h1] at h2
  simp only [run.Run.masks, Build.unc, h.plan, Build.idx _ _ h1, bind_tc_ok, Build.ringEq, wideEq, h2]
  refine spec_bind (Pₘ := fun d => IsData d (some (heldIn a ρ, wordsIn s.drafts w 0 n))) ?_ fun d hd => ?_
  · cases e : heldIn a ρ <;> simp only [reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true] <;> rw [← e]
    exacts [one onBit e _ h3, one onSmall e _ h3, one onWide e _ h3, one onQ e _ h3, one onHuge e _ h3]
  · have p := (h.ready.part h.going hw (part := 0) rfl).wordsIn_planes n
    by_cases c : Widens a
    · simp only [c, decide_true, if_true]
      refine spec_mono ((carried_holds.1 W.out).1 d _ hd) fun d' k => ⟨?_, p⟩
      have := hT c
      cases ρ <;> simp_all [heldIn, wider, image]
    · simp only [c, decide_false, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨by simpa [heldIn, c] using hd, p⟩

end Sends
end Refine.LargeEngine
