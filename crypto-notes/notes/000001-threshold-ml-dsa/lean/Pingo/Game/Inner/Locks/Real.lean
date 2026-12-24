import Pingo.Game.Inner.Locks.Links
import Pingo.Game.Inner.Locks.Frame
import Pingo.Game.Inner.Locks.Commute

/-! # Pingo: behind the protocol of the game on keys, the front is stage 8 -/
noncomputable section
namespace Pingo.Game.Locks
open Classical Finset Function
open Common Common.Threshold Coin Relation
open Ledger Seeds.Lock
variable {Γ : Family} {C : Finset (Party Γ)} {few : #C ≤ Γ.row.f} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {s s₀ : St Γ}
  {vw pid : Dig} {x : Pingo.Scene Γ} {b : Serial} {L : Layout Γ} {j q : Place Γ} {p : Slot Γ} {i : Party Γ} {ξ : F} {f : Prop} {tab : Fips}
  {t : Streams Γ} {ρ : Record (Label Γ) Γ.places Γ.row.f}

/-- The protocol of the game on keys, on the streams `t`. -/
def realHost (t : Streams Γ) (z : Call Γ) (ρ : Record (Label Γ) Γ.places Γ.row.f) : PMF (Option F × Record (Label Γ) Γ.places Γ.row.f) :=
  .pure (step t ρ z)
variable (few s₀) in
structure Tied (l : Ledger Γ) (s : St Γ) (ρ : Record (Label Γ) Γ.places Γ.row.f) : Prop where
  tapes : s.tapes = s₀.tapes
  hid : s.hid = s₀.hid
  legal : Legal C l
  scene : ∀ w z, ρ.scene w = some z → Names few l s₀ w z
  sent : ∀ w j, j ∈ ρ.sent w → ∃ p, Slotted l w j p ∧ l.Has (.part w.1 j p)
theorem Tied.keep (h : Tied few s₀ l s ρ) {y : Inner Γ} {a : y.Ans} {s' : St Γ} (u : l.Allows C s.tapes s.pick y)
    (e : s'.tapes = s.tapes) (e' : s'.hid = s.hid) : Tied few s₀ (⟨y, a⟩ :: l) s' ρ :=
  ⟨e.trans h.tapes, e'.trans h.hid, h.legal.cons a u, fun w z k => (h.scene w z k).keep u,
    fun w j k => let ⟨p, c, d⟩ := h.sent w j k; ⟨p, c.keep u, d.cons⟩⟩
/-- The record after a label is named. -/
def Tied.name (ρ : Record (Label Γ) Γ.places Γ.row.f) (w : Label Γ) (z : Seeds.Lock.Scene Γ.places Γ.row.f) :
    Record (Label Γ) Γ.places Γ.row.f := { ρ with scene := update ρ.scene w (some z) }
theorem Tied.step_name (h : Tied few s₀ l s ρ) (e : found l vw = some (x, pid, b, L)) :
    step t ρ (.name (vw, L.S q) (named few s L x vw q)) = (none, Tied.name ρ (vw, L.S q) (named few s L x vw q)) := by
  simp only [Seeds.Lock.step, Tied.name]
  split_ifs with c
  · rfl
  · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 c
    rw [named_congr few s₀ L x vw q h.tapes h.hid, ← (h.scene _ z hz).eq e, ← hz, update_eq_self]
theorem Tied.named (h : Tied few s₀ l s ρ) (e : found l vw = some (x, pid, b, L)) :
    Tied few s₀ l s (Tied.name ρ (vw, L.S q) (named few s L x vw q)) := by
  refine ⟨h.tapes, h.hid, h.legal, fun w z k => ?_, h.sent⟩
  by_cases c : w = (vw, L.S q)
  · subst c
    simp only [Tied.name, update_self, Option.some.injEq] at k
    exact ⟨x, pid, b, L, q, e, rfl, k ▸ named_congr few s₀ L x vw q h.tapes h.hid⟩
  · exact h.scene w z ((update_of_ne c _ _).symm.trans k)

/-- The front on an allowed part. -/
theorem real_part (r : Lasting.OnLine Γ.row) (h : Tied few s₀ l s ρ) (u : l.Allows C s.tapes s.pick (.part vw j p))
    (e : found l vw = some (x, pid, b, L)) : ∃ s' ρ', under (realHost t) (front few key part) (.inr (.part vw j p)) (((l, f, s), tab), ρ) =
      .pure (x.partAt (merge C L s.tapes (plant s.hid t)) L vw (Γ.seat j b p) j,
        ((⟨.part vw j p, x.partAt (merge C L s.tapes (plant s.hid t)) L vw (Γ.seat j b p) j⟩ :: l, f, s'), tab), ρ') ∧
      (∀ H K Λ, recast s' H K Λ = recast s H K Λ) ∧ ∀ a, Tied few s₀ (⟨.part vw j p, a⟩ :: l) s' ρ' := by
  have h' := h.named (q := Γ.seat j b p) e
  have n : j ∉ ρ.sent (vw, L.S (Γ.seat j b p)) := fun m => by
    obtain ⟨p', c, d⟩ := h.sent _ j m
    cases c.eq r e; exact u.1 d
  refine ⟨after C l s vw x b L j p (x.partAt (merge C L s.tapes (plant s.hid t)) L vw (Γ.seat j b p) j),
    ⟨update ρ.scene (vw, L.S (Γ.seat j b p)) (some (named few s L x vw (Γ.seat j b p))),
      update ρ.sent (vw, L.S (Γ.seat j b p)) (insert j (ρ.sent (vw, L.S (Γ.seat j b p))))⟩, ?_, ?_, fun a => ?_⟩
  · simp only [under, front_part u e, ask, lawWith_call_seq, realHost, PMF.pure_bind, h.step_name e]
    simp only [Seeds.Lock.step, Tied.name, update_self, Option.elim_some, named_corrupt, honest_part h.legal u e, n, not_false_eq_true, and_self,
      if_true, lawWith_pure, PMF.pure_map, Option.getD_some, push, named_sends few s L x vw _ r]
  · intro H K Λ; unfold after; split_ifs <;> rfl
  · have k := h'.keep (a := a) (s' := s) u rfl rfl
    refine ⟨?_, ?_, k.legal, k.scene, fun w j' m => ?_⟩
    · unfold after; split_ifs <;> exact h.tapes
    · unfold after; split_ifs <;> exact h.hid
    · by_cases c : w = (vw, L.S (Γ.seat j b p))
      · subst c
        simp only [update_self, mem_insert] at m
        rcases m with rfl | m
        · exact ⟨p, ⟨x, pid, b, L, found_keep u e, rfl⟩, has_cons.2 (.inl rfl)⟩
        · exact k.sent _ _ m
      · exact k.sent _ _ (by simpa only [update_of_ne c, Tied.name] using m)
/-- The front on a test of the key of an honest keeper. -/
theorem real_try (h : Tied few s₀ l s ρ) (e : found l vw = some (x, pid, b, L)) (hq : L.S q ∉ C) (hk : q ∈ Γ.keepers b) :
    let a := tried C l s vw x b L q (if keyAt (merge C L s.tapes (plant s.hid t)) L vw q = ξ then some ξ else none)
    under (realHost t) (front few key part) (.inr (.tryKey vw (L.S q) ξ)) (((l, f, s), tab), ρ) =
      .pure (a.1, ((⟨.tryKey vw (L.S q) ξ, a.1⟩ :: l, f, a.2), tab), Tied.name ρ (vw, L.S q) (Locks.named few s L x vw q)) := by
  simp only [under, front_try e hq hk, ask, lawWith_call_seq, realHost, PMF.pure_bind, h.step_name e]
  simp only [Seeds.Lock.step, Tied.name, update_self, Option.bind_some, lawWith_pure, PMF.pure_map, named_secret]

variable (s₀ t) in
/-- The state of stage 8 that belongs to a state of the front. -/
def strip (w : Whole Γ) : Whole Γ := ((w.1.1, w.1.2.1, recast w.1.2.2 (plant s₀.hid t) (fun _ _ => none) fun _ => none), w.2)
theorem real_step (r : Lasting.OnLine Γ.row) (z : Bytes ⊕ Inner Γ) (h : Tied few s₀ l s ρ) :
    (under (realHost t) (front few key part) z (((l, f, s), tab), ρ)).map (fun v => (v.1, strip s₀ t v.2.1)) =
      hostAt 8 C key part z (strip s₀ t ((l, f, s), tab)) ∧
    ∀ v ∈ (under (realHost t) (front few key part) z (((l, f, s), tab), ρ)).support, Tied few s₀ v.2.1.1.1 v.2.1.1.2.2 v.2.2 := by
  have at' L : (recast s (plant s₀.hid t) (fun _ _ => none) fun _ => none).at C L = merge C L s.tapes (plant s.hid t) := h.hid ▸ rfl
  set s' := recast s (plant s₀.hid t) (fun _ _ => none) fun _ => none with hs'
  have ha {y} : hostAt 8 C key part y (strip s₀ t ((l, f, s), tab)) = hostAt 8 C key part y ((l, f, s'), tab) := rfl
  rcases plain_or z with c | ⟨vw, j, p, rfl⟩ | ⟨vw, i, ξ, rfl⟩
  · rw [under_sample _ (front_plain c _), PMF.map_comp]
    refine ⟨(hostAt_recast (h.hid ▸ alike_plant _ _) c f tab).symm, fun v hv => ?_⟩
    obtain ⟨v', hv', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
    exact hostAt_keeps (I := fun l s => Tied few s₀ l s ρ) (fun l s t y h u v m =>
      h.keep u ((frame C key part l y s).law t v m).tapes ((frame C key part l y s).law t v m).hid) z _ h v' hv'
  · by_cases u : l.Allows C s.tapes s.pick (.part vw j p)
    · obtain ⟨x, pid, b, L, e⟩ := found_part u
      obtain ⟨s₁, ρ', e₁, e₂, e₃⟩ := real_part (key := key) (part := part) (f := f) (tab := tab) (t := t) r h u e
      rw [e₁, PMF.pure_map, ha, hostAt_allowed (s := s') u, eight_part e, lawWith_pure, PMF.pure_map, at', strip, e₂]
      exact ⟨rfl, fun v hv => by rw [(PMF.mem_support_pure_iff _ _).1 hv]; exact e₃ _⟩
    · rw [under_sample _ (front_refused u), PMF.pure_map, PMF.pure_map, ha, hostAt_refused (s := s') u]
      exact ⟨rfl, fun v hv => by rw [(PMF.mem_support_pure_iff _ _).1 hv]; exact h⟩
  · rw [ha, hostAt_allowed (s := s') (x := .tryKey vw i ξ) trivial]
    by_cases c : ∃ x pid b L, found l vw = some (x, pid, b, L) ∧ ∃ q, L.S q = i ∧ i ∉ C ∧ q ∈ Γ.keepers b
    · obtain ⟨x, pid, b, L, e, q, rfl, hq, hk⟩ := c
      rw [real_try h e hq hk, PMF.pure_map, eight_try e hq hk, lawWith_pure, PMF.pure_map, at']
      refine ⟨?_, fun v hv => ?_⟩
      · have m : Released C l (merge C L s.tapes (plant s.hid t)) L b x vw q = Released C l s.tapes L b x vw q := by
          simp only [Released, agree_merge.clears]
        simp only [tried, m, strip]
        by_cases k : keyAt (merge C L s.tapes (plant s.hid t)) L vw q = ξ
        · simp only [k, if_true, reduceCtorEq, if_false, ne_eq, not_true_eq_false]
          by_cases o : Released C l s.tapes L b x vw q
          · simp only [if_pos o]; rfl
          · simp only [if_neg o]; rfl
        · simp only [k, if_true, if_false, ne_eq, not_false_eq_true]; rfl
      · rw [(PMF.mem_support_pure_iff _ _).1 hv]
        refine (h.named e).keep (y := .tryKey ..) trivial ?_ ?_ <;> unfold tried <;> split_ifs <;> rfl
    · have m := front_miss (s := s) (few := few) (key := key) (part := part) (ξ := ξ) (f := f) (t := tab) fun x pid b L e k => c ⟨x, pid, b, L, e, k⟩
      have : stage C key part 8 l (.tryKey vw i ξ) s' = pure (none, s') := by
        rcases e : found l vw with _ | ⟨x, pid, b, L⟩
        exacts [eight_try_none e, eight_try_miss e fun k => c ⟨x, pid, b, L, e, k⟩]
      rw [this, under, m, lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map, PMF.pure_map]
      exact ⟨rfl, fun v hv => by rw [(PMF.mem_support_pure_iff _ _).1 hv]; exact h.keep (y := .tryKey ..) trivial rfl rfl⟩
end Pingo.Game.Locks
