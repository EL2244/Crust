import Refine.LargeEngine.Proof.Numbers.Terms
/-! # The terms of a part -/
noncomputable section
namespace Refine.LargeEngine.Proof.Numbers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Refine.SeedEngine Classical
open large_engine.points (Terms)

/-- The first k members rise and lie under n. -/
def RisingTo (n : ℕ) (m : List ℕ) (k : ℕ) : Prop := ∀ j < k, m.getD j 0 < n ∧ (j ≠ 0 → m.getD (j - 1) 0 < m.getD j 0)
theorem rising_iff (n : ℕ) (m : List ℕ) : Rising n m ↔ RisingTo n m m.length := by
  rw [Rising, ← List.isChain_iff_pairwise, List.isChain_iff_getElem]
  constructor
  · rintro ⟨h1, h2⟩ j hj
    refine ⟨by rw [List.getD_eq_getElem _ _ hj]; exact h2 _ (List.getElem_mem _), fun c => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero c
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
    exact h1 j hj
  · intro h
    refine ⟨fun j hj => ?_, fun x hx => ?_⟩
    · have := (h (j + 1) hj).2 (by omega)
      rwa [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)] at this
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have := (h j hj).1
      rwa [List.getD_eq_getElem _ _ hj] at this
theorem rising_length {n : ℕ} {m : List ℕ} (h : Rising n m) : m.length ≤ n := by
  have k : ∀ j < m.length, j ≤ m.getD j 0 := fun j => by
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj
      have := ((rising_iff n m).1 h _ hj).2 (by omega)
      have := ih (by omega)
      simp only [Nat.add_sub_cancel] at *
      omega
  by_contra c
  have := k n (by omega)
  have := ((rising_iff n m).1 h n (by omega)).1
  omega
theorem nats_getD {l : List Usize} {j : ℕ} (h : j < l.length) : (nats l).getD j 0 = l[j].val := by
  simp [nats, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem among_loop_spec (n k : Usize) (m : Slice Usize) (a : Array U8 256#usize) (good : Bool) (hk : k.val ≤ m.val.length) (hk' : k.val ≤ 256) :
    Terms.among_loop ⟨0#usize, k⟩ n m a good ⦃ a' good' => (good' = true ↔ good = true ∧ RisingTo n.val (nats m.val) k.val) ∧
      ∀ j < k.val, (a'.val[j]!).val = (nats m.val).getD j 0 % 256 ⦄ := by
  unfold Terms.among_loop
  refine index_loop _ (fun k (s : Array U8 256#usize × Bool) => (s.2 = true ↔ good = true ∧ RisingTo n.val (nats m.val) k) ∧
    ∀ j < k, (s.1.val[j]!).val = (nats m.val).getD j 0 % 256) _ _ _ _ (by simp) ⟨by simp [RisingTo], by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, g⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [Terms.among_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    have ey : y.val = (nats m.val).getD i.val 0 := by rw [nats_getD (by omega), hy]
    apply spec_bind (Pₘ := fun (r : Span × Bool) => r.1 = it' ∧ (r.2 = true ↔ (nats m.val).getD i.val 0 < n.val ∧
      (i.val ≠ 0 → (nats m.val).getD (i.val - 1) 0 < (nats m.val).getD i.val 0)))
    · split
      · rename_i c
        have c : (nats m.val).getD i.val 0 < n.val := by scalar_tac
        split
        · rename_i z
          simp [z] at c ⊢
          exact c
        · rename_i z
          have z : i.val ≠ 0 := by scalar_tac
          step as ⟨j, hj⟩
          step as ⟨u, hu⟩
          step as ⟨v, hv⟩
          have eu : u.val = (nats m.val).getD (i.val - 1) 0 := by rw [← hj, nats_getD (by omega), hu]
          have ev : v.val = (nats m.val).getD i.val 0 := by rw [nats_getD (by omega), hv]
          rw [decide_eq_true_iff, UScalar.lt_equiv, eu, ev]
          exact ⟨fun h => ⟨c, fun _ => h⟩, fun h => h.2 z⟩
      · rename_i c
        have c : ¬ (nats m.val).getD i.val 0 < n.val := by scalar_tac
        exact (spec_ok _).2 ⟨rfl, by simp, fun h => absurd h.1 c⟩
    rintro ⟨it2, b⟩ ⟨rfl, hb⟩
    dsimp only at hb ⊢
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    step as ⟨x', hx'⟩
    refine ⟨_, rfl, ?_, fun j hj => ?_⟩
    · rw [Bool.and_eq_true, h1, hb, and_assoc]
      refine and_congr_right fun _ => ⟨fun ⟨u, v⟩ j hj => ?_, fun u => ⟨fun j hj => u j (by omega), u _ (by omega)⟩⟩
      by_cases c : j = i.val
      · exact c ▸ v
      · exact u j (by omega)
    · have hl : i.val < x.val.length := by have := x.property; scalar_tac
      by_cases c : j = i.val
      · subst c
        rw [nats_getD (by omega), ← hz, ← low_byte, ← hw]
        simp [hx', List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl]
      · have := h2 j (by omega)
        rw [← this]
        simp [hx', List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
  · rintro it it' ⟨x, g⟩ e h
    simp only [Terms.among_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem among_spec (W : Words64) (t : Terms) (m : Slice Usize) (slots : Usize) : Terms.among t m slots ⦃ r => r.base = t.base ∧
    r.n.val = m.val.length ∧ r.slots = slots ∧ if Whole t ∧ Valid t ∧ Rising t.n.val (nats m.val) then r.f = t.f ∧
      ∀ j < 256, numberAt r j = if m.val.length = t.n.val ∧ slots = t.slots then j else (nats m.val).getD j 0 else r.f.val = 0 ⦄ := by
  unfold Terms.among
  step with whole_spec as ⟨b, hb⟩
  apply spec_bind (Pₘ := fun (g : Bool) => g = true ↔ Whole t ∧ Valid t ∧ m.val.length ≤ t.n.val)
  · split
    · rename_i c
      step with valid_spec W t (.inr (hb.1 c).1) as ⟨v, hv⟩
      split
      · rename_i c'
        simp [hb.1 c, hv.1 c']
      · rename_i c'
        simp [mt hv.2 c']
    · rename_i c
      simp [mt hb.2 c]
  intro good hg
  apply spec_bind (Pₘ := fun (k : Usize) => k.val = if good then m.val.length else 0)
  · split <;> simp [*]
  intro k hk
  have hk' : k.val ≤ m.val.length ∧ k.val ≤ 256 := by
    split at hk
    · rename_i c
      have := sizes (hg.1 c).2.1
      have := (hg.1 c).2.2
      omega
    · omega
  step with among_loop_spec _ _ _ _ _ hk'.1 hk'.2 as ⟨a, good1, h1, h2⟩
  have e1 : good1 = true ↔ Whole t ∧ Valid t ∧ Rising t.n.val (nats m.val) := by
    rw [h1, rising_iff, nats_length]
    constructor
    · rintro ⟨c, h⟩
      rw [if_pos c] at hk
      exact ⟨(hg.1 c).1, (hg.1 c).2.1, hk ▸ h⟩
    · rintro ⟨c1, c2, c3⟩
      have c := hg.2 ⟨c1, c2, nats_length m.val ▸ rising_length ((rising_iff _ _).2 (by rwa [nats_length]))⟩
      rw [if_pos c] at hk
      exact ⟨c, hk ▸ c3⟩
  step as ⟨p, hp⟩
  have ep : p.val = min m.val.length 256 := by rw [hp]; scalar_tac
  step as ⟨s, back, hs, hs', hback⟩
  refine spec_bind (core.slice.Slice.fill.spec _ s 0#u8 (by simp)) fun z ⟨_, hz⟩ => ?_
  have part : good1 = true → ∀ j < 256, ((back z).val[j]!).val = (nats m.val).getD j 0 := fun c j hj => by
    obtain ⟨-, c2, c3⟩ := e1.1 c
    have := sizes c2
    have hl : m.val.length ≤ t.n.val := nats_length m.val ▸ rising_length c3
    rw [if_pos (h1.1 c).1] at hk
    rw [hback]
    by_cases d : j < m.val.length
    · have := ((rising_iff _ _).1 c3 j (by rwa [nats_length])).1
      rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), h2 j (by omega), Nat.mod_eq_of_lt (by omega)]
    · have ha : a.val.length = 256 := a.property
      rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [hz, List.length_replicate]; omega, by omega⟩, hz,
        List.getD_eq_default _ _ (by rw [nats_length]; omega), getElem!_pos _ _ (by rw [List.length_replicate]; omega)]
      simp
  have en : m.len = t.n ↔ m.val.length = t.n.val := by rw [UScalar.eq_equiv]; simp
  cases good1
  · simp only [if_neg (mt e1.2 Bool.false_ne_true), Bool.false_eq_true, if_false, bind_tc_ok, ite_self]
    exact (spec_ok _).2 ⟨rfl, by simp, rfl, rfl⟩
  · simp only [if_pos (e1.1 rfl), if_true, bind_tc_ok]
    have other : ¬ (m.val.length = t.n.val ∧ slots = t.slots) → ∀ j < 256,
        numberAt ⟨m.len, t.f, slots, t.base, back z⟩ j = if m.val.length = t.n.val ∧ slots = t.slots then j else (nats m.val).getD j 0 :=
      fun c j hj => by rw [if_neg c, numberAt_eq _ hj]; exact part rfl j hj
    split
    · rename_i c1
      split
      · rename_i c2
        exact (spec_ok _).2 ⟨rfl, (en.1 c1).symm, c2.symm, rfl, fun j hj => by rw [if_pos ⟨en.1 c1, c2⟩]; exact (e1.1 rfl).1.2 j hj⟩
      · rename_i c2
        exact (spec_ok _).2 ⟨rfl, by simp, rfl, rfl, other fun c => c2 c.2⟩
    · rename_i c1
      exact (spec_ok _).2 ⟨rfl, by simp, rfl, rfl, other fun c => c1 (en.2 c.1)⟩

end Refine.LargeEngine.Proof.Numbers
