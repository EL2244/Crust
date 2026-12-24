import Refine.GlazeLevers.Statement.Reached
import Refine.GlazeLevers.Proof.Coin.Facts
/-! # Facts on the chains that a pool reaches -/
namespace Refine.GlazeLevers.Chain
open Classical
variable {c : Chain} {L : Layout}

theorem mem_squared {b} : b ∈ c.squared ↔ c.steps[b]? = some 0 := by
  simp only [squared, List.mem_filter, List.mem_range, decide_eq_true_eq]
  by_cases h : b < c.steps.length <;> simp [h]
theorem mem_running {x : ℕ × ℕ} : x ∈ c.running ↔ c.steps[x.1]? = some (x.2 + 1) ∧ x.2 + 1 < c.ready := by
  obtain ⟨b, r⟩ := x
  simp only [running, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨h, p, q⟩, rfl, rfl⟩
    rw [getElem!_pos c.steps a h] at *
    exact ⟨by rw [List.getElem?_eq_getElem h]; congr 1; omega, by omega⟩
  · rintro ⟨p, q⟩
    obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 p
    exact ⟨b, ⟨h, by rw [getElem!_pos c.steps b h, e]; omega⟩, rfl, by rw [getElem!_pos c.steps b h, e]; omega⟩
theorem squared_nodup : c.squared.Nodup := List.nodup_range.filter _
theorem running_nodup : (c.running.map (·.1)).Nodup := by
  rw [running, List.map_map]; simpa [Function.comp_def] using List.nodup_range.filter _
theorem squared_le : c.squared.length ≤ c.steps.length := (List.length_filter_le ..).trans (by simp)
theorem running_le : c.running.length ≤ c.steps.length := by rw [running, List.length_map]; exact (List.length_filter_le ..).trans (by simp)
theorem steps_advance (word : Bool) (b s : ℕ) : (c.advance word).steps[b]? = some s ↔
    (∃ t, c.steps[b]? = some t ∧ s = if t < c.ready then t + 1 else t) ∨ (word ∧ b = c.steps.length ∧ s = 0) := by
  simp only [advance]
  by_cases h : b < c.steps.length
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h, h.ne, eq_comm]
  · rw [List.getElem?_append_right (by simpa using h), List.length_map, List.getElem?_eq_none (by omega : c.steps.length ≤ b)]
    cases word
    · simp
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt h) with e | e
      · simp [← e, eq_comm]
      · rw [if_pos rfl, List.getElem?_eq_none (by simp; omega)]; simp; omega
theorem start_steps (h : 1 ≤ L.blocks) (ahead) : ∃ n, 1 ≤ n ∧ n ≤ L.blocks ∧ (start L ahead).steps = .replicate n 0 :=
  ⟨_, by split <;> omega, by split <;> omega, rfl⟩
theorem start_fits (h : 1 ≤ L.blocks) (ahead) : (start L ahead).Fits L := by
  obtain ⟨n, -, b, e⟩ := start_steps h ahead
  exact ⟨rfl, rfl, by simpa [e] using b, by simp [e], Nat.zero_le _⟩
theorem start_busy (h : 1 ≤ L.blocks) (ahead) : ¬ (start L ahead).Empty := by
  obtain ⟨n, a, -, e⟩ := start_steps h ahead
  exact fun z => by simpa using (z 0 (by rw [e]; exact List.mem_replicate.2 ⟨by omega, rfl⟩)).1
theorem sum_up (R : ℕ) (l : List ℕ) : l.sum ≤ (l.map fun s => if s < R then s + 1 else s).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons]; split <;> omega
theorem sum_more (R : ℕ) (l : List ℕ) (h : ∃ s ∈ l, s < R) : l.sum + 1 ≤ (l.map fun s => if s < R then s + 1 else s).sum := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    have := sum_up R l
    simp only [List.map_cons, List.sum_cons]
    split
    · omega
    · have := ih (by obtain ⟨s, m, q⟩ := h; rcases List.mem_cons.1 m with rfl | m; exacts [by omega, ⟨s, m, q⟩]); omega
theorem Fits.advance (h : c.Fits L) {word : Bool} (waits : word → c.Waits) (busy : ¬ c.Empty ∨ word) : (c.advance word).Fits L := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have up := sum_up c.ready c.steps
  refine ⟨h1, h2, ?_, fun s m => ?_, ?_⟩
  · cases word
    · simpa [Chain.advance] using h3
    · have := waits rfl; simp only [Chain.advance, Waits] at *; simp; omega
  · obtain ⟨b, e⟩ := List.getElem?_of_mem m
    rcases (steps_advance ..).1 e with ⟨t, p, rfl⟩ | ⟨-, -, rfl⟩
    · have := h4 t (List.mem_of_getElem? p); simp only [Chain.advance]; split <;> omega
    · omega
  · cases word
    · have := sum_more c.ready c.steps (by
        have := busy.resolve_right nofun
        simp only [Empty, not_forall] at this
        obtain ⟨s, m, q⟩ := this
        exact ⟨s, m, by omega⟩)
      simp [Chain.advance]; omega
    · simp [Chain.advance]; omega
theorem Fits.small (h : c.Fits L) (g : L.Good) : c.steps.length ≤ 2 ^ 14 ∧ c.round ≤ 2 ^ 18 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have s := Lay.sizes g.1; have r := g.rounds_le
  have := List.sum_le_card_nsmul c.steps 14 fun s m => by have := (h4 s m).1; omega
  simp only [smul_eq_mul] at this
  omega
theorem Fits.squared_lt (h : c.Fits L) {b} (m : b ∈ c.squared) : b < L.blocks := by
  have := (List.getElem?_eq_some_iff.1 (mem_squared.1 m)).1; have := h.2.2.1; omega
theorem Fits.running_lt (h : c.Fits L) {x} (m : x ∈ c.running) : x.1 < L.blocks ∧ x.2 ≤ L.rounds := by
  have m := mem_running.1 m
  have := (List.getElem?_eq_some_iff.1 m.1).1; have := h.2.2.1; have := h.2.1; omega
theorem openings_le (g : L.Good) (r) : L.openings r ≤ L.per * 62 := Nat.mul_le_mul_left _ (g.each_le r)
theorem Fits.values_le (h : c.Fits L) (g : L.Good) : c.values L ≤ 2 ^ 23 := by
  have a := squared_le (c := c); have b := running_le (c := c); have n := h.2.2.1
  have s := g.sources_le; have k : L.per * L.blocks ≤ 65536 := g.coins_le; have gr := g.1.2.2.2.1
  have x : c.squared.length * (L.per * L.sources) ≤ L.blocks * (L.per * 30) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ s.2)
  have y := List.sum_le_card_nsmul (c.running.map (L.openings ·.2)) (L.per * 62) (List.forall_mem_map.2 fun x _ => openings_le g x.2)
  have z : c.running.length * (L.per * 62) ≤ L.blocks * (L.per * 62) := Nat.mul_le_mul_right _ (by omega)
  simp only [smul_eq_mul, List.length_map] at y
  unfold values
  split <;> nlinarith
end Refine.GlazeLevers.Chain
