import Refine.Yedoma.Proof.Script.ReturnsBase
/-! # Fetch, Shift and Mark return -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Function
open _root_.seed_engine.program (Wire Public Ring Check)
open Script
variable [X : Engine] {E : Sight} {s s' : Script} {n n' : Net} {st : Stage} {R : Marks} {a part : ℕ}
attribute [-simp] List.getElem!_eq_getElem?_getD
instance : Inhabited Product := ⟨(plain default 0, plain default 0, ⟨0, 0, 0, 0⟩)⟩

omit X in
theorem shape_sizes (hp : part < 3) : let k := partShape part
    15 ≤ k.slots ∧ k.slots ≤ 26 ∧ 0 < k.rows ∧ k.rows ≤ 24 ∧ 2 ^ k.inner ≤ 64 ∧ k.places ≤ 1536 ∧ 0 < 2 ^ k.inner := by
  interval_cases part <;> simp [partShape, partKind, shape, Shape.rows]
omit X in
theorem cols_bounds {p : Profile} (h : p.Valid) (x : Facts) (hp : part < 3) {r} (hr : r < p.slots) :
    0 < (x.heldIn p part r).length ∧ (x.heldIn p part r).length ≤ 26 := by
  have := shape_sizes hp
  have hs := h.slots
  refine ⟨List.length_pos_of_mem (a := (r + p.slots - x.index[part]! % p.slots) % p.slots) ?_, ?_⟩
  · simp only [Facts.heldIn, List.mem_filter, List.mem_range, decide_eq_true_eq]
    unfold Profile.shortSlot
    have := Nat.mod_lt (r + p.slots - x.index[part]! % p.slots) (show 0 < p.slots by omega)
    have := Nat.mod_lt x.index[part]! (show 0 < p.slots by omega)
    refine ⟨by simp only [partShape] at *; omega, ?_⟩
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod, show x.index[part]! % p.slots + (r + p.slots - x.index[part]! % p.slots) = r + p.slots by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · exact (List.length_filter_le _ _).trans (by simp only [partShape, List.length_range] at *; omega)
omit X in
theorem bounded_plain {u w : Wire} {i j o r c k : ℕ} (h : i ≤ 64 ∧ j ≤ 64 ∧ 0 < o ∧ o ≤ 26 ∧ 0 < r ∧ r ≤ 26 ∧ 0 < c ∧ c ≤ 26 ∧ 0 < k ∧ k ≤ 64) :
    Bounded (plain u i) (plain w j) ⟨o, r, c, k⟩ := by
  refine ⟨by simp; omega, ?_, ?_, by simp [plain]; omega⟩ <;> simp only [lanes]
  · calc r * c * o ≤ 26 * 26 * 26 := by gcongr <;> omega
      _ < _ := by norm_num
  · calc k * o ≤ 64 * 26 := by gcongr <;> omega
      _ < _ := by norm_num
omit X in
theorem price_small {o r c k : ℕ} (h : r ≤ 26 ∧ c ≤ 26 ∧ k ≤ 64 ∧ (o = 1 ∨ r = 1 ∧ c = 1 ∧ o ≤ 26)) : Sizes.price ⟨o, r, c, k⟩ ≤ 4096 := by
  obtain ⟨h1, h2, h3, rfl | ⟨rfl, rfl, h4⟩⟩ := h <;> simp only [Sizes.price]
  · have := Nat.mul_le_mul h1 h2
    have := Nat.mul_le_mul (show max r c + 1 ≤ 27 by omega) (show k * 1 ≤ 64 by omega)
    omega
  · have := Nat.mul_le_mul h3 h4
    rw [max_self]; omega
omit X in
theorem Script.Short.has {w c r} (h : Short n w c r) : n.Has w ∧ n.ring w = .Short ∧ ∀ x ∈ n.node w, x.ready ≤ r := by
  obtain ⟨x, e, h1, _, h3⟩ := h
  exact ⟨Net.has_of e, (Net.ring_of e).trans h1, fun y m => by cases Option.mem_unique e m; exact h3⟩
omit X in
theorem snoc_all {δ : Type} {l : List δ} {x : δ} {P : ℕ → δ → Prop} (h : ∀ i, ∀ z ∈ l[i]?, P i z) (hx : P l.length x) :
    ∀ i, ∀ z ∈ (l ++ [x])[i]?, P i z := fun i z m => by
  rcases lt_trichotomy i l.length with c | rfl | c
  · exact h i z (by simpa [List.getElem?_append_left c] using m)
  · simp at m; exact m ▸ hx
  · rw [List.getElem?_eq_none (by simp; omega)] at m; cases m
omit X in
theorem mul_small {a b : ℕ} (ha : a ≤ 64) (hb : b ≤ 64) : a * b < lanes := (Nat.mul_le_mul ha hb).trans_lt (by unfold lanes; norm_num)
theorem late_of (h : Basis s n) : s.done + 1 < late := by have := h.valid.2.2; unfold late; omega

/-- The places of a part while Fetch runs over the slots. -/
def Fetching (n : Net) (s : Script) (a part : ℕ) (keep : Bool) (i : ℕ) (x : Places) : Prop :=
  let (k, c) := (partShape part, fun i => (s.tries[a]!.facts.heldIn s.p part i).length)
  x.fetch.length = i ∧ x.fetched.length = (if keep then i else 0) ∧ x.early = [] ∧ x.shift = [] ∧
  (∀ j, ∀ z ∈ x.fetch[j]?, ∃ u w, Short n u k.places s.done ∧ Short n w (c j * 2 ^ k.inner) s.done ∧
    z = (plain u (2 ^ k.inner), plain w (2 ^ k.inner), ⟨1, k.rows, c j, 2 ^ k.inner⟩)) ∧
  ∀ j, ∀ w ∈ x.fetched[j]?, Short n w (k.rows * c j) (s.done + 1)

theorem fetch_runs (B : Begins E) (h : Inv s n st R) (ha : a < s.tries.length) (hl : s.tries[a]!.alive) (hp : part < 3) {e d}
    (hR : R a part = some (0, e, d)) {keep : Bool} (hk : ¬ s.p.flat → keep) (hc : n.calls + 50 < 2 ^ 16) :
    Runs E s n (fetch a part keep) fun _ s' n' => After 50 s n st (R.set a part (some (1, s.done, s.done))) s' n' ∧ s'.wants ≠ [] := by
  have z := h.laid a ha hl part hp _ hR
  have sz := shape_sizes hp
  have hs := h.slots
  have l16 := h.sizes.2.1
  unfold Script.fetch
  refine Runs.get (((h.drop a part).tick (by omega) (B.named n a part (by unfold lanes; omega) (by omega))).bind ?_)
  rintro _ s1 n1 ⟨a1, t1⟩
  refine (Runs.forM (fun i s2 n2 => After (1 + 4 * i) s n st (R.set a part none) s2 n2 ∧ (0 < i → s2.wants ≠ []) ∧
    Fetching n2 s a part keep i s2.tries[a]!.parts[part]!) ⟨a1, by simp, ?_⟩ ?_).bind ?_
  · rw [t1]; simp [Fetching, z.empty.1 rfl, z.empty.2 (by omega)]
  · rintro i hi s2 n2 ⟨a2, _, f1, f2, f3, f4, f5, f6⟩
    simp only [List.length_range, List.getElem_range] at hi ⊢
    have fr := a2.2.1
    have c2 := a2.2.2.calls
    have cb := cols_bounds h.valid.1 s.tries[a]!.facts hp hi
    refine Runs.attempt (fr.len ▸ ha) (Runs.need hp ((a2.1.tick (by omega) (B.turnTo n2 i (by rw [a2.1.net.2.1, fr.fixed.1]; exact hi))).bind ?_))
    rw [(fr.tries a).1]
    rintro _ s3 n3 ⟨a3, t3⟩
    have c3 := a3.2.2.calls
    have a3' := a2.trans a3
    refine (a3.1.want B (by omega) (what := .shifts a part i) (c := (partShape part).places) ⟨rfl, rfl⟩ (by unfold lanes; omega)
      ⟨a3'.2.1.len ▸ ha, hp, a3'.2.1.fixed.1 ▸ hi, a3.1.ball a (a3'.2.1.len ▸ ha)⟩).bind ?_
    rintro u s4 n4 ⟨a4, t4, hu, w4⟩
    have c4 := a4.2.2.calls
    have a4' := a3'.trans a4
    refine (a4.1.want B (by omega) (what := .inner a part i)
      (c := (s.tries[a]!.facts.heldIn s.p part i).length * 2 ^ (partShape part).inner) ⟨rfl, by simp only [Want.count, a4'.2.1.fixed.1, (a4'.2.1.tries a).1]⟩ (mul_small (by omega) (by omega))
      ⟨a4'.2.1.len ▸ ha, hp, a4'.2.1.fixed.1 ▸ hi⟩).bind ?_
    rintro w s5 n5 ⟨a5, t5, hw, w5⟩
    have c5 := a5.2.2.calls
    have a5' := a4'.trans a5
    have same : s5.tries = s2.tries := t5.trans (t4.trans t3)
    have g25 := (a3.2.2.trans a4.2.2).trans a5.2.2
    have su : Short n5 u (partShape part).places s.done := ⟨_, a5.2.2.node hu, rfl, rfl, a3'.2.1.fixed.2.2.2.2.2.le⟩
    have sw : Short n5 w ((s.tries[a]!.facts.heldIn s.p part i).length * 2 ^ (partShape part).inner) s.done := ⟨_, hw, rfl, rfl, a4'.2.1.fixed.2.2.2.2.2.le⟩
    have ha5 : a < s5.tries.length := a5'.2.1.len ▸ ha
    have put := fun {δ : Unit → Grows Unit} {Q} => Runs.bind (f := δ) (Q := Q) (a5.1.edit (E := E) (f := fun x => { x with fetch := x.fetch ++
      [(plain u (2 ^ (partShape part).inner), plain w (2 ^ (partShape part).inner), ⟨1, (partShape part).rows, (s.tries[a]!.facts.heldIn s.p part i).length, 2 ^ (partShape part).inner⟩)] })
      ha5 hp (by simp [Marks.set]) (by simp only [same, List.length_append, f1, f2, f3, f4]; split <;> simp <;> omega) (.inl rfl))
    have f5' : ∀ j, ∀ z ∈ (s2.tries[a]!.parts[part]!.fetch ++ [(plain u (2 ^ (partShape part).inner), plain w (2 ^ (partShape part).inner),
        (⟨1, (partShape part).rows, (s.tries[a]!.facts.heldIn s.p part i).length, 2 ^ (partShape part).inner⟩ : Sizes))])[j]?,
        ∃ u w, Short n5 u (partShape part).places s.done ∧
          Short n5 w ((s.tries[a]!.facts.heldIn s.p part j).length * 2 ^ (partShape part).inner) s.done ∧
          z = (plain u (2 ^ (partShape part).inner), plain w (2 ^ (partShape part).inner),
            ⟨1, (partShape part).rows, (s.tries[a]!.facts.heldIn s.p part j).length, 2 ^ (partShape part).inner⟩) := snoc_all (fun j z m => by
      obtain ⟨u, w, h1, h2, h3⟩ := f5 j z m; exact ⟨u, w, g25.short h1 le_rfl, g25.short h2 le_rfl, h3⟩) (by rw [f1]; exact ⟨u, w, su, sw, rfl⟩)
    refine put ?_
    rintro _ s6 n6 ⟨en, a6, e6⟩
    subst n6
    have a6' := a5'.trans a6
    rw [same] at e6
    cases keep
    · exact Runs.pure ⟨a6'.mono (by omega), fun _ => a6.2.1.wants w5, by rw [e6]; exact ⟨by simp [f1], f2, f3, f4, f5', by
        simp [List.eq_nil_of_length_eq_zero f2]⟩⟩
    · have rd : n5.ready [u, w] ≤ s.done := Net.ready_le.2 (by simpa using ⟨su.has.2.2, sw.has.2.2⟩)
      refine (Runs.on (B.keepDot n5 _ _ _ s.online s.done ⟨su.has.1, sw.has.1, bounded_plain (by omega), cb.2.trans (by split <;> omega)⟩ (by have := late_of h.toBasis; omega)) (room_of (by omega))
        ((Nat.add_le_add_left (price_small (by omega)) _).trans (by omega))).bind ?_
      rintro y _ n7 ⟨⟨q, rfl⟩, k7⟩
      obtain ⟨g7, l7, y7⟩ := grown_adds k7
      have dn := a6'.2.1.fixed.2.2.2.2.2
      have a7 := a6.1.grown (q := q) g7 (by have := a6.1.net.2.2.1; simp only [plain] at l7; omega)
      refine (a7.1.edit (a6'.2.1.len ▸ ha) hp (by simp [Marks.set]) (by simp [e6, f1, f2, f3, f4]; omega) (.inl rfl)).mono ?_
      rintro _ s8 _ ⟨rfl, a8, e8⟩
      refine ⟨((a6'.trans a7).trans a8).mono (by omega), fun _ => a8.2.1.wants (a6.2.1.wants w5), ?_⟩
      rw [e8, e6]
      refine ⟨by simp [f1], by simp [f2], f3, f4, fun j z m => ?_, snoc_all (fun j w m => (g25.trans g7).short (f6 j w m) le_rfl) ?_⟩
      · obtain ⟨u, w, h1, h2, h3⟩ := f5' j z m; exact ⟨u, w, g7.short h1 le_rfl, g7.short h2 le_rfl, h3⟩
      · exact ⟨_, y7, su.has.2.1, by simp [f2], by simp only [plain]; omega⟩
  · rintro _ s2 n2 ⟨a2, w2, f1, f2, f3, f4, f5, f6⟩
    simp only [List.length_range] at a2 w2 f1 f2
    have c2 := a2.2.2.calls
    have fr := a2.2.1
    have i2 := a2.1.put (a := a) (part := part) (z := some (1, s.done, s.done)) (by
      rintro _ ⟨⟩
      rw [fr.fixed.1, (fr.tries a).1]
      exact ⟨⟨by rw [f2]; split <;> omega, by simp [f3], by simp [f4]⟩, ⟨by simp, fun _ => ⟨f3, f4⟩⟩, fun _ => ⟨f1, f5⟩,
        fun _ c => ⟨by simp [f2, hk c], f6⟩, by simp, by simp, by simp⟩)
    rw [Marks.set_set] at i2
    exact (i2.tick (by omega) (B.plain n2 true _).2.2).mono fun _ s3 n3 ⟨a3, _⟩ =>
      ⟨(After.trans ⟨i2, a2.2⟩ a3).mono (by omega), a3.2.1.wants (w2 (by omega))⟩

end Refine.Yedoma.Sign
