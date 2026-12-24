import Refine.Gyre.Proof.Nonce
/-! # An attempt follows the model, in both forms -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre.Circuit (Circ number small factor const matAct nth held opens orVoid bitsOf tritsOf places rounding prepare Ready)

theorem new_spec (form : circuit.Form) (tape : field.Shares) {P : circuit.Layout → Prop} (hl : circuit.layout form ⦃ P ⦄) :
    circuit.Attempt.new form tape ⦃ s => s.form = form ∧ P s.at ∧ s.taken.val = 0 ∧ s.tape = tape ∧ s.groups.val = [] ∧
      s.ready.m2.val = [] ⦄ := by
  unfold circuit.Attempt.new
  have := N2_val
  step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨m2, e⟩
  refine spec_bind hl fun l h => ?_
  step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨g, eg⟩
  exact ⟨h, rfl, eg, by simpa using e⟩
theorem ask_of {s : circuit.Attempt} {P : circuit.Round → Prop} {t : ℕ} (ht : s.taken.val = t) (h2 : t ≤ 2)
    (h : (if t = 0 then circuit.squares s.tape.deref s.at.trit_at s.at.trits
      else if t = 1 then circuit.slot_factors s.at s.tape.deref s.bits.deref s.square.deref
      else circuit.slot_tests s.scaled.deref) ⦃ P ⦄) : circuit.Attempt.ask s ⦃ P ⦄ := by
  unfold circuit.Attempt.ask
  rw [ht]
  interval_cases t <;> exact h
theorem has_nth {k : ℕ} {l : List U32} {f : ℕ → Fq} (h : Has l k f) : Holds l (List.ofFn fun c : Fin k => f c) :=
  holds_ofFn.2 (h.congr fun _ hi => by rw [nth, dif_pos hi])

/-- `prepare` on one function for the whole tape. -/
def shortOn (A : Mat) (τ : ℕ → Fq) : Circ Fq (Option (Ready Fq)) :=
  opens 86088 (fun i => if i < 80453 then (τ i, τ i, 0) else (τ (80453 + (i - 80453)), τ (80453 + (i - 80453)), τ (86088 + (i - 80453))))
    >>= fun o₁ => orVoid (bitsOf 80453 80450 τ o₁) fun β =>
  opens 11295 (fun i => if i < 5660 then (τ (91723 + i / 2), factor β i, τ (94553 + i))
    else (τ (80453 + (i - 5660)), held (o₁ (80453 + (i - 5660))) (τ (86088 + (i - 5660))), 0)) >>= fun o₂ =>
  orVoid (tritsOf 5635 5632 (fun i => τ (80453 + i)) (fun i => held (o₁ (80453 + i)) (τ (86088 + i))) fun i => o₂ (5660 + i)) fun θ =>
  opens 2830 (fun s => (held (o₂ (2 * s)) (τ (94553 + 2 * s)), held (o₂ (2 * s + 1)) (τ (94553 + (2 * s + 1))), 0)) >>= fun o₃ =>
  orVoid (places 2830 2816 fun s => ¬ IsSquare (o₃ s)) fun slot =>
  let x : Vec 6 Fq := fun c => 16 • (matAct A (fun c : Fin (5 * 256) => number β (23 * slot c + 3) 20 - const 523776 - maskAt β θ c) c +
    (small θ (1280 + c) + 9 • β (72770 + c) - const 5) + const 261880) + number β (74306 + 4 * c) 4
  rounding (fun i => τ (100213 + i)) (nth x) (fun i c => uAt β 74306 c i) (fun i c => bAt β slot c i) >>= fun y =>
  pure (some ⟨fun c => number β (23 * slot c) 23, fun c => maskAt β θ c, x, fun c => y.1 c, fun c => y.2 c⟩)
def wideOn (A : Mat) (τ : ℕ → Fq) : Circ Fq (Option (Gyre.Band.Circuit.Ready Fq)) :=
  opens 110405 (fun i => (τ i, τ i, 0)) >>= fun o₁ => orVoid (bitsOf 110405 110402 τ o₁) fun β =>
  opens 5660 (fun i => (τ (110405 + i / 2), factor β i, τ (113235 + i))) >>= fun o₂ =>
  opens 2830 (fun s => (held (o₂ (2 * s)) (τ (113235 + 2 * s)), held (o₂ (2 * s + 1)) (τ (113235 + (2 * s + 1))), 0)) >>= fun o₃ =>
  orVoid (places 2830 2816 fun s => ¬ IsSquare (o₃ s)) fun slot =>
  let x : Vec 6 Fq := fun c => 16 • (matAct A (fun c : Fin (5 * 256) => number β (23 * slot c + 3) 20 - const 523776) c +
    const 261880) + number β (104258 + 4 * c) 4
  rounding (fun i => τ (118895 + i)) (nth x) (fun i c => uAt β 104258 c i) (fun i c => bAt β slot c i) >>= fun y =>
  pure (some ⟨fun c => number β (23 * slot c) 23, fun c => number β (65090 + 15 * c) 15, fun c => number β (84290 + 13 * c) 13, x,
    fun c => y.1 c, fun c => y.2 c⟩)
attribute [local irreducible] List.range List.ofFn places bitsOf tritsOf opens orVoid rounding
theorem short_on (A : Mat) (τ) : prepare A τ = shortOn A (nth τ) := rfl
theorem wide_on (A : Mat) (τ) : Gyre.Band.Circuit.prepare A τ = wideOn A (nth τ) := rfl
theorem orVoid_none {α B : Type} (f : α → Circ Fq (Option B)) : orVoid none f = .ret none := by unfold orVoid; rfl
theorem orVoid_some {α B : Type} (x : α) (f : α → Circ Fq (Option B)) : orVoid (some x) f = f x := by unfold orVoid; rfl

variable {a : mldsa.ring.Matrix} {s : circuit.Attempt} {τ : ℕ → Fq}
theorem take_squares_spec {o : Slice U32} {w : ℕ → Fq} {m2 u b t sc n : ℕ} (hl : LayoutIs s.at m2 u b t sc) (ht : Reads s.tape.val n τ)
    (hn : b + 3 + 2 * t ≤ n) (hn' : n < 2 ^ 20) (ho : Reads o.val (b + 3 + t) w) : circuit.Attempt.take_squares s o ⦃ live s' =>
      ∃ sq, Has sq.val t (fun i => held (w (b + 3 + i)) (τ (b + 3 + t + i))) ∧ match bitsOf (b + 3) b τ w with
        | none => live = false ∧ s'.taken = s.taken
        | some β => ∃ v, live = true ∧ s' = { s with bits := v, square := sq } ∧ Has v.val b β ⦄ := by
  unfold circuit.Attempt.take_squares
  have e1 := hl.trit_at; have e2 := hl.trit_mask_at; have e3 := hl.trits_eq; have e4 := hl.bits_eq
  refine spec_bind (products_spec ho ht.deref (by omega) (by omega) (by omega)) fun sq hsq =>
    spec_bind (bits_of_spec (ht.deref.mono (by omega)) (ho.mono (by omega)) (by omega)) fun r hr => ?_
  rw [e1, e2, e3] at hsq
  rw [e1, e4] at hr
  cases h : bitsOf (b + 3) b τ w with
  | none => rw [h] at hr; subst hr; exact (spec_ok _).2 ⟨sq, hsq, rfl, rfl⟩
  | some β => rw [h] at hr; obtain ⟨v, rfl, hv⟩ := hr; exact (spec_ok _).2 ⟨sq, hsq, v, rfl, rfl, hv⟩
theorem follows_short (ha : Shaped a) (hf : s.form = .Short) (hl : LayoutIs s.at 72770 74306 80450 5635 91723) (h0 : s.taken.val = 0)
    (ht : Reads s.tape.val 137077 τ) (hg : s.groups.val = []) (hm2 : s.ready.m2.val = []) :
    Attempts a ReadyIs (sizes .Short) (shortOn (matrixOf a) τ) s := by
  have e1 := hl.trit_at; have e3 := hl.trits_eq; have e5 := hl.scale_at; have e6 := hl.slot_mask_at
  unfold shortOn
  refine follows_opens rfl (ask_of h0 (by omega) ?_) fun o w₁ ho => take_of h0 (by omega) ?_
  · refine spec_mono (squares_spec ht.deref (by omega) (by omega)) fun r hr => ?_
    rw [e1, e3] at hr
    exact hr.roundIs'
  refine spec_mono (take_squares_spec hl ht (by omega) (by omega) ho.reads) ?_
  rintro ⟨live, s₁⟩ ⟨sq, hsq, h⟩
  generalize bitsOf 80453 80450 τ w₁ = ob at h ⊢
  rcases ob with _ | β
  · obtain ⟨rfl, h⟩ := h; exact ⟨h, fun _ _ => orVoid_none _⟩
  obtain ⟨bits, rfl, rfl, hb⟩ := h
  refine ⟨rfl, fun k₁ t₁ => ?_⟩
  rw [if_pos rfl, orVoid_some]
  refine follows_opens rfl (ask_of t₁ (by omega) ?_) fun o w₂ ho => take_of t₁ (by omega) ?_
  · refine spec_mono (slot_factors_spec ht.deref hb.reads.deref (by omega) hsq.deref (by omega) (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)) fun r hr => ?_
    dsimp only at hr
    rw [e1, e5, e6] at hr
    exact hr.roundIs'
  show circuit.Attempt.take_cubes _ o ⦃ _ ⦄
  unfold circuit.Attempt.take_cubes
  step as ⟨i, _⟩; step as ⟨i1, ei1⟩
  refine spec_bind (products_spec ho.reads ht.deref (by scalar_tac) (by omega) (by omega)) fun sc hsc =>
    spec_bind (form_eq _ _) fun b hb' => ?_
  rw [if_neg (mt hb'.1 (hf ▸ nofun))]
  step as ⟨i2, _⟩; step as ⟨i3, ei3⟩
  refine spec_bind (trits_of_spec hsq.deref ht.deref (by omega) ho.reads (by omega)) fun r hr => ?_
  rw [e1, show i3.val = 5660 by omega] at hr
  rw [e6, show i1.val = 5660 by omega] at hsc
  replace hsc : Has sc.val 5660 fun i => held (w₂ i) (τ (94553 + i)) := hsc.congr fun i _ => by simp
  generalize tritsOf (S := Fq) 5635 5632 _ _ _ = ot at hr ⊢
  rcases ot with _ | θ
  · subst hr; exact (spec_ok _).2 ⟨rfl, fun _ _ => orVoid_none _⟩
  obtain ⟨trits, rfl, hθ⟩ := hr
  refine (spec_ok _).2 ⟨rfl, fun k₂ t₂ => ?_⟩
  rw [if_pos rfl, orVoid_some]
  refine follows_opens rfl (ask_of t₂ (by omega) (spec_mono (slot_tests_spec hsc.reads.deref) fun r hr => hr.roundIs'))
    fun o w₃ ho => take_of t₂ (by omega) ?_
  show circuit.Attempt.take_tests _ a o ⦃ _ ⦄
  unfold circuit.Attempt.take_tests
  refine spec_bind (kept_slots_spec ho.reads) fun r hr => ?_
  generalize places 2830 2816 _ = os at hr ⊢
  rcases os with _ | slot
  · subst hr; exact (spec_ok _).2 ⟨rfl, fun _ _ => orVoid_none _⟩
  obtain ⟨kept, L, rfl, hL⟩ := hr
  refine spec_bind (form_eq _ _) fun b hb' => ?_
  rw [if_pos (hb'.2 hf)]
  refine spec_bind (nonce_spec ha hb.reads hθ ⟨L, hL⟩ hl.m2_bits hl.u_bits) ?_
  rintro _ ⟨xi, m, x, rfl, h1, h2, h3⟩
  refine (spec_ok _).2 ⟨rfl, fun k₃ t₃ => ?_⟩
  rw [if_pos rfl, orVoid_some]
  refine follows_rounding (G := 0) (d := 0) (r₀ := { s.ready with xi := xi, m := m, x := x })
    ⟨⟨hl.u_bits, by omega, hb.reads, ⟨L, hL⟩, hg ▸ has_nil, by omega, nofun⟩, ⟨hl.group_at, by omega, ht⟩, t₃,
      h3.congr fun c hc => ?_, rfl, rfl, rfl, rfl⟩ fun r e d p1 p2 p3 p4 p5 p6 => ?_
  · rw [nth, nth, dif_pos hc, dif_pos hc]
  · refine ⟨by rw [p1]; exact (has_nth (k := 5 * 256) h1 :), by rw [p2]; exact (has_nth (k := 5 * 256) h2 :), by rw [p3]; exact hm2,
      ?_, has_nth p5, has_nth p6⟩
    rw [p4]
    exact holds_ofFn.2 (h3.congr fun c hc => by rw [nth, nth, dif_pos hc, dif_pos hc])
theorem follows_wide (ha : Shaped a) (hf : s.form = .Wide) (hl : LayoutIs s.at 84290 104258 110402 0 110405) (h0 : s.taken.val = 0)
    (ht : Reads s.tape.val 155759 τ) (hg : s.groups.val = []) : Attempts a WideIs (sizes .Wide) (wideOn (matrixOf a) τ) s := by
  have e1 := hl.trit_at; have e3 := hl.trits_eq; have e5 := hl.scale_at; have e6 := hl.slot_mask_at
  unfold wideOn
  refine follows_opens rfl (ask_of h0 (by omega) ?_) fun o w₁ ho => take_of h0 (by omega) ?_
  · refine spec_mono (squares_spec ht.deref (by omega) (by omega)) fun r hr => ?_
    rw [e1, e3] at hr
    exact (hr.congr fun i hi => if_pos hi).roundIs'
  refine spec_mono (take_squares_spec hl ht (by omega) (by omega) ho.reads) ?_
  rintro ⟨live, s₁⟩ ⟨sq, hsq, h⟩
  generalize bitsOf 110405 110402 τ w₁ = ob at h ⊢
  rcases ob with _ | β
  · obtain ⟨rfl, h⟩ := h; exact ⟨h, fun _ _ => orVoid_none _⟩
  obtain ⟨bits, rfl, rfl, hb⟩ := h
  refine ⟨rfl, fun k₁ t₁ => ?_⟩
  rw [if_pos rfl, orVoid_some]
  refine follows_opens rfl (ask_of t₁ (by omega) ?_) fun o w₂ ho => take_of t₁ (by omega) ?_
  · refine spec_mono (slot_factors_spec ht.deref hb.reads.deref (by omega) hsq.deref (by omega) (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)) fun r hr => ?_
    dsimp only at hr
    rw [e5, e6] at hr
    exact (hr.congr fun i hi => if_pos hi).roundIs'
  show circuit.Attempt.take_cubes _ o ⦃ _ ⦄
  unfold circuit.Attempt.take_cubes
  step as ⟨i, _⟩; step as ⟨i1, ei1⟩
  refine spec_bind (products_spec ho.reads ht.deref (by scalar_tac) (by omega) (by omega)) fun sc hsc =>
    spec_bind (form_eq _ _) fun b hb' => ?_
  rw [if_pos (hb'.2 hf)]
  rw [e6, show i1.val = 5660 by omega] at hsc
  replace hsc : Has sc.val 5660 fun i => held (w₂ i) (τ (113235 + i)) := hsc.congr fun i _ => by simp
  refine (spec_ok _).2 ⟨rfl, fun k₂ t₂ => ?_⟩
  rw [if_pos rfl]
  refine follows_opens rfl (ask_of t₂ (by omega) (spec_mono (slot_tests_spec hsc.reads.deref) fun r hr => hr.roundIs'))
    fun o w₃ ho => take_of t₂ (by omega) ?_
  show circuit.Attempt.take_tests _ a o ⦃ _ ⦄
  unfold circuit.Attempt.take_tests
  refine spec_bind (kept_slots_spec ho.reads) fun r hr => ?_
  generalize places 2830 2816 _ = os at hr ⊢
  rcases os with _ | slot
  · subst hr; exact (spec_ok _).2 ⟨rfl, fun _ _ => orVoid_none _⟩
  obtain ⟨kept, L, rfl, hL⟩ := hr
  refine spec_bind (form_eq _ _) fun b hb' => ?_
  rw [if_neg (mt hb'.1 (hf ▸ nofun))]
  refine spec_bind (wide_nonce_spec ha hb.reads ⟨L, hL⟩ hl.m2_bits hl.u_bits) ?_
  rintro _ ⟨xi, m, m2, x, rfl, h1, h2, h2', h3⟩
  refine (spec_ok _).2 ⟨rfl, fun k₃ t₃ => ?_⟩
  rw [if_pos rfl, orVoid_some]
  refine follows_rounding (G := 0) (d := 0) (r₀ := { s.ready with xi := xi, m := m, m2 := m2, x := x })
    ⟨⟨hl.u_bits, by omega, hb.reads, ⟨L, hL⟩, hg ▸ has_nil, by omega, nofun⟩, ⟨hl.group_at, by omega, ht⟩, t₃,
      h3.congr fun c hc => ?_, rfl, rfl, rfl, rfl⟩ fun r e d p1 p2 p3 p4 p5 p6 => ?_
  · rw [nth, nth, dif_pos hc, dif_pos hc]
  · refine ⟨by rw [p1]; exact (has_nth (k := 5 * 256) h1 :), by rw [p2]; exact (has_nth (k := 5 * 256) h2 :), by rw [p3]; exact (has_nth (k := 6 * 256) h2' :),
      ?_, has_nth p5, has_nth p6⟩
    rw [p4]
    exact holds_ofFn.2 (h3.congr fun c hc => by rw [nth, nth, dif_pos hc, dif_pos hc])
theorem prepares : Prepares := fun _ ha =>
  ⟨fun tape τ h => spec_mono (new_spec _ tape layout_short) fun _ ⟨h1, h2, h3, h4, h5, h6⟩ =>
      short_on _ τ ▸ follows_short ha h1 h2 h3 (h4 ▸ (holds_ofFn.1 h).reads) h5 h6,
    fun tape τ h => spec_mono (new_spec _ tape layout_wide) fun _ ⟨h1, h2, h3, h4, h5, _⟩ =>
      wide_on _ τ ▸ follows_wide ha h1 h2 h3 (h4 ▸ (holds_ofFn.1 h).reads) h5⟩
end Refine.Gyre
