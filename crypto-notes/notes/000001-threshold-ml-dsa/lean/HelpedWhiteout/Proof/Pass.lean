import HelpedWhiteout.Proof.PassDesk
/-! # What passes through the public part and the front -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Classical Finset Function
variable {G : Setting} {w q qS : ℕ} {α : Type} {𝒜 : Adversary G w}
namespace Pass

theorem judge_calls {c : Hook G → Bool} {a k e : ℕ} (h : ∀ y, (c y).toNat ≤ weight a k e y) (E : Event G w) (i f s) :
    Law.Calls c (judge E i f s) (7 * w * a) := Law.calls_map.2 (calls_verified (fun _ => calls_call _ (h _)) ..)
/-- The front turns calls of the public part into calls of the sessions. -/
theorem front_calls {c : Sessions.Call G → Bool} {a e m₁ m₂ : ℕ} (h : ∀ y, (c y).toNat ≤ if y.isAsk then a else e)
    {B : Input G → Code G α} {o : Hook G → Bool} (ho : a = 0 ∨ o = Plan.Hook.isAsk) (h₁ : ∀ i, Law.Calls o (B i) m₁)
    (h₂ : ∀ i, Law.Calls isSession (B i) m₂) (i) : Law.Calls c ((outerLayer G α).run B i) (a * m₁ + e * m₂) := by
  have host (x) (s : (outerLayer G α).σ) : Law.Calls (onBelow c) ((outerLayer G α).host x s)
      (a * (o x).toNat + e * (isSession x).toNat) :=
    Law.calls_map.2 (Law.calls_mono (outer_calls h s.1 x s.2) (by rcases ho with rfl | rfl <;> simp))
  simpa using calls_run (outerLayer G α) (a := 0) (d := 0) (fun _ _ _ => trivial) host (fun _ _ => trivial) h₁ h₂ i
theorem desk_sessions (s : Sends Move.isAsk 𝒜 qS) (i) :
    Law.Calls isSession ((desk fun _ f _ => pure f).run 𝒜 i) (requests G qS) := by
  simpa [requests] using desk_calls weight_session (fun _ f _ => pure f) (d := 0) (q := 0) (fun _ _ _ => trivial) s (.inl rfl) i
theorem front_sends (s : Sends Move.isAsk 𝒜 qS) : Sends Sessions.Call.isAsk (front 𝒜) (requests G qS) := fun i =>
  Law.calls_mono (front_calls (c := (!Sessions.Call.isAsk ·)) (a := 0) (e := 1) (m₁ := 0) (fun y => by cases y.isAsk <;> exact le_rfl)
    (.inl rfl) (fun _ => calls_unmarked _) (desk_sessions s) i) (by omega)
theorem front_asks (s : Sends Move.isAsk 𝒜 qS) (h : ∀ i, Law.Calls Move.isAsk (𝒜 i) q) (i) :
    Law.Calls Sessions.Call.isAsk (front 𝒜 i) (q + qS + 1) :=
  Law.calls_mono (front_calls (a := 1) (e := 0) (fun y => by cases y.isAsk <;> exact le_rfl) (.inr rfl)
    (desk_calls weight_ask (fun _ f _ => pure f) (d := 0) (fun _ _ _ => trivial) s (.inr h)) (desk_sessions s) i) (by omega)
theorem desk_state (last : Input G → Output w → Mem G → Code G α) : Nonempty (desk last).σ :=
  ⟨((⟨Classical.arbitrary _, 0, 0, 0⟩, []), .start)⟩
theorem judged_bounds (s : Sends Move.isAsk 𝒜 qS) {v : Gains} (g : v.Bounds Move.isAsk 𝒜) (E : Event G w) :
    (v.under id (6 * (qS + 1) + 7 * w)).Bounds Plan.Hook.isAsk (Plan.judged E 𝒜) :=
  let ⟨s₀⟩ := desk_state (judge E)
  Hop.Pass.bounds_layer s₀ (desk_profile _) (own_of _ (desk_first weight_ask _) (desk_host weight_ask _)
    (fun _ _ => calls_up (judge_calls weight_ask E ..)) s (by omega)) g
theorem front_bounds (s : Sends Move.isAsk 𝒜 qS) {v : Gains} (g : v.Bounds Move.isAsk 𝒜) :
    (v.under (max · 1) (qS + 1)).Bounds Sessions.Call.isAsk (front 𝒜) := by
  let L := desk (G := G) (w := w) fun _ f _ => pure f
  have host (x) (s : (outerLayer G (Output w)).σ) : Law.Calls (onBelow Sessions.Call.isAsk) ((outerLayer G _).host x s)
      (Plan.Hook.isAsk x).toNat :=
    Law.calls_map.2 (Law.calls_mono (outer_calls (a := 1) (e := 0) (fun y => by cases y.isAsk <;> exact le_rfl) s.1 x s.2) (by omega))
  obtain ⟨s₀⟩ := desk_state (G := G) (w := w) fun _ f _ => pure f
  rw [front, ← composes]
  refine Hop.Pass.bounds_layer (L := L.comp (outerLayer G _)) (s₀, (0, [])) (Hop.Pass.profile_comp (desk_profile _) (outer_profile _))
    (own_of _ (a := 1) (k := 1) (d := 0) (fun i => ?_) (fun x t hx => ?_) (fun f t => trivial) s (by omega)) g
  · exact fun _ _ => Law.calls_map.2 (calls_inner _ host (desk_first weight_ask _ _) _)
  · exact Law.calls_map.2 (calls_inner _ host (Law.calls_mono (desk_host weight_ask _ x t.1 hx) (by omega)) _)
end Pass
open HelpedWhiteout.Pass
theorem Plan.passing : Plan.Passing := fun _ _ _ _ s =>
  ⟨fun E i => by simpa using desk_calls weight_check (judge E) (q := 0) (judge_calls weight_check E) s (.inl rfl) i, front_sends s,
    fun _ g => ⟨judged_bounds s g, front_bounds s g⟩⟩
end HelpedWhiteout
