import GyreHelped.Engine.Proof.Carry.SignTheta
import GyreHelped.Engine.Proof.Carry.Step.Held
import GyreHelped.Engine.Proof.OneKey
import GyreHelped.Engine.Proof.Circuit.Natural
/-! # What the helpers keep of a batch and of a key, on any table

A plan stands at its last echo, or has passed, with one value along a view (`final_unique`), so what a helper keeps of a signing
batch (`lastOut`) is the value with which it passes. Read through the map to no values, every member's plan of a signing batch on
every table is one plan, so once an honest helper has passed a batch, every honest helper keeps its outputs on any table, and
these stay as the state grows (`outAt_passed`, `outAt_stable`). The levels that a helper keeps of a key are its points of the forms
that it took (`final_levels`), and a helper that keeps a key has accepted the sealed list of `ρ`. -/
noncomputable section
namespace GyreHelped.Engine.Parts
open Classical Finset Function Common Polynomial
open OneKey (Final)

variable {p : Setup} {L : Layer.LockField}

/-! ## One value at the end of a plan -/

theorem final_unique {κ : ℕ} {S α : Type} {c : Plan κ S α} {W V : List (Input κ)} {o o' : α} (hW : W <+: V)
    (h : Final o (c.run W)) (h' : Final o' (c.run V)) : o = o' := by
  obtain ⟨U, rfl⟩ := hW
  rw [Shape.run_append] at h'
  have hX : (c.run W).run U ≠ .stop := by rcases h' with e | e <;> rw [e] <;> simp
  rcases h with e | e <;> rw [e] at h' hX
  · rcases OneKey.echo_run rfl hX with ⟨-, e'⟩ | ⟨U', -, e'⟩
    · rw [e'] at h'
      rcases h' with e'' | e''
      · exact Plan.pass.inj (Plan.echo.inj e'')
      · cases e''
    · rw [(OneKey.pass_run e' hX).2] at h'
      rcases h' with e'' | e''
      · cases e''
      · exact Plan.pass.inj e''
  · rw [(OneKey.pass_run rfl hX).2] at h'
    rcases h' with e'' | e''
    · cases e''
    · exact Plan.pass.inj e''

section Batch
variable {S α : Type} [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (n nC : ℕ) (τ τ' : ℕ → S)
  (c : Circ g.κ S α)
theorem batch_echo_takes {W : List (Input g.κ)} {o : α} (h : (batch g pub n nC τ τ' c).run W = .echo (.pass o)) :
    2 ≤ takesIn W := by
  have e : (batch g pub n nC τ τ' c).run (W ++ [.echoed]) = .pass o := by rw [Shape.run_append, h]; rfl
  obtain ⟨V₁, δ, ps, -, -, -, -, hV, ⟨k, hk⟩, -⟩ := Shape.batch_pass_degree g pub n nC τ τ' c e
  have hW : W = V₁ ++ [.coin δ, .listed ps] :=
    (List.append_inj' (s₁ := W) (t₁ := [.echoed]) (s₂ := V₁ ++ [.coin δ, .listed ps]) (t₂ := [.echoed])
      (by rw [hV]; simp) rfl).1
  exact (Shape.batch_coin_takes g pub n nC τ τ' c hk).trans (takesIn_mono (hW ▸ List.prefix_append _ _))
theorem batch_final_takes {W : List (Input g.κ)} {o : α} (h : Final o ((batch g pub n nC τ τ' c).run W)) : 2 ≤ takesIn W := by
  rcases h with h | h
  · exact batch_echo_takes g pub n nC τ τ' c h
  · obtain ⟨V', rfl, h'⟩ := Shape.batch_pass_echo g pub n nC τ τ' c h
    exact (batch_echo_takes g pub n nC τ τ' c h').trans (takesIn_mono (List.prefix_append _ _))
end Batch

/-! ## Signing batches -/

section Sign
variable (expandA : Rho → Mat) (ω : Table p L) {y : Proc p p.κ} {b : Fin p.M} {ns : Fin p.M → Nonce p}
theorem sign_final_takes (ha : y.party = .inl b) (hn : y.nonces = some ns) {W : List (Input p.κ)}
    {o : Fin y.task.val → Circuit.Out p.κ Fq} (h : Final o (y.signAt expandA ω W)) : 2 ≤ takesIn W := by
  unfold Proc.signAt at h
  rw [Proc.signPlan_eq ha hn] at h
  exact batch_final_takes p.toGeometry _ _ _ _ _ _ h
/-- What a member keeps of a batch is the value at which its plan ends on any prefix of the view. -/
theorem lastOut_sign (ha : y.party = .inl b) (hn : y.nonces = some ns) {W V : List (Input p.κ)} (hW : W <+: V)
    {o : Fin y.task.val → Circuit.Out p.κ Fq} (h : Final o (y.signAt expandA ω W)) : lastOut (y.signAt expandA ω) V = some o := by
  have key : ∀ {W₁ W₂ : List (Input p.κ)} {o₁ o₂ : Fin y.task.val → Circuit.Out p.κ Fq}, W₁ <+: W₂ →
      Final o₁ (y.signAt expandA ω W₁) → Final o₂ (y.signAt expandA ω W₂) → o₁ = o₂ := by
    intro W₁ W₂ o₁ o₂ h12 h1 h2
    have e := y.signPlan_prefix (expandA := expandA) (ω := ω) h12 (sign_final_takes expandA ω ha hn h1)
    unfold Proc.signAt at h1 h2
    rw [e] at h1
    exact final_unique h12 h1 h2
  refine OneKey.findSome_unique (fun W' hW' o' e => ?_) ⟨W, (List.mem_inits _ _).2 hW, (OneKey.final_iff _).2 h⟩
  have h' := (OneKey.final_iff _).1 e
  rcases List.prefix_or_prefix_of_prefix ((List.mem_inits _ _).1 hW') hW with h1 | h1
  · exact key h1 h' h
  · exact (key h1 h h').symm

/-- A member's plan of a signing batch with no values. -/
def signSkel (p : Setup) (t : TaskNo p) (A : Mat) : Plan p.κ PUnit Unit :=
  (signOn (0 : (Fin p.κ → Fq) →ₗ[Fq] PUnit) t A 0 0).map id fun _ => ()
/-- Each member's plan, on any table, read through the map to no values, is the plan with no values. -/
theorem signAt_skel (ha : y.party = .inl b) (hn : y.nonces = some ns) (V : List (Input p.κ)) :
    (y.signAt expandA ω V).map (0 : Fq →ₗ[Fq] PUnit) (fun _ => ()) = (signSkel p y.task (expandA y.pk.1)).run V := by
  rw [Proc.signAt, ← Plan.run_map]
  refine congrArg (fun c => Plan.run c V) ?_
  have e := signOn_map (p := p) Check.natural Circuit.natural (pubAt b) (0 : Fq →ₗ[Fq] PUnit) y.task (expandA y.pk.1)
    (y.held ω (.inl (y.task, ns)) V 0).1 (y.held ω (.inl (y.task, ns)) V 1).1
  rw [LinearMap.zero_comp] at e
  have e' := congrArg (fun c => Plan.map id (fun _ => ()) c) e
  simp only [Plan.map_map] at e'
  rw [Proc.signPlan_eq ha hn]
  exact e'
end Sign

section Passed
variable {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {ω₁ : Table p L} {s s' : State p L}
/-- Once an honest helper has passed a batch, every honest helper stands at or past its last echo there, on any table. -/
theorem final_of_passed (hp : p.Ok) (hb : Basic expandA sl ω₁ s) {rid : Rid p} {a b : Fin p.M} {x : Proc p p.κ}
    (hx : s.member rid a = some x) {outs : Fin x.task.val → Circuit.Out p.κ Fq} (h : x.signAt expandA ω₁ x.view = .pass outs)
    (hbh : b ∉ p.Ch) (ω : Table p L) : ∃ y W o, s.member rid b = some y ∧ W <+: y.view ∧ Final o (y.signAt expandA ω W) := by
  obtain ⟨-, hxa, hxn, -, hxt⟩ := State.member_spec hx
  have h1 := h
  unfold Proc.signAt at h1
  rw [Proc.signPlan_eq hxa hxn] at h1
  obtain ⟨V', hV, h2⟩ := Shape.batch_pass_echo p.toGeometry _ _ _ _ _ _ h1
  have h3 : x.signAt expandA ω₁ V' = .echo (.pass outs) := by
    unfold Proc.signAt
    rw [x.signPlan_prefix (hV ▸ List.prefix_append _ _ : V' <+: x.view) (batch_echo_takes _ _ _ _ _ _ _ h2),
      Proc.signPlan_eq hxa hxn]
    exact h2
  obtain ⟨y, hy, hW, -⟩ := (hb.said _ _ (hb.echoed rid a x V' hx (hV ▸ List.prefix_refl _) b hbh)).2
  have hy : s.member rid b = some y := hy
  obtain ⟨-, hya, hyn, -, hyt⟩ := State.member_spec hy
  have e1 := signAt_skel expandA ω₁ hxa hxn V'
  rw [h3] at e1
  have e3 : signSkel p y.task (expandA y.pk.1) = signSkel p x.task (expandA x.pk.1) := by
    rw [hyt, hxt, OneKey.member_pk_agree hp hb hx hy]
  have e2 := signAt_skel expandA ω hya hyn V'
  rw [e3, ← e1] at e2
  obtain ⟨k₀, e, hk⟩ := Plan.map_eq_echo e2
  obtain ⟨o', rfl, -⟩ := Plan.map_eq_pass hk.symm
  exact ⟨y, V', o', hy, hW, .inl e⟩
/-- Once an honest helper has passed a batch, every honest helper keeps the outputs of each of its groups, on any table. -/
theorem outAt_passed (hp : p.Ok) (hb : Basic expandA sl ω₁ s) {rid : Rid p} {a b : Fin p.M} {x : Proc p p.κ}
    (hx : s.member rid a = some x) {outs : Fin x.task.val → Circuit.Out p.κ Fq} (h : x.signAt expandA ω₁ x.view = .pass outs)
    (hbh : b ∉ p.Ch) (ω : Table p L) {g : ℕ} (hg : g < rid.task.val) : ∃ o, outAt expandA ω s rid b g = some o := by
  obtain ⟨y, W, o, hy, hW, hf⟩ := final_of_passed hp hb hx h hbh ω
  obtain ⟨-, hya, hyn, -, hyt⟩ := State.member_spec hy
  unfold outAt
  rw [hy, Option.bind_some, lastOut_sign expandA ω hya hyn hW hf, Option.bind_some, dif_pos (hyt ▸ hg)]
  exact ⟨_, rfl⟩
/-- A member that has passed keeps the outputs with which it passed. -/
theorem outAt_pass {ω : Table p L} {rid : Rid p} {b : Fin p.M} {y : Proc p p.κ} (hy : s.member rid b = some y)
    {outs : Fin y.task.val → Circuit.Out p.κ Fq} (h : y.signAt expandA ω y.view = .pass outs) {g : ℕ} (hg : g < y.task.val) :
    outAt expandA ω s rid b g = some (outs ⟨g, hg⟩) := by
  obtain ⟨-, hya, hyn, -, -⟩ := State.member_spec hy
  unfold outAt
  rw [hy, Option.bind_some, lastOut_sign expandA ω hya hyn (List.prefix_refl _) (.inr h), Option.bind_some, dif_pos hg]
/-- What a helper keeps of a batch, on any table, stays as the state grows. -/
theorem outAt_stable (hr : Reached H expandA sl ω₁ s) (e : Extends s s') {ω : Table p L} {rid : Rid p} {b : Fin p.M} {g : ℕ}
    {o : Circuit.Out p.κ Fq} (h : outAt expandA ω s rid b g = some o) : outAt expandA ω s' rid b g = some o := by
  unfold outAt at h ⊢
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨outs, ho, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y', hy', gr, hn⟩ := e.member hy
  obtain ⟨dn, cn, tn, gt, vw, hl, rfl⟩ := gr.upd hn
  rw [hy', Option.bind_some,
    lastOut_stable ho (fun W hW => signAt_stable expandA ω gr (hr.core.member hy).counted (takesIn_mono hW)) gr.view]
  exact h
end Passed

/-! ## Keys -/

theorem rest_levels {S : Type} [AddCommGroup S] [Module Fq S] {sl : Key.Slots L} {N M h : ℕ} {levels : List ℕ} {E : Rho → Mat}
    {pub : (Fin 1 → Fq) →ₗ[Fq] S} {F : Key.Forms S N M L.ℓ sl.d} {τ₂ τ₂' : ℕ → S} {o : Key.Out1 S} {U : List (Input 1)}
    {o' : Key.Held S N L.ℓ sl.d} (hr : Final o' ((Key.rest sl N M h levels E pub F τ₂ τ₂' (some o)).run U)) :
    o'.levels = F.keyAt := by
  have hX : (Key.rest sl N M h levels E pub F τ₂ τ₂' (some o)).run U ≠ .stop := by
    rcases hr with e | e <;> rw [e] <;> simp
  rcases OneKey.rest_cases rfl hX with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ |
    ⟨c, δ, f, ⟨hU, _, e⟩ | ⟨pr, ⟨hU, _, e⟩ | ⟨pt, U', hU, e⟩⟩⟩
  · rw [e] at hr; rcases hr with e' | e' <;> cases e'
  · rw [e] at hr; rcases hr with e' | e' <;> cases e'
  · rw [e] at hr; rcases hr with e' | e' <;> cases e'
  · rw [e] at hr; rcases hr with e' | e' <;> cases e'
  · rw [e] at hr; rcases hr with e' | e' <;> cases e'
  rw [← e] at hr hX
  rcases OneKey.bind_split _ _ U' with ⟨W₁, U₁, a, -, -, h3⟩ | ⟨h1, h2⟩
  · rw [h3] at hr
    rw [← final_unique (W := []) (List.nil_prefix) (.inl rfl) hr]
  · exfalso
    rw [h2] at hr
    rcases hr with e'' | e''
    · obtain ⟨c', -, hc'⟩ := OneKey.bind_eq_echo h1 e''
      obtain ⟨a, -, ha⟩ := OneKey.bind_eq_pass hc'.symm
      cases ha
    · obtain ⟨a, ha, -⟩ := OneKey.bind_eq_pass e''
      rw [ha] at h1
      exact h1 trivial

section Keys
variable {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L} {r : Run p} {b : Fin p.M}
/-- The levels that a helper keeps of a key are its points of the forms that it took; and it has accepted the sealed list of `ρ`. -/
theorem final_levels {y : Proc p 1} (hy : s.keyProc (.inl b) r = some y) {W : List (Input 1)} (hW : W <+: y.view)
    {o : KeyOut p L sl} (h : Final o (y.keyAt expandA sl ω W)) :
    o.levels = (keyForms sl ω s r b).keyAt ∧ ∃ V ps, V ++ [.sealed ps] <+: y.view := by
  obtain ⟨W₁, U, o₁, hV, -, hrest⟩ := OneKey.keyAt_split (keyProc_mem hy).2.1 rfl (.inr ⟨o, h⟩)
  rw [← hrest] at h
  refine ⟨?_, ?_⟩
  · have h0 : 0 < takesIn W := by rw [hV]; simp [takesIn]
    have e : y.forms sl ω W = y.forms sl ω y.view := by
      unfold Proc.forms
      split
      · rw [if_pos h0, if_pos (h0.trans_le (takesIn_mono hW))]
      · rfl
    rw [rest_levels h, e, keyForms, hy]
    rfl
  · obtain ⟨c, δ, f, pr, pt, U', hU, -⟩ := OneKey.rest_final h
    refine ⟨.dealt :: .taken :: (W₁ ++ [.listed c, .coin δ, .echoed, .listed f]), pr, List.IsPrefix.trans ?_ hW⟩
    exact ⟨.sealed pt :: U', by rw [hV, hU]; simp⟩
theorem helperKey_levels {o : KeyOut p L sl} (h : helperKey expandA sl ω s b r = some o) :
    o.levels = (keyForms sl ω s r b).keyAt := by
  obtain ⟨y, hy, ho⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨W, hW, e⟩ := OneKey.firstPass_spec ho
  exact (final_levels hy hW (.inr e)).1
theorem helperHeld_levels {o : KeyOut p L sl} (h : helperHeld expandA sl ω s b r = some o) :
    o.levels = (keyForms sl ω s r b).keyAt := by
  obtain ⟨y, hy, ho⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨W, hW, e⟩ := OneKey.lastOut_spec ho
  exact (final_levels hy hW e).1
theorem rhoAccepted_of_helperKey (hb : b ∉ p.Ch) {o : KeyOut p L sl} (h : helperKey expandA sl ω s b r = some o) :
    RhoAccepted s r := by
  obtain ⟨y, hy, ho⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨W, hW, e⟩ := OneKey.firstPass_spec ho
  obtain ⟨V, ps, hV⟩ := (final_levels hy hW (.inr e)).2
  exact ⟨b, y, V, ps, hb, hy, hV⟩
end Keys
end GyreHelped.Engine.Parts
