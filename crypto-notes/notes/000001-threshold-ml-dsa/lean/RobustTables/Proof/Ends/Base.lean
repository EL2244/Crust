import RobustTables.Proof.Ends.Plan

/-! # The code of the translator beside the ideal steps and beside the base game -/
noncomputable section
namespace RobustTables.Ends.Base
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Book Firm
open MoulinTables.Wire.Ends (Goes goes fair_true beside costs_fake costs_unlock costs_look costs_foldlM)
open MoulinTables.Wire.Ends.Relay (above above_call above_hash goes_sound goes_keeps keeper_eq bind_same bind_rel relay_call relaySend askR Cells Keeps')
open MoulinCores (Costs)
open MoulinCores.Wire.Relay (both)
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key) (g : Bytes → Out)

/-- What the base game keeps. -/
structure Good (said : Told) (B : Book p) (V : Vault p) : Prop where
  keyed : ∀ k ∈ B.key, k = key.pub
  sound : B.Sound C C'
  said : Said key said B V
/-- The two runs agree, and the record of revealed items is `U`. -/
def Tie (U : Spare) {α : Type} (a : α × Cells X.R × Book p × Vault p) (b : α × Cells X.R × (Spare × Told) × Book p × Vault p) : Prop :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2.2 ∧ b.2.2.1.1 = U ∧ Good C C' key b.2.2.1.2 a.2.2.1 a.2.2.2
/-- A call costs one unless the base game lets it pass and keeps the record. -/
def price (U : Spare) : Bytes ⊕ Call p → ℕ | .inl _ => 0 | .inr y => if U.Lets y ∧ U.after y = U then 0 else 1
/-- Both runs of the code, from one state. -/
abbrev Runs (U U' : Spare) {α : Type} (c : Relay X.R α) (said : Told) (T : Cells X.R) (B : Book p) (V : Vault p) : Prop :=
  Coupled (Tie C C' key U') 1 0 (lawWith (above g C C' Q key) c (T, B, V))
    (lawWith (both Table.law (baseHost C C' Q key g)) (relayed c) (T, (U, said), B, V))

variable {C C' Q key g} {said : Told} {B B' : Book p} {V V' : Vault p}
theorem frame (h : Said key said B V) (made : B.made ⊆ B'.made) (k : Keeps' B V V') {said' : Told} {n r i} (hr : B.records n = some r)
    (hp : r.passed = some i) (hs : said' n = said n) : ∃ x y, r.list.positions[i]? = some x ∧ r.masks[i]? = some y ∧ .attempt x.attempt ∈ B'.made ∧
      said' n = some ((V'.nonces x.attempt).mask + modq (scale y.1 key.2.1)) := by
  obtain ⟨x, y, a, b, c, d⟩ := h n r i hr hp
  exact ⟨x, y, a, b, made c, by rw [hs, d, k.nonces _ c]⟩
variable (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f)
include ok hC hf
/-- The attempts of a complete list that has not passed were made. -/
theorem made_of (h : B.Sound C C') {n r} {i : ℕ} {x : Position} (hr : B.records n = some r) (hp : r.passed = none) (hx : r.list.positions[i]? = some x) :
    .attempt x.attempt ∈ B.made := by
  obtain ⟨rn, va, c, -⟩ := h.records n r hr
  obtain ⟨j, jc, -, a, -⟩ := common (v := r.list.base) (v' := r.list.base) ok hC hf va va c c
  rcases h.held j jc r.list i _ a (Listing.at_attempt hx) with b | b
  · exact (h.honest j _ (by rcases b with (b | b) | b <;> simp [b])).2
  · obtain ⟨k, -, e⟩ := b.passed (rn ▸ hr); rw [hp] at e; cases e
theorem Good.goes (h : Good C C' key said B V) {x r} (go : Goes g key (Vault.answer key) C C' Q B V x r B' V') :
    Good C C' key (recorded said x r) B' V' := by
  obtain ⟨f₁, f₂, -⟩ := goes_keeps go
  refine ⟨?_, goes_sound ok hC hf h.sound go, ?_⟩
  · cases go with
    | key e =>
      intro k a
      have a : (if KeyTest key.2 then some key.pub else none) = some k := a
      split_ifs at a; exact (Option.some.inj a).symm
    | _ => exact h.keyed
  have same (e : B'.records = B.records) (s : recorded said x r = said) : Said key (recorded said x r) B' V' := fun n r i hr hp =>
    frame h.said f₁ f₂ (e ▸ hr) hp (by rw [s])
  cases go with
  | refused => exact same rfl (by cases x <;> rfl)
  | @complete j l κ =>
    intro n r i hr hp
    replace hr := (note_records ..).symm.trans hr
    split_ifs at hr with z
    · obtain rfl := Option.some.inj hr; cases hp
    · exact frame h.said f₁ f₂ hr hp rfl
  | @masks j m toss reply more o chals _ r₀ D _ _ _ _ _ h₀ =>
    intro n r i hr hp
    replace hr := (note_records ..).symm.trans hr
    split_ifs at hr with z
    · obtain rfl := Option.some.inj hr
      subst z
      obtain ⟨x, y, a, b, c⟩ := frame h.said f₁ f₂ h₀ hp (said' := said) rfl
      exact ⟨x, y, a, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 b).1).trans b, c⟩
    · exact frame h.said f₁ f₂ hr hp rfl
  | @ask m r₀ x y z h₀ hx hy _ np hz =>
    intro n r i hr hp
    replace hr := (note_records ..).symm.trans hr
    have hz := (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 hz)).1
    split_ifs at hr with e
    · obtain rfl := Option.some.inj hr
      subst e
      cases z with
      | none => cases hp
      | some z =>
        obtain rfl : r₀.asked = i := Option.some.inj hp
        refine ⟨x, y, hx, hy, made_of ok hC hf h.sound h₀ np hx, (update_self ..).trans ?_⟩
        dsimp only at hz
        split_ifs at hz
        exact hz
    · refine frame h.said f₁ f₂ hr hp ?_
      cases z with
      | none => rfl
      | some z => exact update_of_ne e ..
  | _ => exact same rfl rfl

/-- One call of the ideal steps. -/
theorem one (h : Good C C' key said B V) {U : Spare} {y : Call p} (l : U.Lets y) (T : Cells X.R) :
    Runs C C' Q key g U (U.after y) (pass (R := X.R) (.inr y)) said T B V := by
  have e : lawWith (both Table.law (baseHost C C' Q key g)) (relayed (X := X) (pass (.inr y))) (T, (U, said), B, V) =
      (lawWith (beside g (Vault.answer key)) (Book.step C C' Q y B) V).map
        fun o => (o.1.1, T, (U.after y, recorded said y o.1.1), o.1.2, o.2) := by
    simp only [Firm.relayed, Wire.pass, via_call, Firm.base, RobustTables.lift, lawWith_call, both, baseHost, baseMove, if_pos l, fixed_map, fixed_lawWith, keeper_eq, PMF.map_comp]
    rfl
  rw [Runs, above_call, e, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact bind_same _ fun o ho => .pure ⟨rfl, rfl, rfl, rfl, h.goes ok hC hf (goes (fair_true key) h.keyed y V ho)⟩
/-- Code that costs nothing. -/
theorem calm {U : Spare} {α : Type} {c : Relay X.R α} (hc : Costs (Sum.elim (price U) fun _ => 0) c 0) (h : Good C C' key said B V) (T : Cells X.R) :
    Runs C C' Q key g U U c said T B V := by
  induction c generalizing said T B V with
  | ret a => exact .pure ⟨rfl, rfl, rfl, rfl, h⟩
  | draw μ k ih => exact bind_same μ fun b hb => ih b (hc b hb) h T
  | ask z k ih =>
    have first : Runs C C' Q key g U U (call (R := Two (Two (fun _ => Out) Call.Reply) Table.Val) z) said T B V := by
      rcases z with (z | y) | z
      · have e : lawWith (both Table.law (baseHost C C' Q key g)) (relayed (X := X) (pass (.inl z))) (T, (U, said), B, V) =
            .pure (g z, T, (U, said), B, V) := by
          simp only [Firm.relayed, Wire.pass, via_call, Firm.base, RobustTables.lift, lawWith_call, both, baseHost, PMF.pure_map]
        show Runs C C' Q key g U U (Wire.pass (.inl z)) said T B V
        rw [Runs, above_hash, e]
        exact .pure ⟨rfl, rfl, rfl, rfl, h⟩
      · have l : U.Lets y ∧ U.after y = U := by
          by_contra n
          have := hc.1
          simp only [Sum.elim_inl, price, if_neg n] at this
          omega
        have := one (g := g) (Q := Q) ok hC hf h l.1 T
        rwa [l.2] at this
      · simp only [Runs, Firm.relayed, via_call, Wire.look, lawWith_call, above, both]
        rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
        exact bind_same _ fun o _ => .pure ⟨rfl, rfl, rfl, rfl, h⟩
    rw [Runs, Prog.ask_eq, Firm.relayed, via_bind, lawWith_seq, lawWith_seq]
    refine bind_rel first ?_
    rintro ⟨a, T₁, B₁, V₁⟩ ⟨_, _, ⟨_, s₁⟩, _⟩ ⟨rfl, rfl, rfl, rfl, h₁⟩
    exact ih a (by simpa only [Nat.zero_sub] using hc.2 a) h₁ T₁
omit ok hC hf

/-! ## The code after the first call -/
theorem free (U : Spare) {y : Call p} (l : U.Lets y) (e : U.after y = U) :
    Costs (Sum.elim (price U) fun _ => 0) (pass (R := X.R) (.inr y)) 0 := Costs.call (if_pos ⟨l, e⟩).le
theorem free_copy (U : Spare) (F x r) (D : Book p) : Costs (Sum.elim (price U) fun _ => 0) (copy (R := X.R) C Q F x r D) 0 := by
  refine Costs.via (c := fun _ => 0) ?_ (Costs.zero _ _)
  rintro (z | z)
  · exact Costs.call le_rfl
  · cases z <;> cases x <;> first | trivial | exact free U trivial rfl
theorem free_send (U : Spare) (σ : Setting X.R) (M j l) : Costs (Sum.elim (price U) fun _ => 0) (relaySend C C' σ M j l) 0 := by
  refine Costs.bind (a := 0) (b := 0) (costs_fake C C' ..) (fun o => Costs.map ?_) le_rfl
  cases l with
  | step v =>
    refine (costs_foldlM (a := 0) (fun M i => Costs.ite (Costs.bind (a := 0) (b := 0) (free U (y := .ask _) trivial rfl) (fun z => ?_) le_rfl) ?_) _ _).le (by simp)
    · cases z with
      | none => trivial
      | some z => exact costs_unlock C C' ..
    · trivial
  | _ => trivial

theorem _root_.RobustTables.Ends.partBase : PartBase := fun p X C C' Q key g x W M U said T B V ok hC hf l used apart k s d => by
  have h : Good C C' key said B V := ⟨k, s, d⟩
  refine Coupled.mono (Rel := Tie C C' key (past U x)) ?_ (fun a b e => ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.said⟩) le_rfl le_rfl
  cases x with
  | hash z =>
    refine calm ok hC hf (Costs.map ?_) h T
    cases M.set z with
    | none => exact costs_look _
    | some v => trivial
  | commit j a =>
    refine calm ok hC hf ?_ h T
    simp only [Wire.relay]
    split
    · next w =>
      have u := used j _ (by rw [w.1]; nofun)
      refine Costs.bind (a := 0) (b := 0) (free U (apart _ u) (by simp only [Spare.after, Set.insert_eq_of_mem u])) (fun e =>
        Costs.bind (a := 0) (b := 0) (free_copy ..) (fun o => ?_) le_rfl) le_rfl
      refine Costs.ite (Costs.bind (a := 0) (b := 0) (costs_fake C C' ..) (fun _ => ?_) le_rfl) ?_ <;> trivial
    · trivial
  | «show» j n i c =>
    refine calm ok hC hf ?_ h T
    simp only [Wire.relay]
    cases W.kitAt j n i with
    | none => trivial
    | some κ =>
      refine Costs.bind (a := 0) (b := 0) (costs_look _) (fun _ => Costs.ite (Costs.bind (a := 0) (b := 0) (free U (y := .reclaim ..) trivial rfl)
        (fun _ => (free_copy ..).map) le_rfl) ?_) le_rfl
      trivial
  | call y named =>
    rw [relay_call C C' Q l.2, Firm.relayed, via_bind, lawWith_seq, lawWith_seq]
    refine bind_rel (one (g := g) (Q := Q) ok hC hf h l.1 T) ?_
    rintro ⟨a, T₁, B₁, V₁⟩ ⟨_, _, ⟨_, s₁⟩, _⟩ ⟨rfl, rfl, rfl, rfl, h₁⟩
    refine calm ok hC hf (Costs.bind (a := 0) (b := 0) (free_copy ..) (fun o => ?_) le_rfl) h₁ T₁
    dsimp only
    cases (W.note named o.2 y (if Late y then o.1 else a)).2 with
    | none => trivial
    | some m => exact (free_send ..).map

end RobustTables.Ends.Base
