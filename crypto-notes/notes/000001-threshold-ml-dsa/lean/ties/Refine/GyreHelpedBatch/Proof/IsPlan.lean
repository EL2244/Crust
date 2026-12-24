import Refine.GyreHelpedBatch.Statement.Keygen
import GyreHelped.Engine.Proof.Check.Bind
/-! # The parts of key generation are the model's plan -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)
open Polynomial

/-! ## A batch that has passed stands at the end of its plan -/
section Batch
variable {O : Oracles} {g : Geometry} {α : Type} {p : Part g α} {x x' : Helper g} {r b : Bytes}
theorem speak_passed (h : x.speak O p = .ok (r, x')) (hx : x.stage = .running) (h' : x'.stage = .passed) :
    ∃ a, x'.node O p = .pass a := by
  unfold Helper.speak at h
  split at h
  · split at h
    · cases h
    · cases h; cases hx.symm.trans h'
  · cases h; cases hx.symm.trans h'
  · cases h; cases hx.symm.trans h'
  · cases h; cases hx.symm.trans h'
  · rename_i a e
    cases h; exact ⟨a, e⟩
  · cases h
theorem hear_stage (h : x.hear O p b = .ok x') : x'.stage = x.stage := by
  unfold Helper.hear at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h
theorem toss_stage : (x.toss O p).stage = x.stage := by
  unfold Helper.toss
  split <;> rfl
theorem round_passed (h : (x.round O p b).1 = .ok r) (h' : (x.round O p b).2.stage = .passed) :
    ∃ a, (x.round O p b).2.node O p = .pass a := by
  unfold Helper.round at *
  dsimp only at *
  split at h <;> rename_i hs <;> simp only [hs] at h' ⊢
  · split_ifs at h h' <;> cases h'
  · generalize e : (if b.length ≠ _ then _ else _ : Except Abort (Bytes × Helper g)) = u at h h' ⊢
    cases u with
    | error _ => cases h
    | ok z =>
      split_ifs at e
      exact speak_passed (x' := z.2) e rfl h'
  · split at h
    · rename_i z e
      simp only [e] at h' ⊢
      cases e1 : x.hear O p b with
      | error _ => rw [e1] at e; cases e
      | ok y =>
        rw [e1] at e
        exact speak_passed (x' := z.2) e (toss_stage.trans ((hear_stage e1).trans hs)) h'
    · cases h
  · cases h
  · cases h
end Batch

/-! ## The plan between the batches -/
variable (O : Oracles) (K : Kem) (raw : Bytes → List Bytes → ℕ → Fin 256) (w : Member) (j : Fin w.c.M)
section Tails
variable (o : Key.Out1 Fq) (F : Key.Forms Fq w.c.N w.c.M 284 11) (τ : (ℕ → Fq) × (ℕ → Fq))
abbrev Tail := Plan 1 Fq (Key.Held Fq w.c.N 284 11)
def tailB (rho : Rho) (t : Vec 6 Fq) : Tail w :=
  (batch (Key.geo w.c.M w.c.h) (At 1 (helperPt j)) (w.c.N * 256 * 11) (w.c.N * 256 * 11) τ.1 τ.2
    (Key.products (At 1 (helperPt j)) slots w.c.N F.key (slots.baseAt ((expand rho).getD 0) o.s1) τ.1)).bind fun x =>
      .echo (.pass ⟨o.s1, Key.sigmaOf slots w.c.N x, F.keyAt, rho, t⟩)
def tailT (rho : Rho) : Tail w :=
  .sealed ((ofFn (Gyre.Circuit.matAct ((expand rho).getD 0) o.s1 + o.s2)).map (·, w.c.h)) fun pt =>
    tailB w j o F τ rho (Key.atZero (6 * 256) pt)
def tailR : Tail w := .sealed ((ofFn o.rho).map (·, w.c.h)) fun pr =>
  if ∀ b, (Key.atZero 32 pr b).val < 256 then tailT w j o F τ (Key.rhoOf (Key.atZero 32 pr)) else .stop
def tailF (δ : Ext Fq) : Tail w :=
  .list ((ofFn (F.shareComb δ)).map (·, w.c.h) ++ [w.c.l].flatMap fun l => (ofFn (F.levelComb l δ)).map (·, l + w.c.h - 1))
    fun ps => if Key.LaneTest [w.c.l] ps then tailR w j o F τ else .stop
def tailC : Tail w := .list ((ofFn o.coins).map (·, w.c.h)) fun _ => .coin .form fun δ => .echo (tailF w j o F τ δ)
end Tails

variable (y : Party w.c)
theorem rest_some {o} (h : y.drawn O w j = some o) (τ) : y.rest O w j τ = tailC w j o (y.forms O w j) τ := by
  unfold Party.rest
  rw [h]
  rfl
/-- The plan after batch 1 stands at the node N τ on each tape of batch 2. -/
def StandsAt (N : (ℕ → Fq) × (ℕ → Fq) → Tail w) : Prop := ∀ τ, (y.rest O w j τ).run y.view = N τ
def One : Prop := ∃ a, y.one.node O (y.first O w j) = .pass a
def Mid : Prop := ∃ o, y.drawn O w j = some o ∧
  ((y.seals w = 0 ∧ (StandsAt O w j y (tailC w j o (y.forms O w j)) ∨
      (∃ δ, StandsAt O w j y fun τ => .echo (tailF w j o (y.forms O w j) τ δ)) ∨
      (∃ δ, StandsAt O w j y fun τ => tailF w j o (y.forms O w j) τ δ) ∨ StandsAt O w j y (tailR w j o (y.forms O w j)))) ∨
    y.seals w = 1 ∧ StandsAt O w j y fun τ => tailT w j o (y.forms O w j) τ y.rho)
def Two : Prop := ∃ o, y.drawn O w j = some o ∧ StandsAt O w j y fun τ => tailB w j o (y.forms O w j) τ y.rho y.t
def Kept : Prop := ∃ x, y.two.node O (y.second O w j) = .pass x ∧
  y.kept = fun v => if h : v < 5 * 256 then (((y.drawn O w j).map Key.Out1.s1).getD 0) ⟨v, h⟩ else Key.flat x (v - 5 * 256)
def Good : Prop := match y.phase with
  | .middle => One O w j y ∧ Mid O w j y
  | .products => One O w j y ∧ Two O w j y
  | .final | .done => One O w j y ∧ Two O w j y ∧ Kept O w j y
  | .failed => True
  | _ => y.view = []

variable {O w j y}
theorem StandsAt.next {N N'} {y' : Party w.c} (h : StandsAt O w j y N) (e : ∀ τ, y'.rest O w j τ = y.rest O w j τ) {i : Input 1}
    (hv : y'.view = y.view ++ [i]) (hN : ∀ τ, (N τ).after i = N' τ) : StandsAt O w j y' N' := fun τ => by
  rw [e, hv, Plan.run_append, h τ]
  exact hN τ
theorem polys_length (M n L) : (polysOf M n L).length = n := by simp [polysOf]
theorem seals_after (l : List (Input 1)) : (y.after w l).seals w = y.seals w + Party.seals w { y with view := l } :=
  List.countP_append ..
theorem unsealed_ok {s own b x} (h : y.unsealed O w j s own b = .ok x) : ∃ d, x.2 = { y with dg := d } := by
  unfold Party.unsealed at h
  repeat' split at h
  all_goals first | (cases h; exact ⟨_, rfl⟩) | cases h
theorem toss_same (h : ∀ t k, y.node O w j ≠ .coin t k) : y.toss O w j = y := by
  unfold Party.toss
  split
  · rename_i e _; exact absurd e (h _ _)
  · rfl

/-- Between the batches, an answer leads to the next node, to batch 2 or to a stop. -/
theorem hear_mid {b} {y₁ : Party w.c} (hm : Mid O w j y) (h : y.hear O w j b = .ok y₁) :
    let y' := y₁.toss O w j
    y'.phase = y.phase ∧ (One O w j y → One O w j y') ∧ (Mid O w j y' ∨ Two O w j y' ∨ y'.node O w j = .stop) := by
  obtain ⟨o, ho, ⟨s0, hs | ⟨δ, hs⟩ | ⟨δ, hs⟩ | hs⟩ | ⟨s1, hs⟩⟩ := hm <;> have hn : y.node O w j = _ := hs 0 <;>
    unfold Party.hear at h <;> rw [hn] at h
  · simp only [tailC] at h
    repeat' split at h
    all_goals try cases h
    rename_i L _ _ _
    have st : StandsAt O w j ((y.absorb O w b).after w [.listed (polysOf w.c.M ((ofFn o.coins).map (·, w.c.h)).length L)])
        fun τ => .coin .form fun δ => .echo (tailF w j o (y.forms O w j) τ δ) :=
      hs.next (fun _ => rfl) rfl fun τ => by rw [tailC, Plan.after_list_listed, if_pos (polys_length ..)]
    intro y'
    have e : ∃ δ, y' = ((y.absorb O w b).after w [.listed (polysOf w.c.M ((ofFn o.coins).map (·, w.c.h)).length L)]).after w
        [.coin δ] := by
      unfold y' Party.toss
      rw [show Party.node O w _ j = _ from st 0, show Party.view _ = y.view ++ [_] from rfl, List.getLast?_concat]
      exact ⟨_, rfl⟩
    obtain ⟨δ, e⟩ := e
    rw [e]
    exact ⟨rfl, id, .inl ⟨o, ho, .inl ⟨by rw [seals_after, seals_after]; exact s0, .inr (.inl ⟨δ, st.next (fun _ => rfl) rfl fun _ => rfl⟩)⟩⟩⟩
  · dsimp only at h
    cases e : y.unsealed O w j 4 [] b with
    | error _ => rw [e] at h; cases h
    | ok x =>
      rw [e] at h
      obtain ⟨d, ed⟩ := unsealed_ok e
      cases h
      simp only [ed]
      have st : StandsAt O w j (Party.after w { y with dg := d } [.echoed]) fun τ => tailF w j o (y.forms O w j) τ δ :=
        hs.next (fun _ => rfl) rfl fun _ => rfl
      rw [toss_same fun t k e => by cases (st 0).symm.trans e]
      exact ⟨rfl, id, .inl ⟨o, ho, .inl ⟨by rw [seals_after]; exact s0, .inr (.inr (.inl ⟨δ, st⟩))⟩⟩⟩
  · simp only [tailF] at h
    repeat' split at h
    all_goals try cases h
    rename_i L _ _ _
    generalize hp : polysOf _ _ L = ps
    have st : StandsAt O w j ((y.absorb O w b).after w [.listed ps])
        fun τ => if Key.LaneTest [w.c.l] ps then tailR w j o (y.forms O w j) τ else .stop :=
      hs.next (fun _ => rfl) rfl fun τ => by rw [tailF, Plan.after_list_listed, if_pos (hp ▸ polys_length ..)]
    intro y'
    rw [show y' = _ from toss_same fun t k e => by have := (st 0).symm.trans e; split_ifs at this <;> cases this]
    refine ⟨rfl, id, ?_⟩
    by_cases c : Key.LaneTest [w.c.l] ps <;> simp only [c, if_true, if_false] at st
    · exact .inl ⟨o, ho, .inl ⟨by rw [seals_after]; exact s0, .inr (.inr (.inr st))⟩⟩
    · exact .inr (.inr (st 0))
  · simp only [tailR] at h
    cases e : y.unsealed O w j (y.seals w) (((ofFn o.rho).map (·, w.c.h)).map (·.1)) b with
    | error _ => rw [e] at h; cases h
    | ok x =>
      rw [e] at h
      obtain ⟨d, ed⟩ := unsealed_ok e
      simp only [Except.bind, ed, s0, if_true] at h
      split at h <;> cases h
      generalize hp : polysOf _ _ x.1 = ps
      have st : StandsAt O w j { Party.after w { y with dg := d } [.sealed ps] with rho := Key.rhoOf (Key.atZero 32 ps) }
          fun τ => if ∀ b, (Key.atZero 32 ps b).val < 256 then tailT w j o (y.forms O w j) τ (Key.rhoOf (Key.atZero 32 ps)) else .stop :=
        hs.next (fun _ => rfl) rfl fun τ => by rw [tailR, Plan.after_sealed_sealed, if_pos (hp ▸ polys_length ..)]
      intro y'
      rw [show y' = _ from toss_same fun t k e => by have := (st 0).symm.trans e; split_ifs at this <;> cases this]
      refine ⟨rfl, id, ?_⟩
      by_cases c : ∀ b, (Key.atZero 32 ps b).val < 256
      · simp only [if_pos c] at st
        exact .inl ⟨o, ho, .inr ⟨(seals_after (y := { y with dg := d }) _).trans (congrArg (· + 1) s0), st⟩⟩
      · simp only [if_neg c] at st
        exact .inr (.inr (st 0))
  · simp only [tailT] at h
    cases e : y.unsealed O w j (y.seals w)
      (((ofFn (Gyre.Circuit.matAct ((expand y.rho).getD 0) o.s1 + o.s2)).map (·, w.c.h)).map (·.1)) b with
    | error _ => rw [e] at h; cases h
    | ok x =>
      rw [e] at h
      obtain ⟨d, ed⟩ := unsealed_ok e
      simp only [Except.bind, ed, s1, one_ne_zero, if_false] at h
      split at h <;> cases h
      generalize hp : polysOf _ _ x.1 = ps
      have st : StandsAt O w j { Party.after w { y with dg := d } [.sealed ps] with t := Key.atZero (6 * 256) ps }
          fun τ => tailB w j o (y.forms O w j) τ y.rho (Key.atZero (6 * 256) ps) :=
        hs.next (fun _ => rfl) rfl fun τ => by rw [tailT, Plan.after_sealed_sealed, if_pos (hp ▸ polys_length ..)]
      intro y'
      rw [show y' = _ from toss_same fun t k e => by
        have := (st 0).symm.trans e
        unfold tailB batch at this
        split_ifs at this <;> cases this]
      exact ⟨rfl, id, .inr (.inl ⟨o, ho, st⟩)⟩

theorem relay_ok {α : Type} {p : Part w.c.geo α} {x b k z} (h : Party.relay O w p x b k = .ok z) :
    ∃ r, (x.round O p b).1 = .ok r ∧ k r (x.round O p b).2 = .ok z := by
  unfold Party.relay at h
  cases e : (x.round O p b).1 with
  | error _ => rw [e] at h; cases h
  | ok r => rw [e] at h; exact ⟨r, rfl, h⟩
theorem speak_good {z} (hp : y.phase = .middle) (h1 : One O w j y) (hm : Mid O w j y ∨ Two O w j y ∨ y.node O w j = .stop)
    (h : y.speak O w j = .ok z) : Good O w j z.2 := by
  have mid (m : Mid O w j y) : Good O w j y := by unfold Good; rw [hp]; exact ⟨h1, m⟩
  unfold Party.speak at h
  rcases hm with m | ⟨o, ho, hs⟩ | hn
  · obtain ⟨o, ho, ⟨s0, hs | ⟨δ, hs⟩ | ⟨δ, hs⟩ | hs⟩ | ⟨s1, hs⟩⟩ := id m <;> rw [show y.node O w j = _ from hs 0] at h <;>
      simp only [tailC, tailF, tailR, tailT] at h <;> (try split at h) <;> cases h <;> exact mid m
  · rw [show y.node O w j = _ from hs 0] at h
    unfold tailB batch at h
    by_cases c : 2 ^ 24 < w.c.N * 256 * 11 + w.c.N * 256 * 11
    · simp only [if_pos c, Plan.bind] at h
      cases h
    · simp only [if_neg c, Plan.bind] at h
      obtain ⟨r, _, e⟩ := relay_ok h
      cases e
      exact ⟨h1, o, ho, hs⟩
  · rw [hn] at h
    cases h

theorem finish_kept {x} (h : y.two.node O (y.second O w j) = .pass x) : (y.finish O w j).2.kept =
    fun v => if h : v < 5 * 256 then (((y.drawn O w j).map Key.Out1.s1).getD 0) ⟨v, h⟩ else Key.flat x (v - 5 * 256) := by
  unfold Party.finish
  dsimp only
  rw [h]
theorem helps_good {b z} (hg : Good O w j y) (hp : y.phase = .deals ∨ y.phase = .circuit ∨ y.phase = .middle ∨
    y.phase = .products ∨ y.phase = .final) (h : y.helps O w j b = .ok z) : Good O w j z.2 := by
  unfold Party.helps at h
  unfold Good at hg
  rcases hp with hp | hp | hp | hp | hp <;> rw [hp] at h hg <;> dsimp only at h hg
  · split at h
    · obtain ⟨r, _, e⟩ := relay_ok h
      cases e
      exact hg
    · cases h
  · obtain ⟨r, e1, e⟩ := relay_ok h
    split_ifs at e with c
    · generalize hy : Party.absorb O w _ _ = y' at e
      have hv : y'.view = [] := hy ▸ hg
      refine speak_good (hy ▸ rfl) (hy ▸ round_passed e1 c) ?_ e
      cases ho : y'.drawn O w j with
      | none => exact .inr (.inr (by unfold Party.node Party.rest; rw [ho, hv]; rfl))
      | some o => exact .inl ⟨o, ho, .inl ⟨by rw [Party.seals, hv]; rfl, .inl fun τ => by rw [hv, rest_some O w j y' ho]; rfl⟩⟩
    · cases e
      unfold Good
      simp only [hp]
      exact hg
  · cases e : y.hear O w j b with
    | error _ => rw [e] at h; cases h
    | ok y₁ =>
      rw [e] at h
      obtain ⟨a, c, d⟩ := hear_mid hg.2 e
      exact speak_good (a.trans hp) (c hg.1) d h
  · obtain ⟨r, e1, e⟩ := relay_ok h
    split_ifs at e with c <;> cases e
    · obtain ⟨x, hx⟩ := round_passed e1 c
      refine ⟨hg.1, hg.2, x, hx, ?_⟩
      exact finish_kept (y := { y with phase := .products, two := _ }) hx
    · unfold Good
      simp only [hp]
      exact hg
  · split_ifs at h <;> cases h
    exact hg

theorem round_good (hj : j.val = w.me) (b) (hg : Good O w j y) : Good O w j (y.round O K w b).2 := by
  have hm : w.me < w.c.M := hj ▸ j.2
  obtain rfl : j = ⟨w.me, hm⟩ := Fin.ext hj
  have fail : Good O w ⟨w.me, hm⟩ { y with phase := .failed } := trivial
  have help (hp : y.phase = .deals ∨ y.phase = .circuit ∨ y.phase = .middle ∨ y.phase = .products ∨ y.phase = .final) :
      Good O w ⟨w.me, hm⟩ (match y.helps O w ⟨w.me, hm⟩ b with
      | .ok x => (Except.ok x.1, x.2)
      | .error e => ((.error e : Except Abort Bytes), { y with phase := .failed })).2 := by
    split
    · rename_i e; exact helps_good hg hp e
    · exact fail
  unfold Party.round
  cases hp : y.phase <;> simp only [dif_pos hm, if_pos hm]
  case done => exact hg
  case failed => exact hg
  case deals => exact help (.inl hp)
  case circuit => exact help (.inr (.inl hp))
  case middle => exact help (.inr (.inr (.inl hp)))
  case products => exact help (.inr (.inr (.inr (.inl hp))))
  case final => exact help (.inr (.inr (.inr (.inr hp))))
  all_goals
    unfold Good at hg
    rw [hp] at hg
  · split_ifs
    · cases y.link.first O K
      · exact fail
      · exact hg
    · exact fail
  · cases y.link.second O K b
    · exact fail
    · exact hg
  · cases y.link.third O K b
    · exact fail
    · exact hg
theorem after_good (hj : j.val = w.me) (l : List Bytes) : Good O w j (w.after O K raw l) := by
  unfold Member.after
  induction l using List.reverseRecOn with
  | nil => exact rfl
  | append_singleton l b ih => rw [List.foldl_append]; exact round_good K hj b ih

theorem flat_at {N l d : ℕ} (x : Fin N → Fin l → Fin d → Fq) (a : Fin N) (p : Fin l) (c : Fin d) :
    Key.flat x ((a.val * l + p.val) * d + c.val) = x a p c := by
  have e : (a.val * l + p.val) * d + c.val = (finProdFinEquiv (finProdFinEquiv (a, p), c)).val := by
    simp only [finProdFinEquiv_apply_val]; ring
  rw [e, Key.flat, dif_pos (Fin.isLt _)]
  simp only [Fin.eta, Equiv.symm_apply_apply]
theorem slots_elt (c : Fin 11 → Fq) : slots.elt c = elem c := by
  unfold Key.Slots.elt
  rw [Module.Basis.equivFun_ofEquivFun]
  rfl

theorem share_eq {N : ℕ} (f : ℕ → Fq) (x : Fin N → Fin 256 → Fin 11 → Fq)
    (h : ∀ (a : Fin N) (p : Fin 256) (c : Fin 11), f (5 * 256 + (a.val * 256 + p.val) * 11 + c.val) = x a p c) (a : Fin N) (k : Fin 256) :
    ∑ p : Fin 256, Fips204.Ntt.root p ^ (k : ℕ) • (elem fun c => f (5 * 256 + (a.val * 256 + p.val) * 11 + c.val)) =
      slots.elt (Key.sigmaOf slots N x a k) := by
  have e : Key.sigmaOf slots N x a k = ∑ p : Fin 256, Fips204.Ntt.root p ^ (k : ℕ) • x a p := by
    funext c
    rw [Finset.sum_apply]
    rfl
  have s (u : Finset (Fin 256)) (g : Fin 256 → Fin 11 → Fq) : elem (∑ p ∈ u, g p) = ∑ p ∈ u, elem (g p) := map_sum coordinates.symm g u
  rw [slots_elt, e, s]
  exact sum_congr rfl fun p _ => by rw [elem_smul, funext (h a p)]

set_option maxRecDepth 100000 in
theorem is_plan : IsPlan := by
  intro O K raw w l j hj y hp τ₁ τ₂
  have hg : Good O w j y := after_good K raw hj l
  obtain ⟨⟨a, h1⟩, ⟨o, ho, h2⟩, x, h3, h4⟩ : One O w j y ∧ Two O w j y ∧ Kept O w j y := by
    unfold Good at hg
    rcases hp with hp | hp <;> rwa [hp] at hg
  obtain rfl : a = some o := by rw [← ho, Party.drawn, h1]
  refine ⟨⟨o.s1, Key.sigmaOf slots w.c.N x, (y.forms O w j).keyAt, y.rho, y.t⟩, ?_, rfl, rfl, fun i e => (slots_elt _).symm, fun i => ?_⟩
  · rw [List.append_assoc, List.cons_append, Key.plan, Plan.run_cons]
    refine (Plan.run_bind_pass _ _ _ _ _ h1).trans ?_
    have := h2 (τ₂ 0, τ₂ 1)
    rw [Party.rest, ho] at this
    rw [Plan.run_append]
    refine (congrArg (Plan.run · y.two.view) this).trans ?_
    unfold Helper.node Party.second Party.batch at h3
    rw [ho] at h3
    simp only [Sizes.randoms, Sizes.covers, productSizes, Nat.zero_add, Nat.add_zero, Option.map_some, Option.getD_some] at h3
    have := Plan.run_bind_pass (fun x => Plan.echo (.pass
      (⟨o.s1, Key.sigmaOf slots w.c.N x, (y.forms O w j).keyAt, y.rho, y.t⟩ : Key.Held Fq w.c.N 284 11))) _ _ [] _ h3
    rw [List.append_nil] at this
    refine Eq.trans ?_ this
    unfold tailB τ₂ Party.second Party.batch
    rw [ho]
    rfl
  · rw [ho] at h4
    refine Prod.ext (funext fun v => ?_) (funext fun a => funext fun k => ?_)
    · show y.kept v = _
      rw [h4]
      exact dif_pos v.2
    · simp only [HolderKey.share, Party.holderKey]
      refine share_eq y.kept x (fun a p c => ?_) a k
      rw [h4]
      dsimp only
      rw [dif_neg (by omega), Nat.add_assoc, Nat.add_sub_cancel_left]
      exact flat_at x a p c
end Refine.GyreHelpedBatch
