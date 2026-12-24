import GyreHelped.Engine.Proof.Carry.Sign.Lambda
import GyreHelped.Engine.Proof.CorrectJoin
import GyreHelped.Engine.Proof.Check.Sound
import GyreHelped.Engine.Proof.Key.Counts
/-! # The batch is true on the game's table, and so on the simulator's

On a table that reaches the cell with no luck, the honest helpers' points of the program's random sharings fit degree `D₀` and the
view's rounds are the openings of the run in the clear (`trueAt_of`). A table moved for a clear change that keeps the openings has
the same (`TrueAt.back`). What a helper of the batch sends at a state on the way to the cell is what the program sends on the tapes
that `read` reads (`sends_read`). -/
noncomputable section
namespace GyreHelped.Engine.SignLift
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

theorem clear_apply (E : Rho → Mat) (π : State p L) (rid : Rid p) (ρ : Rho) (V : List (Input p.κ)) (ω : Table p L) (u : ℕ) :
    clear E π rid ρ V ω u = toLanes p.κ (tapePoly E π rid ρ V ω u) := rfl
attribute [local irreducible] tapePoly clear

/-! ## Circuits along inputs -/

section Follow
variable {κ : ℕ} {S S' α β γ : Type}
theorem follow_map (f : S → S') (g : α → β) : ∀ (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) (V : List (Input κ)),
    (c.map f g).follow (log.map (Prod.map (Show.map f) id)) V =
      (c.follow log V).map fun y => (g y.1, y.2.1.map (Prod.map (Show.map f) id), y.2.2)
  | .ret a, log, V => rfl
  | .ask v c, log, [] => rfl
  | .ask v c, log, e :: V => by
    cases e with
    | shown o =>
      rw [Circ.map, follow_ask_shown, follow_ask_shown, List.length_map]
      split_ifs
      · rw [← follow_map f g (c o) _ V, List.map_append, List.zip_map_left]
      · rfl
    | _ => rfl

theorem follow_opened : ∀ (c : Circ κ (Fin κ → Fq) α) (log : List (Show (Fin κ → Fq) × (Fin κ → Fq))) (W : List (Input κ)),
    ∃ Lg, c.follow log (c.opened.map .shown ++ W) = some (c.run.2, Lg, W)
  | .ret a, log, W => ⟨log, rfl⟩
  | .ask v c, log, W => by
    obtain ⟨Lg, h⟩ := follow_opened (c (v.map Show.value)) (log ++ v.zip (v.map Show.value)) W
    refine ⟨Lg, ?_⟩
    show (Circ.ask v c).follow log (.shown (v.map Show.value) :: ((c (v.map Show.value)).opened.map .shown ++ W)) = _
    rw [follow_ask_shown, if_pos (List.length_map _), h]
    rfl

theorem opened_of_true (k : α → List (Show (Fin κ → Fq) × (Fin κ → Fq)) → Plan κ (Fin κ → Fq) β) (a : α) (Lg) :
    ∀ (c : Circ κ (Fin κ → Fq) α) (log : List (Show (Fin κ → Fq) × (Fin κ → Fq))) (os : List (List (Fin κ → Fq))),
      c.follow log (os.map .shown) = some (a, Lg, []) →
      (∀ V₀ o, V₀ ++ [.shown o] <+: os.map .shown → ((c.plan k log).run V₀).ShowTrue o) → os = c.opened
  | .ret a', log, os, h, _ => by
    simp only [Circ.follow, Option.some.injEq, Prod.mk.injEq, List.map_eq_nil_iff] at h
    exact h.2.2
  | .ask v c, log, [], h, _ => by simp [follow_ask_nil] at h
  | .ask v c, log, o :: os, h, ht => by
    obtain rfl : o = v.map Show.value := ht [] o (by simp)
    rw [List.map_cons, follow_ask_shown, if_pos (List.length_map _)] at h
    have := opened_of_true k a Lg (c _) _ os h fun V₀ o' hV => by
      have := ht (.shown (v.map Show.value) :: V₀) o' (by simpa using hV)
      rwa [Plan.run_cons, Circ.plan, Plan.after_show_shown, if_pos (List.length_map _)] at this
    rw [this]; rfl

theorem programShown_eq (os : List (List (Fin κ → Fq))) (W : List (Input κ)) :
    Hide.programShown (.dealt :: .taken :: (os.map .shown ++ .dealt :: .echoed :: W)) = os := by
  unfold Hide.programShown
  simp only [List.takeWhile_cons, Bool.not_false, if_true, List.filterMap_cons]
  induction os with
  | nil => simp
  | cons o os ih => simpa using ih
end Follow

/-! ## What the helpers hold -/

section Held
variable {E : Rho → Mat} {π : State p L} {rid : Rid p} {ρ : Rho} {V : List (Input p.κ)} {c1 : Deal.Count}

theorem streams_agree {ω ω' : Table p L} (h : BatchAgree rid ω ω') {κ : ℕ} (x : Proc p κ) (hx : x.run = rid.run) (k : ℕ) :
    x.streams ω (dealOf rid) k = x.streams ω' (dealOf rid) k := by
  have e : ω.streams rid.run (dealOf rid) k = ω'.streams rid.run (dealOf rid) k := by
    funext a b y
    unfold Table.streams
    split_ifs
    exacts [h.streams _ _ _ _, rfl]
  funext i j
  simp only [Proc.streams, Proc.stream, hx, e]
theorem held_agree {ω ω' : Table p L} (h : BatchAgree rid ω ω') {κ : ℕ} (x : Proc p κ) (hx : x.run = rid.run) (W : List (Input κ))
    (k : ℕ) : x.held ω (dealOf rid) W k = x.held ω' (dealOf rid) W k := by
  unfold Proc.held
  rw [streams_agree h x hx]
theorem heldIn_agree {ω ω' : Table p L} (h : BatchAgree rid ω ω') : heldIn π rid ω = heldIn π rid ω' := by
  funext b k
  exact congrArg (·.getD 0) (Option.map_congr fun y hy => held_agree h y (member_iff.1 hy).2.2.2.1 _ _)
theorem read_agree {ω ω' : Table p L} (h : BatchAgree rid ω ω') : read E π rid ρ V ω = read E π rid ρ V ω' := by
  unfold read
  rw [heldIn_agree h]

theorem held_heldIn (ω : Table p L) {s : State p L} (e : Extends s π) {b : Fin p.M} {y : Proc p p.κ} (hy : s.member rid b = some y)
    (hc : Counted y) {W : List (Input p.κ)} (hW : W <+: y.view) {k : ℕ} (hk : k < takesIn W) :
    y.held ω (dealOf rid) W k = heldIn π rid ω b k := by
  obtain ⟨y', hy', g, -⟩ := e.member hy
  rw [Proc.held_prefix ω y _ hW hk, ← held_view_stable ω g hc _ (hk.trans_le (takesIn_mono hW))]
  simp only [heldIn, hy', Option.map_some, Option.getD_some]

theorem Cell.bounds (hp : p.Ok) (h : Cell E π rid ρ V c1) : (prog E rid ρ).n ≤ bR E rid ρ V 0 ∧ (prog E rid ρ).nC ≤ bC E rid ρ V 0 ∧
    c1.random ≤ bR E rid ρ V 1 ∧ c1.cover ≤ bC E rid ρ V 1 := by
  unfold bR bC
  rw [h.cnt.1, h.cnt.2.1]
  exact ⟨(dealings_le hp.1 _).2, (dealings_le hp.1 _).2, (dealings_le hp.1 _).2, (dealings_le hp.1 _).2⟩

theorem read_tape (hp : p.Ok) (h : Cell E π rid ρ V c1) (ω : Table p L) (b : Fin p.M) {u : ℕ} (hu : u < (prog E rid ρ).n) :
    (read E π rid ρ V ω).1 b u = (heldIn π rid ω b 0).1 u := cut_lt _ (hu.trans_le (h.bounds hp).1)

/-- **What a helper of the batch sends**, at a state on the way to the cell, is what the program sends on the tapes that `read` reads. -/
theorem sends_read (hp : p.Ok) (h : Cell E π rid ρ V c1) (ω : Table p L) {s : State p L} (e : Extends s π) {b : Fin p.M}
    {y : Proc p p.κ} (hy : s.member rid b = some y) (hc : Counted y) :
    Hide.sends (y.signPlan E ω y.view) (fun k => (y.held ω (dealOf rid) y.view k).2) y.view =
      Hide.sends ((prog E rid ρ).at p.toGeometry b ((read E π rid ρ V ω).1 b) ((read E π rid ρ V ω).2.1 b))
        ((read E π rid ρ V ω).2.2 b) y.view := by
  obtain ⟨y', hy', g, -⟩ := e.member hy
  have hρ : y.pk.1 = ρ := by rw [← h.pk b y' hy', g.same.2.2.2]
  obtain ⟨b1, b2, b3, b4⟩ := h.bounds hp
  rw [member_sends hy hρ]
  have hd := at_dealings (signProg_natural p.κ rid.task.val (E ρ)) (g := p.toGeometry) b (y.held ω (dealOf rid) y.view 0).1
    (y.held ω (dealOf rid) y.view 1).1 V
  refine batch_sends p.toGeometry _ _ _ (g.view.trans (h.view b y' hy').1) c1 (fun cnt hcnt => ?_) (fun h1 => ?_) fun h2 => ?_
  · have := hd.trans h.deals
    unfold Hide.Program.at at this
    rw [this] at hcnt
    exact (Option.some.inj hcnt).symm
  · have e0 := held_heldIn (π := π) ω e hy hc List.prefix_rfl (k := 0) h1
    have t0 : ∀ u < (prog E rid ρ).n, (y.held ω (dealOf rid) y.view 0).1 u = (read E π rid ρ V ω).1 b u := fun u hu => by
      rw [read_tape hp h ω b hu, e0]
    exact ⟨(signProg_natural _ _ _).2 _ _ _ t0, signProg_counted _ _ _ _ _, t0,
      fun u hu => by rw [e0]; exact (cut_lt _ (hu.trans_le b2)).symm⟩
  · have e1 := held_heldIn (π := π) ω e hy hc List.prefix_rfl (k := 1) h2
    exact ⟨fun u hu => by rw [e1]; exact (cut_lt _ (hu.trans_le b3)).symm, fun u hu => by rw [e1]; exact (cut_lt _ (hu.trans_le b4)).symm⟩
end Held

/-! ## The batch is true -/

section True
variable (E : Rho → Mat) (π : State p L) (rid : Rid p) (ρ : Rho) (V : List (Input p.κ))
/-- The run of the batch in the clear on the table `ω`. -/
abbrev clearRun (ω : Table p L) : Circ p.κ (Fin p.κ → Fq) (Fin rid.task.val → Circuit.Out p.κ (Fin p.κ → Fq)) :=
  Circuit.groups LinearMap.id rid.task.val (E ρ) (clear E π rid ρ V ω)
/-- The batch is true on `ω`: the honest points of the program's random sharings fit degree `D₀`, and the view's rounds are the openings
of the run in the clear. -/
structure TrueAt (ω : Table p L) : Prop where
  deg : ∀ u, (tapePoly E π rid ρ V ω u).natDegree ≤ p.D₀
  view : ∃ W, V = .dealt :: .taken :: ((clearRun E π rid ρ V ω).opened.map .shown ++ .dealt :: .echoed :: W)

variable {E π rid ρ V} {c1 : Deal.Count}
theorem TrueAt.back (hp : p.Ok) {ω ω' : Table p L} {e : ℕ → Fin p.κ → Fq} (h : TrueAt E π rid ρ V ω')
    (ht : ∀ u, tapePoly E π rid ρ V ω' u = tapePoly E π rid ρ V ω u + Deal.lift p.C' (e u))
    (ho : (clearRun E π rid ρ V ω').opened = (clearRun E π rid ρ V ω).opened) : TrueAt E π rid ρ V ω := by
  refine ⟨fun u => ?_, by rw [← ho]; exact h.view⟩
  rw [eq_sub_of_add_eq (ht u).symm]
  exact (natDegree_sub_le _ _).trans (max_le (h.deg u) (Hide.lift_low hp.1 (card_C' hp) _).1)

/-- **On a table that reaches the cell with no luck the batch is true.** -/
theorem trueAt_of (hp : p.Ok) (h : Cell E π rid ρ V c1) {H : Bytes → Out} {sl : Key.Slots L} {ω : Table p L}
    (hr : Reached H E sl ω π) (hl : ¬ Lucky E sl ω π) {j : Fin p.M} {x : Proc p p.κ} (hx : π.member rid j = some x)
    (hj : j ∉ p.Ch) (hV : x.view = V) : TrueAt E π rid ρ V ω := by
  have hρ := h.pk j x hx
  obtain ⟨h0, h1, h2, h3, h4⟩ := member_iff.1 hx
  have hpass : (x.signAt E ω x.view).Passed := by
    have s1 := member_same (E := E) hx hρ ω x.view
    have s2 := h.passed
    rw [← hV] at s2
    revert s1 s2
    cases x.signAt E ω x.view <;> cases ((prog E rid ρ).skeleton p.toGeometry).run x.view <;> simp [Hide.Same, Plan.Passed]
  have bt := (allTrue_of hp Check.natural Circuit.natural Key.natural Check.sound hr hl).1 x (List.mem_of_getElem? h0) j _ h1 hj h2 hpass
  rw [h3, h4, hρ, hV] at bt
  obtain ⟨-, b2, b3, b4⟩ := bt
  have tp : ∀ u < (prog E rid ρ).n, tapePoly E π rid ρ V ω u = honestPoly fun a => (signTapes ω π rid a).1 u := fun u hu => by
    rw [tapePoly_lt ω hu]
    refine congrArg honestPoly (funext fun a => ?_)
    rw [read_tape hp h ω a hu]
    unfold heldIn signTapes
    generalize π.member rid a = z
    cases z <;> rfl
  have hc : clearRun E π rid ρ V ω = Circuit.groups LinearMap.id rid.task.val (E ρ)
      (toLanes p.κ ∘ fun i => honestPoly fun a => (signTapes ω π rid a).1 i) :=
    Circuit.reads _ _ _ _ _ _ fun u hu => by rw [clear_apply, tp u hu]; rfl
  refine ⟨fun u => ?_, ?_⟩
  · rcases lt_or_ge u (prog E rid ρ).n with hu | hu
    · rw [tp u hu]; exact b2 u hu
    · rw [tapePoly_ge ω hu]; simp
  obtain ⟨hcap, os, Lg, W, hVe, hos⟩ := batch_follow _ _ _ _ _ _ _ b4
  refine ⟨W, ?_⟩
  rw [hc, ← opened_of_true (fun a log => check p.toGeometry LinearMap.id (rid.task.val * Circuit.size p.κ)
    (toLanes p.κ ∘ fun i => honestPoly fun a => (signTapes ω π rid a).1 i)
    (toLanes p.κ ∘ fun i => honestPoly fun a => (signTapes ω π rid a).2 i) log (.pass a)) _ Lg _ [] os
    (by simpa using hos []) fun V₀ o hV₀ => ?_]
  · exact hVe
  obtain ⟨v, k, hv, rfl⟩ := b3 (.dealt :: .taken :: V₀) o
    (by rw [hVe]; simpa using hV₀.trans (List.prefix_append _ _)) fun hm => by
      have : Input.echoed ∈ os.map (Input.shown (κ := p.κ)) := hV₀.subset (by simpa using hm)
      simp at this
  have e := congrArg (fun c => c.run (.dealt :: .taken :: V₀)) (signOn_toLanes Check.natural Circuit.natural hp rid.task (E ρ)
    (fun i => honestPoly fun a => (signTapes ω π rid a).1 i) fun i => honestPoly fun a => (signTapes ω π rid a).2 i)
  simp only [Plan.run_map, hv, Plan.map] at e
  unfold signOn batch at e
  rw [if_neg (not_lt.2 hcap)] at e
  simp only [Plan.run_cons, Plan.after] at e
  rw [← e]
  simp only [Plan.ShowTrue, List.map_map]
  exact List.map_congr_left fun y _ => (Show.value_toLanes _ y).symm
end True
end GyreHelped.Engine.SignLift
