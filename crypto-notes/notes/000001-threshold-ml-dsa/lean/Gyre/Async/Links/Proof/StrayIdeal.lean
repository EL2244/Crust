import Gyre.Async.Links.Proof.Stray
import Gyre.Async.Links.Proof.Steps
import Gyre.Async.Quantum.Proof.Rule.Box
/-! # The wider win with ideal digests -/
open Gyre.Async.Approval Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Links
open Gyre.Async.Arith Gyre.Async.Base Classical
/-- A valid signature on a message that is not backed. -/
def unsigned {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (H : Bytes → Common.Out) (u : Public) (c : Ctx Fq (V L) ℕ)
    (σ : State ℕ (V L)) (f : Forgery) : Prop := ∃ y ∈ p.keysIn u c σ, Arith.verify (fun x => pure (H x)) y.1.rho y.1.A y.1.t f = pure true ∧
  Circuit.hints f.h ≤ 55 ∧ ¬ Backed p u c σ y.1 f.msg
/-- The wider win on a state. -/
def win {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (H : Bytes → Common.Out) (strong : Bool) (u : Public) (c : Ctx Fq (V L) ℕ)
    (σ : State ℕ (V L)) (f : Forgery) : Prop :=
  unsigned p H u c σ f ∨ (bif strong then Strong.Forged p u H c σ f else unsigned p H u c σ f) ∨ Astray p u c σ (p.keysIn u c)
namespace Wide
open Gyre.Async.Circuit Gyre.Async.Coupling Gyre.Async.Digests Gyre.Async.Rename Gyre.Async.Base.Cover Gyre.Async.Base.CoverRun Gyre.Async.Coupling.Cover
  Common.Coin Filter
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (H : Bytes → Common.Out) (strong : Bool) (u : Public)
variable {p H u} in
theorem stray_reads {c c' : Ctx Fq (V L) ℕ} {σ σ' : State ℕ (V L)} (hc : c'.circ = c.circ) (holds : ∀ o, σ'.Had (.holds o) ↔ σ.Had (.holds o))
    (e : Strong.reads c' σ' = Strong.reads c σ) : Stray p u σ' (p.keysIn u c') ↔ Stray p u σ (p.keysIn u c) := by
  have mem (c : Ctx Fq (V L) ℕ) (σ g k) : k ∈ (p.keysIn u c (along g σ)).map (·.1) ↔ ∃ e ∈ Strong.reads c σ, e.2.1 = .pub ∧ e.1.origin = g ∧
      k = u.key (p.omegaOf (valsAt e.2.2.1 .rho)) fun i =>
        (p.scalars ((c.circ.tee (valsAt e.2.2.1 .rho)).map fun φ => φ.ev fun k => e.2.2.2.2.2 (.key k))).getD i 0 := by
    rw [mem_along]
    constructor
    · rintro ⟨s, pub, hu, ho, rfl⟩
      exact ⟨_, List.mem_map_of_mem hu, rfl, ho, rfl⟩
    · rintro ⟨_, he, h, ho, rfl⟩
      obtain ⟨⟨s, st, pub⟩, hu, rfl⟩ := List.mem_map.1 he
      obtain rfl : st = .pub := h
      exact ⟨s, pub, hu, ho, rfl⟩
  exact stray_congr holds fun g k => by rw [mem, mem, e, hc]
attribute [local irreducible] finish gives Setup.ready Setup.keyAt in
variable {p H u} in
/-- On a reachable state, no attempt gave a signature on a message that is not backed. -/
theorem forged_of {c : Ctx Fq (V L) ℕ} {σ f} (hG : c.Good) (hR : c.Reachable .none σ) (w : unsigned p H u c σ f) : Strong.Forged p u H c σ f := by
  obtain ⟨y, hy, h1, h2, h3⟩ := w
  refine ⟨y, hy, ?_, fun ⟨s, r, pub, rd, hu, hk, _, hg⟩ => h3 ?_⟩
  · obtain ⟨b, e1, e2⟩ : ∃ b, (Arith.verify (fun x => pure (H x)) y.1.rho y.1.A y.1.t f : Coin.P Bool) = pure b ∧
        distH H (Circuit.verify y.1.rho y.1.A y.1.t f) = PMF.pure (b && decide (hints f.h ≤ 55)) := ⟨_, rfl, rfl⟩
    obtain rfl : b = true := Coin.Prog.ret.inj (e1.symm.trans h1)
    rw [PrH_eq, probH, e2]
    simp [h2]
  · obtain ⟨run, x, hx, hm⟩ := Coupling.mem_used.1 hu
    obtain ⟨ne, all⟩ := (Top.afterHold _ hG σ hR x hx _ _ _ _ hm).2.2.2.1 rfl
    have e := ((Gyre.Async.Strong.gives_iff (fun _ => 0) 0 _ _ _ _ _ _ _ _).1 hg).2
    have last : pub.msg = some (pub.msgs.getLast ne) := List.getLast?_eq_some_getLast ne
    refine backed_of_held hR hx (all (pub.msgs.length - 1) _ (by rw [← List.getLast?_eq_getElem?]; exact last)) ⟨by rw [hk], by rw [hk], ?_⟩
    rw [last] at e
    exact (congrArg (·.msg) e).symm
def ending (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) (f : Forgery) : Coin.P Bool := pure (decide (win p H strong u c σ f))
theorem ending_loc {T : Type} {l : Filter T} {t₀ : T} {τ : T → Place (V L) → V L} {υ : T → MulCall (V L) → V L}
    {π : T → PadName L → V L} (hτ : ∀ x, Loc l t₀ fun t => τ t x) (hυ : ∀ x, Loc l t₀ fun t => υ t x)
    (hπ : ∀ x, Loc l t₀ fun t => π t x) (σ f) : Loc l t₀ fun t => ending p H strong u (p.game u H (τ t) (υ t) (π t)) σ f := by
  filter_upwards [keysIn_loc p u (H := fun _ => H) hτ hυ hπ (fun _ => rfl) σ, Strong.reads_loc p u H hτ hυ hπ σ] with t e1 e2
  have b (k m) : Backed p u (p.game u H (τ t) (υ t) (π t)) σ k m ↔ Backed p u (p.game u H (τ t₀) (υ t₀) (π t₀)) σ k m :=
    backed_map (G := id) (g := fun _ => id) (List.map_id _).symm (fun _ => ⟨rfl, (List.map_id _).symm⟩) (fun _ _ => by simp) rfl
  have s := astray_same (c' := p.game u H (τ t) (υ t) (π t)) (c := p.game u H (τ t₀) (υ t₀) (π t₀)) rfl
    (stray_reads (p := p) (u := u) (c' := p.game u H (τ t) (υ t) (π t)) (c := p.game u H (τ t₀) (υ t₀) (π t₀)) rfl (fun _ => .rfl) e2)
  refine congrArg pure (decide_eq_decide.2 ?_)
  cases strong <;> simp only [win, unsigned, cond_false, cond_true, Strong.forged_on, e1, e2, b, s]
variable {p strong} in
theorem run_from {t : Tabs L} (h : Fits p t) (a : Coin.Prog (Call₂ (V L)) Call₂.Reply Forgery) :
    ∀ σ, (first p t).Reachable .none σ →
    (a.serve (fun x σ => pure (serveS p t x σ)) σ).bind (fun r => ending p t.H strong t.u (first p t) r.2 r.1) =
      (((a.serve (Digests.relay p) (held p t σ)).bind fun r => .ret r.1).serve (fun x σ => pure (serveO p t x σ))
        ((mv p t).state σ)).bind fun r => ending p t.H strong t.u (second p t) r.2 r.1 := by
  induction a with
  | ret f =>
    intro σ hr
    have s := astray_map (G := (mv p t).proc) (c' := second p t) (c := first p t) rfl (fun _ => ⟨rfl, rfl⟩) (quiet_move _) rfl
      (stray_reads (p := p) (u := t.u) (c' := second p t) (c := first p t) rfl
        (holds_map (G := (mv p t).proc) rfl (fun _ => ⟨rfl, rfl⟩) (quiet_move _)) (Strong.reads_key h.blind hr))
    have b (k m) : Backed p t.u (second p t) ((mv p t).state σ) k m ↔ Backed p t.u (first p t) σ k m :=
      backed_map (G := (mv p t).proc) rfl (fun _ => ⟨rfl, rfl⟩) (quiet_move _) rfl
    refine congrArg pure (decide_eq_decide.2 ?_)
    cases strong <;> simp only [win, unsigned, cond_false, cond_true, Strong.forged_on, keysIn_key h.blind hr, Strong.reads_key h.blind hr, s, b]
  | coin n k ih => exact fun σ hr => congrArg (Prog.coin n) (funext fun i => ih i σ hr)
  | ask x k ih =>
    intro σ hr
    obtain ⟨h1, h2⟩ := one_call h hr x
    rw [Coin.Prog.serve, Coin.Prog.serve, bind_then (Digests.relay p x _), serve_then _ (Digests.relay p x _), h2]
    exact ih _ _ h1
variable {p strong} in
theorem run_key {t : Tabs L} (h : Fits p t) (a : Coin.Prog (Call₂ (V L)) Call₂.Reply Forgery) :
    (do let (f, σ) ← a.serve (fun x σ => pure (serveS p t x σ)) .init
        ending p t.H strong t.u (first p t) σ f : Coin.P Bool) =
      (do let (f, σ) ← (Prod.fst <$> a.serve (Digests.relay p) []).serve (fun x σ => pure (serveO p t x σ)) .init
          ending p t.H strong t.u (second p t) σ f) := run_from h a .init .refl
variable [Fintype L] (Ex : Game.Rho → Arith.Mat) (𝒜 : Adv L)
/-- The game with ideal digests, and the game with offsets, under the wider win. -/
def digested (S : Game.Inputs L) : Coin.P Bool := do
  let u : Public := (← Coin.unif Com, ← Coin.unif (Omega → Game.Rho), Ex)
  let τ := Digests.plain (inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L))))
  let υ := inField (·.s) (table S.1.2.1 (← Coin.unif (S.1.2.1 → V L)))
  let ς := bytes S.1.2.2 (← Coin.unif (S.1.2.2 → Fin (2 ^ 256))); let π := table S.2 (← Coin.unif (S.2 → V L))
  let c := p.game u H τ υ π
  let (f, σ) ← (𝒜 u).serve (fun x σ => pure (reply p H τ υ ς (c.step .none) x σ)) .init
  ending p H strong u c σ f
def offset (S : Game.Inputs L) : Coin.P Bool := p.run H Ex S 𝒜 (ending p H strong)
theorem gap_closed (hp : p.Ok) (hB : Digests.Blind p) {S : Game.Inputs L} (hS : Closed S.1.1 S.1.2.1) :
    Coin.Pr (digested p H strong Ex 𝒜 S) ≤ Coin.Pr (offset p H strong Ex (wrap p 𝒜) S) + unbound := by
  let draw (Q : (Place (V L) → V L) → (MulCall (V L) → V L) → (SaltName (V L) → ℕ) → (PadName L → V L) → Coin.P Bool) : Coin.P Bool := do
    let a ← Coin.unif (S.1.1 → V L); let b ← Coin.unif (S.1.2.1 → V L); let c ← Coin.unif (S.1.2.2 → Fin (2 ^ 256))
    let d ← Coin.unif (S.2 → V L)
    Q (inField sidOf (table S.1.1 a)) (inField (·.s) (table S.1.2.1 b)) (bytes S.1.2.2 c) (table S.2 d)
  let f (u : Public) := draw fun τ υ ς π => do
    let (f, σ) ← (𝒜 u).serve (fun x σ => pure (serveS p ⟨u, H, τ, υ, ς, π⟩ x σ)) .init
    ending p H strong u (first p ⟨u, H, τ, υ, ς, π⟩) σ f
  let g (u : Public) := draw fun τ υ ς π => do
    let (f, σ) ← (wrap p 𝒜 u).serve (fun x σ => pure (p.reply H τ υ ς ((p.game u H τ υ π).step .none) x σ)) .init
    ending p H strong u (p.game u H τ υ π) σ f
  have h (u : Public) (hu : ¬ Clash u.1) : Eqv (f u) (g u) := by
    refine Eqv.symm ((Eqv.unif_bijective (turn_bij p hS) _).trans (Eqv.bind_right fun a _ => ?_))
    refine (Eqv.unif_bijective (turnMul_bij p (inField sidOf (table S.1.1 a)) hS) _).trans (Eqv.of_eq ?_)
    refine congrArg _ (funext fun b => congrArg _ (funext fun c => congrArg _ (funext fun d => ?_)))
    rw [table_turn p hS, table_turnMul p _ hS, field_retable p _ (lies_inField _ _), field_reMul]
    exact (run_key (fits_of p hp hB ⟨u, _, _, _, _, _⟩ hu (lies_inField _ _) (lies_inField _ _)) (𝒜 u)).symm
  let f' (B : Com) : Coin.P Bool := Coin.unif (Omega → Game.Rho) >>= fun y => f (B, y, Ex)
  let g' (B : Com) : Coin.P Bool := Coin.unif (Omega → Game.Rho) >>= fun y => g (B, y, Ex)
  have h' (B : Com) (hu : ¬ Clash B) : Eqv (f' B) (g' B) := Eqv.bind_right fun y _ => h (B, y, Ex) hu
  exact le_add_unbound h'
theorem digested_stab : Stab atTop fun S => digested p H strong Ex 𝒜 S := by
  unfold digested
  refine (Stab.const _).bind fun B => (Stab.const _).bind fun g => ?_
  simp only [unif_U]
  let u : Public := (B, g, Ex)
  let Q τ υ (ς : SaltName (V L) → Fin (2 ^ 256)) π : Coin.P Bool :=
    (𝒜 u).serve (fun x σ => pure (reply p H (Digests.plain (inField sidOf τ)) (inField (·.s) υ) (fun x => (ς x).val)
      ((p.game u H (Digests.plain (inField sidOf τ)) (inField (·.s) υ) π).step .none) x σ)) .init >>=
      fun r => ending p H strong u (p.game u H (Digests.plain (inField sidOf τ)) (inField (·.s) υ) π) r.2 r.1
  obtain ⟨S₁, S₂, S₃, S₄, S₅, hQ⟩ := uniform₅ (Q := fun τ υ ς π (_ : Unit → Unit) => Q τ υ ς π)
    fun T m t₀ a b c d e h₁ h₂ h₃ h₄ h₅ => bind_loc' (pure_serve_loc (fun x σ => encrypted_reads p H u x σ T m t₀ _ _
      (fun t x => (c t x).val) d e (plain_loc (field_loc _ h₁)) (field_loc _ h₂) (fun x => (h₃ x).comp Fin.val) h₄ h₅) _ _) fun r =>
      ending_loc p H strong u (plain_loc (field_loc _ h₁)) (field_loc _ h₂) h₄ r.2 r.1
  exact Fallback.Cover.drawn₄ (Coupling.Cover.grows (L := L)).h Coupling.Cover.grows.m Coupling.Cover.grows.r Coupling.Cover.grows.p (Q := Q) S₁ S₂ S₃ S₄
    fun a a' b b' c c' d d' e₁ e₂ e₃ e₄ => hQ _ _ _ _ _ _ _ _ id id e₁ e₂ e₃ e₄ fun _ _ => rfl
theorem offset_stab : Stab atTop fun S => offset p H strong Ex 𝒜 S := by
  unfold offset Setup.run
  refine (Stab.const _).bind fun B => (Stab.const _).bind fun g => ?_
  simp only [unif_U]
  let u : Public := (B, g, Ex)
  let Q τ υ (ς : SaltName (V L) → Fin (2 ^ 256)) π : Coin.P Bool :=
    (𝒜 u).serve (fun x σ => pure (p.reply H (inField sidOf τ) (inField (·.s) υ) (fun x => (ς x).val)
      ((p.game u H (inField sidOf τ) (inField (·.s) υ) π).step .none) x σ)) .init >>=
      fun r => ending p H strong u (p.game u H (inField sidOf τ) (inField (·.s) υ) π) r.2 r.1
  obtain ⟨S₁, S₂, S₃, S₄, S₅, hQ⟩ := uniform₅ (Q := fun τ υ ς π (_ : Unit → Unit) => Q τ υ ς π)
    fun T m t₀ a b c d e h₁ h₂ h₃ h₄ h₅ => bind_loc' (pure_serve_loc (fun x σ => reply_loc p u (H := fun _ => H)
      (field_loc _ h₁) (field_loc _ h₂) (fun x => (h₃ x).comp Fin.val) h₄ (fun _ => rfl) x σ) _ _) fun r =>
      ending_loc p H strong u (field_loc _ h₁) (field_loc _ h₂) h₄ r.2 r.1
  exact Fallback.Cover.drawn₄ (Coupling.Cover.grows (L := L)).h Coupling.Cover.grows.m Coupling.Cover.grows.r Coupling.Cover.grows.p (Q := Q) S₁ S₂ S₃ S₄
    fun a a' b b' c c' d d' e₁ e₂ e₃ e₄ => hQ _ _ _ _ _ _ _ _ id id e₁ e₂ e₃ e₄ fun _ _ => rfl
theorem carried (hp : p.Ok) (hB : Digests.Blind p) :
    ∀ᶠ S in atTop, Coin.Pr (digested p H strong Ex 𝒜 S) ≤ Coin.Pr (offset p H strong Ex (wrap p 𝒜) S) + unbound := by
  obtain ⟨x, hx⟩ := (digested_stab p H strong Ex 𝒜).pr
  obtain ⟨y, hy⟩ := (offset_stab p H strong Ex (wrap p 𝒜)).pr
  have _ : IsDirectedOrder (Game.Inputs L) := ⟨fun a b => ⟨((a.1.1 ∪ b.1.1, a.1.2.1 ∪ b.1.2.1, a.1.2.2 ∪ b.1.2.2),
    a.2 ∪ b.2), ⟨⟨Finset.subset_union_left, Finset.subset_union_left, Finset.subset_union_left⟩,
      Finset.subset_union_left⟩, ⟨⟨Finset.subset_union_right, Finset.subset_union_right,
      Finset.subset_union_right⟩, Finset.subset_union_right⟩⟩⟩
  have often : ∃ᶠ S in atTop, Coin.Pr (digested p H strong Ex 𝒜 S) ≤ Coin.Pr (offset p H strong Ex (wrap p 𝒜) S) + unbound :=
    frequently_atTop.2 fun S => let ⟨S', M', h1, h2, hc⟩ := exists_closed S.1.1 S.1.2.1
      ⟨((S', M', S.1.2.2), S.2), ⟨⟨h1, h2, le_rfl⟩, le_rfl⟩, gap_closed p H strong Ex 𝒜 hp hB hc⟩
  obtain ⟨S, hS, e1, e2⟩ := (often.and_eventually (hx.and hy)).exists
  simp only at e1 e2
  rw [e1, e2] at hS
  filter_upwards [hx, hy] with S e1 e2
  rwa [e1, e2]
omit [Fintype L] in
theorem widen {I : Idx L} {E : Coupling.Env L} (hE : E.Fit) {σ' : Type} {G} {s' : σ'} {X X' Y} (h : Rule.Side (I := I) E G s' X Y)
    (hX : ∀ ω f σ, (E.c ω).Reachable .none σ → ¬ Astray E.p E.u (E.c ω) σ (E.p.keysIn E.u (E.c ω)) → X' ω f σ → X ω f σ) : Rule.Side E G s' X' Y :=
  ⟨h.trade, h.still, fun a n ω ω' Δ f hp hF hL e k => h.carry a n ω ω' Δ f hp hF hL e
    (hX _ _ _ (inside hE n).reach (not_astray (Env.good hE).1 (inside hE n).reach
      (not_stray rfl (Env.good hE).1 (Env.good hE).2 (inside hE n).reach hF.luck)) k)⟩
variable {p H Ex 𝒜} {q b : ℕ} {x e : ℝ → ℝ}
theorem engine_open (hp : p.Ok) (h𝒜 : Bounded 𝒜 q b) (hR : ∀ u, Rule.Rules (𝒜 u) x e) : ∀ᶠ S in Filter.atTop,
    Common.Near (Coin.Pr (offset p H false Ex 𝒜 S) - unbound - Rule.luck p b x e)
      (PrH H (do let B ← Coin.unif Com; Game.world (fun _ => some (opened B)) Ex (p.sim H S 𝒜) forged B))
      (x (1 / 2 ^ 256)) (e (1 / 2 ^ 256)) := by
  have pos := hR (0, 0, Ex) (1 / 2 ^ 256) (by positivity)
  refine Rule.over_near p H Ex 𝒜 hp _ (fun S => p.sim H S 𝒜) forged (Rule.luck_nonneg ..) pos.1 pos.2.1 fun E e0 hE => ?_
  subst e0
  obtain ⟨I₀, hI⟩ := Rule.staged_holds E H (𝒜 E.u) b x e hE (h𝒜 E.u).2 (hR E.u)
  obtain ⟨T₀, K₀, C₀, hs⟩ := prob_sim H E 𝒜 (test := forged) (.inl rfl)
  filter_upwards [Filter.eventually_ge_atTop I₀.inputs] with S hS
  let I : Idx L := ⟨S.1.1, ∅, S.1.2.1, S.1.2.2, S.2, I₀.T ∪ T₀, I₀.K ∪ K₀, I₀.C ∪ C₀, H⟩
  have e1 := prob_runRest (E := E) (a := 𝒜 E.u) I (ending E.p H false)
    (fun ω f σ => win E.p ω.H false E.u (E.c ω) σ f) fun ω f σ T => prob_decide _ T
  have e2 := hs I rfl Finset.subset_union_right Finset.subset_union_right Finset.subset_union_right
  have key := hI I rfl hS.1.1 hS.1.2.1 hS.1.2.2 hS.2 Finset.subset_union_left Finset.subset_union_left
    Finset.subset_union_left _ _ _ (fun ω f σ => win E.p ω.H false E.u (E.c ω) σ f) _ (widen hE (Rule.side_sim hE (.inl rfl)) fun ω f σ r n w => by
      obtain ⟨y, hy, h1, h2, h3⟩ : unsigned E.p ω.H E.u (E.c ω) σ f := w.elim id (·.resolve_right n)
      obtain ⟨v, hv, all⟩ := forged_pure ω.H (E.p.keysIn E.u (E.c ω) σ) f
      rw [Passes, hv, all y hy h1 h2 fun hm => h3 (backed_of_given r hy hm)])
  exact (congrArg₂ (fun l r : ℝ≥0∞ => Common.Near (l.toReal - _) r.toReal _ _) e1 e2).mpr key
theorem engine_mark (hp : p.Ok) (h𝒜 : Bounded 𝒜 q b) (hR : ∀ u, Rule.Rules (𝒜 u) x e) : ∀ᶠ S in Filter.atTop,
    Common.Near (Coin.Pr (offset p H true Ex 𝒜 S) - unbound - Rule.luck p b x e) (PrH H (do
      let B ← Coin.unif Com; Game.world (fun _ => some (opened B)) Ex (Gyre.Async.Strong.marker p H S 𝒜) Gyre.Async.Strong.marked B))
      (x (1 / 2 ^ 256)) (e (1 / 2 ^ 256)) := by
  have pos := hR (0, 0, Ex) (1 / 2 ^ 256) (by positivity)
  refine Rule.over_near p H Ex 𝒜 hp _ (fun S => Gyre.Async.Strong.marker p H S 𝒜) _ (Rule.luck_nonneg ..) pos.1 pos.2.1 fun E e0 hE => ?_
  subst e0
  obtain ⟨I₀, hI⟩ := Rule.staged_holds E H (𝒜 E.u) b x e hE (h𝒜 E.u).2 (hR E.u)
  obtain ⟨T₀, K₀, C₀, hs⟩ := Coupling.Strong.prob_mark H E 𝒜
  filter_upwards [Filter.eventually_ge_atTop I₀.inputs] with S hS
  let I : Idx L := ⟨S.1.1, ∅, S.1.2.1, S.1.2.2, S.2, I₀.T ∪ T₀, I₀.K ∪ K₀, I₀.C ∪ C₀, H⟩
  have e1 := prob_runRest (E := E) (a := 𝒜 E.u) I (ending E.p H true)
    (fun ω f σ => win E.p ω.H true E.u (E.c ω) σ f) fun ω f σ T => prob_decide _ T
  have e2 := hs I rfl Finset.subset_union_right Finset.subset_union_right Finset.subset_union_right
  have key := hI I rfl hS.1.1 hS.1.2.1 hS.1.2.2 hS.2 Finset.subset_union_left Finset.subset_union_left
    Finset.subset_union_left _ _ _ (fun ω f σ => win E.p ω.H true E.u (E.c ω) σ f) _
    (widen hE (Rule.side_mark hE) fun ω f σ r n w => w.elim (forged_of (Env.good hE).1 r) (·.resolve_right n))
  exact (congrArg₂ (fun l r : ℝ≥0∞ => Common.Near (l.toReal - _) r.toReal _ _) e1 e2).mpr key
attribute [local irreducible] Coin.unif Arith.box prepare Setup.sim Gyre.Async.Strong.marker routed Game.world Ordinary.terms Gyre.Async.Strong.terms
/-- The bound under the rules on calls holds for the wider win. -/
theorem close {passes : ℕ} (hp : p.Ok) (hB : Digests.Blind p) (hb : Bounded 𝒜 q b) (hL : 6 ≤ passes) (hR : Rule.Resists 𝒜 x e) :
    let ℬ := wrap p 𝒜
    ∀ᶠ S in atTop, Rule.Close p b x e (Coin.Pr (digested p H false Ex 𝒜 S))
        (Rule.commitments p H Ex S ℬ forged + Ordinary.terms p H Ex (p.sim H S ℬ) passes) ∧
      Rule.Close p b x e (Coin.Pr (digested p H true Ex 𝒜 S)) (Rule.Box.marks p H Ex S ℬ + Gyre.Async.Strong.terms p H Ex (p.sim H S ℬ) passes) := by
  have hw := (Digests.carries p 𝒜 hp hB).1 q b hb
  filter_upwards [engine_open (H := H) (Ex := Ex) hp hw (Rule.rules_wrap p hR), engine_mark (H := H) (Ex := Ex) hp hw (Rule.rules_wrap p hR),
    carried p H false Ex 𝒜 hp hB, carried p H true Ex 𝒜 hp hB] with S e1 e2 c1 c2
  have k1 := Rule.forged_le p H Ex S _ hw hL
  have k2 := Rule.ideal_le H Ex _ _ p.NC (Gyre.Async.Strong.marker_commits H p S (wrap p 𝒜)) (Gyre.Async.Strong.marked_terms (Ex := Ex) hw hL S)
  exact ⟨⟨ENNReal.toReal_nonneg.trans k1, Rule.near_mono (by linarith) k1 e1⟩, ENNReal.toReal_nonneg.trans k2, Rule.near_mono (by linarith) k2 e2⟩
theorem chance_broken (p : Game.Setup L) (H Ex strong S) (c : Claim.Adversary L) :
    chance _ (broken p H Ex strong) S c = Coin.Pr (digested p H strong Ex (Claim.seeded c) S) := by
  rw [chance_eq]
  refine congrArg ENNReal.toReal (.symm ?_)
  iterate 6 refine law_draw fun _ => ?_
  refine .trans ?_ (mean_pure ..).symm
  refine law_seeded ⟨_, _, _, _, _⟩ _ (fun ⟨f, σ⟩ => ⟨_, rfl, decide_eq_true_iff.trans ?_⟩) _ _
  cases strong <;> rfl
theorem close_broken {passes : ℕ} {c : Claim.Adversary L} (hp : p.Ok) (hB : Digests.Blind p) (hb : Bounded (Claim.seeded c) q b) (hL : 6 ≤ passes)
    (hR : Rule.Resists (Claim.seeded c) x e) (strong) : ∀ᶠ S in atTop,
    Rule.Close p b x e (chance _ (broken p H Ex strong) S c) (solvers p H Ex S c passes strong) := by
  filter_upwards [close (H := H) (Ex := Ex) hp hB hb hL hR] with S h
  rw [chance_broken]
  cases strong
  exacts [h.1.mono le_rfl (add_comm ..).le, h.2.mono le_rfl (add_comm ..).le]
end Wide
end Gyre.Async.Links
