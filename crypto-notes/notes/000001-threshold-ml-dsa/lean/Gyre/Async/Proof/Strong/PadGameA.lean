import Gyre.Async.Proof.Digests.Tab
import Gyre.Async.Proof.Digests.TabStab
import Gyre.Async.Proof.Signing.ActsDeal
import Gyre.Async.Statement.Game.Strong
import Gyre.Async.Witness.Keys.SignVal
open Gyre.Async.Circuit Gyre.Async.Coupling Gyre.Async.Digests Gyre.Async.Fallback Gyre.Async.Game Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Strong
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Rename Gyre.Async.Base.Cover Gyre.Async.Base.CoverRun Gyre.Async.Coupling.Cover Gyre.Async.Digests Classical Filter
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out)

abbrev Read (L : Type) := Sd L × Step × List (Step × List (V L)) × Option ℕ × Shape × (Wire → V L)
def reads (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) : List (Read L) := (used σ).map fun z =>
  (z.1, z.2.1, z.2.2.vals, z.2.2.msg, c.shapeOn .none z.1 z.2.2, c.wires .none z.1 z.2.2 (c.truePt z.1 0))
def Lists (k : Key) (f : Forgery) (msg : Option ℕ) (x : Wire → V L) (rd : Ready Sv) : Prop :=
  let φ : Sv → Fq := Sc.ev fun w i => p.sc (x w i)
  let n := msg.getD 0
  PrH H ((fun l => decide (f ∈ l)) <$> gives k.A k.t rd.d (p.enc n) (p.mu H k n)
    (finish k.A k.t (φ ∘ keyS1) (rd.map φ) (p.mu H k n))) = 1
def ForgedOn (z : List (Key × List Bytes) × List (Read L)) (f : Forgery) : Prop :=
  ∃ y ∈ z.1, PrH H (Circuit.verify y.1.rho y.1.A y.1.t f) = 1 ∧ ¬ ∃ e ∈ z.2, ∃ r rd, e.2.1 = .w r ∧
    p.keyAt u e.1 = y.1 ∧ p.ready H y.1 e.1 e.2.2.2.2.1 e.2.2.1 r = some rd ∧ Lists p H y.1 f e.2.2.2.1 e.2.2.2.2.2 rd
attribute [local irreducible] PrH Setup.ready Setup.keyAt Ctx.wires Ctx.shapeOn Ctx.truePt used in
theorem forged_on (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) (f : Forgery) :
    Forged p u H c σ f ↔ ForgedOn p u H (p.keysIn u c σ, reads c σ) f := by
  refine exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ => not_congr ⟨?_, ?_⟩
  · rintro ⟨s, r, pub, rd, h1, h2, h3, h4⟩
    exact ⟨_, List.mem_map_of_mem h1, r, rd, rfl, h2, h3, h4⟩
  · rintro ⟨e, he, r, rd, h1, h2, h3, h4⟩
    obtain ⟨⟨s, st, pub⟩, hz, rfl⟩ := List.mem_map.1 he
    obtain rfl : st = .w r := h1
    exact ⟨s, r, pub, rd, hz, h2, h3, h4⟩

variable {p} in
theorem reads_key {t : Tabs L} {σ : State ℕ (V L)} (hB : Digests.Blind p) (hr : (first p t).Reachable .none σ) :
    reads (second p t) ((mv p t).state σ) = reads (first p t) σ := by
  have R := rel (t := t) hB
  have hu : used ((mv p t).state σ) = (used σ).map fun z => (z.1, z.2.1, (mv p t).pub z.2.2) := by
    simp only [used, Mv.state, List.flatMap_map, List.map_flatMap, Mv.proc, List.filterMap_map, List.map_filterMap]
    congr 1
    funext x
    congr 1
    funext y
    cases y <;> rfl
  unfold reads
  rw [hu, List.map_map]
  refine List.map_congr_left fun z hz => ?_
  obtain ⟨s, st, pub⟩ := z
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hz
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hy
  have hs : (mv p t).ok s ∧ s.f + 1 ≤ s.m := by
    split at e
    · cases e
      exact View.ok_of_used R hr hx hy
    · cases e
  simp only [Function.comp_apply, shapeOn_move R, wires_key R s pub (truePt_key R hs.1 hs.2 0)]
  rfl

theorem reads_loc {T : Type} {l : Filter T} {t₀ : T} {τ : T → Place (V L) → V L} {υ : T → MulCall (V L) → V L}
    {π : T → PadName L → V L} (hτ : ∀ x, Loc l t₀ fun t => τ t x) (hυ : ∀ x, Loc l t₀ fun t => υ t x)
    (hπ : ∀ x, Loc l t₀ fun t => π t x) (σ) : Loc l t₀ fun t => reads (p.game u H (τ t) (υ t) (π t)) σ := by
  have h := game_reads p u (H := fun _ => H) hτ hυ hπ fun _ => rfl
  have hw s pub : Loc l t₀ fun t => (p.game u H (τ t) (υ t) (π t)).wires .none s pub
      ((p.game u H (τ t) (υ t) (π t)).truePt s 0) := by
    have := Cover.wires_loc' (calm p u (p.circuit u 0)) (fun t => p.game u H (τ t) (υ t) (π t)) s pub
      (pt := fun t => (Cover.orc (calm p u (p.circuit u 0)) (p.game u H (τ t) (υ t) (π t))).truePt s 0)
      fun i G v => h.truePt (c := calm p u (p.circuit u 0)) (s := s) 0 i G v
    simpa only [← game_orc] using this
  filter_upwards [Loc.list (L := used σ) fun y _ => hw y.1 y.2.2] with t e
  refine List.map_congr_left fun z hz => ?_
  rw [e _ hz]
  rfl

def ending (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) (f : Forgery) : Coin.P Bool := pure (decide (Forged p u H c σ f))
theorem ending_eq (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) (f : Forgery) :
    ending p u H c σ f = pure (decide (ForgedOn p u H (p.keysIn u c σ, reads c σ) f)) := by
  simp only [ending, forged_on]
theorem ending_loc {T : Type} {l : Filter T} {t₀ : T} {τ : T → Place (V L) → V L} {υ : T → MulCall (V L) → V L}
    {π : T → PadName L → V L} (hτ : ∀ x, Loc l t₀ fun t => τ t x) (hυ : ∀ x, Loc l t₀ fun t => υ t x)
    (hπ : ∀ x, Loc l t₀ fun t => π t x) (σ f) : Loc l t₀ fun t => ending p u H (p.game u H (τ t) (υ t) (π t)) σ f := by
  filter_upwards [keysIn_loc p u (H := fun _ => H) hτ hυ hπ (fun _ => rfl) σ, reads_loc p u H hτ hυ hπ σ] with t e1 e2
  rw [ending_eq, ending_eq, e1, e2]

variable {p} in
theorem run_from {t : Tabs L} (h : Fits p t) (a : Coin.Prog (Call₂ (V L)) Call₂.Reply Forgery) :
    ∀ σ, (first p t).Reachable .none σ →
    (a.serve (fun x σ => pure (serveS p t x σ)) σ).bind (fun r => ending p t.u t.H (first p t) r.2 r.1) =
      (((a.serve (relay p) (held p t σ)).bind fun r => .ret r.1).serve (fun x σ => pure (serveO p t x σ))
        ((mv p t).state σ)).bind fun r => ending p t.u t.H (second p t) r.2 r.1 := by
  induction a with
  | ret f =>
    intro σ hr
    show ending p t.u t.H (first p t) σ f = ending p t.u t.H (second p t) ((mv p t).state σ) f
    rw [ending_eq, ending_eq, keysIn_key h.blind hr, reads_key h.blind hr]
  | coin n k ih => exact fun σ hr => congrArg (Prog.coin n) (funext fun i => ih i σ hr)
  | ask x k ih =>
    intro σ hr
    obtain ⟨h1, h2⟩ := one_call h hr x
    rw [Coin.Prog.serve, Coin.Prog.serve, bind_then (relay p x _), serve_then _ (relay p x _), h2]
    exact ih _ _ h1
variable {p} in
theorem run_key {t : Tabs L} (h : Fits p t) (a : Coin.Prog (Call₂ (V L)) Call₂.Reply Forgery) :
    (do let (f, σ) ← a.serve (fun x σ => pure (serveS p t x σ)) .init
        ending p t.u t.H (first p t) σ f : Coin.P Bool) =
      (do let (f, σ) ← (Prod.fst <$> a.serve (relay p) []).serve (fun x σ => pure (serveO p t x σ)) .init
          ending p t.u t.H (second p t) σ f) := run_from h a .init .refl

variable [Fintype L] (Ex : Game.Rho → Arith.Mat) (𝒜 : Adv L)
def undigested (S : Game.Inputs L) : Coin.P Bool := p.run H Ex S 𝒜 fun u c σ f => ending p u H c σ f
theorem gap_closed (hp : p.Ok) (hB : Digests.Blind p) {S : Game.Inputs L} (hS : Closed S.1.1 S.1.2.1) :
    Coin.Pr (real p H Ex S 𝒜) ≤ Coin.Pr (undigested p H Ex (wrap p 𝒜) S) + unbound := by
  let draw (Q : (Place (V L) → V L) → (MulCall (V L) → V L) → (SaltName (V L) → ℕ) → (PadName L → V L) → Coin.P Bool) : Coin.P Bool := do
    let a ← Coin.unif (S.1.1 → V L); let b ← Coin.unif (S.1.2.1 → V L); let c ← Coin.unif (S.1.2.2 → Fin (2 ^ 256))
    let d ← Coin.unif (S.2 → V L)
    Q (inField sidOf (table S.1.1 a)) (inField (·.s) (table S.1.2.1 b)) (bytes S.1.2.2 c) (table S.2 d)
  let f (u : Public) := draw fun τ υ ς π => do
    let (f, σ) ← (𝒜 u).serve (fun x σ => pure (serveS p ⟨u, H, τ, υ, ς, π⟩ x σ)) .init
    ending p u H (first p ⟨u, H, τ, υ, ς, π⟩) σ f
  let g (u : Public) := draw fun τ υ ς π => do
    let (f, σ) ← (wrap p 𝒜 u).serve (fun x σ => pure (p.reply H τ υ ς ((p.game u H τ υ π).step .none) x σ)) .init
    ending p u H (p.game u H τ υ π) σ f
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
theorem gap_often (hp : p.Ok) (hB : Digests.Blind p) :
    ∃ᶠ S in atTop, Coin.Pr (real p H Ex S 𝒜) ≤ Coin.Pr (undigested p H Ex (wrap p 𝒜) S) + unbound := by
  have _ : IsDirectedOrder (Game.Inputs L) := ⟨fun a b => ⟨((a.1.1 ∪ b.1.1, a.1.2.1 ∪ b.1.2.1, a.1.2.2 ∪ b.1.2.2),
    a.2 ∪ b.2), ⟨⟨Finset.subset_union_left, Finset.subset_union_left, Finset.subset_union_left⟩,
      Finset.subset_union_left⟩, ⟨⟨Finset.subset_union_right, Finset.subset_union_right,
      Finset.subset_union_right⟩, Finset.subset_union_right⟩⟩⟩
  refine frequently_atTop.2 fun S => ?_
  obtain ⟨S', M', h1, h2, hc⟩ := exists_closed S.1.1 S.1.2.1
  exact ⟨((S', M', S.1.2.2), S.2), ⟨⟨h1, h2, le_rfl⟩, le_rfl⟩, gap_closed p H Ex 𝒜 hp hB hc⟩
theorem real_stab : Stab atTop fun S => real p H Ex S 𝒜 := by
  unfold real
  refine (Stab.const _).bind fun B => (Stab.const _).bind fun g => ?_
  simp only [unif_U]
  let u : Public := (B, g, Ex)
  let Q τ υ (ς : SaltName (V L) → Fin (2 ^ 256)) π : Coin.P Bool :=
    (𝒜 u).serve (fun x σ => pure (reply p H (plain (inField sidOf τ)) (inField (·.s) υ) (fun x => (ς x).val)
      ((p.game u H (plain (inField sidOf τ)) (inField (·.s) υ) π).step .none) x σ)) .init >>=
      fun r => ending p u H (p.game u H (plain (inField sidOf τ)) (inField (·.s) υ) π) r.2 r.1
  obtain ⟨S₁, S₂, S₃, S₄, S₅, hQ⟩ := uniform₅ (Q := fun τ υ ς π (_ : Unit → Unit) => Q τ υ ς π)
    fun T m t₀ a b c d e h₁ h₂ h₃ h₄ h₅ => bind_loc' (pure_serve_loc (fun x σ => encrypted_reads p H u x σ T m t₀ _ _
      (fun t x => (c t x).val) d e (plain_loc (field_loc _ h₁)) (field_loc _ h₂) (fun x => (h₃ x).comp Fin.val) h₄ h₅) _ _) fun r =>
      ending_loc p u H (plain_loc (field_loc _ h₁)) (field_loc _ h₂) h₄ r.2 r.1
  exact Cover.drawn₄ (grows (L := L)).h grows.m grows.r grows.p (Q := Q) S₁ S₂ S₃ S₄
    fun a a' b b' c c' d d' e₁ e₂ e₃ e₄ => hQ _ _ _ _ _ _ _ _ id id e₁ e₂ e₃ e₄ fun _ _ => rfl
theorem open_stab : Stab atTop fun S => undigested p H Ex 𝒜 S := by
  unfold undigested Setup.run
  refine (Stab.const _).bind fun B => (Stab.const _).bind fun g => ?_
  simp only [unif_U]
  let u : Public := (B, g, Ex)
  let Q τ υ (ς : SaltName (V L) → Fin (2 ^ 256)) π : Coin.P Bool :=
    (𝒜 u).serve (fun x σ => pure (p.reply H (inField sidOf τ) (inField (·.s) υ) (fun x => (ς x).val)
      ((p.game u H (inField sidOf τ) (inField (·.s) υ) π).step .none) x σ)) .init >>=
      fun r => ending p u H (p.game u H (inField sidOf τ) (inField (·.s) υ) π) r.2 r.1
  obtain ⟨S₁, S₂, S₃, S₄, S₅, hQ⟩ := uniform₅ (Q := fun τ υ ς π (_ : Unit → Unit) => Q τ υ ς π)
    fun T m t₀ a b c d e h₁ h₂ h₃ h₄ h₅ => bind_loc' (pure_serve_loc (fun x σ => reply_loc p u (H := fun _ => H)
      (field_loc _ h₁) (field_loc _ h₂) (fun x => (h₃ x).comp Fin.val) h₄ (fun _ => rfl) x σ) _ _) fun r =>
      ending_loc p u H (field_loc _ h₁) (field_loc _ h₂) h₄ r.2 r.1
  exact Cover.drawn₄ (grows (L := L)).h grows.m grows.r grows.p (Q := Q) S₁ S₂ S₃ S₄
    fun a a' b b' c c' d d' e₁ e₂ e₃ e₄ => hQ _ _ _ _ _ _ _ _ id id e₁ e₂ e₃ e₄ fun _ _ => rfl
theorem carried (hp : p.Ok) (hB : Digests.Blind p) :
    ∀ᶠ S in atTop, Coin.Pr (real p H Ex S 𝒜) ≤ Coin.Pr (undigested p H Ex (wrap p 𝒜) S) + unbound := by
  obtain ⟨x, hx⟩ := (real_stab p H Ex 𝒜).pr
  obtain ⟨y, hy⟩ := (open_stab p H Ex (wrap p 𝒜)).pr
  have hxy : x ≤ y + unbound := by
    obtain ⟨S, hS, e1, e2⟩ := ((gap_often p H Ex 𝒜 hp hB).and_eventually (hx.and hy)).exists
    simp only at e1 e2
    rwa [e1, e2] at hS
  filter_upwards [hx, hy] with S e1 e2
  rw [e1, e2]
  exact hxy
end Gyre.Async.Strong
