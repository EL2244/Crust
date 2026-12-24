import Seed.Proof.KeysSimKey
import Seed.Proof.EpochPlant
/-! # The gated game is the game with a planted key, on average -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.KeysSim.Frame
open Classical Finset Seed.Keys Seed.Phase
open Common hiding avg
open scoped ENNReal
variable {A : Kinds} {K G Col I Root R C Lb α : Type} {k f : ℕ} {w : Frame A K G Col I Root R k f C} [Fintype R]
  [Fintype Col] [Fintype K] [Fintype G] [Nonempty G] [Fintype I] [Fintype C] [Fintype Lb] {N B : ℕ} {η : ℝ}
open Seed.Epoch
open Seed.Epoch.Frame (avg_plant swapOne signed_one swapOne_invol swapDigits swapDigits_invol card_inst)
attribute [local irreducible] resign
section
variable (hw : w.Ok N B η) {θ θ' : Left R} {e : w.keys.Draws} {τ : w.keys.State} {m : Member Zp w.keys.τ}
include hw
theorem target_sign (fl fr a u) :
    (valsOf (Game.target (w := w.game θ) (Game.redraw e fl fr) a) u).1 = signed a fl u := funext fun x =>
  if_pos ⟨w.slots (u, x), by
    change w.keys.base.square _ = _
    rw [hw.maps.square, w.slots.injective.extend_apply]⟩
theorem target_digit (fl fr a u l) : Game.target (w := w.game θ) (Game.redraw e fl fr) a (u, .inr l) = fr (u, .inr l) :=
  if_neg fun ⟨s, h⟩ => by
    change w.keys.base.square _ = _ at h
    rw [hw.maps.square] at h
    by_cases c : ∃ q, w.slots q = s
    · obtain ⟨q, rfl⟩ := c
      rw [w.slots.injective.extend_apply] at h
      cases h
    · rw [Function.extend_apply' _ _ _ c] at h
      cases h
/-- On true squares, the list that the swapped target gives is the planted one. -/
theorem planted_list (a : KeyV R → Zp) (u : R) (fl fr b ω o) (T T' : R × Fin 205 → Zp) (hT : ∀ q, q.1 ≠ u → T q = T' q)
    (hu : Setup.HasKey ((valsOf a u).1 * (valsOf a u).1) → ∀ g, T (u, g) = pack (cbd b 0) g - o g) :
    let t := Game.target (w := w.game θ) (Game.redraw e (swapOne a u (fl, b)).1 (swapDigits u (fr, ω)).1) a
    let t' := Game.target (w := w.game θ') (Game.redraw e fl fr) a
    let y := (w.game θ).squaresOf a; let ω' (l : R × Fin 44) := if l.1 = u then ω l.2 else t' (l.1, .inr l.2)
    (fun l => t (w.keys.base.digit l)) = ω' ∧ (valsOf t u).2 = ω ∧
    secret (valsOf t u).1 = ((secret (valsOf t' u).1).map fun _ => cbd b) ∧
    w.keys.base.lin y ω' (t, T) =
      w.keys.base.lin y ω' (aimAt w.slots y (t', T') u ((w.kem.keyOf (rho ω) (cbd b)).1.2, o)) := by
  intro t t' y ω'
  have d1 : (fun l => t (w.keys.base.digit l)) = ω' := funext fun l => by
    rw [hw.maps.digit]
    simp only [t, t', ω', target_digit hw, swapDigits, Sum.elim_inr]
  have d2 : (valsOf t u).2 = ω := funext fun l => by simp [valsOf, t, target_digit hw, swapDigits]
  have d3 : secret (valsOf t u).1 = (secret (valsOf t' u).1).map fun _ => cbd b := by
    rw [target_sign hw, target_sign hw, signed_one, Function.update_self, secret_resign]
  have sq : ∀ u', (valsOf t u').1 * (valsOf t u').1 = (valsOf a u').1 * (valsOf a u').1 := fun u' => by
    rw [target_sign hw, signed_sq]
  have ey : (w.game θ).squaresOf t = y := funext fun s => by
    by_cases c : ∃ q, w.slots q = s
    · obtain ⟨⟨u', x⟩, rfl⟩ := c
      exact (congrFun (Keyish.squares (w := w.game θ) hw.maps t u') x).trans
        ((congrFun (sq u') x).trans (congrFun (Keyish.squares (w := w.game θ) hw.maps a u') x).symm)
    · simp only [y, Game.squaresOf, hw.maps.square, Function.extend_apply' _ _ _ c, Option.map_none]
  refine ⟨d1, d2, d3, hw.maps.only _ _ _ _ ?_⟩
  rw [aims]
  funext u'
  by_cases h : u' = u
  · subst h
    rw [Function.update_self]
    split_ifs with c
    · have hk : Setup.HasKey ((valsOf a u').1 * (valsOf a u').1) := Keyish.squares (w := w.game θ) hw.maps a u' ▸ c.1
      have : secret (valsOf t u').1 = some (cbd b) := by
        rw [d3, secret_pos (a := (valsOf t' u').1) (by rw [target_sign hw, signed_sq]; exact hk)]; rfl
      have g := (Keyish.gives (w := w.game θ) hw.maps t T u').2 _ this
      rw [ey, show (fun l => t ((w.game θ).base.digit l)) = ω' from d1, d2] at g
      exact g.trans (Prod.ext rfl (funext fun g => by dsimp only; rw [hu hk, sub_sub_cancel]))
    · exact if_neg c
  · rw [Function.update_of_ne h]
    exact keyEntries_congr _ _ _ _ (by rw [target_sign hw, target_sign hw, signed_one, Function.update_of_ne h])
      fun g => hT (u', g) h
end

abbrev TL (R : Type) := (KeyV R → Bool) × (KeyV R → Zp) × (Fin 205 → Zp)
abbrev TR (R : Type) := (KeyV R → Bool) × (KeyV R → Zp) × (Fin 8192 → Bool) × (Fin 44 → Zp) × (Fin 205 → Zp)
variable (e : w.keys.Draws) (s : Sealed Lb C)
def hL (t : TL R) := hostGate (Lb := Lb) (Game.redraw e t.1 t.2.1, s, t.2.2)
def hR (t : TR R) := hostK (Lb := Lb) (Game.redraw e t.1 t.2.1) (cbd t.2.2.1) t.2.2.2.1 t.2.2.2.2 s
def Pre (σ : w.State Lb) : Prop := Game.Calm σ.keys ∧ σ.keys.secret.join = none
theorem Pre.values {σ : w.State Lb} (h : Pre σ) : secret ((values σ).getD 0).1 = none := by
  have : Frame.values σ = none := by
    unfold Frame.values
    cases σ.named <;> simp [h.2]
  rw [this]; exact secret_zero
theorem moveTo_off {a b} {T T' : Tails R} (h : ∀ j ≠ 0, T' j = T j) (τ : w.keys.State) (m ω o) :
    Game.moveTo (w := w.game (a, T', b)) τ m ω o = Game.moveTo (w := w.game (a, T, b)) τ m ω o := by
  have : ∀ v : R × Fin 205 → Zp, (fun x => if x = 0 then v else T' x) = fun x => if x = 0 then v else T x :=
    fun v => funext fun x => by split_ifs with c; exacts [rfl, h x c]
  simp only [Game.moveTo, this]
  rfl

variable {e s} (hw : w.Ok N B η) {σ : w.State Lb} {r θ u} (hn : σ.named = some (r, θ, u)) {T : Tails R}
  {j : Zp} {x : Inbox Zp w.keys.τ} (ht : Taken σ (.round j x)) (hp : Pre σ) {m o}
  (ho : Game.out (w := w.game (r, withTail T u 0, θ)) e σ.keys j x = some (m, o)) (hm : m.went)
  (h0 : σ.keys.secret = none) (hf : #(m.out ∪ σ.keys.exposed) ≤ f)
include hw hn ht hp ho hm h0 hf
/-- The round of the move, when both games move to the same digits and list. -/
theorem move_val (tL : TL R) (tR : TR R) {ω l} (a) (g) (κ : Option (Core.Call.Reply (.round j x)) → w.Adversary Lb Bool)
    (e1 : (fun l => Game.target (w := w.game (r, withTail T u tL.2.2, θ)) (Game.redraw e tL.1 tL.2.1)
      (Game.family (w := w.game (r, T, θ)) σ.keys m 0) (w.keys.base.digit l)) = ω)
    (e2 : w.keys.base.lin (m.squares.getD 0) ω (Game.target (w := w.game (r, withTail T u tL.2.2, θ))
      (Game.redraw e tL.1 tL.2.1) (Game.family (w := w.game (r, T, θ)) σ.keys m 0), withTail T u tL.2.2 0) = l)
    (e3 : plant (r, withTail T u tR.2.2.2.2, θ) (Game.redraw e tR.1 tR.2.1) σ.keys u tR.2.2.2.1
      (w.kem.keyOf (rho tR.2.2.2.1) (cbd tR.2.2.1)).1.2 tR.2.2.2.2 j x =
        { Game.moveTo (w := w.game (r, withTail T u 0, θ)) σ.keys m ω l with secret := some (some a) })
    (e4 : ∀ t, t = Game.target (w := w.game (r, withTail T u tL.2.2, θ)) (Game.redraw e tL.1 tL.2.1)
        (Game.family (w := w.game (r, T, θ)) σ.keys m 0) →
      (secret (valsOf t u).1).isSome = (secret (valsOf a u).1).isSome ∧
      (m.squares.getD 0 = (w.game (∅, 0, ∅)).squaresOf (Game.family (w := w.game (r, T, θ)) σ.keys m 0) →
        ∀ y' ∈ secret (valsOf t u).1, y' = cbd tR.2.2.1 ∧ (valsOf t u).2 = tR.2.2.2.1)) :
    val (hL e s tL) g (κ (hL e s tL (.keys T (.round j x)) σ).1) (hL e s tL (.keys T (.round j x)) σ).2 =
      val (hR e s tR) g (κ (hR e s tR (.keys T (.round j x)) σ).1) (hR e s tR (.keys T (.round j x)) σ).2 := by
  replace e4 := e4 _ rfl
  generalize ht' : Game.target (w := w.game (r, withTail T u tL.2.2, θ)) (Game.redraw e tL.1 tL.2.1)
    (Game.family (w := w.game (r, T, θ)) σ.keys m 0) = t at e1 e2 e4
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Game.moveTo (w := w.game (r, withTail T u 0, θ)) σ.keys m ω l := ⟨_, rfl⟩
  have μt : μ.shift.tail ≠ none := by rw [hμ]; exact nofun
  have oo : ∀ (T' : Tails R) fl fr (τ : w.keys.State), τ.shift.tail ≠ none ∨ (τ.mem j).last ≠ some .digits →
      Game.out (w := w.game (r, T', θ)) (Game.redraw e fl fr) τ j x =
        Game.out (w := w.game (r, withTail T u 0, θ)) e τ j x := fun T fl fr τ h => Game.out_tails (e := e) _ T h x
  have rc : ∀ (T' : Tails R) fl fr c, Game.record (w := w.game (r, T', θ)) (Game.redraw e fl fr)
      { μ with secret := c } j x = { Game.record (w := w.game (r, withTail T u 0, θ)) e μ j x with secret := c } :=
    fun T fl fr c => by
      rw [Game.record_secret]
      unfold Game.record
      rw [oo T fl fr μ (.inl μt)]
      cases Game.out (w := w.game (r, withTail _ u 0, θ)) e μ j x <;> rfl
  have bL : Game.before (w := w.game (r, withTail T u tL.2.2, θ)) (Game.redraw e tL.1 tL.2.1) σ.keys false j x =
      { μ with secret := some (some t) } := by
    have oL : Game.out (w := w.game (r, withTail T u tL.2.2, θ)) (Game.redraw e tL.1 tL.2.1) σ.keys j x =
        some (m, o) := (oo (withTail T u tL.2.2) tL.1 tL.2.1 σ.keys (hp.1.quiet (by simp [h0]) j)).trans ho
    rw [Game.before, oL]
    dsimp only
    rw [if_pos ⟨hm, h0⟩, Game.goOn, if_neg (not_lt.2 ((card_inst _ _).trans_le hf)), if_neg Bool.false_ne_true, hμ,
      ← e2, ← e1, ← ht', ← moveTo_off (off_zero T u 0 tL.2.2)]
    rfl
  have L : hL e s tL (.keys T (.round j x)) σ = (some ((Game.out (w := w.game (r, withTail T u 0, θ)) e μ j x).map
      (·.2)), { σ with keys := { Game.record (w := w.game (r, withTail T u 0, θ)) e μ j x with
        secret := some (some t) } }) := by
    refine (host_keys (Game.redraw e tL.1 tL.2.1, s, tL.2.2) hn T ht).trans ?_
    simp only [Game.reply, Game.step, bL]
    exact congrArg₂ (fun a b => (some a, ({ σ with keys := b } : w.State Lb)))
      (congrArg (Option.map (·.2)) (oo (withTail T u tL.2.2) tL.1 tL.2.1 { μ with secret := some (some t) } (.inl μt)))
      (rc (withTail T u tL.2.2) tL.1 tL.2.1 _)
  have R' : hR e s tR (.keys T (.round j x)) σ = (some ((Game.out (w := w.game (r, withTail T u 0, θ)) e μ j x).map
      (·.2)), { σ with keys := { Game.record (w := w.game (r, withTail T u 0, θ)) e μ j x with
        secret := some (some a) } }) := by
    simp only [hR, hostK, onKeys, hn]
    rw [if_pos ht, e3, ← hμ, ← hn]
    exact congrArg₂ (fun a b => (some a, ({ σ with keys := b } : w.State Lb)))
      (congrArg (Option.map (·.2))
        (oo (withTail T u tR.2.2.2.2) tR.1 tR.2.1 { μ with secret := some (some a) } (.inl μt)))
      (rc (withTail T u tR.2.2.2.2) tR.1 tR.2.1 _)
  rw [L, R']
  have sh := (Game.record_same (w := w.game (r, withTail T u 0, θ)) (z := e) (σ := μ) j x).1
  refine val_rel (Post (cbd tR.2.2.1) tR.2.2.2.1 t u) (Post.step hw e _ _ _ _ s _ _ _ _) g _
    ⟨rfl, ⟨r, θ, hn⟩, by exact sh ▸ μt, ⟨a, rfl, e4.1⟩, fun c => e4.2 ?_⟩
  change (Game.record (w := w.game (r, withTail T u 0, θ)) e μ j x).shift.m.squares.getD 0 =
    Game.squaresOf _ ((Game.record (w := w.game (r, withTail T u 0, θ)) e μ j x).shift.own 0) at c
  rw [sh, hμ] at c
  exact c
theorem move_avg (g) (κ : Option (Core.Call.Reply (.round j x)) → w.Adversary Lb Bool) :
    (avg _ fun t => val (hL e s t) g (κ (hL e s t (.keys T (.round j x)) σ).1) (hL e s t (.keys T (.round j x)) σ).2) =
      avg _ fun t => val (hR e s t) g (κ (hR e s t (.keys T (.round j x)) σ).1)
        (hR e s t (.keys T (.round j x)) σ).2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = Game.family (w := w.game (r, T, θ)) σ.keys m 0 := ⟨_, rfl⟩
  have oR : ∀ fl fr c, Game.out (w := w.game (r, withTail T u c, θ)) (Game.redraw e fl fr) σ.keys j x = some (m, o) :=
    fun fl fr c => (Game.out_tails (e := e) (withTail T u 0) (withTail T u c) (hp.1.quiet (by simp [h0]) j) x).trans ho
  by_cases c : m.squares.getD 0 = (w.game (r, T, θ)).squaresOf a
  · refine avg_plant (swapOne a u) (swapOne_invol a u) (swapDigits u) (swapDigits_invol u) id (fun _ c => c)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun b => Equiv.subLeft (pack (cbd b 0))) fun fl fr ft b ω off => ?_
    obtain ⟨d1, d2, d3, d4⟩ := planted_list hw (θ := (r, withTail T u (pack (cbd b 0) - off), θ))
      (θ' := (r, withTail T u off, θ)) (e := e) a u fl fr b ω off
      (withTail T u (pack (cbd b 0) - off) 0) (withTail T u off 0)
      (fun q hq => by simp [withTail, hq]) fun _ g => by simp [withTail]
    subst ha
    refine move_val hw hn ht hp ho hm h0 hf (_, _, _) (fl, fr, b, ω, off) (Game.target (w := w.game
      (r, withTail T u off, θ)) (Game.redraw e fl fr) (Game.family (w := w.game (r, T, θ)) σ.keys m 0)) g κ d1
      ((congrArg (fun y => w.keys.base.lin y _ _) c).trans d4) ?_ ?_
    · simp only [plant, oR]
      rw [if_pos ⟨hm, h0, hf, c⟩, c, ← moveTo_off (off_zero T u 0 off)]
      rfl
    · rintro _ rfl
      refine ⟨(congrArg Option.isSome d3).trans Option.isSome_map, fun _ y' hy => ⟨?_, d2⟩⟩
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (d3.symm.trans hy)
      rfl
  · refine avg_plant id (fun _ => rfl) id (fun _ => rfl) id (fun _ c => c) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ => .refl _) fun fl fr ft b ω off => ?_
    subst ha
    refine move_val hw hn ht hp ho hm h0 hf (fl, fr, off) (fl, fr, b, ω, off) (Game.target (w := w.game (r, T, θ))
      (Game.redraw e fl fr) (Game.family (w := w.game (r, T, θ)) σ.keys m 0)) g κ rfl rfl ?_
      (by rintro _ rfl; exact ⟨rfl, fun d => absurd d c⟩)
    simp only [plant, oR]
    rw [if_neg fun d => c d.2.2.2, Game.before, oR]
    dsimp only
    rw [if_pos ⟨hm, h0⟩, Game.goOn, if_neg (not_lt.2 ((card_inst _ _).trans_le hf)), if_neg Bool.false_ne_true,
      ← moveTo_off (off_zero T u 0 off)]
    rfl
omit hn ht hp ho hm h0 hf

theorem gate_avg (g) (𝒜 : w.Adversary Lb Bool) :
    (avg _ fun t => val (hL e s t) g 𝒜 {}) = avg _ fun t => val (hR e s t) g 𝒜 {} := by
  refine avg_late g Pre (fun x σ hp => ?_) 𝒜 ⟨calm_start, rfl⟩
  have ns : ¬ Served σ := fun c => by have := c.2; rw [hp.values] at this; cases this
  cases x with
  | begin a b u =>
    refine .inl ⟨((), begin σ a b u), ⟨calm_begin hp.1 a b u, ?_⟩, fun _ => rfl, fun _ => rfl⟩
    simp only [begin]
    split_ifs
    exacts [rfl, hp.2]
  | «seal» x =>
    cases x with
    | start => exact .inl ⟨((0, none), σ), hp, fun _ => rfl, fun _ => rfl⟩
    | challenge l M₀ M₁ => exact .inl ⟨(none, σ), hp, fun _ => if_neg ns, fun _ => if_neg ns⟩
    | verdict l b => exact .inl ⟨(none, σ), hp, fun _ => if_neg ns, fun _ => congrArg (·, σ) (if_neg ns)⟩
    | tag v | mask v | reject v =>
      refine .inl ⟨(_, σ), hp, fun t => ?_, fun _ => rfl⟩
      simp only [hL, hostGate, host, sealAt, hp.values, Option.isSome_none, Bool.false_eq_true, if_false]
      rfl
  | keys T x =>
    by_cases ht : Taken σ x
    swap
    · exact .inl ⟨(none, σ), hp, fun _ => host_refused _ _ T ht, fun _ => onKeys_refused ht⟩
    cases hn : σ.named with
    | none => exact .inl ⟨(none, σ), hp, fun _ => by simp only [hL, hostGate, host, hn],
        fun _ => by simp only [hR, hostK, onKeys, hn]⟩
    | some n =>
      obtain ⟨r, θ, u⟩ := n
      by_cases c : Game.Trig (w := w.game (r, withTail T u 0, θ)) e σ.keys x
      · obtain ⟨j, y, m, o, rfl, ho, hm, h0, hf⟩ := c
        exact .inr (move_avg hw hn ht hp ho hm h0 ((card_inst _ _).symm.trans_le hf) g)
      have hs := (taken_ne ht).2
      refine .inl ⟨(some (Game.reply (w := w.game (r, withTail T u 0, θ)) e σ.keys false x),
        { σ with keys := Game.step (w := w.game (r, withTail T u 0, θ)) e σ.keys false x }),
        ⟨Game.Calm.step' (w := w.game _) hp.1 x, ?_⟩, fun t => ?_, fun t => ?_⟩
      · by_cases d : ∀ j y, x ≠ .round j y
        · exact (congrArg Option.join (Game.secret_other (w := w.game _) false d)).trans hp.2
        · push Not at d
          obtain ⟨j, y, rfl⟩ := d
          change (Game.record (w := w.game _) e _ j y).secret.join = none
          rw [Game.secret_record, Game.before_still c]
          split_ifs
          exacts [rfl, hp.2]
      · have := Game.still' hp.1 x hs (zero_off hw) (off_zero T u 0 t.2.2) c t.1 t.2.1
        exact (host_keys (Game.redraw e t.1 t.2.1, s, t.2.2) hn T ht).trans
          (congrArg₂ (fun a b => (some a, ({ σ with keys := b } : w.State Lb))) this.1 this.2)
      · have := Game.still' hp.1 x hs (zero_off hw) (off_zero T u 0 t.2.2.2.2) c t.1 t.2.1
        refine (onKeys_eq hn ht fun ⟨j, y, m, o, e1, e2, e3⟩ => c ⟨j, y, m, o, e1, ?_, e3⟩).trans
          (congrArg₂ (fun a b => (some a, ({ σ with keys := b } : w.State Lb))) this.1 this.2)
        exact (Game.out_tails (e := e) (withTail T u 0) _ (hp.1.quiet (hs ⟨j, y, e1⟩) j) y).symm.trans e2
end Seed.KeysSim.Frame
