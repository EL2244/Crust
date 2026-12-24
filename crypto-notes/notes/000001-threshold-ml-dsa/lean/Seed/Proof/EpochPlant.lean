import Seed.Proof.EpochLate
/-! # The gated game is the game with a planted key, on average -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Epoch.Frame
open Classical Finset Common Seed.Keys Seed.Phase
open scoped ENNReal
variable {S U V P Pr K G Col Y R K' G' Col' I Root C Lb : Type} {A : Session.Kinds} {A' : Kinds} {k k' f : ℕ}
  {p : Setup Zp S U V P} {w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C} [Fintype Pr] [Fintype R]
  [Fintype Col'] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype K'] [Fintype G'] [Nonempty G'] [Fintype I] [Fintype C] [Fintype Lb]
  {N B B' : ℕ} {ε η η' : ℝ}

abbrev TL (w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C) := (KeyV R → Bool) × (KeyV R → Zp) × w.FreshTails
abbrev TR (R : Type) := (KeyV R → Bool) × (KeyV R → Zp) × (Fin 8192 → Bool) × (Fin 44 → Zp) × (Fin 205 → Zp)
instance finTails : Fintype w.FreshTails := @Fintype.ofFinite _ Pi.finite
variable (z : w.seed.Draws Y) (e : w.keys.Draws) (s : Sealed Lb C)
def hL (t : w.TL) := hostGate (Lb := Lb) (refresh z t.2.2, Game.redraw e t.1 t.2.1, s)
def hR (t : TR R) := hostK (Lb := Lb) z (Game.redraw e t.1 t.2.1) (cbd t.2.2.1) t.2.2.2.1 t.2.2.2.2 s
def Pre (σ : w.State Lb) : Prop := Game.Calm σ.keys ∧ σ.keys.secret.join = none
theorem Pre.values {σ : w.State Lb} (h : Pre σ) : secret ((values σ).getD 0).1 = none := by
  have : Frame.values σ = none := by
    unfold Frame.values
    cases σ.named <;> simp [h.2]
  rw [this]; exact secret_zero
theorem card_inst (s t : Finset Zp) :
    #(@Union.union _ (@Finset.instUnion Zp fun a b => propDecidable (a = b)) s t) = #(s ∪ t) := by congr!
theorem moveTo_off {θ : Left R} {T : Zp → R × Fin 205 → Zp} (h : ∀ j ≠ 0, T j = θ.2.1 j) (τ : w.keys.State) (m ω o) :
    Game.moveTo (w := w.game (θ.1, T, θ.2.2)) τ m ω o = Game.moveTo (w := w.game θ) τ m ω o := by
  have : ∀ v : R × Fin 205 → Zp, (fun x => if x = 0 then v else T x) = fun x => if x = 0 then v else θ.2.1 x :=
    fun v => funext fun x => by split_ifs with c; exacts [rfl, h x c]
  simp only [Game.moveTo, this]
  rfl

variable {z e s} (hw : w.Ok N B B' ε η η') {σ : w.State Lb} {r u θ} (hn : σ.named = some (r, u, θ))
  {j : Zp} {x : Inbox Zp w.keys.τ} (ht : Taken r σ θ (.round j x)) (hp : Pre σ) {m o}
  (ho : Game.out (w := w.game (withTail σ.seed r u θ 0)) e σ.keys j x = some (m, o)) (hm : m.went)
  (h0 : σ.keys.secret = none) (hf : #(m.out ∪ σ.keys.exposed) ≤ f)
include hw hn ht hp ho hm h0 hf
/-- The round of the move, when both games move to the same digits and list. -/
theorem move_val (tL : w.TL) (tR : TR R) {ω l} (a) (g) (κ : Option (Core.Call.Reply (.round j x)) → w.Adversary Y Lb)
    (e1 : (fun l => Game.target (w := w.game (now true (refresh z tL.2.2) σ.seed r u θ)) (Game.redraw e tL.1 tL.2.1)
      (Game.family (w := w.game θ) σ.keys m 0) (w.keys.base.digit l)) = ω)
    (e2 : w.keys.base.lin (m.squares.getD 0) ω (Game.target (w := w.game (now true (refresh z tL.2.2) σ.seed r u θ))
      (Game.redraw e tL.1 tL.2.1) (Game.family (w := w.game θ) σ.keys m 0),
        (now true (refresh z tL.2.2) σ.seed r u θ).2.1 0) = l)
    (e3 : plant (withTail σ.seed r u θ tR.2.2.2.2) (Game.redraw e tR.1 tR.2.1) σ.keys u tR.2.2.2.1
      (w.kem.keyOf (rho tR.2.2.2.1) (cbd tR.2.2.1)).1.2 tR.2.2.2.2 j x =
        { Game.moveTo (w := w.game (withTail σ.seed r u θ 0)) σ.keys m ω l with secret := some (some a) })
    (e4 : ∀ t, t = Game.target (w := w.game (now true (refresh z tL.2.2) σ.seed r u θ)) (Game.redraw e tL.1 tL.2.1)
        (Game.family (w := w.game θ) σ.keys m 0) → (secret (valsOf t u).1).isSome = (secret (valsOf a u).1).isSome ∧
      (m.squares.getD 0 = (w.game (∅, 0, ∅)).squaresOf (Game.family (w := w.game θ) σ.keys m 0) →
        ∀ y' ∈ secret (valsOf t u).1, y' = cbd tR.2.2.1 ∧ (valsOf t u).2 = tR.2.2.2.1)) :
    val (hL z e s tL) g (κ (hL z e s tL (.keys (.round j x)) σ).1) (hL z e s tL (.keys (.round j x)) σ).2 =
      val (hR z e s tR) g (κ (hR z e s tR (.keys (.round j x)) σ).1) (hR z e s tR (.keys (.round j x)) σ).2 := by
  replace e4 := e4 _ rfl
  generalize ht' : Game.target (w := w.game (now true (refresh z tL.2.2) σ.seed r u θ)) (Game.redraw e tL.1 tL.2.1)
    (Game.family (w := w.game θ) σ.keys m 0) = t at e1 e2 e4
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Game.moveTo (w := w.game (withTail σ.seed r u θ 0)) σ.keys m ω l := ⟨_, rfl⟩
  have μt : μ.shift.tail ≠ none := by rw [hμ]; exact nofun
  have oo : ∀ (T : Zp → R × Fin 205 → Zp) fl fr (τ : w.keys.State), τ.shift.tail ≠ none ∨ (τ.mem j).last ≠ some
      .digits →
      Game.out (w := w.game (θ.1, T, θ.2.2)) (Game.redraw e fl fr) τ j x =
        Game.out (w := w.game (withTail σ.seed r u θ 0)) e τ j x := fun T fl fr τ h => Game.out_tails (e := e) _ T h x
  have rc : ∀ (T : Zp → R × Fin 205 → Zp) fl fr c, Game.record (w := w.game (θ.1, T, θ.2.2)) (Game.redraw e fl fr)
      { μ with secret := c } j x = { Game.record (w := w.game (withTail σ.seed r u θ 0)) e μ j x with secret := c } :=
    fun T fl fr c => by
      rw [Game.record_secret]
      unfold Game.record
      rw [oo T fl fr μ (.inl μt)]
      cases Game.out (w := w.game (withTail σ.seed r u θ 0)) e μ j x <;> rfl
  have bL : Game.before (w := w.game (now true (refresh z tL.2.2) σ.seed r u θ)) (Game.redraw e tL.1 tL.2.1) σ.keys
      false
      j x = { μ with secret := some (some t) } := by
    have oL : Game.out (w := w.game (now true (refresh z tL.2.2) σ.seed r u θ)) (Game.redraw e tL.1 tL.2.1) σ.keys j x =
        some (m, o) := (oo (now true (refresh z tL.2.2) σ.seed r u θ).2.1 tL.1 tL.2.1 σ.keys
          (hp.1.quiet (by simp [h0]) j)).trans ho
    rw [Game.before, oL]
    dsimp only
    rw [if_pos ⟨hm, h0⟩, Game.goOn, if_neg (not_lt.2 ((card_inst _ _).trans_le hf)), if_neg Bool.false_ne_true, hμ, ←
        e2, ← e1, ← ht',
      ← moveTo_off (θ := withTail σ.seed r u θ 0) (now_off (refresh z tL.2.2) σ.seed r u θ 0)]
    rfl
  have L : hL z e s tL (.keys (.round j x)) σ = (some ((Game.out (w := w.game (withTail σ.seed r u θ 0)) e μ j x).map
      (·.2)),
      { σ with keys := { Game.record (w := w.game (withTail σ.seed r u θ 0)) e μ j x with secret := some (some t) }
          }) := by
    simp only [hL, hostGate, hostNow, hn]
    rw [if_pos ht]
    simp only [Game.reply, Game.step, bL]
    exact congrArg₂ (fun a b => (some a, ({ σ with named := some (r, u, θ), keys := b } : w.State Lb)))
      (congrArg (Option.map (·.2)) (oo (now true (refresh z tL.2.2) σ.seed r u θ).2.1 tL.1 tL.2.1
        { μ with secret := some (some t) } (.inl μt))) (rc (now true (refresh z tL.2.2) σ.seed r u θ).2.1 tL.1 tL.2.1 _)
  have R' : hR z e s tR (.keys (.round j x)) σ = (some ((Game.out (w := w.game (withTail σ.seed r u θ 0)) e μ j x).map
      (·.2)),
      { σ with keys := { Game.record (w := w.game (withTail σ.seed r u θ 0)) e μ j x with secret := some (some a) }
          }) := by
    simp only [hR, hostK, onKeys, hn]
    rw [if_pos ht, e3, ← hμ]
    exact congrArg₂ (fun a b => (some a, ({ σ with named := some (r, u, θ), keys := b } : w.State Lb)))
      (congrArg (Option.map (·.2)) (oo (withTail σ.seed r u θ tR.2.2.2.2).2.1 tR.1 tR.2.1
        { μ with secret := some (some a) } (.inl μt))) (rc (withTail σ.seed r u θ tR.2.2.2.2).2.1 tR.1 tR.2.1 _)
  rw [L, R']
  have sh := (Game.record_same (w := w.game (withTail σ.seed r u θ 0)) (z := e) (σ := μ) j x).1
  refine val_rel (Post (cbd tR.2.2.1) tR.2.2.2.1 t u) (Post.step hw z _ e _ _ _ _ s _ _ _) g _
    ⟨rfl, ⟨r, θ, hn⟩, by exact sh ▸ μt, ⟨a, rfl, e4.1⟩, fun c => e4.2 ?_⟩
  change (Game.record (w := w.game (withTail σ.seed r u θ 0)) e μ j x).shift.m.squares.getD 0 =
    Game.squaresOf _ ((Game.record (w := w.game (withTail σ.seed r u θ 0)) e μ j x).shift.own 0) at c
  rw [sh, hμ] at c
  exact c
theorem move_avg (g) (κ : Option (Core.Call.Reply (.round j x)) → w.Adversary Y Lb) :
    (avg _ fun t => val (hL z e s t) g (κ (hL z e s t (.keys (.round j x)) σ).1) (hL z e s t (.keys (.round j x))
        σ).2) =
      avg _ fun t => val (hR z e s t) g (κ (hR z e s t (.keys (.round j x)) σ).1) (hR z e s t (.keys (.round j x))
          σ).2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = Game.family (w := w.game θ) σ.keys m 0 := ⟨_, rfl⟩
  have oR : ∀ fl fr c, Game.out (w := w.game (withTail σ.seed r u θ c)) (Game.redraw e fl fr) σ.keys j x = some (m,
      o) :=
    fun fl fr c => (Game.out_tails (e := e) (withTail σ.seed r u θ 0).2.1 (withTail σ.seed r u θ c).2.1
      (hp.1.quiet (by simp [h0]) j) x).trans ho
  have tl : ∀ ft c, (now true (refresh z (putTail r (w.row u) ft c)) σ.seed r u θ).2.1 = (withTail σ.seed r u θ
      c).2.1 :=
    fun ft c => by rw [now_eq, get_put (hw.row.2 u)]
  by_cases c : m.squares.getD 0 = (w.game θ).squaresOf a
  · refine avg_plant (swapOne a u) (swapOne_invol a u) (swapDigits u) (swapDigits_invol u)
      (fun ft => Setup.tail205 p (ft r (w.row u))) (putTail r (w.row u)) (get_put (hw.row.2 u)) put_put
      (fun b => Equiv.subLeft (pack (cbd b 0))) fun fl fr ft b ω off => ?_
    obtain ⟨d1, d2, d3, d4⟩ := planted_list hw (θ := now true (refresh z (putTail r (w.row u) ft (pack (cbd b 0) -
        off)))
      σ.seed r u θ) (θ' := withTail σ.seed r u θ off) (e := e) a u fl fr b ω off
      ((withTail σ.seed r u θ (pack (cbd b 0) - off)).2.1 0) ((withTail σ.seed r u θ off).2.1 0)
      (fun q hq => by simp [withTail, hq]) fun _ g => by simp [withTail]
    subst ha
    refine move_val hw hn ht hp ho hm h0 hf (_, _, _) (fl, fr, b, ω, off) (Game.target (w := w.game (withTail σ.seed r
        u θ off))
      (Game.redraw e fl fr) (Game.family (w := w.game θ) σ.keys m 0)) g κ d1
      ((congrArg₂ (fun y (T : Zp → R × Fin 205 → Zp) => w.keys.base.lin y _ (_, T 0)) c (tl ft _)).trans d4) ?_ ?_
    · simp only [plant, oR]
      rw [if_pos ⟨hm, h0, hf, c⟩, c]
      rw [← moveTo_off (θ := withTail σ.seed r u θ 0) (off_zero σ.seed r u θ 0 off)]
      rfl
    · rintro _ rfl
      refine ⟨(congrArg Option.isSome d3).trans Option.isSome_map, fun _ y' hy => ⟨?_, d2⟩⟩
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (d3.symm.trans hy)
      rfl
  · refine avg_plant id (fun _ => rfl) id (fun _ => rfl) (fun ft => Setup.tail205 p (ft r (w.row u))) (putTail r
        (w.row u))
      (get_put (hw.row.2 u)) put_put (fun _ => .refl _) fun fl fr ft b ω off => ?_
    subst ha
    refine move_val hw hn ht hp ho hm h0 hf (fl, fr, putTail r (w.row u) ft off) (fl, fr, b, ω, off)
      (Game.target (w := w.game θ) (Game.redraw e fl fr) (Game.family (w := w.game θ) σ.keys m 0)) g κ rfl rfl ?_
      (by rintro _ rfl; exact ⟨rfl, fun d => absurd d c⟩)
    simp only [plant, oR]
    rw [if_neg fun d => c d.2.2.2, Game.before, oR]
    dsimp only
    rw [if_pos ⟨hm, h0⟩, Game.goOn, if_neg (not_lt.2 ((card_inst _ _).trans_le hf)), if_neg Bool.false_ne_true, tl,
      ← moveTo_off (θ := withTail σ.seed r u θ 0) (off_zero σ.seed r u θ 0 off)]
    rfl
omit hn ht hp ho hm h0 hf

theorem gate_avg (g) (𝒜 : w.Adversary Y Lb) :
    (avg _ fun t => val (hL z e s t) g 𝒜 {}) = avg _ fun t => val (hR z e s t) g 𝒜 {} := by
  refine avg_late g Pre (fun x σ hp => ?_) 𝒜 ⟨⟨fun _ => ⟨rfl, fun _ => nofun⟩, nofun⟩, rfl⟩
  have ns : ¬ Served σ := fun c => by have := c.2; rw [hp.values] at this; cases this
  cases x with
  | seed x => exact .inl ⟨onSeed z σ false x, by rw [Pre, onSeed_keys]; exact hp, fun t => onSeed_refresh z _ σ x,
      fun _ => rfl⟩
  | start r u =>
    refine .inl ⟨start z r σ u, ?_, fun _ => rfl, fun _ => rfl⟩
    simp only [start]
    split_ifs
    · exact ⟨calm_init _, rfl⟩
    · exact hp
  | «seal» x =>
    cases x with
    | start => exact .inl ⟨((0, none), σ), hp, fun _ => rfl, fun _ => rfl⟩
    | challenge l M₀ M₁ => exact .inl ⟨(none, σ), hp, fun _ => if_neg ns, fun _ => if_neg ns⟩
    | verdict l b => exact .inl ⟨(none, σ), hp, fun _ => if_neg ns, fun _ => congrArg (·, σ) (if_neg ns)⟩
    | tag v | mask v | reject v =>
      refine .inl ⟨(_, σ), hp, fun t => ?_, fun _ => rfl⟩
      simp only [hL, hostGate, hostNow, host, hp.values, Option.isSome_none, Bool.false_eq_true, if_false]
      rfl
  | keys x =>
    cases hn : σ.named with
    | none => exact .inl ⟨(none, σ), hp, fun _ => by simp only [hL, hostGate, hostNow, hn],
        fun _ => by simp only [hR, hostK, onKeys, hn]⟩
    | some n =>
      obtain ⟨r, u, θ⟩ := n
      by_cases ht : Taken r σ θ x
      swap
      · exact .inl ⟨(none, σ), hp, fun _ => by simp only [hL, hostGate, hostNow, hn]; exact if_neg ht,
          fun _ => by simp only [hR, hostK, onKeys, hn]; exact if_neg ht⟩
      by_cases c : Game.Trig (w := w.game (withTail σ.seed r u θ 0)) e σ.keys x
      · obtain ⟨j, y, m, o, rfl, ho, hm, h0, hf⟩ := c
        exact .inr (move_avg hw hn ht hp ho hm h0 ((card_inst _ _).symm.trans_le hf) g)
      have hs := (taken_ne ht).2
      refine .inl ⟨(some (Game.reply (w := w.game (withTail σ.seed r u θ 0)) e σ.keys false x),
        { σ with keys := Game.step (w := w.game (withTail σ.seed r u θ 0)) e σ.keys false x }),
        ⟨Game.Calm.step' (w := w.game _) hp.1 x, ?_⟩, fun t => ?_, fun t => ?_⟩
      · by_cases d : ∀ j y, x ≠ .round j y
        · exact (congrArg Option.join (Game.secret_other (w := w.game _) false d)).trans hp.2
        · push Not at d
          obtain ⟨j, y, rfl⟩ := d
          change (Game.record (w := w.game _) e _ j y).secret.join = none
          rw [Game.secret_record, Game.before_still c]
          split_ifs
          exacts [rfl, hp.2]
      · have := Game.still hp.1 x hs (zero_off hw) (now_off (refresh z t.2.2) σ.seed r u θ 0) c t.1 t.2.1
        simp only [hL, hostGate, hostNow, hn]
        rw [if_pos ht]
        exact congrArg₂ (fun a b => (some a, ({ σ with named := some (r, u, θ), keys := b } : w.State Lb))) this.1
            this.2
      · have := Game.still hp.1 x hs (zero_off hw) (off_zero σ.seed r u θ 0 t.2.2.2.2) c t.1 t.2.1
        refine (onKeys_eq hn ht fun ⟨j, y, m, o, e1, e2, e3⟩ => c ⟨j, y, m, o, e1, ?_, e3⟩).trans
          (congrArg₂ (fun a b => (some a, ({ σ with keys := b } : w.State Lb))) this.1 this.2)
        exact (Game.out_tails (e := e) (withTail σ.seed r u θ 0).2.1 _ (hp.1.quiet (hs (e1 ▸ nofun)) j) y).symm.trans e2
end Seed.Epoch.Frame
