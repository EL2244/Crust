import Flurry.Proof.FactorVia
import Common.Prog
import Common.Oracle
import Common.Laws
import Common.Tools.Prog
import Common.OracleGames.Proof.Move
import Common.Tools.Mean
import Common.Basic
import Common.MLDSA
import Common.OracleGames.Statement.Probe
import Common.OracleGames.Proof.Law
import Common.OracleGames.Statement.SmallRange
import Common.OracleGames.Proof.CountLaw
import Common.Dist
import Common.OracleGames.Statement.Rules
import Common.OracleGames.Statement.Relay
import Common.OracleGames.Statement.Base
/-! # The step Factors: the pads become a function of the context and the digest

The relay runs the guarded game with the sampler's distributions. It asks the game SmallRange at a context with an
opening for a call of G at a cell that is not written, and all other calls go to side oracles. -/
noncomputable section
open Common
namespace Flurry.Factored
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Gm Z Z' α : Type} {RG : Gm → Type} {V : Z → Type} {V' : Z' → Type}

/-! ## A game on drawn oracles, beside side oracles, as one program on both families -/
theorem serve_unit (ans : (c : Gm) → Prog Z V (RG c)) (p : Prog Gm RG α) :
    Prod.fst <$> p.serve (fun c (_ : Unit) => (·, ()) <$> ans c) () = p.via ans := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask c k ih =>
    show Prod.fst <$> (((·, ()) <$> ans c) >>= fun r => (k r.1).serve _ r.2) = ans c >>= _
    simp only [_root_.map_bind, bind_map_left]
    exact congrArg _ (funext ih)
/-- The game's calls are answered by ans, and the calls of side oracles are passed on. -/
def alongside (ans : (c : Gm) → Prog Z V (RG c)) : (c : Gm ⊕ Z') → Prog (Z ⊕ Z') (Two V V') (Two RG V' c)
  | .inl c => (ans c).via fun z => call (Sum.inl z)
  | .inr z => call (Sum.inr z)
def joint (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) : (c : Z ⊕ Z') → PMF (Two V V' c)
  | .inl z => ν z | .inr z => ν' z
theorem keeps_left (ν' : (z : Z') → PMF (V' z)) (p : Prog Z V α) (T : Tab V') :
    (p.via (R' := Two V V') fun z => call (Sum.inl z)).serve (keeps ν') T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem keeps_beside (ν' : (z : Z') → PMF (V' z)) (ans : (c : Gm) → Prog Z V (RG c)) (q : Prog (Gm ⊕ Z') (Two RG V') α)
    (T : Tab V') : (q.serve (keeps ν') T).via ans = (q.via (alongside ans)).serve (keeps ν') T := by
  induction q generalizing T with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b T)
  | ask c k ih =>
    show (keeps ν' c T >>= fun r => (k r.1).serve _ r.2).via ans = (alongside ans c >>= fun r => (k r).via _).serve _ T
    rw [via_bind, Common.serve_seq]
    have e : (keeps ν' c T).via ans = (alongside ans c).serve (keeps ν') T := by
      cases c with
      | inl c => exact ((via_map ..).trans (congrArg _ (via_call ..))).trans (keeps_left ν' (ans c) T).symm
      | inr z =>
        refine Eq.trans ?_ (serve_call (keeps ν') (Sum.inr z) T).symm
        simp only [keeps]
        cases T z <;> rfl
    rw [e]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem lazy_beside (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (ans : (c : Gm) → Prog Z V (RG c))
    (q : Prog (Gm ⊕ Z') (Two RG V') α) :
    lazy ν (Prod.fst <$> (aside ν' q).serve (fun c (_ : Unit) => (·, ()) <$> ans c) ()) (fun _ => none) =
      lazy (joint ν ν') (q.via (alongside ans)) fun _ => none := by
  rw [serve_unit, aside, via_map, keeps_beside]
  refine (Common.moved _ _ _ _ _ _ _ _ _ _).trans ?_
  congr 1
  all_goals (funext z; cases z <;> rfl)
theorem map_decide (p : PMF Prop) : p.map (fun a : Prop => decide a) true = p True := by
  rw [PMF.map_apply, tsum_eq_single True]
  · simp
  · intro a ha
    have : ¬ a := fun h => ha (eq_true h)
    simp [this]
theorem unif_fst {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] : (unif (A × B)).map Prod.fst = unif A :=
  ext_mean fun g => by rw [mean_map, mean_unif_prod]; simp only [mean_const]

/-! ## The sampled code calls cells and pads through the part g alone -/
def cellOrPad : Bytes ⊕ Own G → Bool | .inr (.g (.commit ..)) => true | .inr (.pad ..) => true | _ => false
theorem quiet_pair {σ : Type} (m : Mem G) (i j x) : ACalls cellOrPad (byPair (σ := σ) (V := fun _ : Bytes => Out) m i j x) 0 := by
  refine .up ?_
  split <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem quiet_base {σ : Type} (m : Mem G) (k g s) : ACalls cellOrPad (baseOf (σ := σ) (V := fun _ : Bytes => Out) m k g s) 0 :=
  bind0 (each0 fun _ => .ite _ (quiet_pair _ _ _ _) (.pure _)) fun _ => .pure _
theorem quiet_turns {σ : Type} (k : Key G) : ACalls cellOrPad (turnsOf (σ := σ) (V := fun _ : Bytes => Out) k) 0 :=
  .map (.up (p := own (.g (.turn k.kid))) ⟨le_rfl, fun _ => trivial⟩) _
theorem quiet_sampled (A : Mat) : Quiet cellOrPad (sampled (G := G) A false) where
  f _ _ := ⟨le_rfl, fun _ => trivial⟩
  offer _ _ _ := bind0 (bind0 (.sample _) fun _ => bind0 (.modify _) fun _ => .pure _) fun _ =>
    bind0 (bind0 (each0 fun _ => .ite _ (quiet_pair _ _ _ _) (.sample _)) fun _ => bind0 (.modify _) fun _ => .pure _)
      fun _ => .pure _
  «open» _ _ _ := bind0 (.sample _) fun _ => bind0 (.sample _) fun _ => bind0 (.modify _) fun _ => .pure _
  keep _ _ _ _ _ _ := bind0 (quiet_base _ _ _ _) fun _ => bind0 (.modify _) fun _ => quiet_pair _ _ _ _
  enter _ _ _ _ _ _ _ := bind0 (quiet_base _ _ _ _) fun _ => bind0 .get fun _ => bind0 (quiet_pair _ _ _ _) fun _ =>
    bind0 (.test _) fun _ => bind0 (.modify _) fun _ => .sample _
  commit _ _ := bind0 (.sample _) fun _ => bind0 (.modify _) fun _ => .pure _
  reveal _ _ _ _ _ := bind0 (.sample _) fun _ => bind0 (.sample _) fun _ => bind0 (.modify _) fun _ => .pure _
  answer _ _ _ _ _ _ _ _ := bind0 (each0 fun _ => .ite _ (quiet_pair _ _ _ _) (.pure _)) fun _ =>
    bind0 (quiet_turns _) fun _ => bind0 .get fun _ =>
      .ite _ (.pure _) (bind0 (.sample _) fun _ => bind0 (.set _) fun _ => .pure _)
  give _ _ _ _ := quiet_pair _ _ _ _
  take _ _ _ _ _ := bind0 (quiet_pair _ _ _ _) fun _ => .pure _

/-! ## The relay -/
abbrev Spot (G : Setting) := Label G × Seed
abbrev PadAt (G : Setting) : Label G → Type := fun _ => Cover
abbrev Asked (G : Setting) : Probe (Spot G) → Type := fun c => Dig × PadAt G (Prod.fst c.point)
def asking : (x : GIn G) → Mid G → Prog (Probe (Spot G) ⊕ Bytes ⊕ Own G) (Two (Asked G) (Plain G)) x.Ans
  | .commit st sd, K => (K.cells (st, sd)).elim (call (Sum.inl (Probe.ask (st, sd)))) pure
  | x, _ => call (Sum.inr (Sum.inr (Own.g x)))
def factoring (A : Mat) : Code G (Mid G) (Two (Asked G) (Plain G)) :=
  { (guard (sampled A false)).via fun z => call (Sum.inr z) with g := asking }
theorem quiet_factoring {o : Probe (Spot G) ⊕ Bytes ⊕ Own G → Bool} {o₀ : Bytes ⊕ Own G → Bool} (A : Mat)
    (h₀ : Quiet o₀ (guard (sampled (G := G) A false))) (h : ∀ z, o₀ z = false → o (.inr z) = false) :
    Quiet o (factoring A) :=
  have := h₀.via (ρ := fun z => call (R := Two (Asked G) (Plain G)) (Sum.inr z)) (o' := o)
    fun z hz => ⟨by simp [h z hz], fun _ => trivial⟩
  ⟨this.f, this.offer, this.open, this.keep, this.enter, this.commit, this.reveal, this.answer, this.give, this.take⟩
theorem calls_factoring (start W) (𝒜 : Attacker G) :
    Law.Calls (Sum.elim (fun _ => false) cellOrPad) (game factoring start W 𝒜) 0 := by
  refine calls_game (fun A => quiet_factoring A (quiet_sampled A).guard fun _ h => h) (fun A x K => ?_) start W 𝒜
  cases x with
  | commit st sd =>
    show Law.Calls _ (asking (.commit st sd) K) 0
    rw [asking]
    cases K.cells (st, sd) with
    | none => exact ⟨le_rfl, fun _ => trivial⟩
    | some v => trivial
  | _ => exact ⟨le_rfl, fun _ => trivial⟩
/-- Two codes are equal if their parts g are, and all other parts. -/
theorem code_ext {Q σ : Type} {R : Q → Type} {c c' : Code G σ R} (h : c.g = c'.g) (rest : c = { c' with g := c.g }) :
    c = c' := rest.trans (by rw [h])
/-- The probability in a world of SmallRange is that of the code whose part g reads that world's answers at their new names. -/
theorem chance_renamed (ν : (z : Z) → PMF (V z)) (ans : (c : Probe (Spot G)) → Prog Z V (Asked G c))
    (e : Z → Bytes ⊕ Own G) (m : (z : Z) → Plain G (e z) → V z) (inj : Injective e) (far : ∀ z, cellOrPad (e z) = true)
    (laws : ∀ z, (plainLaw (e z)).map (m z) = ν z) (c : Mat → MidCode G)
    (same : ∀ A, c A = { guard (sampled A false) with g := (c A).g })
    (cell : ∀ A st sd K, (c A).g (.commit st sd) K =
      (K.cells (st, sd)).elim ((ans (.ask (st, sd))).via fun z => m z <$> call (e z)) pure)
    (other : ∀ A x K, cellOrPad (.inr (.g x)) = false → (c A).g x K = own (.g x)) (start W) (𝒜 : Attacker G) :
    lazy ν (Prod.fst <$> (aside plainLaw ((fun p : Prop => decide p) <$> game factoring start W 𝒜)).serve
      (fun c (_ : Unit) => (·, ()) <$> ans c) ()) (fun _ => none) true = chance (game c start W 𝒜) := by
  let e' : Z ⊕ Bytes ⊕ Own G → Bytes ⊕ Own G := Sum.elim e id
  let m' : (z : Z ⊕ Bytes ⊕ Own G) → Plain G (e' z) → Two V (Plain G) z := fun | .inl z => m z | .inr _ => id
  rw [lazy_beside, via_map, lazy_map, map_decide, chance,
    ← lazy_renamed_on (ν' := plainLaw) e' m' (Sum.elim (fun _ => false) cellOrPad) ?_ ?_ _ (fun _ => none) (fun _ => none)
      (calls_via_zero (ρ := alongside ans) ?_ (calls_factoring start W 𝒜)) fun _ _ => rfl, via_via, game_via]
  · refine congrArg (fun c => lazy plainLaw (game c start W 𝒜) (fun _ => none) True) (funext fun A => ?_)
    have side : (guard (sampled A false)).via (fun z => (call (R := Two (Asked G) (Plain G)) (Sum.inr z)).via
        fun x => (alongside ans x).via fun z => m' z <$> call (e' z)) = guard (sampled (G := G) A false) :=
      code_via_self _
    rw [← code_via_via] at side
    rw [same A, ← side]
    refine code_ext (funext fun x => funext fun K => ?_) rfl
    cases x with
    | commit st sd =>
      show (asking (.commit st sd) K).via _ = (c A).g (.commit st sd) K
      rw [cell, asking]
      cases K.cells (st, sd) with
      | none => exact (via_call ..).trans (via_via ..)
      | some v => rfl
    | _ => exact (other A _ K rfl).symm
  · rintro (z | z) (y | y) hz hy u
    · exact congrArg _ (inj u)
    · exact absurd ((congrArg cellOrPad u).symm.trans (far z)) (ne_true_of_eq_false hy)
    · exact absurd ((congrArg cellOrPad u).trans (far y)) (ne_true_of_eq_false hz)
    · exact congrArg _ u
  · rintro (z | z) _
    · exact laws z
    · exact PMF.map_id _
  · rintro (c | z) h
    · exact calls_via_zero (o := fun _ => false) (ρ := fun z => call (R := Two V (Plain G)) (Sum.inl z))
        (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (calls_false _)
    · exact ⟨by simpa using h, fun _ => trivial⟩

/-! ## The two worlds -/
theorem world_whole (start W) (𝒜 : Attacker G) :
    SmallRange.chance (Z := PadAt G) Prod.fst false (aside plainLaw ((fun p : Prop => decide p) <$> game factoring start W 𝒜)) =
      (chance (game (fun A => guard (sampled A false)) start W 𝒜)).toReal := by
  refine congrArg ENNReal.toReal (chance_renamed (V := fun x : Spot G => Dig × PadAt G x.1) _ (fun c => call c.point)
    (fun x => .inr (.g (.commit x.1 x.2))) (fun _ => id) ?_ (fun _ => rfl) (fun _ => PMF.map_id _) _ (fun _ => rfl)
    (fun _ _ _ _ => rfl) (fun A x K h => ?_) start W 𝒜)
  · rintro ⟨_, _⟩ ⟨_, _⟩ u; cases u; rfl
  · cases x <;> first | rfl | cases h
def cellName : Spot G ⊕ Label G × Dig → Bytes ⊕ Own G
  | .inl x => .inr (.g (.commit x.1 x.2)) | .inr c => .inr (.pad c.1 c.2)
def cellValue : (z : Spot G ⊕ Label G × Dig) → Plain G (cellName z) → SmallRange.Cell (Spot G) Dig (PadAt G) z
  | .inl _ => Prod.fst | .inr _ => id
theorem world_split (start W) (𝒜 : Attacker G) :
    SmallRange.chance (Z := PadAt G) Prod.fst true (aside plainLaw ((fun p : Prop => decide p) <$> game factoring start W 𝒜)) =
      (chance (game (fun A => guard (sampled A true)) start W 𝒜)).toReal := by
  refine congrArg ENNReal.toReal (chance_renamed _ (fun c => SmallRange.factored Prod.fst c.point) cellName cellValue ?_ ?_ ?_ _
    (fun _ => rfl) (fun _ _ _ _ => rfl) (fun A x K h => ?_) start W 𝒜)
  · rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) u <;> cases u <;> rfl
  · rintro (_ | _) <;> rfl
  · rintro (_ | _)
    · exact unif_fst
    · exact PMF.map_id _
  · cases x <;> first | rfl | cases h
theorem card_dig : 2 ^ 512 ≤ Fintype.card Dig := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
theorem asking_plain {a : Probe (Spot G) → Bool} (ha : ∀ x, a (.ask x) = true) (x : GIn G) (K : Mid G) :
    Law.Plain (Sum.elim a fun _ => true) (asking x K) 1 ∧
      Law.Calls (Sum.elim (fun _ => true) fun _ => false) (asking x K) 1 := by
  cases x with
  | commit st sd =>
    rw [asking]
    cases K.cells (st, sd) with
    | none => exact ⟨⟨ha _, Nat.one_pos, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
    | some v => exact ⟨trivial, trivial⟩
  | _ => exact ⟨⟨rfl, Nat.one_pos, fun _ => trivial⟩, Nat.zero_le _, fun _ => trivial⟩
end Flurry.Factored
namespace Flurry
open Classical Common Factored in
theorem factors (h : Relays) : Factors := by
  intro G E 𝒜 qS qD v x e hS hR
  obtain ⟨run, fits⟩ := h G _ _ _ (Asked G) _ plainLaw factoring (pure (.empty 0)) (fun f ok _ m K => K.Good ∧ E f ok m) 𝒜
  have near := (hR (Spot G) (Label G) Dig (PadAt G) Prod.fst (relay plainLaw factoring _ _) card_dig
    (fits _ _ 1 qS qD v hS fun A => ?_)).2
  · rwa [run, world_whole, world_split] at near
  exact ⟨fun y K => (asking_plain (fun _ => rfl) y K).1, fun y K => ⟨rfl, Nat.one_pos, fun _ => trivial⟩,
    fun y K => ⟨Nat.zero_le _, fun _ => trivial⟩, fun rho y s _ => Law.calls_mono
      (calls_step (quiet_factoring A (quiet_false _) fun _ _ => rfl) (fun y K => (asking_plain (a := fun _ => true) (fun _ => rfl) y K).2) rho A y s) (by omega)⟩
end Flurry
