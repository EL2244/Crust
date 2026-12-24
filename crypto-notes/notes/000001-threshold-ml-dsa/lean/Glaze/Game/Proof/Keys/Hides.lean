import Glaze.Game.Proof.Keys.HidesCore
import Glaze.Game.Proof.Keys.HidesSteps
import Glaze.Game.Proof.Keys.Kept
import MoulinUnaided.Proof.Joined.Counts
/-! # Pair keys stay hidden in both forms -/
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Classical Function JointTest OnEngine Seeding
open Finset hiding image
open Moulin.Engine (Top)
open MoulinUnaided.Joined (serve_calls via_calls)
open scoped ENNReal

section Tools
variable {Q O Z α β u : Type} {R : Q → Type} {RO : O → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
theorem Tw.eq_map {mv : Q → Q} (e : ∀ x, mv x = x) {φ : α → β} {p : Prog Q R α} {p' : Prog Q R β}
    (c : Tw (.of R mv) (fun r r' => r' = φ r) p p') : p' = φ <$> p := by
  obtain rfl : mv = id := funext e
  induction c with
  | ret c => exact congrArg Prog.ret c
  | draw l _ ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x _ ih => exact congrArg (Prog.ask x) (funext fun r => ih r r .rfl)
theorem tw_keeps {mv : O → O} {Rel : α → β → Prop} {p : Prog (O ⊕ Z) (Two RO V) α} {p' : Prog (O ⊕ Z) (Two RO V) β}
    (c : Tw (.of _ (Sum.map mv id)) Rel p p') (T : Tab V) :
    Tw (.of RO mv) (fun r r' => Rel r.1 r'.1 ∧ r.2 = r'.2) (p.serve (keeps ν) T) (p'.serve (keeps ν) T) := by
  refine c.serve (S := Eq) ?_ rfl
  rintro (z | z) T _ rfl
  · exact Tw.ask (ρ := .of RO mv) z fun _ _ h => .ret ⟨h, rfl⟩
  · show Tw _ _ (keeps ν (.inr z) T) (keeps ν (.inr z) T)
    simp only [keeps]
    cases T z
    exacts [Tw.maps (.sample _) fun _ => ⟨.rfl, rfl⟩, .pure ⟨.rfl, rfl⟩]
/-- A run reads the table of its private oracles at its calls of them alone. -/
theorem blind_keeps {ε : ℝ≥0∞} (H : (x : O) → u → PMF (RO x × u)) {p : Prog (O ⊕ Z) (Two RO V) α} {m : ℕ} (hp : Law.Calls Sum.isRight p m)
    {φ : α → ℝ≥0∞} (h : ∀ a, φ a ≤ 1) (s : u) : Blind ε m fun T => mean (lawWith H (p.serve (keeps ν) T) s) fun r => φ r.1.1 := by
  induction p generalizing m s with
  | ret a => simpa only [Prog.serve, lawWith, mean_pure] using Blind.const (h a)
  | draw l k ih => simpa only [Prog.serve, lawWith, mean_bind] using Blind.draw l fun b hb => ih b (hp b hb) s
  | ask x k ih =>
    have e (T) : (Prog.ask x k).serve (keeps ν) T = keeps ν x T >>= fun r => (k r.1).serve (keeps ν) r.2 := rfl
    simp only [e, mean_lawWith_seq]
    rcases x with y | z
    · simpa only [keeps, mean_lawWith_map, lawWith_call] using Blind.draw (H y s) fun r _ => ih r.1 (m := m) (hp.2 r.1) r.2
    · have l : 1 ≤ m := hp.1
      have e (T : Tab V) : keeps (V := RO) ν (.inr z) T = (T z).elim ((fun v => (v, update T z (some v))) <$> sample (ν z)) fun v => pure (v, T) := by
        simp only [keeps]; cases T z <;> rfl
      simpa only [e, mean_cell] using (Blind.read (ν := ν) z fun v => ih v (hp.2 v) s).mono (m := m) (by
        simp only [Sum.isRight_inr, Bool.toNat_true]; omega)
end Tools

/-! ## The game around the protocol -/
section Around
variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R : ℕ} (rk : P.S.State → P.S.State)
/-- The state of the game with all states of parties changed. -/
def rekeyed (w : ((rest C R M).after layout).σ) : ((rest C R M).after layout).σ := ({ w.1 with state := fun i => rk (w.1.state i) }, w.2)
def isOracle : Top (rest C R M).face → Bool := (· matches .base (.inl (.oracle _)))
theorem oracle_of {x : Top (rest C R M).face} (o : isOracle x) : ∃ z, x = .base (.inl (.oracle z)) := by
  rcases x with ((z | _ | _ | _) | _) | _ | _ <;> first | exact ⟨_, rfl⟩ | exact absurd o Bool.false_ne_true
variable {rk}
theorem store_rekeyed (id t x) (g : Config P.scheme) : store (C := C) (R := R) id t x { g with state := fun i => rk (g.state i) } =
    { store id t x g with state := fun i => rk ((store id t x g).state i) } := by
  unfold store; dsimp only; split <;> rfl
attribute [local irreducible] layout store in
theorem tw_around {mv : P.O → P.O} (step : ∀ i run x c s, Tw (.of _ (Sum.map mv id)) (fun r r' => r' = (r.1, rk r.2))
    (P.step i run x c s) (P.step i run x c (rk s))) (x) (hx : ¬ isOracle x) (w) :
    Tw (.of P.RO mv) (fun r r' => r' = (r.1, rekeyed rk r.2)) (((rest C R M).after layout).around x w) (((rest C R M).after layout).around x (rekeyed rk w)) := by
  have hand (v e) : Tw (.of P.RO mv) (fun r r' => r' = (r.1, rekeyed rk r.2)) ((rest C R M).handOver v e w) ((rest C R M).handOver v e (rekeyed rk w)) :=
    .ite (.ret (congrArg (fun g => (some (), g, w.2)) (store_rekeyed ..))) (.pure rfl)
  rcases x with ((z | ⟨i, run, y⟩ | _ | _) | ⟨_ | v, _ | _⟩) | _ | _
  · exact absurd rfl hx
  · refine Tw.map (Rel := fun r r' => r' = (r.1, { r.2 with state := fun i => rk (r.2.state i) })) (.ite (Tw.then_ (.sample _) fun c => Tw.bind
      (Tw.serve (S := Eq) ?_ (step i run y c _) rfl) ?_) (.pure rfl)) fun _ _ h => h ▸ rfl
    · rintro (z | z) s _ rfl
      · exact Tw.ask (ρ := .of P.RO mv) z fun _ _ h => .ret ⟨h, rfl⟩
      · exact (Tw.sample _).mono fun _ _ e => e ▸ ⟨.rfl, rfl⟩
    · rintro ⟨⟨a, s⟩, z⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
      refine .pure (Prod.ext rfl ?_)
      dsimp only [rekeyed]
      congr 1
      exact funext fun j => (@Function.apply_update _ (fun _ _ => propDecidable _) _ _ (fun _ => rk) w.1.state i s j).symm
  · exact .pure rfl
  · exact .pure rfl
  · exact .ite (Tw.maps (.sample _) fun _ => rfl) (.pure rfl)
  · exact .pure rfl
  · exact .pure rfl
  · exact .ite (Tw.then_ (.sample _) fun _ => hand ..) (.pure rfl)
  · exact Tw.maps (.sample _) fun _ => rfl
  · exact hand ..
attribute [local irreducible] layout store in
theorem calls_around {o : P.O → Bool} (step : ∀ i run x c s, Law.Calls (Sum.elim o fun _ => false) (P.step i run x c s) 0) (x) (w) :
    Law.Calls o (((rest C R M).after layout).around x w) (isOracle x).toNat := by
  have hand (v e) : Law.Calls o ((rest C R M).handOver v e w) 0 := by unfold MoulinUnaided.Engine.Rest.handOver; split <;> trivial
  rcases x with ((z | ⟨i, run, y⟩ | _ | _) | ⟨_ | v, _ | _⟩) | _ | _
  · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  · refine Law.calls_map.2 ?_
    show Law.Calls o (M.answer (.step i run y) w.1) 0
    rw [Model.answer]
    split
    · intro c _
      refine calls_le (n := 0) (m := 0) (p := Prog.serve _ (P.step i run y c _) _) (serve_calls ?_ (step ..) _) (fun _ => trivial) le_rfl
      rintro (z | z) s
      exacts [⟨le_rfl, fun _ => trivial⟩, fun _ _ => trivial]
    · trivial
  · trivial
  · trivial
  · simp only [Moulin.Engine.After.around, MoulinUnaided.Engine.Rest.after, MoulinUnaided.Engine.Rest.functionality]; split
    exacts [fun _ _ => trivial, trivial]
  · trivial
  · trivial
  · simp only [Moulin.Engine.After.around, MoulinUnaided.Engine.Rest.after, MoulinUnaided.Engine.Rest.functionality]; split
    exacts [fun _ _ => hand .., trivial]
  · exact fun _ _ => trivial
  · exact hand ..
end Around

/-! ## A dealer on seeds -/
section Sown
variable {Γ : Setting} {O : Type} {RO : O → Type} {ν₀ : (z : O) → PMF (RO z)} (ν : (z : O ⊕ Ora₄ Γ.ρ) → PMF (Two RO Ora₄.Ans z))
  (S : Scheme (types Γ) (O ⊕ Ora₄ Γ.ρ) (Two RO Ora₄.Ans)) (mk : (scheme₃ Γ).State → SeedList Γ.ρ → S.State)
  (step : Party Γ.ρ → ℕ → Command (types Γ) ⊕ S.In → S.Coins → S.State →
    Prog ((O ⊕ Ora₄ Γ.ρ) ⊕ Ask₃ Γ) (Two (Two RO Ora₄.Ans) (·.1.Ans)) ((S.Out × List (Note (types Γ))) × S.State)) (oneKey : Bool) (d : ℕ)
/-- A protocol whose dealer reads seeds. -/
abbrev sown : Above Γ := ⟨ν, S, ((fun x => (x.1, fun i => mk (x.2.1 i).1 (x.2.1 i).2, x.2.2)) <$> setup₄ Γ oneKey d).via
  fun z => call (R := Two RO Ora₄.Ans) (.inr z), step⟩
/-- The event of `Hides`, for the keys `p`. -/
def Seen (C : Finset (Party Γ.ρ)) (h : ℕ) (p : Party Γ.ρ → Party Γ.ρ → B32) (X : Set B32) : Prop :=
  ∃ i ∉ C, ∃ j ∉ C, i < j ∧ (X.encard ≤ h ∧ p i j ∈ X ∨ ∃ i' ∉ C, ∃ j' ∉ C, i' < j' ∧ (i, j) ≠ (i', j') ∧ p i j = p i' j')
variable {ν S mk step oneKey d}
attribute [local irreducible] layout store in
theorem hides_sown (κ : Keying ν₀) (e₁ : ∀ z, ν (.inl z) = ν₀ z) (e₂ : ∀ z, ν (.inr z) = z.law) {pair : S.State → Party Γ.ρ → B32}
    {rk : (B32 → B32) → S.State → S.State} {er : S.State → S.State} (hp : ∀ st l, pair (mk st l) = st.1.1.2.2.pair)
    (hr : ∀ f st l, rk f (mk st l) = mk (rk₂ f st.1, st.2) l) (he : ∀ st l, er (mk st l) = mk st fun _ => none)
    (tw : ∀ f i run x c s, Tw (.of _ (Sum.map (Sum.map (κ.mv f) id) id)) (fun r r' => r' = (r.1, rk f r.2)) (step i run x c s) (step i run x c (rk f s)))
    (te : ∀ i run x c s, Tw (.of _ (Sum.map id id)) (fun r r' => r' = (r.1, er r.2)) (step i run x c s) (step i run x c (er s)))
    (free : ∀ i run x c s, Law.Calls (Sum.elim Sum.isRight fun _ => false) (step i run x c s) 0)
    (M : Model (sown ν S mk step oneKey d).scheme) (n : Numbers) (h : ℕ) (C : Finset (Party Γ.ρ)) (R : ℕ) (row : Γ.ρ ∈ rows) (sound : Γ.Δ.Sound n.R)
    (few : #C < Γ.ρ.T) : Hides (sown ν S mk step oneKey d) M C R pair n.q h (Γ.ρ.N ^ 2 * (n.q + h + Γ.ρ.N ^ 2) / 2 ^ 256 + seedLoss n d Γ.ρ.N) := by
  intro B calls
  let K := (rest C R M).after layout
  let inp (x : Begin Γ) (s : Party Γ.ρ → SeedList Γ.ρ) : (rest C R M).I := (x.1, fun i => if i ∈ C then some (mk (x.2.1 i) (s i)) else none)
  let cfg (x : Begin Γ) (s : Party Γ.ρ → SeedList Γ.ρ) : K.σ := (⟨⟨x.1, C.toList.map .corrupt⟩, fun i => mk (x.2.1 i) (s i), x.2.2⟩, [])
  let F (x : Begin Γ) (s : Party Γ.ρ → SeedList Γ.ρ) (T : Tab (Ora₄.Ans (ρ := Γ.ρ))) : ℝ≥0∞ :=
    mean (lawWith (ro ν₀) (((B (inp x s)).serve K.around (cfg x s)).serve (keeps Ora₄.law) T) fun _ => none) fun r =>
      ind (Seen C h (fun i => (x.2.1 i).1.1.2.2.pair) r.1.1.1)
  have same {f : S.State → S.State} (z) (w : K.σ) : K.around (.base (.inl (.oracle z))) (rekeyed f w) =
      (fun r => (r.1, rekeyed f r.2)) <$> K.around (.base (.inl (.oracle z))) w := rfl
  have erase (x : Top (rest C R M).face) (w : K.σ) : (fun r => (r.1, rekeyed er r.2)) <$> K.around x w = K.around x (rekeyed er w) := by
    by_cases o : isOracle x
    · obtain ⟨z, rfl⟩ := oracle_of o
      exact (same ..).symm
    · exact (Tw.eq_map (fun _ => rfl) (tw_around (P := sown ν S mk step oneKey d) (mv := id) te x o w)).symm
  have bare (x s T) : F x s T = mean (lawWith (ro ν₀) (((B (inp x s)).serve K.around (cfg x fun _ _ => none)).serve (keeps Ora₄.law) T) fun _ => none)
      fun r => ind (Seen C h (fun i => (x.2.1 i).1.1.2.2.pair) r.1.1.1) := by
    have : cfg x (fun _ _ => none) = rekeyed er (cfg x s) := by simp only [cfg, rekeyed, he]; rfl
    have e := serve_abs (fun w : K.σ => rekeyed (M := M) er w) erase (B (inp x s)) (cfg x s)
    rw [this]
    erw [← e, serve_map, mean_lawWith_map]
  have l : Seeding.Later C n.q F := ⟨fun x s => blind_keeps (φ := fun a => ind (Seen C h (fun i => (x.2.1 i).1.1.2.2.pair) a.1)) _
      (serve_calls (calls_around (P := sown ν S mk step oneKey d) free) (calls _) _) (fun _ => ind_le_one _) _, fun x s s' e => funext fun T => by
    rw [bare, bare, show inp x s = inp x s' from Prod.ext rfl (funext fun i => by
      dsimp only [inp]; split; exacts [by rw [e i ‹_›], rfl])]⟩
  have fin {E : Set (Deal Γ.ρ)} : (deal Γ.ρ).toOuterMeasure E ≠ ⊤ := (mean_ind ..).symm.trans_ne (mean_ind_ne_top _ (· ∈ E))
  have fin' := fin (E := {d | ¬ Γ.Δ.pass d})
  have rate := sound.rate
  have pos : 0 < n.R := by
    by_contra z
    nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d})) (neg_nonneg.2 (not_lt.1 z))]
  have rest' : ((deal Γ.ρ).toOuterMeasure {d | ¬ Γ.Δ.pass d}).toReal = 1 - 1 / n.R := by
    rw [eq_div_of_mul_eq pos.ne' rate |>.symm]; exact toReal_event_compl _ {d | Γ.Δ.pass d}
  have rate' : (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d} * .ofReal n.R = 1 := by
    rw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, rate, ENNReal.ofReal_one]
  have := loop_le l (lacks row (by omega)) (lacks row (by simp)) (oneKey := oneKey) rate' d d le_rfl
  have size : 0 < Γ.ρ.N ∧ Γ.ρ.N ≤ 256 := (by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.N ∧ ρ.N ≤ 256) _ row
  let enc : Party Γ.ρ × Party Γ.ρ ↪ B32 := ⟨fun e k => if k = 0 then e.1.castLE size.2 else e.2.castLE size.2, fun a b c =>
    Prod.ext (by simpa using congrFun c 0) (by simpa using congrFun c 1)⟩
  have ideal : mean (given (deal Γ.ρ) Γ.Δ.pass) (made F oneKey C) ≤ (Γ.ρ.N ^ 2 * (n.q + h + Γ.ρ.N ^ 2) : ℕ) / 2 ^ 256 := by
    refine mean_le _ fun dl _ => ?_
    rw [made, mean_unif_prod]
    refine mean_le _ fun rho _ => (mean_comm ..).trans_le (mean_le _ fun A _ => (mean_comm ..).trans_le (mean_le _ fun a _ => ?_))
    dsimp only
    generalize Game.written oneKey C (rho, A) _ a.2.1 a.2.2.2 = T
    let H (x : Top (rest C R M).face) (u : K.σ × Tab (Ora₄.Ans (ρ := Γ.ρ))) :=
      (fun r => (r.1.1, r.1.2, r.2)) <$> (K.around x u.1).serve (keeps (V := RO) Ora₄.law) u.2
    refine le_trans (mean_mono _ fun k _ => ?_) ((hidden (H := H) (o := isOracle) κ (fun i j => i ∉ C ∧ j ∉ C ∧ i < j)
      (rk := fun f u => (rekeyed (rk f) u.1, u.2)) enc (⟨0, size.1⟩, ⟨0, size.1⟩) (fun c => lt_irrefl _ c.2.2) ?_ ?_ ?_
      (fun k => (cfg (begin dl (rho, A) k) fun _ _ => none, T)) ?_ (fun k => B (inp (begin dl (rho, A) k) (handed oneKey a.2.1))) ?_
      (fun _ => calls _) h).trans_eq (by rw [Fintype.card_fin]))
    · rw [bare]
      erw [serve_serve_pair, mean_lawWith_map]
      refine mean_mono _ fun r _ => ind_mono fun ⟨i, hi, j, hj, lt, c⟩ => ⟨i, j, ⟨hi, hj, lt⟩, ?_⟩
      have e {i j : Party Γ.ρ} (lt : i < j) : ((begin dl (rho, A) k).2.1 i).1.1.2.2.pair j = k i j := by
        simp only [begin, dealt, min_eq_left lt.le, max_eq_right lt.le]
      exact c.imp (fun c => ⟨c.1, e lt ▸ c.2⟩) fun ⟨i', _, j', _, lt', ne, c⟩ => ⟨i', j', ne, (e lt).symm.trans (c.trans (e lt'))⟩
    · intro x u o
      obtain ⟨z, rfl⟩ := oracle_of o
      refine Law.calls_map.2 (serve_calls (c := fun _ => true) (n := 1) (p := K.around (.base (.inl (.oracle z))) u.1) (fun y t => ?_)
        (by exact ⟨le_rfl, fun _ => trivial⟩) _)
      rcases y with y | y
      · exact ⟨le_rfl, fun _ => trivial⟩
      · simp only [keeps]; split
        exacts [trivial, fun _ _ => trivial]
    · intro f x u o
      obtain ⟨z, rfl⟩ := oracle_of o
      dsimp only [H]
      erw [same z u.1]
      generalize K.around _ u.1 = p
      erw [serve_map, Functor.map_map, Functor.map_map]
    · exact fun f x u o => (tw_keeps (tw_around (P := sown ν S mk step oneKey d) (tw f) x o u.1) u.2).map fun _ _ c => by
        rw [c.1, c.2]; exact ⟨rfl, rfl⟩
    · exact fun f k => Prod.ext (by simp only [cfg, rekeyed, hr]; rfl) rfl
    · refine fun k k' e => congrArg B (Prod.ext rfl (funext fun i => ?_))
      dsimp only [inp]
      split
      · next m =>
        have : (fun l => k (min i l) (max i l)) = fun l => k' (min i l) (max i l) := funext fun l => e _ _ fun c => by
          rcases le_total i l with u | u
          · exact c.1 (by rwa [min_eq_left u])
          · exact c.2.1 (by rwa [max_eq_left u])
        simp only [begin, dealt, this]
      · rfl
  have real (p : Prog _ (Two RO Ora₄.Ans) Prop) : (Env.random ν).law p = (Env.random ν₀).law (aside Ora₄.law p) := by
    refine (Env.law_random ..).trans (.trans ?_ ((Env.law_random ..).trans (ExpandA.Swap.lazy_aside ν₀ Ora₄.law p)).symm)
    exact congrArg (lazy · p fun _ => none) (funext fun | .inl z => e₁ z | .inr z => e₂ z)
  rw [Env.Pr]
  erw [real]
  refine (toReal_le_add (by finiteness) (by finiteness) (le_of_eq_of_le ?_ (this.trans (add_le_add ideal le_rfl)))).trans (le_of_eq ?_)
  · let go (x : (types Γ).Pub × (Party Γ.ρ → (scheme₃ Γ).State × SeedList Γ.ρ) × Ideal Γ) : Prog _ (Two RO Ora₄.Ans) Prop :=
      (fun r => Seen C h (fun i => (x.2.1 i).1.1.1.2.2.pair) r.1) <$> (B (inp (x.1, fun i => (x.2.1 i).1, x.2.2) fun i => (x.2.1 i).2)).serve K.around
        (cfg (x.1, fun i => (x.2.1 i).1, x.2.2) fun i => (x.2.1 i).2)
    refine (congrArg (fun p => (Env.random ν₀).law (aside Ora₄.law p) True) (a₂ := ((setup₄ Γ oneKey d).via
      fun z => call (R := Two RO Ora₄.Ans) (.inr z)) >>= go) ?_).trans ?_
    · refine (_root_.bind_map_left ..).trans ((_root_.bind_map_left ..).trans ?_)
      refine (congrArg (· >>= _) (Common.via_map ..)).trans ((_root_.bind_map_left ..).trans (congrArg _ (funext fun x => ?_)))
      simp only [hp]; rfl
    rw [Env.law_true, aside]
    refine (mean_pure ..).trans ?_
    erw [mean_lawWith_map, serve_seq, mean_lawWith_seq, keeps_right]
    simp only [go, serve_map, mean_lawWith_map]
    simp only [setup₄, mean_lawWith_seq, mean_lawWith_pure, ora₄, lawWith_call]
    exact mean_congr _ fun r _ => mean_congr _ fun y _ => mean_lawWith_map ..
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow, rest', seedLoss]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal pos.le, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, div_eq_mul_inv, inv_pow]
  push_cast; rfl
end Sown

/-! ## The two forms -/
variable {Γ : Setting}
def keyOf : (glaze Γ).O → Option B32
  | .inr (.inl (.inl (.mask k ..))) | .inr (.inl (.inr (.pads k ..))) | .inr (.inl (.inr (.checkPad k ..))) => some k | _ => none
def keying (Γ : Setting) : Keying (glaze Γ).ν where
  key := keyOf
  mv := mvO
  same f := by rintro (_ | (z | z) | _) <;> first | rfl | (cases z <;> rfl)
  law f := by
    rintro (_ | (z | z) | _) <;> first
      | exact (Coupled.refl _).mono (fun _ _ => heq_of_eq) le_rfl le_rfl
      | (cases z <;> exact (Coupled.refl _).mono (fun _ _ => heq_of_eq) le_rfl le_rfl)
  key_mv f := by rintro (_ | (z | z) | _) <;> first | rfl | (cases z <;> rfl)
  inj f := by
    rintro (_ | (z | z) | _) (_ | (z' | z') | _) <;> (try cases z) <;> (try cases z') <;> simp +contextual [mvO, mvA, mvB, keyOf]
  mv_id := by rintro (_ | (z | z) | _) <;> first | rfl | (cases z <;> rfl)
  ext f g := by rintro (_ | (z | z) | _) <;> (try cases z) <;> simp +contextual [mvO, mvA, mvB, keyOf]
/-- Further oracles, whose points hold no key. -/
def Keying.beside {O Z : Type} {RO : O → Type} {V : Z → Type} {ν : (z : O) → PMF (RO z)} (κ : Keying ν) (ν' : (z : O ⊕ Z) → PMF (Two RO V z))
    (e : ∀ z, ν' (.inl z) = ν z) : Keying ν' where
  key := Sum.elim κ.key fun _ => none
  mv f := Sum.map (κ.mv f) id
  same f | .inl z => κ.same f z | .inr _ => rfl
  law f
    | .inl z => (e _).symm ▸ (e _).symm ▸ κ.law f z
    | .inr _ => (Coupled.refl _).mono (fun _ _ => heq_of_eq) le_rfl le_rfl
  key_mv f | .inl z => κ.key_mv f z | .inr _ => rfl
  inj f
    | .inl z, .inl z', a, b => congrArg _ (κ.inj f z z' (Sum.inl.inj a) b)
    | .inr _, .inr _, a, _ => a
    | .inl _, .inr _, a, _ | .inr _, .inl _, a, _ => nomatch a
  mv_id | .inl z => congrArg _ (κ.mv_id z) | .inr _ => rfl
  ext f g | .inl z, a => congrArg _ (κ.ext f g z a) | .inr _, _ => rfl
section Lifts
variable {O Z A α β : Type} {RO : O → Type} {V : Z → Type} {RA : A → Type}
variable {g : (y : O ⊕ A) → Prog ((O ⊕ Z) ⊕ A) (Two (Two RO V) RA) (Two RO RA y)}
  (g₁ : ∀ y, g (.inl y) = call (R := Two (Two RO V) RA) (.inl (.inl y))) (g₂ : ∀ y, g (.inr y) = call (R := Two (Two RO V) RA) (.inr y))
include g₁ g₂ in
theorem tw_lifted {mv : O → O} {Rel : α → β → Prop} {p : Prog (O ⊕ A) (Two RO RA) α} {p' : Prog (O ⊕ A) (Two RO RA) β}
    (c : Tw (.of _ (Sum.map mv id)) Rel p p') : Tw (.of _ (Sum.map (Sum.map mv id) id)) Rel (p.via g) (p'.via g) :=
  c.via fun
    | .inl y => by
      show Tw _ _ (g (.inl y)) (g (.inl (mv y)))
      rw [g₁, g₁]; exact Tw.call (ρ := .of (Two (Two RO V) RA) (Sum.map (Sum.map mv id) id)) (.inl (.inl y))
    | .inr y => by
      show Tw _ _ (g (.inr y)) (g (.inr y))
      rw [g₂]; exact Tw.call (ρ := .of (Two (Two RO V) RA) (Sum.map (Sum.map mv id) id)) (.inr y)
theorem tw_self (p : Prog (O ⊕ A) (Two RO RA) α) : Tw (.of _ (Sum.map id id)) Eq p p := .kept (by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask x _ ih => exact ⟨by cases x <;> rfl, ih⟩)
include g₁ g₂ in
theorem free_lifted (p : Prog (O ⊕ A) (Two RO RA) α) : Law.Calls (Sum.elim Sum.isRight fun _ => false) (p.via g) 0 :=
  via_calls (c := fun _ => false) (by
    rintro (_ | _)
    · rw [g₁]; exact ⟨le_rfl, fun _ => trivial⟩
    · rw [g₂]; exact ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none _ 0).law
end Lifts
theorem hides_seeded (Γ : Setting) (D : Draws Γ.ρ Γ.R) (oneKey d) : (seeded D oneKey d).Hidden := fun n h C R Qr row sound few =>
  hides_sown (ν := (All.protocol D oneKey d).ν) (S := (All.protocol D oneKey d).S) (mk := fun st l => ((st, {}), l))
    (step := (All.protocol D oneKey d).step) (keying Γ) (fun _ => rfl) (fun _ => rfl) (rk := fun f s => (rk₃ D f s.1, s.2))
    (er := fun s => (s.1, fun _ => none)) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ run x c s => (tw_lifted (fun _ => rfl) (fun _ => rfl) (tw_step D run x c s.1)).map fun _ _ e => by rw [e]) (fun _ _ _ _ _ => (tw_self _).map fun _ _ e => e ▸ rfl)
    (fun _ _ _ _ _ => Law.calls_map.2 (free_lifted (fun _ => rfl) (fun _ => rfl) _)) (All.model D oneKey d n Qr) n h C R row sound few
theorem hides_streamed (Γ : Setting) (P : Routine Γ.ρ Γ.R) (N : Tapes P.draws) (oneKey d) : (streamed N oneKey d).Hidden :=
  fun n h C R Qr row sound few =>
  hides_sown (ν := (Streams.protocol N oneKey d).ν) (S := (Streams.protocol N oneKey d).S) (mk := fun st l => ((st, {}), l))
    (step := (Streams.protocol N oneKey d).step) ((keying Γ).beside (Streams.oracles N) fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (rk := fun f s => (rk₃ P.draws f s.1, s.2)) (er := fun s => (s.1, fun _ => none)) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ run x c s => (tw_lifted (fun _ => rfl) (fun _ => rfl) (tw_step₅ run x c s.1)).map fun _ _ e => by rw [e]) (fun _ _ _ _ _ => (tw_self _).map fun _ _ e => e ▸ rfl)
    (fun _ _ _ _ _ => Law.calls_map.2 (free_lifted (fun _ => rfl) (fun _ => rfl) _)) (Streams.seededModel N oneKey d n Qr) n h C R row sound few

end Glaze.Game.OnKeys
