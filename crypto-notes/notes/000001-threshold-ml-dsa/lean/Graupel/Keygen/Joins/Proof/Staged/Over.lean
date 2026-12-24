import Graupel.Keygen.Joins.Proof.Staged.Plan
import Common.OracleGames.Proof.Move
import Common.OracleGames.Proof.Relabel
/-! # The ideal key generation before a game with further oracles or a first draw, and hosts that stay below -/
noncomputable section
namespace Graupel.Keygen.Joins
open Classical Finset Function Common
open scoped ENNReal

/-! ## Hosts that stay below -/
section
variable {Q Q' σ σ' α β : Type} {R : Q → Type} {R' : Q' → Type}
theorem below_leaves {P : α → Prop} {p : Prog Q R α} (u : Leaves P p) {f f' : α → Prog Q R Prop} (e : ∀ a, P a → (f a).Below (f' a)) :
    (p >>= f).Below (p >>= f') := by
  induction p with
  | ret a => exact e a u
  | draw q k ih => exact Prog.Below.right (sample q) fun b => ih b (u b)
  | ask x k ih => exact Prog.Below.right (call x) fun r => ih r (u r)
theorem below_draw (l : PMF α) {f f' : α → Prog Q R Prop} (e : ∀ a ∈ l.support, (f a).Below (f' a)) :
    (sample l >>= f).Below (sample l >>= f') := fun σ h s => by
  simp only [lawWith_sample_seq, mean_bind]; exact mean_mono _ fun a m => e a m σ h s
theorem below_of {p p' q q' : Prog Q R Prop} (a : p.Same p') (b : q.Same q') (e : p'.Below q') : p.Below q :=
  (Prog.Below.of_same a).trans (e.trans (.of_same b.symm))
theorem below_false {p : Prog Q R α} {f : α → Prop} (no : ∀ a, ¬ f a) (q : Prog Q R Prop) : (f <$> p).Below q := fun σ h s => by
  rw [mean_lawWith_map]
  exact (mean_mono _ fun r _ => (ind_neg (no r.1)).le).trans ((mean_const ..).trans_le zero_le)
/-- Two hosts give the same answers and keep a relation between their states. -/
def Along (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (x : Q) → σ' → Prog Q' R' (R x × σ')) (I : σ → σ' → Prop) : Prop :=
  ∀ x s s' (κ : R x × σ → Prog Q' R' Prop) (κ' : R x × σ' → Prog Q' R' Prop), I s s' →
    (∀ r t t', I t t' → (κ (r, t)).Below (κ' (r, t'))) → (h x s >>= κ).Below (h' x s' >>= κ')
theorem Along.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → σ' → Prog Q' R' (R x × σ')} {I}
    (e : Along h h' I) (p : Prog Q R α) {s s'} (i : I s s') {φ : α × σ → Prog Q' R' Prop} {φ' : α × σ' → Prog Q' R' Prop}
    (u : ∀ a t t', I t t' → (φ (a, t)).Below (φ' (a, t'))) : (p.serve h s >>= φ).Below (p.serve h' s' >>= φ') := by
  induction p using Prog.induction_do generalizing s s' with
  | hp a => exact u a s s' i
  | hs γ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    exact .right _ fun b => ih b i
  | hc x k ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc]
    exact e x s s' _ _ i fun r t t' j => ih r j
/-- A bound that holds for each draw holds for the mean. -/
theorem pr_draw_le (E : Env Q R) (μ : PMF α) {f f' : α → Prog Q R Prop} (h : ∀ w, E.Pr (f w) ≤ E.Pr (f' w)) :
    E.Pr (sample μ >>= f) ≤ E.Pr (sample μ >>= f') := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [Env.law_sample_seq, ← mean_ind_true, mean_bind]
  refine mean_mono _ fun w _ => ?_
  rw [mean_ind_true, mean_ind_true, ← Env.ofReal_pr, ← Env.ofReal_pr]
  exact ENNReal.ofReal_le_ofReal (h w)
theorem pr_aside {Z : Type} {V : Z → Type} (ν : (z : Q) → PMF (R z)) (ν' : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) Prop) :
    (Env.random ν).Pr (aside ν' p) = (Env.random (laws ν ν')).Pr p := by
  rw [Env.Pr, Env.Pr, Env.law_random, Env.law_random, aside, moved]
  congr 3 <;> funext c <;> cases c <;> rfl
/-- An injective map of points that keeps the law keeps each chance. -/
theorem pr_renamed {ν : (z : Q) → PMF (R z)} {ν' : (z : Q') → PMF (R' z)} (e : Q → Q') (m : (z : Q) → R' (e z) → R z) (inj : Injective e)
    (law : ∀ z, (ν' (e z)).map (m z) = ν z) (p : Prog Q R Prop) :
    (Env.random ν').Pr (p.via fun z => m z <$> call (e z)) = (Env.random ν).Pr p := by
  rw [Env.Pr, Env.Pr, Env.law_random, Env.law_random, ← lazy_renamed inj law p (fun _ => none) (fun _ => none) fun _ => rfl]
  congr 3
  unfold renamed
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext fun v => ih _)
end

/-! ## The two routings -/
theorem turn_still (s u : Key) {z : Oracle} (h : NoHalves z) : turn s u z = call z := by cases z <;> first | rfl | cases h
theorem calls_turn (s u : Key) (z : Oracle) : Law.Calls (fun _ => true) (turn s u z) 1 := by cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
def swapped (s u : Key) : Oracle → Oracle
  | .halvesSk y => .halvesSk (Equiv.swap s u y) | .halvesOk y => .halvesOk (Equiv.swap s u y) | z => z
def swappedBack (s u : Key) (z : Oracle) : (swapped s u z).Ans → z.Ans := by cases z <;> exact id
theorem swapped_twice (s u : Key) (z) : swapped s u (swapped s u z) = z := by cases z <;> simp [swapped]
theorem swapped_law (s u : Key) (z) : (swapped s u z).dist.map (swappedBack s u z) = z.dist := by cases z <;> exact PMF.map_id _
theorem turn_eq (s u : Key) (z) : turn s u z = swappedBack s u z <$> call (swapped s u z) := by cases z <;> rfl
def Routing.alone_sound : Routing.alone.Sound Oracle.dist where
  τ := turn
  calm := NoHalves
  route_up _ := rfl
  law p := pr_renamed (ν' := laws Oracle.dist Routing.alone.ν) Sum.inl (fun _ => id) Sum.inl_injective (fun _ => PMF.map_id _) p
  turned s u p := (congrArg (fun h => (Env.random Oracle.dist).Pr (p.via h)) (funext (turn_eq s u))).trans
    (pr_renamed _ _ (LeftInverse.injective (swapped_twice s u)) (swapped_law s u) p)
  up _ _ _ := (via_call ..).trans (via_self _).symm
  down _ _ z := z.elim
  still := fun s u _ => turn_still s u
  calls_up _ := ⟨le_rfl, fun _ => trivial⟩
  calls_down z := z.elim
/-- The routing beside, for a law dist that is that of signing on the left and ν on the right. -/
def Routing.beside_sound {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {dist : (z : Oracle ⊕ Z) → PMF (Two Oracle.Ans V z)}
    (left : ∀ z, dist (.inl z) = z.dist) (right : ∀ z, dist (.inr z) = ν z) : (Routing.beside ν).Sound dist where
  τ s u | .inl z => (turn s u z).via fun y => call (Sum.inl y) | .inr z => call (Sum.inr z)
  calm := Sum.elim NoHalves fun _ => True
  route_up _ := rfl
  law p := by
    rw [show dist = laws Oracle.dist ν from funext fun | .inl z => left z | .inr z => right z]
    exact congrArg _ (via_self p)
  turned s u p := by
    let m : (z : Oracle ⊕ Z) → Two Oracle.Ans V (Sum.map (swapped s u) id z) → Two Oracle.Ans V z := fun | .inl z => swappedBack s u z | .inr _ => id
    refine Eq.trans (congrArg (fun h => (Env.random dist).Pr (p.via h)) (funext ?_)) (pr_renamed (Sum.map (swapped s u) id) m
      (Sum.map_injective.2 ⟨LeftInverse.injective (swapped_twice s u), injective_id⟩) ?_ p)
    · rintro (z | z)
      · cases z <;> rfl
      · rfl
    · rintro (z | z)
      · exact (congrArg _ (left _)).trans ((swapped_law s u z).trans (left z).symm)
      · exact PMF.map_id _
  up s u z := via_call ..
  down _ _ _ := rfl
  still s u := by
    rintro (z | z) h
    · cases z <;> first | rfl | cases h
    · rfl
  calls_up _ := ⟨le_rfl, fun _ => trivial⟩
  calls_down _ := ⟨le_rfl, fun _ => trivial⟩

/-! ## Further oracles -/
variable {O D α : Type} {RO : O → Type} (T N : ℕ) (C : Finset Party) (F : Later O RO D α)
/-- The same call, to the game on the oracles O. -/
def unover (ρ : Routing O RO) : (x : Ideal.Call (F.over ρ)) → Prog (Ideal.Call F) (Ideal.Call.Ans F) x.Ans
  | .later x => call (Ideal.Call.later (F := F) x) | .oracle z => call (Ideal.Call.oracle z) | .choose c => call (Ideal.Call.choose c)
  | .name d => call (Ideal.Call.name d) | .store i => call (Ideal.Call.store i)
variable {F} in
def Ideal.Adversary.unover {ρ : Routing O RO} (B : Ideal.Adversary (F.over ρ)) : Ideal.Adversary F := fun t => (B t).via (Joins.unover F ρ)
section
variable {F} {ρ : Routing O RO} (up : ∀ z, (ρ.up z).via ρ.route = call (Sum.inl z)) (law : Key → PMF Key) (B : Ideal.Adversary (F.over ρ))
include up
/-- The run keeps the table beside the state. -/
theorem play_over : Ideal.play T N C (F.over ρ) call law B = (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$>
    ((Ideal.play T N C F ρ.up law B.unover).via ρ.route).serve (keeps ρ.ν) fun _ => none := by
  have keys : (((IdealKeygen.tiedKeys law).via ρ.up).via ρ.route).serve (keeps ρ.ν) (fun _ => none) =
      (·, fun _ => none) <$> (IdealKeygen.tiedKeys law).via call := by
    rw [via_via, serve_via, ← serve_still]
    exact congrArg (Prog.serve · _ _) (funext₂ fun z t => by rw [up, serve_call]; rfl)
  simp only [Ideal.play, via_bind, serve_seq, keys, bind_map_left, _root_.map_bind, via_sample, serve_sample]
  refine bind_congr fun κ => bind_congr fun K => ?_
  rw [Ideal.Adversary.unover, serve_via (unover F ρ), via_serve, serve_serve_pair, Functor.map_map]
  refine Eq.symm (serve_abs (fun u : (Ideal.Stage D × F.S) × _ => ((u.1.1, u.1.2, u.2) : Ideal.Stage D × (F.over ρ).S)) ?_ (B _)
    ((.choosing κ, F.init), fun _ => none))
  rintro x ⟨⟨s, g⟩, t⟩
  cases x with
  | later x => simp only [Joins.unover, serve_call, Ideal.answer, via_map, serve_map, Functor.map_map, Later.over]
  | oracle z => simp only [Joins.unover, serve_call, Ideal.answer, via_map, serve_map, Functor.map_map, up]; rfl
  | choose c => cases s <;> rfl
  | name d => cases s <;> rfl
  | store i =>
    cases s
    iterate 2 rfl
    simp only [Joins.unover, serve_call, Ideal.answer, via_pure, serve_pure, map_pure]
    split_ifs <;> rfl
theorem game_over : Ideal.game T N C (F.over ρ) call law B = aside ρ.ν ((Ideal.game T N C F ρ.up law B.unover).via ρ.route) := by
  rw [Ideal.game, play_over T N C up]
  simp only [Ideal.game, aside, via_bind, serve_seq, bind_map_left, _root_.map_bind, via_map, serve_map, Functor.map_map, Later.over]
theorem chance_over : Ideal.chance T N C (F.over ρ) B =
    (Env.random (laws Oracle.dist ρ.ν)).Pr ((Ideal.game T N C F ρ.up seeds B.unover).via ρ.route) := by
  rw [Ideal.chance, game_over T N C up, pr_aside]
end
variable {F} in
theorem Routing.Sound.chance {ρ : Routing O RO} {dist} (h : ρ.Sound dist) (B : Ideal.Adversary (F.over ρ)) :
    Ideal.chance T N C (F.over ρ) B = (Env.random dist).Pr (Ideal.game T N C F ρ.up seeds B.unover) :=
  (chance_over T N C h.route_up B).trans (h.law _)

/-! ## A first draw -/
/-- The game F from the state s. -/
abbrev Later.from (s : F.S) : Later O RO D α := { F with init := s }
def undrawn (μ : PMF F.S) (s : F.S) : (x : Ideal.Call (F.drawn μ)) → Prog (Ideal.Call (F.from s)) (Ideal.Call.Ans (F.from s)) x.Ans
  | .later x => call (Ideal.Call.later (F := F.from s) x) | .oracle z => call (Ideal.Call.oracle z) | .choose c => call (Ideal.Call.choose c)
  | .name d => call (Ideal.Call.name d) | .store i => call (Ideal.Call.store i)
variable {F} in
def Ideal.Adversary.undrawn {μ : PMF F.S} (B : Ideal.Adversary (F.drawn μ)) (s : F.S) : Ideal.Adversary (F.from s) :=
  fun t => (B t).via (Joins.undrawn F μ s)
section
variable {F} {μ : PMF F.S} (up : (z : Oracle) → Prog O RO z.Ans) (K : Party × Party → Key) {β : Type}
/-- The state that a state of the game with a first draw stands for. -/
def ready : List (Stored D) ⊕ F.S → PMF F.S := Sum.elim (fun l => μ.map (l.foldr F.store)) .pure
theorem serve_drawn (φ : α × Ideal.Stage D × F.S → Prog O RO β) (s₀ : F.S) (p : Prog (Ideal.Call (F.drawn μ)) (Ideal.Call.Ans _) α) (σ u) :
    (p.serve (Ideal.answer T N C (F.drawn μ) up K) (σ, u) >>= fun r => sample (ready (μ := μ) r.2.2) >>= fun g => φ (r.1, r.2.1, g)).Same
      (sample (ready (μ := μ) u) >>= fun g => (p.via (undrawn F μ s₀)).serve (Ideal.answer T N C (F.from s₀) up K) (σ, g) >>= φ) := by
  induction p using Prog.induction_do generalizing σ u with
  | hp a => exact .refl _
  | hs γ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, via_bind, via_sample]
    exact (Prog.Same.right _ fun b => ih b σ u).trans (.sample_swap _ _ _)
  | hc x k ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc, via_bind, via_call]
    have still {γ : Type} (q : Prog O RO γ) (f : γ → x.Ans × Ideal.Stage D) (a : Ideal.answer T N C (F.drawn μ) up K x (σ, u) =
        (fun v => ((f v).1, (f v).2, u)) <$> q) (b : ∀ g, (undrawn F μ s₀ x).serve (Ideal.answer T N C (F.from s₀) up K) (σ, g) =
        (fun v => ((f v).1, (f v).2, g)) <$> q) : (Ideal.answer T N C (F.drawn μ) up K x (σ, u) >>= fun r =>
          (k r.1).serve (Ideal.answer T N C (F.drawn μ) up K) r.2 >>= fun r => sample (ready (μ := μ) r.2.2) >>= fun g => φ (r.1, r.2.1, g)).Same
        (sample (ready (μ := μ) u) >>= fun g => (undrawn F μ s₀ x).serve (Ideal.answer T N C (F.from s₀) up K) (σ, g) >>= fun r =>
          ((k r.1).via (undrawn F μ s₀)).serve (Ideal.answer T N C (F.from s₀) up K) r.2 >>= φ) := by
      simp only [a, b, bind_map_left]
      exact (Prog.Same.right _ fun v => ih _ _ u).trans (Prog.Same.sample_comm _ _ _).symm
    cases x with
    | later x =>
      simp only [undrawn, serve_call, Ideal.answer, Later.drawn, bind_map_left, LawfulMonad.bind_assoc, _root_.map_bind, map_pure, pure_bind]
      exact .right _ fun g => .right _ fun r => (ih _ _ _).trans (.sample_pure _ _)
    | oracle z => exact still (up z) (·, σ) rfl fun g => serve_call ..
    | choose c =>
      cases σ with
      | choosing κ => exact still (sample (c.draw κ)) (fun κ => (_, .naming κ)) rfl fun g => serve_call ..
      | _ => exact still (pure ()) (fun _ => (none, _)) rfl fun g => rfl
    | name d => cases σ <;> exact still (pure ()) (fun _ => ((), _)) rfl fun g => rfl
    | store i =>
      cases σ with
      | storing κ d S =>
        by_cases h : i ∈ Whole.honest N C ∧ i ∉ S
        · simp only [undrawn, serve_call, Ideal.answer, if_pos h, pure_bind]
          refine (ih _ _ _).trans ?_
          rcases u with l | g
          · exact (Prog.Same.sample_map _ _ _).trans (Prog.Same.symm (Prog.Same.sample_map μ (l.foldr F.store) _))
          · exact (Prog.Same.sample_pure _ _).trans (Prog.Same.symm (Prog.Same.sample_pure g _))
        · exact still (pure ()) (fun _ => ((), _)) (congrArg (fun y => pure ((), y)) (if_neg h))
            fun g => (serve_call ..).trans (congrArg (fun y => pure ((), y)) (if_neg h))
      | _ => exact still (pure ()) (fun _ => ((), _)) rfl fun g => rfl
variable (law : Key → PMF Key) (B : Ideal.Adversary (F.drawn μ))
/-- For each last step that begins with the draw, the draw may come first. -/
theorem play_drawn (φ : α × Ideal.Stage D × F.S → Prog O RO β) :
    (Ideal.play T N C (F.drawn μ) up law B >>= fun r => sample (ready (μ := μ) r.2.2) >>= fun g => φ (r.1, r.2.1, g)).Same
      (sample μ >>= fun s => Ideal.play T N C (F.from s) up law (B.undrawn s) >>= φ) := by
  have same (s s' : F.S) (κ K) (p : Prog (Ideal.Call (F.drawn μ)) (Ideal.Call.Ans _) α) (u) :
      (p.via (undrawn F μ s)).serve (Ideal.answer T N C (F.from s) up K) (.choosing κ, u) =
        (p.via (undrawn F μ s')).serve (Ideal.answer T N C (F.from s') up K) (.choosing κ, u) := by
    rw [serve_via, serve_via]
    congr 1; funext x ⟨σ, g⟩
    cases x <;> cases σ <;> rfl
  simp only [Ideal.play, LawfulMonad.bind_assoc]
  refine .trans (.right _ fun κ => ?_) (Prog.Same.sample_comm _ _ _).symm
  refine .trans (.right _ fun K => ?_) (Prog.Same.sample_swap _ _ _)
  refine (serve_drawn T N C up K φ F.init _ _ _).trans ((Prog.Same.sample_map _ _ _).trans (.right _ fun s => .of_eq ?_))
  exact congrArg (· >>= φ) (same _ s ..)
theorem game_drawn : (Ideal.game T N C (F.drawn μ) up law B).Same (sample μ >>= fun s => Ideal.game T N C (F.from s) up law (B.undrawn s)) :=
  .trans (.of_eq (bind_congr fun _ => _root_.map_bind ..)) (play_drawn T N C up law B fun r => (r.2.1.Passes T N C ∧ ·) <$> F.last r.1 r.2.2)
end
end Graupel.Keygen.Joins
