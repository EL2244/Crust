import Seed.Proof.SessionKemBad
import Seed.Proof.SessionDigests
import Common.Tools.Calls
/-! # The claims with a real KEM, from those with real digests -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Uq Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col L Sd Cn EK DK Ct : Type} {k : ℕ} {Y α : Type}
  [Fintype L] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn]
  [Nonempty Cn]

variable {kem : Kem Sd Cn EK DK Ct K} {real : Bool} {N B : ℕ} {ε η γ : ℝ}

theorem kPlay_eq (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) (E) : kPlay real kem 𝒜 E =
    (Tree.prob (repOf real (fun y : Secrets w × Draws w Dg Y => RW kem y.1) (·.2)) 𝒜 fun a y xs =>
      E a (RW kem y.1).fr (y.2.to _) (stateOf (RW kem y.1).fr y.2 xs)).toReal := by
  unfold kPlay chance
  rw [PMF.bind_apply, Tree.toReal_unif _ fun _ => PMF.apply_ne_top _ _, Tree.prob_toReal]
  refine Tree.mean_congr fun y => congrArg _ ?_
  have := Tree.law_before List.cons [] (answerOf (RW kem y.1).fr real y.2)
    (fun a xs => E a (RW kem y.1).fr (y.2.to _) (stateOf (RW kem y.1).fr y.2 xs)) 𝒜 []
  simp only [List.foldr_cons_nil] at this
  exact this

variable (kem real) (x : Secrets w) (z₀ : Draws w Dg Y)
/-- For fixed secrets, an adversary of the game as one of the refusing game with digests. -/
def lower : Prog (KCall w Dg) (KCall.Reply Y) α → List (KCall w Dg) → Prog (Call (GW kem x).fr Dg) (Call.Reply Y) α
  | .ret a, _ => .ret a
  | .draw q f, xs => .draw q fun b => lower (f b) xs
  | .ask (.game u) f, xs => .ask (u.to _) fun a => lower (f (u.back _ a)) (.game u :: xs)
  | .ask (.publicKey a) f, xs => lower (f (refusing kem real (x, z₀) xs (.publicKey a))) (.publicKey a :: xs)
  | .ask (.keySeed a) f, xs => lower (f (refusing kem real (x, z₀) xs (.keySeed a))) (.keySeed a :: xs)
  | .ask (.lasting a) f, xs => lower (f (refusing kem real (x, z₀) xs (.lasting a))) (.lasting a :: xs)
  | .ask (.kemCoins r i j b) f, xs =>
    lower (f (refusing kem real (x, z₀) xs (.kemCoins r i j b))) (.kemCoins r i j b :: xs)
theorem lift_calls {o : KCall w Dg → Bool} {o' : Call (GW kem x).fr Dg → Bool} (h : ∀ u, o' (u.to _) = o (.game u))
    (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) (n : ℕ) (hn : 𝒜.Calls o n) (xs) : (lower kem real x z₀ 𝒜
        xs).Calls o' n := by
  induction 𝒜 generalizing n xs with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b n (hn b) xs
  | ask u f ih =>
    cases u with
    | game u => exact ⟨h u ▸ hn.1, fun a => h u ▸ ih _ _ (hn.2 _) _⟩
    | _ => exact (ih _ _ (hn.2 _) _).mono (Nat.sub_le _ _)
theorem lift_val (z : Draws w Dg Y) (E : α → State (GW kem x).fr Dg → Prop)
    (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) (xs : List (KCall w Dg)) (l : List (Call (GW kem x).fr Dg))
    (h : l.foldr (fun u σ => step (z.to _) σ Safe u) {} = stateOf (GW kem x).fr z xs) :
    Tree.val (fun l u => reply (z.to _) (l.foldr (fun u σ => step (z.to _) σ Safe u) {}) real
        ((u :: l).foldr (fun u σ => step (z.to _) σ Safe u) {}) u)
      (fun a l => if E a (l.foldr (fun u σ => step (z.to _) σ Safe u) {}) then 1 else 0) (lower kem real x z₀ 𝒜 xs) l =
    Tree.val (refusing kem real (x, z)) (fun a xs => if E a (stateOf (GW kem x).fr z xs) then 1 else 0) 𝒜 xs := by
  induction 𝒜 generalizing xs l with
  | ret a => simp only [lower, Tree.val, h]
  | draw q f ih => simp only [lower, Tree.val, fun b => ih b xs l h]
  | ask u f ih =>
    have bk : (kst (GW kem x) z₀ xs).book = (kst (GW kem x) z xs).book := book_kst (fun _ => rfl) z₀
    cases u with
    | game u =>
      simp only [lower, Tree.val]
      rw [ih _ (.game u :: xs) (u.to _ :: l) (by rw [List.foldr_cons, h]; rfl), List.foldr_cons, h]
      rfl
    | publicKey a => exact ih _ _ l h
    | keySeed a =>
      simp only [lower, Tree.val]
      rw [ih _ (.keySeed a :: xs) l h, show refusing kem real (x, z₀) xs (.keySeed a) = refusing kem
          real (x, z) xs (.keySeed a) by
        simp only [refusing, answerOf, stateOf_eq, State.to, bk]; rfl]
    | lasting a =>
      simp only [lower, Tree.val]
      rw [ih _ (.lasting a :: xs) l h, show refusing kem real (x, z₀) xs (.lasting a) = refusing kem
          real (x, z) xs (.lasting a) by
        simp only [refusing, answerOf, stateOf_eq, State.to, bk]; rfl]
    | kemCoins r i j b =>
      simp only [lower, Tree.val]
      rw [ih _ (.kemCoins r i j b :: xs) l h]
      simp only [refusing, bk]
def drawsEquiv (w' : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k) : Draws w Dg Y ≃ Draws w' Dg Y where
  toFun z := z.to w'
  invFun z := z.to w
  left_inv z := by cases z; simp only [Draws.to, Draws.mk.injEq, and_true]; funext u; cases u <;> rfl
  right_inv z := by cases z; simp only [Draws.to, Draws.mk.injEq, and_true]; funext u; cases u <;> rfl
variable {kem real x}
/-- The chance of E in the refusing game on the secrets x. -/
def fibre (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) (x : Secrets w)
    (E : α → Draws (GW kem x).fr Dg Y → State (GW kem x).fr Dg → Prop) : ℝ := Tree.mean (Draws w Dg Y) fun z =>
  (Tree.val (refusing kem real (x, z)) (fun a xs => if E a (z.to _) (stateOf (GW kem x).fr z xs) then 1 else 0) 𝒜
    []).toReal
theorem fibre_eq (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α) (E) :
    fibre (real := real) 𝒜 x E = play Safe real (lower kem real x z₀ 𝒜 []) E := by
  unfold play chance fibre
  rw [PMF.bind_apply, Tree.toReal_unif _ fun _ => PMF.apply_ne_top _ _, Tree.mean, Tree.mean,
      Fintype.card_congr (drawsEquiv _)]
  refine congrArg (· / _) (Fintype.sum_equiv (drawsEquiv _) _ _ fun z => congrArg _ ?_)
  rw [← lift_val kem real x z₀ z (fun a => E a (z.to _)) 𝒜 [] [] rfl]
  exact (law_both (fun u σ => step (z.to _) σ Safe u) {} (fun σ σ' => reply (z.to _) σ real σ')
    (fun a => E a (z.to _)) _ []).symm
/-- The same with the condition that no key is dead. -/
theorem prob_refusing (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α)
    (E : (x : Secrets w) → α → Draws (GW kem x).fr Dg Y → State (GW kem x).fr Dg → Prop) :
    (Tree.prob (refusing kem real) 𝒜 fun a y xs => (∀ c, Lively kem (y.1.1 c)) ∧
      E y.1 a (y.2.to _) (stateOf (GW kem y.1).fr y.2 xs)).toReal = Tree.mean (Secrets w) fun x =>
      if ∀ c, Lively kem (x.1 c) then fibre (real := real) 𝒜 x (E x) else 0 := by
  rw [Tree.prob_toReal, Tree.mean_inst _ (instFintypeProd _ _), Tree.mean_prod]
  refine Tree.mean_congr fun x => ?_
  split_ifs with h
  · simp only [h, implies_true, true_and, fibre]
  · simp only [h, false_and, if_false, Tree.val_const, ENNReal.toReal_zero]
    exact Tree.mean_const 0

omit z₀ in
theorem close_refusing (hN : ∀ s, #(p.committee s) ≤ N) (hγ : Spread kem γ) (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) α)
    (q c : ℕ) (hq : 𝒜.Calls (fun _ => true) q) (hc : 𝒜.Calls isRound c)
    (E : α → (w' : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k) → Draws w' Dg Y → State w' Dg → Prop)
    (hE : ∀ a (x : Secrets w) (z : Draws w Dg Y) (σ : State w Dg),
      E a (RW kem x).fr (z.to _) (σ.to _) ↔ E a (GW kem x).fr (z.to _) (σ.to _)) :
    |kPlay real kem 𝒜 E - Tree.mean (Secrets w) fun x =>
      if ∀ c, Lively kem (x.1 c) then fibre (real := real) 𝒜 x (E · (GW kem x).fr) else 0| ≤ added real
          kem N q c γ 𝒜 := by
  rw [kPlay_eq, ← prob_refusing 𝒜 fun x a => E a (GW kem x).fr]
  set rep := repOf real (fun y : Secrets w × Draws w Dg Y => RW kem y.1) (·.2)
  have hb := bad_le (real := real) hN hγ 𝒜 q c hq hc
  have fol : ∀ xs y, Unmended kem y xs → ∀ x ys, x :: ys <:+ xs → refusing kem real y ys x = rep y ys x :=
    fun xs y h x ys hx => refusing_eq fun u zs hu => h.2 u zs (hu.trans hx)
  have same : ∀ a xs y, Unmended kem y xs → (E a (RW kem y.1).fr (y.2.to _) (stateOf (RW kem y.1).fr y.2 xs) ↔
      E a (GW kem y.1).fr (y.2.to _) (stateOf (GW kem y.1).fr y.2 xs)) := fun a xs y h => by
    rw [stateOf_eq, stateOf_eq, kst_plain h.2]
    exact hE ..
  have r := fun {a b : ℝ≥0∞} (hb : b ≠ ∞) (h : a ≤ b) => ENNReal.toReal_mono hb h
  have h1 := r (Tree.prob_ne_top _ _ _) (Tree.good_le (rep := refusing kem real) (ideal := rep) (good := Unmended kem)
    (fun _ y => y) (fun _ => Set.injOn_id _) fol
    (E₂ := fun a y xs => E a (RW kem y.1).fr (y.2.to _) (stateOf (RW kem y.1).fr y.2 xs))
    (E₁ := fun a y xs => (∀ c, Lively kem (y.1.1 c)) ∧ E a (GW kem y.1).fr (y.2.to _) (stateOf (GW kem y.1).fr y.2 xs))
    (fun a xs y h e => ⟨h.1, (same a xs y h).1 e⟩) 𝒜)
  have h2 := r (Tree.prob_ne_top _ _ _) (Tree.good_le (rep := refusing kem real) (ideal := rep) (good := Unmended kem)
    (fun _ y => y) (fun _ => Set.injOn_id _) fol
    (E₂ := fun a y xs => ¬ E a (RW kem y.1).fr (y.2.to _) (stateOf (RW kem y.1).fr y.2 xs))
    (E₁ := fun a y xs => ¬ ((∀ c, Lively kem (y.1.1 c)) ∧
      E a (GW kem y.1).fr (y.2.to _) (stateOf (GW kem y.1).fr y.2 xs)))
    (fun a xs y h e e' => e ((same a xs y h).2 e'.2)) 𝒜)
  have cut : ∀ D : α → _ → _ → Prop, (Tree.prob rep 𝒜 D).toReal ≤
      (Tree.prob rep 𝒜 fun a y xs => D a y xs ∧ Unmended kem y xs).toReal +
        (Tree.prob rep 𝒜 fun _ y xs => ¬ Unmended kem y xs).toReal := fun D =>
    (r (Tree.prob_ne_top _ _ _) (Tree.prob_mono _ _ fun _ y xs h => (Classical.em (Unmended kem y
        xs)).imp_left (⟨h, ·⟩))).trans
      (toReal_or ..)
  have h3 := cut fun a y xs => E a (RW kem y.1).fr (y.2.to _) (stateOf (RW kem y.1).fr y.2 xs)
  have h4 := cut fun a y xs => ¬ E a (RW kem y.1).fr (y.2.to _) (stateOf (RW kem y.1).fr y.2 xs)
  rw [Tree.toReal_not] at h2 h4
  rw [abs_le]
  constructor <;> linarith

omit z₀ in
/-- The claims with a real KEM follow from those with real digests on every frame. -/
theorem kclaim_of (hC : ∀ w' : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k, Real.Claim w' Dg Y) :
    KClaim Y w Dg kem := by
  intro N B ε η γ hw hγ h1 h2 h3
  have hN := fun s => (hw.setup.2.1 s).2.1
  have z₀ : Draws w Dg Y := Classical.choice inferInstance
  have cl := fun (x : Secrets w) (h : ∀ c, Lively kem (x.1 c)) => hC _ N B ε η (ok_mended hw h) h1 h2 h3
  have s0 : ∀ l, 0 ≤ split (Pr := Pr) N B η l := fun l => by have := hw.check.1; unfold split; positivity
  have c0 : ∀ q c, 0 ≤ collide Dg N q c := fun q c => by unfold collide; positivity
  have e0 := hw.setup.1
  refine ⟨fun real 𝒜 q c n l hq hc hn hl => ?_, fun 𝒜 q c n l m hq hc hn hl hm => ?_⟩
  · have hc' : 𝒜.Calls isRound c := hc
    have one : ∀ E (d : ℝ), 0 ≤ d → (∀ a (x : Secrets w) (z : Draws w Dg Y) (σ : State w Dg),
        E a (RW kem x).fr (z.to _) (σ.to _) ↔ E a (GW kem x).fr (z.to _) (σ.to _)) →
        (∀ x : Secrets w, (∀ c, Lively kem (x.1 c)) → play Safe real (lower kem real x z₀ 𝒜 []) (E · _) ≤ d) →
        kPlay real kem 𝒜 E ≤ d + added real kem N q c γ 𝒜 := fun E d hd hE h => by
      have a := (abs_le.1 (close_refusing (real := real) hN hγ 𝒜 q c hq hc' E hE)).2
      have b : (Tree.mean (Secrets w) fun x => if ∀ c, Lively kem (x.1 c) then fibre (real := real) 𝒜 x
          (E · (GW kem x).fr) else 0) ≤
          d := (Tree.mean_mono fun x => by
            split_ifs with e
            · exact (fibre_eq z₀ 𝒜 _).trans_le (h x e)
            · exact hd).trans_eq (Tree.mean_const d)
      linarith
    have at' := fun x h => (cl x h).1 Safe real (lower kem real x z₀ 𝒜 []) q c n l
      (lift_calls kem real x z₀ (fun _ => rfl) 𝒜 q hq [])
      (lift_calls kem real x z₀ (fun u => by cases u <;> rfl) 𝒜 c hc [])
      (lift_calls kem real x z₀ (fun u => by cases u <;> rfl) 𝒜 n hn [])
      (lift_calls kem real x z₀ (fun u => by cases u <;> rfl) 𝒜 l hl [])
    exact ⟨one _ _ (c0 q c) (fun _ _ _ _ => Iff.rfl) fun x h => (at' x h).1,
      one _ _ (add_nonneg (s0 l) (c0 q c)) (fun _ _ _ _ => Iff.rfl) fun x h => (at' x h).2.1,
      one _ _ (add_nonneg (add_nonneg (by positivity) (s0 l)) (c0 q c)) (fun _ _ _ _ => Iff.rfl)
        fun x h => (at' x h).2.2.1,
      one _ _ (add_nonneg (add_nonneg (by positivity) (s0 l)) (c0 q c)) (fun _ _ _ _ => Iff.rfl)
        fun x h => (at' x h).2.2.2⟩
  · have hc' : 𝒜.Calls isRound c := hc
    have a := close_refusing (real := true) hN hγ 𝒜 q c hq hc' (fun b _ _ _ => b = true) fun _ _ _ _ => Iff.rfl
    have b := close_refusing (real := false) hN hγ 𝒜 q c hq hc' (fun b _ _ _ => b = true) fun _ _ _ _ => Iff.rfl
    have same : ∀ x (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) Bool) xs,
        lower kem true x z₀ 𝒜 xs = lower kem false x z₀ 𝒜 xs := fun x 𝒜 => by
      induction 𝒜 with
      | ret a => exact fun _ => rfl
      | draw q f ih => exact fun xs => by simp only [lower, ih]
      | ask u f ih => exact fun xs => by cases u <;> simp only [lower, ih] <;> rfl
    have d := (Tree.mean_abs_le (f := fun x : Secrets w => if ∀ c, Lively kem (x.1 c) then
        fibre (kem := kem) (real := true) 𝒜 x (fun b _ _ => b = true) else 0) (g := fun x => if ∀ c, Lively kem (x.1 c)
        then fibre (kem := kem) (real := false) 𝒜 x (fun b _ _ => b = true) else 0) fun x => by
      split_ifs with e
      · rw [fibre_eq z₀, fibre_eq z₀, same]
        exact (cl x e).2 _ q c n l m (lift_calls kem false x z₀ (fun _ => rfl) 𝒜 q hq [])
          (lift_calls kem false x z₀ (fun u => by cases u <;> rfl) 𝒜 c hc [])
          (lift_calls kem false x z₀ (fun u => by cases u <;> rfl) 𝒜 n hn [])
          (lift_calls kem false x z₀ (fun u => by cases u <;> rfl) 𝒜 l hl [])
          (lift_calls kem false x z₀ (fun u => by cases u <;> rfl) 𝒜 m hm [])
      · have := s0 l
        have := c0 q c
        rw [sub_self, abs_zero]
        positivity).trans_eq (Tree.mean_const _)
    rw [abs_le] at a b d ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2, d.1, d.2]
omit z₀ in
theorem kclaim (w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k) (kem : Kem Sd Cn EK DK Ct K) : KClaim Y w Dg kem :=
  kclaim_of fun w' => Real.claim w'
end Seed.Session.Real
