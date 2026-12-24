import Quantum.Borrow.Statement.Chain
import Quantum.Borrow.Proof.Near
import Quantum.Lift.Proof.Alone
/-! # The chain down to the hash alone -/
noncomputable section
namespace Quantum.Borrow
open Classical Common Common.Ladder Function Lifting
variable {Q G Z Z₀ α β σ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {V₀ : Z₀ → Type}

theorem stateless : Stateless := by
  intro I Q G α β R RG g fin A o a j m q d h pl off u B
  refine ⟨⟨u.1, fun i => caps_via g fin (fun x => ?_) (u.2 i) fun f v => plain_served (fun c s hc => ⟨_, pl c hc, rfl⟩) v ()⟩,
    shadow_via g fin A⟩
  by_cases hx : o x
  · simpa [hx] using (pl x hx).calls
  · simpa [hx] using off x hx
/-- A program on the outer calls, read beside private ones. -/
abbrev up (p : Prog Q R α) : Prog (Q ⊕ Z) (Two R V) α := p.via fun y => call (Sum.inl y)
theorem keeps_up (ν : (z : Z) → PMF (V z)) (p : Prog Q R α) (T) : (up p).serve (keeps ν) T = (·, T) <$> p := by
  rw [Common.serve_via]
  exact (congrArg (fun h => p.serve h T) (funext fun x => funext fun s => serve_call (keeps ν) (.inl x) s)).trans
    ((serve_still call p T).trans (by rw [via_self]))
theorem aside_then (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (f : α → Prog Q R β) :
    aside ν p >>= f = aside ν (p >>= fun a => up (f a)) :=
  (aside_seq ν p fun a T => by rw [keeps_up, Functor.map_map]; exact id_map _).symm
/-- The host h, beside private calls that pass. -/
def past {M : Type} {RM : M → Type} (h : (x : M) → σ → Prog Q R (RM x × σ)) :
    (c : M ⊕ Z) → σ → Prog (Q ⊕ Z) (Two R V) (Two RM V c × σ)
  | .inl x, s => up (h x s)
  | .inr z, s => (·, s) <$> call (Sum.inr z)
theorem aside_serve {M : Type} {RM : M → Type} (ν : (z : Z) → PMF (V z)) (h : (x : M) → σ → Prog Q R (RM x × σ))
    (p : Prog (M ⊕ Z) (Two RM V) α) (s : σ) : (aside ν p).serve h s = aside ν (p.serve (past h) s) := by
  suffices all : ∀ T, (Prod.fst <$> p.serve (keeps ν) T).serve h s = Prod.fst <$> (p.serve (past h) s).serve (keeps ν) T from all _
  induction p using Prog.induction_do generalizing s with
  | hp a => exact fun _ => rfl
  | hs β l k ih => intro T; simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih =>
    intro T
    simp only [serve_seq, serve_call, _root_.map_bind, ih]
    rcases x with x | z
    · simp only [past, keeps_up, keeps, serve_map, serve_call, bind_map_left]
    · simp only [past, serve_map, serve_call, bind_map_left, keeps]
      split <;> simp only [serve_pure, pure_bind, serve_map, serve_sample, bind_map_left]
theorem equal {W W' : World} {ν : (z : Z) → PMF (V z)} {g : (c : W.Q ⊕ Z) → W'.Prog (Two W.R V c)} (μ : PMF (Rho × Mat))
    (pr : ∀ p, W.Pr (aside ν p) = W'.Pr (p.via g)) (hash : ∀ x, (W.hash x).via (fun y => g (.inl y)) = W'.hash x)
    (m : W.matrix = sample μ) (m' : W'.matrix = sample μ) : Equal W W' ν g := by
  have down {β : Type} (p : W.Prog β) : (up p).via g = p.via fun y => g (.inl y) := by
    rw [via_via]; exact congrArg p.via (funext fun y => via_call g (.inl y))
  have hash' := funext hash
  have tail {I α : Type} (ω : PMF I) (B : I → Prog _ _ α) (f : I → α → W.Prog Prop) (f' : I → α → W'.Prog Prop)
      (e : ∀ i a, (f i a).via (fun y => g (.inl y)) = f' i a) :
      W.Pr (sample ω >>= fun i => aside ν (B i) >>= f i) = W'.Pr (sample ω >>= fun i => (B i).via g >>= f' i) := by
    simp only [aside_then]
    refine (pr (sample ω >>= fun i => B i >>= fun a => up (f i a))).trans (congrArg W'.Pr ?_)
    simp only [via_bind, via_sample, down, e]
  have tail2 {I J α : Type} (ω : PMF I) (χ : PMF J) (B : I → J → Prog _ _ α) (f : I → J → α → W.Prog Prop)
      (f' : I → J → α → W'.Prog Prop) (e : ∀ i j a, (f i j a).via (fun y => g (.inl y)) = f' i j a) :
      W.Pr (sample ω >>= fun i => sample χ >>= fun j => aside ν (B i j) >>= f i j) =
        W'.Pr (sample ω >>= fun i => sample χ >>= fun j => (B i j).via g >>= f' i j) := by
    simp only [aside_then]
    refine (pr (sample ω >>= fun i => sample χ >>= fun j => B i j >>= fun a => up (f i j a))).trans (congrArg W'.Pr ?_)
    simp only [via_bind, via_sample, down, e]
  refine ⟨fun χ D => ?_, fun b₁ b₂ B => ?_, fun b₁ b₂ B => ?_, fun full χ ω B => ?_, fun full χ L ω B => ?_⟩
  · simp only [World.mlwe, lwe, m, m']
    exact congrArg₂ (· - ·) (pr (sample μ >>= fun a => sample χ >>= fun s => D a _)) (pr (sample μ >>= fun a => sample _ >>= fun s => D a s))
  · simp only [World.msis, m, m']
    exact tail μ B _ _ fun _ _ => rfl
  · simp only [World.stmsis, m, m']
    exact tail2 μ _ B _ _ fun i j a => by rw [via_bind, via_challengeOf', hash']; rfl
  · simp only [World.nma, SigScheme.nma, World.mldsa, m, m', LawfulMonad.bind_assoc, pure_bind]
    exact tail2 μ _ _ _ _ fun i j a => by rw [via_accepts', hash']
  · have run (pk sk) : ((B pk).serve (past ((W.mldsa full χ L ω).oracle sk)) []).via g =
        ((B pk).via (beside g)).serve ((W'.mldsa full χ L ω).oracle sk) [] := by
      refine (via_serve _ g (B pk) []).trans (.trans (congrArg (fun h => (B pk).serve h [])
        (funext fun c => funext fun l => ?_)) (Common.serve_via (beside g) _ (B pk) []).symm)
      have pass {β : Type} (p : W'.Prog β) : (p.via fun x => call (Sum.inl x)).serve ((W'.mldsa full χ L ω).oracle sk) l = (·, l) <$> p := by
        exact (Common.serve_via _ _ p l).trans ((congrArg (fun h => p.serve h l) (funext fun x => funext fun s =>
          serve_call ((W'.mldsa full χ L ω).oracle sk) (Sum.inl x) s)).trans ((serve_still call p l).trans (by rw [via_self])))
      rcases c with (y | x) | z
      · exact ((down _).trans ((via_map ..).trans (congrArg _ (via_call ..)))).trans (pass _).symm
      · refine ((down _).trans ((via_map ..).trans (congrArg _ ((via_sign' _ W.hash ..).trans ?_)))).trans 
          (serve_call ((W'.mldsa full χ L ω).oracle sk) (Sum.inr x) l).symm
        rw [hash']; rfl
      · exact ((via_map ..).trans (congrArg _ (via_call ..))).trans (pass _).symm
    have key (φ : (Bytes × Sig) × List (Bytes × Option Sig) → Prop) :
        W.Pr ((W.mldsa full χ L ω).keygen >>= fun k => (aside ν (B k.1)).serve ((W.mldsa full χ L ω).oracle k.2) [] >>= fun r =>
          (· ∧ φ r) <$> accepts W.hash ω (.of k.1.1 k.1.2) r.1.1 r.1.2) =
        W'.Pr ((W'.mldsa full χ L ω).keygen >>= fun k => ((B k.1).via (beside g)).serve ((W'.mldsa full χ L ω).oracle k.2) [] >>=
          fun r => (· ∧ φ r) <$> accepts W'.hash ω (.of k.1.1 k.1.2) r.1.1 r.1.2) := by
      have kg (W : World) (m : W.matrix = sample μ) : (W.mldsa full χ L ω).keygen =
          sample μ >>= fun a => sample χ >>= fun s => pure ((a, shown full (image a.2 s)), a, s) := congrArg (· >>= _) m
      rw [kg W m, kg W' m']
      have := tail2 μ χ (fun a s => (B (a, shown full (image a.2 s))).serve (past ((W.mldsa full χ L ω).oracle (a, s))) [])
        (fun a s r => (· ∧ φ r) <$> accepts W.hash ω (.of a (shown full (image a.2 s))) r.1.1 r.1.2)
        (fun a s r => (· ∧ φ r) <$> accepts W'.hash ω (.of a (shown full (image a.2 s))) r.1.1 r.1.2)
        fun a s r => by rw [via_map, via_accepts', hash']
      refine .trans (congrArg W.Pr ?_) (this.trans (congrArg W'.Pr ?_)) <;>
        refine congrArg (Prog.draw μ) (funext fun a => congrArg (Prog.draw χ) (funext fun s => ?_))
      · exact congrArg (fun p : W.Prog _ => p.bind fun r => (· ∧ φ r) <$> accepts W.hash ω (.of a (shown full (image a.2 s))) r.1.1 r.1.2)
          (aside_serve ν ((W.mldsa full χ L ω).oracle (a, s)) (B (a, shown full (image a.2 s))) [])
      · exact congrArg (fun p : W'.Prog _ => p.bind fun r => (· ∧ φ r) <$> accepts W'.hash ω (.of a (shown full (image a.2 s))) r.1.1 r.1.2)
          (run (a, shown full (image a.2 s)) (a, s))
    exact ⟨key fun r => r.1.1 ∉ r.2.map Prod.fst, key fun r => (r.1.1, some r.1.2) ∉ r.2⟩
theorem held : Held := by
  intro Z Z₀ V V₀ ν ν₀
  refine ⟨equal (W := .rom) (W' := .romWith ν) (unif _) (fun p => (pr_aside ν p).symm.trans (congrArg (World.romWith ν).Pr (via_self p).symm))
    (fun x => via_call _ x) rfl rfl, equal (W := .romWith ν₀) (W' := .romWith (both ν₀ ν)) (unif _) (fun p => ?_)
    (fun x => via_call (fun y => regroup (Sum.inl y)) (Sum.inl x)) rfl rfl⟩
  refine congrArg (fun x : PMF Prop => (x True).toReal) (((Ladder.law_random _ _).trans ?_).trans (Ladder.law_random _ _).symm)
  have j : (joined (fun _ => none) fun _ => none : (c : (Bytes ⊕ Z₀) ⊕ Z) → Option (Two (Two (fun _ => Out) V₀) V c)) = fun _ => none :=
    funext fun c => by cases c <;> rfl
  refine ((lazy_joined _ ν p _ _).symm.trans (congrArg _ j)).trans (blocks (fun x c => decide (x = match c with
    | .inl (.inl y) => .inl y | .inl (.inr z) => .inr (.inl z) | .inr z => .inr (.inr z))) ?_ regroup 1 ?_ ?_ p).symm
  · rintro x ((y | z) | z) ((y' | z') | z') h h' <;> cases (of_decide_eq_true h).symm.trans (of_decide_eq_true h') <;> rfl
  · rintro ((y | z) | z) <;> exact ⟨decide_eq_true rfl, one_pos, fun _ => trivial⟩
  · rintro ((y | z) | z) <;> exact PMF.bind_pure _
theorem same_via' {G : Type} {RG : G → Type} {p p' : Prog Q R α} (u : Same p p') (g : (x : Q) → Prog G RG (R x)) (fin : α → β) :
    Same (fin <$> p.via g) (fin <$> p'.via g) := by
  rw [← run_via, ← run_via]
  exact Ladder.Same.left (same_serve u _ _) _
theorem calls_none {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (v : Law.Plain o p n) : Law.Calls (!o ·) p 0 := by
  induction p generalizing n with
  | ret a => trivial
  | draw => exact v.elim
  | ask x k ih => exact ⟨by simp [v.1], fun r => by simpa [v.1] using ih r (v.2.2 r)⟩
theorem calls_leaves {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (hp : Live.Marked o p)
    (h : Law.Calls (!o ·) (p.bind f) n) : Leaves (fun v => Law.Calls (!o ·) (f v) n) p := by
  induction p with
  | ret b => exact h
  | draw q k ih => exact hp.elim
  | ask x k ih => exact fun r => ih r (hp.2 r) (by simpa [hp.1] using h.2 r)
theorem live_of_sends {S : Regs} {o : Q → Bool} {t : Tree S Q R α} {j q d h n ψ} (u : t.Caps o (Law.Plain o · j) q d h)
    (s : Law.Calls (!o ·) (t.shadow ψ) n) : t.Live (!o ·) ψ n := by
  induction t generalizing q d h n ψ with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb) (s b hb)
  | ask x k ih => exact ⟨s.1, fun r => ih r (u.2 r) (s.2 r)⟩
  | act m op k ih => exact fun i hi => ih i (u.2 i) (s i hi)
  | layer l f k ih =>
    exact Live.imp (calls_leaves (Live.marked_every fun x => Live.of_plain (u.1 x)) s) fun v hv => ih u.2.2.2 hv
theorem alone_holds : Alone := by
  refine ⟨fun I J Q Z α β γ R V ρ F A ok fin b j q d n ⟨c, e, w, s⟩ pl => ?_, fun Z V ρ A b j q d h N u hN => ?_⟩
  · obtain ⟨u, t⟩ := trims _ _ _ _ (A.inside c) _ ok q d n b w
    obtain ⟨u', -⟩ := (circuit _ _ _ _ _ _ _ ρ fin _ q d n).2.1 j ⟨u.1, fun i => (u.2 i).mono pl le_rfl le_rfl le_rfl⟩
    obtain ⟨u'', t''⟩ := unrolls _ _ Out _ _ _ (fun _ => true) _ (fun _ o => o) _ q d _ (fun _ _ => injective_id) u'
    refine ⟨c, e, u'', fun i τ g x hs => .trans ?_ (t'' i τ g x hs)⟩
    exact (same_via' (Ladder.Same.trans (s i) (t i)) ρ.lend fin τ g x).trans (congrArg (lawWith g · x) (shadow_via ρ.lend fin _ i))
  · intro m enc U
    obtain ⟨c, s, sends⟩ := signing Z V ρ A j q d h N u
    have cut i := Log.cutOff _ _ _ _ _ (!Sum.isLeft ·) b _ N _ _ q d _ (live_of_sends (c.2 i) (sends hN i)) (c.2 i)
    have one (x : Bytes ⊕ Bytes) (hx : x.isLeft) : Injective (enc x) := by
      cases x with
      | inl _ => exact injective_id
      | inr _ => cases hx
    let B := (A.inside ⟨Unit, fun i => pure (i, ()), fun c u => (·, u) <$> lendSigning ρ c, fun a _ => pure (moved a)⟩).trimmed
      (!Sum.isLeft ·) b N
    obtain ⟨u', t⟩ := unrolls _ _ Out _ _ B Sum.isLeft Sum.isLeft enc (j * m) q d (m * h) one ⟨c.1, fun i => (cut i).2.1⟩
    obtain ⟨u'', -⟩ := unrolls _ _ Out _ _ B Sum.isLeft (!Sum.isLeft ·) enc (j * m) q d N one ⟨c.1, fun i => (cut i).2.2⟩
    refine ⟨u', fun i => ?_, fun i τ g x hs => ((s i τ g x).trans (same_of_alike (cut i).1.symm τ g x)).trans (t i τ g x hs)⟩
    exact Law.calls_mono (calls_shadow (j := 0) (u''.2 i) (fun _ v => calls_none (show Known _ _ _ from .inl v).plain) _) (by simp)
theorem bound_mono (v : Gains) (L qs : ℕ) {p p' : ℝ} (x0 : ∀ k n μ, 0 ≤ v.hideX k n μ) (x1 : ∀ k n m μ, 0 ≤ v.freshX k n m μ)
    (l : p ≤ p') : stockBound v L qs p ≤ stockBound v L qs p' := by
  have g {x e a a' : ℝ} (hx : 0 ≤ x) (h : a ≤ a') : grow x e a ≤ grow x e a' := by unfold grow; gcongr
  exact g (x1 ..) (g (x0 ..) (by linarith))
/-- A reduction that lifts has a circuit beside the further oracles, and one on H alone that acts as the first with borrowed oracles. -/
theorem both_circuits {I J β : Type} (ρ : Room Bytes Out Z V) {F : (I → Prog Q R α) → J → Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) β}
    {A : Attacker I Q R α} {enc q d n} (b : β) (l : Lifts F A (fun _ => true) (Known (fun _ => true) enc) q d n) :
    ∃ c, OnHash ρ F A id b 1 q d n c ∧ ∃ C : Attacker J (Bytes ⊕ Z) (Two (fun _ => Out) V) β, C.Caps (fun _ => true) 1 q d n ∧
      (∀ i, SameOnTables (fun _ => true) (F A.shadow i) (C.shadow i)) ∧
      ∀ i, SameOnTables (fun _ => true) ((C.shadow i).via ρ.lend) ((alone ρ A c id b 1 n).shadow i) := by
  obtain ⟨c, oh⟩ := alone_holds.1 _ _ _ _ _ _ _ _ _ ρ F A _ id b 1 q d n l fun _ v => v.plain
  obtain ⟨c', -, w, s⟩ := l
  obtain ⟨u, t⟩ := trims _ _ _ _ (A.inside c') _ _ q d n b w
  have same (i) := Ladder.Same.trans (s i) (t i)
  refine ⟨c, oh, _, ⟨u.1, fun i => (u.2 i).mono (fun _ v => v.plain) le_rfl le_rfl le_rfl⟩, fun i τ g x _ => same i τ g x,
    fun i τ g x hs => .trans ?_ (oh.2.2 i τ g x hs)⟩
  exact (congrArg (lawWith g · x) (id_map (f := P) _).symm).trans (same_via' (same i) ρ.lend id τ g x).symm
theorem stockBeside : StockBeside := by
  intro Z V _ ν k name read apart e L q d h qs A enc ρ u hs sh W
  obtain ⟨⟨-, l4, l3, lm⟩, b1, b2⟩ := stockQuantum Z V ν L q d h qs A enc u hs
  obtain ⟨c₁, o₁, C₁, u₁, s₁, t₁⟩ := both_circuits ρ False l4
  obtain ⟨c₂, o₂, C₂, u₂, s₂, t₂⟩ := both_circuits ρ default l3
  obtain ⟨c₃, o₃, C₃, u₃, s₃, t₃⟩ := both_circuits ρ 0 (lm Stock.key)
  obtain ⟨w1, w2, w3, -⟩ := advantages.2.2.2 W _ (advantages.2.1 _ _ ν fun _ => true)
  obtain ⟨r1, r2, r3, -⟩ := advantages.2.2.2 .rom _ (advantages.1 fun _ => true)
  have n1 := (abs_le.1 ((problemsNear Z V ν k name read apart e 1 q d _ sh).1 Stock.key C₁ u₁)).1
  have n2 := (abs_le.1 ((problemsNear Z V ν k name read apart e 1 q d _ sh).2.2.1 724481 724481 C₂ u₂)).1
  have n3 := (abs_le.1 ((problemsNear Z V ν k name read apart e 1 q d _ sh).2.1 1048182 1047554 C₃ u₃)).1
  replace n1 := n1.trans_eq (congrArg₂ (· - ·) (r1 _ _ (curry (alone ρ A c₁ id False 1 _).shadow) fun a t => t₁ (a, t))
    (w1 _ _ (curry C₁.shadow) fun a t => s₁ (a, t)).symm)
  replace n2 := n2.trans_eq (congrArg₂ (· - ·) (r2 _ _ _ (curry (alone ρ A c₂ id default 1 _).shadow) fun a t => t₂ (a, t))
    (w2 _ _ _ (curry C₂.shadow) fun a t => s₂ (a, t)).symm)
  replace n3 := n3.trans_eq (congrArg₂ (· - ·) (r3 _ _ _ _ t₃) (w3 _ _ _ _ s₃).symm)
  have d1 : (2 * (1 : ℕ) * q + ((L + 2) * qs + h + 4 : ℕ) : ℝ) = 2 * q + ((L + 2) * qs + h : ℕ) + 4 := by push_cast; ring
  have d2 : (2 * (1 : ℕ) * q + ((L + 2) * qs + h + 3 : ℕ) + 2 : ℝ) = 2 * q + ((L + 2) * qs + h : ℕ) + 5 := by push_cast; ring
  have d3 : (2 * (1 : ℕ) * q + ((L + 2) * qs + h + 3 : ℕ) : ℝ) = 2 * q + ((L + 2) * qs + h : ℕ) + 3 := by push_cast; ring
  rw [d1] at n1; rw [d2] at n2; rw [d3] at n3
  have mono {p p' : ℝ} (l : p ≤ p') := add_le_add_left (bound_mono (sharp q d h) L qs
    (fun _ _ _ => mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (fun _ _ _ _ => Real.sqrt_nonneg _) l) (1 / 2 ^ 395)
  refine ⟨c₁, c₂, c₃, o₁, o₂, o₃, b1.trans (mono ?_), b2.trans (mono ?_)⟩
  · exact (by intros; linarith : ∀ a b a' b' x y : ℝ, -(2 * x) ≤ a' - a → -y ≤ b' - b → a + b ≤ a' + b' + 2 * x + y) _ _ _ _ _ _ n1 n2
  · exact (by intros; linarith : ∀ a b c a' b' c' x y z : ℝ, -(2 * x) ≤ a' - a → -y ≤ b' - b → -z ≤ c' - c →
      a + b + c ≤ a' + b' + 2 * x + y + c' + z) _ _ _ _ _ _ _ _ _ n1 n2 n3
theorem stockOne : StockOne := by
  intro Z V _ ν k name read apart e L q d h qs A enc ρ u hs sh c oh K _ _ _ E N _ apart' hN m C
  have caps : C.Caps (fun _ => true) 1 _ _ _ :=
    ⟨oh.2.1.1, fun i => (oh.2.1.2 i).mono (fun _ v => (show Known _ _ _ from .inl v).plain) le_rfl le_rfl le_rfl⟩
  have := (Cells.alone 724481 K E C _ _ _ N apart' default (by norm_num) hN caps).1
  have D : (2 * (2 * (1 * m) * q : ℕ) + (m * ((L + 2) * qs + h + 3) : ℕ) + 2 : ℝ) = 4 * m * q + m * (((L + 2) * qs + h : ℕ) + 3) + 2 := by
    push_cast; ring
  refine ⟨caps, ?_⟩
  rw [← D, oneLoss]
  exact this.trans (le_of_eq (by rw [add_assoc, add_assoc, ← add_assoc (_ / 2 ^ 156)]; rfl))
set_option exponentiation.threshold 600 in
theorem oneSizes : OneSizes := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [oneLoss]
end Quantum.Borrow
