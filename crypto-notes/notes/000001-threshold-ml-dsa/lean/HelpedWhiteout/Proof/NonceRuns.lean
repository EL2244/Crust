import HelpedWhiteout.Statement.Nonces
import Flurry.Proof.HintForm
import ShortLived.Proof.Kept
import Common.Tools.Same
/-! # The game on nonces as a run of the pool and as a run of the leak machine -/
noncomputable section
namespace HelpedWhiteout.Nonces
open Common Flurry Classical Function
variable {I α β σ τ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool}

/-- From related states, both hosts answer through one program and reach related states. -/
def Joint (Rel : σ → τ → Prop) (p : Prog Q' R' (α × σ)) (p' : Prog Q' R' (α × τ)) : Prop :=
  ∃ (γ : Type) (J : Prog Q' R' γ) (f : γ → α) (a : γ → σ) (b : γ → τ), p.Same ((fun c => (f c, a c)) <$> J) ∧
    p'.Same ((fun c => (f c, b c)) <$> J) ∧ ∀ c, Rel (a c) (b c)
theorem serve_same {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {k' : (x : Q) → τ → Prog Q' R' (R x × τ)} {Rel : ℕ → σ → τ → Prop}
    (step : ∀ x s t m, (o x).toNat ≤ m → Rel m s t → Joint (Rel (m - (o x).toNat)) (k x s) (k' x t)) (p : Prog Q R α) :
    ∀ m s t, Law.Calls o p m → Rel m s t → (Prod.fst <$> p.serve k s).Same (Prod.fst <$> p.serve k' t) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => .refl _
  | draw l f ih => exact fun m s t c r => Prog.Same.sample_right l fun b hb => ih b m s t (c b hb) r
  | ask x f ih =>
    intro m s t c r
    obtain ⟨γ, J, g, a, b, e, e', rel⟩ := step x s t m c.1 r
    simp only [Prog.serve, ← Prog.bind_eq, _root_.map_bind]
    refine (e.left _).trans (.trans ?_ (e'.left _).symm)
    simp only [bind_map_left]
    exact .right J fun y => ih _ _ _ _ (c.2 _) (rel y)
theorem calls_bind {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (hp : p.Calls o a) (hf : ∀ x, Law.Calls o (f x) b) :
    Law.Calls o (p >>= f) (a + b) := by
  have mono : ∀ (p : Prog Q R β) (a b : ℕ), Law.Calls o p a → a ≤ b → Law.Calls o p b := fun p => by
    induction p with
    | ret x => exact fun _ _ _ _ => trivial
    | draw q k ih => exact fun a b h l x hx => ih x a b (h x hx) l
    | ask x k ih => exact fun a b h l => ⟨h.1.trans l, fun r => ih r _ _ (h.2 r) (Nat.sub_le_sub_right l _)⟩
  induction p generalizing a with
  | ret x => exact mono _ _ _ (hf x) (Nat.le_add_left _ _)
  | draw q k ih => exact fun x _ => ih x (hp x)
  | ask x k ih =>
    refine ⟨hp.1.trans (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (hp.2 r)
    rwa [show a + b - (o x).toNat = a - (o x).toNat + b by have := hp.1; omega]
theorem calls_serve {o' : Q' → Bool} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (hk : ∀ x s, (k x s).Calls o' (o x).toNat)
    (p : Prog Q R α) : ∀ m s, Law.Calls o p m → Law.Calls o' (Prod.fst <$> p.serve k s) m := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw l f ih => exact fun m s c b hb => ih b m s (c b hb)
  | ask x f ih =>
    intro m s c
    simp only [Prog.serve, ← Prog.bind_eq, _root_.map_bind]
    have := calls_bind (hk x s) fun r => ih r.1 _ r.2 (c.2 r.1)
    rwa [Nat.add_sub_cancel' c.1] at this

/-- The host of `beside`. -/
def host (h : (x : Q) → σ → PMF (R x × σ)) : (x : Bytes ⊕ Q) → σ → P (Two (fun _ => Out) R x × σ)
  | .inl y, s => (·, s) <$> call y
  | .inr x, s => sample (h x s)
theorem beside_eq (h : (x : Q) → σ → PMF (R x × σ)) (p : Beside R α) (s : σ) : Flurry.beside h p s = Prod.fst <$> p.serve (host h) s := by
  unfold Flurry.beside; congr 2; funext x s; cases x <;> rfl
theorem beside_serve (h : (x : Q') → σ → PMF (R' x × σ)) (g : (x : Q) → τ → Beside R' (R x × τ)) (p : Prog Q R α) (t : τ) (s : σ) :
    Flurry.beside h (Prod.fst <$> p.serve g t) s = Prod.fst <$>
      p.serve (fun x (u : τ × σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (g x u.1).serve (host h) u.2) (t, s) := by
  simp only [beside_eq, serve_map, serve_serve_pair, Functor.map_map]
theorem sample_map (l : PMF α) (f : α → β) : (sample (f <$> l) : Prog Q R β).Same (f <$> sample l) := fun _ h s => by
  rw [lawWith_map, lawWith_sample, lawWith_sample, PMF.monad_map_eq_map, PMF.map_comp, PMF.map_comp]; rfl
theorem sample_pure (a : α) : (sample (pure a) : Prog Q R α).Same (pure a) := fun _ h s => by
  rw [lawWith_sample]; exact PMF.pure_map _ _

variable (ρ : Row)
/-- The host that tests the budget, adds `c s` itself and leaves the nonces to the pool. -/
def pooled (s : Pair) : (x : Bytes ⊕ Call I) → Count I → Beside (Pool.Call.Reply (I := I)) (Two (fun _ => Out) Call.Reply x × Count I)
  | .inl y, k => (·, k) <$> call (Sum.inl y)
  | .inr (.early i), k => (·, k.more i) <$> call (Sum.inr (Pool.Call.early i))
  | .inr (.last i c), k => if k.Takes ρ i c then (fun r => (some (scale₂ c s + r), k.paid i c)) <$> call (Sum.inr (Pool.Call.last i))
      else pure (none, k)
/-- The host of `deferred`. -/
def asking : (x : Bytes ⊕ Call I) → Count I → Beside (fun _ : Ask => Option Pair) (Two (fun _ => Out) Call.Reply x × Count I)
  | .inl y, k => (·, k) <$> call (Sum.inl y)
  | .inr x, k => late ρ (fun a => call (Sum.inr a)) x k
theorem deferred_eq (D : Player I α) (A t) : deferred ρ D A t = Prod.fst <$> (D A t).serve (asking ρ) .empty := by
  unfold deferred; congr 2
/-- The host of `apart`. -/
def hinting (s : Pair) : (x : Bytes ⊕ Call I) → Count I → P (Two (fun _ => Out) Call.Reply x × Count I)
  | .inl y, k => (·, k) <$> call y
  | .inr x, k => late ρ (fun a => (fun r => some (scale₂ a.c s + r)) <$> sample (ρ.wide a.k)) x k
theorem apart_eq (D : Player I α) (s A t) : apart ρ D s A t = Prod.fst <$> (D A t).serve (hinting ρ s) .empty := by
  rw [apart, deferred_eq, via_map, via_serve]; congr 2; funext x k
  rcases x with y | i | ⟨i, c⟩ <;> simp only [asking, hinting, late, via_map, via_call, via_sample, via_ite, via_pure]
theorem deferred_calls {D : Player I α} {A t n} (c : Law.Calls Sum.isRight (D A t) n) :
    Law.Calls Sum.isRight (deferred ρ D A t) n := by
  rw [deferred_eq]
  refine calls_serve (fun x k => ?_) _ _ _ c
  rcases x with y | i | ⟨i, c⟩
  exacts [(Prog.Calls.call _).map, (Prog.Calls.sample _ _).map, .ite (Prog.Calls.call _).map (.pure _ _)]

variable {ρ} {p : Beside (Call.Reply (I := I)) α} {n : ℕ} (calls : Law.Calls Sum.isRight p n) (A : Mat) (s : Pair)
include calls
/-- With no nonce put off, the pool gives the real game. -/
theorem real_same : (Flurry.beside (real ρ A s) p (.empty, 0)).Same
    (Flurry.beside (Pool.world (fun _ => ρ) 0 A) (Prod.fst <$> p.serve (pooled ρ s) .empty) .empty) := by
  rw [beside_serve, beside_eq]
  refine serve_same (Rel := fun _ u v => u.1 = v.1 ∧ v.2.off = 0 ∧ v.2.sum = u.2 ∧ v.2.ahead = fun _ => none) ?_ p n _ _ calls
    ⟨rfl, rfl, rfl, rfl⟩
  rintro x ⟨k, _⟩ ⟨_, turn, _, sum, _⟩ m - r
  dsimp only at r ⊢
  obtain ⟨rfl, rfl, rfl, rfl⟩ := r
  rcases x with y | i | ⟨i, c⟩
  · exact ⟨_, call y, id, fun _ => _, fun _ => _, .refl _, .of_eq (by simp [pooled, host]; rfl), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · refine ⟨_, sample (ρ.wide 1), image A, _, fun x => (k.more i, ⟨turn + 1, 0, update sum i (sum i + x), fun _ => none⟩),
      sample_map _ _, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    simp only [pooled, host, serve_map, serve_call, Pool.world, Nat.not_lt_zero, if_false, Functor.map_map]
    exact ((sample_map _ _).map _).trans (.of_eq (by simp only [Functor.map_map]))
  · by_cases t : k.Takes ρ i c
    · refine ⟨_, sample (ρ.wide 1), fun x => some (scale₂ c s + (x + sum i)), fun _ => (k.paid i c, update sum i 0),
        fun x => (k.paid i c, ⟨turn, 0, update sum i 0, fun _ => none⟩), ?_, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
      · simp only [host, real, if_pos t]; exact sample_map _ _
      simp only [pooled, host, if_pos t, serve_map, serve_call, Pool.world, Functor.map_map]
      exact ((sample_map _ _).map _).trans (.of_eq (by simp [Functor.map_map]))
    · refine ⟨_, pure (), fun _ => none, fun _ => (k, sum), fun x => (k, ⟨turn, 0, sum, fun _ => none⟩), ?_, ?_,
        fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
      · simp only [host, real, if_neg t]; exact sample_pure _
      exact .of_eq (by simp only [pooled, if_neg t]; rfl)
/-- With all nonces put off, the pool gives uniform images and wide hints. -/
theorem late_same : (Flurry.beside (Pool.world (fun _ => ρ) n A) (Prod.fst <$> p.serve (pooled ρ s) .empty) .empty).Same
    (Prod.fst <$> p.serve (hinting ρ s) .empty) := by
  rw [beside_serve]
  refine serve_same (Rel := fun m v k => v.1 = k ∧ v.2.off = k.off ∧ v.2.sum = 0 ∧ (v.2.ahead = fun _ => none) ∧ v.2.turn + m ≤ n)
    ?_ p n _ _ calls ⟨rfl, rfl, rfl, rfl, (Nat.zero_add _).le⟩
  rintro x ⟨k, turn, _, _, _⟩ _ m l r
  dsimp only at r ⊢
  obtain ⟨rfl, rfl, rfl, rfl, b⟩ := r
  rcases x with y | i | ⟨i, c⟩
  · exact ⟨_, call y, id, fun _ => _, fun _ => _, .of_eq (by simp [pooled, host]; rfl), .refl _, fun _ => ⟨rfl, rfl, rfl, rfl, b⟩⟩
  · have l' : 1 ≤ m := l
    have b' : turn + m ≤ n := b
    refine ⟨_, sample (unif (Vec 6 Fq)), id, fun _ => (k.more i, ⟨turn + 1, (k.more i).off, 0, fun _ => none⟩), fun _ => k.more i,
      ?_, .refl _, fun _ => ⟨rfl, rfl, rfl, rfl, show turn + 1 + (m - 1) ≤ n by omega⟩⟩
    simp only [pooled, host, serve_map, serve_call, Pool.world, if_pos (show turn < n by omega), Functor.map_map]
    exact ((sample_map _ _).map _).trans (.of_eq (by simp only [Functor.map_map]; rfl))
  · have b' : turn + (m - 1) ≤ n := le_trans (by omega) (show turn + m ≤ n from b)
    by_cases t : k.Takes ρ i c
    · refine ⟨_, sample (ρ.wide (k.off i + 1)), fun x => some (scale₂ c s + x),
        fun x => (k.paid i c, ⟨turn, (k.paid i c).off, 0, fun _ => none⟩), fun _ => k.paid i c, ?_, ?_, fun _ => ⟨rfl, rfl, rfl, rfl, b'⟩⟩
      · simp only [pooled, host, if_pos t, serve_map, serve_call, Pool.world, Functor.map_map]
        exact ((sample_map _ _).map _).trans (.of_eq (by simp [Functor.map_map, Count.paid]))
      exact .of_eq (by simp only [hinting, late, if_pos t, Functor.map_map])
    · refine ⟨_, pure (), fun _ => none, fun _ => (k, ⟨turn, k.off, 0, fun _ => none⟩), fun _ => k, ?_, ?_,
        fun _ => ⟨rfl, rfl, rfl, rfl, b'⟩⟩
      · exact .of_eq (by simp only [pooled, if_neg t]; rfl)
      exact .of_eq (by simp only [hinting, late, if_neg t]; rfl)
/-- The leak machine takes each call that fits the budget. -/
theorem machine_same {π1 π2 a1 a2 : ℝ} (keeps : (2 < ρ.σ1 ∧ 2 < ρ.σ2) ∧
    ρ.B / (ρ.σ1 ^ 2 - 4) < 1 / a1 ^ 2 - 1 / π1 ^ 2 ∧ ρ.B / (ρ.σ2 ^ 2 - 4) < 1 / a2 ^ 2 - 1 / π2 ^ 2) :
    (Flurry.beside ((machine ρ π1 π2 a1 a2).hint s) (Prod.fst <$> p.serve (asking ρ) .empty) (machine ρ π1 π2 a1 a2).first).Same
      (Prod.fst <$> p.serve (hinting ρ s) .empty) := by
  set M := machine ρ π1 π2 a1 a2
  rw [beside_serve]
  refine serve_same (Rel := fun _ v k => v.1 = k ∧ ∃ S, Bridged.Form M (1 / a1 ^ 2 - 1 / π1 ^ 2) (1 / a2 ^ 2 - 1 / π2 ^ 2) 0 S v.2 ∧
    ∀ j l, (∀ c, Challenge.spec c (Challenge.zeta j) = Complex.normSq (ShortLived.atRoot c l)) → S (Challenge.zeta j) ≤ k.spent l)
    ?_ p n _ _ calls ⟨rfl, _, Bridged.first_eq ▸ Bridged.form_start .., fun _ _ _ => le_rfl⟩
  rintro (y | i | ⟨i, c⟩) ⟨k, b⟩ _ m - ⟨rfl, S, fm, bd⟩
  · exact ⟨_, call y, id, fun _ => _, fun _ => _, .of_eq (by simp [asking, host]), .refl _, fun _ => ⟨rfl, S, fm, bd⟩⟩
  · exact ⟨_, sample (unif (Vec 6 Fq)), id, fun _ => (k.more i, b), fun _ => k.more i,
      .of_eq (by simp only [asking, late, serve_map, serve_sample, Functor.map_map]; rfl), .refl _, fun _ => ⟨rfl, S, fm, bd⟩⟩
  by_cases t : k.Takes ρ i c
  swap
  · exact ⟨_, pure (), fun _ => none, fun _ => (k, b), fun _ => k, .of_eq (by simp only [asking, late, if_neg t]; rfl),
      .of_eq (by simp only [hinting, late, if_neg t]; rfl), fun _ => ⟨rfl, S, fm, bd⟩⟩
  let x : Ask := ⟨0, k.off i + 1, c⟩
  have fm' := Bridged.Form.step (x := x) fm
  have bd' : ∀ j l, (∀ c, Challenge.spec c (Challenge.zeta j) = Complex.normSq (ShortLived.atRoot c l)) →
      S (Challenge.zeta j) + 1 / x.k * Challenge.spec x.c (Challenge.zeta j) ≤ k.spent l + k.cost i c l := fun j l z => by
    refine add_le_add (bd j l z) (le_of_eq ?_)
    rw [z, Count.cost]; simp only [x]; push_cast; ring
  have takes : M.Takes x b := ⟨Nat.succ_pos _, fm'.posDef keeps.1.1 keeps.1.2 keeps.2.1 keeps.2.2 fun j => by
    obtain ⟨l, z⟩ := ShortLived.spec_zeta j
    exact (bd' j l z).trans (t l)⟩
  refine ⟨_, sample (ρ.wide (k.off i + 1)), fun r => some (scale₂ c s + r), fun _ => (k.paid i c, M.less x b), fun _ => k.paid i c,
    ?_, .of_eq (by simp only [hinting, late, if_pos t, Functor.map_map]), fun _ => ⟨rfl, _, fm', bd'⟩⟩
  simp only [asking, late, if_pos t, serve_map, serve_call, host, Machine.hint, Functor.map_map]
  rw [if_pos takes]
  exact ((sample_map _ _).map _).trans (.of_eq (by simp only [Functor.map_map]; rfl))
end HelpedWhiteout.Nonces
