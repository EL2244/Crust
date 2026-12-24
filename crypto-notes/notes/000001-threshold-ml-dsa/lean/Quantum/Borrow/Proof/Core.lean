import Quantum.Borrow.Statement
import Quantum.Lift.Proof.Blocks
import Quantum.Lift.Proof.Ladder
import Quantum.Lift.Proof.Degree
import Common.Ladder.Proof.Published
/-! # Borrowed oracles: the distribution and the circuit -/
noncomputable section
namespace Quantum.Borrow
open Classical Common Common.Ladder Function Lifting
variable {X O Z Q G I α β γ σ : Type} {V : Z → Type} {R : Q → Type} {RG : G → Type}

theorem plain_each {o : Q → Bool} : ∀ {n : ℕ} (e : Fin n → X) (c : X → Prog Q R O), (∀ i, Law.Plain o (c (e i)) 1) →
    ∀ (g : (Fin n → O) → β), Law.Plain o (g <$> each n fun i => c (e i)) n
  | 0, _, _, _, _ => trivial
  | n + 1, e, c, h, g => by
    have one : ∀ (p : Prog Q R O) (f : O → Prog Q R β), Law.Plain o p 1 → (∀ a, Law.Plain o (f a) n) →
        Law.Plain o (p >>= f) (n + 1) := fun p f hp hf => by
      cases p with
      | ret a => exact (hf a).mono (Nat.le_succ n)
      | draw => exact hp.elim
      | ask x k =>
        refine ⟨hp.1, Nat.succ_pos n, fun r => ?_⟩
        have := hp.2.2 r
        cases hk : k r with
        | ret a => show Law.Plain o ((k r).bind f) n; rw [hk]; exact hf a
        | draw => rw [hk] at this; exact this.elim
        | ask => rw [hk] at this; exact absurd this.2.1 (by simp)
    rw [each, _root_.map_bind]
    refine one _ _ (h 0) fun a => ?_
    rw [_root_.map_bind]
    exact plain_each (fun i => e i.succ) c (fun i => h i.succ) fun v => g (Fin.cons a v)
/-- Calls at different new points give independent values. -/
theorem lazy_each (κ : PMF O) : ∀ {n : ℕ} (e : Fin n → X), Injective e → ∀ (T : X → Option O), (∀ i, T (e i) = none) →
    lazy (V := fun _ => O) (fun _ => κ) (each n fun i => call (e i)) T = each n fun _ => κ
  | 0, _, _, _, _ => rfl
  | n + 1, e, he, T, hT => by
    rw [each, each]
    refine (Common.lazy_ask_none (ν := fun _ => κ) (V := fun _ => O) _ (hT 0)).trans (congrArg κ.bind (funext fun a => ?_))
    refine (Common.lazy_map (ν := fun _ => κ) (V := fun _ => O) (fun v => (Fin.cons a v : Fin (n + 1) → O)) _ _).trans ?_
    rw [lazy_each κ (fun i => e i.succ) (he.comp (Fin.succ_injective n)) _ fun i => by
      rw [update_of_ne fun c => Fin.succ_ne_zero i (he c), hT]]
    rfl
variable (ρ : Room X O Z V)
def Block (x : X) : X ⊕ Z → Prop
  | .inl y => x = ρ.move y
  | .inr z => ∃ i, x = ρ.spot (z, i)
theorem plain_lend {o : X → Bool} (c : X ⊕ Z) (h : ∀ x, Block ρ x c → o x) :
    Law.Plain o (ρ.lend c) (max 1 ρ.k) := by
  rcases c with y | z
  · exact ⟨h _ rfl, by omega, fun _ => trivial⟩
  · exact (plain_each (fun i => ρ.spot (z, i)) call (fun i => ⟨h _ ⟨i, rfl⟩, one_pos, fun _ => trivial⟩) _).mono (le_max_right ..)
theorem lazy_lend (κ : PMF O) (p : Prog (X ⊕ Z) (Two (fun _ => O) V) α) :
    lazy (V := fun _ => O) (fun _ => κ) (p.via ρ.lend) (fun _ => none) = lazy (lawsOf (fun _ => κ) (ρ.cell κ)) p fun _ => none := by
  refine blocks (fun x c => decide (Block ρ x c)) ?_ ρ.lend _
    (fun c => plain_lend ρ c fun x h => decide_eq_true h) (fun c => ?_) p
  · rintro x (y | z) (y' | z') h h' <;> replace h := of_decide_eq_true h <;> replace h' := of_decide_eq_true h'
    · exact congrArg _ (Sum.inl_injective (@ρ.apart (.inl y) (.inl y') (Eq.trans (Eq.symm h) h')))
    · obtain ⟨i, h'⟩ := h'; cases @ρ.apart (.inl y) (.inr (z', i)) (Eq.trans (Eq.symm h) h')
    · obtain ⟨i, h⟩ := h; cases @ρ.apart (.inr (z, i)) (.inl y') (h.symm.trans h')
    · obtain ⟨i, h⟩ := h; obtain ⟨i', h'⟩ := h'
      cases @ρ.apart (.inr (z, i)) (.inr (z', i')) (h.symm.trans h'); rfl
  · rcases c with y | z
    · exact PMF.bind_pure κ
    · refine (Common.lazy_map (ν := fun _ => κ) (V := fun _ => O) _ _ _).trans ?_
      rw [lazy_each κ _ (fun i i' h => by cases @ρ.apart (.inr (z, i)) (.inr (z, i')) h; rfl) _ fun _ => rfl]
      rfl
theorem lends : Lends := fun X O Z α V ρ κ p => by
  have j : (joined (fun _ => none) fun _ => none : (c : X ⊕ Z) → Option (Two (fun _ => O) V c)) = fun _ => none :=
    funext fun c => by cases c <;> rfl
  rw [Ladder.law_random, Ladder.law_random, lazy_lend, ← j, lazy_joined]; rfl

/-! ## Code with no state -/
section Stateless
variable {S : Regs} (g : (x : Q) → Prog G RG (R x)) (fin : α → β) {o : Q → Bool} {a : G → Bool} {m : ℕ}
theorem run_via (p : Prog Q R α) :
    (p.serve (fun c (u : Unit) => (·, u) <$> g c) () >>= fun r => pure (fin r.1)) = fin <$> p.via g := by
  rw [Lifting.serve_via (fun _ : Unit => g) p (), bind_map_left]; rfl
theorem caps_via (hm : ∀ x, Law.Calls a (g x) (m * (o x).toNat)) {t : Tree S Q R α} {ok ok' q d h} (ht : t.Caps o ok q d h)
    (hok : ∀ f, ok f → ok' (Prod.fst <$> f.serve (fun c (u : Unit) => (·, u) <$> g c) ())) :
    (t.serve (fun c (u : Unit) => (·, u) <$> g c) (fun a _ => pure (fin a)) ()).Caps a ok' q d (m * h) := by
  induction t generalizing q d h with
  | ret b => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb)
  | ask x k ih =>
    refine caps_after.2 (Law.spends_map.2 (Law.spends_of_calls (hm x) (Nat.mul_le_mul_left m ht.1) fun r n hn => ?_))
    exact (ih r (ht.2 r)).mono (fun _ u => u) le_rfl le_rfl (by rw [Nat.mul_sub]; omega)
  | act n op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
  | layer l f k ih => exact ⟨fun x => hok _ (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
theorem shadow_via (A : Attacker I Q R α) (i : I) : fin <$> (A.shadow i).via g =
    (A.inside ⟨Unit, fun i => pure (i, ()), fun c u => (·, u) <$> g c, fun a _ => pure (fin a)⟩).shadow i :=
  (run_via g fin _).symm.trans (shadow_serve_eq (h := fun c (u : Unit) => (·, u) <$> g c)
    (fun a _ => pure (fin a)) (t := A.tree i) (every_true _ stays_unit) A.start ())
theorem same_via (A : Attacker I Q R α) (i : I) : Same (fin <$> (A.shadow i).via g)
    ((A.inside ⟨Unit, fun i => pure (i, ()), fun c u => (·, u) <$> g c, fun a _ => pure (fin a)⟩).shadow i) := fun _ h s =>
  congrArg (lawWith h · s) (shadow_via g fin A i)
end Stateless
theorem circuit : Circuit := by
  intro X O Z I α β V ρ fin A q d h B m
  have pl (c) : Law.Plain (fun _ => true) (ρ.lend c) m := plain_lend ρ c fun _ _ => rfl
  refine ⟨fun p i => run_via ρ.lend fin (p i), fun j u => ⟨⟨u.1, fun i => ?_⟩, same_via ρ.lend fin A⟩,
    fun enc code k1 e1 e2 u => pads _ _ _ _ B _ _ (fun _ => code) q d h ⟨u.1, fun i => ?_⟩⟩
  · exact caps_via ρ.lend fin (fun c => by simpa using (pl c).calls) (u.2 i) fun f v =>
      plain_served (fun c s _ => ⟨_, pl c, rfl⟩) v ()
  · have m1 : m = 1 := by simp [m, k1]
    have := caps_via (m := 1) (a := fun _ => true) (ok' := Known (fun _ => true) fun _ => code) ρ.lend fin
      (fun c => by simpa [m1] using (pl c).calls) (u.2 i) fun f v => known_one (fun c s _ => ?_) f () v
    · rwa [one_mul] at this
    · obtain ⟨k, move, spot, read, apart⟩ := ρ
      obtain rfl : k = 1 := k1
      rcases c with x | z
      · exact .inr ⟨move x, id, rfl, rfl, e1 x⟩
      · refine .inr ⟨spot (z, 0), fun o => read z fun _ => o, rfl, ?_, e2 z⟩
        refine congrArg (Prog.ask _) (funext fun o => congrArg (fun v => Prog.ret (read z v, s)) (funext fun i => ?_))
        rw [Fin.fin_one_eq_zero i]; rfl
theorem nearly : Nearly := by
  intro Z I α σ V _ ν ν' δ A pre post j q d h n₁ n₂ hδ near u h₁ h₂ game
  obtain ⟨c, same⟩ := around_meets A (fun _ : Unit => pre) post u (fun _ => h₁) h₂
  let : ∀ c : Bytes ⊕ Z, Fintype (Two (fun _ => Out) V c) := fun
    | .inl _ => (Fintype.ofFinite Out : Fintype Out)
    | .inr z => (inferInstance : Fintype (V z))
  have := Weights.tilted _ _ (A.around (fun _ : Unit => pre) post) j q d _ c (fun | .inl _ => unif Out | .inr z => ν z)
    (fun | .inl _ => unif Out | .inr z => ν' z) δ hδ fun
      | .inl _, v => by rw [sub_self, abs_zero]; exact mul_nonneg hδ ENNReal.toReal_nonneg
      | .inr z, v => near z v
  have e (μ : (z : Z) → PMF (V z)) : (World.romWith μ).Pr game = (World.romWith μ).Pr ((A.around (fun _ : Unit => pre) post).shadow ()) :=
    pr_eq_of_same (same ())
  rw [e, e]
  refine this.trans (le_of_eq ?_)
  push_cast; ring
end Quantum.Borrow
