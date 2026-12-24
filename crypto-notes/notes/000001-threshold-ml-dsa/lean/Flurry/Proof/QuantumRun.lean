import Flurry.Proof.QuantumSim
import Flurry.Proof.SetupCalls
/-! # The full game with some steps sent to an oracle, as one layer -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function Strong Hop
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w qI : ℕ}
  {Q X Z Z' I' T σ α β : Type} {R : Q → Type} {Y : X → Type} {V : Z → Type} {W : Z' → Type}

theorem readingAll_calls {o : Q → Bool} {c : Code G σ R} {a : ℕ} (h : ∀ y s, Law.Calls o (c.h y s) a) (A : Mat)
    (E : (f : Many G w) → Prop → (Fin f.m → Read) → Mem G → σ → α) (rho f s) :
    Law.Calls o (readingAll c A E rho f s) (7 * a * w) := by
  have := Nat.mul_le_mul_right (7 * a) f.few
  have k (y s) : Law.Calls o (c.callH y s) a := Law.calls_map.2 (h y s)
  have r (pk msg sg s) : Law.Calls o (recompute c.callH pk msg sg s) (a + a + a) :=
    calls_add (calls_add (k _ s) fun _ => calls_add (b := 0) (k _ _) fun _ => trivial) fun _ =>
      calls_add (b := 0) (k _ _) fun _ => trivial
  have v (pk m sg s) : Law.Calls o (verify c.callH pk m sg s) (a + a + a + a) :=
    calls_add (r _ _ _ s) fun _ => calls_add (b := 0) (k _ _) fun _ => trivial
  exact Law.calls_mono (calls_add (each_state (fun _ s => v _ _ _ s) s) fun _ => calls_add (b := 0)
    (each_state (fun _ s => r _ _ _ s) _) fun _ => trivial) (by nlinarith)
theorem aside_left (ν : (z : Z') → PMF (W z)) (p : Prog Z V α) (f : α → Prog (Z ⊕ Z') (Two V W) β) :
    aside ν ((p.via fun z => call (Sum.inl z)) >>= f) = p >>= fun a => aside ν (f a) := by
  unfold aside
  rw [serve_seq, Paths.keeps_left, bind_map_left, _root_.map_bind]
theorem calls_of_spends {o : Q → Bool} {p : Prog Q R α} {n : ℕ} {P} (h : Law.Spends o p n P) : Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem real_step (rho A) (x : Call G) (s) :
    Law.Calls (fun _ => true) ((step (real A) rho A x).run s) (if x.isHash then 1 else 2 * G.N + 4) := by
  rw [show s = (s.1, s.2) from rfl, step_run]
  refine Law.calls_map.2 (Law.calls_mono (calls_of_spends ((graded_within _ _).inner (real_within A s.1) rho A x s.2 trivial)) ?_)
  cases x <;> simp only [Costs.step, Call.isHash, if_true, Bool.false_eq_true, if_false] <;> omega

abbrev Side (X : Type) (Y : X → Type) := Two (fun _ : Bytes => Out) Y
def lowOf : (x : Bytes ⊕ GIn G) → Prog ((Bytes ⊕ X) ⊕ GIn G) (Two (Side X Y) GIn.Ans) (Low G x)
  | .inl y => (call (Sum.inl y) : Prog _ (Side X Y) Out).via fun z => call (Sum.inl z)
  | .inr x => call (Sum.inr x)
def under (e : (x : Ext G K) → Prog (Bytes ⊕ X) (Side X Y) (x.Ans I)) (a : Rho × Mat) : (x : Call G ⊕ Ext G K) → Mem G × Secrets G →
    Prog ((Bytes ⊕ X) ⊕ GIn G) (Two (Side X Y) GIn.Ans) (Below G I K x × Mem G × Secrets G)
  | .inl x, s => ((step (real a.2) a.1 a.2 x).run s).via lowOf
  | .inr x, s => (·, s) <$> (((e x).via fun z => call (Sum.inl z)) >>= x.hashed fun s h i j => call (Sum.inr (keyAt s h i j)))
variable (S : Strings G K) (strict : Prop) (pre : I' → Prog (Bytes ⊕ X) (Side X Y) T) (ek : T → Party G → K.EK)
  (own : T → Party G → PairKey) (vk : T → Party G → I.PK) (e : T → (x : Ext G K) → Prog (Bytes ⊕ X) (Side X Y) (x.Ans I))
  (out : Many G w × Prop × Desk G I K → Prop → Mem G → α)
def runHost (u : T × Rho × Mat) (x : Move G I K) (s : Desk G I K × Mem G × Secrets G) :
    Prog ((Bytes ⊕ X) ⊕ GIn G) (Two (Side X Y) GIn.Ans) (x.Reply × Desk G I K × Mem G × Secrets G) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((host S strict (ek u.1) (own u.1) x).run s.1).serve (under (e u.1) u.2) s.2
def runLast (o : Output G I w) (s : (T × Rho × Mat) × Desk G I K × Mem G × Secrets G) :
    Prog ((Bytes ⊕ X) ⊕ GIn G) (Two (Side X Y) GIn.Ans) α := do
  let r ← ((certified S o).run s.2.1).serve (under (e s.1.1) s.1.2) s.2.2
  let v ← (readingAll (real s.1.2.2) s.1.2.2 (fun _ ok _ m _ => out (o.f, r.1.1.isSome, r.1.2) ok m) s.1.2.1 o.f r.2.2).via lowOf
  pure (v.1 r.2.1 v.2)
def runL : Layer ((Rho × Mat) × (Party G → I.PK) × (Party G → K.EK)) (Move.Reply (G := G) (I := I) (K := K)) (Output G I w) I'
    (Side X Y) α :=
  ⟨(T × Rho × Mat) × Desk G I K × Mem G × Secrets G, GIn G, GIn.Ans, GIn.law,
    fun i => do
      let t ← (pre i).via fun z => call (Sum.inl z); let a ← sample (unif (Rho × Mat))
      pure ((a, vk t, ek t), (t, a), ⟨none, vk t, fun _ _ => none, ∅, [], []⟩, .empty, ⟨Mem.named, 0, 0, 0⟩),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> runHost S strict ek own e s.1 x s.2, runLast S e out⟩
theorem run_eq (e : (x : Ext G K) → Prog (Bytes ⊕ X) (Side X Y) (x.Ans I)) (p) :
    run (fun y => call (Sum.inl y)) e p out = aside GIn.law (do
      let a ← sample (unif (Rho × Mat))
      let y ← (p a).serve (under e a) (.empty, ⟨Mem.named, 0, 0, 0⟩)
      let v ← (readingAll (real a.2) a.2 (fun _ ok _ m _ => out y.1 ok m) a.1 y.1.1 y.2.2).via lowOf
      pure (v.1 y.2.1 v.2)) := rfl
theorem run_runL (𝒜 : Adversary G I K w) (i : I') : (runL S strict pre ek own vk e out).run 𝒜 i =
    pre i >>= fun t => run (fun y => call (Sum.inl y)) (e t) (front S strict (ek t) (own t) (vk t) 𝒜) out := by
  simp only [run_eq]
  rw [← aside_left]
  refine congrArg (aside GIn.law) ((LawfulMonad.bind_assoc _ _ _).trans (congrArg _ (funext fun t =>
    congrArg (Prog.draw _) (funext fun a => ?_))))
  show (𝒜 (a, vk t, ek t)).serve (fun x (s : (T × Rho × Mat) × Desk G I K × Mem G × Secrets G) =>
    (fun r => (r.1, s.1, r.2)) <$> runHost S strict ek own e s.1 x s.2) ((t, a), ⟨none, vk t, fun _ _ => none, ∅, [], []⟩, .empty,
    ⟨Mem.named, 0, 0, 0⟩) >>= (fun r => runLast S e out r.1 r.2) = _
  rw [serve_const (runHost S strict ek own e), bind_map_left]
  simp only [front, serve_seq, serve_serve_pair, bind_map_left, LawfulMonad.bind_assoc, serve_pure, pure_bind]
  rfl
theorem shaped_runL (N0 : 0 < G.N) (bd : Bounded I K qI) (h1 : ∀ i, Law.Calls Sum.isLeft (pre i) (2 * (G.N * qI)))
    (h2 : ∀ t x, Law.Calls Sum.isLeft (e t x) qI) (j : ℕ) :
    Shaped (runL S strict pre ek own vk e out) Move.isHash Sum.isLeft (fun _ => ()) (fun _ => True) (max · 1)
      (4 * (G.N + 2) + 2 * G.N ^ 2 * ((G.N + 2) * (qI + 1)) + 7 * w) j False := by
  let m : (Bytes ⊕ X) ⊕ GIn G → Bool := Sum.elim Sum.isLeft fun _ => true
  have left {β} {p : Prog (Bytes ⊕ X) (Side X Y) β} {n} (h : Law.Calls Sum.isLeft p n) :
      Law.Calls m (p.via (R' := Two (Side X Y) GIn.Ans) fun z => call (Sum.inl z)) n :=
    calls_via (o := Sum.isLeft) (fun z => call (Sum.inl z)) (fun _ => And.intro le_rfl fun _ => trivial) h
  have low {β} {p : Prog (Bytes ⊕ GIn G) (Low G) β} {n} (h : Law.Calls (fun _ => true) p n) :
      Law.Calls m (p.via (lowOf (X := X) (Y := Y))) n :=
    calls_via (o := fun _ => true) lowOf (fun | .inl _ => And.intro le_rfl fun _ => trivial | .inr _ => And.intro le_rfl fun _ => trivial) h
  have u1 (t a) (x : Call G) (s) : Law.Calls m (under (e t) a (.inl x) s) (if x.isHash then G.N + 2 else 2 * (G.N + 2)) :=
    low (Law.calls_mono (real_step a.1 a.2 x s) (by split_ifs <;> omega))
  have u2 (t a) (x : Ext G K) (s) : Law.Calls m (under (e t) a (.inr x) s) ((G.N + 2) * (qI + 1)) :=
    Law.calls_map.2 (Law.calls_mono (calls_add (b := 1) (left (h2 t x))
      (calls_hashed (fun _ _ _ _ => by exact ⟨le_rfl, fun _ => trivial⟩) x)) (by nlinarith))
  have he : (G.N + 2) * qI ≤ (G.N + 2) * (qI + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have l1 : G.N ≤ G.N ^ 2 := Nat.le_self_pow two_ne_zero _
  have l2 := Nat.mul_le_mul_right ((G.N + 2) * (qI + 1)) l1
  refine ⟨fun _ x => match x with
      | .core (.g x) => some <$> call (Sum.inr x) | .core (.h y) => some <$> call (Sum.inl (Sum.inl y)) | _ => pure none,
    fun _ => True, ⟨fun s x hx => ?_, fun _ x k hx => ?_⟩, ⟨fun i => ?_, fun x s hx _ => ?_, fun o s _ => ?_⟩,
    fun _ _ => trivial, False.elim⟩
  · rcases x with x | _ | _ | _ | _ <;> try cases hx
    cases x <;> cases hx
    all_goals
      simp only [runL, runHost, host, below, act_run_bind, get_run, test_run, up_run, pure_bind, if_true, need_run, bind_map_left]; rfl
  · rcases x with x | _ | _ | _ | _ <;> try cases hx
    cases x <;> cases hx
    · exact ⟨le_max_right .., fun _ => trivial⟩
    · exact ⟨rfl, le_max_left .., fun _ => trivial⟩
  · exact Law.spends_of_calls (calls_add (b := 0) (left (h1 i)) fun _ _ _ => trivial) (by nlinarith) fun _ _ _ => trivial
  · refine Law.spends_of_calls (Law.calls_map.2 (Law.calls_map.2 (pays_host (u1 _ _) (u2 _ _) bd he S strict _ _ N0 x _ _))) ?_
      fun _ _ _ => trivial
    rw [if_neg hx]; omega
  · have P := graded_pays (o := m) (H := under (e s.1.1) s.1.2)
    have c : Pays m (under (e s.1.1) s.1.2) (G.N * ((G.N + 2) * (qI + 1))) _ (certified S o) :=
      P.front pays_get fun _ => P.front (P.need _ _) fun _ => P.front (P.need _ _) fun _ => P.back
        (P.each fun _ => Graded.ite _ (pays_passes (u1 _ _) bd he _ _ _) (P.mono _ _ _ _ (P.pure _) (Nat.zero_le _))) _
    exact Law.calls_mono (calls_add (c _ _) fun _ => calls_add (b := 0) (low (readingAll_calls (o := fun _ => true) (c := real _) (a := 1)
      (fun _ _ => And.intro le_rfl fun _ => trivial) _ _ _ _ _)) fun _ => trivial) (by nlinarith)
end Flurry.Setup
