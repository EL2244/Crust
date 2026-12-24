import Freshet.Dealing.Witness.Design
import Freshet.Dealing.Witness.FalseRows
import Freshet.Dealing.Proof.VouchEuf
import ShortLived.Witness.Sure
/-! # Freshet, the preparation: the game can be won

Controls on the event `Ending.Forged` of the joined claims (`Dealing.Statement.Joined`), at the design's size.

* `LaxWins`: with an identity scheme that accepts everything, a forger with three calls of `H` wins for sure in a setting
  that meets all premises of the joined bound. The win falls on the term `forged`, which cannot be dropped from
  `Simulates`.
* `GuessWins`: with ML-DSA-65 for identity keys, a forger with no move wins with positive chance, by guessing.
* `Unfit`: the premise `Fit` alone does not make the game winnable, and the small setting of the honest run is no setting
  of the joined bound. -/
set_option exponentiation.threshold 600
noncomputable section
namespace Freshet.Dealing.Witness
open Common ShortLived Classical Finset Function
open ShortLived.Witness (sure zeroSig zeroAt accepts_zero)

/-! ## The claims -/
/-- An identity scheme that accepts every signature. -/
def lax : SigScheme Bytes fun _ => Out :=
  ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
/-- The design with one session of one key, and that scheme for identity keys. -/
def laxDesign : Setting := { design 1 1 [] (fun _ => 0) with Γ := lax }
/-- A block of view 0. -/
def block0 : Bytes := List.replicate 8 0
/-- The adversary's call of `H`. -/
def callH {G : Setting} (x : Bytes) : Prog (Move G) Move.Reply Out :=
  (fun o : Option Out => o.getD 0) <$> call (Move.call (.h x))
/-- The forger signs under the key vector 0, which anyone can do, and lists the first nine parties on its card. -/
def laxForger : Adversary laxDesign := fun i => do
  let sig ← zeroSig callH i.1 (Core.formatted 0 block0)
  pure ⟨PK.of i.1 0, [], Fin.castLEEmb (show 9 ≤ 25 by decide), fun _ => (), block0, 0, sig⟩

/-- **The game can be won, and the win falls on the identity keys.** The setting meets the premises of `Unforgeable`. With
three calls of `H` and no other move the forger wins for sure, and so does `toEuf` against the key of each party. The views
game under `toViews` is won with chance 0 and the loss of the dealing is under `2^-250`, so `Simulates` fails with the term
`forged` struck out. -/
def LaxWins : Prop := laxDesign.Fit ∧ laxDesign.SchemeCalls 0 ∧
  laxDesign.views.S.Fit row8.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) ∧ Core.ImageNear laxDesign.views.S Rows.imageE (1 / 2 ^ 200) ∧
  (∀ i, (laxForger i).Calls Move.isHash 3 ∧ (laxForger i).Calls (fun x => !Move.isHash x) 0) ∧
  chance laxForger Ending.Forged = 1 ∧ (∀ j, laxDesign.Γ.euf World.rom.env (toEuf laxForger j) = 1) ∧
  Views.chance laxDesign.views Views.fewFinal (toViews laxForger) = 0 ∧
  lossDeal laxDesign (3 + 0 * laxDesign.perMove) ≤ 1 / 2 ^ 250

/-- **A forger wins by guessing.** At the design, with ML-DSA-65 for identity keys, a forger with no move wins with positive
chance: it guesses the matrix, identity keys with the secret 0, and the values of `H`. So the verifier's tests can pass. -/
def GuessWins : Prop := ∀ (U K : ℕ) (pre : Bytes) (first : Fin U → ℕ),
  ∃ 𝒜 : Adversary (design U K pre first), (∀ i, (𝒜 i).Calls (fun _ => true) 0) ∧ 0 < chance 𝒜 Ending.Forged

/-- The design with terms that cover no view. -/
def noCover (U K : ℕ) (pre : Bytes) (first : Fin U → ℕ) : Setting :=
  { design U K pre first with covers := fun _ _ => False }
/-- **Two limits of the premises and of the small setting.** `Fit` asks only that terms cover no view outside their key's range.
So it also holds where no card covers a view, and there nobody wins. The setting `tiny` has the budget 0, so it meets the
premises of the one-signer bound at no widths and is no setting of `Unforgeable`. -/
def Unfit : Prop := (∀ (U K : ℕ) (pre : Bytes) (first : Fin U → ℕ), 1 ≤ K →
    (noCover U K pre first).Fit ∧ ∀ 𝒜 : Adversary (noCover U K pre first), chance 𝒜 Ending.Forged = 0) ∧
  ∀ (W : Widths) (eS μ : ℝ), ¬ tiny.views.S.Fit W eS μ

namespace Wins
/-! ## Proofs: tools -/
theorem each_const {Q : Type} {R : Q → Type} {β : Type} (n : ℕ) (c : β) :
    (each n fun _ => (pure c : Prog Q R β)) = pure (fun _ => c) := by
  induction n with
  | zero => exact congrArg (pure : _ → Prog Q R _) (funext fun i => i.elim0)
  | succ n ih =>
    show ((pure c : Prog Q R β) >>= fun a => each n (fun _ => (pure c : Prog Q R β)) >>= fun v =>
      pure (Fin.cons a v : Fin (n + 1) → β)) = _
    rw [ih]
    exact congrArg (pure : _ → Prog Q R _) (funext fun i => Fin.cases rfl (fun _ => rfl) i)
theorem lazy_zero {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} (h : Leaves Not p) :
    (lazy ν p (fun _ => none) True).toReal = 0 := by
  rw [(PMF.apply_eq_zero_iff _ _).2 fun hx => RangeKeys.lazy_leaves ν h _ _ hx trivial, ENNReal.toReal_zero]
/-- A property of states that each answer to an unmarked call keeps holds after a run with no marked call. -/
theorem leaves_serve {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {B : σ → Prop}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (stay : ∀ x s, o x = false → B s → Leaves (fun r => B r.2) (h x s))
    {p : Prog Q R α} (hp : p.Calls o 0) {s : σ} (hs : B s) : Leaves (fun r => B r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw q k ih => exact fun b => ih b (hp b) hs
  | ask x k ih =>
    have hx : o x = false := by have := hp.1; cases h : o x <;> simp_all
    exact RangeKeys.leaves_bind (stay x s hx hs) fun r hr => ih r.1 (by simpa using hp.2 r.1) hr
theorem finalizers_empty {G : Setting} (a : Rho × Mat) (pk : PK) (M : Bytes) :
    (State.empty : State G).finalizers a pk M = ∅ := by
  ext l; simp [State.finalizers, State.empty, Process.empty]
/-- The verifier's tests pass if each vouch passes, the terms cover the view and the stock verifier accepts. -/
theorem passes_of {G : Setting} (g : Oracles G) (a : Rho × Mat) (pub : Keys G) (F : Forgery G)
    (c : ∀ i : Fin G.D, fixed (fun x => g (.h x)) (G.Γ.verify (pub (F.who i)) (G.str F.pk F.terms) (F.vouches i)) = .pure True)
    (o : fixed g (accepts (fun x => (read (.h x) : O G Out)) 55 F.pk (Core.formatted F.salt F.M) F.sig) = .pure True)
    (hc : G.covers F.terms (G.view F.M)) (hA : F.pk.A = a.2) : fixed g (passes a pub F) = .pure True := by
  have e : ∀ x, fixed g (read (.h x) : O G Out) = .pure (g (.h x)) := fun _ => rfl
  unfold passes
  rw [fixed_then (fixed_each (v := fun _ => True) fun i => (fixed_via' g e _).trans (c i)), fixed_then o]
  exact congrArg PMF.pure (eq_true ⟨fun _ _ => trivial, hc, fun _ => hA, trivial⟩)

/-! ## Proofs: the scheme that accepts everything -/
/-- The forger's output under fixed values. -/
def laxOut (g : Oracles laxDesign) (a : Rho × Mat) : Forgery laxDesign :=
  ⟨PK.of a 0, [], Fin.castLEEmb (show 9 ≤ 25 by decide), fun _ => (), block0, 0,
    zeroAt (fun x => g (.h x)) a (Core.formatted 0 block0)⟩
theorem lax_keys {Q : Type} {R : Q → Type} (h : Bytes → Prog Q R Out) : (each laxDesign.N fun _ => laxDesign.Γ.keygen.via h) =
    (pure fun _ => (((), ()) : laxDesign.Γ.PK × laxDesign.Γ.SK) : Prog Q R _) := each_const _ _
theorem lax_passes (g : Oracles laxDesign) (a : Rho × Mat) (pub : Keys laxDesign) :
    fixed g (passes a pub (laxOut g a)) = .pure True := by
  have e : ∀ x, fixed g (read (.h x) : O laxDesign Out) = .pure (g (.h x)) := fun _ => rfl
  have o : fixed g (accepts (fun x => (read (.h x) : O laxDesign Out)) 55 (laxOut g a).pk
      (Core.formatted (laxOut g a).salt (laxOut g a).M) (laxOut g a).sig) = .pure True :=
    accepts_zero e a (Core.formatted 0 block0)
  refine passes_of g a pub _ (fun _ => rfl) o ?_ rfl
  show numOf ((List.replicate 8 (0 : Fin 256)).take 8).reverse / 1024 = numOf (List.drop 64 [])
  decide
theorem lax_play (g : Oracles laxDesign) (a : Rho × Mat) :
    fixed g (play a laxForger) = .pure ⟨a, fun _ => (), laxOut g a, True, .empty⟩ := by
  have run : ∀ pub sk, fixed g (((laxForger (a, pub)).serve (host a) .empty).via (below sk)) = .pure (laxOut g a, .empty) :=
    fun _ _ => rfl
  unfold play
  rw [lax_keys]
  exact (fixed_then rfl _).trans ((fixed_then (run _ _) _).trans (fixed_then (lax_passes g a _) _))
theorem lax_chance : chance laxForger Ending.Forged = 1 := by
  refine sure _ fun g => ?_
  show fixed g (game laxForger >>= fun e => pure (Ending.Forged e)) = _
  unfold game
  rw [fixed_bind', fixed_bind', ShortLived.Witness.fixed_sample, PMF.bind_bind]
  refine (congrArg _ (funext fun a => ?_)).trans (PMF.bind_const _ _)
  rw [lax_play, PMF.pure_bind]
  refine congrArg PMF.pure (eq_true ⟨trivial, ?_⟩)
  show #((State.empty : State laxDesign).finalizers a (PK.of a 0) block0) < 25 - 2 * ((25 - 1) / 3)
  rw [finalizers_empty]; decide
theorem lax_euf (j : Party laxDesign) : laxDesign.Γ.euf World.rom.env (toEuf laxForger j) = 1 := by
  rw [euf_eq]
  refine sure _ fun g => ?_
  unfold eufGame
  rw [lax_keys]
  refine (fixed_then (x := (((), ()) : laxDesign.Γ.PK × laxDesign.Γ.SK)) rfl _).trans ?_
  rw [fixed_bind', ShortLived.Witness.fixed_sample]
  refine (congrArg _ (funext fun a => ?_)).trans (PMF.bind_const _ _)
  have run : ∀ pub sk k, fixed g (((laxForger (a, pub)).serve (host a) .empty).serve (logged j sk k) []) =
      .pure ((laxOut g a, .empty), []) := fun _ _ _ => rfl
  refine (fixed_then rfl _).trans ((fixed_then (run _ _ _) _).trans ?_)
  exact congrArg PMF.pure (eq_true ⟨trivial, List.not_mem_nil⟩)
theorem lax_views : Views.chance laxDesign.views Views.fewFinal (toViews laxForger) = 0 := by
  refine lazy_zero _ fun a => ?_
  have calls : (toViews laxForger a).Calls (fun m => !m.isH) 0 := by
    unfold toViews behind playing
    rw [lax_keys]
    exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  have run := leaves_serve (B := fun s : Views.State laxDesign.views => s.keys = fun _ => none)
    (h := Views.step laxDesign.views a) (fun x s hx hs => by
      cases x with
      | hash y => exact fun _ => hs
      | _ => simp [Views.Move.isH] at hx) calls (s := .empty) rfl
  have fin : Leaves Not ((toViews laxForger a).serve (Views.step laxDesign.views a) .empty >>= fun r =>
      Views.valid a r.2 r.1 >>= fun ok => pure (ok ∧ Views.fewFinal r.2 r.1.M)) := by
    refine RangeKeys.leaves_bind run fun r hr => ?_
    simp only [Views.valid, hr]
    exact fun h => h.1
  exact fin
theorem lax_loss : lossDeal laxDesign (3 + 0 * laxDesign.perMove) ≤ 1 / 2 ^ 250 := by
  have hc : (laxDesign.N - laxDesign.f).choose (laxDesign.f + 2) = 19448 := by
    show Nat.choose (25 - (25 - 1) / 3) ((25 - 1) / 3 + 2) = _
    norm_num [Nat.choose]
  have hl : laxDesign.Λ = 433 := rfl
  have hr : laxDesign.reps = 16 := rfl
  have hn : laxDesign.N = 25 := rfl
  have hu : laxDesign.U = 1 := rfl
  unfold lossDeal
  rw [hc, hl, hr, hn, hu]
  norm_num [Common.q]
theorem lax_wins : LaxWins := by
  obtain ⟨h1, -, h3, -, h5, -⟩ := joined_fit 1 1 [] (fun _ => 0) le_rfl
  refine ⟨h1, ⟨trivial, fun _ _ => trivial⟩, h3, h5, fun i => ⟨?_, ?_⟩, lax_chance, lax_euf, lax_views, lax_loss⟩
  · exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩

/-! ## Proofs: a win by guessing -/
theorem each_support {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α}
    (h : ∀ i, v i ∈ (fixed g (f i)).support) : v ∈ (fixed g (each n f)).support := by
  induction n with
  | zero => exact (PMF.mem_support_pure_iff _ _).2 (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each, fixed_bind', PMF.mem_support_bind_iff]
    refine ⟨v 0, h 0, ?_⟩
    rw [fixed_bind', PMF.mem_support_bind_iff]
    exact ⟨_, ih fun i => h i.succ, (PMF.mem_support_pure_iff _ _).2 (Fin.cons_self_tail v).symm⟩
theorem box_zero (n : ℕ) : (0 : Vec n ℤ) ∈ (boxInt n (-4) 8).support :=
  (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => 4, PMF.mem_support_uniformOfFintype _, by funext i; rfl⟩
theorem key_zero : (0 : Pair) ∈ Stock.key.support :=
  (PMF.mem_support_bind_iff _ _ _).2 ⟨0, box_zero 5, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, box_zero 6,
    (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
theorem shown_zero (A : Mat) : shown false (image A 0) = 0 := by
  rw [image_zero]; funext i; simp [shown, scaleUp, high_form, modpm]
theorem keygen_zero (H : Bytes → Out) (a : Rho × Mat) :
    (((a, (0 : Vec 6 Fq)), a, (0 : Pair)) :
      (World.rom.mldsa false Stock.key 1000 55).PK × (World.rom.mldsa false Stock.key 1000 55).SK) ∈
      (fixed (V := fun _ : Bytes => Out) H (World.rom.mldsa false Stock.key 1000 55).keygen).support := by
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨a, PMF.mem_support_uniformOfFintype _, ?_⟩
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨0, key_zero, (PMF.mem_support_pure_iff _ _).2 ?_⟩
  show (((a, (0 : Vec 6 Fq)), a, (0 : Pair)) : ((Rho × Mat) × Vec 6 Fq) × (Rho × Mat) × Pair) =
    ((a, shown false (image a.2 0)), a, 0)
  rw [shown_zero]
/-- An output that passes under fixed values and some identity keys wins with positive chance. -/
theorem pos_of {G : Setting} (g : Oracles G) (hg : ∀ z, g z ∈ (Point.law z).support) (a : Rho × Mat) (F : Forgery G)
    (k : Fin G.N → G.Γ.PK × G.Γ.SK)
    (hk : k ∈ (fixed g (each G.N fun _ => G.Γ.keygen.via fun x => read (.h x))).support)
    (hp : fixed g (passes a (fun i => (k i).1) F) = .pure True) (hN : 0 < G.N - 2 * G.f) :
    0 < chance (G := G) (fun _ => .ret F) Ending.Forged := by
  have key : True ∈ (fixed g (Ending.Forged <$> game (G := G) fun _ => .ret F)).support := by
    show True ∈ (fixed g (game (G := G) (fun _ => .ret F) >>= fun e => pure (Ending.Forged e))).support
    rw [fixed_bind', PMF.mem_support_bind_iff]
    refine ⟨⟨a, fun i => (k i).1, F, True, .empty⟩, ?_, ?_⟩
    · refine (PMF.mem_support_bind_iff _ _ _).2 ⟨a, PMF.mem_support_uniformOfFintype _, ?_⟩
      show _ ∈ (fixed g (play a fun _ => .ret F)).support
      unfold play
      rw [fixed_bind', PMF.mem_support_bind_iff]
      refine ⟨k, hk, ?_⟩
      dsimp only
      rw [fixed_then (x := (F, State.empty)) rfl, fixed_then hp]
      exact (PMF.mem_support_pure_iff _ _).2 rfl
    · refine (PMF.mem_support_pure_iff _ _).2 (eq_true ⟨trivial, ?_⟩).symm
      show #((State.empty : State G).finalizers a F.pk F.M) < G.N - 2 * G.f
      rw [finalizers_empty]; exact hN
  exact ENNReal.toReal_pos (lazy_of_fixed hg _ _ (fun _ _ e => by simp at e) True key) (PMF.apply_ne_top _ _)
theorem guess_wins : GuessWins := by
  intro U K pre first
  obtain ⟨g, hg⟩ : ∃ g : Oracles (design U K pre first), ∀ z, g z ∈ (Point.law z).support :=
    ⟨fun z => z.law.support_nonempty.some, fun z => Set.Nonempty.some_mem _⟩
  obtain ⟨a⟩ : Nonempty (Rho × Mat) := inferInstance
  obtain ⟨H, hH⟩ : ∃ H : Bytes → Out, ∀ x, H x = g (.h x) := ⟨_, fun _ => rfl⟩
  have e : ∀ x, fixed g (read (.h x) : O (design U K pre first) Out) = .pure (H x) := fun x => by rw [hH]; rfl
  have eH : (fun x => g (.h x)) = H := funext fun x => (hH x).symm
  refine ⟨fun _ => .ret ⟨PK.of a 0, List.replicate 64 0, firstNine,
    fun _ => zeroAt H a (pre ++ (PK.of a 0).encode ++ List.replicate 64 0), [], 0,
    zeroAt H a (Core.formatted 0 [])⟩, fun _ => trivial, ?_⟩
  refine pos_of g hg a _ (fun _ => ((a, (0 : Vec 6 Fq)), a, (0 : Pair))) (each_support g fun i => ?_) ?_ ?_
  · rw [fixed_via' g e]; exact keygen_zero H a
  · refine passes_of g a _ _ (fun i => ?_) (accepts_zero e a _) ?_ rfl
    · rw [eH]
      exact accepts_zero (g := H) (hash := call) (H := H) (fun _ => rfl) a _
    · show numOf ([] : Bytes) / row8.L = numOf ((List.replicate 64 (0 : Fin 256)).drop 64)
      simp [numOf]
  · rw [design_f]; show 0 < 25 - 2 * 8; norm_num

/-! ## Proofs: the two limits -/
/-- Where no card covers a view, nobody wins. -/
theorem chance_of_noCover {G : Setting} (h : ∀ x v, ¬ G.covers x v) (𝒜 : Adversary G) : chance 𝒜 Ending.Forged = 0 := by
  have pass : ∀ a pub (F : Forgery G), Leaves Not (passes a pub F) := fun a pub F =>
    RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_any _ fun _ => fun c => h _ _ c.2.1
  have run : Leaves (fun e : Ending G => ¬ e.ok) (game 𝒜) :=
    RangeKeys.leaves_any _ fun a => RangeKeys.leaves_any _ fun _ => RangeKeys.leaves_any _ fun _ =>
      RangeKeys.leaves_bind (pass _ _ _) fun _ hok => hok
  exact lazy_zero _ (RangeKeys.leaves_bind run fun e he => fun c => he c.1)
theorem unfit : Unfit := by
  refine ⟨fun U K pre first hK => ⟨?_, chance_of_noCover fun _ _ => id⟩,
    fun W eS μ h => absurd h.widths.2.2.2.2.2 (Nat.lt_irrefl 0)⟩
  obtain ⟨a, b, c, -⟩ := (joined_fit U K pre first hK).1
  exact ⟨a, b, c, fun _ _ _ _ h => h.elim⟩
end Wins

theorem lax_wins : LaxWins := Wins.lax_wins
theorem guess_wins : GuessWins := Wins.guess_wins
theorem unfit : Unfit := Wins.unfit

end Freshet.Dealing.Witness
