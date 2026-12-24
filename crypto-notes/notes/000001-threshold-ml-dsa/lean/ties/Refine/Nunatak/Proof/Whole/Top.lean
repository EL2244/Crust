import Refine.Nunatak.Proof.Whole.Stays
import Refine.Nunatak.Proof.Whole.Returns
import Refine.Nunatak.Proof.Whole.Count
import Refine.Nunatak.Proof.Whole.Means
import Refine.Nunatak.Proof.Game.Top
import Nunatak.Engine.Proof.Wire.Join
/-! # The game on the code with real batches against the byte game -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Finset
open _root_.Nunatak.Engine (Call PairKey hiddenKey)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest Sim Output keysOf sigOf wins leaves_true)
open scoped BigOperators

/-- The moves match, from the first states on. -/
def Moves : Prop := Words64 → ∀ Y : Scene, Y.Fair → (∀ m, Matched Y m) ∧ Joint Y 0 Y.first noBooks firstU
variable {β : Type}
theorem lost_run (Y : Scene) (A : Prog Move Move.Reply β) {B u} (h : Lost B u) : Leaves (fun r => Lost r.1.2 r.2)
    ((A.serve (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) B).serve Y.host u) := by
  induction A generalizing B u with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b h
  | ask m k ih =>
    have e : ((Prog.ask m k).serve (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) B).serve Y.host u = Y.above m B u >>= fun r =>
      ((k r.1.1).serve (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) r.1.2).serve Y.host r.2 := Prog.serve_bind _ _ _ _
    rw [e]
    exact Code.leaves_bind (lost_stays Y _ _ m h) fun r j => ih _ j
theorem sim_serve {Y : Scene} (M : ∀ m, Matched Y m) (A : Prog Move Move.Reply β) {n k s B u} (hA : A.Calls Move.calls k)
    (hk : n + k ≤ 2 ^ 20 - 1) (i : Joint Y n s B u) :
    Sim (fun r r' => r.1 = r'.1.1 ∧ ∃ n, Joint Y n r.2 r'.1.2 r'.2) (fun r' => Lost r'.1.2 r'.2) (A.serve (host Y.C Y.T Y.c Y.K) s)
      ((A.serve (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) B).serve Y.host u) := by
  induction A generalizing n k s B u with
  | ret a => exact .ret ⟨rfl, n, i⟩
  | draw l f ih => exact .draw l fun x => ih x (hA x) hk i
  | ask m f ih =>
    have e : ((Prog.ask m f).serve (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) B).serve Y.host u = Y.above m B u >>= fun r =>
      ((f r.1.1).serve (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) r.1.2).serve Y.host r.2 := Prog.serve_bind _ _ _ _
    have := hA.1
    rw [e]
    refine (M m n s B u ?_ i).bind (fun a b r => r.1 ▸ ih _ (hA.2 _) (by omega) r.2) fun b x => lost_run Y _ x
    cases w : m.calls
    · exact .inr rfl
    · rw [w] at this; exact .inl (by simp at this; omega)

variable (C : Outside) (T : Tables) (c : Corruption) (h : Coded)
def pairOf (k keys : Party → PairKey) : Party → Bytes := fun p => b32Bytes (if hiddenKey c p then k p else keys p)
section Full
variable {Q : Type} {R : Q → Type} (lift : (y : world.Q ⊕ Call gfField etaMac) → Prog Q R (Two world.R (Call.Reply gfField etaMac) y))
  (hash : (y : Hash) → Prog Q R y.Reply)
/-- The run against the byte game's parties, with its keys and its last states. -/
def full (A : Adversary β) : Prog Q R ((Keys × (Party → PairKey) × (Party → PairKey)) × (β × Books) × U) := do
  let k ← sample (unif (Party → PairKey))
  let a ← world.matrix.via fun y => lift (.inl y); let s ← sample Stock.key
  let (named, keys, x) ← (A.first (a, image a.2 s)).via fun y => lift (.inl y)
  let K := keysOf c (pairOf c k keys) a s named
  pure ((K, k, keys), ← ((A.rest x).serve (relay c C.O.mac (a, image a.2 s)) noBooks).serve (parties C c K h lift hash k keys) firstU)
theorem wireRun_eq (A : Adversary β) : wireRun C c h lift hash A =
    (fun r => (r.2.1.1, r.2.1.2.notes.forged = true, Nunatak.Engine.Bad r.2.2.1.1 ∨ r.2.2.2)) <$> full C c h lift hash A := by
  simp only [wireRun, full, _root_.map_bind, map_pure]; rfl
theorem parties_via {Q' : Type} {R' : Q' → Type} (G : (x : Q) → Prog Q' R' (R x)) (K k keys x u) :
    (parties C c K h lift hash k keys x u).via G = parties C c K h (fun y => (lift y).via G) (fun y => (hash y).via G) k keys x u := by
  letI := EarlyRule.specified
  obtain ⟨⟨z, st⟩, f⟩ := u
  rw [Nunatak.Engine.Wire.via_eq_serve]
  refine (congrArg (Prod.fst <$> ·) (Nunatak.Engine.Wire.host_serve (crateCode h) (abs := fun st => (st, ()))
    (fun _ _ => serve_still ..) (pad := fun p s i j => pure ((C.Fw (if hiddenKey c p then k p else keys p) s).2 i j))
    (fun _ _ _ _ _ => rfl)
    (Nunatak.Engine.Wire.hook_via c C.Fw G lift (fun p sd => pure (C.Fw (k p) sd).1) K.a K.s K.piece keys)
    K.a.2 c K.piece x z st f)).trans ?_
  rw [Functor.map_map]
  exact id_map _
theorem full_via {Q' : Type} {R' : Q' → Type} (G : (x : Q) → Prog Q' R' (R x)) (A : Adversary β) :
    (full C c h lift hash A).via G = full C c h (fun y => (lift y).via G) (fun y => (hash y).via G) A := by
  simp only [full, via_bind, via_sample, via_via, via_pure, via_serve, parties_via]
/-- The event of the byte game, on a full run. -/
def won (strong : Bool) (r : (Keys × (Party → PairKey) × (Party → PairKey)) × (Output × Books) × U) : Prop :=
  let m := bytes r.2.1.1.msg.val; let σ := sigOf (bytes r.2.1.1.sig.val)
  (Accepts r.1.1.a r.1.1.t m σ ∧ if strong then (m, some σ) ∉ r.2.2.1.2.proto.log else m ∉ r.2.2.1.2.proto.log.map Prod.fst) ∨
    Nunatak.Engine.Bad r.2.2.1.1 ∨ r.2.2.2
end Full
abbrev lifts : (y : world.Q ⊕ Call gfField etaMac) → Prog Calls Replies (Two world.R (Call.Reply gfField etaMac) y) :=
  fun y => call (Sum.inl y)
abbrev hashes : (y : Hash) → Prog Calls Replies y.Reply := fun y => call (R := Replies) (Sum.inr y)
theorem body_eq (strong) (A : Adversary Output) : @Nunatak.Engine.Wire.gameBody gfField etaMac _ EarlyRule.specified world c
    (crateCode h) C.Fw strong (toWire c C.O.mac A) = won strong <$> full C c h lifts hashes A := by
  have pads (k keys : Party → PairKey) : (fun p s i j => if hiddenKey c p then (pure ((C.Fw (k p) s).2 i j) : Prog Calls Replies _)
      else pure ((C.Fw (keys p) s).2 i j)) = fun p s i j => pure ((C.Fw (if hiddenKey c p then k p else keys p) s).2 i j) := by
    funext p s i j; split <;> rfl
  simp only [Nunatak.Engine.Wire.gameBody, Nunatak.Engine.Wire.play, toWire, full, _root_.map_bind, map_pure,
    via_map, bind_map_left, serve_map, accepts_eq, via_pure, pure_bind, pads]
  rfl
/-- The run on the tables. -/
def onTables (A : Adversary β) := (full C c h lifts hashes A).via (answer T)
def scene (r : Keys × (Party → PairKey) × (Party → PairKey)) : Scene := ⟨C, T, c, r.1, r.2.1, r.2.2, h⟩
theorem answer_lift : (fun y => (lifts y).via (answer T)) = fun | .inl y => call y | .inr z => pure (T.1 z) := by
  funext y; rcases y with y | z; exacts [y.elim, rfl]
theorem onTables_eq (A : Adversary β) : onTables C T c h A = full C c h (Q := world.Q) (R := world.R)
    (fun | .inl y => call y | .inr z => pure (T.1 z)) (fun y => pure (T.2 y)) A := by
  rw [onTables, full_via, answer_lift]; rfl
theorem fair (k keys rho s named) : (scene C T c h (keysOf c (pairOf c k keys)
    (rho, Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn rho))) s named, k, keys)).Fair := ⟨fun _ => rfl, rfl⟩
variable (M : Moves) (W : Words64)
include M W in
theorem sim_run {A : Adversary β} (short : A.Short) :
    Sim (fun r r' => r.1 = r'.1.1 ∧ (scene C T c h r'.1).Fair ∧ r.2.1 = r'.2.1.1 ∧ ∃ n, Joint (scene C T c h r'.1) n r.2.2 r'.2.1.2 r'.2.2)
      (fun r' => Lost r'.2.1.2 r'.2.2) (run C T c A) (onTables C T c h A) := by
  rw [onTables_eq]
  unfold full
  simp only [via_self]
  refine .draw _ fun k => .draw _ fun rho => .draw _ fun s => ?_
  show Sim _ _ (A.first _ >>= _) (A.first _ >>= _)
  refine (Sim.refl (Bad := fun _ => False) (leaves_true _)).bind (fun a b r => ?_) fun _ x => x.elim
  obtain ⟨rfl, -⟩ := r
  have F := fair C T c h k a.2.1 rho s a.1
  exact (sim_serve (M W _ F).1 (A.rest a.2.2) (short _) (by omega) (M W _ F).2).bind (fun _ _ r => .ret ⟨rfl, F, r⟩) fun _ x => by exact x
theorem split_le {α γ : Type} {R : α → γ → Prop} {p q} {E : α → Prop} {F G Bad : γ → Prop} (s : Sim R Bad p q)
    (i : ∀ a b, R a b → E a → F b) (j : ∀ b, Bad b → F b ∨ G b) : world.Pr (E <$> p) ≤ world.Pr (F <$> q) + world.Pr (G <$> q) :=
  (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (s.odds_le i)).trans
    (Env.pr_le_add_of_imp _ q fun b _ x => x.elim .inl (j b))

theorem fine_first {Y : Scene} (i : Joint Y 0 Y.first noBooks firstU) : Fine Y 0 Y.first := by
  refine ⟨i.signing.whole, .nil, fun p hp x hx => ?_, fun _ _ h => nomatch h⟩
  have g := i.placed p hp
  rw [hx] at g
  have : x.seen.val.length = 0 := by simpa [noBooks] using congrArg List.length g.seen
  exact ⟨i.reached p x hx, this.le, fun _ h => nomatch h⟩
theorem simulates_of (P : Parts) (M : Moves) : Simulates := by
  intro W h C T c β A short
  refine ⟨Code.pr_zero ?_, fun E => ?_⟩
  · intro k rho s
    show Leaves _ (A.first _ >>= _)
    refine Code.leaves_bind (leaves_true _) fun a _ => ?_
    have F := fair C T c h k a.2.1 rho s a.1
    refine Code.leaves_bind (fine_run P W (A.rest a.2.2) (short _) (by omega) (fine_first (M W _ F).2)) fun r x => ?_
    show ¬ (r.2.broke = true ∨ ¬ r.2.kept.Nodup)
    simp [x.1, x.2]
  · have e : tableRun C T c h A = (fun r => (r.2.1.1, r.2.1.2.notes.forged = true,
        Nunatak.Engine.Bad r.2.2.1.1 ∨ r.2.2.2)) <$> onTables C T c h A := by
      rw [onTables_eq]; exact wireRun_eq C c h _ _ A
    rw [e, Functor.map_map, Functor.map_map]
    exact split_le (sim_run C T c h M W short) (fun a b r e => .inl (r.2.2.1 ▸ e)) fun b x => x.elim .inr fun y => .inl (.inr y)
theorem carried_of (M : Moves) : Carried := by
  intro W h C c strong A short
  unfold forgery Nunatak.Engine.Wire.game
  rw [body_eq, wireRun_eq, Functor.map_map]
  refine above_le _ _ _ fun T => ?_
  rw [via_map, via_map]
  refine split_le (sim_run C T c h M W short) (fun a b r e => ?_) fun b x =>
    (Classical.em _).elim (fun y => .inl (.inr y)) fun n => .inr ⟨x.resolve_right n, n⟩
  obtain ⟨e₁, F, e₂, n, i⟩ := r
  have i := i.signing
  rcases e with e | e
  · rw [i.whole] at e; cases e
  obtain ⟨pk, epk, hpk⟩ := WP.spec_imp_exists (vec_spec (PK.of a.1.a a.1.t).encode (by rw [PK.length_encode]; scalar_tac))
  have hpk : bytes pk.deref.val = (PK.of a.1.a a.1.t).encode := by simpa [alloc.vec.Vec.deref] using hpk
  obtain ⟨v, g⟩ := e pk.deref hpk
  refine .inl ?_
  rw [e₁] at hpk g
  rw [← e₂]
  refine ⟨Code.accepted F.2 hpk v, ?_⟩
  cases strong
  · exact fun x => by obtain ⟨⟨m, o⟩, h, rfl⟩ := List.mem_map.1 x; exact g (Code.given_of_log c i h fun x => by cases x)
  · exact fun h => g (Code.given_of_log c i h fun _ => rfl)
theorem reduced_of (a : Carried) (B : Nunatak.Engine.Wire.Bounded) : Reduced := by
  intro W h C c strong A m d o short makes
  obtain ⟨-, n₂, n₃⟩ := counts c C.O.mac A m d o makes
  have x := a W h C c strong A short
  have y := @B EarlyRule.specified _ _ gfField etaMac _ (crateCode h) C.Fw strong c (toWire c C.O.mac A) _ _ _ n₂ n₃
  unfold cost toIdeal
  dsimp only at y ⊢
  linarith
theorem reducedKmac_of (a : Carried) (B : Nunatak.Engine.Labels.BoundedKmac) : ReducedKmac := by
  intro W h C e e' c strong A m d o fw short makes
  obtain ⟨-, n₂, n₃⟩ := counts c C.O.mac A m d o makes
  have x := a W h C c strong A short
  have y := @B EarlyRule.specified _ _ gfField etaMac _ (crateCode h) e e' strong c (toWire c C.O.mac A) _ _ _ n₂ n₃
  have r : (((budget m d o).reads : ℕ) : ℝ) = 3 * d := by simp [budget]
  unfold toIdeal
  rw [fw] at x ⊢
  dsimp only at y ⊢
  rw [r] at y
  exact x.trans (add_le_add_left y _)
theorem secure_of (a : Carried) (U : Nunatak.Engine.Wire.Unforgeable) (S : Nunatak.Engine.Wire.StrongUnforgeable)
    (B : Nunatak.Engine.BadBound) : Secure := by
  intro W h C c A m d o L short makes hL
  obtain ⟨n₁, n₂, n₃⟩ := counts c C.O.mac A m d o makes
  have f : etaMac.forgery = 1 / q ^ 9 + 24 / 2 ^ 256 := by
    show _ + ((24 : ℕ) : ℝ) / (Fintype.card GF : ℝ) = _
    rw [card_GF]; norm_num
  have p := fun o m a b d => Nunatak.Engine.Wire.passes world gfField etaMac _ (crateCode h) C.Fw c (toWire c C.O.mac A) o m a b d
  have w : (Nunatak.Engine.Wire.toLink c (crateCode h) C.Fw (toWire c C.O.mac A)).Within (budget m d o) := fun y =>
    ⟨p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).1) y, p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.2.1) y, p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.2.2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.2.2.2.2.2.2.2.1) y,
      p _ _ (fun _ => rfl) (fun _ => rfl) (fun x => (n₃ x).2.2.2.2.2.2.2.2.2) y⟩
  have u := @U EarlyRule.specified _ _ gfField etaMac _ (crateCode h) C.Fw c (64 * m) L _ _ (toWire c C.O.mac A) n₂ n₁ hL
  have s := @S EarlyRule.specified _ _ gfField etaMac _ (crateCode h) C.Fw c (64 * m) L _ _ (toWire c C.O.mac A) n₂ n₁ hL
  have b := fun strong => @B EarlyRule.specified _ _ gfField etaMac (Nunatak.Engine.Wire.seeds C.Fw) strong c _ _ w
  have b₁ := b false
  have b₂ := b true
  have x₁ := a W h C c false A short
  have x₂ := a W h C c true A short
  rw [f] at u s
  unfold cost toIdeal
  exact ⟨by dsimp only at u b₁ ⊢; linarith, by dsimp only at s b₂ ⊢; linarith⟩

end Refine.Nunatak.Whole
