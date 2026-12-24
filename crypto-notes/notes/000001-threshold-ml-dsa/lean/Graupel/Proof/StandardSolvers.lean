import Common.Ladder.Pruned
import Common.LowBits.Main
import Common.Tools.Calls
import Graupel.Proof.Challengers
import Graupel.Proof.Corollaries
import Graupel.Statement.StandardSolvers
/-! # Graupel: the solvers of MLWE, SelfTargetMSIS and LWE lift to quantum programs -/
noncomputable section
namespace Graupel.Standard
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof Graupel.Proof.Two Graupel.Reductions
open Graupel.Proof.Solver (Host Lifts oracles messages own_messages own_join)
open Graupel.Solver (Counted shaped_profile serve_keep lazy_decide)
variable {I Q α I' Q' α' σ β Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-! ## Layers with no private oracle -/
theorem aside_up (ν : (z : Z) → PMF (V z)) (p : Prog Q R α) : aside ν (p.via fun y => call (Sum.inl y)) = p := by
  unfold aside
  generalize (fun _ => none : (z : Z) → Option (V z)) = T
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem serve_fixed (g : σ → (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (s : σ) :
    p.serve (fun x s => (·, s) <$> g s x) s = (·, s) <$> p.via (g s) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, Common.via_bind, via_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, Common.via_bind, via_call, bind_map_left, _root_.map_bind, ih]
theorem run_simple (f : I' → Prog Q' R' (I × σ)) (g : σ → (x : Q) → Prog Q' R' (R x)) (l : α → σ → Prog Q' R' α')
    (A : I → Prog Q R α) (i : I') : (simple f g l).run A i = f i >>= fun y => (A y.1).via (g y.2) >>= fun a => l a y.2 := by
  refine Eq.trans (congrArg (aside _) ?_) (aside_up (V := Nothing) (fun e => e.elim) _)
  rw [Common.via_bind]
  refine congrArg (Bind.bind _) (funext fun y => ?_)
  rw [Common.via_bind, via_via]
  exact (congrArg (· >>= _) (serve_fixed (R' := Two R' Nothing) (fun s x => (g s x).via fun y => call (Sum.inl y))
    (A y.1) y.2)).trans (bind_map_left ..)
theorem true_decide (p : Prog Q R Prop) : (· = true) <$> (fun ok : Prop => decide ok) <$> p = p := by
  rw [Functor.map_map]; simp
theorem decide_true (p : Prog Q R Bool) : (fun ok : Prop => decide ok) <$> (· = true) <$> p = p := by
  rw [Functor.map_map]; simp
theorem layers : Layers := by
  refine ⟨fun (B : Instance → Common.P (Bytes × Sig)) a t => ⟨?_, ?_⟩, fun r D => ?_⟩
  · refine (congrArg _ (run_simple ..)).trans ?_
    rw [pure_bind, via_self, _root_.map_bind]
    exact congrArg (Bind.bind _) (funext fun f => true_decide _)
  · refine (run_simple ..).trans ?_
    rw [pure_bind, via_self]
    exact congrArg (Bind.bind _) (funext fun f => (bind_pure_comp ..).symm)
  · rw [toLwe, run_simple]
    refine congrArg (Prog.draw _) (funext fun U => congrArg (Prog.draw _) (funext fun k => ?_))
    refine Eq.trans ?_ (Common.via_bind (Generator.answer r U k) (D.via fun _ => Generator.Blocks.block) _).symm
    rw [via_via]
    exact (congrArg (Functor.map fun b : Bool => b = true) (bind_pure (D.via fun _ => Generator.Blocks.block.via
      (Generator.answer r U k)))).trans (bind_pure_comp ..).symm

/-! ## The games -/
theorem pr_true (p : Common.P Bool) :
    World.rom.Pr ((· = true) <$> p) = (lazy (fun _ : Bytes => unif Out) p (fun _ => none) true).toReal := by
  refine (congrArg (fun p : PMF Prop => (p True).toReal) (Env.law_random ..)).trans (congrArg ENNReal.toReal ?_)
  exact (lazy_decide ..).symm.trans (congrArg (lazy _ · _ true) (decide_true p))
theorem mlwe_chance (real : Bool) (D : Instance → Common.P Bool) : (mlwe real).chance D = World.rom.Pr ((· = true) <$> (do
    let a ← sample (unif (Rho × Mat)); D (a, ← sample (if real then Stock.key.map (image a.2) else unif _)) :
      Common.P Bool)) := by
  rw [mlwe, chance_on]
  refine Eq.trans ?_ (pr_true _).symm
  refine congrArg ENNReal.toReal (congrArg (lazy _ · _ true) ?_)
  refine congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun t => ?_))
  exact (congrArg (· >>= _) (serve_keep ..)).trans ((bind_map_left ..).trans (bind_pure _))
theorem capped_fresh {S : Type} [∀ x, Nonempty (R x)] (secret : PMF S) (draw : S → (x : Q) → PMF (R x)) {D : Prog Q R Bool}
    {n : ℕ} (h : Asks D n) : (oracleGame n secret draw).chance (fun _ => D) =
      ((secret.bind fun s => Generator.fresh (draw s) ((· = true) <$> D)) True).toReal := by
  have e : (secret.bind fun s => Generator.fresh (draw s) ((· = true) <$> D)) =
      (secret.bind fun s => Generator.fresh (draw s) D).bind fun b => PMF.pure (b = true) := by
    rw [PMF.bind_bind]; exact congrArg _ (funext fun s => Generator.fresh_bind ..)
  rw [e, Generator.Blocks.verdict, oracleGame, chance_on]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg secret.bind (funext fun s => ?_))
  clear e
  induction D generalizing n with
  | ret a => rfl
  | draw p k ih =>
    refine PMF.ext fun b => (PMF.bind_apply ..).trans ((tsum_congr fun y => ?_).trans (PMF.bind_apply ..).symm)
    by_cases z : p y = 0
    · simp [z]
    · exact congrArg (fun u : PMF Bool => p y * u b) (ih y (h y z))
  | ask x k ih =>
    obtain _ | n := n
    · exact absurd h.1 (by simp)
    · exact congrArg (draw s x).bind (funext fun y => ih y (h.2 y))
theorem games : Games := by
  have hosts {σ α : Type} (f : Common.P (Instance × σ)) (l : α → σ → Common.P Bool) :
      Host (fun _ => true) (Game.on (fun _ : Bytes => unif Out) f (fun x u => (·, u) <$> call x) l) :=
    ⟨⟨fun _ => 1, fun x s _ => ⟨call (Sum.inr x), rfl, fun k => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
      fun _ => inferInstanceAs (Countable Out)⟩
  refine ⟨fun D => ?_, fun S => ?_, fun D h => ?_, hosts .., fun real =>
    ⟨hosts .., Solver.hosted fun z => z.elim⟩⟩
  · rw [mlwe_chance, mlwe_chance]
    refine congrArg₂ (· - ·) ?_ rfl
    refine congrArg (fun p : PMF Prop => (p True).toReal) ((Env.law_random ..).trans (Eq.trans ?_ (Env.law_random ..).symm))
    exact congrArg (PMF.bind _) (funext fun a => (PMF.bind_map Stock.key (image a.2) fun t =>
      lazy (fun _ : Bytes => unif Out) ((· = true) <$> D (a, t)) fun _ => none).symm)
  · rw [stmsis, chance_on]
    refine (congrArg (fun p : PMF Prop => (p True).toReal) (Env.law_random ..)).trans ?_
    refine congrArg ENNReal.toReal ((lazy_decide ..).symm.trans (congrArg (lazy _ · _ true) ?_))
    refine congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun t => ?_))
    refine Eq.trans ?_ (congrArg (· >>= _) (serve_keep ..)).symm
    refine (_root_.map_bind (m := Common.P) _ (S (a, t)) _).trans (Eq.trans ?_ (bind_map_left (m := Common.P) ..).symm)
    refine congrArg (S (a, t) >>= ·) (funext fun ⟨mu, w1, z⟩ => ?_)
    exact (_root_.map_bind (m := Common.P) _ (challengeOf call mu w1) _).trans
      (congrArg _ (funext fun ⟨_, _⟩ => congrArg Prog.ret (decide_eq_decide.2 .rfl)))
  · rw [lwe, lwe, capped_fresh _ _ h, capped_fresh _ _ h, Generator.lweRamp, Generator.samples_Pr, Generator.samples_Pr]
    refine congrArg₂ (fun a b : PMF Prop => (a True).toReal - (b True).toReal) rfl ?_
    exact (PMF.pure_bind ..).trans (PMF.bind_const ..).symm

/-! ## The counts -/
section
variable {o : Q → Bool} {L : Layer I R α I' R' α'} {A : I → Prog Q R α} {n : ℕ}
theorem spends_none {mark : Q → Bool} (h : ∀ y, mark y = false) (p : Prog Q R β) {P : β → ℕ → Prop} (u : ∀ b, P b 0) :
    Law.Spends mark p 0 P := by
  induction p with
  | ret b => exact u b
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨by simp [h], fun r => by simpa [h] using ih r⟩
theorem own_none {mark : Q' ⊕ L.Z → Bool} (h : ∀ y, mark y = false) : L.Own o mark A 0 := by
  have mine (p : Prog Q R α) : ∀ s, L.Mine o mark p s 0 := by
    induction p with
    | ret a => exact fun s => Law.calls_iff.2 (spends_none h _ fun _ => trivial)
    | draw q k ih => exact fun s b _ => ih b s
    | ask x k ih =>
      intro s
      unfold Layer.Mine
      split_ifs
      exacts [fun r => ih r s, spends_none h _ fun r => ih r.1 r.2]
  exact fun i => spends_none h _ fun y => mine _ _
theorem calls_up {c : Q → Bool} {p : Prog Q R β} (h : p.Calls c n) :
    Law.Calls (oracles (Z := Empty) c) (p.via (R' := Two R Nothing) fun y => call (Sum.inl y)) n := by
  simpa using (Prog.Calls.via (k := 1) (o' := oracles (Z := Empty) c) (g := fun y => call (R := Two R Nothing) (Sum.inl y))
    (fun y => by simpa using Prog.Calls.call (R := Two R Nothing) (o := oracles c) (Sum.inl y)) h).law
/-- A layer below a forger that passes the hash on and ends with at most four calls. -/
theorem passing {L : Layer I R α Instance Hash (Bytes × Sig)} {l : Bytes × Sig → Instance → Common.P β}
    (few : ∀ f k, (l f k).Calls (fun _ => true) 4) (u : Counted L o (fun _ => true) A 2 n)
    (p : L.Profile o (fun _ => true) (max · 2)) : let L' := L.comp (simple (fun k => pure (k, k)) (fun _ => call) l)
    Counted L' o (fun _ => true) A 2 (n + 8) ∧ L'.Profile o (fun _ => true) (max · 2) :=
  have pr : (simple (fun k => pure (k, k)) (fun _ => call) l).Profile (fun _ => true) (fun _ => true) id :=
    fun x s _ => ⟨_, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  ⟨u.comp (Inv := fun _ => True) (w := 4) (own_none (by rintro (_ | _) <;> rfl)) pr rfl
    ⟨fun _ => trivial, fun _ _ h => (h rfl).elim, fun f k _ => calls_up (few f k)⟩, Pass.profile_comp p pr⟩
/-- The solver of LWE makes no oracle call of its own. -/
theorem sampling {L : Layer I R α Unit (fun _ : Unit => Streams × PlainBlock) Bool} (u : Counted L o (fun _ => false) A 2 n)
    (r : Fin 60) : Counted (L.comp (toLwe r)) o (fun _ => false) A 2 n := by
  obtain ⟨⟨c, p, e⟩, mine⟩ := u
  have quiet : ∀ y : Unit ⊕ Empty, oracles (fun _ => false) y = false := by rintro (_ | ⟨⟨⟩⟩); rfl
  refine ⟨⟨_, Pass.profile_comp (c' := id) p fun _ _ h => by simp at h, e⟩, ?_⟩
  have := own_join (L' := toLwe r) (o' := fun _ => true) (a := fun _ => false) (b := fun _ => false) (e := true) (K := 1)
    (w := 0) (Inv := fun _ => True)
    ⟨fun _ => le_rfl, fun x t _ => ⟨_, rfl, Law.calls_iff.2 (spends_none quiet _ fun _ => trivial)⟩⟩
    ⟨fun _ => spends_none quiet _ fun _ => trivial, fun _ _ h => (h rfl).elim,
      fun _ _ _ => Law.calls_iff.2 (spends_none quiet _ fun _ => trivial)⟩ mine (own_none (by rintro (_ | _) <;> rfl))
  rwa [one_mul, zero_mul, add_zero] at this
theorem few_mlwe (f : Bytes × Sig) (k : Instance) : Prog.Calls (fun _ => true)
    ((fun ok : Prop => decide ok) <$> accepts call 55 (.of k.1 k.2) f.1 f.2 : Common.P Bool) 4 :=
  (Prog.Calls.accepts (k := 1) (fun _ => Prog.Calls.call_one _) ..).map
theorem few_stmsis (f : Bytes × Sig) (k : Instance) : Prog.Calls (fun _ => true)
    ((fun r => (r.1, r.2.1, f.2.z)) <$> recompute call (.of k.1 k.2) f.1 f.2 : Common.P World.Target) 4 :=
  ((Prog.Calls.recompute (k := 1) (fun _ => Prog.Calls.call_one _) ..).mono (by decide)).map
theorem stock_hashes {B : Ladder.KeyOnly .rom} (h : ∀ k, Asks (B k) n) (pre S N k) :
    Law.Calls Sum.isLeft (LowBits.reduce .rom pre S N (LowBits.silent .rom B) k) (N + n) := by
  have left {β : Type} (p : Common.P β) (n) (h : Asks p n) : Law.Calls Sum.isLeft
      (p.via fun y => call (R := Two Hash fun _ : Bytes => Option Sig) (Sum.inl y)) n := by
    induction p generalizing n with
    | ret a => trivial
    | draw q k ih => exact fun b hb => ih b n (h b hb)
    | ask x k ih => exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
  have join {β γ : Type} {p : Prog (Bytes ⊕ Bytes) (Two Hash fun _ : Bytes => Option Sig) β} {c : β → Prog _ _ γ} {m}
      (u : p.Calls Sum.isLeft m) (v : ∀ b, Law.Calls Sum.isLeft (c b) n) : Law.Calls Sum.isLeft (p >>= c) (m + n) := by
    induction p generalizing m with
    | ret a => exact Law.calls_mono (v a) (Nat.le_add_left ..)
    | draw p k ih => exact fun b _ => ih b (u b)
    | ask x k ih => exact ⟨u.1.trans (Nat.le_add_right ..), fun r => Law.calls_mono (ih r (u.2 r)) (by have := u.1; omega)⟩
  refine join (LowBits.calls_each ?_) fun _ => left _ _ (h _)
  unfold LowBits.probe
  refine LowBits.calls_bind (m := 0) (n := 1) (by exact fun _ => trivial) fun _ =>
    LowBits.calls_bind (m := 0) (n := 1) (by exact ⟨le_rfl, fun _ => trivial⟩) fun answer => ?_
  cases answer with
  | none => trivial
  | some s =>
    exact LowBits.calls_bind (m := 1) (n := 0) (LowBits.calls_left (p := World.rom.hash s.ct) ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial
variable {f : Layer I R α Instance Hash (Bytes × Sig)} {g : Layer I R α Unit (fun _ : Unit => Streams × PlainBlock) Bool}
attribute [local irreducible] Law.Calls
theorem asks_row (blocks : Asks (g.run A ()) (2 ^ 64)) (r : Fin 60) : Asks ((g.comp (toLwe r)).run A ()) (2 ^ 75) := by
  have := ((Generator.Blocks.from_lwe _).2.2.2 _ blocks).2 r
  rw [← layers.2, Law.calls_map] at this
  exact (congrFun (composes _ _ _ _ _ _ _ _ _ _ _ _ g (toLwe r) A) ()).symm ▸ Law.calls_mono this (by norm_num)
theorem few {q own : ℕ} (u : ∃ n, n + 8 ≤ own ∧ Counted f o (fun _ => true) A 2 n) (p : f.Profile o (fun _ => true) (max · 2))
    (calls : ∀ x, Law.Calls o (A x) q) (blocks : Asks (g.run A ()) (2 ^ 64)) : Few f g A (q + own) := by
  obtain ⟨n, room, u⟩ := u
  have once {β : Type} {l : Bytes × Sig → Instance → Common.P β} (few : ∀ f k, (l f k).Calls (fun _ => true) 4) (k) :
      Asks ((f.comp (simple (fun k => pure (k, k)) (fun _ => call) l)).run A k) (q + own) :=
    let ⟨x, y⟩ := passing few u p
    Law.calls_mono (calls_layer (k := 2) y (by decide) (Solver.own_weaker (by rintro (_ | _) _ <;> rfl) x.2) calls k) (by omega)
  have own' (k) : Asks (f.run A k) (q + own) :=
    Law.calls_mono (calls_layer (k := 2) p (by decide) (Solver.own_weaker (by rintro (_ | _) _ <;> rfl) u.2) calls k) (by omega)
  refine ⟨fun k => ⟨once few_mlwe k, once few_stmsis k⟩, asks_row blocks, fun pre S k =>
    ⟨(Nat.zero_add (2 ^ 38) ▸ LowBits.asks .rom pre S _ _ 0 (fun k => LowBits.calls_up _) k :).law, stock_hashes own' ..⟩, ?_⟩
  refine Eq.trans_le (congrArg _ (funext₂ fun a t => ?_)) (Ladder.pruned (fun a t => (f.comp toStmsis).run A (a, t)) _
    fun a t => once few_stmsis (a, t)).1
  exact ((congrFun (composes _ _ _ _ _ _ _ _ _ _ _ _ f toStmsis A) _).trans (layers.1 _ a t).2).symm
theorem solved {B : Quantum.Attacker I Q R α} {q d h own : ℕ} (caps' : B.Caps o 1 q d h)
    (u : ∃ n, n + 8 ≤ own ∧ Counted f o (fun _ => true) B.shadow 2 n) (p : f.Profile o (fun _ => true) (max · 2))
    (v : ∃ n, n ≤ own ∧ Counted g o (fun _ => false) B.shadow 2 n) (blocks : Asks (g.run B.shadow ()) (2 ^ 64)) :
    Solved f g B q d (own + 2 * h) := fun a a' => by
  intro decider finder row Once
  obtain ⟨k, room, u⟩ := u
  obtain ⟨j, room', v⟩ := v
  have once {β : Type} {l : Bytes × Sig → Instance → Common.P β} (few : ∀ f k, (l f k).Calls (fun _ => true) 4) (b : β) :
      Once (f.comp (simple (fun k => pure (k, k)) (fun _ => call) l)) b :=
    let ⟨x, y⟩ := passing few u p
    ⟨x.row caps' room (fun _ => calls_none _) b, by
      simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 _ 0 b y caps' (by decide)⟩
  have one : Once decider a := once few_mlwe a
  have two : Once finder a' := once few_stmsis a'
  have three (r) : Lifts (row r) (fun _ => false) B a 2 q d (own + 2 * h) (2 ^ 75) :=
    (sampling v r).row caps' room' (fun _ => asks_row blocks r) a
  obtain ⟨g₁, g₂, g₃, h₂, hosts⟩ := games
  refine ⟨one, two, three, ?_, congrArg (· + _) (Finset.sum_congr rfl fun r _ => congrArg abs ?_)⟩
  · unfold wins
    rw [one.1.1.2.2.chance _ (hosts true).1, one.1.1.2.2.chance _ (hosts false).1, two.1.1.2.2.chance _ h₂, ← g₁, ← g₂,
      composes, composes]
    exact congrArg₂ (· + ·) (congrArg _ (funext₂ fun a t => (layers.1 _ a t).1.symm))
      (congrArg _ (funext₂ fun a t => (layers.1 _ a t).2.symm))
  · unfold wins
    rw [((hosts true).2 _ _ _ _ _ _ _ _ _ _ _ _ (three r)).1, ((hosts false).2 _ _ _ _ _ _ _ _ _ _ _ _ (three r)).1, ← layers.2]
    refine Eq.trans ?_ (g₃ ((row r).run B.shadow ()) (asks_row blocks r))
    exact congrArg (fun D => Generator.lweRamp 769 767 16 ((· = true) <$> D))
      (congrFun (composes _ _ _ _ _ _ _ _ _ _ _ _ g (toLwe r) B.shadow) ()).symm
end
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (m : Moment) {A : Adversary F T N} {M : ℕ}
theorem counted_forging (sends : Sends Move.isOracle A M) : (∃ n, n + 8 ≤ 2 ^ 23 * (M + 2) ∧
    Counted (forging F T N C m) Move.isOracle (fun _ => true) A 2 n) ∧
    (forging F T N C m).Profile Move.isOracle (fun _ => true) (max · 2) := by
  cases m
  · exact ⟨⟨_, by omega, Solver.counted_forger F T N C sends⟩, Solver.profile_forger F T N C⟩
  · exact ⟨⟨_, by omega, LastMessage.Solver.counted_forger F T N C sends⟩, LastMessage.Solver.profile_forger F T N C⟩
theorem counted_telling (sends : Sends Move.isOracle A M) : ∃ n, n ≤ 2 ^ 23 * (M + 2) ∧
    Counted (telling F T N C m) Move.isOracle (fun _ => false) A 2 n := by
  obtain ⟨core, -, -, -, first, -⟩ := Sign.profiles caps engine
  have last := Sign.Blind.labelled_shaped caps engine (R := fun _ : Unit => Streams × PlainBlock) _ fun _ => calls_one ()
  cases m
  · have told := Solver.told_central F T N C sends
    exact ⟨_, by omega, ((Solver.counted_central F T N C sends).comp told (shaped_profile core.1) rfl core.1.2).comp
      (own_messages (shaped_profile core.1) core.2 told) (shaped_profile first.1) rfl first.1.2⟩
  · have told := LastMessage.Solver.told_central F T N C sends
    exact ⟨_, by omega, ((LastMessage.Solver.counted_central F T N C sends).comp told (shaped_profile core.1) rfl core.1.2).comp
      (own_messages (shaped_profile core.1) core.2 told) (shaped_profile last.1) rfl last.1.2⟩
theorem costs : Costs := fun m _ F T N C A _ _ b =>
  let ⟨u, p⟩ := counted_forging F T N C m fun x => (b x).2
  few u p (fun x => (b x).1) (Top.telling_asks F T N C A m)
theorem lifted : Lifted := fun m _ F T N C B _ _ _ _ caps' sends =>
  let ⟨u, p⟩ := counted_forging F T N C m sends
  solved caps' u p (counted_telling F T N C m sends) (Top.telling_asks F T N C B.shadow m)
theorem claims : Claims := ⟨games, layers, costs, lifted⟩
end Graupel.Standard
