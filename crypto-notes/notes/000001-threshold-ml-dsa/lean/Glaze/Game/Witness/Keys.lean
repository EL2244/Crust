import Glaze.Game.Statement.AllKeys
import Glaze.Game.Witness.WireSigns
import Glaze.Game.Witness.All
import Glaze.Game.Proof.Keys.Play
import Glaze.Game.Proof.Keys.PlayEnds
/-! # The game on keys can be played and won -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.OnKeys.Witness
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine MoulinUnaided.Played
open Finset hiding image
open OnEngine.Witness (task blank)
open OnWire.Witness (signing Played)
open MoulinUnaided.EngineWire (Suite Wider)

/-- **Glaze signs in the game on keys** with a positive chance, under any PRF, hash and encoding, at exact draws, with a dealer that reads one key and from empty
tables. The network relays one session by `relay`, reads the pool's name from the oracle, and plays the honest network under this name. It passes one session alone, so no name
comes twice, and it wins by a signature that the verifier accepts. As in `OnWire.Witness.SignsAll`, the event also holds the branch with the key zero, and no rate, count
of calls or run on streams is given. The proof takes a path with default keys, on which the relay strips each pad. So it does not show that a relay passes which only
sums padded values. -/
def Signs : Prop := Played fun Γ R Φ n Qr r J => ∀ (Ψ : Wider Φ) (Ξ : Widest Ψ) last d, 0 < d →
  let X := seeded (.exact Γ.ρ Γ.R) true d; let K := signing (All.model (.exact Γ.ρ Γ.R) true d n Qr) ∅ R J
  let move (y) : Prog _ (Two (MoulinUnaided.EngineWire.Asking K.face Φ) (Ora₆.Ans K.face Φ)) (Option (K.R y)) := .ask (.inl (.inl (.base (.inl y)))) .ret
  0 < (Env.random K.ν).Pr (real Ξ (fun x : K.I × _ => do
    let id ← relay Ξ (task J.S J.B) x.2 (rules r) (max (Γ.ρ.chain - 1) 6 + 7) J.id
    (Job.network₃ { J with id } last (x.1.1, fun _ => none)).via fun
      | .oracle z => (·.getD (blank (.oracle z))) <$> move (.oracle (.inl z))
      | .step i run x => (·.getD none) <$> move (.step i run x)
      | .corrupt _ => pure none
      | .ideal .. => pure none) (rules r) (K.after layout) (·.1.1.pk) (fun _ _ => none) fun k i => X.pair (k.1.state i))
/-- **Control: with no deal, three calls forge for certain**, from each table with few points. -/
def NoDeal : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey R n Qr (Φ : Suite (setup Γ ∅ R)) (Ψ : Wider Φ) (Ξ : Widest Ψ) r (h : ℕ)
  (T : Early (All.model D oneKey 0 n Qr) Φ), Γ.ρ ∈ rows → (∀ a, {z | T a z ≠ none}.encard ≤ h) →
  let A : Attacker (All.model D oneKey 0 n Qr) Φ := fun x =>
    (All.Control.lift _ Φ (All.Control.zeroSigner (R := R) (n := n) (Qr := Qr) x.1)).via fun y => .ask (.inl (.inl y)) .ret
  forgery Ξ (seeded D oneKey 0).pair r T A = 1 ∧ Counts T A 0 0 h 3 0
/-- **Control: with no deal the keys show.** One guess meets the public key, and one string is the key of two honest parties. So the part
`(1 - 1/R)^d` of the loss for the dealer's seeds cannot be left out of `Kept`. -/
def KeysShow : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey R n Qr ε, Γ.ρ ∈ rows → ε < 1 → let X := seeded D oneKey 0
  ¬ Spread X.P 1 ε ∧ ¬ Hides X.P (X.M n Qr) ∅ R X.pair 0 1 ε
/-- **Control: a name that comes twice is seen.** If a stub in the place of the network takes two passes and the oracle gives one name, the layer says so, and after one
pass it does not. -/
def Twice : Prop := ∀ (G : Moulin.Engine.Setup) (F : Moulin.Engine.Face G) (Φ : Suite G) (Ψ : Wider Φ) (Ξ : Widest Ψ) p g x j S (v : F.W) (y : F.T),
  (∀ t, g (.inl (.inl (.start j t))) = true) → (∀ c u tags, g (.inl (.inl (.pass c u tags))) = some y) → (∀ d, g (.inr (.inl (.name d))) = v) → G.C = ∅ →
  let run (k) := fixed g (layered Ξ p (fun _ => .ask (.inl (.inl (.start j ⟨.batch S 0 1 4⟩))) fun _ => .ask (.inl (.inl (.pass 0 v default))) fun _ => k) x)
  run (.ask (.inl (.inl (.pass 0 v default))) fun _ => .ret ()) = .pure ((), True) ∧ run (.ret ()) = .pure ((), False)
/-- **Control: a table that meets the key fixes the matrices.** Let the later game end in the adversary's word, and let the early table hold a name at the key, a seed at
this name and the matrices `W` at this seed. Then the real game hands the adversary `W` for certain. With random streams, `openGame` does so only as
often as `strings`, the law of `constants`, has `W`. So the step from `real` to `openGame` needs the guess of the key. The later game and the table, which reads the key, are not those
of `ToCoins`. No party runs, and neither the last chance nor the number of points in the table is bounded here. -/
def Planted : Prop := ∀ (G : Moulin.Engine.Setup) (F : Moulin.Engine.Face G) (Φ : Suite G) [Fintype F.W] [Nonempty F.W] (Ψ : Wider Φ) (Ξ : Widest Ψ) ρ
  (K : Moulin.Engine.After F Bool) pk pair known g sd W, (∀ a k, K.last a k = pure a) →
  let A : Caller F Φ Bool := fun x => pure (decide (x.2.W = W)); let T (i : F.I) : Table F Φ := written (fun _ => none) (pk i) g sd W
  (Env.random K.ν).Pr (real Ξ A ρ K pk T pair) = 1 ∧ (Env.random K.ν).Pr (aside (fun _ => Common.unif _) (openGame Ξ A ρ K pk T known)) =
    ((MoulinUnaided.EngineWire.strings (G := G)).map (·.W = W) True).toReal
/-- **The objects exist**: a function on all inputs above each narrower one. -/
def Exists : Prop := ∀ (G : Moulin.Engine.Setup) (Φ : Suite G) (Ψ : Wider Φ), Nonempty (Widest Ψ)

theorem exists' : Exists := fun _ _ Ψ => ⟨⟨fun k => Sum.elim (fun x => (Ψ.F k x, 0)) fun _ => ((default, 0), 0), fun _ _ => rfl⟩⟩
attribute [local irreducible] MoulinUnaided.EngineWire.constants MoulinUnaided.EngineWire.strings write in
theorem planted : Planted := by
  intro G F Φ _ _ Ψ Ξ ρ K pk pair known g sd W last A T
  have p (x : Prog K.Z K.V Prop) : (Env.random K.ν).Pr x = (mean (lawWith (ro K.ν) x fun _ => none) fun r => ind r.1).toReal := by
    rw [Env.pr_eq_mean]; exact congrArg _ (mean_pure ..)
  have play' (q s y) : play Ξ q A ρ K s y = pure (decide (s.W = W) = true ∨ False) := by
    simp only [play, layered, A, serve_pure, map_pure, LawfulMonad.pure_bind, last, via_pure]
  have every (i) {n : ℕ} (f : Fin n → Fin G.n) : (each n fun j => (.ask (.inr (.matrix sd (f j))) .ret : Prog _ (Two K.V (Ora₆.Ans F Φ)) _)).serve
      (Common.keeps Ora₆.law) (T i) = pure (fun j => W (f j), T i) := by
    induction n with
    | zero => exact congrArg (fun v => Prog.ret (v, T i)) (Subsingleton.elim ..)
    | succ n ih =>
      have one : Common.keeps (V := K.V) Ora₆.law (.inr (.matrix sd (f 0))) (T i) = pure (W (f 0), T i) := by simp only [Common.keeps, T, written, if_true]
      rw [each_succ, serve_seq]
      erw [serve_call, one, LawfulMonad.pure_bind, serve_seq, ih fun j => f j.succ]
      exact congrArg (fun v : Fin (n + 1) → MoulinUnaided.EngineWire.Matrix => Prog.ret (v, T i)) (funext fun j => Fin.cases rfl (fun _ => rfl) j)
  constructor
  · rw [p, ENNReal.toReal_eq_one_iff, real, mean_lawWith_seq]
    refine (mean_congr _ fun s _ => ?_).trans (mean_const _ 1)
    rw [mean_lawWith_seq]
    refine (mean_congr _ fun y _ => ?_).trans (mean_const _ 1)
    have a : Common.keeps (V := K.V) Ora₆.law (.inr (.group (pk y.1.1))) (T y.1.1) = pure (g, T y.1.1) := by simp only [Common.keeps, T, written, if_true]
    have b : Common.keeps (V := K.V) Ora₆.law (.inr (.seed g)) (T y.1.1) = pure (sd, T y.1.1) := by simp only [Common.keeps, T, written, if_true]
    simp only [play', via_pure, serve_seq]
    erw [serve_call, a, LawfulMonad.pure_bind, serve_call, b, LawfulMonad.pure_bind, every y.1.1 id]
    exact (mean_pure ..).trans (ind_pos (.inl (decide_eq_true rfl)))
  · rw [p, ← mean_ind_true, mean_map, aside, mean_lawWith_map, mean_lawWith_serve, openGame, mean_lawWith_seq, MoulinUnaided.EngineWire.lawWith_constants, mean_map]
    refine congrArg _ (mean_congr _ fun s _ => ?_)
    simp only [play', serve_pure, map_pure, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure, mean_const, decide_eq_true_eq, or_false]
theorem twice : Twice := by
  intro G F Φ Ψ Ξ p g x j S v y hs hp hn hC run
  have one (b : Notes F) (d) (e : b.views[0]? = some d) : fixed g (layer Ξ p (.inl (.inl (.pass 0 v default))) b) =
      .pure (some y, { b with names := v :: b.names, twice := b.twice ∨ v ∈ b.names }) := by
    simp only [layer, e]
    refine (MoulinUnaided.EngineWire.fixed_then g (p := ora (.name (last d.2))) (a := v) (congrArg PMF.pure (hn _)) _).trans ?_
    exact MoulinUnaided.EngineWire.fixed_then g (p := pass (.pass 0 v default)) (a := some y) (congrArg PMF.pure (hp ..)) _
  have first : fixed g (layer Ξ p (.inl (.inl (.start j ⟨.batch S 0 1 4⟩))) ⟨[], fun _ _ => .inr 0, [], False⟩) =
      .pure (true, ⟨[(j, ⟨.batch S 0 1 4⟩, [])], fun _ _ => .inr 0, [], False⟩) := by
    simp only [layer, hC, sort_empty]
    exact MoulinUnaided.EngineWire.fixed_then g (p := pass (.start j ⟨.batch S 0 1 4⟩)) (a := true) (congrArg PMF.pure (hs _)) _
  have next {α β : Type} {q : Upper F Φ α} {a} (h : fixed g q = .pure a) (f : α → Upper F Φ β) := MoulinUnaided.EngineWire.fixed_then g h f
  exact ⟨(next ((next first _).trans ((next (one _ _ rfl) _).trans (next (one _ _ rfl) _))) _).trans (congrArg PMF.pure (by simp)),
    (next ((next first _).trans (next (one _ _ rfl) _)) _).trans (congrArg PMF.pure (by simp))⟩

attribute [local irreducible] Moulin.Engine.crs MoulinUnaided.EngineWire.matrix Common.each in
theorem walk_constants {G : Moulin.Engine.Setup} {Q : Type} {R : Q → Type} (g : (x : Q) → R x) (y) :
    Walk (still g) MoulinUnaided.EngineWire.constants () (MoulinUnaided.Engine.Witness.Small.lone (G := G) y) () := by
  have hs := MoulinUnaided.Engine.Witness.Small.lone_mem (G := G) y
  have hW : (MoulinUnaided.Engine.Witness.Small.lone (G := G) y).W = 0 := rfl
  generalize MoulinUnaided.Engine.Witness.Small.lone (G := G) y = s at hs hW
  refine Walk.bind (a := s) (s' := ()) ?_ (Walk.bind (.sample MoulinUnaided.EngineWire.Witness.matrices_zero ()) ?_)
  · exact MoulinUnaided.EngineWire.Played.walk_of_path (MoulinUnaided.EngineWire.Witness.path_draws _ s (by rwa [Moulin.Engine.lawM_string]))
  · rw [show (fun j => Moulin.Engine.nth (0 : MoulinUnaided.EngineWire.Matrices) (G.point j - 1)) = s.W by
      rw [hW]; funext j; unfold Moulin.Engine.nth; split_ifs <;> rfl]
    exact .ret _ _
attribute [local irreducible] MoulinUnaided.EngineWire.constants layout Job.network₃ MoulinUnaided.EngineWire.Played.session store in
theorem signs : Signs := by
  intro Γ R Φ n Qr r J row spec sound fits cap ok hr Ψ Ξ last d hd X K move
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨g, sup, y, hy, x, hx, go⟩ := AllPath.later (R := R) (d := d) row spec sound fits cap (Nat.pos_of_mul_pos_right ok.1) last
  have hC : #(∅ : Finset (Party Γ.ρ)) < Γ.ρ.T := (by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.T) _ row
  obtain ⟨z, live, sums⟩ := OnEngine.Witness.fresh_for (R := R) hC (disjoint_empty_right J.S) fits.1 ok hx
  let s : Moulin.Engine.Crs (setup Γ ∅ R) := MoulinUnaided.Engine.Witness.Small.lone fun k => Moulin.Engine.uncell fun c => z (k, c)
  have ht := OnEngine.Witness.task_ok (C := ∅) (R := R) fits.1 J.B
  have hF : ((rules r).lay (task (C := ∅) (R := R) J.S J.B)).Fits (task J.S J.B) := OnEngine.Main.layoutFits _ _ _ _ ht
  have hP : MoulinUnaided.Engine.Witness.Plain (task J.S J.B) ((rules r).lay (task (C := ∅) (R := R) J.S J.B)) (max (Γ.ρ.chain - 1) 6) := by
    rw [show (rules r).lay (task J.S J.B) = _ from OnEngine.Witness.layout_task fits.1 ok]; exact OnEngine.Witness.plain ok rfl
  have size : #(((task (C := ∅) (R := R) J.S J.B).old ∪ (task J.S J.B).new) \ ∅) = Γ.ρ.T := by
    rw [← fits.1]; simp [task, Moulin.Engine.Task.old, Moulin.Engine.Task.new, Moulin.Engine.Task.to]
  obtain ⟨a, out, e, w', dg, told, -, -, ⟨x', hf, ho, hs⟩, -, holds, calm, len, -, walk⟩ := MoulinUnaided.EngineWire.Played.seated_from (F := K.face) Ψ (rules r)
    OnWire.limits s (fun y => Ψ.F default y.2) (fun _ => True) _ _ _ _ _ _ (setup_ok row hC) ht
    (MoulinUnaided.EngineWire.Played.rests_init (OnWire.desk s).seeded) id nofun (by
      refine (Nat.zero_add _).trans_le (size.trans_le (le_trans ?_ hr))
      rw [← fits.1]; simpa using card_le_univ J.S) (OnEngine.Witness.reads Γ ∅ R s J.S J.B row hC).1 hF hP (fun _ _ _ _ _ => trivial)
    (MoulinUnaided.EngineWire.Played.ends_sums (setup_ok row hC) ht hF hP live)
  obtain ⟨u, hu, win⟩ := go (fun k i => coinAt ((MoulinUnaided.Engine.honestPart e).shares i) k)
    (sums e ⟨_, x', out, fun j => (a j).σ, holds.1, rfl, rfl, hf, ho, fun j m => (holds.2.2.1 j (mem_sdiff.2 ⟨m, notMem_empty _⟩)).1, hs⟩)
  let nxt (l : List (B32 × Moulin.Engine.Outputs (setup Γ ∅ R))) : (K.after layout).σ :=
    (l.foldr (fun c k => store c.1 c.2.t (fun k i => coinAt ((MoulinUnaided.Engine.honestPart c.2).shares i) k) k) y.2, [])
  have crowd := MoulinUnaided.EngineWire.Played.crowd_length (t := task (C := ∅) (R := R) J.S J.B)
  obtain ⟨b, relayed⟩ := walk_relay Ξ (fun i => X.pair (y.2.state i)) (rules r) (K.after layout) s g J.id (y := ()) (nxt := nxt)
    (fun u e l => by rw [show (K.after layout).enter u e (nxt l) = K.handOver u e (nxt l) from rfl, MoulinUnaided.Engine.Rest.handOver, if_pos trivial]; exact .ret _ _)
    rfl (crowd.symm ▸ size.symm ▸ hC) rfl (calm.book.trans (len.trans ((Nat.zero_add _).trans crowd.symm))) (walk (fun _ => J.id) () [])
    ⟨[], fun _ _ => .inr 0, [], False⟩ ⟨rfl, rfl⟩
  refine real_pos Ξ (rules r) (K.after layout) s g J.id sup (x := (y.1, y.2, [])) ?_ rfl ((walk_fixed.2 hy).map _) ?_
  · exact walk_constants g _
  obtain ⟨σ, c⟩ := u
  rw [serve_via] at hu
  let up : (x : Move (scheme₃ Γ)) → Prog _ (Two (MoulinUnaided.EngineWire.Asking K.face Φ) (Ora₆.Ans K.face Φ)) x.Reply
    | .oracle z => (·.getD (blank (.oracle z))) <$> move (.oracle (.inl z))
    | .step i run x => (·.getD none) <$> move (.step i run x)
    | .corrupt _ => pure none
    | .ideal .. => pure none
  let H := atop (under₁ Ξ (rules r) (K.after layout) s g J.id) (layer Ξ fun i => X.pair (y.2.state i))
  obtain ⟨_, later, rfl⟩ := (walk_fixed.2 hu).unserve.sim (I := fun k t => t = (b, (w', k.1, []), ()))
      (h' := fun x t a t' => Walk H (up x) t a t') (fun x k a k₁ _ i m => by
    subst i
    have base (x) {a k'} (m : Walk (still g) (K.answer x k.1) () (a, k') ()) : H (.inl (.inl (.base (.inl x)))) (b, (w', k.1, []), ()) (some a)
        (b, (w', k', []), ()) := walk_base Ξ (fun i => X.pair (y.2.state i)) (rules r) (K.after layout) s g J.id
      (.inl x) rfl (k := (k.1, [])) (m.map fun r : K.R x × K.σ => (r.1, r.2, [])) b w'
    rcases x with z | ⟨i, run, x⟩ | _ | _
    · exact ⟨_, .ask _ _ (base (.oracle (.inl z)) (serve_call (h := K.answer) .. ▸ m)) (.ret _ _), rfl⟩
    · exact ⟨_, .ask _ _ (base (.step i run x) (serve_call (h := K.answer) .. ▸ m)) (.ret _ _), rfl⟩
    all_goals obtain ⟨_, _⟩ := k; obtain ⟨_, _⟩ := k₁; cases m; exact ⟨_, .ret _ _, rfl⟩) (b, (w', nxt [(J.id, e)]), ()) (by simp only [nxt, List.foldr, holds.1]; rfl)
  refine Walk.bind (a := ((σ, b.twice), w', c, [])) (Walk.serve (u := (_, ())) (u' := (_, ())) 
    (Walk.map (fun r : Option Sig × Notes K.face => (r.1, r.2.twice)) (a := (σ, b)) (Walk.serve (u := (_, _)) (u' := (b, (w', c, []), ())) (relayed.bind later.via)))) ?_
  have fin : Walk (still g) ((K.after layout).last σ (c, [])) () true () :=
    (congrArg (Walk _ ((K.after layout).last σ (c, [])) _ · _) (@decide_eq_true _ (propDecidable _) trivial)).mp
      ((walk_fixed.2 win).map fun q => @decide q (propDecidable _))
  exact (congrArg (Walk _ _ _ · _) (eq_true (.inl rfl))).mp (Walk.map (· = true ∨ b.twice) (walk_left Ξ (K.after layout) g J.id fin))

section
variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R : ℕ} {Φ : Suite (setup Γ C R)} {Ψ : Wider Φ} (Ξ : Widest Ψ)
theorem through {α : Type} (q : Prog P.O P.RO α) (p ρ s b t) : (((All.Control.lift M Φ q).via fun y => .ask (.inl (.inl y)) .ret).serve (layer Ξ p) b).serve
    (below ρ ((rest C R M).after layout) Ψ s) t = (fun a => ((a, b), t)) <$> q.via fun z => .ask (.inl (.inl z)) .ret := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask z k ih =>
    have one : below ρ ((rest C R M).after layout) Ψ s (.inl (.inl (.base (.inl (.oracle z))))) t = .ask (.inl (.inl z)) fun v => .ret (some v, t) := by
      rw [below, lines_base ρ s _ rfl]; rfl
    show (below ρ ((rest C R M).after layout) Ψ s (.inl (.inl (.base (.inl (.oracle z))))) t).bind _ = _
    rw [one]
    exact congrArg (Prog.ask _) (funext ih)
theorem left_back {Z Z' β : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z') → PMF (V' z)} {g : (z : Z) → V z} {q : Prog Z V β} {u a u'}
    (h : Walk (atop (still g) (Common.keeps ν)) (q.via fun z => .ask (.inl z) .ret) u a u') : a ∈ (fixed g q).support := by
  induction q generalizing u with
  | ret b => cases h; exact (PMF.mem_support_pure_iff ..).2 rfl
  | draw l k ih => cases h with | draw c hc h => exact (PMF.mem_support_bind_iff ..).2 ⟨c, hc, ih c h⟩
  | ask x k ih =>
    cases h with | ask r u₁ m h =>
    obtain ⟨_, _⟩ := u; obtain ⟨_, _⟩ := u₁
    cases m with | ask r' _ e m =>
    cases e; cases m
    exact ih _ h
attribute [local irreducible] MoulinUnaided.EngineWire.constants each in
/-- A forger that calls oracles alone wins for certain, if it does so on each table. -/
theorem sure (pair r T) (q : (rest C R M).I → Prog P.O P.RO (Forgery (types Γ)))
    (h : ∀ g, ∃ i c f, fixed g (rest C R M).init = .pure (i, c) ∧ fixed g (q i) = .pure f ∧ fixed g ((rest C R M).last f c) = .pure true) :
    forgery Ξ pair r T (fun x => (All.Control.lift M Φ (q x.1)).via fun y => .ask (.inl (.inl y)) .ret) = 1 := by
  unfold forgery Env.Pr
  rw [ENNReal.toReal_eq_one_iff]
  refine le_antisymm (PMF.coe_le_one _ _) (All.Control.one_le _ _ fun g => ?_)
  obtain ⟨i, c, f, h1, h2, h3⟩ := h g
  have sure (μ : PMF Prop) (all : ∀ a ∈ μ.support, a = True) : μ = .pure True := PMF.ext fun a => by
    have := (PMF.apply_eq_one_iff μ True).2 (Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨μ.support_nonempty, all⟩)
    by_cases e : a = True
    · rw [e, this, PMF.pure_apply, if_pos rfl]
    · rw [PMF.pure_apply, if_neg e]; exact not_not.1 fun m => e (all a m)
  refine sure _ fun a m => ?_
  obtain ⟨s, _, -, m⟩ := (walk_fixed.2 m).split
  obtain ⟨y, _, hy, m⟩ := m.split
  obtain rfl : y = (i, c, []) := (PMF.mem_support_pure_iff ..).1
    ((congrArg (y ∈ PMF.support ·) (Common.Channels.Witness.fixed_map g h1 _)).mp (walk_fixed.1 hy))
  obtain ⟨⟨a', T'⟩, _, m, ⟨⟩⟩ := m.split
  cases m.unserve with | ask _ _ _ m =>
  cases m with | ask _ _ _ m =>
  obtain ⟨sd, _, -, m⟩ := m.split
  obtain ⟨W, _, -, m⟩ := m.split
  unfold play layered at m
  erw [serve_map, through, Functor.map_map, _root_.bind_map_left, via_bind, via_via] at m
  obtain ⟨f', _, m₁, m⟩ := m.split
  obtain rfl : f' = f := (PMF.mem_support_pure_iff ..).1 (h2 ▸ left_back m₁)
  erw [via_map, via_via] at m
  obtain ⟨b, _, m₂, ⟨⟩⟩ := m.split
  obtain rfl : b = true := (PMF.mem_support_pure_iff ..).1 (h3 ▸ left_back m₂)
  exact eq_true (.inl rfl)
end
set_option maxRecDepth 8000 in
theorem zero_image (A : Mat) {ρ : Row} : image A (Deal.secret (ρ := ρ) ⟨0, 0⟩) = 0 := by
  funext i
  simp [Deal.secret, image, Mat.app, modq, ringMul]
theorem noDeal : NoDeal := by
  intro Γ D oneKey R n Qr Φ Ψ Ξ r h T row few A
  have T0 : 0 < Γ.ρ.T := (by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.T) _ row
  have calls (o) (e : ∀ z, o (.inl (.inl (.base (.inl (.oracle z))))) = false) (x k) : (A x).Calls o k :=
    ⟨by simp [e], fun _ => ⟨by simp [e], fun _ => ⟨by simp [e], fun _ => trivial⟩⟩⟩
  refine ⟨sure Ξ _ r T _ fun g => ⟨_, _, _, rfl, rfl, ?_⟩, fun x => calls _ (fun _ => rfl) x _, fun x => calls _ (fun _ => rfl) x _, Nat.zero_le _,
    fun x => calls _ (fun _ => rfl) x _, few, fun _ => ⟨by show 1 ≤ 3; omega, fun _ => ⟨by show 1 ≤ 2; omega, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun x => (calls _ (fun _ => rfl) x _).law⟩
  refine (Common.Channels.Witness.fixed_map g (All.Control.win_eq ..) _).trans (congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) ?_))
  dsimp only
  rw [zero_image]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, .inl rfl, fun h rr => ?_⟩, fun h _ ⟨_, _, _, _, _, _, _, _, _, st⟩ => ?_⟩
  · show size (centred (0 : Common.Vec 5 Fq)) < _
    have : centred (0 : Common.Vec 5 Fq) = 0 := by funext i; simp [centred]
    rw [this]; simp [size]
  · exact congrArg (fun w => take 48 (g (.inl (.inl (_ ++ w1Encode w))))) (All.Control.w0 (_, _) _).symm
  · show Common.weight (fun _ => false) ≤ 55
    simp [Common.weight]
  · cases rr with
    | first =>
      have e : ∀ (w : Log (All.protocol D oneKey 0).scheme) (h : Holding (types Γ)), w.events = [] →
          ({c ∈ h.com.parties | ¬ (All.model D oneKey 0 n Qr).Honest w h c} : Finset _) = ∅ := by
        intro w h e
        ext i
        simp [Model.Honest, Log.Party, Log.Corrupt, e]
      unfold Model.Fit
      rw [e _ _ (by simp only [Finset.toList_empty]; rfl)]
      exact ⟨T0, Nat.zero_le _⟩
    | next _ a => obtain ⟨_, _, _, _, _, _, _, _, st⟩ := a; rw [Finset.toList_empty] at st; exact nomatch st
  · rw [Finset.toList_empty] at st; exact nomatch st
theorem keysShow : KeysShow := by
  intro Γ D oneKey R n Qr ε row lt X
  have one (p : Prog X.P.O X.P.RO Prop) (h : ∀ g, fixed g p = .pure True) : (Env.random X.P.ν).Pr p = 1 :=
    (ENNReal.toReal_eq_one_iff _).2 (le_antisymm (PMF.coe_le_one _ _) (All.Control.one_le _ _ h))
  have two : 1 < Γ.ρ.N := (by decide +kernel : ∀ ρ ∈ rows, 1 < ρ.N) _ row
  refine ⟨fun h => lt.not_ge ((one _ fun g => ?_).ge.trans (h (fun a => {PK.of a 0}) fun _ => by simp)),
    fun h => lt.not_ge ((one _ fun g => ?_).ge.trans (h (fun _ => pure {0}) fun _ => trivial))⟩
  · refine congrArg PMF.pure (eq_true ?_)
    exact congrArg (PK.of _) (zero_image _)
  · exact congrArg PMF.pure (eq_true ⟨⟨0, by omega⟩, notMem_empty _, ⟨1, two⟩, notMem_empty _, Nat.zero_lt_one, .inl ⟨by simp, rfl⟩⟩)

end Glaze.Game.OnKeys.Witness
