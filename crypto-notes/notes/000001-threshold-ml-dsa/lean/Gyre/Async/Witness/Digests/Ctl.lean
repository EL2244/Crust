import Gyre.Async.Proof.Binding.Sum
import Gyre.Async.Proof.Signing.SignsCtlOffset
import Gyre.Async.Proof.Signing.SignsCtlProb
import Gyre.Async.Witness.Digests.Run
/-! # Control: the simulation claim of the game with digests fails if the view shows roots whole

This module defines `SimulatesBy`. It states the simulation claim of the game with digests with a map `dg` in place of
`digest`. The map applies in the view, in the game and in the relay alike. With `digest`, `SimulatesBy` is the
original claim. With the identity, the adversary reads the root k_2(1) from the header in the dealer's frame to the
corrupt position and names it in a guess. The game then answers true and the simulator answers false. The control
refutes the claim for this simulator only. -/
open Gyre.Async.Arith Gyre.Async.Circuit Gyre.Async.Game Common Common.Coin
noncomputable section
namespace Gyre.Async.Digests.Wit
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Gyre.Async.JoinRun Gyre.Async.Base.Ctl Classical
section Claim
variable {L : Type} [Field L] [Algebra Fq L] (dg : Game.Setup L → Leaf ℕ (V L) → Leaf ℕ (V L)) (p : Game.Setup L)
/-- The view of a state under the map `dg`. Each network message passes through `onMsg (dg p)`. A frame to a corrupt
position keeps its payload, and every other frame has its payload shut. Each signed item passes through `onSigned (dg
p)`. -/
def coverBy (v : State ℕ (V L)) : Seen L := (⟨[], v.net.map fun y => { y with x := (y.x.1, onMsg (dg p) (match y.x.2 with
    | .frame fr => if p.cor y.x.1 then .frame fr else .frame { fr with pay := shut fr.pay } | m => m)) },
  v.sigs.map fun y => { y with x := onSigned (dg p) y.x }⟩, [])
/-- The game's answer to a call, with views built by `coverBy`. For an action, it looks up the named action among the
hidden processes and moves the state. It returns the covered view of the hidden new state, or nothing and the old
state if the step fails. Other calls go to `reply`. -/
def replyBy (H : Bytes → Common.Out) (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) (ς : SaltName (V L) → ℕ)
    (step : Act ℕ (V L) → State ℕ (V L) → Option (State ℕ (V L))) :
    (x : Call₂ (V L)) → State ℕ (V L) → x.Reply × State ℕ (V L)
  | .old (.act a), σ => let σ' := (named p (p.hide σ).procs a).bind (p.move τ ς step · σ)
    (σ'.map fun σ' => coverBy dg p (p.hide σ'), σ'.getD σ)
  | x, σ => reply p H τ υ ς step x σ
/-- The relay of a call, with views built by `coverBy`. For an action, it looks up the named action in the process list.
If no action matches, it returns nothing. Otherwise it asks the game, returns the covered view and takes the new
process list from the answer. Other calls go to `relay`. -/
def relayBy : (x : Call₂ (V L)) → List (Proc ℕ (V L)) → Coin.Prog (Call₂ (V L)) Call₂.Reply (x.Reply × List (Proc ℕ (V L)))
  | .old (.act a), xs => (named p xs a).elim (.ret (none, xs)) fun a =>
      .ask (.old (.act a)) fun v => .ret (v.map (coverBy dg p ·.1), v.elim xs (·.1.procs))
  | x, xs => relay p x xs
variable [Fintype L] (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) (S : Game.Inputs L) (𝒜 : Adv L)
/-- The real game with views built by `coverBy`. It samples the public value and uniform tables `τ`, `υ`, `π` and salt
bytes `ς`. It then serves the adversary through `replyBy` and applies `test` to the resulting keys and the forgery. -/
def realBy (test : Test) : Coin.P Bool := do
  let u : Public := (← Coin.unif Com, ← Coin.unif (Omega → Game.Rho), Ex)
  let τ := plain (inField sidOf (table S.1.1 (← Coin.unif (S.1.1 → V L))))
  let υ := inField (·.s) (table S.1.2.1 (← Coin.unif (S.1.2.1 → V L)))
  let ς := bytes S.1.2.2 (← Coin.unif (S.1.2.2 → Fin (2 ^ 256))); let π := table S.2 (← Coin.unif (S.2 → V L))
  let c := p.game u H τ υ π
  let (f, σ) ← (𝒜 u).serve (fun x σ => pure (replyBy dg p H τ υ ς (c.step .none) x σ)) .init
  test (fun x => pure (H x)) (p.keysIn u c σ) f
/-- The adversary `𝒜` run through `relayBy` from an empty process list, keeping only its output. -/
def wrapBy : Adv L := fun u => Prod.fst <$> (𝒜 u).serve (relayBy dg p) []
/-- The simulation claim of the game with digests, with `dg` in place of `digest`. The claim quantifies over every setup
satisfying `Ok` and `Blind` and every adversary bounded by `q` and `a`. For large `S`, the probability that `D`
accepts in `realBy`, minus `unbound` and the cost, is at most that under the simulator run on `wrapBy`. -/
def SimulatesBy : Prop := ∀ (p : Game.Setup L) H Ex (𝒜 : Adv L) (q a i : ℕ) (D : Forgery → Bool), p.Ok → Blind p →
  Bounded 𝒜 q a → ∀ᶠ S in Filter.atTop,
    Coin.Pr (realBy dg p H Ex S 𝒜 fun _ _ f => pure (D f)) - unbound -
           p.cost H Ex S (wrapBy dg p 𝒜) (fun _ _ f => pure (D f)) q a ≤
           PrH H (keyed (fun _ _ _ r => pure (D r.1)) Ex (routed Ex (p.sim H S (wrapBy dg p 𝒜)) i))
end Claim

local instance : Fintype K48 := Fintype.ofFinite _
abbrev Pw := Coin.Prog (Call₂ W) (Call₂.Reply (L := K48))
def inTurn {α : Type} : List (Act ℕ W) → Option (Seen K48) → (Option (Seen K48) → Pw α) → Pw α
  | [], v, f => f v
  | a :: l, _, f => .ask (.old (.act a)) fun v => inTurn l v f
def partIn (v : Option (Seen K48)) : W := ((v.bind (·.1.net.getLast?)).bind fun y => match y.x.2 with
  | .frame ⟨_, _, _, _, _, .deal G ..⟩ => (Ctx.rootOf G 2).head?.map (·.part) | _ => none).getD 0
def probe (v : Option (Seen K48)) : Pw Forgery := .ask (.old (.guess keygen 1 1 2 1 (partIn v))) fun b => .ret (withBit (b = true))
def foe : Adv K48 := fun _ => inTurn upTo none probe
abbrev p₀ : Game.Setup K48 := encryptSetup fun _ => 0
theorem inTurn_game {α : Type} {h : (x : Call₂ W) → State ℕ W → x.Reply × State ℕ W} {mv : Act ℕ W → State ℕ W → Option (State ℕ W)}
    {see : State ℕ W → Seen K48} (e : ∀ a σ, h (.old (.act a)) σ = ((mv a σ).map see, (mv a σ).getD σ)) {f : _ → Pw α} :
    ∀ {l σ σ' v}, l.foldlM (fun σ a => mv a σ) σ = some σ' → (l = [] → v = some (see σ)) →
      ((inTurn l v f).serve (fun x σ => pure (h x σ)) σ : Coin.P _) = (f (some (see σ'))).serve (fun x σ => pure (h x σ)) σ'
  | [], _, _, _, h1, h2 => by cases h1; rw [h2 rfl]; rfl
  | a :: l, σ, _, _, h1, _ => by
    obtain ⟨σ₁, h2, h1⟩ := Option.bind_eq_some_iff.1 h1
    rw [inTurn, serve_ask, e, show mv a σ = some σ₁ from h2]
    exact inTurn_game e h1 fun _ => rfl
theorem inTurn_leaf {α γ Q : Type} {R : Q → Type} {h : (x : Call₂ W) → γ → Coin.Prog Q R (x.Reply × γ)} {f : _ → Pw α} {r} :
    ∀ {l v g}, Arith.Leaf ((inTurn l v f).serve h g) r → ∃ v g, Arith.Leaf ((f v).serve h g) r
  | [], v, g, l => ⟨v, g, l⟩
  | _ :: _, _, _, l => let ⟨_, _, l⟩ := leaf_bind.1 l; inTurn_leaf l
theorem few_keygen : Few p₀ (keygen : Sid ℕ W) := by
  obtain ⟨⟨hn, hf, -⟩, -⟩ := keygen_four (A := W)
  have : ∀ j, (keygen : Sid ℕ W).party j = r4.party j := fun _ => rfl
  simp [Few, Sid.positions, hn, hf, this, List.range', r4, Committee.party, encryptSetup, List.filter]
theorem game_true (u H τ υ ς π r) (l : Arith.Leaf ((foe u).serve (fun x σ => (pure (replyBy (fun _ => id) p₀ H (plain τ) υ ς
    ((p₀.game u H (plain τ) υ π).step .none) x σ) : Coin.P _)) .init) r) : r.1.msg = [] := by
  rw [foe, inTurn_game (mv := mvS _ u H τ υ ς π) (see := fun σ => coverBy (fun _ => id) p₀ (p₀.hide σ)) (fun _ _ => rfl)
    upTo_runs (by simp [upTo])] at l
  have hI := gc_nodes (t := fun _ => 0) (u := u) (H := H) (τ := τ) (υ := υ) (π := π)
  have hp : partIn (some (coverBy (fun _ => id) p₀ (p₀.hide (s8 (gc (fun _ => 0) u H τ υ π) (keys (plain τ) keygen 1 1))))) =
      nodes.interp (List.range ((keygen : Sid ℕ W).f + 1)) ((Ctx.keyOf (keys (plain τ) keygen 1 1) 2).getD · 0) 1 := by
    generalize gc (fun _ => 0) u H τ υ π = c at hI
    have : (onHd id (hd c (keys (plain τ) keygen 1 1))) = hd c (keys (plain τ) keygen 1 1) := by simp [onHd]
    simp [partIn, coverBy, Setup.hide, Setup.blank₂, Setup.veilPay, blank, s8, net8, toFour, onMsg, onPay,
      encryptSetup, this, root_two, Ctx.mkRoot, Ctx.mkLeaf, mem4, Ctx.evalAt, hI]
  obtain ⟨⟨hn, hf, -⟩, -⟩ := keygen_four (A := W)
  have hR : p₀.Right (plain τ) keygen 1 1 2 1 (nodes.interp (List.range ((keygen : Sid ℕ W).f + 1))
      ((Ctx.keyOf (keys (plain τ) keygen 1 1) 2).getD · 0) 1) :=
    ⟨by omega, by omega, by simp [pair_keygen], by simp [pair_keygen], by simp [plain, diag]⟩
  rw [probe, hp, serve_ask] at l
  obtain ⟨z, l0, l⟩ := leaf_bind.1 l
  rw [leaf_pure.1 l0] at l
  rw [leaf_pure.1 l]
  exact withBit_msg.2 (decide_eq_true ⟨few_keygen, hR⟩)
theorem sim_false (u H τ τ' υ ς π m r) (l : Arith.Leaf ((wrapBy (fun _ => id) p₀ foe u).serve (p₀.answer u H τ τ' υ ς π) m) r) :
    r.1.msg ≠ [] := by
  have key : ∀ (a : Pw Forgery) xs m r, (∀ g z, Arith.Leaf (a.serve (fun x (g : List (Proc ℕ W) × Rec K48) =>
        (fun y => (y.1.1, y.1.2, y.2)) <$> (relayBy (fun _ => id) p₀ x g.1).serve (p₀.answer u H τ τ' υ ς π) g.2) g) z →
        z.1.msg ≠ []) → Arith.Leaf ((a.serve (relayBy (fun _ => id) p₀) xs).serve (p₀.answer u H τ τ' υ ς π) m) r →
      r.1.1.msg ≠ [] := by
    intro a xs m r h l
    refine h (xs, m) (r.1.1, r.1.2, r.2) ?_
    clear h
    induction a generalizing xs m with
    | ret b => rw [leaf_pure.1 l]; exact .ret _
    | coin n k ih => obtain ⟨i, l⟩ := Base.leaf_coin.1 l; exact .coin i (ih i _ _ l)
    | ask x k ih =>
      rw [serve_ask, Ctl.serve_bind] at l
      obtain ⟨y, l0, l⟩ := leaf_bind.1 l
      exact leaf_bind.2 ⟨_, leaf_map.2 ⟨y, l0, rfl⟩, ih _ _ _ l⟩
  rw [wrapBy, ← bind_pure_comp, Ctl.serve_bind] at l
  obtain ⟨y, l0, l⟩ := leaf_bind.1 l
  rw [leaf_pure.1 l]
  refine key _ _ _ _ (fun g z l => ?_) l0
  obtain ⟨v, g, l⟩ := inTurn_leaf l
  obtain ⟨y, l0, l⟩ := leaf_bind.1 l
  obtain ⟨w, l1, rfl⟩ := leaf_map.1 l0
  have : (relayBy (fun _ => id) p₀ (.old (.guess keygen 1 1 2 1 (partIn v))) g.1).serve (p₀.answer u H τ τ' υ ς π) g.2 =
      pure ((false, g.1), g.2) := by
    show (if Few p₀ keygen then _ else _ : Pw _).serve _ _ = _
    rw [if_pos few_keygen]; rfl
  rw [this] at l1
  rw [leaf_pure.1 l1] at l
  rw [leaf_pure.1 l]
  exact fun e => absurd (withBit_msg.1 e) (by simp)
theorem stock_never {𝒮 : Attacker} (h : ∀ rho A t ws f, Arith.Leaf (𝒮 rho A t ws) f → f.msg ≠ [])
    (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) :
    PrH H (keyed (fun _ _ _ r => pure (decide (r.1.msg = []))) Ex 𝒮) ≤ 1 / 1000 := by
  refine (ENNReal.toReal_mono (b := 1 / 1000) (by simp) ?_).trans (by simp)
  refine prob_bind_const (fun rho T => prob_bind_const (fun s1 T => prob_bind_const (fun s2 T => ?_) T) T) _
  dsimp only
  rw [play, bind_assoc]
  refine prob_bind_const (fun o T => (prob_le_ind (φ := False) (fun l => ?_) T).trans (by simp [ind])) T
  obtain ⟨r, l, e⟩ := leaf_bind.1 l
  exact h _ _ _ _ _ (leaf_serve l) (of_decide_eq_true (leaf_pure.1 e).symm)
attribute [local irreducible] Coin.unif many
theorem needs_digests : ¬ SimulatesBy (L := K48) fun _ => id := by
  intro h
  have : (Filter.atTop : Filter (Game.Inputs K48)).NeBot := Filter.atTop_neBot_iff.2 ⟨⟨((∅, ∅, ∅), ∅)⟩,
    ⟨fun a b => ⟨((a.1.1 ∪ b.1.1, a.1.2.1 ∪ b.1.2.1, a.1.2.2 ∪ b.1.2.2), a.2 ∪ b.2),
      by simp [Prod.le_def], by simp [Prod.le_def]⟩⟩⟩
  obtain ⟨S, h⟩ := (h p₀ 0 0 foe 1 8 0 (fun f => decide (f.msg = [])) (encryptSetup_ok _) (blind_const 0)
    fun _ => by simp [foe, inTurn, upTo, probe, Coin.Prog.Calls]).exists
  have h1 := stock_never (𝒮 := routed 0 (p₀.sim 0 S (wrapBy (fun _ => id) p₀ foe)) 0) (fun rho A t ws f l => by
      iterate 3 obtain ⟨_, -, l⟩ := leaf_bind.1 l
      obtain ⟨z, l1, e1⟩ := leaf_map.1 l
      have l := leaf_serve l1
      rw [e1]
      iterate 5 obtain ⟨_, -, l⟩ := leaf_bind.1 l
      obtain ⟨r, l, e⟩ := leaf_map.1 l
      exact e ▸ sim_false _ _ _ _ _ _ _ _ _ l) 0 0
  have h2 : Coin.Pr (realBy (fun _ => id) p₀ 0 0 S foe fun _ _ f => pure (decide (f.msg = []))) = 1 := by
    rw [Pr_eq, prob_all (fun b l => ?_), ENNReal.toReal_one]
    iterate 6 obtain ⟨_, -, l⟩ := leaf_bind.1 l
    obtain ⟨r, l1, l⟩ := leaf_bind.1 l
    rw [leaf_pure.1 l]
    exact decide_eq_true (game_true _ _ _ _ _ _ r l1)
  have hu : unbound ≤ 1 / 8 := (Bind.unbound_le).trans (by norm_num)
  have h6 : p₀.cost 0 0 S (wrapBy (fun _ => id) p₀ foe) (fun _ _ f => pure (decide (f.msg = []))) 1 8 ≤ 1 / 4 := by
    have : ((91 * (1 + 8) * (1344 * q ^ 4) : ℕ) : ℝ) / (q : ℝ) ^ 16 + ((1 : ℕ) : ℝ) / 2 ^ 256 ≤ 1 / 8 := by norm_num [q]
    rw [Setup.cost, show p₀.NC = 0 from rfl, Finset.sum_range_zero, Setup.luck, show p₀.eps = 1344 * q ^ 4 from rfl]
    linarith
  rw [h2] at h
  linarith
end Gyre.Async.Digests.Wit
