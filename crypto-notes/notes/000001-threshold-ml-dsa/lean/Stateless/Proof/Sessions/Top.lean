import Stateless.Proof.Sessions.Bad
import Stateless.Proof.Sessions.Tags
import Stateless.Proof.Sessions.Eager
import Stateless.Proof.Sessions.SimEager
import Stateless.Proof.Sessions.Respond
import Stateless.Proof.Sessions.Settle
import Stateless.Proof.Plan
/-! # The game of sessions, written as a mean of runs

The game draws the matrix, the key, the adversary's first stage, piece `J` of every item and the tag keys of `J`, and
runs the adversary against the honest parties. This file writes its probability as a mean of runs, trades the tag keys
for the keys `χ` and the tags that `J` holds (`tagEquiv`), and bounds the game by the same runs with the simulator's
check of claims, up to `q^-9` for each request on which tags are checked (`bad_bound`). -/
noncomputable section
namespace Stateless.Sessions
open Classical Finset Function Common Common.Regularity
open Nunatak (G NoncePiece View cOf ctOf dither signature)
open scoped BigOperators ENNReal

section World
variable (H : Bytes → Out) (expandA : Rho → Mat)

/-- The probability of a true result, for a program that runs to a value and goes on, in an environment with one
state. -/
theorem law_bind_true' {Q α : Type} {R : Q → Type} (E : Env Q R) [Subsingleton E.σ] (w : E.σ) (hs : E.start = PMF.pure w)
    (p : Prog Q R α) (f : α → Prog Q R Prop) :
    E.law (p >>= f) True = mean (lawWith E.answer p w) fun r => E.law (f r.1) True := by
  rw [Env.law_true, hs, mean_pure, lawWith_seq, mean_bind]
  refine mean_congr _ fun r _ => ?_
  rw [Env.law_true, hs, mean_pure, Subsingleton.elim r.2 w]

/-- The probability of a true result after a draw. -/
theorem law_sample_bind_true {Q α : Type} {R : Q → Type} (E : Env Q R) (l : PMF α) (f : α → Prog Q R Prop) :
    E.law (sample l >>= f) True = mean l fun a => E.law (f a) True := by
  rw [Env.law_sample_seq]; exact PMF.bind_apply _ _ _

/-- The probability of a true result after the matrix is drawn. -/
theorem law_matrix_bind_true (f : Rho × Mat → (World.plain H expandA).Prog Prop) :
    (World.plain H expandA).env.law ((World.plain H expandA).matrix >>= f) True =
      mean (unif Rho) fun rho => (World.plain H expandA).env.law (f (rho, expandA rho)) True := by
  rw [show (World.plain H expandA).matrix >>= f = sample (unif Rho) >>= fun rho => f (rho, expandA rho) from rfl,
    law_sample_bind_true]

instance instSubsingletonPlain : Subsingleton (World.plain H expandA).env.σ := inferInstanceAs (Subsingleton Unit)

/-- The one state of the world of fixed functions. -/
def w0 : (World.plain H expandA).env.σ := ()

/-- The same in the world of fixed functions. -/
theorem law_bind_true {α : Type} (p : (World.plain H expandA).Prog α) (f : α → (World.plain H expandA).Prog Prop) :
    (World.plain H expandA).env.law (p >>= f) True =
      mean (lawWith (World.plain H expandA).env.answer p (w0 H expandA)) fun r =>
        (World.plain H expandA).env.law (f r.1) True :=
  law_bind_true' (World.plain H expandA).env (w0 H expandA) rfl p f

/-- The chance that the stock verifier accepts and that a further condition holds. -/
def winIf (pk : PK) (m : Bytes) (σ : Sig) (P : Prop) : ℝ≥0∞ :=
  mean ((World.plain H expandA).env.law (accepts (World.plain H expandA).hash 55 pk m σ)) fun ok => ind (ok ∧ P)

theorem law_accepts_and (pk : PK) (m : Bytes) (σ : Sig) (P : Prop) :
    (World.plain H expandA).env.law (do let ok ← accepts (World.plain H expandA).hash 55 pk m σ; pure (ok ∧ P)) True =
      winIf H expandA pk m σ P := by
  show (World.plain H expandA).env.law ((fun ok => ok ∧ P) <$> accepts (World.plain H expandA).hash 55 pk m σ) True = _
  rw [Env.law_map, ← mean_ind_true, mean_map]; rfl

theorem winIf_mono (pk : PK) (m : Bytes) (σ : Sig) {P P' : Prop} (h : P → P') :
    winIf H expandA pk m σ P ≤ winIf H expandA pk m σ P' :=
  mean_mono _ fun _ _ => ind_mono fun h' => ⟨h'.1, h h'.2⟩

theorem winIf_false (pk : PK) (m : Bytes) (σ : Sig) {P : Prop} (h : ¬ P) : winIf H expandA pk m σ P = 0 :=
  (mean_congr _ fun _ _ => ind_neg fun h' => h h'.2).trans (mean_const _ _)

theorem winIf_le_one (pk : PK) (m : Bytes) (σ : Sig) (P : Prop) : winIf H expandA pk m σ P ≤ 1 :=
  mean_le_one _ fun _ => ind_le_one _
end World
section Serve
variable {Q α σ τ : Type} {R : Q → Type}

/-- A program served by a host with no draws, under a host with one state. -/
theorem lawWith_serve_pure {Q' : Type} {R' : Q' → Type} (g : (y : Q') → τ → PMF (R' y × τ))
    (k : (x : Q) → σ → R x × σ) (p : Prog Q R α) (s : σ) (t : τ) :
    lawWith g (p.serve (fun x b => pure (k x b)) s) t =
      (lawWith (fun x b => PMF.pure (k x b)) p s).map fun r => ((r.1, r.2), t) := by
  rw [lawWith_serve]
  have e := lawWith_abs (h := fun x b => PMF.pure (k x b)) (fun b => (b, t))
    (h' := fun x (u : σ × τ) => (lawWith g (pure (k x u.1) : Prog Q' R' (R x × σ)) u.2).map
      fun r => (r.1.1, r.1.2, r.2)) (fun x b => by
      rw [lawWith_pure, PMF.pure_map, PMF.pure_map]) p s
  rw [← e, PMF.map_comp]; rfl
end Serve

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Forger)

set_option synthInstance.maxSize 2048 in
/-- The probability that the forger wins the game of sessions, as a mean of runs. -/
theorem law_game : (World.plain H expandA).env.law (game H expandA J N B) True =
    mean (unif Rho) fun rho => mean Stock.key fun s =>
      let a : Rho × Mat := (rho, expandA rho)
      let t := image a.2 s
      let pk := PK.of a t
      mean (B.first (a, t)) fun nx =>
      mean (unif (Dig → Index → NoncePiece × (Index → AttemptPiece))) fun own =>
      mean (unif (Party → TagKey)) fun κJ =>
        let key := keyOf nx.1 J s
        let F := piecesOf nx.1 J own
        let κ := update nx.1.tagKey J κJ
        let held : Bytes → Party → Item → Poly → Tag := fun mu W i =>
          itemTags (κ J W) (label mu) i (itemPart a.2 ((F (label mu) i.1).1 W) ((F (label mu) i.1).2 i.2 W))
        mean (lawWith (fun y (u : Book × (World.plain H expandA).env.σ) =>
            PMF.pure ((respond H a.2 pk t J (trueValues H a.2 s key F κ) held y u.1).1,
              (respond H a.2 pk t J (trueValues H a.2 s key F κ) held y u.1).2, u.2))
            (B.rest nx.2 fun W => keyTags (κ J W) (key W)) (⟨∅, ∅, ∅⟩, w0 H expandA))
          fun r => winIf H expandA pk r.1.1 r.1.2
            ((r.1.1 ∉ r.2.1.approved ∨ ¬ IsSignature H a.2 s J F (muOf H pk r.1.1) r.1.2) ∧
              settledCount H a.2 pk s F r.2.1 ≤ N) := by
  unfold game gameOn
  rw [law_matrix_bind_true]
  refine congrArg _ (funext fun rho => ?_)
  rw [law_sample_bind_true]
  refine congrArg _ (funext fun s => ?_)
  rw [law_sample_bind_true]
  refine congrArg _ (funext fun nx => ?_)
  obtain ⟨n, x⟩ := nx
  rw [law_sample_bind_true]
  refine congrArg _ (funext fun own => ?_)
  rw [law_sample_bind_true]
  refine congrArg _ (funext fun κJ => ?_)
  rw [law_bind_true, lawWith_serve, mean_map]
  simp only [lawWith_pure, PMF.pure_map]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨⟨m, σ⟩, b, w⟩ := r
  exact law_accepts_and H expandA _ m σ _
end Game

section Listed
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Listed.Forger)

set_option synthInstance.maxSize 2048 in
/-- The probability that a forger wins the game of listed values, as a mean of runs. -/
theorem law_listed : (World.plain H expandA).env.law (Listed.game H expandA J N B) True =
    mean (unif Rho) fun rho => mean Stock.key fun s =>
      let a : Rho × Mat := (rho, expandA rho)
      let pk := PK.of a (image a.2 s)
      mean (lawWith (fun x (u : Listed.State × (World.plain H expandA).env.σ) =>
          (lawWith (World.plain H expandA).env.answer
            (Listed.host H J N pk (image a.2 s) (trueAns H a.2 s J) x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2))
          (B (a, image a.2 s)) (Listed.State.empty, w0 H expandA))
        fun r => winIf H expandA pk r.1.1 r.1.2
          ((r.1.1 ∉ r.2.1.approved ∨ (muOf H pk r.1.1, r.1.2) ∉ r.2.1.given) ∧ r.2.1.stopped = false) := by
  unfold Listed.game
  rw [law_matrix_bind_true]
  refine congrArg _ (funext fun rho => ?_)
  rw [law_sample_bind_true]
  refine congrArg _ (funext fun s => ?_)
  unfold Listed.play
  rw [law_bind_true, lawWith_serve, mean_map]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨⟨m, σ⟩, L, w⟩ := r
  exact law_accepts_and H expandA _ m σ _

/-- The one state of the closed environment. -/
def cw : Env.closed.σ := ()

/-- The host of the game of listed values in the world of fixed functions is the law of one step of its host. -/
theorem host_eq_hostLaw (A : Mat) (s : Pair) (pk : PK) (t : Vec 6 Fq) {α : Type} (p : Prog Listed.Ask Listed.Ask.Reply α)
    (L : Listed.State) :
    lawWith (fun x (u : Listed.State × (World.plain H expandA).env.σ) =>
        (lawWith (World.plain H expandA).env.answer (Listed.host H J N pk t (trueAns H A s J) x u.1) u.2).map
          fun r => (r.1.1, r.1.2, r.2)) p (L, w0 H expandA) =
      lawWith (hostLaw H A s J N pk t) p (L, cw) := rfl
end Listed

section Reparam
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (n : Named)
  (own : Dig → Index → NoncePiece × (Index → AttemptPiece))

/-- The item values that the tags of `J` cover: the summand of piece `W` of each item, before the key part. -/
def itemVals (F : Pieces) : Dig → Party → Item → Polys := fun l W i => itemPart A ((F l i.1).1 W) ((F l i.1).2 i.2 W)

/-- A polynomial of `ξ` is one for all attempts of a nonce. -/
theorem itemVals_maskAt (F : Pieces) (l : Dig) (W : Party) (i : Item) (p : Poly) :
    itemVals A F l W (maskAt i p) p = itemVals A F l W i p := by
  cases p with
  | inl p => simp [maskAt, itemVals, itemPart, polys]
  | inr p => rfl

/-- The item tags that `J` stores are the tags of the bijection at `maskAt i p`. -/
theorem itemTags_itemVals (F : Pieces) (κ : TagKey) (l : Dig) (W : Party) (i : Item) (p : Poly) :
    itemTags κ l i (itemVals A F l W i) p = rawTag κ l (maskAt i p) (itemVals A F l W (maskAt i p)) p := by
  rw [itemTags_eq_raw]; simp only [rawTag, itemVals_maskAt]

/-- Once the tag keys of `J` are written as `χ` and the tags that `J` holds, the true values are the values checked under
`χ`, apart from the tags that `J` would send, which no honest party reads. -/
theorem trueValues_eq (χ : Chi) (U : Party → Poly → Fin 256 → Tag) (Hd : Dig → Party → Item → Poly → Tag) (mu : Bytes) :
    let key := keyOf n J s
    let F := piecesOf n J own
    let κ := update n.tagKey J ((tagEquiv key (itemVals A F)).symm (χ, U, Hd))
    trueValues H A s key F κ mu = { realValues H A s J key F n U Hd χ mu with tag := (trueValues H A s key F κ mu).tag } := by
  intro key F κ
  set κJ := (tagEquiv key (itemVals A F)).symm (χ, U, Hd) with hκJ
  have hT : tagEquiv key (itemVals A F) κJ = (χ, U, Hd) := Equiv.apply_symm_apply _ _
  have h1 : ∀ W, (κJ W).1 = χ W := fun W => congrFun (congrArg Prod.fst hT) W
  have h2 : ∀ W p k, keyTags (κJ W) (key W) p k = U W p k := fun W p k =>
    congrFun (congrFun (congrFun (congrArg (fun y => y.2.1) hT) W) p) k
  have h3 : ∀ l W i p, itemTags (κJ W) l i (itemVals A F l W i) p = Hd l W (maskAt i p) p := fun l W i p => by
    rw [itemTags_itemVals]
    exact congrFun (congrFun (congrFun (congrFun (congrArg (fun y => y.2.2) hT) l) W) (maskAt i p)) p
  simp only [realValues, trueValues]
  congr 1
  funext P W i cl
  by_cases hP : P = J
  · subst hP
    simp only [if_true, κ, update_self]
    rw [expectedTag_split (κJ W) (label mu) i _ cl.ps cl.val (itemVals A F (label mu) W i) (key W)]
    simp only [h2, h3, heldSum]
    have e4 : ∀ p ∈ cl.ps, applyChi (κJ W) p (cl.val p - (itemVals A F (label mu) W i p +
        keyPart (cOf H mu (trueView H A s F mu i).1) (key W) p)) =
        chiApply (χ W) p (cl.val p - partOf A key F mu (cOf H mu (trueView H A s F mu i).1) W i p) := by
      intro p _
      unfold applyChi chiApply
      rw [h1]
      rfl
    rw [Finset.sum_congr rfl e4]
  · simp only [hP, if_false, κ, update_of_ne hP]
end Reparam

section RestLe
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Forger)

/-- A run against a host with no draws, beside a state that nothing changes. -/
theorem mean_lawWith_beside {Q α σ τ : Type} {R : Q → Type} (h : (y : Q) → σ → R y × σ) (p : Prog Q R α) (b : σ) (w : τ)
    (Fw : α → σ → ℝ≥0∞) :
    mean (lawWith (fun y (u : σ × τ) => PMF.pure ((h y u.1).1, (h y u.1).2, u.2)) p (b, w)) (fun r => Fw r.1 r.2.1) =
      mean (lawWith (fun y b => PMF.pure (h y b)) p b) (fun r => Fw r.1 r.2) := by
  have e := lawWith_abs (h := fun y b => PMF.pure (h y b)) (fun b => (b, w))
    (h' := fun y (u : σ × τ) => PMF.pure ((h y u.1).1, (h y u.1).2, u.2)) (fun y b => by rw [PMF.pure_map]) p b
  rw [← e, mean_map]

set_option synthInstance.maxSize 2048 in
/-- **The tags of the game.** For one key and one set of pieces, the game's runs with uniform tag keys are bounded by the
runs with the simulator's check of claims, with uniform key tags and item tags, up to `q^-9` for each request on which
tags are checked. -/
theorem tags_le (a : Rho × Mat) (s : Pair) (n : Named) (x : B.σ) (own : Dig → Index → NoncePiece × (Index → AttemptPiece))
    {m : ℕ} (hB : ∀ U, (B.rest x U).Calls Ask.checks m) (Fw : Bytes × Sig → Book → ℝ≥0∞) (h1 : ∀ r b, Fw r b ≤ 1) :
    mean (unif (Party → TagKey)) (fun κJ =>
      mean (lawWith (fun y (u : Book × (World.plain H expandA).env.σ) =>
          PMF.pure ((respond H a.2 (PK.of a (image a.2 s)) (image a.2 s) J
              (trueValues H a.2 s (keyOf n J s) (piecesOf n J own) (update n.tagKey J κJ))
              (fun mu W i => itemTags (update n.tagKey J κJ J W) (label mu) i
                (itemPart a.2 ((piecesOf n J own (label mu) i.1).1 W) ((piecesOf n J own (label mu) i.1).2 i.2 W))) y u.1).1,
            (respond H a.2 (PK.of a (image a.2 s)) (image a.2 s) J
              (trueValues H a.2 s (keyOf n J s) (piecesOf n J own) (update n.tagKey J κJ))
              (fun mu W i => itemTags (update n.tagKey J κJ J W) (label mu) i
                (itemPart a.2 ((piecesOf n J own (label mu) i.1).1 W) ((piecesOf n J own (label mu) i.1).2 i.2 W))) y u.1).2,
            u.2))
        (B.rest x fun W => keyTags (update n.tagKey J κJ J W) (keyOf n J s W)) (⟨∅, ∅, ∅⟩, w0 H expandA))
        (fun r => Fw r.1 r.2.1)) ≤
    mean (unif (Party → Poly → Fin 256 → Tag)) (fun U => mean (unif (Dig → Party → Item → Poly → Tag)) (fun Hd =>
      mean (lawWith (fun y b => PMF.pure (respond H a.2 (PK.of a (image a.2 s)) (image a.2 s) J
          (simValues H a.2 s J (keyOf n J s) (piecesOf n J own) n U Hd) (hdRead Hd) y b))
        (B.rest x U) ⟨∅, ∅, ∅⟩) (fun r => Fw r.1 r.2))) + m * ((q : ℝ≥0∞) ^ 9)⁻¹ := by
  set key := keyOf n J s
  set F := piecesOf n J own
  set pk := PK.of a (image a.2 s)
  set t := image a.2 s
  simp only [mean_lawWith_beside]
  -- the integrand as a function of the tag keys
  set E : (Party → TagKey) → ℝ≥0∞ := fun κJ =>
    mean (lawWith (fun y b => PMF.pure (respond H a.2 pk t J (trueValues H a.2 s key F (update n.tagKey J κJ))
      (fun mu W i => itemTags (update n.tagKey J κJ J W) (label mu) i
        (itemPart a.2 ((F (label mu) i.1).1 W) ((F (label mu) i.1).2 i.2 W))) y b))
      (B.rest x fun W => keyTags (update n.tagKey J κJ J W) (key W)) ⟨∅, ∅, ∅⟩) (fun r => Fw r.1 r.2) with hE
  have hmt := mean_tagEquiv key (itemVals a.2 F) (fun y => E ((tagEquiv key (itemVals a.2 F)).symm y))
  simp only [Equiv.symm_apply_apply] at hmt
  rw [hmt]
  -- each point: the game's values are those checked under χ
  have hpt : ∀ χ U Hd, E ((tagEquiv key (itemVals a.2 F)).symm (χ, U, Hd)) =
      mean (lawWith (fun y b => PMF.pure (respond H a.2 pk t J (realValues H a.2 s J key F n U Hd χ)
        (hdRead Hd) y b)) (B.rest x U) ⟨∅, ∅, ∅⟩) (fun r => Fw r.1 r.2) := by
    intro χ U Hd
    set κJ := (tagEquiv key (itemVals a.2 F)).symm (χ, U, Hd) with hκJ
    have hT : tagEquiv key (itemVals a.2 F) κJ = (χ, U, Hd) := Equiv.apply_symm_apply _ _
    have hU : (fun W => keyTags (update n.tagKey J κJ J W) (key W)) = U := by
      funext W p k; rw [update_self]; exact congrFun (congrFun (congrFun (congrArg (fun y => y.2.1) hT) W) p) k
    have hH : (fun mu W i => itemTags (update n.tagKey J κJ J W) (label mu) i
        (itemPart a.2 ((F (label mu) i.1).1 W) ((F (label mu) i.1).2 i.2 W))) = hdRead Hd := by
      funext mu W i p; rw [update_self]
      show itemTags _ _ i (itemVals a.2 F (label mu) W i) p = Hd (label mu) W (maskAt i p) p
      rw [itemTags_itemVals]
      exact congrFun (congrFun (congrFun (congrFun (congrArg (fun y => y.2.2) hT) (label mu)) W) (maskAt i p)) p
    have hV : ∀ y b, respond H a.2 pk t J (trueValues H a.2 s key F (update n.tagKey J κJ)) (hdRead Hd) y b =
        respond H a.2 pk t J (realValues H a.2 s J key F n U Hd χ) (hdRead Hd) y b := by
      intro y b
      have e := respond_tag H a.2 pk t J (realValues H a.2 s J key F n U Hd χ)
        (fun mu => (trueValues H a.2 s key F (update n.tagKey J κJ) mu).tag) (fun mu P hP => by
          funext W i ps
          simp only [trueValues, realValues, update_of_ne hP]) (hdRead Hd) y b
      rw [← e]
      congr 1
      funext mu
      exact trueValues_eq H a.2 s J n own χ U Hd mu
    rw [hE]; simp only []
    rw [hU, hH]
    simp only [hV]
  simp only [hpt]
  -- χ last, then the bound for each value of the tags that J holds
  rw [mean_comm]
  refine (mean_mono _ fun U _ => ?_).trans (by rw [mean_add_const])
  rw [mean_comm]
  refine (mean_mono _ fun Hd _ => ?_).trans (by rw [mean_add_const])
  exact bad_bound H a.2 pk t s J key F n U Hd (hdRead Hd) (B.rest x U) (hB U) ⟨∅, ∅, ∅⟩
    (fun r => Fw r.1 r.2) fun r => h1 r.1 r.2
end RestLe

section Final
variable (H : Bytes → Out) (A : Mat) (s : Pair) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq) (n : Named)
  (U : Party → Poly → Fin 256 → Tag)

/-- One step of the simulator above the game of listed values, with all draws made at the start: the run of a step that
draws nothing, under a host that draws nothing. -/
def stepOwn (own : Dig → Index → NoncePiece × (Index → AttemptPiece)) (Hd : Dig → Party → Item → Poly → Tag) (y : Ask)
    (u : SimState × Listed.State) : y.Reply × SimState × Listed.State :=
  let r := evalPure (lstep H A s J N pk t own) (simulatorE H A pk t J n U Hd y u.1) u.2
  (r.1.1, r.1.2, r.2)
end Final

section ListedRest
variable {Q α τ ω : Type} {R : Q → Type}

/-- A run with no draws, beside a state that the host never changes. -/
theorem evalPure_beside (g : (x : Q) → τ → R x × τ) (p : Prog Q R α) (t : τ) (w : ω) :
    evalPure (fun x (u : τ × ω) => ((g x u.1).1, (g x u.1).2, u.2)) p (t, w) =
      ((evalPure g p t).1, (evalPure g p t).2, w) := by
  induction p generalizing t with
  | ret a => rfl
  | draw l k ih => exact ih _ t
  | ask x k ih => exact ih _ _
end ListedRest

section ListedRest2
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ) (B : Forger)

theorem stepSim_eq (A : Mat) (s : Pair) (pk : PK) (t : Vec 6 Fq) (n : Named) (U : Party → Poly → Fin 256 → Tag)
    (f : (k : Key) → KeyVal k) (Hd : Dig → Party → Item → Poly → Tag) (y : Ask) (st : SimState) (L : Listed.State)
    (w : Env.closed.σ) :
    stepSim H A s J N pk t n U f Hd y (st, L, w) =
      ((stepOwn H A s J N pk t n U (ownOf f) Hd y (st, L)).1, (stepOwn H A s J N pk t n U (ownOf f) Hd y (st, L)).2.1,
        (stepOwn H A s J N pk t n U (ownOf f) Hd y (st, L)).2.2, w) := by
  have ht : tabStep H A s J N pk t f = fun x (u : Listed.State × Env.closed.σ) =>
      ((lstep H A s J N pk t (ownOf f) x u.1).1, (lstep H A s J N pk t (ownOf f) x u.1).2, u.2) := rfl
  simp only [stepSim, stepOwn, ht]
  rw [evalPure_beside (fun x L => lstep H A s J N pk t (ownOf f) x L) _ L w]

set_option synthInstance.maxSize 2048 in
/-- The runs of the game of listed values under the simulator, with all draws made at the start. -/
theorem listed_rest (a : Rho × Mat) (s : Pair) (Fl : Bytes × Sig → Listed.State → ℝ≥0∞) :
    mean (lawWith (fun x (u : Listed.State × (World.plain H expandA).env.σ) =>
          (lawWith (World.plain H expandA).env.answer
            (Listed.host H J N (PK.of a (image a.2 s)) (image a.2 s) (trueAns H a.2 s J) x u.1) u.2).map
              fun r => (r.1.1, r.1.2, r.2))
          (toListed H J B (a, image a.2 s)) (Listed.State.empty, w0 H expandA)) (fun r => Fl r.1 r.2.1) =
      mean (unif ((k : Key) → KeyVal k)) fun f => mean (B.first (a, image a.2 s)) fun nx =>
        mean (unif (Party → Poly → Fin 256 → Tag)) fun U => mean (unif (Dig → Party → Item → Poly → Tag)) fun Hd =>
          mean (lawWith (fun y u => PMF.pure (stepOwn H a.2 s J N (PK.of a (image a.2 s)) (image a.2 s) nx.1 U (ownOf f) Hd y u))
            (B.rest nx.2 U) (⟨⟨∅, ∅, ∅⟩, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩, Listed.State.empty))
            (fun r => Fl r.1 r.2.2) := by
  show mean (lawWith (hostLaw H a.2 s J N (PK.of a (image a.2 s)) (image a.2 s)) (toListed H J B (a, image a.2 s))
    (Listed.State.empty, cw)) (fun r => Fl r.1 r.2.1) = _
  rw [← listed_eager H a.2 s J N (PK.of a (image a.2 s)) (image a.2 s) _ _ (fun _ _ _ h => by cases h) cw, mean_bind]
  refine congrArg _ (funext fun f => ?_)
  unfold toListed
  rw [mean_lawWith_sample_seq]
  refine congrArg _ (funext fun nx => ?_)
  obtain ⟨n, x⟩ := nx
  simp only []
  rw [mean_lawWith_sample_seq]
  refine congrArg _ (funext fun U => ?_)
  rw [mean_lawWith_map, lawWith_serve, mean_map]
  rw [show (fun y (u : SimState × (Listed.State × Env.closed.σ)) =>
      (lawWith (hostTab H a.2 s J N (PK.of a (image a.2 s)) (image a.2 s) f)
        (simulator H a.2 (PK.of a (image a.2 s)) (image a.2 s) J n U y u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)) =
      simLaw H a.2 s J N (PK.of a (image a.2 s)) (image a.2 s) n U f from rfl]
  rw [← sim_eager, mean_bind]
  refine congrArg _ (funext fun Hd => ?_)
  have e : simTab H a.2 s J N (PK.of a (image a.2 s)) (image a.2 s) n U f Hd =
      fun y u => PMF.pure (stepSim H a.2 s J N (PK.of a (image a.2 s)) (image a.2 s) n U f Hd y u) := by
    funext y u; exact simTab_pure ..
  rw [e]
  have e2 := lawWith_abs (h := fun y u => PMF.pure (stepOwn H a.2 s J N (PK.of a (image a.2 s)) (image a.2 s) n U (ownOf f) Hd y u))
    (fun u => (u.1, u.2, cw)) (h' := fun y u => PMF.pure (stepSim H a.2 s J N (PK.of a (image a.2 s)) (image a.2 s) n U f Hd y u))
    (fun y u => by rw [PMF.pure_map, stepSim_eq]) (B.rest x U)
    (⟨⟨∅, ∅, ∅⟩, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩, Listed.State.empty)
  rw [← e2, mean_map]
end ListedRest2

section Core
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N : ℕ)

theorem settledSet_mono (A : Mat) (s : Pair) (pk : PK) (F : Pieces) {b b' : Book} (h : b.passed ⊆ b'.passed) :
    settledSet H A s pk F b ⊆ settledSet H A s pk F b' := fun _ ⟨S, hS, e⟩ => ⟨S, h hS, e⟩

theorem settledCount_mono (A : Mat) (s : Pair) (pk : PK) (F : Pieces) {b b' : Book} (h : b.passed ⊆ b'.passed) :
    settledCount H A pk s F b ≤ settledCount H A pk s F b' := by
  rw [settledCount_eq, settledCount_eq]
  exact Set.ncard_le_ncard (settledSet_mono H A s pk F h) (Set.toFinite _)

theorem respond_passed (A : Mat) (pk : PK) (t : Vec 6 Fq) (V : Bytes → Values) (held : Bytes → Party → Item → Poly → Tag)
    (y : Ask) (b : Book) : b.passed ⊆ (respond H A pk t J V held y b).2.passed := by
  cases y with
  | nonces S => simp only [respond]; split_ifs <;> exact subset_rfl
  | attempts S => simp only [respond]; split_ifs <;> simp [Set.subset_insert]
  | step6 S => exact subset_rfl
  | step7 S m6 => simp only [respond]; split_ifs <;> exact subset_rfl
  | step8 S m7 => simp only [respond]; split_ifs <;> exact subset_rfl
  | step9 S m6 m8 => simp only [respond]; split_ifs <;> exact subset_rfl
  | check S W l => exact subset_rfl

/-- The first states are related. -/
theorem inStep_start (A : Mat) (s : Pair) (pk : PK) (F : Pieces) (Hd : Dig → Party → Item → Poly → Tag) :
    InStep H A s J pk F Hd ⟨∅, ∅, ∅⟩ (⟨⟨∅, ∅, ∅⟩, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩, Listed.State.empty) := by
  unfold InStep Tables NoncesTrue
  refine ⟨rfl, ⟨fun mu ν r h => by simp [Listed.State.empty] at h, fun _ _ => rfl, fun _ _ => by simp [Listed.State.empty],
    fun _ _ => Or.inl rfl, by simp [shownSet, Listed.State.empty], fun _ h => by simp [Listed.State.empty] at h, rfl⟩,
    fun x hx => by simp [shownSet, Listed.State.empty] at hx, fun _ h => by simp [Listed.State.empty] at h,
    fun _ _ _ h => by simp at h, fun _ h => by simp at h⟩

theorem stepOwn_eq (A : Mat) (s : Pair) (pk : PK) (t : Vec 6 Fq) (n : Named) (U : Party → Poly → Fin 256 → Tag)
    (own : Dig → Index → NoncePiece × (Index → AttemptPiece)) (Hd : Dig → Party → Item → Poly → Tag) (y : Ask)
    (st : SimState) (L : Listed.State) :
    stepOwn H A s J N pk t n U own Hd y (st, L) =
      let q := evalPure (lstep H A s J N pk t own) (needValuesE H pk J n Hd y st) L
      ((respond H A pk t J (listedValues H A J n U q.1) (heldOf q.1) y q.1.book).1,
        { q.1 with book := (respond H A pk t J (listedValues H A J n U q.1) (heldOf q.1) y
          q.1.book).2 }, q.2) := by
  simp only [stepOwn, simulatorE]
  rw [evalPure_bind]
  rfl

theorem respond_approved (A : Mat) (pk : PK) (t : Vec 6 Fq) (V : Bytes → Values) (held : Bytes → Party → Item → Poly → Tag)
    (y : Ask) (b : Book) : b.approved ⊆ (respond H A pk t J V held y b).2.approved := by
  cases y with
  | nonces S => simp only [respond]; split_ifs <;> simp [Set.subset_insert]
  | attempts S => simp only [respond]; split_ifs <;> simp [Set.subset_insert]
  | step6 S => exact subset_rfl
  | step7 S m6 => simp only [respond]; split_ifs <;> exact subset_rfl
  | step8 S m7 => simp only [respond]; split_ifs <;> exact subset_rfl
  | step9 S m6 m8 => simp only [respond]; split_ifs <;> exact subset_rfl
  | check S W l => exact subset_rfl

set_option maxRecDepth 10000 in
/-- One step keeps the relation once the simulator's requests have settled what the step reads. -/
theorem step_of (A : Mat) (s : Pair) (pk : PK) (n : Named) (own : Dig → Index → NoncePiece × (Index → AttemptPiece))
    (U : Party → Poly → Fin 256 → Tag) (Hd : Dig → Party → Item → Poly → Tag) (y : Ask) (b : Book) (q1 : SimState)
    (q2 : Listed.State) (hbook : q1.book = b) (hT : Tables H A s J (piecesOf n J own) Hd q1 q2)
    (hC : ∀ e l f, (e, l, f) ∈ b.cookies → e ≠ J → TrueFact H A s (piecesOf n J own) (List.ofFn l) f)
    (hP : ∀ S ∈ b.passed, S.Distinct ∧ FactsTrue H A s pk (piecesOf n J own) S ∧ Covered H pk Hd q1 q2 S)
    (hx : ReadyFor H pk J Hd q1 q2 b y)
    (hsub : shownSet q2 ⊆ settledSet H A s pk (piecesOf n J own) (respond H A pk (image A s) J
      (simValues H A s J (keyOf n J s) (piecesOf n J own) n U Hd) (hdRead Hd) y b).2)
    (hap : ∀ m ∈ q2.approved, m ∈ (respond H A pk (image A s) J
      (simValues H A s J (keyOf n J s) (piecesOf n J own) n U Hd) (hdRead Hd) y b).2.approved)
    (hnew : ∀ S ∈ (respond H A pk (image A s) J (simValues H A s J (keyOf n J s) (piecesOf n J own) n U Hd)
      (hdRead Hd) y b).2.passed, S ∉ b.passed →
        S.Distinct ∧ FactsTrue H A s pk (piecesOf n J own) S ∧ Covered H pk Hd q1 q2 S) :
    (respond H A pk (image A s) J (simValues H A s J (keyOf n J s) (piecesOf n J own) n U Hd) (hdRead Hd)
        y b).1 =
      (respond H A pk (image A s) J (listedValues H A J n U q1) (heldOf q1) y q1.book).1 ∧
    InStep H A s J pk (piecesOf n J own) Hd
      (respond H A pk (image A s) J (simValues H A s J (keyOf n J s) (piecesOf n J own) n U Hd) (hdRead Hd)
        y b).2
      ({ q1 with book := (respond H A pk (image A s) J (listedValues H A J n U q1) (heldOf q1)
        y q1.book).2 }, q2) := by
  subst hbook
  obtain ⟨e, hc⟩ := respond_agrees (U := U) hT hC hP y hx
  refine ⟨congrArg Prod.fst e, ?_, hT, hsub, hap, hc, fun S hS => ?_⟩
  · exact (congrArg Prod.snd e).symm
  · by_cases h : S ∈ q1.book.passed
    · exact hP S h
    · exact hnew S hS h

/-- **The step of the two runs**: from related states in which the game can still win, one step either leaves the game
unable to win, or gives one answer on both sides and related states. -/
theorem core_step (a : Rho × Mat) (s : Pair) (n : Named) (own : Dig → Index → NoncePiece × (Index → AttemptPiece))
    (U : Party → Poly → Fin 256 → Tag) (Hd : Dig → Party → Item → Poly → Tag) (y : Ask) (b : Book)
    (u : SimState × Listed.State)
    (hI : InStep H a.2 s J (PK.of a (image a.2 s)) (piecesOf n J own) Hd b u)
    (hD : ¬ Doom H a.2 s N (PK.of a (image a.2 s)) (piecesOf n J own) b) :
    let r := respond H a.2 (PK.of a (image a.2 s)) (image a.2 s) J
      (simValues H a.2 s J (keyOf n J s) (piecesOf n J own) n U Hd) (hdRead Hd) y b
    let r' := stepOwn H a.2 s J N (PK.of a (image a.2 s)) (image a.2 s) n U own Hd y u
    Doom H a.2 s N (PK.of a (image a.2 s)) (piecesOf n J own) r.2 ∨
      (r.1 = r'.1 ∧ InStep H a.2 s J (PK.of a (image a.2 s)) (piecesOf n J own) Hd r.2 r'.2) := by
  obtain ⟨st, L⟩ := u
  dsimp only
  rw [stepOwn_eq]
  dsimp only
  obtain ⟨hbook, hT, hsub, hap, hC, hP⟩ := hI
  dsimp only at hbook hT hsub hap hP
  subst hbook
  set pk := PK.of a (image a.2 s)
  set F := piecesOf n J own
  set V0 := simValues H a.2 s J (keyOf n J s) F n U Hd
  generalize hq : evalPure (lstep H a.2 s J N pk (image a.2 s) own) (needValuesE H pk J n Hd y st) L = q

  have hsubB : ∀ y' : Ask, settledSet H a.2 s pk F st.book ⊆ settledSet H a.2 s pk F
      (respond H a.2 pk (image a.2 s) J V0 (hdRead Hd) y' st.book).2 := fun y' =>
    settledSet_mono H a.2 s pk F (respond_passed H J a.2 pk _ _ _ y' st.book)
  have hapB : ∀ y' : Ask, ∀ m ∈ st.book.approved, m ∈
      (respond H a.2 pk (image a.2 s) J V0 (hdRead Hd) y' st.book).2.approved := fun y' m hm =>
    respond_approved H J a.2 pk _ _ _ y' st.book hm
  -- a step that leaves the simulator's state as it is
  have same : ∀ y' : Ask, (∀ S ∈ (respond H a.2 pk (image a.2 s) J V0 (hdRead Hd) y' st.book).2.passed,
        S ∈ st.book.passed) → ReadyFor H pk J Hd st L st.book y' →
      (respond H a.2 pk (image a.2 s) J V0 (hdRead Hd) y' st.book).1 =
          (respond H a.2 pk (image a.2 s) J (listedValues H a.2 J n U st) (heldOf st) y'
            st.book).1 ∧
        InStep H a.2 s J pk F Hd (respond H a.2 pk (image a.2 s) J V0 (hdRead Hd) y' st.book).2
          ({ st with book := (respond H a.2 pk (image a.2 s) J (listedValues H a.2 J n U st)
            (heldOf st) y' st.book).2 }, L) := fun y' hpass hx =>
    step_of H J a.2 s pk n own U Hd y' st.book st L rfl hT hC hP hx (hsub.trans (hsubB y'))
      (fun m hm => hapB y' m (hap m hm)) fun S hS hn => absurd (hpass S hS) hn
  cases y with
  | step6 S =>
    have hq0 : q = (st, L) := by rw [← hq]; rfl
    subst hq0
    exact Or.inr (same _ (fun S' h => by simpa [respond] using h) trivial)
  | step7 S m6 =>
    have hq0 : q = (st, L) := by rw [← hq]; rfl
    subst hq0
    refine Or.inr (same _ (fun S' h => ?_) trivial)
    simp only [respond] at h; split_ifs at h <;> exact h
  | step8 S m7 =>
    have hq0 : q = (st, L) := by rw [← hq]; rfl
    subst hq0
    refine Or.inr (same _ (fun S' h => ?_) trivial)
    simp only [respond] at h; split_ifs at h <;> exact h
  | step9 S m6 m8 =>
    have hq0 : q = (st, L) := by rw [← hq]; rfl
    subst hq0
    refine Or.inr (same _ (fun S' h => ?_) trivial)
    simp only [respond] at h; split_ifs at h <;> exact h
  | check S W l =>
    have hq0 : q = (st, L) := by rw [← hq]; rfl
    subst hq0
    exact Or.inr (same _ (fun S' h => by simpa [respond] using h) trivial)
  | nonces S =>
    by_cases hd : S.Distinct
    · have S1 : Tables H a.2 s J F Hd q.1 q.2 ∧ q.1.book = st.book ∧ q.1.held = st.held ∧ shownSet q.2 = shownSet L ∧
          (∀ k r, L.nonces k = some r → q.2.nonces k = some r) ∧ (∀ m ∈ q.2.approved, m ∈ L.approved ∨ m = S.msg) ∧
          (∀ ν, (S.items ν).isSome → (q.2.nonces (muOf H pk S.msg, (ν : ℕ))).isSome) := by
        rw [← hq]; exact settle_nonces (N := N) hT S hd
      obtain ⟨hT', hb', hh', hsh', hkeep, hap', hex⟩ := S1
      have hpass : (respond H a.2 pk (image a.2 s) J V0 (hdRead Hd) (.nonces S) st.book).2.passed =
          st.book.passed := by simp only [respond, if_pos hd]
      right
      refine step_of H J a.2 s pk n own U Hd _ st.book q.1 q.2 hb' hT' hC (fun S' h => ?_) (fun _ => hex) ?_ ?_ ?_
      · obtain ⟨h1, h2, ⟨hc1, hc2⟩⟩ := hP S' h
        refine ⟨h1, h2, ?_, fun i hi => ?_⟩
        · rw [hh']; exact hc1
        · obtain ⟨r, hr, hlt⟩ := hc2 i hi
          exact ⟨r, hkeep _ r hr, hlt⟩
      · rw [hsh']; exact hsub.trans (hsubB _)
      · intro m hm
        rcases hap' m hm with h | h
        · exact hapB _ m (hap m h)
        · subst h; simp only [respond, if_pos hd]; exact Set.mem_insert _ _
      · intro S' h hn; rw [hpass] at h; exact absurd h hn
    · have hq0 : q = (st, L) := by rw [← hq]; simp only [needValuesE, if_neg hd]; rfl
      subst hq0
      refine Or.inr (same _ (fun S' h => ?_) fun h => absurd h hd)
      simp only [respond, if_neg hd] at h; exact h
  | attempts S =>
    by_cases hs : Starts H pk J st.book S
    · have S2 : Tables H a.2 s J F Hd q.1 q.2 ∧ q.1.book = st.book ∧
          q.1.held = (addHeld S (S.label H pk) st (hdAt Hd (S.label H pk))).held ∧
          (∀ x ∈ shownSet q.2, x ∈ shownSet L ∨ x ∈ settledSet H a.2 s pk F ⟨{S}, ∅, ∅⟩) ∧
          (∀ m ∈ q.2.approved, m ∈ L.approved ∨ m = S.msg) ∧
          (∀ S', Covered H pk Hd st L S' → Covered H pk Hd q.1 q.2 S') ∧
          (Covered H pk Hd q.1 q.2 S ∨ (N ≤ q.2.settled ∧ ∃ x ∈ settledSet H a.2 s pk F ⟨{S}, ∅, ∅⟩, x ∉ shownSet q.2)) := by
        rw [← hq]; exact settle_attempts hT S hs
      obtain ⟨hT', hb', -, hsh', hap', hcov, hdone⟩ := S2
      have hpass : (respond H a.2 pk (image a.2 s) J V0 (hdRead Hd) (.attempts S) st.book).2.passed =
          insert S st.book.passed := by simp only [respond, if_pos hs]
      have happ : S.msg ∈ (respond H a.2 pk (image a.2 s) J V0 (hdRead Hd) (.attempts S) st.book).2.approved := by
        simp only [respond, if_pos hs]; exact Set.mem_insert _ _
      have hS1 : settledSet H a.2 s pk F ⟨{S}, ∅, ∅⟩ ⊆ settledSet H a.2 s pk F
          (respond H a.2 pk (image a.2 s) J V0 (hdRead Hd) (.attempts S) st.book).2 :=
        settledSet_mono H a.2 s pk F (by rw [hpass]; exact Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      have hsub' : shownSet q.2 ⊆ settledSet H a.2 s pk F
          (respond H a.2 pk (image a.2 s) J V0 (hdRead Hd) (.attempts S) st.book).2 := fun x hx =>
        (hsh' x hx).elim (fun h => hsubB _ (hsub h)) fun h => hS1 h
      rcases hdone with cov | ⟨hN, x, hx, hxn⟩
      · right
        refine step_of H J a.2 s pk n own U Hd _ st.book q.1 q.2 hb' hT' hC
          (fun S' h => ⟨(hP S' h).1, (hP S' h).2.1, hcov S' (hP S' h).2.2⟩) (fun _ => cov) hsub' ?_ ?_
        · intro m hm
          rcases hap' m hm with h | h
          · exact hapB _ m (hap m h)
          · subst h; exact happ
        · intro S' h hn
          rw [hpass] at h
          rcases h with h | h
          · subst h; exact ⟨hs.1, factsTrue_of_starts hs hC, cov⟩
          · exact absurd h hn
      · left
        show N < settledCount H a.2 pk s F _
        rw [settledCount_eq]
        have hset := hT'.2.2.2.2.1
        calc N ≤ (shownSet q.2).ncard := hset ▸ hN
          _ < (insert x (shownSet q.2)).ncard := by
              rw [Set.ncard_insert_of_notMem hxn (Set.toFinite _)]; exact Nat.lt_succ_self _
          _ ≤ _ := Set.ncard_le_ncard (Set.insert_subset (hS1 hx) hsub') (Set.toFinite _)
    · have hq0 : q = (st, L) := by rw [← hq]; simp only [needValuesE, if_neg hs]; rfl
      subst hq0
      refine Or.inr (same _ (fun S' h => ?_) fun h => absurd h hs)
      simp only [respond, if_neg hs] at h; exact h

set_option maxRecDepth 10000 in
/-- **The runs agree until the game can no longer win.** For one key, one set of pieces and one set of tags that the
corrupt party holds, the game with the simulator's check wins no more often than the simulator above the game of listed
values with its draws made at the start. -/
theorem core_le (a : Rho × Mat) (s : Pair) (n : Named) (own : Dig → Index → NoncePiece × (Index → AttemptPiece))
    (U : Party → Poly → Fin 256 → Tag) (Hd : Dig → Party → Item → Poly → Tag)
    (p : Prog Ask Ask.Reply (Bytes × Sig)) :
    mean (lawWith (fun y b => PMF.pure (respond H a.2 (PK.of a (image a.2 s)) (image a.2 s) J
        (simValues H a.2 s J (keyOf n J s) (piecesOf n J own) n U Hd) (hdRead Hd) y b)) p ⟨∅, ∅, ∅⟩)
      (fun r => winIf H expandA (PK.of a (image a.2 s)) r.1.1 r.1.2
        ((r.1.1 ∉ r.2.approved ∨ ¬ IsSignature H a.2 s J (piecesOf n J own) (muOf H (PK.of a (image a.2 s)) r.1.1) r.1.2) ∧
          settledCount H a.2 (PK.of a (image a.2 s)) s (piecesOf n J own) r.2 ≤ N)) ≤
    mean (lawWith (fun y u => PMF.pure (stepOwn H a.2 s J N (PK.of a (image a.2 s)) (image a.2 s) n U own Hd y u)) p
        (⟨⟨∅, ∅, ∅⟩, fun _ _ => none, fun _ _ => none, fun _ _ => none⟩, Listed.State.empty))
      (fun r => winIf H expandA (PK.of a (image a.2 s)) r.1.1 r.1.2
        ((r.1.1 ∉ r.2.2.approved ∨ (muOf H (PK.of a (image a.2 s)) r.1.1, r.1.2) ∉ r.2.2.given) ∧ r.2.2.stopped = false)) := by
  refine mean_doom (fun y b => respond H a.2 (PK.of a (image a.2 s)) (image a.2 s) J
      (simValues H a.2 s J (keyOf n J s) (piecesOf n J own) n U Hd) (hdRead Hd) y b)
    (stepOwn H a.2 s J N (PK.of a (image a.2 s)) (image a.2 s) n U own Hd)
    (Inv := InStep H a.2 s J (PK.of a (image a.2 s)) (piecesOf n J own) Hd)
    (Doom := Doom H a.2 s N (PK.of a (image a.2 s)) (piecesOf n J own))
    (fun y b u hI hD => core_step H J N a s n own U Hd y b u hI hD)
    (fun y b hd => lt_of_lt_of_le hd (settledCount_mono H a.2 s _ _ (respond_passed H J a.2 _ _ _ _ y b)))
    (fun r hd => winIf_false H expandA _ _ _ fun h => absurd h.2 (not_le.2 hd))
    (fun r b u hI hD => winIf_mono H expandA _ _ _ fun h => ?_) p (inStep_start H J a.2 s _ _ Hd)
  obtain ⟨-, ⟨-, -, -, -, -, hg, hst⟩, -, hap, -⟩ := hI
  obtain ⟨h1, -⟩ := h
  refine ⟨?_, hst⟩
  rcases h1 with hm | hs
  · left; intro hm'; exact hm (hap _ hm')
  · right; intro hs'
    have h2 := hg _ hs'
    exact hs h2
end Core

section Main
set_option synthInstance.maxSize 2048 in
/-- **Sessions show true values alone** (Lemma 5, for steps 6 to 9, tags and facts). -/
theorem showsListed : ShowsListed := by
  intro H expandA J N n B hB
  have key : (World.plain H expandA).env.law (game H expandA J N B) True ≤
      (World.plain H expandA).env.law (Listed.game H expandA J N (toListed H J B)) True + n * ((q : ℝ≥0∞) ^ 9)⁻¹ := by
    rw [law_game, law_listed, ← mean_add_const]
    refine mean_mono _ fun rho _ => ?_
    rw [← mean_add_const]
    refine mean_mono _ fun s _ => ?_
    set a : Rho × Mat := (rho, expandA rho)
    set pk := PK.of a (image a.2 s)
    rw [listed_rest H expandA J N B a s (fun ms L => winIf H expandA pk ms.1 ms.2
      ((ms.1 ∉ L.approved ∨ (muOf H pk ms.1, ms.2) ∉ L.given) ∧ L.stopped = false))]
    rw [mean_comm (unif ((k : Key) → KeyVal k)) (B.first (a, image a.2 s))]
    refine le_trans (mean_mono _ fun nx _ => mean_mono _ fun own _ =>
      tags_le H expandA J B a s nx.1 nx.2 own (fun U => hB nx.2 U)
        (fun ms b => winIf H expandA pk ms.1 ms.2
          ((ms.1 ∉ b.approved ∨ ¬ IsSignature H a.2 s J (piecesOf nx.1 J own) (muOf H pk ms.1) ms.2) ∧
            settledCount H a.2 pk s (piecesOf nx.1 J own) b ≤ N)) (fun _ _ => winIf_le_one ..)) ?_
    simp only [mean_add_const]
    refine add_le_add (mean_mono _ fun nx _ => le_of_eq_of_le (mean_unif_ownOf _).symm ?_) le_rfl
    refine mean_mono _ fun f _ => mean_mono _ fun U _ => mean_mono _ fun Hd _ => ?_
    exact core_le H expandA J N a s nx.1 (ownOf f) U Hd (B.rest nx.2 U)
  have hq : (0 : ℝ) ≤ n / (q : ℝ) ^ 9 := by positivity
  have e : ENNReal.ofReal (n / (q : ℝ) ^ 9) = n * ((q : ℝ≥0∞) ^ 9)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast, div_eq_mul_inv]
  have := Env.pr_le_of_law (World.plain H expandA).env (World.plain H expandA).env (p := game H expandA J N B)
    (p' := Listed.game H expandA J N (toListed H J B)) zero_le_one hq (by rw [ENNReal.ofReal_one, one_mul, e]; exact key)
  simpa [World.Pr] using this

/-- **Unforgeable and unique** (Theorem 1, in the model of the sessions), given the bound on the game of listed values. -/
theorem unique_of_listed (h1 : Listed.Unique) : Sessions.Unique := Sessions.unique_of showsListed h1
end Main
end Stateless.Sessions
