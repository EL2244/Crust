import Ml87.Glaze.Joined.Proof.Argument.Argues.Calm
-- A copy of `Glaze.Joined.Proof.Argument.Argues.Shapes` at the constants of ML-DSA-87.
/-! # The steps that call session or board, written out -/
noncomputable section
namespace Glaze.Game.Joined.Arguing
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest Common.Hop Glaze.Game.Argument.Host Matrix
open Finset hiding image
variable {Γ : Setting} {S : Session Γ} {g : Fixed Γ} {k : Public} {i : Party Γ.ρ} {s t : State₂ Γ} {o : Own} {n : Noted Γ} {id : Sid} {run : ℕ}

/-! ## List -/
def Joins (i : Party Γ.ρ) (s : State₂ Γ) (id : Sid) (T : Finset (Party Γ.ρ)) (B : Order Γ) : Prop :=
  ¬ (B.blocks = 0 ∨ #T ≠ B.line.T' ∨ 2 ^ 17 ≤ B.size) ∧ s.1.2.1.pools id = none ∧ i ∈ T ∧ Γ.Δ.listed T B.row
/-- The state after a list is made. -/
def joined (s : State₂ Γ) (id : Sid) (T : Finset (Party Γ.ρ)) {B : Order Γ} (d : Draws Γ B) (p : Round Γ) : State₂ Γ :=
  ((holds s id { set := T, order := B } { s.1.2.2 with listed := fun x => if x.1 = id then d.at x.2 else s.1.2.2.listed x }).1, update s.2 id (some p))
theorem join_form {T B} (m : Joins i s id T B) : stepAt g i run (.inr (.list id T B)) s =
    ses (.take id T B.bare) >>= fun c : Option (ℕ → Quartet) => c.elim (pure (.inner .refused, s)) fun c =>
      let p := opened g i s.1.2.2.pair id T B c; (do
      let d : Draws Γ B ← sample (entries i s.1.2.2 T B); let ν ← sample (Common.unif Four)
      let x ← post (.commit id B.blocks d.kappa ν (d.leaves p)); let a ← sample (Common.unif B32)
      pure (.listed (entered g i id p d.kappa ν x a).own, joined s id T d (entered g i id p d.kappa ν x a))) := by
  simp only [step_eq, if_neg m.1, innerAt, control, if_pos m.2, op, serve_seq, serve_call, op_join, _root_.map_bind, LawfulMonad.bind_assoc]
  congr 1; funext c; cases c; · simp
  simp only [Option.elim_some, LawfulMonad.bind_assoc, pure_bind, if_true, serve_pure, map_pure, update_self]; rfl
theorem join_still {T B} (m : ¬ Joins i s id T B) : stepAt g i run (.inr (.list id T B)) s = pure (.inner .refused, s) := by
  rw [step_eq]; dsimp only; split; · rfl
  simp [innerAt, control, if_neg fun c => m ⟨‹_›, c⟩]

/-! ## Toss, Link, Check and the pass -/
theorem pool_still {x} (m : ∀ p, s.2 id = some p → ∀ tr, (p.next tr i x).via (fixing g) = pure none) : poolAt g i id x s = pure (.inner .refused, s) := by
  unfold poolAt
  cases e : s.2 id
  · rfl
  · rw [Option.elim_some, m _ e]; rfl
def Tosses (i : Party Γ.ρ) (p : Round Γ) (lines : Party Γ.ρ → Listed) : Prop := p.step = 1 ∧ lines i = p.own ∧ ∀ l ∈ p.set, (lines l).nodes.length = p.order.blocks
theorem toss_form {lines p} (e : s.2 id = some p) (m : Tosses i p lines) : stepAt g i run (.inr (.toss id lines)) s =
    (forMembers p.set () fun l => post (.accept id l (lines l))) >>= fun _ =>
      (fun _ => (.secret p.secret, s.1, update s.2 id (some { p with step := 2, lines }))) <$> ses (.seal id (onSet p.set lines)) := by
  unfold Tosses at m
  simp only [step_eq, poolAt, e, Option.elim_some, Round.next, if_pos m, via_bind, via_members, via_post₂, via_run₂, via_pure, _root_.map_bind,
    map_pure, ← bind_pure_comp (x := ses _)]
theorem toss_still {lines} (m : ∀ p, s.2 id = some p → ¬ Tosses i p lines) : stepAt g i run (.inr (.toss id lines)) s = pure (.inner .refused, s) :=
  (step_eq ..).trans (pool_still fun p e _ => congrArg (Prog.via _) (if_neg (m p e)))
/-- The round after Link. -/
def linked (g : Fixed Γ) (k : Public) (i : Party Γ.ρ) (id : Sid) (p : Round Γ) (secrets : Party Γ.ρ → B32) : Round Γ :=
  let seed := at₂ g (.toss (take 64 (g (.inl k.pk.encode))) p.order.sn id (onSet p.set p.lines) (onSet p.set secrets))
  { p with step := 3, secrets, seed, lam := at₂ g (.link seed), tie := p.ν + (show Tie from at₂ g (.tie seed i)) *ᵥ hat p.κ }
theorem opens_iff {p : Round Γ} {secrets} : (p.step = 2 ∧ ∀ l ∈ p.set, (if l ∈ p.set then at₂ g (.tossCommit id l (secrets l)) else 0) = (p.lines l).commit) ↔
    Opens g id p secrets := and_congr_right' (forall₂_congr fun l hl => by rw [if_pos hl])
theorem link_form {secrets p} (e : s.2 id = some p) (m : Opens g id p secrets) : let q := linked g s.1.1 i id p secrets
    stepAt g i run (.inr (.link id secrets)) s = post (.proveKey (id, i, p.own.key) ⟨q.seed, at₂ g (.tie q.seed i), q.tie⟩) >>= fun ok : Bool =>
      if ok then (fun _ => (.links ((List.range p.order.quartets).map q.link) q.tie, s.1, update s.2 id (some q))) <$> ses (.open id (onSet p.set secrets) q.lam)
      else pure (.inner .refused, s) := by
  simp only [step_eq, poolAt, e, Option.elim_some, Round.next, via_bind, via_members, via_ora₂, members_pure, pure_bind, if_pos (opens_iff.2 m), via_post₂,
    _root_.map_bind]
  congr 1; funext ok; cases ok <;> rfl
theorem link_still {secrets} (m : ∀ p, s.2 id = some p → ¬ Opens g id p secrets) : stepAt g i run (.inr (.link id secrets)) s = pure (.inner .refused, s) :=
  (step_eq ..).trans (pool_still fun p e _ => by
    simp only [Round.next, via_bind, via_members, via_ora₂, members_pure, pure_bind, if_neg (mt opens_iff.1 (m p e)), via_pure])
def Checks (i : Party Γ.ρ) (p : Round Γ) (links : List Four) (ties : Party Γ.ρ → Four) : Prop := p.step = 3 ∧ ties i = p.tie ∧ links.length = p.order.quartets
/-- The calls `Q l` for the members of `T` that are not marked. -/
def asking (T : Finset (Party Γ.ρ)) (Q : Party Γ.ρ → Asks Γ Bool) (marked : Party Γ.ρ → Bool) : Asks Γ (Party Γ.ρ → Bool) :=
  forMembers T true fun l => if marked l then pure false else Q l
theorem check_form {links ties p} (e : s.2 id = some p) (m : Checks i p links ties) (marked) : stepAt g i run (.inr (.check id links ties marked)) s =
    asking (before p.set i) (fun l => post (.verifyKey (id, l, (p.lines l).key) ⟨p.seed, at₂ g (.tie p.seed l), ties l⟩)) marked >>= fun ok =>
      if ∀ l, ok l then (fun _ => (.inner .done, s.1, update s.2 id (some { p with step := 4, links, ties }))) <$>
        ses (.vouch id ⟨onSet p.set p.lines, onSet p.set p.secrets, p.lam, links, onSet p.set ties⟩)
      else pure (.inner .refused, s) := by
  unfold Checks at m
  simp only [step_eq, poolAt, e, Option.elim_some, Round.next, if_pos m, via_bind, via_members, via_ite, via_pure, via_ora₂, pure_bind, via_post₂, _root_.map_bind, asking]
  congr 1; funext ok; split <;> rfl
theorem check_still {links ties marked} (m : ∀ p, s.2 id = some p → ¬ Checks i p links ties) :
    stepAt g i run (.inr (.check id links ties marked)) s = pure (.inner .refused, s) :=
  (step_eq ..).trans (pool_still fun p e _ => congrArg (Prog.via _) (if_neg (m p e)))
theorem ready_form {p} (e : s.2 id = some p) (m : p.step = 4) : poolAt g i id (.ready id) s = (fun u : Option (ℕ → Quartet) => u.elim (.inner .refused, s) fun u =>
    (.inner .done, s.1, update s.2 id (some { p with step := 5, coins := if p.late then u + p.pads else p.coins }))) <$> ses (.passed id) := by
  simp only [poolAt, e, Option.elim_some, Round.next, if_pos m, via_map, via_run₂, Functor.map_map]
  congr 1; funext u; cases u <;> rfl
theorem ready_still (m : ∀ p, s.2 id = some p → p.step ≠ 4) : poolAt g i id (.ready id) s = pure (.inner .refused, s) :=
  pool_still fun p e _ => congrArg (Prog.via _) (if_neg (m p e))

/-! ## Prove -/
/-- Two codes that agree at the fixed oracles. -/
def Same {α : Type} (g : Fixed Γ) (p q : Code Γ α) : Prop :=
  (∀ k i pair marked u, p.serve (opAt g k i pair marked) u = q.serve (opAt g k i pair marked) u) ∧ ∀ S r y, Hop.eval (echoAt g S r y) p = Hop.eval (echoAt g S r y) q
theorem Same.hashy {α β : Type} {p : Code Γ α} {f : α → Code Γ β} {q} (h : Only Hashy p) (e : Same g (f (value g p)) q) : Same g (p >>= f) q :=
  ⟨fun _ _ _ _ _ => by rw [serve_seq, serve_hashy h, pure_bind, e.1], fun _ _ _ => by rw [eval_bind, eval_hashy h, e.2]⟩
/-- The party is about to prove. -/
structure Proving (g : Fixed Γ) (i : Party Γ.ρ) (run : ℕ) (s : State₂ Γ) (id : Sid) (b m : ℕ) (y : In Γ) (os : Party Γ.ρ → Score) (x : Held Γ) (p : Round Γ)
    (ct : Dig) (c : Dig × Chal) : Prop where
  held : s.1.2.1.pools id = some x
  round : s.2 id = some p
  place : m < x.order.K
  stage : ∃ v kept o, x.stage b = .scored v kept o ∧ kept m = some c
  code : Same g (control s.1.1 i run (.inr y) s.1.2.1) ((·.elim (.refused, s.1.2.1.staged id x b .used) fun ℓ => (.proved ℓ, s.1.2.1.staged id x b (.proved ct m c os ℓ))) <$>
    op (.prove id (x.order.number b m) ct c (os i)))
/-- The state after the call of the board. -/
def tried (s : State₂ Γ) (id : Sid) (x : Held Γ) (b : ℕ) (y : Stage Γ) (p : Round Γ) (τ : Trial) : State₂ Γ :=
  ((staged s id x b y s.1.2.2).1, update s.2 id (some { p with trial := τ }))
theorem prove_form {b m sum path seeds os x p ct c} (h : Proving g i run s id b m (.prove id b m sum path seeds os) os x p ct c) (early : p.late = false) :
    let N := x.order.number b m; let ℓ := shareAt i p N
    stepAt g i run (.inr (.prove id b m sum path seeds os)) s = (fun τ : Option Trial => τ.elim (.inner .refused, tried s id x b .used p 0) fun τ =>
      (.proved ℓ τ, tried s id x b (.proved ct m c os ℓ) p τ)) <$> post (.prove (p.node id i N) (claimAt g p ⟨N, i, ct, c, os i, ℓ⟩) (radius s.1.2.2 id N) none) := by
  simp only [step_eq, innerAt, h.code.1, op, serve_map, serve_call, op_prove g _ i _ _ id (s.1.2.2, s.2) _ _ _ _ p h.round, Functor.map_map, early]
  congr 1
  · funext τ; cases τ <;> simp [tried, early] <;> rfl
  · rw [early]; rfl
theorem prove_cases (h : Sound i k s o n) (b m sum path seeds os) : (∃ x p ct c, Proving g i run s id b m (.prove id b m sum path seeds os) os x p ct c) ∨
    ∃ s', stepAt g i run (.inr (.prove id b m sum path seeds os)) s = pure (.inner .refused, s') ∧
      Plain g S k i run (.inr (.prove id b m sum path seeds os)) s o n (.refused, s') := by
  have still (e : control s.1.1 i run (.inr (.prove id b m sum path seeds os)) s.1.2.1 = pure (.refused, s.1.2.1)) :
      stepAt g i run (.inr (.prove id b m sum path seeds os)) s = pure (.inner .refused, s) ∧ _ := ⟨by simp [step_eq, inner_pure e], plain_still (g := g) (S := S) h e⟩
  cases e : s.1.2.1.pools id with
  | none => exact .inr ⟨s, still (by simp only [control, e])⟩
  | some x =>
    cases st : x.stage b <;> try (refine .inr ⟨s, still ?_⟩; simp only [control, e, st]; done)
    rename_i v kept a
    by_cases lt : m < x.order.K
    swap; · exact .inr ⟨s, still (by simp only [control, e, st, if_neg lt])⟩
    have used (q : Same g (control s.1.1 i run (.inr (.prove id b m sum path seeds os)) s.1.2.1) (pure (.refused, s.1.2.1.staged id x b .used))) :
        stepAt g i run (.inr (.prove id b m sum path seeds os)) s = pure (.inner .refused, staged s id x b .used s.1.2.2) ∧
        Plain g S k i run (.inr (.prove id b m sum path seeds os)) s o n (.refused, staged s id x b .used s.1.2.2) :=
      ⟨by simp only [step_eq, innerAt, q.1]; rfl, h.staged e (.refl n) rfl rfl (.inl (by simp [st])) nofun nofun
        (.inl ⟨by simp [st, Spent], rfl⟩), rfl, fun t ht => by rw [ht.ledgerAt, ← h.key, q.2]; exact ⟨ht.key, rfl, ht.rounds⟩⟩
    have code : ∃ F : Dig × Chal → Prop, (∀ c, F c → os i = a m) ∧ Same g (control s.1.1 i run (.inr (.prove id b m sum path seeds os)) s.1.2.1)
        ((kept m).elim (pure (.refused, s.1.2.1.staged id x b .used)) fun c => if F c then (·.elim (.refused, s.1.2.1.staged id x b .used) fun ℓ =>
          (.proved ℓ, s.1.2.1.staged id x b (.proved v.ct m c os ℓ))) <$> op (.prove id (x.order.number b m) v.ct c (a m)) else pure (.refused, s.1.2.1.staged id x b .used)) := by
      simp only [control, e, st, if_pos lt]
      refine ⟨_, ?_, .hashy (only_rebound (fun _ => trivial) ..) (.hashy (only_among fun _ _ => .call trivial) (.hashy (only_steer (fun _ => trivial) ..)
        ⟨fun _ _ _ _ _ => by congr!, fun _ _ _ => by congr!⟩))⟩
      exact fun _ c => c.2.2.1
    obtain ⟨F, hF, code⟩ := code
    cases pk : kept m with
    | none => exact .inr ⟨_, used (by rwa [pk] at code)⟩
    | some c =>
      rw [pk, Option.elim_some] at code
      by_cases f : F c
      · obtain ⟨p, e₁, -⟩ := h.held id x e
        exact .inl ⟨x, p, v.ct, c, e, e₁, lt, ⟨v, kept, a, st, pk⟩, by rwa [if_pos f, ← hF c f] at code⟩
      · exact .inr ⟨_, used (by rwa [if_neg f] at code)⟩

/-! ## Answer -/
theorem answer_form {b ls x p ct m c os ℓ} (e : s.1.2.1.pools id = some x) (e₁ : s.2 id = some p) (f : Fits x p) (st : x.stage b = .proved ct m c os ℓ) :
    ∃ y : (Party Γ.ρ → Bool) → Said Γ, ∀ marked, stepAt g i run (.inr (.answer id b ls marked)) s = (fun ok => (.inner (y ok), staged s id x b .used s.1.2.2)) <$>
      asking (before p.set i) (fun l => post (.verify (p.node id l (p.order.number b m)) (claimAt g p ⟨p.order.number b m, l, ct, c, os l, ls l⟩))) marked := by
  rw [← f.set, ← f.order]
  obtain ⟨z, hz⟩ := op_respond g s.1.1 i s.1.2.2.pair id (s.1.2.2, s.2) x.set (x.order.number b m) ct (g (.inr (.inl (.label ct m (onSet x.set os) (onSet x.set ls))))) c os ls
  refine ⟨fun ok => if ls i = ℓ ∧ p.links[x.order.number b m / 4]? = some (∑ j ∈ x.set, ls j) ∧ ∀ j, ok j then .response z else .refused, fun marked => ?_⟩
  have : (forMembers (before x.set i) true fun j => op (.check id ⟨x.order.number b m, j, ct, c, os j, ls j⟩)).serve
      (opAt g s.1.1 i s.1.2.2.pair marked) (s.1.2.2, s.2) = (·, (s.1.2.2, s.2)) <$> asking (before x.set i)
        (fun l => post (.verify (p.node id l (x.order.number b m)) (claimAt g p ⟨x.order.number b m, l, ct, c, os l, ls l⟩))) marked :=
    serve_each_still fun l => by
      split
      · refine (serve_call _ (Op.check ..) _).trans ?_
        rw [op_check, e₁]; rfl
      · rfl
  have link : (op (.link id (x.order.number b m / 4))).serve (opAt g s.1.1 i s.1.2.2.pair marked) (s.1.2.2, s.2) =
      pure (p.links[x.order.number b m / 4]?, (s.1.2.2, s.2)) := (serve_call _ (Op.link ..) _).trans (by rw [op_link, e₁]; rfl)
  simp only [step_eq, innerAt, control, e, st, serve_seq, link, pure_bind, this, bind_map_left, _root_.map_bind, ← bind_pure_comp (x := asking ..)]
  congr 1; funext ok
  by_cases a : ls i = ℓ ∧ p.links[x.order.number b m / 4]? = some (∑ j ∈ x.set, ls j) ∧ ∀ j, ok j
  · simp only [Function.comp, if_pos a, op, serve_seq, serve_call, op_ora, pure_bind, hz]; rfl
  · simp only [Function.comp, if_neg a]; rfl
theorem answer_code {b ls} (m : ∀ x ct n c os ℓ, s.1.2.1.pools id = some x → x.stage b ≠ .proved ct n c os ℓ) (k) :
    control k i run (.inr (.answer id b ls)) s.1.2.1 = pure (.refused, s.1.2.1) := by
  cases e : s.1.2.1.pools id with
  | none => simp only [control, e]
  | some x => cases st : x.stage b <;> first | exact (m _ _ _ _ _ _ e st).elim | simp only [control, e, st]
theorem answer_still {b ls marked} (m : ∀ x ct n c os ℓ, s.1.2.1.pools id = some x → x.stage b ≠ .proved ct n c os ℓ) :
    stepAt g i run (.inr (.answer id b ls marked)) s = pure (.inner .refused, s) := by
  simp only [step_eq, inner_pure (answer_code m _)]; rfl

end Glaze.Game.Joined.Arguing
