import Ml87.Glaze.Centred.Game.Proof.Honest.PoolSteps
import Ml87.Glaze.Joined.Proof.Honest.Correct
import Ml87.Glaze.Joined.Statement.Controls
-- A copy of `Glaze.Joined.Proof.Honest.PoolSteps` at the constants of ML-DSA-87.
/-! # The honest run over session and board: the steps of one member, for any way to answer its calls -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {α β γ Z : Type}

abbrev Table₂ (Γ : Setting) := (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → Hashes₂ Γ y
def Table₂.G (g : Table₂ Γ) (z : Ora₂ Γ) : z.Ans := g (.inr (.inr z))
abbrev Low (Γ : Setting) (Z : Type) := (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Z → PMF (Two (Hashes₂ Γ) Ask₂.Ans y × Z)
/-- The host answers the calls of oracles from the table. -/
class Tabled (g : outParam (Table₂ Γ)) (L : Low Γ Z) : Prop where
  hash : ∀ y z, L (.inl y) z = .pure (g y, z)
abbrev Stepping (Γ : Setting) := Party Γ.ρ → ℕ → Command (types Γ) ⊕ In₂ Γ → State₂ Γ → Calls₂ Γ (Said₂ Γ × State₂ Γ)
/-- One step of member `i`, where `L i` answers its calls. -/
def move (L : Party Γ.ρ → Low Γ Z) (x : Command (types Γ) ⊕ In₂ Γ) (i : Party Γ.ρ) (s : State₂ Γ) (z : Z) : PMF ((Said₂ Γ × State₂ Γ) × Z) :=
  lawWith (L i) (step₂ false i 0 x s) z
/-- The answers to the calls of the check. -/
def mid (L : Low Γ Z) (i : Party Γ.ρ) (pair : Party Γ.ρ → B32) (marked : Party Γ.ρ → Bool) : Host Γ (Rounds Γ × Z) := under L (adapt false i pair marked)
theorem law_inner (L : Low Γ Z) (i marked x s z) : lawWith L (inner false i 0 marked x s) z =
    (step (mid L i s.1.2.2.pair marked) i x s.1 (s.2, z)).map fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2) := by
  rw [inner, lawWith_map, lawWith_serve', ← step_eq, PMF.map_comp, PMF.map_comp]; rfl
/-- The statement `x` in the view of the pool `p`, the pads of member `i`, the key hash and the seed of the toss. -/
def claimOf (g : Table₂ Γ) (p : Round Γ) (x : Claimed Γ) : FullClaim Γ :=
  ⟨x.n, x.ct, x.pick, (g.G (.turn p.seed x.who (x.n / p.order.K)), g.G (.shifts p.seed x.who x.n)), p.lam, g.G (.tie p.seed x.who), p.ties x.who, x.o, x.link, p.order.row⟩
def padsOf (g : Table₂ Γ) (id : Sid) (S : Finset (Party Γ.ρ)) (B : Order Γ) (pair : Party Γ.ρ → B32) (i : Party Γ.ρ) : ℕ → Quartet :=
  padWith 0 fun q : Fin B.quartets => signed S i fun l => g.G (.pads (pair l) id (min i l) (max i l) q)
def trOf (g : Table₂ Γ) (k : Public) : Bytes := Common.take 64 ((lower g).H k.pk.encode)
def seedOf₂ (g : Table₂ Γ) (tr : Bytes) (id : Sid) (p : Round Γ) (secrets : Party Γ.ρ → B32) : Dig :=
  g.G (.toss tr p.order.sn id (onSet p.set p.lines) (onSet p.set secrets))
/-- The pool after Link. -/
def linked (g : Table₂ Γ) (i : Party Γ.ρ) (p : Round Γ) (secrets : Party Γ.ρ → B32) (seed : Dig) : Round Γ :=
  { p with step := 3, secrets, seed, lam := g.G (.link seed), tie := p.ν + (g.G (.tie seed i) : Tie) *ᵥ hat p.κ }

variable {g : Table₂ Γ} {i : Party Γ.ρ} {pair : Party Γ.ρ → B32} {marked : Party Γ.ρ → Bool} {R : Rounds Γ} {z z' : Z} {id : Sid} {p : Round Γ}
section Host
variable {L : Low Γ Z} {tr : Bytes}
theorem low_run (x : Run Γ) : lawWith (α := no_index _) L (run₂ x) z = L (.inr (.inl x)) z := lawWith_call ..
theorem low_post (x : Post Γ) : lawWith (α := no_index _) L (post₂ x) z = L (.inr (.inr x)) z := lawWith_call ..
theorem mid_tag (hp : R id = some p) : mid L i pair marked (.inr (.tag id)) (R, z) = .pure (if p.step = 5 then some (p.seed, p.lam) else none, R, z) := by
  simp only [mid, under, adapt, Ask.pool, hp, lawWith_pure, PMF.pure_map]
theorem mid_share (hp : R id = some p) (n) : mid L i pair marked (.inr (.share id n)) (R, z) = .pure (some ((p.coins (n / 4)).1 (Fin.ofNat _ n)), R, z) := by
  simp only [mid, under, adapt, Ask.pool, hp, lawWith_pure, PMF.pure_map]
theorem mid_link (hp : R id = some p) (q) : mid L i pair marked (.inr (.link id q)) (R, z) = .pure (p.links[q]?.map (·, fun _ => p.link q), R, z) := by
  simp only [mid, under, adapt, Ask.pool, hp, lawWith_pure, PMF.pure_map]
theorem next_toss {lines} (h : p.step = 1) (own : lines i = p.own) (len : ∀ l ∈ p.set, (lines l).nodes.length = p.order.blocks)
    (accept : ∀ l ∈ p.set, L (.inr (.inr (.accept id l (lines l)))) z = .pure ((), z)) (sealed : ∀ x, L (.inr (.inl (.seal id x))) z = .pure ((), z)) :
    lawWith L (p.next tr i (.toss id lines)) z = .pure (some (.secret p.secret, { p with step := 2, lines }), z) := by
  rw [Round.next, if_pos ⟨h, own, len⟩, lawWith_seq, reads_members (reads_still L z) (v := fun _ => ()) (f := fun l => post₂ (.accept id l (lines l)))
    fun l hl => (low_post _).trans (accept l hl), PMF.pure_bind, lawWith_seq, low_run, sealed, PMF.pure_bind, lawWith_pure]
variable [Tabled g L]
theorem low_ora (x : Ora₂ Γ) : lawWith (α := no_index _) L (ora₂ x) z = .pure (g.G x, z) := (lawWith_call ..).trans (Tabled.hash ..)
theorem low_claim (x) : lawWith L (p.claim ora₂ x) z = .pure (claimOf g p x, z) :=
  have r := reads_still L z
  r.bind (low_ora _) (r.bind (low_ora _) (r.bind (low_ora _) (r.pure _)))
theorem mid_hash (u) : Hashing (lower g) (mid L i pair marked) u := by
  rintro (y | y) <;> simp only [mid, under, adapt, lawWith_map, lawWith_call, Tabled.hash, PMF.pure_map] <;> rfl
section Calls
variable (hp : R id = some p)
include hp
theorem mid_spin (b) : mid L i pair marked (.inr (.spin id b)) (R, z) =
    .pure (some fun _ => (g.G (.turn p.seed i b), padWith 0 fun k : Fin p.order.K => g.G (.shifts p.seed i (p.order.number b k))), R, z) := by
  simp only [mid, under, adapt, Ask.pool, hp]
  rw [lawWith_seq, low_ora, PMF.pure_bind, lawWith_seq, (reads_still L z).each (f := fun k : Fin p.order.K => ora₂ (.shifts p.seed i (p.order.number b k)))
    fun _ => low_ora _, PMF.pure_bind, lawWith_pure, PMF.pure_map]
theorem mid_prove (early : p.late = false) (x r) : mid L i pair marked (.inr (.prove id x r)) (R, z) =
    (L (.inr (.inr (.prove (p.node id i x.n) (claimOf g p x) r none))) z).map fun y => (y.1.isSome, update R id (some { p with trial := y.1.getD 0 }), y.2) := by
  simp only [mid, under, adapt, Ask.pool, hp]
  rw [lawWith_seq, low_claim, PMF.pure_bind, lawWith_seq, low_post, if_neg (by simp [early]), PMF.map_bind]
  exact congrArg _ (funext fun _ => PMF.pure_map ..)
theorem mid_check (x) (h : marked x.who = false) : mid L i pair marked (.inr (.check id x)) (R, z) =
    (L (.inr (.inr (.verify (p.node id x.who x.n) (claimOf g p x)))) z).map fun y => (y.1, R, y.2) := by
  simp only [mid, under, adapt, Ask.pool, hp, h, Bool.false_eq_true, if_false]
  rw [lawWith_seq, low_claim, PMF.pure_bind, lawWith_map, low_post, PMF.map_comp]; rfl
theorem mid_enter (e) : mid L i pair marked (.inr (.enter id e)) (R, z) = let κ := (e 0).elim 0 (·.entry.κ)
    (Common.unif Four).bind fun ν => (L (.inr (.inr (.commit id p.order.blocks κ ν fun n => (e n).map fun x => ⟨x.entry, (p.coins (n / 4)).1, (p.coins (n / 4)).2⟩))) z).bind fun r =>
      (Common.unif B32).map fun s => ((), update R id (some { p with step := 1, κ, ν, secret := s, own := ⟨r.1.1, r.1.2, g.G (.tossCommit id i s)⟩ }), r.2) := by
  simp only [mid, under, adapt, Ask.pool, hp, lawWith_sample_seq, PMF.map_bind]
  refine congrArg _ (funext fun ν => ?_)
  rw [lawWith_seq, low_post]
  simp only [PMF.map_bind, lawWith_sample_seq]
  simp only [lawWith_seq, low_ora, PMF.pure_bind, lawWith_pure, PMF.pure_map]
  rfl
end Calls
theorem mid_join {S B} {U : PMF γ} {u : γ → ℕ → Quartet} {z' : γ → Z} (take : L (.inr (.inl (.take id S B.bare))) z = U.map fun a => (some (u a), z' a)) :
    mid L i pair marked (.inr (.join id S B)) (R, z) = U.map fun a =>
      (true, update R id (some { set := S, order := B, coins := u a + padsOf g id S B pair i, pads := padsOf g id S B pair i }), z' a) := by
  simp only [mid, under, adapt]
  rw [lawWith_seq, low_run, take, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  dsimp only [Function.comp]
  rw [lawWith_seq, (reads_still _ _).each fun q => reads_members (reads_still _ _) (f := fun l => ora₂ (.pads (pair l) id (min i l) (max i l) q))
    (v := fun l => g.G (.pads (pair l) id (min i l) (max i l) q)) fun _ _ => low_ora _]
  simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map, signed_ite]
  rfl
theorem next_link {secrets seed} {ok : Bool} (h : p.step = 2) (opens : ∀ l ∈ p.set, g.G (.tossCommit id l (secrets l)) = (p.lines l).commit) (hs : seedOf₂ g tr id p secrets = seed)
    (key : L (.inr (.inr (.proveKey (id, i, p.own.key) ⟨seed, g.G (.tie seed i), (linked g i p secrets seed).tie⟩))) z = .pure (ok, z'))
    (opened : ∀ x y, L (.inr (.inl (.open id x y))) z' = .pure ((), z')) : let q := linked g i p secrets seed
    lawWith L (p.next tr i (.link id secrets)) z = .pure (if ok then some (.links ((List.range q.order.quartets).map q.link) q.tie, q) else none, z') := by
  subst hs
  simp only [Round.next]
  rw [lawWith_seq, reads_members (reads_still L z) (f := fun l => ora₂ (.tossCommit id l (secrets l))) (v := fun l => g.G (.tossCommit id l (secrets l))) fun _ _ => low_ora _,
    PMF.pure_bind, if_pos ⟨h, fun l hl => (if_pos hl).trans (opens l hl)⟩]
  simp only [lawWith_seq, low_ora, PMF.pure_bind, low_post]
  erw [key, PMF.pure_bind]
  cases ok
  · rfl
  · rw [if_pos rfl, if_pos rfl, lawWith_seq, low_run, opened, PMF.pure_bind]; rfl
theorem next_check {links ties} (h : p.step = 3) (own : ties i = p.tie) (len : links.length = p.order.quartets)
    (verify : ∀ l ∈ before p.set i, L (.inr (.inr (.verifyKey (id, l, (p.lines l).key) ⟨p.seed, g.G (.tie p.seed l), ties l⟩))) z = .pure (true, z))
    (vouch : L (.inr (.inl (.vouch id ⟨onSet p.set p.lines, onSet p.set p.secrets, p.lam, links, onSet p.set ties⟩))) z = .pure ((), z')) :
    lawWith L (p.next tr i (.check id links ties fun _ => false)) z = .pure (some (.inner .done, { p with step := 4, links, ties }), z') := by
  rw [Round.next, if_pos ⟨h, own, len⟩, lawWith_seq, reads_members (reads_still L z) (v := fun _ => true) fun l hl => by
    rw [if_neg nofun, lawWith_seq, low_ora, PMF.pure_bind, low_post, verify l hl], PMF.pure_bind, if_pos (by simp), lawWith_seq, low_run, vouch, PMF.pure_bind, lawWith_pure]
end Host

/-! ## The steps of the pool -/
variable {s : State₂ Γ} {L : Party Γ.ρ → Low Γ Z}
/-- What a step of the pool leaves. -/
def after (id : Sid) (s : State₂ Γ) (r : Option (Said₂ Γ × Round Γ)) : Said₂ Γ × State₂ Γ :=
  r.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))
theorem law_pool [Tabled g (L i)] (hp : s.2 id = some p) (x : In₂ Γ) : lawWith (L i) ((s.2 id).elim (pure (.inner .refused, s)) fun p => do
      let tr ← Common.take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      after id s <$> p.next tr i x) z = (lawWith (L i) (p.next (trOf g s.1.1) i x) z).map fun r => (after id s r.1, r.2) := by
  rw [hp, Option.elim_some, lawWith_seq, lawWith_map, lawWith_call, Tabled.hash (L := L i), PMF.pure_map, PMF.pure_bind, lawWith_map]
  simp only [trOf, Table.H, lower]
/-- Toss, Link and Check of the pool `id`. -/
def Middle (id : Sid) : In₂ Γ → Prop | .toss j _ | .link j _ | .check j .. => j = id | _ => False
theorem move_middle [Tabled g (L i)] {x} (hx : Middle id x) (hp : s.2 id = some p) :
    move L (.inr x) i s z = (lawWith (L i) (p.next (trOf g s.1.1) i x) z).map fun r => (after id s r.1, r.2) := by
  rw [move, ← law_pool hp]
  cases x <;> cases hx <;> simp only [step₂, outer, via_via, via_call, via_self] <;> rfl
theorem move_inner {x x'} {F : Said Γ × State₂ Γ → Said₂ Γ} (e : step₂ false i 0 x s = (fun r => (F r, r.2)) <$> inner false i 0 marked x' s) : move L x i s z =
    (step (mid (L i) i s.1.2.2.pair marked) i x' s.1 (s.2, z)).map fun r => ((F (r.1, r.2.1, r.2.2.1), r.2.1, r.2.2.1), r.2.2.2) := by
  rw [move, e, lawWith_map, law_inner, PMF.map_comp]; rfl
theorem move_sign {r : Threshold.Request (types Γ)} (h : r.share = holding s.1.1) : move L (.inl (.sign r)) i s z =
    .pure ((.inner .done, (s.1.1, { s.1.2.1 with approved := update s.1.2.1.approved 0 (some r.msg) }, s.1.2.2), s.2), z) := by
  rw [move_inner (F := fun r => .inner r.1) (by simp only [step₂, outer, via_map, via_call]; rfl), step_sign h, PMF.pure_map]
/-- The end of the final check: the pool is ready if the session passes, and else nothing changes. -/
theorem move_ready [Tabled g (L i)] {S B o} (hp : s.2 id = some p) (h : p.step = 4) (early : p.late = false) (held : s.1.2.1.pools id = some { set := S, order := B })
    (passed : L i (.inr (.inl (.passed id))) z = .pure (o, z)) : move L (.inr (.ready id)) i s z = .pure (if o = none then (.inner .refused, s) else (.inner .done,
      (s.1.1, { s.1.2.1 with pools := update s.1.2.1.pools id (some { set := S, order := B, tag := some p.seed }) }, s.1.2.2), update s.2 id (some { p with step := 5 })), z) := by
  simp only [move, step₂, outer, via_bind, via_via, via_call, via_self, via_map]
  rw [lawWith_seq]
  erw [law_pool hp, Round.next, if_pos h, lawWith_map, low_run, passed, PMF.pure_map, PMF.pure_map, PMF.pure_bind, lawWith_map, law_inner]
  cases o with
  | none =>
    erw [step_unready held ((mid_tag hp).trans (by rw [if_neg (by omega)]))]
    simp only [PMF.pure_map, if_true]
  | some u =>
    erw [step_ready held rfl ((mid_tag (update_self ..)).trans (by rw [if_pos rfl]))]
    simp only [PMF.pure_map, reduceCtorEq, if_false, early, Bool.false_eq_true, after, Option.map_some, Option.elim_some]

/-! ## Session and board -/
variable (g) (τ : Testing) (bad : Party Γ.ρ → Prop) (δ : Party Γ.ρ → Score) (trust : Bool)
/-- The answers to the calls of member `i`, which adds `δ i` to its share of each coin. If `trust` holds, the final check always passes. -/
def low (i : Party Γ.ρ) : Low Γ (Ideal (early Γ))
  | .inl y, z => .pure (g y, z)
  | .inr (.inl (.take id S B)), z => (ideal₂ τ (early Γ) bad (some i) (.inr (.inl (.take id S B))) z).map fun r => (r.1.map fun u q => u q + (fun _ => δ i, 0), r.2)
  | .inr (.inl (.passed id)), z => if trust then .pure (some 0, z) else ideal₂ τ (early Γ) bad (some i) (.inr (.inl (.passed id))) z
  | .inr x, z => ideal₂ τ (early Γ) bad (some i) (.inr x) z
instance (i) : Tabled g (low g τ bad δ trust i) := ⟨fun _ _ => rfl⟩
def stepOf : Bool → Stepping Γ | true => trusting | false => step₂ false
def adds (step : Stepping Γ) : Codes (stepped τ step) := fun i => (stepped τ fun i run x s => adding (δ i) (stepOf trust i run x s)).step i 0
theorem adding_zero (p : Calls₂ Γ α) : adding 0 p = p := by
  refine .trans (congrArg (Prog.via · p) (funext ?_)) (via_self p)
  rintro (y | y | y)
  · rfl
  · cases y with
    | take => exact (congrArg (· <$> run₂ _) (funext fun o => by cases o <;> simp [← Pi.zero_def, ← Prod.zero_eq_mk])).trans (id_map _)
    | _ => rfl
  · rfl
theorem direct_round (step S x w) : direct g bad (adds τ δ trust step) S (.round x) w = each _ (stepBy (move (low g τ bad δ trust) x) S) w := by
  refine congrArg (fun m : _ → StateT _ PMF _ => each _ m w) (funext₂ fun i w => ?_)
  unfold turnAt stepBy
  split_ifs
  · have e : lawWith (desk (𝒮 := stepped τ step) g bad i) (adds τ δ trust step i x () (w.1 i)) w.2 =
        (move (low g τ bad δ trust) x i (w.1 i) w.2).map fun r => (((r.1.1, []), r.1.2), r.2) := by
      cases trust <;> simp only [adds, stepOf, adding, trusting, move, lawWith_via, lawWith_map] <;>
        refine congrArg (fun L => PMF.map _ (lawWith L _ _)) (funext₂ fun y z => ?_) <;> rcases y with y | y | y <;> (try cases y) <;>
        simp only [run₂, lawWith_map, lawWith_call, lawWith_pure, low, if_true, Bool.false_eq_true, if_false] <;>
        first | rfl | exact PMF.bind_pure _ | exact congrArg _ (PMF.bind_pure _)
    rw [turn]
    exact (congrArg _ ((PMF.pure_bind () _).trans e)).trans (PMF.map_comp ..)
  · rfl

end Glaze.Game.Joined.Run
