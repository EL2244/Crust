import Ml87.Glaze.Joined.Proof.Argument.Argues.Defs
-- A copy of `Glaze.Joined.Proof.Argument.Argues.Ops` at the constants of ML-DSA-87.
/-! # The operations of a party at fixed oracles -/
noncomputable section
namespace Glaze.Game.Joined.Arguing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop Glaze.Game.Argument.Host Matrix
open Finset hiding image
variable {Γ : Setting} (g : Fixed Γ) (k : Public) (i : Party Γ.ρ) (pair : Party Γ.ρ → B32) (marked : Party Γ.ρ → Bool)

@[simp] theorem via_ora₂ (z : Ora₂ Γ) : Prog.via (α := no_index z.Ans) (fixing g) (ora₂ z) = pure (at₂ g z) := via_call ..
@[simp] theorem via_run₂ (x : Run Γ) : Prog.via (α := no_index x.Ans) (fixing g) (run₂ x) = ses x := via_call ..
@[simp] theorem via_post₂ (x : Post Γ) : Prog.via (α := no_index x.Ans) (fixing g) (post₂ x) = post x := via_call ..
theorem via_members {α : Type} (S : Finset (Party Γ.ρ)) (d : α) (f : Party Γ.ρ → Calls₂ Γ α) :
    (forMembers S d f).via (fixing g) = forMembers S d fun l => (f l).via (fixing g) := by
  simp only [forMembers, via_each, via_ite, via_pure]
theorem members_pure {Q α : Type} {R : Q → Type} (S : Finset (Party Γ.ρ)) (d : α) (f : Party Γ.ρ → α) :
    forMembers S d (fun l => (pure (f l) : Prog Q R α)) = pure fun l => if l ∈ S then f l else d := by
  rw [forMembers, ← each_pure]; congr 1; funext l; split <;> rfl
theorem serve_each_still {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {n : ℕ}
    {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' α} {s : σ} (e : ∀ j, (f j).serve h s = (·, s) <$> f' j) :
    (each n f).serve h s = (·, s) <$> each n f' := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, serve_seq, e, bind_map_left, ih fun j => e j.succ, serve_pure, _root_.map_bind, map_pure]
theorem serve_each_pure {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {n : ℕ}
    {f : Fin n → Prog Q R α} {v : Fin n → α} {s : σ} (e : ∀ j, (f j).serve h s = pure (v j, s)) : (each n f).serve h s = pure (v, s) := by
  rw [serve_each_still (f' := fun j => pure (v j)) e, each_pure]; rfl

def adaptAt (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) (s : Rounds Γ) : Asks Γ (Two (Hashes Γ) Ask.Ans x × Rounds Γ) :=
  (adapt false i pair marked x s).via (fixing g)
variable (s : Rounds Γ) (id : Sid)
theorem adapt_ora (z) : adaptAt g i pair marked (.inl (.inr z)) s = pure (g (.inr (.inl z)), s) := rfl
theorem adapt_tag : adaptAt g i pair marked (.inr (.tag id)) s = pure ((s id).bind fun p => if p.step = 5 then some (p.seed, p.lam) else none, s) := by
  simp only [adaptAt, adapt, Ask.pool]; cases s id <;> rfl
theorem adapt_spin (b) : ∃ w, adaptAt g i pair marked (.inr (.spin id b)) s = pure (w, s) := by
  simp only [adaptAt, adapt, Ask.pool]; cases s id
  · exact ⟨_, rfl⟩
  · simp only [via_bind, via_ora₂, via_each, each_pure, pure_bind, via_pure]; exact ⟨_, rfl⟩
theorem adapt_share (n) : ∃ w, adaptAt g i pair marked (.inr (.share id n)) s = pure (w, s) := by
  simp only [adaptAt, adapt, Ask.pool]; cases s id <;> exact ⟨_, rfl⟩
theorem adapt_link (n) : adaptAt g i pair marked (.inr (.link id n)) s = pure ((s id).bind fun p => p.links[n]?.map (·, fun _ => p.link n), s) := by
  simp only [adaptAt, adapt, Ask.pool]; cases s id <;> rfl
/-- The statement `x` in the view of the round `p`. -/
def claimAt (p : Round Γ) (x : Claimed Γ) : FullClaim Γ :=
  ⟨x.n, x.ct, x.pick, (at₂ g (.turn p.seed x.who (x.n / p.order.K)), at₂ g (.shifts p.seed x.who x.n)), p.lam, at₂ g (.tie p.seed x.who), p.ties x.who, x.o, x.link, p.order.row⟩
theorem adapt_prove (x r) : adaptAt g i pair marked (.inr (.prove id x r)) s = (s id).elim (pure (false, s)) fun p =>
    (fun t : Option Trial => (t.isSome, update s id (some { p with trial := t.getD 0 }))) <$>
      post (.prove (p.node id i x.n) (claimAt g p x) r (if p.late then some (p.coins (x.n / 4)) else none)) := by
  simp only [adaptAt, adapt, Ask.pool]; cases s id <;> rfl
theorem adapt_check (x) : adaptAt g i pair marked (.inr (.check id x)) s = (·, s) <$> (s id).elim (pure false) fun p =>
    if marked x.who then pure false else post (.verify (p.node id x.who x.n) (claimAt g p x)) := by
  simp only [adaptAt, adapt, Ask.pool]; cases s id; · rfl
  dsimp only; cases marked x.who <;> rfl
/-- The round after the shares are taken. -/
def opened (S : Finset (Party Γ.ρ)) (B : Order Γ) (u : ℕ → Quartet) : Round Γ :=
  let pads := padWith 0 fun q : Fin B.quartets => signed S i fun l => if l ∈ S.erase i then at₂ g (.pads (pair l) id (min i l) (max i l) q) else 0
  { set := S, order := B, coins := u + pads, pads, late := false }
theorem adapt_join (S B) : adaptAt g i pair marked (.inr (.join id S B)) s =
    (fun u : Option (ℕ → Quartet) => u.elim (false, s) fun u => (true, update s id (some (opened g i pair id S B u)))) <$> ses (.take id S B.bare) := by
  simp only [adaptAt, adapt, via_bind, via_run₂, ← bind_pure_comp]
  congr 1; funext u; cases u; · rfl
  simp only [via_bind, via_each, via_members, via_ora₂, members_pure, each_pure, pure_bind, via_pure, Option.elim_some, opened]
/-- The round after the commitment. -/
def entered (p : Round Γ) (κ : Fin 128 → ℤ) (ν : Four) (x : List Seed × Seed) (a : B32) : Round Γ :=
  { p with step := 1, κ, ν, secret := a, own := ⟨x.1, x.2, at₂ g (.tossCommit id i a)⟩ }
theorem adapt_enter (e p) (h : s id = some p) : adaptAt g i pair marked (.inr (.enter id e)) s = (do
    let ν ← sample (Common.unif Four)
    let x ← post (.commit id p.order.blocks ((e 0).elim 0 (·.entry.κ)) ν fun n => (e n).map fun x => ⟨x.entry, (p.coins (n / 4)).1, (p.coins (n / 4)).2⟩)
    let a ← sample (Common.unif B32)
    pure ((), update s id (some (entered g i id p ((e 0).elim 0 (·.entry.κ)) ν x a)))) := by
  simp only [adaptAt, adapt, Ask.pool, h]; rfl

def opAt (x : Op Γ) (u : Vault Γ × Rounds Γ) : Asks Γ (x.Ans × Vault Γ × Rounds Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (operate k i x u.1).serve (adaptAt g i pair marked) u.2
variable (u : Vault Γ × Rounds Γ)
theorem op_ora (z) : opAt g k i pair marked (.ora z) u = pure (g (.inr (.inl z)), u) := rfl
theorem op_tag : opAt g k i pair marked (.tag id) u = pure ((u.2 id).bind fun p => if p.step = 5 then some p.seed else none, u) := by
  simp only [opAt, operate, ask, serve_map, serve_call, adapt_tag, map_pure]
  cases u.2 id; · rfl
  simp only [Option.bind_some]; split <;> rfl
theorem op_open (b M e) : opAt g k i pair marked (.open id b M e) u = pure (u.1.seed (id, b), u) := rfl
theorem op_commit (S B b) : Quiet (fun r => r.2.1.key = u.1.key ∧ r.2.2 = u.2) (opAt g k i pair marked (.commit id S B b) u) := by
  refine Quiet.map (P := fun r => r.1.2.key = u.1.key ∧ r.2 = u.2) ?_ fun _ h => h
  obtain ⟨w, hw⟩ := adapt_spin g i pair marked u.2 id b
  simp only [operate, serve_seq, serve_sample, bind_map_left, ora, ask, serve_call, adapt_ora, pure_bind, serve_pure, hw]
  refine Quiet.draw fun sd _ => (Quiet.serve_each (A := fun _ _ => True) (I := (· = u.2)) (fun n s e => ?_) rfl).bind fun r h => Quiet.pure ⟨rfl, h.2⟩
  split
  · simp only [serve_seq, serve_sample, bind_map_left, serve_call, adapt_ora, pure_bind, serve_pure]
    exact Quiet.draw fun _ _ => ⟨trivial, e⟩
  · exact ⟨trivial, e⟩
theorem op_score (S B n c) : Quiet (·.2 = u) (opAt g k i pair marked (.score id S B n c) u) := by
  obtain ⟨w, hw⟩ := adapt_share g i pair marked u.2 id n
  simp only [opAt, operate, serve_seq, ask, serve_call, hw, pure_bind]
  split
  · exact fun _ _ => rfl
  · exact rfl
/-- The radius that the party drew, and its share of the link. -/
def radius (v : Vault Γ) (id : Sid) (n : ℕ) : ℤ := (v.drawn (id, n)).elim 0 (·.1.1)
def shareAt (p : Round Γ) (n : ℕ) : Four := (p.links[n / 4]?.map (·, fun _ : Party Γ.ρ => p.link (n / 4))).elim 0 (·.2 i)
theorem op_prove (n ct x o p) (e : u.2 id = some p) : opAt g k i pair marked (.prove id n ct x o) u =
    (fun t : Option Trial => (if t.isSome then some (shareAt i p n) else none, u.1, update u.2 id (some { p with trial := t.getD 0 }))) <$>
      post (.prove (p.node id i n) (claimAt g p ⟨n, i, ct, x, o, shareAt i p n⟩) (radius u.1 id n) (if p.late then some (p.coins (n / 4)) else none)) := by
  simp only [opAt, operate, ask, serve_seq, serve_map, serve_call, adapt_link, pure_bind, adapt_prove, e, Option.bind_some, Option.elim_some,
    Functor.map_map]
  rfl
theorem op_link (n) : opAt g k i pair marked (.link id n) u = pure ((u.2 id).bind (·.links[n]?), u) := by
  simp only [opAt, operate, ask, serve_map, serve_call, adapt_link, map_pure]
  cases u.2 id with
  | none => rfl
  | some p => simp only [Option.bind_some]; cases p.links[n]? <;> rfl
theorem op_check (x) : opAt g k i pair marked (.check id x) u = (·, u) <$> (u.2 id).elim (pure false) fun p =>
    if marked x.who then pure false else post (.verify (p.node id x.who x.n) (claimAt g p x)) := by
  simp only [opAt, operate, ask, serve_map, serve_call, adapt_check, Functor.map_map]
theorem op_respond (S n ct label c os ls) : ∃ z, ∀ marked, opAt g k i pair marked (.respond id S n ct label c os ls) u = pure (z, u) := by
  have e (marked) : (forMembers (S.erase i) 0 fun l => ora (.mask (u.1.pair l) label)).serve (adaptAt g i pair marked) u.2 =
      pure (fun l => if l ∈ S.erase i then g (.inr (.inl (.mask (u.1.pair l) label))) else 0, u.2) :=
    serve_each_pure fun l => by split <;> rfl
  simp only [opAt, operate, masks, serve_seq, serve_map, e, pure_bind, serve_pure, map_pure]
  exact ⟨_, fun _ => rfl⟩
/-- The draws before the toss. -/
def entries (v : Vault Γ) (S : Finset (Party Γ.ρ)) (B : Order Γ) := each B.size fun _ => listed (Γ.Δ.shape B.row (Γ.Δ.rest v.key S i))
abbrev Draws (Γ : Setting) (B : Order Γ) := Fin B.size → Entry × MeasureTheory.Measure (Vec 257)
def Draws.at {B : Order Γ} (d : Draws Γ B) : ℕ → Option (Entry × MeasureTheory.Measure (Vec 257)) := padWith none fun n => some (d n)
def Draws.kappa {B : Order Γ} (d : Draws Γ B) : Fin 128 → ℤ := ((d.at 0).map fun e => (⟨e.1, 0, 0⟩ : Leaf)).elim 0 (·.entry.κ)
def Draws.leaves {B : Order Γ} (d : Draws Γ B) (p : Round Γ) (n : ℕ) : Option Leaf :=
  ((d.at n).map fun e => (⟨e.1, 0, 0⟩ : Leaf)).map fun x => ⟨x.entry, (p.coins (n / 4)).1, (p.coins (n / 4)).2⟩
theorem op_join (S B) : opAt g k i pair marked (.join id S B) u = ses (.take id S B.bare) >>= fun c : Option (ℕ → Quartet) =>
    c.elim (pure (false, u)) fun c => let p := opened g i pair id S B c; (do
      let d : Draws Γ B ← sample (entries i u.1 S B); let ν ← sample (Common.unif Four)
      let x ← post (.commit id B.blocks d.kappa ν (d.leaves p)); let a ← sample (Common.unif B32)
      pure (true, { u.1 with listed := fun x => if x.1 = id then d.at x.2 else u.1.listed x }, update u.2 id (some (entered g i id p d.kappa ν x a)))) := by
  simp only [opAt, operate, ask, serve_seq, serve_call, adapt_join, bind_map_left, _root_.map_bind]
  congr 1; funext c; cases c; · rfl
  simp only [Option.elim_some, if_true, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
  congr 1; funext d
  simp only [serve_seq, serve_call, adapt_enter _ _ _ _ _ _ _ _ (update_self ..), LawfulMonad.bind_assoc, pure_bind, serve_pure, _root_.map_bind, map_pure,
    update_idem]
  rfl

/-! ## Steps -/
variable (run : ℕ)
def innerAt (x : Command (types Γ) ⊕ In Γ) (s : State₂ Γ) : Asks Γ (Said Γ × State₂ Γ) :=
  (fun r => (r.1.1, (s.1.1, r.1.2, r.2.1), r.2.2)) <$>
    (control s.1.1 i run x s.1.2.1).serve (opAt g s.1.1 i s.1.2.2.pair marked) (s.1.2.2, s.2)
theorem via_inner (x s) : (inner false i run marked x s).via (fixing g) = innerAt g i marked run x s := by
  simp only [inner, via_map, via_serve, serve_map, serve_serve_pair, Functor.map_map]; rfl
def poolAt (x : In₂ Γ) (s : State₂ Γ) : Asks Γ (Said₂ Γ × State₂ Γ) := (s.2 id).elim (pure (.inner .refused, s)) fun p =>
  (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$>
    (p.next (take 64 (g (.inl s.1.1.pk.encode))) i x).via (fixing g)
def plainAt (x : Command (types Γ) ⊕ In Γ) (s : State₂ Γ) : Asks Γ (Said₂ Γ × State₂ Γ) :=
  (fun r => (.inner r.1, r.2)) <$> innerAt g i (fun _ => true) run x s
theorem step_eq (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) : stepAt g i run x s = match x with
    | .inl t => plainAt g i run (.inl t) s
    | .inr (.list id S B) => if B.blocks = 0 ∨ #S ≠ B.line.T' ∨ 2 ^ 17 ≤ B.size then pure (.inner .refused, s) else
        (fun r => (if r.1 = .done then .listed ((r.2.2 id).elim 0 (·.own)) else .inner .refused, r.2)) <$>
          innerAt g i (fun _ => true) run (.inr (.join id S B)) s
    | .inr (.toss id x) => poolAt g i id (.toss id x) s | .inr (.link id x) => poolAt g i id (.link id x) s
    | .inr (.check id x y z) => poolAt g i id (.check id x y z) s
    | .inr (.ready id) => poolAt g i id (.ready id) s >>= fun r => plainAt g i run (.inr (.ready id)) r.2
    | .inr (.commit id b) => plainAt g i run (.inr (.commit id b)) s
    | .inr (.reveal id b e) => plainAt g i run (.inr (.reveal id b e)) s
    | .inr (.score id b picks) => plainAt g i run (.inr (.score id b picks)) s
    | .inr (.prove id b n sum path seeds os) => (fun r => (match r.1 with | .proved ℓ => .proved ℓ ((r.2.2 id).elim 0 (·.trial)) | y => .inner y, r.2)) <$>
        innerAt g i (fun _ => true) run (.inr (.prove id b n sum path seeds os)) s
    | .inr (.answer id b ls marked) => (fun r => (.inner r.1, r.2)) <$> innerAt g i marked run (.inr (.answer id b ls)) s := by
  have pool (id x) : Prog.via (fixing g) ((s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr i x) = poolAt g i id x s := by
    unfold poolAt; cases s.2 id; · rfl
    simp only [Option.elim_some, via_bind, via_map, via_call, fixing, map_pure, pure_bind]
  rcases x with t | x
  · simp only [stepAt, step₂, outer, via_map, via_call, via_inner, plainAt]
  · cases x <;> simp only [stepAt, step₂, outer, via_map, via_bind, via_call, via_inner, plainAt, via_via, via_self, ← pool, via_ite, via_pure]
    rfl

end Glaze.Game.Joined.Arguing
