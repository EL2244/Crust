import Glaze.Game.Proof.Argument.Argues.Defs
/-! # The operations of a party at fixed oracles -/
noncomputable section
namespace Glaze.Game.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image
variable {Γ : Setting} (g : Fixed Γ) (k : Public) (i : Party Γ.ρ) (pair : Party Γ.ρ → B32) (sent : Party Γ.ρ → Option Four)

/-- The value of an oracle of the pool. -/
abbrev at₂ (z : Ora₂ Γ) : z.Ans := g (.inr (.inr z))
@[simp] theorem via_ora₂ (z : Ora₂ Γ) : Prog.via (α := no_index z.Ans) (fixing g) (ora₂ z) = pure (at₂ g z) := via_call ..
@[simp] theorem via_ask₂ (x : Ask₂ Γ) : Prog.via (α := no_index x.Ans) (fixing g) (ask₂ x) = call x := via_call ..
theorem via_members {α : Type} (S : Finset (Party Γ.ρ)) (d : α) (f : Party Γ.ρ → Calls₂ Γ α) :
    (forMembers S d f).via (fixing g) = forMembers S d fun l => (f l).via (fixing g) := by
  simp only [forMembers, via_each, via_ite, via_pure]
theorem members_pure {Q α : Type} {R : Q → Type} (S : Finset (Party Γ.ρ)) (d : α) (f : Party Γ.ρ → α) :
    forMembers S d (fun l => (pure (f l) : Prog Q R α)) = pure fun l => if l ∈ S then f l else d := by
  rw [forMembers, ← each_pure]; congr 1; funext l; split <;> rfl
theorem serve_each_pure {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {n : ℕ}
    {f : Fin n → Prog Q R α} {v : Fin n → α} {s : σ} (e : ∀ j, (f j).serve h s = pure (v j, s)) : (each n f).serve h s = pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun v => (pure (v, s) : Prog Q' R' _)) (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each_succ, serve_seq, e, pure_bind, ih fun j => e j.succ, serve_pure]
    exact congrArg (fun v => (pure (v, s) : Prog Q' R' _)) (Fin.cons_self_tail v)

def adaptAt (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) (s : Rounds Γ) : Asks Γ (Two (Hashes Γ) Ask.Ans x × Rounds Γ) :=
  (adapt i pair sent x s).via (fixing g)
variable (s : Rounds Γ) (id : B32)
theorem adapt_hash (x) : adaptAt g i pair sent (.inl (.inl x)) s = pure (g (.inl x), s) := rfl
theorem adapt_ora (z) : adaptAt g i pair sent (.inl (.inr z)) s = pure (g (.inr (.inl z)), s) := rfl
theorem adapt_tag : adaptAt g i pair sent (.inr (.tag id)) s = pure ((s id).bind fun p => if p.step = 7 then some p.seed else none, s) := by
  simp only [adaptAt, adapt, Ask.pool]; cases s id <;> rfl
theorem adapt_twist (n) : adaptAt g i pair sent (.inr (.twist id n)) s =
    pure ((s id).map fun p _ => at₂ g (.tossOut p.seed i n), s) := by
  simp only [adaptAt, adapt, Ask.pool]; cases s id <;> rfl
theorem adapt_share (n) : adaptAt g i pair sent (.inr (.share id n)) s = pure ((s id).map fun p => (p.coins n).1, s) := by
  simp only [adaptAt, adapt, Ask.pool]; cases s id <;> rfl
/-- The statement on member `l` in the view of the round `p`. -/
def claimAt (p : Round Γ) (l : Party Γ.ρ) (n : ℕ) (ct : Dig) (c : Chal) (o : Score) (ℓ : Four) : FullClaim Γ :=
  ⟨n, ct, c, at₂ g (.tossOut p.seed l n), p.lam, o, ℓ⟩
theorem adapt_prove (n ct c o r) : adaptAt g i pair sent (.inr (.prove id n ct c o r)) s = (s id).elim (pure (false, s)) fun p =>
    (·, s) <$> call (Ask₂.prove (id, i, p.own.1) (claimAt g p i n ct c o ((p.coins n).link p.lam)) r) := by
  simp only [adaptAt, adapt, Ask.pool]; cases s id <;> rfl
theorem adapt_check (n l ct c o) : adaptAt g i pair sent (.inr (.check id (n, l, ct, c, o))) s = (·, s) <$> (s id).elim (pure false) fun p =>
    (sent l).elim (pure false) fun ℓ => call (Ask₂.verify (id, l, (p.lines l).1) (claimAt g p l n ct c o ℓ)) := by
  simp only [adaptAt, adapt, Ask.pool]; cases s id; · rfl
  dsimp only; cases sent l <;> rfl
/-- The round after the coins are taken. -/
def opened (S : Finset (Party Γ.ρ)) (B : ℕ) (u : ℕ → Coin) : Round Γ :=
  { set := S, size := B * Γ.ρ.K, coins n := if n < B * Γ.ρ.K then
      u n + signed S i fun l => if l ∈ S.erase i then at₂ g (.pads (pair l) id (min i l) (max i l) n) else 0 else 0 }
theorem adapt_join (S B) : adaptAt g i pair sent (.inr (.join id S B)) s =
    (fun u : Option (ℕ → Coin) => u.elim (false, s) fun u => (true, update s id (some (opened g i pair id S B u)))) <$> call (Ask₂.take id S B) := by
  simp only [adaptAt, adapt, via_bind, via_ask₂, ← bind_pure_comp]
  congr 1; funext u; cases u; · rfl
  simp only [via_bind, via_each, via_members, via_ora₂, members_pure, each_pure, pure_bind, via_pure, Option.elim_some, opened, dite_eq_ite]
/-- The round after the commitment. -/
def entered (p : Round Γ) (root : Dig) (x : B32 × B32) : Round Γ :=
  { p with step := 1, own := (root, at₂ g (.tossCommit id i x.1), at₂ g (.checkCommit id i x.2)), secret := x.1, checkSecret := x.2 }
theorem adapt_enter (e p) (h : s id = some p) : adaptAt g i pair sent (.inr (.enter id e)) s = (do
    let root ← call (Ask₂.commit id fun n => (e n).map (·, (p.coins n).1, (p.coins n).2.1))
    let a ← sample (Common.unif B32); let b ← sample (Common.unif B32)
    pure ((), update s id (some (entered g i id p root (a, b))))) := by
  simp only [adaptAt, adapt, Ask.pool, h]; rfl

def opAt (x : Op Γ) (u : Vault Γ × Rounds Γ) : Asks Γ (x.Ans × Vault Γ × Rounds Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (operate k i x u.1).serve (adaptAt g i pair sent) u.2
variable (u : Vault Γ × Rounds Γ)
theorem op_hash (x) : opAt g k i pair sent (.hash x) u = pure (g (.inl x), u) := rfl
theorem op_ora (z) : opAt g k i pair sent (.ora z) u = pure (g (.inr (.inl z)), u) := rfl
theorem op_tag : opAt g k i pair sent (.tag id) u = pure ((u.2 id).bind fun p => if p.step = 7 then some p.seed else none, u) := by
  simp only [opAt, operate, ask, serve_map, serve_call, adapt_tag, map_pure]
theorem op_open (b v) : opAt g k i pair sent (.open id b v) u = pure (u.1.seed (id, b), u) := rfl
theorem op_commit (S b) : Quiet (·.2.2 = u.2) (opAt g k i pair sent (.commit id S b) u) := by
  refine Quiet.map (P := (·.2 = u.2)) ?_ fun _ h => h
  simp only [operate, serve_seq, serve_sample, bind_map_left, ora, serve_call, adapt_ora, pure_bind, serve_pure]
  refine Quiet.draw fun sd _ => (Quiet.serve_each (A := fun _ _ => True) (I := (· = u.2)) (fun n s e => ?_) rfl).bind fun r h => Quiet.pure h.2
  simp only [serve_seq, ask, serve_call, adapt_twist, pure_bind]
  split
  · simp only [serve_seq, serve_sample, bind_map_left, serve_call, adapt_ora, pure_bind, serve_pure]
    exact Quiet.draw fun _ _ => ⟨trivial, e⟩
  · exact ⟨trivial, e⟩
theorem op_score (S n c) : Quiet (·.2 = u) (opAt g k i pair sent (.score id S n c) u) := by
  simp only [opAt, operate, serve_seq, ask, serve_call, adapt_share, pure_bind]
  split
  · exact fun _ _ => rfl
  · exact rfl
/-- The radius that the party drew. -/
def radius (v : Vault Γ) (id : B32) (n : ℕ) : ℤ := (v.drawn (id, n)).elim 0 (·.1.1)
theorem op_prove (n ct c o) : opAt g k i pair sent (.prove id n ct c o) u = (u.2 id).elim (pure (false, u)) fun p =>
    (·, u) <$> call (Ask₂.prove (id, i, p.own.1) (claimAt g p i n ct c o ((p.coins n).link p.lam)) (radius u.1 id n)) := by
  simp only [opAt, operate, ask, serve_map, serve_call, adapt_prove]; cases u.2 id <;> rfl
theorem op_check (n l ct c o) : opAt g k i pair sent (.check id (n, l, ct, c, o)) u = (·, u) <$> (u.2 id).elim (pure false) fun p =>
    (sent l).elim (pure false) fun ℓ => call (Ask₂.verify (id, l, (p.lines l).1) (claimAt g p l n ct c o ℓ)) := by
  simp only [opAt, operate, ask, serve_map, serve_call, adapt_check, Functor.map_map]
theorem op_respond (S n ct c os) : ∃ z, ∀ sent, opAt g k i pair sent (.respond id S n ct c os) u = pure (z, u) := by
  have e (sent) : (forMembers (S.erase i) 0 fun l => ora (.mask (u.1.pair l) ct n)).serve (adaptAt g i pair sent) u.2 =
      pure (fun l => if l ∈ S.erase i then g (.inr (.inl (.mask (u.1.pair l) ct n))) else 0, u.2) :=
    serve_each_pure fun l => by split <;> rfl
  simp only [opAt, operate, masks, serve_seq, e, pure_bind, serve_pure]
  exact ⟨_, fun _ => rfl⟩
/-- The draws before the toss. -/
def entries (v : Vault Γ) (S : Finset (Party Γ.ρ)) (B : ℕ) := each (B * Γ.ρ.K) fun _ => listed (Γ.Δ.shape (Γ.Δ.rest v.key S i))
abbrev Draws (Γ : Setting) (B : ℕ) := Fin (B * Γ.ρ.K) → Entry × MeasureTheory.Measure (Vec 257)
def Draws.at {B : ℕ} (d : Draws Γ B) (n : ℕ) := if h : n < B * Γ.ρ.K then some (d ⟨n, h⟩) else none
def Draws.leaves {B : ℕ} (d : Draws Γ B) (p : Round Γ) (n : ℕ) : Option Leaf := ((d.at n).map (·.1)).map (·, (p.coins n).1, (p.coins n).2.1)
theorem op_join (S B) : opAt g k i pair sent (.join id S B) u = call (Ask₂.take id S B) >>= fun c : Option (ℕ → Coin) =>
    c.elim (pure (false, u)) fun c => let p := opened g i pair id S B c; (do
      let d : Draws Γ B ← sample (entries i u.1 S B)
      if ∀ n, ∀ e ∈ d.at n, e.1.Fits then do
        let root ← call (Ask₂.commit id (d.leaves p)); let a ← sample (Common.unif B32); let b ← sample (Common.unif B32)
        pure (true, { u.1 with listed := fun x => if x.1 = id then d.at x.2 else u.1.listed x },
          update u.2 id (some (entered g i id p root (a, b))))
      else pure (false, u.1, update u.2 id (some p))) := by
  simp only [opAt, operate, ask, serve_seq, serve_call, adapt_join, bind_map_left, _root_.map_bind]
  congr 1; funext c; cases c; · rfl
  simp only [Option.elim_some, if_true, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
  congr 1; funext d
  by_cases h : ∀ n, ∀ e ∈ Draws.at d n, e.1.Fits
  · refine Eq.trans (congrArg (fun p => _ <$> Prog.serve _ p _) (if_pos h)) (Eq.trans ?_ (if_pos h).symm)
    simp only [serve_seq, serve_call, adapt_enter _ _ _ _ _ _ _ _ (update_self ..), bind_assoc, pure_bind, serve_pure, _root_.map_bind, map_pure,
      update_idem]
    rfl
  · exact Eq.trans (congrArg (fun p => _ <$> Prog.serve _ p _) (if_neg h)) (Eq.trans rfl (if_neg h).symm)

/-! ## Steps -/
variable (run : ℕ)
def innerAt (x : Command (types Γ) ⊕ In Γ) (s : State₂ Γ) : Asks Γ (Said Γ × State₂ Γ) :=
  (fun r => (r.1.1, (s.1.1, r.1.2, r.2.1), r.2.2)) <$>
    (control s.1.1 i run x s.1.2.1).serve (opAt g s.1.1 i s.1.2.2.pair sent) (s.1.2.2, s.2)
theorem via_inner (x s) : (inner i run sent x s).via (fixing g) = innerAt g i sent run x s := by
  simp only [inner, via_map, via_serve, serve_map, serve_serve_pair, Functor.map_map]; rfl
def poolAt (x : In₂ Γ) (s : State₂ Γ) : Asks Γ (Said₂ Γ × State₂ Γ) := (s.2 id).elim (pure (.inner .refused, s)) fun p =>
  (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$>
    (p.next (take 64 (g (.inl s.1.1.pk.encode))) s.1.2.2.pair i x).via (fixing g)
def plainAt (x : Command (types Γ) ⊕ In Γ) (s : State₂ Γ) : Asks Γ (Said₂ Γ × State₂ Γ) :=
  (fun r => (.inner r.1, r.2)) <$> innerAt g i (fun _ => none) run x s
theorem step_eq (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) : stepAt g i run x s = match x with
    | .inl t => plainAt g i run (.inl t) s
    | .inr (.pool1 id S B) => (fun r => (if r.1 = .done then .line ((r.2.2 id).elim 0 (·.own)) else .inner .refused, r.2)) <$>
        innerAt g i (fun _ => none) run (.inr (.join id S B)) s
    | .inr (.pool2 id x) => poolAt g i id (.pool2 id x) s | .inr (.pool3 id x) => poolAt g i id (.pool3 id x) s
    | .inr (.pool4 id x) => poolAt g i id (.pool4 id x) s | .inr (.pool5 id x) => poolAt g i id (.pool5 id x) s
    | .inr (.pool6 id x) => poolAt g i id (.pool6 id x) s
    | .inr (.pool7 id x) => poolAt g i id (.pool7 id x) s >>= fun r => plainAt g i run (.inr (.ready id)) r.2
    | .inr (.commit id b) => plainAt g i run (.inr (.commit id b)) s
    | .inr (.reveal id b cms sums) => plainAt g i run (.inr (.reveal id b cms sums)) s
    | .inr (.score id b seeds) => plainAt g i run (.inr (.score id b seeds)) s
    | .inr (.prove id b n os) => (fun r => (if r.1 = .refused then .inner .refused else
        .proved r.1 ((s.2 id).elim 0 fun p => (p.coins (number b n)).link p.lam), r.2)) <$>
        innerAt g i (fun _ => none) run (.inr (.prove id b n os)) s
    | .inr (.answer id b replies) => (fun r => (.inner r.1, r.2)) <$> innerAt g i (received i s id b replies) run (.inr (.answer id b)) s := by
  have pool (id x) : Prog.via (fixing g) ((s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x) = poolAt g i id x s := by
    unfold poolAt; cases s.2 id; · rfl
    simp only [Option.elim_some, via_bind, via_map, via_call, fixing, map_pure, pure_bind]
  rcases x with t | x
  · simp only [stepAt, step₂, outer, via_map, via_call, via_inner, plainAt]
  · cases x <;> simp only [stepAt, step₂, outer, via_map, via_bind, via_call, via_inner, plainAt, via_via, via_self, ← pool]

end Glaze.Game.Argument.Host
