import Refine.RimeEarned.Statement.Kept
import Refine.RimeEarned.Proof.Params
/-! # How processes and the states of a session are read -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
/-- A held key, with the credits by the places of the accounts and the rests that form gives. -/
structure IsHeld (accounts : List Bytes) (credit : Bytes → ℕ) (y : process.Held) (k : Held) : Prop where
  (signer : IsSigner y.s k.a) (date : y.date.val = k.date)
  (credits : y.credits.length ≤ accounts.length ∧ (∀ c ∉ accounts, credit c = 0) ∧
    ∀ b (h : b < accounts.length), credit accounts[b] = (nats y.credits.val).getD b 0 ∧ credit accounts[b] ≤ k.a.g.ρ.C)
  (rests : y.sets.length = y.rests.length ∧ y.sets.length ≤ 64 ∧ y.next.val < 64 ∧
    ∀ j (h : j < y.sets.val.length) (h' : j < y.rests.val.length), ∃ f ∈ k.a.form y.sets.val[j].val, IsFormed k.a.g.ρ y.rests.val[j] f ∧
      y.checks.val[j]!.bv = checkOf y.sets.val[j].bv (wordsOf y.s.g.gid y.rests.val[j]))
structure IsProcess (y : process.Process) (p : Process) : Prop where
  (names : bytes y.names.val = p.names) (made : y.made.val = p.made)
  (accounts : y.accounts.val.map (bytes ·.val) = p.accounts ∧ p.accounts.Nodup ∧ p.accounts.length ≤ 2 ^ 30)
  (keys : List.Forall₂ (fun u k => IsHeld p.accounts (p.credit k.a.g.gid) u k) y.keys.val p.keys ∧ (p.keys.map (·.a.g.gid)).Nodup ∧
    p.keys.length ≤ 2 ^ 30)
  (none : ∀ gid, p.key gid = none → ∀ c, p.credit gid c = 0)
def IsName (u : session.Name) (n : Name) : Prop :=
  n.ρ ∈ rows ∧ bytes u.home.val = n.seat ∧ bytes u.gid.val = n.gid ∧ bytes u.account.val = n.account ∧ bytes u.cm.val = n.cm
/-- The word names T parties of the state's row, among them the party of the state's seat. -/
def HasSet (set : U64) (n : Name) (S : ℕ) : Prop := set.val = S ∧ n.ρ.Quorum S ∧ num n.seat 72 2 ∈ n.ρ.members S
structure IsCommitted (u : session.Committed) (d : Committed) : Prop where
  (owner : IsName u.name d.owner) (second : bytes u.second.val = d.cm') (tk : bytes u.tk.val = d.tk) (seeds : bytes u.seeds.val = d.seeds)
  (fine : nats u.fine.val = d.fine ∧ d.fine.length = d.owner.ρ.nR * d.owner.ρ.K ∧ ∀ e ∈ d.fine, e < d.owner.ρ.L'')
  (nonces : u.nonces.length = d.owner.ρ.K ∧ ∀ j (h : j < u.nonces.val.length), IsNonce d.owner.ρ u.nonces.val[j] (d.nonces j))
structure IsOpened (u : session.Opened) (d : Opened) : Prop where
  (drawn : IsCommitted u.d d.toCommitted) (list : Same u.list d.list ∧ d.list.length = 128 * d.owner.ρ.T)
  (sums : nats u.sums.val = d.S ∧ Coarse d.owner.ρ (d.owner.ρ.nP * d.owner.ρ.K) d.S) (vw : bytes u.vw.val = d.vw)
  (set : HasSet u.set d.owner d.set) (mirror : u.set.val + u.mirror.val = 2 ^ 64 - 1) (fd : bytes u.fd.val = d.fd) (formed : IsFormed d.owner.ρ u.formed d.formed)
/-- A kept attempt with its nonce. Once it is live, its sum has its length. -/
structure IsKept (ρ : Row) (live : Prop) (u : session.Kept) (v : nonce.Nonce) (k : Kept) : Prop where
  (o : IsImage ρ u.o.val k.o) (places : IsPlaces ρ u.places k.I)
  (sum : nats u.sum.val = k.S' ∧ (live → k.S'.length = ρ.nR ∧ ∀ e ∈ k.S', e < ρ.L''))
  (y : Holds ρ.l v.y.val k.y ∧ Within (256 * ρ.l) (2 ^ 20) k.y) (n : Holds ρ.k v.n.val k.n ∧ Within ρ.nP (2 ^ 20) k.n)
structure IsRefined (live : Prop) (u : session.Refined) (d : Refined) : Prop where
  (owner : IsName u.d.name d.owner) (tk : bytes u.d.tk.val = d.tk) (seeds : bytes u.d.seeds.val = d.seeds)
  (list : Same u.list d.list ∧ d.list.length = 128 * d.owner.ρ.T)
  (base : nats u.base.val = d.base ∧ Coarse d.owner.ρ (d.owner.ρ.nP * d.owner.ρ.K) d.base)
  (kept : u.kept.length = d.owner.ρ.K ∧ u.d.nonces.length = d.owner.ρ.K ∧ ∀ j (h : j < u.kept.val.length) (h' : j < u.d.nonces.val.length),
    Option.Rel (IsKept d.owner.ρ live · u.d.nonces.val[j] ·) u.kept.val[j] (d.kept j))
  (set : HasSet u.set d.owner d.set) (mirror : u.set.val + u.mirror.val = 2 ^ 64 - 1) (vw : bytes u.vw.val = d.vw) (formed : IsFormed d.owner.ρ u.formed d.formed)
def IsRevealed (u : session.Revealed) (d : Revealed) : Prop := IsRefined True u.r d.toRefined ∧ bytes u.mu.val = d.mu
structure IsReady (ρ : Row) (u : session.Ready) (z : Ready) : Prop where
  (y : Holds ρ.l u.y.val z.y ∧ Within (256 * ρ.l) (2 ^ 20) z.y) (c : IsBall u.c z.c)
  (ctilde : bytes u.ctilde.val = z.ctilde ∧ z.ctilde.length ≤ 64)
structure IsFlagged (u : session.Flagged) (d : Flagged) : Prop where
  (owner : IsName u.name d.owner)
  (ready : u.ready.length = d.owner.ρ.K ∧ ∀ j (h : j < u.ready.val.length), Option.Rel (IsReady d.owner.ρ) u.ready.val[j] (d.ready j))
  (set : HasSet u.set d.owner d.set) (mirror : u.set.val + u.mirror.val = 2 ^ 64 - 1) (vw : bytes u.vw.val = d.vw)
  (answer : Holds d.owner.ρ.l u.answer.val d.Z ∧ Within (256 * d.owner.ρ.l) (2 ^ 24) d.Z) (given : u.given.val = d.given ∧ d.given ≤ 4)
abbrev states : States := ⟨IsFile, IsProcess, IsCommitted, IsOpened, IsRefined False, IsRevealed, IsFlagged⟩
end Refine.RimeEarned
