import Refine.AllLive.Proof.Steer
import Refine.AllLive.Proof.Pack
import Refine.AllLive.Proof.Wipe
import Refine.Gauss.Proof.Shape
/-! # The relations between the states of the code and those of the model -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)
variable (φ : Fns) (O : Oracles) {r : Row}

structure IsGroup (g : group.Group) (rec : Record r) : Prop where
  row : IsRow g.row r
  fits : Fits rec.toHead
  gid : dig g.gid = gidOf φ O rec
  pk : bytes g.pk.val = pkBytes rec
  set : g.key.set = .MlDsa65
  key : IsPublicOn g.key (pkBytes rec) (hat (O.mat rec.rho)) (take 64 (O.fips (pkBytes rec)))
  mat : IsMat g.key.a (O.mat rec.rho)
  digests : bytes g.digests.val = each rec.digests
  steer : Steer.IsTable g.steer (O.mat rec.rho) (tOf rec)
  nonce : Refine.Gauss.IsShape g.nonce (32 * r.V, 1) (r.V, 1) 5 6
  pad : Refine.Gauss.IsShape g.pad (2 ^ 31, 1) (1, 1) 5 6
structure IsSigner (x : party.Signer) (a : Signer r) : Prop where
  group : ∃ rec : Record r, IsGroup φ O x.g rec ∧ a.g = ⟨gidOf φ O rec, pkOf O rec, tOf rec⟩
  i : x.i.val = a.i.val + 1
  piece : IsPair x.piece a.x
  passes : r.Passes a.x
  keys : bytes x.keys.val = each a.keys
def Owns (o : party.Owner) (a : Signer r) : Prop := dig o.gid = a.g.gid ∧ o.i.val = a.i.val + 1
/-- One nonce for each attempt, within the range of the sampler. -/
def Nonces (v : List piece.Pair) (y : Fin r.K → Pair) : Prop := v.length = r.K ∧ ∀ k : Fin r.K,
  (∃ p, v[k.val]? = some p ∧ IsPair p (y k)) ∧ (∀ j, |(y k).1 j| ≤ 2 ^ 21) ∧ ∀ j, |(y k).2 j| ≤ 2 ^ 21
structure IsCommitted (c : party.Committed) (a : Signer r) (m : Committed r) : Prop where
  owner : Owns c.owner a
  token : dig c.token = m.tk
  nonces : Nonces c.nonces.val m.y
  seed : seed c.seed = m.sd
  digest : dig c.digest = m.cm
structure IsRevealed (v : party.Revealed) (a : Signer r) (z : Committed r × Session r) : Prop where
  c : IsCommitted v.c a z.1
  mu : bytes v.mu.val = z.2.mu
  session : dig v.session = z.2.ssid
  digests : bytes v.digests.val = each z.2.cms
  sum : bytes v.sum.val = wrapsBytes r z.2.sum
/-- What a party reads of a pick after Flag. -/
def Keeps (x : steer.Pick) (p : AllLive.Pick) : Prop := Red x.c ∧ chal x.c = p.c ∧ ∀ k, |p.c k| ≤ 1
structure IsFlagged (v : party.Flagged) (a : Signer r) (f : Flagged r) : Prop where
  owner : Owns v.owner a
  label : dig v.label = f.lb
  nonces : Nonces v.nonces.val f.y
  picks : v.picks.length = r.K ∧ ∀ k : Fin r.K, ∃ o, v.picks.val[k.val]? = some o ∧ Option.Rel Keeps o (f.picks k)
  bits : IsBits v.bits.val f.bits
  picked : ∀ k, f.bits k → (f.picks k).isSome
def links (r : Row) : Links r := ⟨IsGroup φ O, IsSigner φ O, IsCommitted, IsRevealed, IsFlagged⟩
structure IsDesk (r : Row) (s : coordinator.Session) (rec : Record r) (d : Desk r) : Prop where
  gid : dig s.gid = d.gid ∧ d.gid = gidOf φ O rec
  stage : s.stage.val = d.stage
  digests : bytes s.digests.val = each d.cms
  sum : bytes s.sum.val = wrapsBytes r d.sum
  mu : bytes s.mu.val = d.mu
  seeds : 3 ≤ d.stage → bytes s.seeds.val = seedsBytes d.sds
  picks : List.Forall₂ (fun x k => ∃ p, pickOf φ O rec d k = some p ∧ IsPick x p) s.picks.val d.asked
  early : d.stage ≤ 3 → d.asked = [] ∧ d.passed = 0
  few : d.asked.length ≤ 2
  passed : s.passed.val = d.passed

theorem run_groupOf (rec : Record r) :
    run (κ := φ) O (AllLive.groupOf rec) = ⟨gidOf φ O rec, pkOf O rec, tOf rec⟩ := rfl
end AllLive.Tie
