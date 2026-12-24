import Refine.MoulinUnaided.Statement.Boxes
/-! # Identities, committees, tasks and stored shares of the code -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical

/-- An ML-KEM seed. -/
def Seeds (v : alloc.vec.Vec U8) (kem : Bytes) : Prop := bytes v.val = kem ∧ kem.length = 64
def IdentityIs (i : committee.Identity) (d : Identity) : Prop :=
  Seeds i.kem d.kem ∧ bytes i.coins.val = d.hk ∧ bytes i.public.val = d.pub
def ComIs (c : committee.Committee) (C : Com) : Prop := bytes (alloc.vec.Vec.val c) = C.bytes ∧ C.Valid
def GroupIs (g : share.GroupKey) (G : Group) : Prop := bytes g.committee.val = G.committee ∧ bytes g.name.val = G.title ∧
  bytes g.crs_seed.val = G.seed ∧ KeyIs g.key G.pk ∧ Below q g.key.t.val G.t
def jobOf (t : task.Task) : Job :=
  ⟨match t.kind with | .KeyGen => 1 | .Batch => 2 | .Reshare => 3, t.attempts.val, bytes t.committee.val, nats t.signers.val,
    (t.name.map (bytes ·.val)).getD [], (t.resharing.map (·.val.map (bytes ·.val))).getD []⟩
variable [X : Ext]
def ShareIs (s : share.Share) (S : Share) : Prop := GroupIs s.public S.group ∧ ComIs s.committee S.com ∧ s.index.val = S.index ∧
  Below P s.mod_p.val (authValues S.sh) ∧ Below q s.mod_q.val S.sq ∧ bytes s.keys.val = S.keys ∧ S.Formed calls
/-- The reference string c has entries for the ciphertexts of L, and for each signer in S under the seed. -/
def Stocks (c : crs.Crs) (L : layout.Layout) (seed : Option Bytes) (S : List ℕ) : Prop := L.ciphertexts.val ≤ c.a.val.length ∧
  ∀ i ∈ S, ∃ k ∈ c.keys.val, k.seed.map (bytes ·.val) = seed ∧ k.number.val = i
def Serves (c : crs.Crs) (L : layout.Layout) (seed : Option Bytes) (j : Job) : Prop := Stocks c L seed j.signers

/-- Identities from a seed, and committees and tasks from any bytes. -/
def Names : Prop :=
  (∀ K seed, Encapsulates K → committee.Identity.new seed ⦃ i => IdentityIs i (.new calls K (bytes seed.val)) ⦄) ∧
  (∀ y : Slice U8, committee.Committee.read y ⦃ o =>
    o.map (bytes <| alloc.vec.Vec.val ·) = if (Com.mk (bytes y.val)).Valid then some (bytes y.val) else none ⦄) ∧
  (∀ t s (keys : Slice _) label order, (owned keys.val).flatten.length < 2 ^ 32 → committee.Committee.new t s keys label order ⦃ o =>
    let y := le 1 t.val ++ le 1 keys.val.length ++ le 1 s.val ++ (owned keys.val).flatten ++ bytes label.val ++ le 8 order.val
    o.map (bytes <| alloc.vec.Vec.val ·) = if keys.val.length ≤ 128 ∧ (∀ k ∈ keys.val, k.val.length = 1568) ∧ (Com.mk y).Valid
      then some y else none ⦄) ∧
  ∀ y : Slice U8, task.Task.read labels.NAME y ⦃ o => o.map jobOf = (Job.admit (bytes y.val)).toOption ⦄
/-- The stored forms of a key and of a share, written and read back from any bytes, where SHAKE128 expands ρ as expand. -/
def Stores' : Prop := ∀ expand : Rho → Mat, (∀ rho, Expands rho (expand rho)) →
  (∀ g G, GroupIs g G → share.GroupKey.write g ⦃ y => bytes y.val = G.write calls ⦄ ∧
    share.GroupKey.public_key g ⦃ y => bytes y.val = G.pk.encode ⦄ ∧
    ∀ o : U64, share.GroupKey.key_file g o ⦃ y => bytes y.val = G.keyFile calls (le 8 o.val) ⦄) ∧
  (∀ y : Slice U8, share.GroupKey.read y ⦃ o => match o with
    | some g => ∃ G, GroupIs g G ∧ G.A = expand G.rho ∧ G.write calls = bytes y.val
    | none => ∀ G : Group, G.Formed → G.A = expand G.rho → G.write calls ≠ bytes y.val ⦄) ∧
  (∀ s S, ShareIs s S → share.Share.write s ⦃ y => bytes y.val = S.write calls ⦄) ∧
  ∀ c C (y : Slice U8), ComIs c C → share.Share.read c y ⦃ o => match o with
    | some s => ∃ S, ShareIs s S ∧ S.com = C ∧ S.group.A = expand S.group.rho ∧ S.write calls = bytes y.val
    | none => ∀ S : Share, S.Formed calls → S.com = C → S.group.A = expand S.group.rho → S.write calls ≠ bytes y.val ⦄
end Refine.MoulinUnaided.Wire
