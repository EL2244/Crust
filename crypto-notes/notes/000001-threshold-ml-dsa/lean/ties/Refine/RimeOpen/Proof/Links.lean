import Refine.RimeOpen.Proof.Base
import Refine.Rime.Proof.SessionGroup
/-! # The group, the share and the states of the open form as values of the model -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust rime Rime.Encoding Rime.Open
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n}

theorem line_sizes : ∀ ℓ ∈ lines, 2 ≤ ℓ.t ∧ ℓ.t ≤ ℓ.n ∧ ℓ.n ≤ 5 ∧ 1 ≤ ℓ.K ∧ ℓ.K ≤ 125 ∧ ℓ.hidden < 2 ^ 16 ∧
    (ℓ.places.length = 1 ∨ ℓ.places.length = ℓ.t) ∧ 11 ≤ bits ℓ.t ∧ bits ℓ.t ≤ 13 := by decide +kernel
/-- The sizes of a place that the kernels need. -/
def Sane (P : Place) : Prop := 2 ^ 26 ≤ P.V ∧ P.V ≤ 259000000 ∧ P.lnMZ < 2 ^ 34 ∧ P.Qb < 2 ^ 27 ∧ 0 < P.Phi ∧ P.Phi < 2 ^ 64
theorem places_sane : ∀ ℓ ∈ lines, ∀ P ∈ ℓ.places, Sane P := by unfold Sane; decide +kernel

/-- What the steps of a session read of a group. -/
structure Keyed (O : Oracles φ κ) (y : group.Group) (g : Group (G φ κ)) : Prop where
  row : IsRowOpen y.row ℓ
  gid : dig y.gid = g.gid
  matrix : IsMat y.a g.A
  tr : bytes y.tr.val = first (O.shake256 g.pk.encode) 64
  table : IsTable y.steer g.A g.key
  nonce : List.Forall₂ (fun s (P : Place) => Refine.Gauss.IsShape s (32 * P.V, 1) (P.V, 1) 5 6) y.nonce.val ℓ.places
  blur : ∃ s, y.blur.val = [s] ∧ Refine.Gauss.IsShape s (2 ^ 32 - 16, 1) (2 ^ 28, 1) 5 6
  images : List.Forall₂ (fun v C => IsVq 6 v.val (g.img C)) y.images.val (pieceSets (G φ κ))
  ids : ∀ j : Fin ℓ.n, ∃ (e : alloc.vec.Vec U8) (v : B 2592), y.ids.val[j.val]? = some e ∧ g.vs j = some v ∧
    64 ≤ e.val.length ∧ (bytes e.val).drop 64 = v.bytes
/-- What they read of a signer. -/
structure Ready (O : Oracles φ κ) (x : session.Signer) (g : Group (G φ κ)) (a : Held (G φ κ)) : Prop where
  keyed : Keyed O x.g g
  party : IsParty x.share.i a.i
  root : key x.share.key = a.rootKey
  session : key x.share.session = a.ks
  scaled : ∀ (S : SignerSet (G φ κ)) (s : U16), IsSet s S.1 → a.i ∈ S.1 →
    share.Share.scaled x.share x.g.row s ⦃ y => IsPair 512 y (shareOf a.E a.i S) ⦄

/-- The number m names the place P of the line. -/
def AtPlace (ℓ : Line) (m : Usize) (P : Place) : Prop := ℓ.places[m.val]? = some P
/-- The bytes of a nonce seed's hash, and of a coin seed's. -/
def nsBytes (c : Dig × Key × Dig) : Bytes := c.1.bytes ++ c.2.1.bytes ++ c.2.2.bytes
def csBytes (c : Dig × B 8) : Bytes := c.1.bytes ++ c.2.bytes
/-- The stream of party j's commitment: cm, then the pad of all K + 4 parts. -/
def cmBytes (O : Oracles φ κ) (gid : Dig) (j : Fin ℓ.n) (S : SignerSet (G φ κ)) (sd : Seed) : Bytes :=
  first (O.shake256 (inputOpen (W := φ.world κ) (.cm gid j S sd))) (64 + 192 * bits ℓ.t * (ℓ.K + 4))
/-- The list holds the live indexes. -/
def AreLive (l : List Usize) (K : ℕ) (pick : Key) : Prop := nats l = (left K pick).map (·.val)
/-- The pads hold, for each listed party, 64 bytes and then the live parts of its pad. -/
def AreLivePads (O : Oracles φ κ) (gid : Dig) (S : SignerSet (G φ κ)) (pick : Key) (pads : List (alloc.vec.Vec U8)) (l : List (Fin ℓ.n))
    (sd : Fin ℓ.n → Seed) : Prop := List.Forall₂ (fun (p : alloc.vec.Vec U8) j => ∃ h : Dig,
      bytes p.val = h.bytes ++ wraps fun m : Fin ℓ.K => (hs O (.cm gid j S (sd j))).2 (live ℓ.K pick m)) pads l
/-- The code's picks are the model's picks p on the opened sums W. -/
def ArePicks (g : Group (G φ κ)) (l : List (Option rime.steer.Pick)) (mu : Bytes) (W : Fin ℓ.K → Vec 6 Fq) (p : Fin ℓ.K → Option Pick) : Prop :=
  l.length = ℓ.K ∧ ∀ k : Fin ℓ.K, Option.Rel (fun x y => IsPick x (cells g.A ℓ.hidden (W k)) mu y) l[k.val]! (p k)
/-- The code of a verdict. -/
def verdictCode : Verdict → ℕ | .accept => 1 | .excuse => 2 | .mark => 3
/-- The sums hold those of the listed answers. -/
structure IsSums (s : spread.Sums) (l : List (Challenge × Vec 5 ℤ × Vec 6 ℤ)) : Prop where
  (count : s.count.val = l.length) (sized : s.one.val.length = 5 ∧ s.two.val.length = 6)
  (one : ∀ i : Fin (5 * 256), ((s.one.val[i.val / 256]!).val[i.val % 256]!).val = (l.map fun a => scale (conj a.1) a.2.1 i).sum)
  (two : ∀ i : Fin (6 * 256), ((s.two.val[i.val / 256]!).val[i.val % 256]!).val = (l.map fun a => scale (conj a.1) a.2.2 i).sum)
  (small : ∀ a ∈ l, (∀ i, |scale (conj a.1) a.2.1 i| ≤ 2 ^ 31) ∧ ∀ i, |scale (conj a.1) a.2.2 i| ≤ 2 ^ 31)
end Rime.Tie.OpenTie
