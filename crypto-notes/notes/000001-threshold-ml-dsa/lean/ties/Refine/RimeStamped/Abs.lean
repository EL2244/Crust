import Refine.RimeStamped.Proof.Shared
/-! # How rows, groups and the public values of a session read as values of the model -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Mldsa87.Encoding
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

/-- The code's row holds the model's row. -/
structure IsRow (r : params.Row) (ρ : Row) : Prop where
  (mem : ρ ∈ served) (suite : r.suite = .Stamped87) (bound : r.bound = false)
  (level : Is87 r.level) (t : r.t.val = ρ.t) (n : r.n.val = ρ.n)
  (piece : nats r.piece.val = match ρ.dist with | .gauss a b => [a, b] | .uniform => [0, 0])
  (attempts : r.attempts.val = ρ.K) (hidden : r.hidden.val = ρ.hidden) (tilt : r.tilt.val = ρ.lam) (off : r.off.val = ρ.off)
  (filter : r.filter.val = ρ.filt) (d : r.d.val = ρ.L)
  (places : ∃ x, r.places.val = [x] ∧ x.v.val = ρ.V ∧ x.ln_m.val = ρ.lnMZ ∧ x.nom.val = ρ.nom ∧ x.nb.val = ρ.nb)
  (estimate : ints r.estimate.val = [0, 0, 0, 0, 0, 0, 0]) (bases : nats r.bases.val = ρ.bases) (wanted : r.wanted = false)
  (wide : nats r.wide.val = [ρ.vx1, ρ.vx2, ρ.vc1, ρ.vc2])
theorem IsRow.form {r : params.Row} (hr : IsRow r ρ) : params.Row.form r = ok .Stamped := by
  unfold params.Row.form; rw [hr.suite]; rfl
theorem IsRow.shaped {r : params.Row} (hr : IsRow r ρ) : params.Suite.shaped r.suite = ok false := by rw [hr.suite]; rfl
/-- The sizes of the rows. -/
theorem sizes : ∀ ρ ∈ served, 2 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 5 ∧ 8 ≤ ρ.K ∧ ρ.K ≤ ρ.m ∧ ρ.K ≤ 33 ∧ 24 ≤ ρ.m ∧ ρ.m ≤ 48 ∧ ρ.hidden < 2 ^ 16 ∧
    (ρ.L = 1 ∨ ρ.L = 2 ∨ ρ.L = 6) ∧ ρ.filt = 2800 ∧ ρ.lam < 2 ^ 17 ∧ (∀ b ∈ ρ.bases, b ∈ [3, 5, 7, 9]) ∧
    ρ.nu = 5 ∧ ρ.wb = 8 ∧ ρ.eb = 12 ∧ ρ.most = 2 ^ 64 := by decide +kernel
variable [rime.Ext] in
@[step] theorem h_frame (nm : String) {row : params.Row} (hr : IsRow row ρ) (tag : Slice U8) (h : bytes tag.val = ascii nm)
    (hl : nm.length ≤ 40) : frame.h row tag ⦃ f => IsFrame f (pre ++ nm) [] ∧ f.input.val.length = 64 ⦄ := by
  have hs : params.Suite.set row.suite = ok 87#u8 := by rw [hr.suite]; rfl
  unfold frame.h
  simp only [hr.form, hs, hr.shaped, Bool.false_eq_true, if_false, bind_tc_ok]
  refine new_frame pre nm _ tag ?_ h (by have : "rime/stamped-87/".length = 16 := rfl; simp only [pre]; omega)
  rw [Array.val_to_slice, pre]; decide

/-- FIPS 204's hash at the streams O. -/
def fipsAt (O : Oracles φ κ) (y : Bytes) : Out := (O.shake256 y).cut 0 256
/-- What the steps of a session read of a group. -/
structure Keyed (O : Oracles φ κ) (y : group.Group) (g : Group (G φ κ)) : Prop where
  row : IsRow y.row ρ
  gid : dig y.gid = g.gid
  matrix : IsMat y.a g.A
  tr : bytes y.tr.val = take 64 (fipsAt O g.pk.encode)
  table : IsTable y.steer g.A g.key
  nonce : ∃ s, y.nonce.val = [s] ∧ Refine.Gauss.IsShape s (32 * ρ.V, 1) (ρ.V, 1) 7 8
  wide : ∃ s s', y.wide.val = [s, s'] ∧ Refine.Gauss.IsShape s (ρ.vx1, 1) (ρ.vx2, 1) 7 8 ∧ Refine.Gauss.IsShape s' (ρ.vc1, 1) (ρ.vc2, 1) 7 8
  trials : ∃ t, y.trials.val = [t] ∧ TrialsAre t ρ.Z
/-- What they read of a signer. -/
structure Ready (O : Oracles φ κ) (x : session.Signer) (g : Group (G φ κ)) (a : Held (G φ κ)) : Prop where
  keyed : Keyed O x.g g
  party : IsParty x.share.i a.i
  root : key x.share.key = a.rootKey
  pair : ∀ (j : Fin ρ.n) (b : U16), IsParty b j → j ≠ a.i → share.Share.pair x.share b ⦃ k => key k = a.pairKeys j ⦄
  scaled : ∀ (S : SignerSet (G φ κ)) (s : U16), IsSet s S.1 → a.i ∈ S.1 →
    share.Share.scaled x.share x.g.row s ⦃ y => IsPair 512 y (shareOf a.E a.i S) ⦄

/-- The code's pick x is the model's pick y on the value V, for the message hash mu. -/
structure IsPick (x : rime.steer.Pick) (C : Cells) (mu : Bytes) (y : Pick) : Prop where
  shift : x.shift.val = C.shift.val
  w1 : x.w1.val.length = 8 ∧ (∀ i : Fin (8 * 256), coef x.w1.val i = (C.w1 i).val) ∧ y.point = mu ++ w1Encode C.w1
  ctilde : bytes x.ctilde.val = y.ctilde ∧ x.ctilde.val.length = 64
  c : pz x.c = y.c ∧ admissible ρ.filt y.c = true
variable (O : Oracles φ κ) (g : Group (G φ κ)) (S : SignerSet (G φ κ)) (c : Stamped.Batch ρ) (y : Asked ρ)
/-- The picks of all attempts. -/
def ArePicks (l : List (Option rime.steer.Pick)) : Prop := l.length = ρ.K ∧ ∀ k : Fin ρ.K,
  Option.Rel (fun x p => IsPick (ρ := ρ) x (cells g.A ρ.hidden (aimAt O g S c y k)) (muAt O g S c y).bytes p) l[k.val]! (pickAt O g S c y k)
/-- The digits of all attempts, by attempt and then by column. -/
def AreDigits (l : List (Array I16 256#usize)) (u : Fin ρ.K → Digits ρ) : Prop := l.length = ρ.K * ρ.m ∧
  ∀ (k : Fin ρ.K) (a : Fin ρ.m) (p : Fin 256), ((l[ρ.m * k.val + a.val]!).val[p.val]!).val = (u k).poly a p
/-- The content of a request. Its digits are read only if it passes. -/
structure IsContent (x : content.Content) : Prop where
  (dg : dig x.dg = digestOf O g S c y) (key : bytes x.key.val = (muAt O g S c y).bytes)
  (stamp : bytes x.stamp.val = (digestOf O g S c y).bytes ++ y.ctr.bytes) (mu : dig x.mu = muAt O g S c y)
  (ssid : dig x.ssid = sessionOf O g S c y) (passes : x.passes = true ↔ Passes O g S c y)
  (digits : Passes O g S c y → AreDigits x.digits.val (digitsAt O g S c y))
end Rime.Mldsa87.StampedTie
