import Refine.FrazilLarge.Proof.Profile
import Refine.FrazilLarge.Proof.Profile.Seats
import Refine.FrazilLarge.Proof.Profile.Consts
/-! The facts on profiles, and the claims on profiles and orders as steps, in the namespace Calls. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open large_engine.points (Terms)
open seed_engine (Abort)
open Common (Bytes)
namespace Calls
variable [W : Fact Words64]
@[step] theorem Profile.row_spec (t n f : Usize) : Profile.row t n f ⦃ r => match r with
    | some p => Listed p ∧ p.t = t ∧ p.terms.n = n ∧ p.terms.f = f ∧ [p.chain, p.groups, p.absent, p.few] = [false, false, false, false]
    | none => ∀ x ∈ table n.val f.val, x.1 ≠ t.val ⦄ := ((rows_holds W.out).1 t n f).1
@[step] theorem Profile.few_spec (t n f : Usize) (h : f.val < 2 ^ 62) : Profile.impl.few t n f ⦃ r => match r with
    | some p => Listed p ∧ p.t = t ∧ p.terms.n = n ∧ p.terms.f = f ∧ [p.chain, p.groups, p.absent, p.few] = [false, false, true, true]
    | none => table n.val f.val = none ∨ t.val ≤ f.val ∨ n.val < t.val ⦄ := ((rows_holds W.out).1 t n f).2 h
@[step] theorem Profile.valid_spec (p : Profile) (h : p.terms.f.val < 2 ^ 62) : Profile.valid p ⦃ r => (r = true ↔ Listed p) ⦄ :=
  ((rows_holds W.out).2.1 p).2.2.2.1 h
@[step] theorem Profile.encode_spec (p : Profile) : Profile.encode p ⦃ r => bytes r.val = profileBytes p ⦄ := ((rows_holds W.out).2.1 p).2.2.2.2
@[step] theorem Profile.decode_spec (b : Slice U8) : Profile.decode b ⦃ r => match r with
    | some p => Listed p ∧ profileBytes p = bytes b.val
    | none => ¬ ∃ p, Listed p ∧ profileBytes p = bytes b.val ⦄ := (rows_holds W.out).2.2.1 b
theorem profileBytes_inj {p p' : Profile} (h : Listed p) (h' : Listed p') (e : profileBytes p = profileBytes p') : p = p' :=
  (rows_holds W.out).2.2.2.1 p p' h h' e
@[step] theorem Profile.among_spec (k : Profile) (m : Slice Usize) (slots : Usize) (h : Listed k) :
    Profile.among k m slots ⦃ r => r = among k (nats m.val) slots.val ⦄ := ((parts_holds W.out).1 k h slots).1 m
@[step] theorem Profile.on_spec (k : Profile) (slots : Usize) (h : Listed k) (h1 : 1 ≤ slots.val) (h2 : slots.val ≤ k.terms.slots.val) :
    Profile.on k slots ⦃ r => r = onSlots k slots.val ∧ Part k r ⦄ := ((parts_holds W.out).1 k h slots).2 h1 h2
@[step] theorem first_cell_spec (d : U64) : profile.first_cell d ⦃ r => r.val = firstCell d.val ⦄ := (parts_holds W.out).2.1 d
@[step] theorem Profile.take_set_spec (b : Slice U8) (h : b.val.length < 2 ^ 60) :
    Profile.take_set b ⦃ r => nats r.val = setOf (bytes b.val) ⦄ := (sets_holds W.out).1 b h
section
variable (p : Profile)
@[step] theorem Profile.members_spec (h : Seated p) : Profile.members p ⦃ r => nats r.val = membersOf p ⦄ := ((parts_holds W.out).2.2 p h).1
@[step] theorem Profile.rank_spec (j : Usize) (h : Seated p) : Profile.rank p j ⦃ r => r.map (·.val) = rankOf p j.val ⦄ :=
  ((parts_holds W.out).2.2 p h).2.1 j
@[step] theorem Profile.holds_spec (m : Slice Usize) (h : Seated p) :
    Profile.holds p m ⦃ r => (r = true ↔ ∀ j ∈ nats m.val, j ∈ membersOf p) ⦄ := ((parts_holds W.out).2.2 p h).2.2.1 m
@[step] theorem Profile.values_spec (h : Seated p) : Profile.values p ⦃ r => r.val = valuesOf p ⦄ := ((parts_holds W.out).2.2 p h).2.2.2.1
@[step] theorem Profile.turns_spec (h : Seated p) : Profile.turns p ⦃ r => r.val = turnsOf p ⦄ := ((parts_holds W.out).2.2 p h).2.2.2.2.1
@[step] theorem Profile.bundles_spec (h : Seated p) : Profile.bundles p ⦃ r => r.val = bundles p ⦄ := ((parts_holds W.out).2.2 p h).2.2.2.2.2.1
@[step] theorem Profile.piece_spec (a k : Usize) (h : Seated p) (ha : a.val < 2) (hk : k.val < p.terms.n.val) :
    Profile.piece p a k ⦃ x y => x.val = cut p a.val k.val ∧ y.val = cut p a.val (k.val + 1) ⦄ :=
  (((parts_holds W.out).2.2 p h).2.2.2.2.2.2 a ha).1 k hk
@[step] theorem Profile.sends_spec (a first j : Usize) (h : Seated p) (ha : a.val < 2) (hj : j.val < p.terms.n.val) :
    Profile.sends p a first j ⦃ r => (r = true ↔ j.val ∈ panel p a.val first.val) ⦄ :=
  (((parts_holds W.out).2.2 p h).2.2.2.2.2.2 a ha).2 first j hj
@[step] theorem Profile.set_bytes_spec (h : Seated p) : Profile.set_bytes p ⦃ r => r.val = setLength p ⦄ := ((sets_holds W.out).2 p h).1
@[step] theorem Profile.put_set_spec (m : Slice Usize) (h : Seated p) : Profile.put_set p m ⦃ r => bytes r.val = setBytes p (nats m.val) ⦄ :=
  ((sets_holds W.out).2 p h).2.1 m
@[step] theorem Profile.signers_spec (b : Slice U8) (h : Seated p) (hb : b.val.length < 2 ^ 60) :
    Profile.signers p b ⦃ r => r.map (nats ·.val) = signersOf p (bytes b.val) ⦄ := ((sets_holds W.out).2 p h).2.2.1 b hb
theorem setOf_setBytes (h : Seated p) {m : List ℕ} (hm : Rising p.terms.n.val m) : setOf (setBytes p m) = m := ((sets_holds W.out).2 p h).2.2.2 m hm
end
@[step] theorem Order.decode_spec (b : Slice U8) : Order.decode b ⦃ r => Matches (· = ·) r (orderOf (bytes b.val)) ⦄ := (bodies_holds W.out).1 b
@[step] theorem Order.encode_spec (o : Order) : Order.encode o ⦃ r => bytes r.val = orderBytes o ⦄ := ((bodies_holds W.out).2.1 o).1
@[step] theorem Order.fits_spec (o : Order) : Order.fits o ⦃ r => (r = true ↔ Bounded o) ⦄ := ((bodies_holds W.out).2.1 o).2.1
@[step] theorem Order.loads_spec (o : Order) : Order.loads o ⦃ r => (r = true ↔ Loads o) ⦄ := ((bodies_holds W.out).2.1 o).2.2.1
@[step] theorem Order.attempts_spec (o : Order) : Order.attempts o ⦃ r => (r = true ↔ Attempts o) ⦄ := ((bodies_holds W.out).2.1 o).2.2.2.1
@[step] theorem Order.fold_spec (o : Order) (p : Profile) (h : Seated p) : Order.fold o p ⦃ r => r.val = foldOf p o ⦄ :=
  (((bodies_holds W.out).2.1 o).2.2.2.2 p h).1
@[step] theorem Order.sets_spec (o : Order) (p : Profile) (h : Seated p) : Order.sets o p ⦃ r => r.val = setsOf p o ⦄ :=
  (((bodies_holds W.out).2.1 o).2.2.2.2 p h).2
@[step] theorem Seat.read_spec (k : Profile) (b : Slice U8) (h : Listed k) :
    Seat.read k b ⦃ r => Matches (· = ·) r (seatOf k (bytes b.val)) ⦄ := ((bodies_holds W.out).2.2 k h).1 b
theorem seatOf_ok {k : Profile} (h : Listed k) {b : Bytes} {x : Order × Seat} (e : seatOf k b = .ok x) :
    Bounded x.1 ∧ Part k x.2.profile ∧ bodyOf k x.1 x.2 = b := ((bodies_holds W.out).2.2 k h).2.1 b x e
@[step] theorem Seat.body_spec (s : Seat) (k : Profile) (o : Order) (h : Listed k) (hs : Part k s.profile) :
    Seat.body s k o ⦃ r => bytes r.val = bodyOf k o s ⦄ := ((bodies_holds W.out).2.2 k h).2.2 o s hs
end Calls

end Refine.FrazilLarge
