import Refine.FrazilLarge.Proof.Keys
import Refine.FrazilLarge.Proof.Keys.Seen
import Refine.FrazilLarge.Proof.Facts
/-! The claims on groups and shares as steps, in the namespace Calls. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share Vectors)
open large_engine.base (Ring Planes)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (ml65 real expandA)
open Refine.Mldsa (AllRed used)
namespace Calls
@[step] theorem Group.profile_spec (g : Group) : Group.impl.profile g ⦃ r => r = g.profile ⦄ := by simp [Group.impl.profile]
@[step] theorem Group.kid_spec (g : Group) : Group.impl.kid g ⦃ r => r = g.kid ⦄ := by simp [Group.impl.kid]
@[step] theorem Group.tr_spec (g : Group) : Group.impl.tr g ⦃ r => r = g.tr ⦄ := by simp [Group.impl.tr]
@[step] theorem Group.parts_spec (g : Group) : Group.parts g ⦃ a b => a = g.setup ∧ b = g.a ⦄ := by simp [Group.parts]
@[step] theorem Group.pk_spec (g : Group) : Group.impl.pk g ⦃ r => r.val = g.pk.val ⦄ := by simp [Group.impl.pk]
@[step] theorem Share.group_spec (sh : Share) : Share.impl.group sh ⦃ r => r = sh.group ⦄ := by simp [Share.impl.group]
@[step] theorem Share.parts_spec (sh : Share) : Share.parts sh ⦃ a b c => a = sh.me ∧ b = sh.own ∧ c = sh.vectors ⦄ := by simp [Share.parts]
variable [W : Fact Words64]
@[step] theorem Group.new_spec (p : Profile) (names : Array Digest 2#usize) (ρ : Array U8 32#usize) (t) (h : Listed p) (ht : AllRed t.val 6) :
    Group.new p names ρ t ⦃ r => match r with
    | some g => FitGroup g ∧ g.profile = p ∧ [g.setup, g.kid] = names.val ∧ rho g = bytes ρ.val ∧ g.t = t
    | none => expandA ml65 real used (bytes ρ.val) = none ⦄ := (groups_holds W.out).1 p names ρ t h ht
theorem Group.clone_eq (g : Group) : key.Group.Insts.CoreCloneClone.clone g = .ok g := ((groups_holds W.out).2.1 g).2.2.2.2.2.1
@[step] theorem Group.clone_spec (g : Group) : key.Group.Insts.CoreCloneClone.clone g ⦃ r => r = g ⦄ := by rw [Group.clone_eq]; simp
@[step] theorem Group.encode_spec (g : Group) (h : FitGroup g) : Group.encode g ⦃ r => bytes r.val = groupBytes g ∧ r.val.length = 4581 ⦄ :=
  ((groups_holds W.out).2.1 g).2.2.2.2.2.2 h
theorem groupBytes_inj {g g' : Group} (h : FitGroup g) (h' : FitGroup g') (e : groupBytes g = groupBytes g') : g = g' :=
  (groups_holds W.out).2.2.1 g g' h h' e
@[step] theorem Group.decode_spec (b : Slice U8) : Group.decode b ⦃ r => match r with
    | .Ok g => FitGroup g ∧ groupBytes g = bytes b.val
    | .Err e => (¬ ∃ g, FitGroup g ∧ groupBytes g = bytes b.val) ∧
        e = if b.val.length = 4581 ∧ ¬ ∃ p, Listed p ∧ profileBytes p = (bytes b.val).take 5 then .Order else .Malformed ⦄ :=
  (groups_holds W.out).2.2.2 b
@[step] theorem Vectors.put_spec (v : Vectors) (out : alloc.vec.Vec U8) (p : Profile) (h : FitVectors p v) (ho : out.val.length < 2 ^ 50) :
    Vectors.put v out ⦃ r => bytes r.val = bytes out.val ++ vectorBytes v ⦄ := (shares_holds W.out).2.1 p v out h ho
@[step] theorem Vectors.take_spec (p : Profile) (b : Slice U8) : Vectors.take p b ⦃ r => match r with
    | .Ok v => FitVectors p v ∧ vectorBytes v = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ v, FitVectors p v ∧ vectorBytes v = bytes b.val ⦄ := (shares_holds W.out).2.2.1 p b
theorem vectorBytes_inj {p : Profile} {v v' : Vectors} (h : FitVectors p v) (h' : FitVectors p v') (e : vectorBytes v = vectorBytes v') : v = v' :=
  (shares_holds W.out).2.2.2.1 p v v' h h' e
@[step] theorem Profile.fits_spec (p : Profile) (k : Keys) : Profile.fits p k ⦃ r => (r = true ↔ Serves k p) ⦄ := (shares_holds W.out).2.2.2.2.1 p k
@[step] theorem Share.new_spec (g : Group) (k : Keys) (v : Vectors) (fresh : Array U8 32#usize) (h : FitGroup g) (hk : LargeEngine.Fit k)
    (hv : FitVectors g.profile v) : Share.new g k v fresh ⦃ IsNew g k v (bytes fresh.val) ⦄ := (shares_holds W.out).2.2.2.2.2.1 g k v fresh h hk hv
@[step] theorem Share.encode_spec (sh : Share) (h : FitShare sh) : Share.encode sh ⦃ r => bytes r.val.val = storedShare sh ⦄ :=
  ((shares_holds W.out).2.2.2.2.2.2.2.1 sh h).1
@[step] theorem Share.stored_bytes_spec (sh : Share) (h : FitShare sh) : Share.stored_bytes sh ⦃ r => r.val = (storedShare sh).length ⦄ :=
  ((shares_holds W.out).2.2.2.2.2.2.2.1 sh h).2.1
@[step] theorem Share.fits_spec (sh : Share) (k : Keys) (h : FitShare sh) (hk : LargeEngine.Fit k) :
    Share.fits sh k ⦃ r => (r = true ↔ MadeOn sh k) ⦄ := ((shares_holds W.out).2.2.2.2.2.2.2.1 sh h).2.2 k hk
theorem storedShare_inj {sh sh' : Share} (h : FitShare sh) (h' : FitShare sh') (e : storedShare sh = storedShare sh') : sh = sh' :=
  (shares_holds W.out).2.2.2.2.2.2.2.2.1 sh sh' h h' e
@[step] theorem Share.decode_spec (b : Slice U8) : Share.decode b ⦃ r => match r with
    | .Ok sh => FitShare sh ∧ storedShare sh = bytes b.val
    | .Err e => (¬ ∃ sh, FitShare sh ∧ storedShare sh = bytes b.val) ∧
        e = if 4678 ≤ b.val.length ∧ ¬ ∃ p, Listed p ∧ profileBytes p = (bytes b.val).take 5 then .Order else .Malformed ⦄ :=
  (shares_holds W.out).2.2.2.2.2.2.2.2.2 b
end Calls

end Refine.FrazilLarge
