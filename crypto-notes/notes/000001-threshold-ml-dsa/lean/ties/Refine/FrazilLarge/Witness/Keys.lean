import Refine.FrazilLarge.Statement.Met
import Refine.FrazilLarge.Proof.KeyCalls
import Refine.FrazilLarge.Proof.Keygen
import Refine.FrazilLarge.Proof.Dealer
import Refine.LargeEngine.Proof.Keys
import Refine.LargeEngine.Proof.Calls.Planes
import Refine.LargeEngine.Proof.Laws
import Fips204.Witness.Parts
import Fips204.Proof.Sample
/-! # Profiles, keys and shares that meet the premises -/
noncomputable section
namespace Refine.FrazilLarge.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share Vectors)
open frazil_large.items (Order Seat Made Nonces Kits)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.base (Ring Planes)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (ml65 real expandA)
open Refine.Mldsa (used)
set_option maxRecDepth 100000

theorem real_some (W : Words64) : ∃ X : frazil.Ext, Real X :=
  ⟨{ toSeedEngine := ⟨fun _ => fail .panic, fun _ _ _ => fail .panic, fun _ _ _ _ _ => fail .panic, fun _ => fail .panic, fun _ => fail .panic,
    fun _ _ => fail .panic, fun _ _ => fail .panic⟩, toMoulinCore := Refine.MoulinCore.Keccak.standard }, W, rfl⟩
theorem zero_check : (Fips204.Twin.matrix ml65 (.replicate 32 0) fun _ => true) = true := by decide +kernel
/-- ExpandA ends on the seed of zeros. -/
theorem zero_expands : expandA ml65 real used (.replicate 32 0) ≠ none := by
  obtain ⟨A, e, -⟩ := Fips204.Twin.matrix_spec zero_check
  exact fun c => Option.some_ne_none _ ((Fips204.expandA_keeps _ _ used (by unfold Fips204.Bound.Le; decide) _ e).symm.trans c)
/-- A vector of n equal items. -/
def filled {T : Type} (n : ℕ) (x : T) (h : n < 2 ^ 30) : alloc.vec.Vec T :=
  .from (List.replicate n x) (by have := @usize_big; rw [List.length_replicate]; omega)
theorem filled_val {T : Type} (n : ℕ) (x : T) (h : n < 2 ^ 30) : (filled n x h).val = List.replicate n x := by simp [filled]
theorem filled_mem {T : Type} {n : ℕ} {x y : T} {h : n < 2 ^ 30} (hy : y ∈ (filled n x h).val) : y = x :=
  List.eq_of_mem_replicate (filled_val n x h ▸ hy)
/-- The digest with equal bytes. -/
def same (x : U8) : Digest := Array.repeat 64#usize x
theorem same_bytes (x : U8) : bytes (same x).val = List.replicate 64 (byte x) := by
  simp [same, bytes]

variable [W : Fact Words64]
/-- Planes of zero words. -/
def blank (Self : Type) {ty : UScalarTy} (z : UScalar ty) (a n : ℕ) (h : a * n < 2 ^ 30) : Planes Self (UScalar ty) := ⟨word a, word n, filled (a * n) z h⟩
omit W in
theorem blank_shaped {ρ : Ring} (e : ρ ≠ .Bit) (Self : Type) {ty : UScalarTy} {z : UScalar ty} (hz : z.val = 0) {a n : ℕ} (h : a * n < 2 ^ 30)
    (ha : a < 2 ^ 16) (hn : n < 2 ^ 30) : Shaped ρ (blank Self z a n h) a n :=
  shaped_of_words e (word_val (by omega)) (word_val (by omega)) ⟨ha, by omega⟩ (by simp [blank, filled_val]) fun y hy => by
    rw [filled_mem (h := h) hy, hz]; exact Proof.size_pos ρ
omit W in
theorem shaped_met {Self : Type} {ty : UScalarTy} {B : large_engine.base.Base Self (UScalar ty)} {ρ : Ring} (L : Laws B ρ) {a n : ℕ} (ha : a < 2 ^ 16)
    (h : n < 2 ^ 32) : ∃ x : Planes Self (UScalar ty), Shaped ρ x a n := by
  have e := word_val (n := a) (by omega)
  obtain ⟨x, -, hx⟩ := spec_imp_exists (LargeEngine.Calls.Planes.new_spec B (word a) (word n) (by omega) (by rw [word_val h]; omega))
  exact ⟨x, shaped_of_eq hx e (word_val h)⟩

theorem rows_met {n f : ℕ} {x} (hx : x ∈ table n f) (chain groups absent : Bool) : ∃ p, Listed p ∧ p.t.val = x.1 ∧ p.terms.n.val = n ∧ p.terms.f.val = f ∧
    [p.chain, p.groups, p.absent, p.few] = [chain, groups, absent, false] := by
  have : n ≤ 100 ∧ f ≤ 100 ∧ x.1 ≤ 100 := by
    unfold table at hx
    split at hx <;> simp at hx <;> subst hx <;> simp
  obtain ⟨r, -, h⟩ := spec_imp_exists (Calls.Profile.row_spec (word x.1) (word n) (word f))
  have a := word_val (n := x.1) (by omega)
  have b := word_val (n := n) (by omega)
  have c := word_val (n := f) (by omega)
  cases r with
  | none => exact absurd a.symm (h x (by rwa [b, c]))
  | some p =>
    obtain ⟨L, e1, e2, e3, e⟩ := h
    have few : p.few = false := by simpa using congrArg (·.getD 3 true) e
    obtain ⟨y, hy, r1, r2⟩ := L.row
    exact ⟨{ p with chain, groups, absent }, ⟨L.terms, y, hy, r1, by simpa [few] using r2⟩, e1 ▸ a, e2 ▸ b, e3 ▸ c, by simp [few]⟩

theorem keys_met {p : Profile} (h : Listed p) {j : ℕ} (hj : j < p.terms.n.val) : ∃ k, LargeEngine.Fit k ∧ Serves k p ∧ k.me.val = j ∧
    ∃ kems : Slice (alloc.vec.Vec U8), Recorded k (owned kems.val) := by
  have s := h.sizes
  let kems : Slice (alloc.vec.Vec U8) := (filled p.terms.n.val (filled 1568 0#u8 (by omega)) (by omega)).slice
  have ek : kems.val = List.replicate p.terms.n.val (filled 1568 0#u8 (by omega)) := filled_val _ _ (by omega)
  have all : ∀ x ∈ owned kems.val, x.length = 1568 := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [ek] at hy
    rw [List.eq_of_mem_replicate hy, bytes_length, filled_val, List.length_replicate]
  let d := digest "large-engine/holders" (owned kems.val).flatten
  have ed : bytes (arr 64#usize (fix _ d)).val = d := by rw [bytes_arr, ofFn_fix _ _ (by simp [d, LargeEngine.Proof.Pairs.digest_length])]
  obtain ⟨r, -, e1, e2⟩ := spec_imp_exists (grouped_holds W.out p.terms.n (word j) (by omega) (by omega) (by rw [word_val (by omega)]; exact hj))
  have w := word_val (n := j) (by omega)
  have l : 2 * (groupsOf p.terms.n.val j).length = (p.terms.n.val - 1) * (p.terms.n.val - 2) := by rw [← e2, ← w, ← e1, List.length_map]
  have l1 : 5 * 5 ≤ (p.terms.n.val - 1) * (p.terms.n.val - 2) := Nat.mul_le_mul (by omega) (by omega)
  have l2 : (p.terms.n.val - 1) * (p.terms.n.val - 2) ≤ 100 * 100 := Nat.mul_le_mul (by omega) (by omega)
  let z : Array U8 32#usize := Array.repeat 32#usize 0#u8
  refine ⟨⟨p.terms, word j, same 0#u8, arr 64#usize (fix _ d), filled p.terms.n.val z (by omega),
    filled (if p.groups then (groupsOf p.terms.n.val j).length else 0) z (by split <;> omega)⟩,
    ⟨h.valid, w ▸ hj, by simp [filled_val], ?_, .inl h.terms.2.2.2⟩, ⟨rfl, ?_⟩, w, kems, by rw [owned, List.length_map, ek, List.length_replicate], ?_⟩
  · cases p.groups <;> simp [filled_val, w]
  · cases p.groups <;> simp [filled_val]
    rintro e; simp [e] at l; omega
  · rw [holdersDigest, if_pos all, ed]

theorem group_met {p : Profile} (h : Listed p) (setup : Digest) : ∃ g, FitGroup g ∧ g.profile = p ∧ g.setup = setup := by
  obtain ⟨o, -, ho⟩ := spec_imp_exists (Calls.Group.new_spec p (Array.make 2#usize [setup, setup])
    (Array.repeat 32#usize 0#u8) (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)) h (Frazil.Proof.Keys.reds.2 (by
      intro y hy
      obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rw [Array.repeat_val] at ha
      rw [List.eq_of_mem_replicate ha, Array.repeat_val] at hx
      rw [List.eq_of_mem_replicate hx]; decide)))
  cases o with
  | none => exact absurd ho zero_expands
  | some g => exact ⟨g, ho.1, ho.2.1, (List.cons.inj (show [g.setup, g.kid] = [setup, setup] from ho.2.2.1)).1⟩

theorem shares_met {p : Profile} (h : Listed p) {j : ℕ} (hj : j < p.terms.n.val) :
    ∃ sh k, sh.group.profile = p ∧ sh.me.val = j ∧ FitShare sh ∧ LargeEngine.Fit k ∧ MadeOn sh k ∧
      ∃ kems : Slice (alloc.vec.Vec U8), Recorded k (owned kems.val) := by
  obtain ⟨k, hk, serves, me, named⟩ := keys_met h hj
  obtain ⟨g, hg, rfl, setup⟩ := group_met h k.«name»
  have l : (if g.profile.absent then 704 else 2816) ≤ 2816 := by split <;> omega
  have hv : FitVectors g.profile ⟨blank _ 0#u32 8 (if g.profile.absent then 704 else 2816) (by omega), blank _ 0#u64 8 128 (by omega),
      blank _ 0#u32 1 1280 (by omega)⟩ :=
    ⟨⟨blank_shaped (by simp) _ rfl _ (by omega) (by omega), fun x hx => by rw [filled_mem (h := by omega) hx]; simp⟩,
      blank_shaped (by simp) _ rfl _ (by omega) (by omega), blank_shaped (by simp) _ rfl _ (by omega) (by omega)⟩
  obtain ⟨sh, -, rfl, e2, e3, e4, -⟩ := spec_imp_exists (Calls.Share.new_spec g k _ (Array.repeat 32#usize 0#u8) hg hk hv)
  exact ⟨sh, k, rfl, e2 ▸ me, ⟨hg, e2 ▸ me ▸ hj, e3 ▸ hv⟩, hk, ⟨serves, setup.symm, e2.symm, e4⟩, named⟩

/-- A holder takes the string with the group and the vectors of a share. -/
theorem taken_met {sh : Share} {k : Keys} (fit : FitShare sh) (hk : LargeEngine.Fit k) (on : MadeOn sh k) {kems : Slice (alloc.vec.Vec U8)}
    (named : Recorded k (owned kems.val)) (sender : Digest) (fresh) :
    ∃ b sh', dealer.take (sh.group.profile, kems, k, sender) (.new _) b fresh = .ok (.Ok sh') := by
  have s := fit.group.row.sizes
  have me := fit.me
  obtain ⟨u, -, eu, lu⟩ := spec_imp_exists (Calls.Group.encode_spec _ fit.group)
  have lg : (groupBytes sh.group).length = 4581 := by rw [← eu, bytes_length, lu]
  have lv : (vectorBytes sh.vectors).length < 2 ^ 20 := by
    simp only [vectorBytes, List.length_append, fit.vectors.ring.1.bytes_length, fit.vectors.gamma.bytes_length, fit.vectors.turns.bytes_length]
    split <;> omega
  let x := groupBytes sh.group ++ (le 1 sh.me.val ++ vectorBytes sh.vectors)
  have lx : x.length = 4582 + (vectorBytes sh.vectors).length := by simp [x, lg]; omega
  have le : (ended "frazil-large/string" x).length = x.length + 64 := by rw [ended, List.length_append, LargeEngine.Proof.Pairs.digest_length]
  let b : Slice U8 := .from (unbytes (ended "frazil-large/string" x)) (by have := @usize_big; rw [unbytes_length]; omega)
  obtain ⟨r, e, hr⟩ := spec_imp_exists (receives_holds W.out sh.group.profile kems k sender (.new _) b fresh hk)
  have x1 : x.take 4581 = groupBytes sh.group := List.take_left' lg
  have x2 : x.drop 4581 = Rust.le 1 sh.me.val ++ vectorBytes sh.vectors := List.drop_left' lg
  have x3 : byteAt x 4581 = k.me.val := by
    rw [← Nat.add_zero 4581, byteAt, List.getD_eq_getElem?_getD, ← List.getElem?_drop, x2, on.2.2.1, le_succ]
    simp; omega
  rw [show bytes b.val = ended "frazil-large/string" x by simp only [b, Slice.from_val, bytes_unbytes], Proof.Dealer.received_group (x := x) ⟨by omega, rfl⟩ (by rw [le]; exact List.take_left' (by omega))
    fit.group x1.symm] at hr
  simp only [] at hr
  rw [if_pos ⟨trivial, on.1, on.2.1.symm, named, x3⟩, if_pos (by simp), dif_pos ⟨_, fit.vectors, by
    rw [show 4582 = 4581 + 1 from rfl, ← List.drop_drop, x2]; exact (List.drop_left' (by simp)).symm⟩] at hr
  cases r
  exacts [⟨b, _, e⟩, hr.elim]

omit W in
theorem keys : KeysMet := fun w => by
  have := Fact.mk w
  refine ⟨fun n f x hx => rows_met hx, fun p h j hj => ?_⟩
  obtain ⟨sh, k, rfl, e, fit, hk, on, kems, named⟩ := shares_met h hj
  have s := h.sizes
  refine ⟨sh, k, rfl, e, fit, hk, on, ?_, kems, fun fresh => ?_, taken_met fit hk on named⟩
  swap
  · obtain ⟨r, e, hr⟩ := spec_imp_exists ((Generation.starts_holds w).1 sh.group.profile kems k fresh (by omega) hk)
    rcases r with ⟨K, out⟩ | _
    exacts [⟨K, out, e⟩, absurd ⟨h, on.1, named⟩ hr.2]
  · obtain ⟨r, e, hr⟩ := spec_imp_exists ((Generation.hosts_holds w).1 _ k.«name» (show sh.group.profile.terms.f.val < _ by omega))
    rcases r with H | _
    exacts [⟨H, e⟩, absurd h hr.2]

end Refine.FrazilLarge.Witness
