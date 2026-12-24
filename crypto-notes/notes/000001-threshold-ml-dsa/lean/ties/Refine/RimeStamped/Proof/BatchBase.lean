import Refine.RimeStamped.Abs
import Refine.Rime87.Proof.Coordinator.Signed
/-! # batch.rs: lists by signer, and the signature of one attempt -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding Sess
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}

/-- What the coordinator reads of a group. -/
structure Serves (O : Oracles φ κ) (y : group.Group) (g : Group (G φ κ)) : Prop where
  keyed : Keyed O y g
  pk : bytes y.pk.val = g.pk.encode
  set : y.set = .MlDsa87
  expanded : ∃ k, y.«public» = some k ∧ k.set = .MlDsa87 ∧ ∃ tr, Refine.Mldsa.IsPublicOn k g.pk.encode (hat g.A) tr

namespace Batch
export MaskedForm.Tie.Coord (Verdict push_loop Kept zeros_spec add_short unsigned_poly_spec unsigned_spec coef_pair toMat_hat codes_flags
  toldTo toldTo_succ toldTo_length toldTo_prefix onNat toldTo_fin toldTo_onNat)
variable {S : SignerSet (G φ κ)}
theorem count (S : SignerSet (G φ κ)) : (listOf S.1).length = ρ.t := (listOf_length S.1).trans S.2
theorem party_at {l : List U16} (h : AreParties l (listOf S.1)) {m : ℕ} (hm : m < (listOf S.1).length) :
    IsParty l[m]! (listOf S.1)[m] := by
  rw [IsParty, ← nats_get, h, getElem!_pos _ m (by simpa using hm)]; simp
theorem parties_len {l : List U16} (h : AreParties l (listOf S.1)) : l.length = ρ.t := by
  rw [← count S]; simpa using congrArg List.length h
theorem entry_at {v : List (alloc.vec.Vec U8)} (h : v.length = ρ.t) {m : ℕ} (hm : m < (listOf S.1).length) :
    entry v (listOf S.1) (listOf S.1)[m] = bytes (v[m]!).val := by
  have : m < v.length := by rw [h, ← count S]; exact hm
  rw [entry, (listOf_nodup S.1).idxOf_getElem, getElem!_pos v m this]
  simp [owned, this]
theorem map_eq {T β : Type} [Inhabited T] {v : List T} {f : T → β} {g : Fin ρ.n → β} (h : v.length = ρ.t)
    (e : ∀ m (hm : m < (listOf S.1).length), f v[m]! = g (listOf S.1)[m]) : v.map f = (listOf S.1).map g :=
  List.ext_getElem (by simp [h, S.2]) fun m h1 h2 => by
    have := e m (by simpa using h2)
    rw [getElem!_pos v m (by simpa using h1)] at this
    simpa using this
theorem map_at {T β : Type} [Inhabited T] {v : List T} {f : T → β} {g : Fin ρ.n → β} (e : v.map f = (listOf S.1).map g)
    {m : ℕ} (hm : m < (listOf S.1).length) : f v[m]! = g (listOf S.1)[m] := by
  have hl : v.length = (listOf S.1).length := by simpa using congrArg List.length e
  have := List.getElem_of_eq e (i := m) (by simpa [hl] using hm)
  rw [getElem!_pos v m (hl ▸ hm)]
  simpa using this
theorem mem_at {m : ℕ} (hm : m < (listOf S.1).length) : (listOf S.1)[m] ∈ S.1 := (mem_listOf ..).1 (List.getElem_mem hm)
/-- The verdict of a loop over the members names the first member that fails. -/
theorem verdict_naming {l : List U16} (hl : AreParties l (listOf S.1)) {fails : Fin ρ.n → Prop} {good : ℕ → Prop}
    (hg : ∀ m (hm : m < (listOf S.1).length), good m ↔ ¬ fails (listOf S.1)[m]) {fine : Bool} {w : Abort}
    (h : Verdict ρ.t good (fun m => .Party l[m]!) fine w) :
    naming (φ := φ) (κ := κ) (listOf S.1) fails = if fine then none else some (why w) := by
  unfold Verdict at h
  unfold StampedTie.naming
  split_ifs at h ⊢
  · rw [List.find?_eq_none.2, Option.map_none]
    intro j hj
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hj
    simpa using (hg m hm).1 (h m (count S ▸ hm))
  · obtain ⟨m, hm, a, b, rfl⟩ := h
    have hm' : m < (listOf S.1).length := count S ▸ hm
    rw [List.find?_eq_some_iff_getElem.2 ⟨by simpa using (hg m hm').not.1 a, m, hm', rfl, fun k hk => by
      simpa using (hg k (by omega)).1 (b k hk)⟩, Option.map_some, why, party_at hl hm']
    rfl
theorem sum_list {M : Type} [AddCommMonoid M] (f : Fin ρ.n → M) :
    ∑ m ∈ Finset.range ρ.t, (((listOf S.1)[m]?).map f).getD 0 = ∑ j ∈ S.1, f j := by
  rw [← count S, ← Fin.sum_univ_eq_sum_range fun m => (((listOf S.1)[m]?).map f).getD 0]
  simp only [Fin.is_lt, getElem?_pos, Option.map_some, Option.getD_some]
  rw [← List.sum_ofFn, List.ofFn_getElem_eq_map, ← List.sum_toFinset _ (listOf_nodup S.1)]
  congr 1; ext j; simp

variable {y : group.Group} {g : Group (G φ κ)}
/-- The signature from a commitment hash, a challenge, a sum of responses and high bits. -/
def signatureOf (O : Oracles φ κ) (g : Group (G φ κ)) (ctx msg ct : Bytes) (c : Challenge) (z : Vec 7 Fq) (w1 : Vec 8 (ZMod 16)) : Option Bytes :=
  ((combine g.A g.key w1 ct c z).map sigBytes).filter fun s =>
    Fips204.verify Fips204.ml87 (xof O) Refine.Mldsa.used g.pk.encode msg s ctx = some (some true)
variable [rime.Ext] (hX : Computes φ O)
include hX
theorem signature_spec (hy : Serves O y g) (p : rime.steer.Pick) (v : Slice Poly) (ctx msg : Slice U8) {Z : Vec 7 Fq} {w1 : Vec 8 (ZMod 16)}
    (hz : IsVq 7 v.val Z) (hw : p.w1.val.length = 8) (hw' : ∀ i : Fin (8 * 256), coef p.w1.val i = (w1 i).val) (hc : p.ctilde.val.length = 64) :
    coordinator.signature y p v ctx msg ⦃ r => r.map (bytes ·.val) = 
      signatureOf O g (bytes ctx.val) (bytes msg.val) (bytes p.ctilde.val) (pz p.c) Z w1 ⦄ := by
  have l5 := hy.keyed.row.level.l'; have k6 := hy.keyed.row.level.k
  have hq : (q : ℤ) = 8380417 := rfl
  unfold coordinator.signature signatureOf
  refine spec_bind (unsigned_spec _ v _ (by simp [l5]) (by rw [hz.1, l5])) fun zq h1 =>
    spec_bind (unsigned_spec _ _ _ (by simp [k6]) (by rw [deref_val, hw, k6])) fun wq h2 => ?_
  rw [l5] at h1; rw [k6, deref_val] at h2
  have e1 : Refine.Mldsa.vq zq.val 7 = polys Z := Vector.ext fun l hl => Vector.ext fun i hi => by
    simp only [Refine.Mldsa.vq, Refine.Mldsa.rq, polys, Vector.getElem_ofFn]
    rw [← hz.2.2, vq, coef_pair, ← Int.cast_natCast, h1 l hl i hi, ZMod.intCast_mod]
  have e2 : Refine.Mldsa.vi wq.val 8 = polys fun i => ((w1 i).val : ℤ) := Vector.ext fun l hl => Vector.ext fun i hi => by
    simp only [Refine.Mldsa.vi, Refine.Mldsa.ri, polys, Vector.getElem_ofFn]
    have := ZMod.val_lt (w1 (finProdFinEquiv (⟨l, hl⟩, ⟨i, hi⟩)))
    rw [h2 l hl i hi, ← coef_pair _ (⟨l, hl⟩ : Fin 8) ⟨i, hi⟩, hw', hq]; omega
  have red : Refine.Mldsa.AllRed zq.val 7 := ⟨by simp, fun l hl j hj => by
    have := h1 l hl j hj
    rw [hq] at this
    show _ < 8380417
    omega⟩
  rw [hy.set]
  refine spec_bind (Refine.Mldsa.sig_len_spec _) fun n hn => spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun sig hsig => ?_
  obtain ⟨key, hkey, hs, tr, hk⟩ := hy.expanded
  rw [hkey]
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  obtain ⟨set, ka, kt, ktr⟩ := key
  obtain rfl : set = .MlDsa87 := hs
  have on := Combine.on_combine g.pk g.key rfl (toMat_hat g.A) (Vector.ofFn (pz p.c)) (bytes p.ctilde.val) Z w1
  rw [show g.pk.A = g.A from rfl] at on
  rw [show (Vector.ofFn (pz p.c)).get = pz p.c from funext fun k => Vector.getElem_ofFn .., ← e1, ← e2] at on
  generalize (combine g.A g.key w1 (bytes p.ctilde.val) (pz p.c) Z).map sigBytes = S at on
  refine spec_bind (Pₘ := fun r => S = if r.2 then some (bytes r.1.val) else none) (spec_bind (unsigned_poly_spec p.c) fun cq hcq => ?_) ?_
  · have made := Refine.Mldsa.assemble_for_spec ⟨.MlDsa87, ka, kt, ktr⟩ (hat g.A) cq p.ctilde.deref zq.to_slice wq.to_slice sig.slice hk
      fun j hj => by have := hcq j hj; rw [hq] at this; show _ < 8380417; omega
    have ec : Refine.Mldsa.rq cq = Fips204.toRq (Vector.ofFn (pz p.c)) := Vector.ext fun j hj => by
      simp only [Refine.Mldsa.rq, Fips204.toRq, Vector.getElem_ofFn, Vector.getElem_map]
      rw [← Int.cast_natCast, hcq j hj, ZMod.intCast_mod]; rfl
    dsimp only at made
    erw [Refine.Mldsa.assembleOn_centre1 (P := Fips204.ml87) (hat g.A) ec] at made
    rw [to_slice_val, to_slice_val, deref_val, ← bytes_take,
      List.take_of_length_le (by rw [hc]; decide)] at made
    refine spec_bind made ?_
    rintro ⟨made, s⟩ ⟨a1, -, a3⟩
    cases made
    · exact (spec_ok _).2 (on.symm.trans (Option.not_isSome_iff_eq_none.1 fun c =>
        nomatch a1.2 ⟨by rw [hc]; decide, hsig.2.trans hn, red, by simp; decide, c⟩))
    · exact (spec_ok _).2 (on.symm.trans (a3 rfl))
  rintro ⟨s, made⟩ rfl
  cases made
  · exact (spec_ok none).2 rfl
  refine spec_bind (hX.stock _ _ ctx msg _) fun b hb => ?_
  rw [deref_val, deref_val, hy.pk, show Refine.Mldsa.par .MlDsa87 = Fips204.ml87 from rfl] at hb
  cases b
  · exact (spec_ok none).2 (by simp [Option.filter_some, show ¬ _ from fun c => nomatch hb.2 c])
  · exact (spec_ok (some s)).2 (by simp [Option.filter_some, hb.1 rfl])
end Batch
end Rime.Mldsa87.StampedTie
