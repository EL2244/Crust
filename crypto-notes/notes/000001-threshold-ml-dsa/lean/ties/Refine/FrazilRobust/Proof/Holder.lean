import Refine.FrazilRobust.Statement.Holder
import Refine.FrazilRobust.Proof.Items.Source
import Refine.Frazil.Proof.Profile
import Refine.Frazil.Proof.Stock
import Refine.Frazil.Proof.Keys
import Refine.Frazil.Proof.View
import Refine.SeedEngineFirm.Proof.Claims
import Refine.SeedEngineFirm.Proof.Crew
import Refine.SeedEngineFirm.Proof.Loops
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group Share)
open frazil.profile (Profile)
open frazil_robust.holder (Holders Holder)
open seed_engine.keys (Keys Terms)
open Refine.SeedEngineFirm (Board Pen IsRoster IsSigner IsCrew)
open Refine.SeedEngine.Proof (digest_spec)
open Fips204 (ml87 real)
open Refine.Mldsa (read used)
open Common (Bytes)
open Refine.Frazil.Shelf (index_eq vec_ext)

theorem bool_eq {x : Result Bool} {c : Prop} (h : x ⦃ r => (r = true ↔ c) ⦄) : x = ok (decide c) := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists h
  rw [e, Bool.eq_iff_iff.2 (hr.trans decide_eq_true_iff.symm)]
theorem bind_same {α : Type} {x : Result α} {f : α → Result α} (h : ∀ a, f a = ok a) : x >>= f = x := by
  rw [show f = pure from funext h, bind_pure]
theorem owned_get (l : List (alloc.vec.Vec U8)) {j : ℕ} (h : j < l.length) : (owned l)[j]? = some (bytes l[j].val) := by simp [owned, h]

namespace Holding
theorem context_spec (g : Group) : holder.context g ⦃ r => bytes r.val = contextOf g ∧ r.val.length < 256 ⦄ := by
  have := usize_big
  unfold holder.context
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  have la : a.val.length = 19 := by rw [ha]; rfl
  step as ⟨b, hb⟩
  refine ⟨?_, by simp [hb, la]⟩
  rw [hb, ha, bytes_append, contextOf, to_slice_val, to_slice_val]
  congr 1
theorem claimed_spec (W : Words64) (H : Holders) (h : Few H.claims.val) : Holders.claimed H ⦃ r => bytes r.val = claimsDigest H ⦄ := by
  have := size_max W
  unfold Holders.claimed Holders.claimed_loop
  let f (k : alloc.vec.Vec U8) := le 4 k.val.length ++ bytes k.val
  have hl : (H.claims.val.flatMap f).length < 2 ^ 50 := by simpa [f, List.length_flatMap, Few, Nat.add_comm] using h
  refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val ++ (H.claims.val.drop k).flatMap f = H.claims.val.flatMap f)
    (fun o => bytes o.val = H.claims.val.flatMap f) _ _ _ (by simp) (by simp) ?_ ?_) fun o ho => ?_
  · intro i it it' o hi e ho
    have hi : i.val < H.claims.val.length := by simpa using hi
    rw [List.drop_eq_getElem_cons hi, List.flatMap_cons] at ho
    have l := congrArg List.length ho
    simp only [f, List.length_append, bytes_length, le_length] at l hl
    simp only [Holders.claimed_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, index_eq _ _ hi]
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun a ha => spec_bind (extend_spec _ _ (by simp [ha]; omega)) fun b hb => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rw [← ho, hb, ha, bytes_append, bytes_append, to_slice_val, Proof.View.four_bytes]; simp [f]⟩
  · intro it it' o e ho
    simpa [Holders.claimed_loop.body, e] using ho
  · simp only [lift, bind_tc_ok]
    refine spec_mono (digest_spec _ _ (by unfold Label; decide)) fun r hr => ?_
    rw [hr, claimsDigest, ← ho]; simp [joined, parts]
theorem digest_spec' (W : Words64) (H : Holders) (h : Few H.claims.val) : Holders.digest H ⦃ r => bytes r.val = holdersDigest H ⦄ := by
  unfold Holders.digest
  refine spec_bind (claimed_spec W H h) fun a ha => spec_mono ((SeedEngineFirm.Proof.rosters_holds W).2.1 _ _) fun r hr => ?_
  rw [hr, ha, holdersDigest]
theorem fits_eq (W : Words64) (g : Group) (t : Terms) :
    holder.fits g t = ok (decide (Robust g.profile ∧ Serves t g.profile ∧ t.holders = g.holders)) := by
  have k : Robust g.profile ↔ Tabled g.profile ∧ g.profile.firm = true := ⟨fun h => ⟨h.tabled, h.firm.1⟩, fun h => robust_of h.1 h.2⟩
  unfold holder.fits
  simp only [bool_eq ((Proof.rows_holds W).1 g.profile), bool_eq (Proof.fits_spec g.profile t), bind_tc_ok, array_eq, k]
  split_ifs <;> simp_all
theorem roster_spec (W : Words64) (H : Holders) (h : Few H.claims.val) (g : Group) (t : Terms) : holder.roster g t H ⦃ r =>
    if Seated g t H then ∃ x, r = .Ok x ∧ IsRoster x (boardOf g H) else r = .Err .Order ⦄ := by
  unfold holder.roster
  obtain ⟨o, e, h1, h2⟩ := spec_imp_exists ((SeedEngineFirm.Proof.rosters_holds W).1 g.kid H.claims.deref)
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (digest_spec' W H h)
  obtain ⟨c, ec, hc, lc⟩ := spec_imp_exists (context_spec g)
  rw [deref_val] at h1 h2
  simp only [fits_eq W, e, ea, ec, bind_tc_ok, array_eq, decide_eq_true_eq]
  have no : ¬ Seated g t H → (ok (.Err .Order) : Result (core.result.Result seed_engine.firm.claims.Roster seed_engine.Abort)) ⦃ r =>
      if Seated g t H then ∃ x, r = .Ok x ∧ IsRoster x (boardOf g H) else r = .Err .Order ⦄ := fun c => by simp [c]
  rcases o with _ | x
  · exact no fun s => by simpa using h1.2 s.1
  dsimp only
  split <;> rename_i c1
  swap; · exact no fun s => c1 ⟨s.2.1, s.2.2.1, s.2.2.2.1⟩
  split <;> rename_i c2
  swap; · exact no fun s => c2 (UScalar.eq_of_val_eq (by simpa using s.2.2.2.2.1))
  split <;> rename_i c3
  swap; · exact no fun s => c3 (array_inj (ha.trans s.2.2.2.2.2))
  refine spec_bind (((SeedEngineFirm.Proof.rosters_holds W).2.2 x _ (h2 x rfl)).2.1 c.deref (by simpa)) fun r hr => ?_
  rw [spec_ok, if_pos ⟨h1.1 rfl, c1.1, c1.2.1, c1.2.2, by simpa using congrArg UScalar.val c2, by rw [← ha, c3]⟩]
  exact ⟨r, rfl, by simpa [boardOf, hc, owned] using hr⟩
theorem key_spec (W : Words64) (seed : Array U8 32#usize) : holder.key_for_claims seed ⦃ r => r.map (bytes ·.val) = keyOf (bytes seed.val) ⦄ := by
  unfold holder.key_for_claims keyOf
  refine spec_bind ((SeedEngineFirm.Proof.signers_holds W).1 _ seed _) fun o ho => ?_
  rw [if_neg (by decide +kernel)] at ho
  split at ho
  · obtain ⟨s, v, rfl, hv, -⟩ := ho
    simp [*]
  · simp [*]
theorem new_spec (W : Words64) (kems) (keys : Slice (alloc.vec.Vec U8)) : Holders.new kems keys ⦃ r => (r.isSome ↔ Apart (owned keys.val)) ∧
    ∀ H ∈ r, H.kems = kems ∧ H.claims.val = keys.val ⦄ := by
  unfold Holders.new
  refine spec_bind ((SeedEngineFirm.Proof.rosters_holds W).1 _ keys) fun o ho => ?_
  rcases o with _ | x
  · simpa [Apart, owned] using ho.1
  · simp only [branch_some, bind_tc_ok]
    refine spec_bind (alloc.slice.Slice.to_vec_spec _ _ fun x _ => vec_clone x) fun v hv => ?_
    simpa [Apart, owned, hv, alloc.vec.Vec.val] using ho.1
theorem signer_spec (W : Words64) (g : Group) (j : Usize) (seed : Array U8 32#usize) (fresh : Array U8 64#usize) : holder.signer g j seed fresh ⦃ r =>
    match Fips204.keyGen ml87 real used (bytes seed.val) with
    | some (pk, sk) => if NotZero g (bytes fresh.val) then
        ∃ s v, r = some (s, v) ∧ bytes v.val = pk ∧ IsSigner s (penOf g j.val (bytes seed.val) (bytes fresh.val) sk) else r = none
    | none => r = none ⦄ := by
  have no {r : Option (seed_engine.firm.claims.Signer × alloc.vec.Vec U8)} (e : r = none) (c : ¬ NotZero g (bytes fresh.val)) : match Fips204.keyGen ml87 real used (bytes seed.val) with
      | some (pk, sk) => if NotZero g (bytes fresh.val) then ∃ s v, r = some (s, v) ∧ bytes v.val = pk ∧
          IsSigner s (penOf g j.val (bytes seed.val) (bytes fresh.val) sk) else r = none
      | none => r = none := by split <;> simp [c, e]
  unfold holder.signer
  simp only [lift, bind_tc_ok]
  refine spec_bind (SeedEngine.Proof.same_spec _ _) fun y hy => ?_
  have z : bytes (Array.repeat 64#usize 0#u8).val = List.replicate 64 0 := by decide +kernel
  replace hy : y = true ↔ bytes fresh.val = List.replicate 64 0 := by rw [hy, ← z, to_slice_val, to_slice_val, bytes_injective.eq_iff]
  split <;> rename_i c1
  · exact (spec_ok _).2 (no rfl fun f => f _ (by simp) (hy.1 c1))
  refine spec_bind (digest_spec _ _ (by unfold Label; decide)) fun a ha => ?_
  have ha : bytes a.val = digest "frazil-robust/start" (bytes fresh.val ++ bytes g.kid.val) := by rw [ha]; simp [joined, parts]
  step as ⟨z, hz⟩
  step as ⟨b, hb⟩
  obtain ⟨c, ec, hc, lc⟩ := spec_imp_exists (context_spec g)
  refine spec_bind ((SeedEngineFirm.Proof.signers_holds W).1 _ seed _) fun o ho => ?_
  rw [hb, hz, ha] at ho
  split at ho <;> rename_i c2
  · subst ho
    exact spec_mono (P₀ := (· = none)) (by simp) fun r e => no e fun f => f _ (by simp) c2
  have f : NotZero g (bytes fresh.val) := by simpa [NotZero] using ⟨fun e => c1 (hy.2 e), c2⟩
  split at ho
  · obtain ⟨s, v, rfl, hv, hs⟩ := ho
    simp only [branch_some, bind_tc_ok, uncurry_apply_pair, ec]
    refine spec_bind (((SeedEngineFirm.Proof.signers_holds W).2 s _ hs).1 c.deref (by simpa)) fun s' hs' => ?_
    simp only [spec_ok, if_true, *]
    exact ⟨_, _, rfl, hv, by simpa [penOf, hc] using hs'⟩
  · simp [*]
theorem hold_eq (W : Words64) (H : Holders) (n j : Usize) (seed : Array U8 32#usize) :
    Holders.hold H n j seed = ok (decide (Places H n.val j.val (bytes seed.val))) := by
  unfold Holders.hold Places holder.gives
  obtain ⟨o, e, ho⟩ := spec_imp_exists (key_spec W seed)
  simp only [e, ← ho]
  split <;> rename_i c1
  swap; · rw [decide_eq_false fun x => c1 (UScalar.eq_of_val_eq (by simpa using x.1))]
  have c1 : H.claims.val.length = n.val := by simpa using congrArg UScalar.val c1
  split <;> rename_i c2
  swap; · rw [decide_eq_false fun x => c2 x.2.1]
  have c2 : j.val < n.val := c2
  rw [index_eq _ _ (c1 ▸ c2), owned_get _ (c1 ▸ c2)]
  rcases o with _ | v
  · simp
  · simp only [bind_tc_ok, show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v () = ok v.slice from rfl, slice_eq]
    simp only [deref_val, c1, c2, true_and, Option.map_some, Option.some.injEq, bytes_inj]; rfl
end Holding
open Holding

theorem rosters_holds : Rosters := fun W =>
  ⟨key_spec W, new_spec W, fun H h => ⟨digest_spec' W H h, roster_spec W H h⟩, signer_spec W⟩

variable [X : Ext]
theorem starts_holds : Starts := by
  refine fun W H seed fresh h => ⟨fun t j kems kem d hd => ?_, fun k => ?_, fun G k b u => ⟨?_, rfl, rfl⟩⟩
  · obtain ⟨o, e, ho⟩ := spec_imp_exists ((Proof.rows_holds W).2.2.1 t.f)
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (claimed_spec W H h)
    obtain rfl : a = d := array_inj (ha.trans hd.symm)
    have k {p} (r : Robust p) (s : Serves t p) : o = some p := (ho p).2 ⟨r.tabled, r.firm.1, s.2.1.symm⟩
    simp only [Holders.set_up, uncurry_apply_pair, e, ea, bind_tc_ok, hold_eq W]
    rcases o with _ | p
    · exact (if_neg fun ⟨⟨p, r, s⟩, _⟩ => nomatch k r s).symm
    · have r := (ho p).1 rfl
      have : (∃ p, Robust p ∧ Serves t p) ↔ Serves t p := ⟨fun ⟨q, r, s⟩ => Option.some.inj (k r s) ▸ s, fun s => ⟨p, robust_of r.1 r.2.1, s⟩⟩
      simp only [bool_eq (Proof.fits_spec p t), bind_tc_ok, this]
      split_ifs <;> simp_all
  · obtain ⟨a, ea, ha⟩ := spec_imp_exists (digest_spec' W H h)
    have : k.terms.holders ≠ a ↔ ¬ bytes k.terms.holders.val = holdersDigest H := not_congr ⟨fun e => e ▸ ha, fun e => array_inj (e.trans ha.symm)⟩
    simp only [Holders.generate, ea, bind_tc_ok, hold_eq W, array_ne, this, decide_eq_true_eq]
    split_ifs <;> try simp_all
    refine bind_same fun r => ?_
    rcases r with ⟨a, b⟩ | e <;> simp
  · exact bind_same fun _ => rfl

theorem newHolders_holds : NewHolders := by
  refine fun aes hX => ⟨fun h u => ⟨(spec_ok _).2 rfl, by simp [Holder.me], by simp [Holder.group, Share.impl.group]⟩,
    fun sh k seed H fresh h => ?_⟩
  dsimp only
  have W := hX.words
  obtain ⟨r, e, hr⟩ := spec_imp_exists (roster_spec W H h sh.group k.terms)
  have eg : Share.impl.group sh = ok sh.group := rfl
  refine ⟨fun c => ?_, fun hs hk c => ?_⟩
  · rw [if_neg c] at hr
    simp [Holder.new, eg, e, hr]
  rw [if_pos c] at hr
  obtain ⟨x, rfl, hx⟩ := hr
  have hp := hs.group.row
  have := hp.numbers
  have hm := hk.me
  obtain ⟨en, ef, es⟩ := c.2.2.1
  have lc : k.me.val < H.claims.val.length := by rw [c.2.2.2.2.1, ← en]; exact hm
  have fits := bool_eq ((((Proof.shares_holds W).2.1 sh (hs.mono hp.tabled)).2.2.1 none k (.inl hk.by)))
  rw [(Proof.shares_holds W).2.2.1 _ k hk.either] at fits
  simp only [Holder.new, uncurry_apply_pair, eg, e, bind_tc_ok, branch_ok, fits, index_eq _ _ lc, SeedEngineFirm.Proof.vec_ne, owned_get _ lc]
  refine spec_bind (signer_spec W _ _ seed fresh) fun o ho => ?_
  split at ho
  swap; · simp [*]
  split at ho <;> rename_i c0
  swap; · simp [*]
  obtain ⟨s, v, rfl, hv, hs'⟩ := ho
  simp only [uncurry_apply_pair, decide_eq_true_eq, and_true, *]
  split <;> rename_i c1
  swap; · exact (spec_ok _).2 (by rw [if_neg fun y => c1 ⟨⟨hp.kind.2.2.2.2.1, y.1.1⟩, y.1⟩])
  split <;> rename_i c2
  · exact (spec_ok _).2 (by rw [if_neg fun y => c2 (vec_ext (bytes_injective ((Option.some.inj y.2).trans hv.symm)))])
  step with Proof.all_on hp.tabled as ⟨a, ha⟩
  have st : SeedEngineFirm.Staffed k.terms a.val ∧ a.val.testBit k.me.val ∧ k.tag.digest.val = [] := by
    rw [ha]
    refine ⟨⟨hk.valid, by rw [en, ef]; omega, by rw [es, ef]; omega, en ▸ Proof.everyone_lt _, ?_⟩, by rw [everyone, ← en]; simpa using hm, hk.tag.1⟩
    rw [← Proof.rising_length, Proof.rising_everyone (by omega), List.length_range, ef]; omega
  refine spec_bind ((SeedEngineFirm.Proof.crewed_holds W).1 k sh.group.kid a (by rw [en] at hm; omega) fun _ => ⟨hk.keyed, hk.sets⟩) fun y hy => ?_
  rw [if_pos st] at hy
  obtain ⟨cr, rfl, hc⟩ := hy
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind ((SeedEngineFirm.Proof.keyCalls_holds W).2.2 k sh.group.kid ⟨hk.keyed, hk.sets⟩).2 fun l hl => ?_
  refine spec_bind (Proof.picks_holds aes hX sh.group (hs.group.mono hp.served)).1 fun t ht => ?_
  rw [spec_ok, if_pos ⟨c1.2, by rw [not_not.1 c2, hv]⟩]
  exact ⟨_, rfl, rfl, rfl, rfl, ⟨⟨hs, hk, c1.2.1, c1.2.2.2.2.1, c1.2.2.2.1⟩, hl, ht⟩, hx, hs', ha ▸ hc⟩

end Refine.FrazilRobust.Proof
