import Refine.RimeEarned.Witness.Keys.Groups.Run
import Refine.RimeEarned.Witness.Keys.Groups.Record
import Refine.RimeEarned.Statement.KeyRuns
import Refine.RimeEarned.Proof.Rows
/-! # Keys on small groups: descriptions, groups, Ask, Take and two rounds of a run -/
noncomputable section
namespace Refine.RimeEarned.Witness.Keys.Small
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.groups Groups
open Aeneas.Std.alloc.vec (Vec)
open Fips204 (Bytes)
open RimeCapped (first)
local instance : rime_earned.Ext := outside toy
attribute [local irreducible] Hk handed holding dealer key

theorem seed_bytes (i : ℕ) : bytes (toArray 64#usize (seed i)).val = seed i := toArray_bytes (List.length_replicate ..)
theorem relay_round {R} (C : RelayClaims toy R) {y seen n c g} (hy : R y E seen) (h : Fit E n c g) (hn : seen.length + 1 = n)
    {m : Vec (Vec U8)} (hm : owned m.val = (List.range E.ρ.N).map (message E c g)) : ∃ q y', public.Relay.round y m.deref = ok (.Ok q, y') ∧
    owned q.val = (List.range E.ρ.N).map (answer E c g) ∧ R y' E (seen ++ [values E c]) := by
  obtain ⟨⟨r, y'⟩, e, k, -⟩ := spec_imp_exists (C.round y E seen m.deref hy)
  rw [deref_val, hm, h.relay hn] at k
  cases r with
  | Ok q => exact ⟨q, y', e, k⟩
  | Err _ => exact k.elim
/-- The vectors that a family of calls gives, in one list. -/
theorem gathered (v : ℕ → Vec U8) (f : ℕ → Bytes) (h : ∀ i < 19, Same (v i) (f i)) : ∃ m : Vec (Vec U8),
    owned m.val = (List.range E.ρ.N).map f ∧ ∀ i < 19, m.val[i]! = v i := by
  have e : (vecOf ((List.range 19).map v)).val = (List.range 19).map v := vecOf_val (by simp)
  refine ⟨_, ?_, fun i hi => by rw [e, at_range _ hi]⟩
  rw [e, E_N, owned, List.map_map]
  exact List.map_congr_left fun i hi => h i (List.mem_range.1 hi)
theorem picked {α : Type} {P : ℕ → α → Prop} (h : ∀ i < 19, ∃ a, P i a) : ∃ f : ℕ → α, ∀ i < 19, P i (f i) := by
  have : Nonempty α := ⟨(h 0 (by omega)).choose⟩
  choose! f hf using h
  exact ⟨f, hf⟩
theorem keys_begin (L : Loads) (A : Deals) (C : Runs) (B : Relays) : KeysBegin := by
  have K := computes sized
  replace L := L toy K
  obtain ⟨_, A⟩ := A toy K
  obtain ⟨R, C⟩ := C toy K
  obtain ⟨S, B⟩ := B toy K
  obtain ⟨r, ex, hr⟩ := spec_imp_exists (find_spec 13#u8)
  obtain ⟨x, rfl, hx⟩ : ∃ x, r = some x ∧ IsRow x small := by
    rw [show Row.find (13#u8).val = some small from rfl] at hr
    cases hr with | some h => exact ⟨_, rfl, h⟩
  obtain ⟨v, ev, hv⟩ := ok_of (L.dealer (toArray _ (seed 19))) (by rw [seed_bytes, dealer_seed (by omega)])
  choose! k ek hk using fun i (h : i < 19) => ok_of (L.enrol (toArray _ (seed i))) (by rw [seed_bytes, enrol_seed (by omega)])
  obtain ⟨ks, ok', ak⟩ := gathered k key hk
  have lk : ks.length = 19 := by simpa [owned, E_N] using congrArg List.length ok'
  have describes (use c) (h : dealerOf use = dealerIf c) : ∃ d, describe.describe x use 0#u64 ks.deref = ok d ∧ bytes d.deref.val = (D c).bytes := by
    obtain ⟨d, e, hd⟩ := spec_imp_exists (L.written x small use 0#u64 ks.deref hx (by rw [Slice.length, deref_val, show ks.val.length = 19 from lk]; omega))
    exact ⟨d, e, by rw [deref_val, hd, deref_val, ok', h]; rfl⟩
  obtain ⟨d, ed, hd⟩ := describes (.Deal v) true (congrArg some hv)
  obtain ⟨d', ed', hd'⟩ := describes .Runs false rfl
  obtain ⟨y₀, e₀, h₀⟩ := ok_of (B.new d'.deref) (by rw [hd', for_runs])
  obtain ⟨u, hu⟩ := picked fun i h => ok_of (C.start (toArray _ (seed i)) d'.deref 1#u32 (toArray _ (seed 20)))
    (by rw [seed_bytes, seed_bytes, hd']; exact started h)
  obtain ⟨m, om, am⟩ := gathered (fun i => (u i).2) _ fun i h => (hu i h).2.2
  obtain ⟨q, y₁, e₁, oq, h₁⟩ := relay_round B h₀ fit_one rfl om
  choose! w c g ew hc hg using fun i (h : i < 19) => compared h
  have next (i) (h : i < 19) : ∃ m', (∃ u', (u i).1.reply q.val[i]!.deref = ok (.Ok (.Round u' m'))) ∧
      Same m' (c i ++ (List.range E.ρ.N).flatMap (g i)) := by
    have s := owned_at oq (a := i) (by simpa [E_N])
    rw [at_range _ (E_N ▸ h)] at s
    obtain ⟨n, en, hn⟩ := ok_of (C.reply _ _ q.val[i]!.deref (hu i h).2.1 fun c => absurd c (show 1 ≠ 2 by omega)) (by rw [deref_val, s, ew i h])
    cases n with
    | Round u' m' => exact ⟨m', ⟨u', en⟩, hn.2⟩
    | Certified _ => exact hn.elim
  choose! v' eu' hv' using next
  let c' (i : ℕ) := if i < 19 then c i else Z 64
  let g' (i j : ℕ) := if i < 19 then g i j else Z (E.width 2 i j)
  obtain ⟨m', om', am'⟩ := gathered v' (message E c' g') fun i h => by simpa only [message, c', g', if_pos h] using hv' i h
  obtain ⟨q', y₂, e₂, -⟩ := relay_round B h₁ (n := 2) ⟨by omega, fun i => by unfold c'; split <;> simp [*], fun i j => by
    unfold g'; split <;> simp [*]⟩ rfl om'
  have named : bytes (toArray 64#usize (X true).name).val = (X true).name := toArray_bytes (first_length ..)
  have short {b : Bytes} {n : ℕ} (h : b.length = n) (hn : n ≤ 2 ^ 20 := by norm_num) : bytes (toSlice b).val = b :=
    toSlice_bytes (big (by omega))
  obtain ⟨_, eg⟩ := dealt_group
  obtain ⟨_, g₁, -⟩ := ok_of (L.dealtGroup d.deref (toSlice (X true).bytes) _) (by rw [hd, named, short (X_length _)]; exact eg)
  obtain ⟨_, eg⟩ := run_group
  obtain ⟨_, g₂, -⟩ := ok_of (L.runGroup d'.deref (toSlice joint) (toSlice (Z (4627 * 19))) (toArray _ (first (Hk "id" [joint]) 64)))
    (by rw [hd', toArray_bytes (N := 64#usize) (first_length _ 64), short joint_length, short (Z_length _)]; exact eg)
  refine ⟨_, toy, K, x, _, v, ks, d, d', _, y₀, y₁, y₂, m, q, m', q', ex, ev, ed, ed', ⟨_, _, g₁⟩, ⟨_, _, _, _, g₂⟩, e₀, e₁, e₂, lk,
    fun i h => ⟨_, by rw [ak i h]; exact ek i h, ?_⟩⟩
  obtain ⟨dz, z, ez⟩ := asked h
  obtain ⟨⟨r, a⟩, er, hr, -⟩ := ok_of (A.ask (toArray _ (seed i)) d.deref (toArray _ (seed 21))) (by rw [seed_bytes, seed_bytes, hd]; exact ez)
  have other : toArray 64#usize (seed 21) ≠ toArray 64#usize (seed 20) := fun e =>
    absurd ((seed_bytes 21).symm.trans ((congrArg (bytes ·.val) e).trans (seed_bytes 20))) (by decide +kernel)
  have host : bytes (toArray 32#usize (List.replicate 32 1)).val = List.replicate 32 1 := toArray_bytes (List.length_replicate ..)
  obtain ⟨u', eu'⟩ := eu' i h
  rcases taken h dz (host := List.replicate 32 1) (by decide) with ⟨parcel, s, lp, es⟩ | ⟨store, e1, e2⟩; swap
  · exact ⟨_, _, r, a, toSlice [], toArray _ (List.replicate 32 1), _, (u i).1, u', other, er,
      .inr ⟨X true, i, store, by rw [hd]; exact for_deal, named.symm, e1, e2⟩, by rw [am i h]; exact (hu i h).1, by rw [am' i h]; exact eu'⟩
  obtain ⟨t, et, ht⟩ := spec_imp_exists (A.take r _ (toSlice parcel) (toArray _ (List.replicate 32 1)) hr)
  rw [short lp, host, es] at ht
  match t, ht with
  | .Ok t, ht =>
    obtain ⟨kid, e, hk⟩ := spec_imp_exists ht.1
    obtain rfl : kid = toArray 64#usize (X true).name := Aeneas.Std.Array.ext _ _ (bytes_injective (hk.trans named.symm))
    exact ⟨_, _, r, a, _, _, _, (u i).1, u', other, er, .inl ⟨t, et, e⟩, by rw [am i h]; exact (hu i h).1, by rw [am' i h]; exact eu'⟩
end Refine.RimeEarned.Witness.Keys.Small
