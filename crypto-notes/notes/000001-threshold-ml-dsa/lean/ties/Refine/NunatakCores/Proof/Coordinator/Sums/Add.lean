import Refine.NunatakCores.Statement.Coordinator
import Refine.SeedEngine.Proof.Wire
import Rust.Std.Spec
/-! # Sums of answers, value by value -/
noncomputable section
namespace Refine.NunatakCores.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Proof

namespace Sums
/-- A loop that writes place i of a list at turn i. -/
theorem map_loop {σ T : Type} [Inhabited T] (val : σ → List T) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (P : ℕ → T → Prop)
    (n : Usize) (s : σ) (hn : (val s).length = n.val)
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → (val x).length = n.val → (val x)[i.val]! = (val s)[i.val]! →
      body (it, x) ⦃ r => ∃ x' v, r = .cont (it', x') ∧ val x' = (val x).set i.val v ∧ P i.val v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => (val r).length = n.val ∧ ∀ j < n.val, P j (val r)[j]! ⦄ := by
  refine index_loop body (fun k x => (val x).length = n.val ∧ (∀ j < k, P j (val x)[j]!) ∧ ∀ j, k ≤ j → (val x)[j]! = (val s)[j]!) _ _ _ s
    (by simp) ⟨hn, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    refine spec_mono (hs i it it' x hi e h0 (h2 _ le_rfl)) ?_
    rintro _ ⟨x', v, rfl, ex, hv⟩
    have hl : i.val < (val x).length := by omega
    refine ⟨_, rfl, by simp [ex, h0], fun j hj => ?_, fun j hj => ?_⟩
    · by_cases c : j = i.val
      · subst c; simpa [ex, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl] using hv
      · have := h1 j (by omega)
        simpa [ex, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using this
    · have c : i.val ≠ j := by omega
      have := h2 j (by omega)
      simpa [ex, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne c] using this
  · rintro it it' x e ⟨h0, h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h0, h1⟩

theorem ext_nats {ty} {l : List (UScalar ty)} {n : ℕ} {f : ℕ → ℕ} (h : l.length = n) (e : ∀ j < n, (l[j]!).val = f j) :
    nats l = (List.range n).map f := by
  refine List.ext_getElem (by simp [h]) fun j h1 h2 => ?_
  have hj : j < l.length := by simpa using h1
  have := e j (h ▸ hj)
  rw [getElem!_pos l j hj] at this
  simp [nats, this]
theorem nats_get {ty} (l : List (UScalar ty)) (j : ℕ) : (nats l)[j]! = (l[j]!).val := by
  by_cases h : j < l.length
  · rw [getElem!_pos _ _ (by simpa), getElem!_pos l _ h]; simp [nats]
  · rw [getElem!_neg _ _ (by simpa using h), getElem!_neg l _ h]; simp
theorem added_nil (m n : ℕ) : added m n [] = List.replicate n 0 := by
  refine List.ext_getElem (by simp [added]) fun j h1 h2 => by simp [added]
theorem added_length (m n : ℕ) (l) : (added m n l).length = n := by simp [added]
theorem added_get {m n j : ℕ} (l) (h : j < n) : (added m n l)[j]! = (l.map (·[j]!)).sum % m := by
  rw [getElem!_pos _ _ (by simpa [added])]; simp [added]
theorem added_concat (m n : ℕ) (ls : List (List ℕ)) (l : List ℕ) :
    added m n (ls ++ [l]) = (List.range n).map fun j => ((added m n ls)[j]! + l[j]!) % m := by
  refine List.map_congr_left fun j hj => ?_
  rw [added_get _ (List.mem_range.1 hj)]; simp
theorem added_lt {m n : ℕ} (hm : 0 < m) (l) : ∀ x ∈ added m n l, x < m := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  exact Nat.mod_lt _ hm
theorem unpackQ_lt {n b l} (h : unpackQ n b = some l) : ∀ x ∈ l, x < q := by simpa using (Option.filter_eq_some_iff.1 h).2
theorem unpack_lt {w n b l} (h : unpack w n b = some l) : ∀ x ∈ l, x < 2 ^ w := by
  unfold unpack at h
  split at h
  · cases h
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact Nat.mod_lt _ (Nat.two_pow_pos w)
  · cases h
theorem get_lt {ty} {l : List (UScalar ty)} {m j : ℕ} (h : ∀ x ∈ nats l, x < m) (hj : j < l.length) : l[j].val < m :=
  h _ (List.mem_map.2 ⟨_, List.getElem_mem hj, rfl⟩)

/-- One more part: the sums and the flag after it. -/
def Added (m : ℕ) (sums : List U32) (o : Option (List ℕ)) (r : core.result.Result Unit Abort) (s : List U32) : Prop :=
  match o with
  | some l => r = .Ok () ∧ nats s = (List.range sums.length).map fun j => ((nats sums)[j]! + l[j]!) % m
  | none => r = .Err .Malformed ∧ s = sums

theorem add_residues_spec (W : Words64) (sums : Slice U32) (b : Slice U8) (hl : sums.val.length < 2 ^ 56) (hr : ∀ x ∈ nats sums.val, x < q) :
    coordinator.add_residues sums b ⦃ r s => Added q sums.val (unpackQ sums.val.length (bytes b.val)) r s.val ⦄ := by
  unfold coordinator.add_residues
  step with take_residues_spec W as ⟨r, hr'⟩
  rw [show (Slice.len sums).val = sums.val.length by simp] at hr'
  rcases Take.cases hr' with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, Added, e]
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have hv : nats v.val = l := hv
    have vl : v.val.length = sums.val.length := by rw [← Take.unpackQ_length e, ← hv, nats_length]
    unfold coordinator.add_residues_loop
    refine spec_bind (map_loop (·.val) _ (fun j (x : U32) => x.val = ((nats sums.val)[j]! + l[j]!) % q) _ sums (by simp) ?_ ?_) ?_
    · intro i it it' x hi e' h0 h1
      have hi : i.val < sums.val.length := by simpa using hi
      have h0 : x.val.length = sums.val.length := by simpa using h0
      simp only [coordinator.add_residues_loop.body, e', bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨c, hc⟩
      have ea : a.val = (nats sums.val)[i.val]! := by rw [nats_get, ← h1, ha, getElem!_pos x.val _ (by omega)]
      have ec : c.val = l[i.val]! := by rw [← hv, nats_get, hc, getElem!_pos v.val _ (by omega)]
      have la : a.val < q := by rw [ea, getElem!_pos _ _ (by simpa)]; exact hr _ (List.getElem_mem _)
      have lc : c.val < q := by rw [hc]; exact get_lt (hv ▸ unpackQ_lt e) _
      step with Mldsa.add_spec a c la lc as ⟨y, y1, y2⟩
      step as ⟨z, hz⟩
      refine ⟨_, y, rfl, by rw [hz]; simp, ?_⟩
      rw [← ea, ← ec, ← Nat.mod_eq_of_lt y1]
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 (by push_cast; exact y2)
    · intro it it' x e'; simp [coordinator.add_residues_loop.body, e']
    · rintro s ⟨h1, h2⟩
      simp only [spec_ok, Added, e]
      exact ⟨rfl, ext_nats (by simpa using h1) fun j hj => h2 j (by simpa using hj)⟩

theorem add_values_spec (W : Words64) (sums : Slice U32) (b : Slice U8) (bits : Usize) (hb : bits.val ≤ 30) (hl : sums.val.length < 2 ^ 56)
    (hr : ∀ x ∈ nats sums.val, x < 2 ^ bits.val) :
    coordinator.add_values sums b bits ⦃ r s => Added (2 ^ bits.val) sums.val (unpack bits.val sums.val.length (bytes b.val)) r s.val ⦄ := by
  unfold coordinator.add_values
  step with take_values_spec W as ⟨r, hr'⟩
  rw [show (Slice.len sums).val = sums.val.length by simp] at hr'
  rcases Take.cases hr' with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, Added, e]
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have hv : nats v.val = l := hv
    have vl : v.val.length = sums.val.length := by rw [← Take.unpack_length e, ← hv, nats_length]
    have top : 2 ^ bits.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hb
    unfold coordinator.add_values_loop
    refine spec_bind (map_loop (·.val) _ (fun j (x : U32) => x.val = ((nats sums.val)[j]! + l[j]!) % 2 ^ bits.val) _ sums (by simp) ?_ ?_) ?_
    · intro i it it' x hi e' h0 h1
      have hi : i.val < sums.val.length := by simpa using hi
      have h0 : x.val.length = sums.val.length := by simpa using h0
      simp only [coordinator.add_values_loop.body, e', bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨c, hc⟩
      have ea : a.val = (nats sums.val)[i.val]! := by rw [nats_get, ← h1, ha, getElem!_pos x.val _ (by omega)]
      have ec : c.val = l[i.val]! := by rw [← hv, nats_get, hc, getElem!_pos v.val _ (by omega)]
      have la : a.val < 2 ^ bits.val := by rw [ea, getElem!_pos _ _ (by simpa)]; exact hr _ (List.getElem_mem _)
      have lc : c.val < 2 ^ bits.val := by rw [hc]; exact get_lt (hv ▸ unpack_lt e) _
      step as ⟨y, hy⟩
      step as ⟨p, hp⟩
      have hp' : p.val = 2 ^ bits.val := by
        rw [hp]; simp only [Nat.shiftLeft_eq, U32.size, U32.numBits, UScalarTy.numBits]
        simp; omega
      have := Nat.two_pow_pos bits.val
      step as ⟨m, hm⟩
      step as ⟨w, hw⟩
      step as ⟨z, hz⟩
      refine ⟨_, w, rfl, by rw [hz]; simp, ?_⟩
      rw [← ea, ← ec, hw, UScalar.val_and, hy, hm, hp', Nat.and_two_pow_sub_one_eq_mod]
    · intro it it' x e'; simp [coordinator.add_values_loop.body, e']
    · rintro s ⟨h1, h2⟩
      simp only [spec_ok, Added, e]
      exact ⟨rfl, ext_nats (by simpa using h1) fun j hj => h2 j (by simpa using hj)⟩

/-- The state of a loop over parts: the sums stay in range, and the flag says whether all parts so far were read. -/
def Summing (m n : ℕ) (read : Bytes → Option (List ℕ)) (parts : List Bytes) (k : ℕ) (s : alloc.vec.Vec U32 × Bool) : Prop :=
  s.1.val.length = n ∧ (∀ x ∈ nats s.1.val, x < m) ∧
    match (parts.take k).mapM read with
    | some ls => s.2 = true ∧ nats s.1.val = added m n ls
    | none => s.2 = false
theorem Summing.first {m n read parts} (hm : 0 < m) {v : alloc.vec.Vec U32} (h : v.val = List.replicate n 0#u32) :
    Summing m n read parts 0 (v, true) := by
  refine ⟨by simp [h], by simp [h, nats, hm], ?_⟩
  simp [h, added_nil, nats]
theorem Summing.next {m n read parts k v g} (hm : 0 < m) (h : Summing m n read parts k (v, g)) (hk : k < parts.length) {r b} {v' : alloc.vec.Vec U32}
    (a : Added m v.val (read parts[k]) r v'.val) (hb : b = true ↔ r = .Ok ()) : Summing m n read parts (k + 1) (v', g && b) := by
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  unfold Summing Added at *
  rw [List.take_add_one, List.mapM_append, List.getElem?_eq_getElem hk]
  cases e : read parts[k] with
  | none =>
    rw [e] at a
    obtain ⟨rfl, a⟩ := a
    have : b = false := by cases b <;> simp_all
    cases e' : (parts.take k).mapM read <;> simp [a, h1, e, this] <;> exact h2
  | some l =>
    rw [e] at a
    obtain ⟨rfl, a⟩ := a
    have hb : b = true := hb.2 rfl
    refine ⟨by rw [← nats_length, a]; simp [h1], ?_, ?_⟩
    · intro x hx
      rw [a] at hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      exact Nat.mod_lt _ hm
    · cases e' : (parts.take k).mapM read with
      | none => rw [e'] at h3; simp [h3]
      | some ls =>
        rw [e'] at h3
        simp [e, h3.1, hb, a, h1, added_concat, h3.2]
theorem Summing.last {m n read parts v g} (h : Summing m n read parts parts.length (v, g)) :
    (if g then ok (.Ok v) else ok (.Err .Malformed) : Result (core.result.Result (alloc.vec.Vec U32) Abort)) ⦃ r =>
      Matches Hold r (orElse .Malformed ((parts.mapM read).map (added m n))) ⦄ := by
  obtain ⟨-, -, h3⟩ := h
  rw [List.take_length] at h3
  cases e : parts.mapM read with
  | none => rw [e] at h3; simp only at h3; subst h3; simp [Matches, orElse]
  | some ls => rw [e] at h3; obtain ⟨rfl, h3⟩ := h3; simpa [Matches, orElse] using h3
theorem is_ok_spec (r : core.result.Result Unit Abort) : core.result.Result.is_ok r ⦃ b => (b = true ↔ r = .Ok ()) ⦄ := by
  cases r <;> simp [core.result.Result.is_ok]
end Sums
open Sums

theorem sum_spec (W : Words64) (answers : Slice (alloc.vec.Vec U8)) (i count : Usize) (hc : count.val < 2 ^ 20)
    (ha : ∀ a ∈ answers.val, i.val + (count.val * 23 + 7) / 8 ≤ a.val.length) :
    coordinator.sum answers i count ⦃ r =>
      Matches Hold r (orElse .Malformed (sumQ count.val (cut (strings answers.val) i.val ((count.val * 23 + 7) / 8)))) ⦄ := by
  unfold coordinator.sum coordinator.sum_loop
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 count rfl as ⟨v, hv, _⟩
  have hn : (cut (strings answers.val) i.val ((count.val * 23 + 7) / 8)).length = answers.val.length := by simp [cut, strings]
  refine spec_bind (index_loop _ (Summing q count.val (unpackQ count.val) (cut (strings answers.val) i.val ((count.val * 23 + 7) / 8)))
    (Summing q count.val (unpackQ count.val) (cut (strings answers.val) i.val ((count.val * 23 + 7) / 8)) answers.val.length) _ _ _ (by simp) (Summing.first (by norm_num) hv) ?_ ?_) ?_
  · rintro j it it' ⟨s, g⟩ hj e h
    have hj : j.val < answers.val.length := by simpa using hj
    simp only [coordinator.sum_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    step as ⟨a, ea⟩
    have := ha a (ea ▸ List.getElem_mem _)
    step with bytes_spec W as ⟨n, en⟩
    have := a.property
    step as ⟨z, ez⟩
    step as ⟨b, eb⟩
    have l1 : s.slice.val.length = count.val := h.1
    step with add_residues_spec W s.slice b (by omega) h.2.1 as ⟨r, s2, hr⟩
    step with is_ok_spec as ⟨c, hc⟩
    refine ⟨_, rfl, h.next (by norm_num) (by omega) (r := r) ?_ hc⟩
    rw [l1, eb, List.slice, bytes_take, bytes_drop, ez, en, Nat.add_sub_cancel_left, ea] at hr
    simp only [cut, strings, List.getElem_map]; exact hr
  · rintro it it' ⟨s, g⟩ e h
    simp only [coordinator.sum_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  · rintro ⟨s, g⟩ h
    exact (hn ▸ h).last

theorem released_spec (W : Words64) (p : profile.Profile) (answers : Slice (alloc.vec.Vec U8)) (bits : Option Usize)
    (hb : bits.map (·.val) = releaseBits p) (hw : ∀ b ∈ releaseBits p, b ≤ 13) (ha : releaseBits p = none → ∀ a ∈ answers.val, 3680 ≤ a.val.length) :
    coordinator.released answers bits ⦃ r => Matches (fun v l => nats v.val = l ∧ v.val.length = 1280) r
      (orElse .Malformed (releases p (strings answers.val))) ⦄ := by
  have hN : profile.NONCE.val = 1280 := by simp [profile.NONCE]
  have grow : ∀ {m} {r} {o : Option (List (List ℕ))}, Matches Hold r (orElse .Malformed (o.map (added m 1280))) →
      Matches (fun v l => nats v.val = l ∧ v.val.length = 1280) r (orElse .Malformed (o.map (added m 1280))) := by
    intro m r o h
    rcases Take.cases h with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
    · exact Take.refuse e
    · refine Take.accept e ⟨hv, ?_⟩
      obtain ⟨ls, -, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [← nats_length, show nats v.val = _ from hv, added_length]
  unfold coordinator.released releases
  cases bits with
  | none =>
    have e : releaseBits p = none := hb.symm
    simp only [e]
    refine spec_mono (sum_spec W answers 0#usize profile.NONCE (by omega) fun a h => by simpa [hN] using ha e a h) fun r hr => ?_
    rw [hN] at hr
    exact grow hr
  | some w =>
    have e : releaseBits p = some w.val := hb.symm
    have hw := hw _ e
    simp only [e]
    unfold coordinator.released_loop
    step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 profile.NONCE rfl as ⟨v, hv, _⟩
    rw [hN] at hv
    have hn : (strings answers.val).length = answers.val.length := by simp [strings]
    refine spec_bind (index_loop _ (Summing (2 ^ w.val) 1280 (unpack w.val 1280) (strings answers.val))
      (Summing (2 ^ w.val) 1280 (unpack w.val 1280) (strings answers.val) answers.val.length) _ _ _ (by simp)
      (Summing.first (Nat.two_pow_pos _) hv) ?_ ?_) ?_
    · rintro j it it' ⟨s, g⟩ hj e h
      have hj : j.val < answers.val.length := by simpa using hj
      simp only [coordinator.released_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
      step as ⟨a, ea⟩
      have l1 : s.slice.val.length = 1280 := h.1
      step with add_values_spec W s.slice _ w (by omega) (by omega) h.2.1 as ⟨r, s2, hr⟩
      step with is_ok_spec as ⟨c, hc⟩
      refine ⟨_, rfl, h.next (Nat.two_pow_pos _) (by omega) (r := r) ?_ hc⟩
      rw [l1, deref_val, ea] at hr
      simp only [strings, List.getElem_map]; exact hr
    · rintro it it' ⟨s, g⟩ e h
      simp only [coordinator.released_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
    · rintro ⟨s, g⟩ h
      exact spec_mono (hn ▸ h).last fun r hr => grow hr

end Refine.NunatakCores.Proof.Coord
