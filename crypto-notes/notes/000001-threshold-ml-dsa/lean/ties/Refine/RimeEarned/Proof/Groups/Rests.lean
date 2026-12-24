import Refine.RimeEarned.Proof.Groups.Rests.Sums
import Refine.RimeEarned.Proof.Groups.Rests.Round
import Refine.RimeEarned.Proof.Groups.Bound
/-! # The signer sets of Drawn, and Drawn -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
variable {x : groups.copies.Source} {i : Usize} {s : groups.copies.Seeds} {k : Seeds}
omit [rime_earned.Ext] in section
/-- All parties but a run of the others, as the code forms the set. -/
def cutOut (ρ : Row) (i a n : ℕ) : ℕ := (List.range n).foldl (fun Z x => Z ^^^ 2 ^ (members (all ρ.N ^^^ 2 ^ i))[(a + x) % (ρ.N - 1)]!) (all ρ.N)
theorem probes_facts : ∀ ρ ∈ rows, ρ.kind = .groups → ∀ i < ρ.N, let k : Seeds := ⟨ρ, [], [], i, [], fun _ => []⟩
    size (all ρ.N ^^^ 2 ^ i) = ρ.N - 1 ∧ k.probes.length ≤ 8 ∧
    k.probes = all ρ.N :: (List.range ((ρ.N - 1 + (m ρ - 1) - 1) / (m ρ - 1))).map (fun r => cutOut ρ i (r * (m ρ - 1)) (m ρ - 1)) ∧
    ∀ S ∈ k.probes, S < 2 ^ ρ.N ∧ S.testBit i = true ∧ (size S = ρ.T ∨ size S = ρ.N) := by decide +kernel
theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {L : List α} {l : List β}, L.mapM f = some l → List.Forall₂ (f · = some ·) L l
  | [], l, h => by cases h; exact .nil
  | a :: L, l, h => by
    rw [List.mapM_cons] at h
    rcases e : f a with _ | b <;> rw [e] at h
    · cases h
    · rcases e' : L.mapM f with _ | t <;> rw [e'] at h <;> cases h
      exact .cons e (mapM_some e')
theorem mapM_map {α β γ : Type} (f : α → Option β) (g : β → γ) : ∀ L : List α, (L.mapM fun a => (f a).map g) = (L.mapM f).map (List.map g)
  | [] => rfl
  | a :: L => by
    rw [List.mapM_cons, List.mapM_cons, mapM_map f g L]
    cases f a <;> cases L.mapM f <;> rfl
theorem flat_rows {α : Type} [Inhabited α] (F : α → ℕ → Bytes) (n : ℕ) (l : List α) :
    (l.flatMap fun x => (List.range n).flatMap (F x)) = (List.range (n * l.length)).flatMap fun p => F l[p / n]! (p % n) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.flatMap_append, ih, List.length_append, List.length_singleton, Nat.mul_succ, List.range_add, List.flatMap_append,
      List.flatMap_singleton, List.flatMap_map]
    congr 1 <;> refine List.flatMap_congr fun p hp => ?_ <;> rw [List.mem_range] at hp
    · have : p / n < l.length := Nat.div_lt_of_lt_mul hp
      rw [getElem!_pos l _ this, getElem!_pos (l ++ [a]) _ (by simp; omega), List.getElem_append_left this]
    · rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp]; simp
end
theorem without_spec {sid salt} (h : IsSource x ρ sid salt) {i : ℕ} (others : Slice Usize) (ho : nats others.val = members (all ρ.N ^^^ 2 ^ i))
    (hl : others.val.length = ρ.N - 1) (a : Usize) (ha : a.val ≤ 2 ^ 10) :
    groups.rests.Source.without x others a ⦃ r => r.val = cutOut ρ i a.val (m ρ - 1) ⦄ := by
  have := @usize_big
  have b : 19 ≤ ρ.N ∧ ρ.N ≤ 25 ∧ 7 ≤ m ρ ∧ m ρ ≤ 9 := by have := h.cls.three.nums; omega
  unfold groups.rests.Source.without groups.rests.Source.without_loop
  refine spec_bind (class_n h.cls) fun n hn => spec_bind (all_spec n (by omega)) fun z hz => spec_bind (class_m h.cls) fun e he => ?_
  step as ⟨e', he'⟩
  rw [← he, ← he']
  refine index_loop _ (fun j (r : U32) => r.val = cutOut ρ i a.val j) _ _ _ _ (by simp) (by rw [hz, hn]; rfl) ?_ ?_
  · intro j it it' r hj en g
    have ln : others.len.val = ρ.N - 1 := by simpa using hl
    simp only [groups.rests.Source.without_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    have lt : d.val < others.val.length := by rw [hd, ln, hl]; exact Nat.mod_lt _ (by omega)
    refine spec_bind (slice_index others d lt) fun u hu => ?_
    have eu : u.val = (members (all ρ.N ^^^ 2 ^ i))[d.val]! := by rw [hu, ← Picks.size_get, ho]
    refine spec_bind (one_shl u (eu ▸ (mem_members.1 (get_mem (by rw [← ho]; simpa using lt))).1)) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [UScalar.val_xor, g, hy, eu, hd, hc, ln, cutOut, cutOut, List.range_succ, List.foldl_append]; rfl
  · intro it it' r en g
    simp only [groups.rests.Source.without_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
theorem probes_spec (h : Knows x i s k) : groups.rests.Source.probes x i
    ⦃ r => nats r.val = k.probes ∧ (1 ≤ k.probes.length ∧ k.probes.length ≤ 8) ∧ ∀ S ∈ k.probes, Serves k S ⦄ := by
  have := @usize_big
  have c := h.source.cls
  have b : 19 ≤ k.ρ.N ∧ k.ρ.N ≤ 25 ∧ 7 ≤ m k.ρ ∧ m k.ρ ≤ 9 := by have := c.three.nums; omega
  obtain ⟨f1, f2, f3, f4⟩ := probes_facts k.ρ c.three.mem c.three.kind k.i h.party.2
  have hi := h.party
  suffices g : groups.rests.Source.probes x i ⦃ r => nats r.val = k.probes ⦄ from spec_mono g fun r hr => ⟨hr, ⟨by simp [Seeds.probes], f2⟩, f4⟩
  rw [show k.probes = _ from f3]
  unfold groups.rests.Source.probes groups.rests.Source.probes_loop
  refine spec_bind (class_n c) fun n hn => spec_bind (all_spec n (by omega)) fun z hz => spec_bind (one_shl i (by omega)) fun y hy => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (members_spec _) fun others ho => spec_bind (class_m c) fun e he => ?_
  rw [UScalar.val_xor, hz, hy, hn, hi.1] at ho
  have lo : others.val.length = k.ρ.N - 1 := by rw [← nats_length, ho]; exact f1
  step as ⟨run, hr⟩
  refine spec_bind (class_n c) fun n' hn' => spec_bind (all_spec n' (by omega)) fun z' hz' => ?_
  step as ⟨o, ho'⟩
  step as ⟨e', he'⟩
  have he' : e'.val = (k.ρ.N - 1 + (m k.ρ - 1) - 1) / (m k.ρ - 1) := by rw [he', hr, he]; simp [lo]
  have e8 : e'.val ≤ 32 := he' ▸ Nat.div_le_of_le_mul (by omega)
  rw [← he']
  refine index_loop _ (fun j (r : alloc.vec.Vec U32) => nats r.val = all k.ρ.N :: (List.range j).map fun r =>
    cutOut k.ρ k.i (r * (m k.ρ - 1)) (m k.ρ - 1)) _ _ _ _ (by simp) (by simp [ho', nats, hz', hn']) ?_ ?_
  · intro j it it' r hj en g
    have lr : r.val.length = j.val + 1 := by simpa using congrArg List.length g
    simp only [groups.rests.Source.probes_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    have : j.val * run.val ≤ 32 * 8 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨a, ha⟩
    refine spec_bind (without_spec h.source _ (by rw [deref_val]; exact ho) (by rw [deref_val]; exact lo) a (by omega)) fun w hw => ?_
    step as ⟨r', hr'⟩
    exact ⟨_, rfl, by rw [hr', nats_append, g, List.range_succ, List.map_append, List.map_singleton, ← he, ← hr, ← ha, hr, he, ← hw]; rfl⟩
  · intro it it' r en g
    simp only [groups.rests.Source.probes_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
theorem words_loop (v : alloc.vec.Vec (Array I64 256#usize)) {n y} (hv : Holds n v.val y) (hn : n ≤ 120) (e : Usize) (he : e.val = 256 * n)
    (out : alloc.vec.Vec U8) (ho : out.length ≤ 2 ^ 20) : groups.rests.Source.drawn_loop ⟨0#usize, e⟩ out v ⦃ r => r.length ≤ 2 ^ 21 ∧
      bytes r.val = bytes out.val ++ (List.range (256 * n)).flatMap fun p => le 4 (y p % 2 ^ 32).toNat ⦄ := by
  have := @usize_big
  have lv : v.val.length = n := hv.1
  have ho : out.val.length ≤ 2 ^ 20 := ho
  unfold groups.rests.Source.drawn_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec U8) => r.val.length = out.val.length + 4 * j ∧
    bytes r.val = bytes out.val ++ (List.range j).flatMap fun p => le 4 (y p % 2 ^ 32).toNat) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro p it it' r hp en ⟨g1, g2⟩
    simp only [groups.rests.Source.drawn_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨a, ha⟩
    refine spec_bind (vec_index v a (by omega)) fun row hr => ?_
    step as ⟨c, hc⟩
    refine spec_bind (array_index row c (by show _ < 256; omega)) fun u hu => ?_
    have eu : (IScalar.hcast .U32 u).val = (y p.val % 2 ^ 32).toNat := by rw [IScalar.hcast_val_eq, hu, hr, ha, hc, hv.2 _ (by omega)]; rfl
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by simp [hr', g1]; omega, ?_⟩
    rw [hr', bytes_append, g2, Array.val_to_slice, u32_to_le, eu, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc]
  · rintro it it' r en ⟨g1, g2⟩
    simp only [groups.rests.Source.drawn_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by show r.val.length ≤ _; omega, he ▸ g2⟩
theorem drawn_spec (h : Knows x i s k) : groups.rests.Source.drawn x i s ⦃ r => r.map (bytes ·.val) = k.drawn ⦄ := by
  have := @usize_big
  have c := h.source.cls
  have b : k.ρ.N ≤ 25 ∧ k.ρ.l + k.ρ.k = 15 := by have := c.three.nums; omega
  have hi := h.party
  unfold groups.rests.Source.drawn Seeds.drawn
  refine spec_bind (probes_spec h) fun pr ⟨p1, p2, p3⟩ => spec_bind (class_polys c) fun i1 e1 => ?_
  have lp : pr.val.length = k.probes.length := by rw [← p1, nats_length]
  step as ⟨i2, e2⟩
  refine spec_bind (class_n c) fun n hn => ?_
  have l4 : pr.len.val = k.probes.length := by simpa using lp
  step as ⟨i5, e5⟩
  have : i2.val * i5.val ≤ 15360 * 33 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i6, _⟩
  step as ⟨all, ha⟩
  refine spec_bind (put_sums_spec h all (by rw [ha]; rfl)) fun ⟨good, v1⟩ ⟨g1, g2, g3⟩ => ?_
  refine spec_bind (sums_spec h _ (by simp; omega) (by rw [deref_val, p1]; exact p3) (by simp; omega)) fun o ho => ?_
  rw [deref_val, p1] at ho
  rw [show k.rest 29 = fun S => (k.total S).map _ from rfl, mapM_map]
  rcases et : k.probes.mapM k.total with _ | l <;> rw [et] at ho <;> cases ho
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    cases (List.range k.ρ.N).mapM k.sum <;> rfl
  next val hv =>
  have F := mapM_some et
  have ll : l.length = k.probes.length := F.length_eq.symm
  simp only [branch_some, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  rcases es : (List.range k.ρ.N).mapM k.sum with _ | sums <;> rw [es] at g2 g3
  · rw [if_neg (by simpa using g2)]; exact (spec_ok _).2 rfl
  rw [if_pos (g2.2 rfl)]
  have whole : groups.rests.WHOLE ⦃ r => r.val = 29 ⦄ := by
    unfold groups.rests.WHOLE groups.class.BITS groups.class.GRID; step*
  simp only [Slice.length, deref_val, lp] at hv
  refine spec_bind whole fun w hw => spec_bind (round_spec h.source _ hv (fun p hp => ?_) w (.inr hw)) fun r hr => ?_
  · have q : p / 3840 < l.length := by omega
    rw [getElem!_pos l _ q]
    exact total_le c.three hi.2 (p3 _ (List.getElem_mem (ll ▸ q))) (List.forall₂_iff_get.1 F |>.2 _ (ll ▸ q) q) _
  have lr : r.val.length = 15 * k.probes.length := hr.1
  step as ⟨e, he⟩
  · simp; omega
  refine spec_bind (words_loop _ hr (by omega) e (by simpa [lr] using he) v1 g1) fun v3 ⟨h1, h2⟩ => ?_
  refine spec_bind (hx_spec _ "drawn" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 a0 => spec_bind (class_digest c) fun d hd => ?_
  refine spec_bind (a0.part _ (by simp)) fun x1 a1 => spec_bind (a1.part _ (by simp)) fun x2 a2 => spec_bind (a2.part _ (by simp)) fun x3 a3 => ?_
  refine spec_bind (a3.part _ (by simp only [Slice.length, deref_val]; exact h1.trans (by norm_num))) fun x4 a4 =>
    spec_bind (a4.secret _) fun z hz => (spec_ok _).2 ?_
  have c16 : (UScalar.cast .U16 i).val = k.i := by rw [← hi.1]; scalar_tac
  simp only [Option.map_some, hz, Array.val_to_slice, hd, h.source.names.2, u16_to_le, c16, deref_val, h2, g3 _ rfl, hw]
  show some _ = some _
  rw [List.flatMap_append, List.flatMap_map]
  unfold words
  beta_reduce
  have flat := flat_rows (fun (x : ℕ → ℤ) p => le 4 ((x p + 2 ^ (29 - 1) * bar k.ρ) / (2 ^ 29 * bar k.ρ) % 2 ^ 32).toNat) (256 * 15) l
  rw [b.2, flat, ll,
    show 256 * (15 * k.probes.length) = 256 * 15 * k.probes.length by ring]
  rfl
end Refine.RimeEarned.Groups
