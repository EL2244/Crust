import Refine.Serac.Witness.Party
import Refine.Serac.Proof.Honest.Lies
import Refine.Serac.Proof.Cells
/-! # Holders that share values exist, with true replies and a pass -/
noncomputable section
namespace Refine.Serac.Witness
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Refine.Serac.Proof Classical
open serac.profile (Profile)
open Refine.NunatakCores (deg block)
open Refine.NunatakCores.Witness (copies copies_val)
open Refine.SeedEngine.Batch (listed)

/-- The products of the six bits of a cell. -/
def cellProducts (j : ℕ) : Array U8 64#usize := .from (List.ofFn fun a : Fin 64 => if a.val &&& j = a.val then 1#u8 else 0#u8) (by simp)
theorem cellProducts_get (j : ℕ) {a : ℕ} (h : a < 64) : (nats (cellProducts j).val)[a]! = if a &&& j = a then 1 else 0 := by
  rw [cellProducts, Array.from_val, nats, getElem!_pos _ a (by simpa using h), List.getElem_map, List.getElem_ofFn]
  split <;> rfl
/-- On the first cell the verdict is a pass. -/
theorem passes_first (m D : ℕ) :
    ∑ a ∈ Finset.range 64 with (verdict D ^^^ 1).testBit a, inE m (nats (cellProducts (cellOf D)).val)[a]! = 0 := by
  have lt : cellOf D < 64 := by unfold cellOf; omega
  have odd : Sums 6 (verdict D) (cellOf D) := (verdicts_holds.1 6 le_rfl _ _ lt).2 (by simp [Nat.testBit_ofBits_lt _ _ lt])
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  have each : ∀ a ∈ Finset.range 64, (if (verdict D ^^^ 1).testBit a then inE m (nats (cellProducts (cellOf D)).val)[a]! else 0) =
      (if (verdict D).testBit a ∧ a &&& cellOf D = a then 1 else 0) + if a = 0 then 1 else 0 := fun a ha => by
    rw [cellProducts_get _ (Finset.mem_range.1 ha), Nat.testBit_xor]
    rcases a with _ | a
    · cases (verdict D).testBit 0 <;> simp [inE, CharTwo.add_self_eq_zero]
    · rw [show Nat.testBit 1 (a + 1) = false by simp [Nat.testBit_succ]]
      cases (verdict D).testBit (a + 1) <;> split_ifs <;> simp_all [inE]
  obtain ⟨n, hn⟩ := odd
  rw [Finset.sum_filter, Finset.sum_congr rfl each, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_ite_eq', if_pos (by simp)]
  rw [show (2 : ℕ) ^ 6 = 64 from rfl] at hn
  rw [hn]; push_cast; rw [two]; simp [CharTwo.add_self_eq_zero]

theorem get_copies {α : Type} [Inhabited α] {n i : ℕ} (x : α) (h : i < n) : (List.replicate n x)[i]! = x := by simp [h]
theorem dot_zeros {R : Type} [CommRing R] (n : ℕ) (l : List R) : dot (List.replicate n 0) l = 0 :=
  List.sum_eq_zero fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp

theorem alike {R : Type} [CommRing R] {x : ℕ → R} {z d O} {y : ℕ → R} {v : R} (e : ∀ j, y j = v) : Lies x z d O y v :=
  (Lies.const v).congr (fun j _ => e j) rfl

/-- Shares that differ in the number alone, with zeros for tag keys and σ. -/
theorem shares {p : Profile} (hp : Row p) : ∃ (g : key.Group) (sh : ℕ → key.Share) (s1 s2 : List Mldsa.Poly) (γ : List U64), g.profile = p ∧ γ.length = 128 ∧
    (∀ j < N p, (sh j).group = g ∧ (sh j).me.val = j ∧ FitShare (sh j)) ∧ ∀ j, (sh j).s1.val = s1 ∧ (sh j).s2.val = s2 ∧ (sh j).gamma.val = γ ∧
      elsF (sh j).tag.1.val = .replicate (min 1 (tagged p) * 256) 0 ∧ elsK (sh j).tag.2.val = .replicate (min 1 (tagged p) * 24) 0 ∧
      elsF (sh j).sigmas.val = .replicate (tagged p * 256) 0 := by
  have s := hp.sizes
  have td : tagged p ≤ 25 := by unfold tagged; split <;> omega
  obtain ⟨s0, -, hs, -, -, rfl, -, -⟩ := share p hp (num 0) (by rw [num_val (by norm_num)]; omega)
  have red : ∀ n, RedF (List.replicate n seed_engine.fq.F.ZERO) := fun n x hx => List.eq_of_mem_replicate hx ▸ SeedEngine.Proof.isF_zero.1
  refine ⟨s0.group, fun j => { s0 with
    me := num j
    tag := (copies (min 1 (tagged s0.group.profile) * 256) .ZERO (by omega), copies (min 1 (tagged s0.group.profile) * 24) .ZERO (by omega))
    sigmas := copies (tagged s0.group.profile * 256) .ZERO (by omega) }, s0.s1.val, s0.s2.val, s0.gamma.val, rfl, hs.gamma.1, fun j hj => ⟨rfl, num_val (by omega), { hs with
      me := by show (num j).val < _; rw [num_val (by omega)]; exact hj
      tag := by simp only [copies_val, List.length_replicate, red, and_self]
      sigmas := by simp only [copies_val, List.length_replicate, red, and_self] }⟩, fun j => ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩⟩
  all_goals simp only [copies_val, elsF, elsK, List.map_replicate, SeedEngine.Proof.isF_zero.2, SeedEngine.Proof.elK_zero]

/-- A kit of the cell j with the mask zero. -/
theorem kit {p : Profile} (hp : Row p) (S all : U32) (ch : Chosen p S.val) (ha : all.val = everyone p) (j : ℕ) :
    ∃ κ : items.Kit, FitKit p κ ∧ κ.signers = S ∧ κ.slot.val = 0 ∧ resP κ.mask = 0 ∧ κ.products = cellProducts j := by
  have s := hp.sizes
  have dg := hp.cores.degree.1
  have tg : tagging p ≤ 17 := by unfold tagging; split <;> omega
  let six : seed_engine.prime.Six := Array.repeat 6#usize 0#u64
  have rs : RedP six.val := fun x hx => by
    rw [Array.repeat_val] at hx; rw [List.eq_of_mem_replicate hx]; decide
  refine ⟨⟨S, all, num 0, 0#u64, cellProducts j, (six, .ZERO), copies (tagging p) (six, .ZERO) (by omega)⟩,
    ⟨⟨ch, ha⟩, by show (num 0).val < slots p; rw [num_val (by norm_num)]; omega, by show 0 < wideP; decide, fun x hx => ?_,
      (cellProducts_get _ (by norm_num)).trans (by simp), rs, by simp only [copies_val, List.length_replicate], fun x hx => ?_⟩,
    rfl, num_val (by norm_num), by simp [resP], rfl⟩
  · simp only [cellProducts, Array.from_val, List.mem_ofFn] at hx
    obtain ⟨a, rfl⟩ := hx
    have : 1 < 2 ^ deg p.cores := Nat.one_lt_two_pow (by unfold Degree at dg; omega)
    split
    · exact this
    · exact Nat.two_pow_pos _
  · simp only [copies_val] at hx; rw [List.eq_of_mem_replicate hx]; exact rs

/-- Blocks and nonces of zeros. -/
theorem blocksAndNonces {p : Profile} (hp : Row p) (S all : U32) (ch : Chosen p S.val) (ha : all.val = everyone p) :
    ∃ (x : ℕ → attempts.Block) (y : ℕ → items.Nonce) (pts : List U32) (u : List U64), u.length = 256 ∧ (∀ s, (x s).points.val = pts) ∧
      (∀ s < stages p, FitBlock p (x s) ∧ (x s).stage.val = s) ∧ ∀ j, FitNonce p j (y j) ∧ (y j).signers = S ∧ (y j).u.val = u := by
  have s := hp.sizes
  have st := hp.stages
  have z := hp.cores.block_eq
  have dg := hp.cores.degree.1
  have d : deg p.cores * (block p.cores / 64) ≤ 8 * 24 := Nat.mul_le_mul (by unfold Degree at dg; omega) (by omega)
  refine ⟨fun s => ⟨S, num s, copies (block p.cores) 0#u32 (by omega),
      copies (kept p + (kept p - 4) / 2) (copies (deg p.cores * (block p.cores / 64)) 0#u64 (by omega)) (by omega)⟩,
    fun j => ⟨S, all, copies (if S.val.testBit j then 1280 else 0) 0#u32 (by split <;> omega), copies 256 0#u64 (by norm_num)⟩,
    .replicate (block p.cores) 0#u32, .replicate 256 0#u64, List.length_replicate, fun _ => copies_val _ _ (by omega), fun s hs => ⟨⟨ch, ?_, ⟨?_, fun x hx => ?_⟩, ?_, fun x hx => ?_⟩, num_val (by omega)⟩,
    fun j => ⟨⟨⟨ch, ha⟩, ⟨?_, fun x hx => ?_⟩, ?_, fun x hx => ?_⟩, rfl, copies_val 256 _ (by norm_num)⟩⟩
  · show (num s).val < _; rw [num_val (by omega)]; exact hs
  any_goals simp only [copies_val, List.length_replicate]
  all_goals simp only [copies_val] at hx; rw [List.eq_of_mem_replicate hx]
  · decide
  · rw [copies_val, List.length_replicate]
  · decide
  · decide

theorem wide_zeros (n : ℕ) : wide (List.replicate n 0#u64) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wide, nats, List.replicate_succ, Nat.ofDigits_cons]

/-- **Under each row and challenge, holders meet all premises of the claims on honest messages,** on a view with true replies and a pass.
In the proof all holders have the same points, and most values are zero. -/
theorem shared (p : Profile) (hp : Row p) (c : Fips204.Rq) : ∃ g S sh layer h v σ k, g.profile = p ∧ Team g S sh layer ∧
    Helped g S sh layer ∧ Shared g S sh h v (everyone p) ∧ (p.kind = .First → Tagged g S sh h v) ∧ Screened g h v ∧ Keyed g S v σ ∧
    k.c = c ∧ v.Shows p.scale.val k ∧ v.failing k.d = 0 := by
  have s := hp.sizes
  have dg := hp.cores.degree.1
  have d : deg p.cores ≤ 8 := by unfold Degree at dg; omega
  have tg : tagging p ≤ 17 := by unfold tagging; split <;> omega
  have ch : Chosen p (firstSet p).val := firstSet_val hp ▸ chosen p hp
  have ha : (⟨BitVec.ofNat 32 (everyone p)⟩ : U32).val = everyone p :=
    Nat.mod_eq_of_lt ((Nat.sub_lt (by positivity) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  obtain ⟨g, sh, s1, s2, γ, rfl, lγ, fit, same⟩ := shares hp
  obtain ⟨x, y, pts, u, lu, ex, fx, fy⟩ := blocksAndNonces hp _ _ ch ha
  obtain ⟨D, eD⟩ : ∃ D, D = (statistic g.profile.scale.val (chal c) (resPs u) (resPs γ) + 0).val := ⟨_, rfl⟩
  obtain ⟨κ, fκ, sκ, slot, mask, prod⟩ := kit hp _ _ ch ha (cellOf D)
  obtain ⟨a, ea⟩ : ∃ a, a = zeroAttempt g.profile d tg := ⟨_, rfl⟩
  have keys : ∀ j < N g.profile, ∀ l < N g.profile, (List.replicate (N g.profile) (List.replicate 32 (0 : Fin 256)))[l]! =
      (List.replicate (N g.profile) (List.replicate 32 0))[j]! := fun j hj l hl => by rw [get_copies _ hj, get_copies _ hl]
  obtain ⟨v, ev⟩ : ∃ v : Values, v = ⟨0, fun i => (resQ pts)[i.val % block g.profile.cores]!, fun i => Terms.plain s2 i.val,
    fun i => Terms.plain s1 i.val, resPs u, resPs γ, 0, 0, fun a => inE (deg g.profile.cores) (nats κ.products.val)[a]!, 0, twin κ.screens,
    fun i => twin κ.factors.val[i]!⟩ := ⟨_, rfl⟩
  obtain ⟨low, el⟩ : ∃ l, l = List.ofFn fun i => (v.low c i).val := ⟨_, rfl⟩
  refine ⟨g, (firstSet g.profile).val, sh, fun _ => List.replicate (N g.profile) (List.replicate 32 0), fun j => ⟨a, x, y j, κ, 0⟩, v,
    fun _ => ⟨0, 0, 0, 0⟩, ⟨[], [], [], 0, NunatakCores.byPlace 6 0, [], c, [], low, D⟩, rfl,
    ⟨hp, ch, fun j hj => fit j (ch.lt hj), fun j hj l hl => keys j (ch.lt hj) l (ch.lt hl)⟩, fun j hj => ?_, ?_, fun first l hl => ?_, ?_,
    fun i _ => ⟨.const _, .const _, .const _, .const _, fun s _ => ⟨_, .const _⟩, 0, .const _, .const _, .const _⟩,
    rfl, ⟨by rw [ev], el, by rw [ev]; exact eD⟩, ?_⟩
  · have lt := List.mem_range.1 (List.mem_filter.1 hj).1
    exact ⟨(fit j lt).1, (fit j lt).2.1, (fit j lt).2.2, fun l hl => keys j lt l (ch.lt hl)⟩
  · subst ev
    refine ⟨fun j _ => ⟨ea ▸ zeroAttempt_fits _ d tg, fx⟩, fun j _ => ⟨(fy j).1, by rw [(fy j).2.1], fκ, by rw [sκ], slot⟩,
      ⟨Nat.two_pow_pos 6144, (List.length_map _).trans lu, (List.length_map _).trans lγ⟩, fun i hi => alike fun j => ?_,
      fun i => alike fun j => by rw [ex], ⟨fun i => alike fun j => by rw [(same j).1], fun i => alike fun j => by rw [(same j).2.1]⟩,
      ⟨fun i _ => alike fun j => by rw [(fy j).2.2], fun i _ => alike fun j => by rw [(same j).2.2.1], alike fun _ => mask⟩,
      fun a _ => alike fun _ => rfl⟩
    simp only [ea, zeroAttempt, copies_val, get_copies _ (show i / 1536 < 4 by omega), lane, bit, wide_zeros]
    simp
  · have lt := ch.lt hl
    have i : (listed (firstSet g.profile).val).idxOf l < tagging g.profile := by
      rw [tagging, if_pos first, ← ch.length]; exact List.idxOf_lt_length_of_mem (NunatakCores.Proof.Honest.mem_listed.2 hl)
    have e0 := SeedEngine.Proof.isF_zero.2
    have n : tagged g.profile = N g.profile := if_pos first
    refine ⟨alike fun j => ?_, alike fun j => ?_, fun s hs => alike fun j => ?_⟩
    · rw [tagQ, (same l).2.2.2.1, dot_zeros]
      simp only [ea, zeroAttempt, copies_val, get_copies _ i, e0, sub_zero]
    · rw [tagK, (same l).2.2.2.2.1, dot_zeros]
      simp only [ea, zeroAttempt, copies_val, get_copies _ i, SeedEngine.Proof.elK_zero, sub_zero]
    · rw [(same l).2.2.2.1, (same j).2.2.2.2.2, get_copies _ (by rw [n]; omega), get_copies _ (by rw [n]; omega), zero_mul]
  · subst ev
    exact ⟨⟨alike fun _ => rfl, alike fun _ => rfl⟩, ⟨alike fun _ => rfl, alike fun _ => rfl⟩, fun i _ => ⟨alike fun _ => rfl, alike fun _ => rfl⟩⟩
  · have := passes_first (deg g.profile.cores) D
    rw [← prod] at this
    subst ev
    exact this

/-- What all holders share, the signers share. -/
theorem shared_signers {g S sh layer h v} (t : Team g S sh layer) (hs : Shared g S sh h v (everyone g.profile)) : Shared g S sh h v S := by
  have sub : members S ⊆ members (everyone g.profile) := fun j hj => Finset.mem_filter.2
    ⟨(Finset.mem_filter.1 hj).1, by rw [everyone, Nat.testBit_two_pow_sub_one]; simpa using t.signers.lt hj⟩
  exact { hs with
    kit := fun j hj => hs.kit j (sub hj)
    test := ⟨fun i hi => (hs.test.1 i hi).mono le_rfl sub, fun i hi => (hs.test.2.1 i hi).mono le_rfl sub, hs.test.2.2.mono le_rfl sub⟩
    products := fun a ha => (hs.products a ha).mono le_rfl sub }

end Refine.Serac.Witness
