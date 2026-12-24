import MoulinHelped.Sealed.OnBytes.Witness
import MoulinHelped.Sealed.Witness.Drive
import MoulinHelped.Witness.Fast.ReadyDuoC
import MoulinHelped.Proof.ByteEncode
/-! # The premises can be met -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority MoulinHelped.Witness Shared.Games Moulin.Proof
open MoulinHelped.Fast.Witness (Duo sizeD)
open MoulinHelped.Sessions (types holding mine drive drive_calls opensRun startsBatch Room share)
variable {G : Setup} {V : Type}
set_option exponentiation.threshold 2100

/-- Bytes in which each place of a key holds its own number. -/
theorem apart_bytes : ∃ y : Bytes, ∀ (G : Setup) (N : Setting G Unit), G.Ok → N.committee = y → N.Apart := by
  obtain ⟨n, hn⟩ : ∃ n, 4 + 1568 * 128 ≤ n := ⟨_, le_rfl⟩
  refine ⟨(List.range n).map fun k => .ofNat 256 ((k - 4) / 1568), fun G N hG e i hi j hj u => ?_⟩
  have at' (j : Party G) : (N.key j)[0]? = some (.ofNat 256 (G.point j - 1)) := by
    have := hG.1 j
    rw [Setting.key, e, List.getElem?_take_of_lt (by norm_num), List.getElem?_drop, List.getElem?_map, List.getElem?_range (by omega), Option.map_some]
    congr 2; omega
  have a := congrArg Fin.val (Option.some.inj ((at' i).symm.trans ((congrArg (·[0]?) u).trans (at' j))))
  have := hG.1 i; have := hG.1 j
  simp only [Fin.val_ofNat] at a
  exact (hG.2 N.home).1.injOn hi hj (by omega)
/-- H and ExpandA from a fixed table, and 0 for Hash, XOF and PRF. -/
def zeroTable (G : Setup) : (z : Octet G) → Octet.Ans G z | .inl z => Chain.table z | .inr (.inl f) => ofBytes f 0 | .inr (.inr x) => x.law.support_nonempty.some
/-- Three parties at 2 of 3, one of them corrupt, with room for 2^59 steps. -/
def duoL : Setup := ⟨3, 2 ^ 61, 1, 2 ^ 59, 0, 2 ^ 64, {⟨0, by norm_num⟩}, fun _ => 0, fun j => j.val + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩
theorem duoL_on0 : duoL.members 0 = univ := by ext j; simp [Setup.members, duoL]
theorem duoL_onne {ρ : ℕ} (h : ρ ≠ 0) : duoL.members ρ = ∅ := by
  apply eq_empty_of_forall_notMem; intro j hj; rw [Setup.members, mem_filter] at hj; exact h hj.2.symm
theorem duoL_ok : duoL.Ok := by
  refine ⟨fun j => ⟨by simp [duoL], by have := j.2; simp only [duoL] at this ⊢; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab; show a.val + 1 < b.val + 1; have : a.val < b.val := hab; omega
  · exact (card_le_card inter_subset_right).trans (by simp [duoL])
  · by_cases h : ρ = 0
    · subst h; right; rw [duoL_on0]; exact ⟨by simp [duoL], by show 3 ≤ #(univ : Finset (Fin 3)); simp, rfl⟩
    · left; exact duoL_onne h
theorem duoL_duo : Duo duoL := ⟨duoL_ok, rfl, duoL_on0, rfl, rfl, fun _ => rfl⟩
theorem duoL_tb_ok (key : KeyInfo) (h : key.committee = 0) : (Task.batch (duoL.members 0) key sizeD : Task duoL).Ok := by
  refine ⟨by show duoL.members 0 ⊆ duoL.members key.committee; rw [h], ?_, ?_, ?_⟩
  · show (duoL.members 0).Nonempty; rw [duoL_on0]; exact univ_nonempty_iff.2 ⟨⟨0, by decide⟩⟩
  · show duoL.minBatch key.committee ≤ #(duoL.members 0) ∧ #({1, 2} : Finset ℕ) = duoL.threshold key.committee ∧
      ({1, 2} : Finset ℕ) ⊆ (duoL.members 0).image duoL.point
    rw [duoL_on0, h]; decide
  · show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (0 = 0 ∧ 0 = 0 ∨ _); exact ⟨le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
/-- A set-up that ends with the key 0 at 2 of 3, beside one corrupt party. -/
theorem met_zero : ∃ N : Setting duoL Unit, N.home = 0 ∧ Fits N.form 1024 1024 3 (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ N.Apart ∧
    ∃ y ∈ (fixed (zeroTable duoL) (onBytes N).setup).support, ∃ key ∈ y.1.1, key.t = 0 ∧ key.committee = 0 ∧
      let w : Log (layered N.form) := ⟨y.1, duoL.corrupt.toList.map .corrupt⟩; let h := holding duoL Unit N.level y.1.1 key
      let t : Task duoL := .batch (duoL.members 0) key sizeD
      (∀ strict, (model N.form).Protects w strict h) ∧ (∀ strict new, ¬ (model N.form).Agreed w strict h new) ∧ (∀ P, (∀ c, ¬ P c) → ¬ (model N.form).Enough w h P) ∧
      (∀ j ∈ duoL.members 0 \ duoL.corrupt, Admits j (y.2.1 j).1.1 t ∧ (y.2.1 j).1.1.map (·.2.1) = y.1.1 ∧ (y.2.1 j).2 = {}) ∧
      ∃ task parts, N.task y.1.1 parts = some t ∧ fixed (zeroTable duoL) (N.order y.1.1 (.open 0 task 0 0)) = .pure (.start 0 t (2 ^ 65, 0) parts) := by
  obtain ⟨key, xs, z, -, home, t0, len, no, st, m, all, -⟩ := Sessions.keys duoL_duo (by norm_num [duoL]) ⟨⟨1, by decide⟩, by decide⟩
  obtain ⟨numbered, apart⟩ := apart_bytes
  let N : Setting duoL Unit := ⟨((fun _ => ((), fun k => decide (k = key))) <$> drive xs : Sessions.Moves _ _), fun _ _ => 2, 0, numbered, fun _ => []⟩
  let kept := z.2.stored.filter fun y => decide (y.2.1 = key) && decide (y.2.1.committee = 0)
  have mk : key ∈ kept.map (·.2.1) := let ⟨v, u⟩ := all ⟨1, by decide⟩ (by decide)
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨u, by simp [home]⟩, rfl⟩
  have only (k) (u : k ∈ kept.map (·.2.1)) : k = key := by
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 u
    exact of_decide_eq_true (Bool.and_eq_true_iff.1 (List.mem_filter.1 my).2).1
  have lift {c : Move duoL → Bool} {n} (h : Law.Calls c (drive xs) n) : Law.Calls c N.form.driver n :=
    Law.calls_map (p := N.driver) (f := fun r => (r.1, fun k => r.2 k && decide (k.committee = N.home))) |>.2 (Law.calls_map.2 h)
  have calls (c : Move duoL → Bool) : Law.Calls c N.form.driver 1024 := lift (Law.calls_mono (drive_calls c xs) (List.countP_le_length.trans len))
  refine ⟨N, rfl, ⟨duoL_ok, ⟨lift (no ▸ drive_calls startsBatch xs), calls _, calls _,
      lift (Law.calls_mono (n := xs.countP opensRun) (by convert drive_calls opensRun xs using 2; rename_i x; cases x <;> rfl) st),
      by norm_num [duoL], by norm_num [duoL], by norm_num [duoL]⟩, ⟨by norm_num [duoL], by norm_num [duoL], by norm_num [duoL], by norm_num [moves]⟩, by norm_num [own, duoL]⟩, apart _ _ duoL_ok rfl,
    ((kept.map (·.2.1), ()), fun i => ((mine kept i, fun _ => 0, 0), {}), ()), ?_, key, mk, t0, home, ?_⟩
  · show _ ∈ (fixed _ (Prog.via _ (_ >>= _))).support
    rw [Hop.via_bind, fixed_bind, Common.via_via, Sessions.fixed_through _ Chain.table (zeroTable duoL) fun _ => rfl]
    rw [show N.form.driver = (fun _ => ((), fun k => decide (k = key) && decide (k.committee = 0))) <$> drive xs from Functor.map_map (f := Prog _ _) .., Sessions.serve_mapped, fixed_map]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  intro w h t
  have T2 : h.com.T = 2 := rfl
  have bad (c) (u : ¬ (model N.form).Honest w h c) : c ∈ duoL.corrupt := by
    by_contra n
    exact u ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, v, _⟩ => n (by cases e; simpa [w, Threshold.Log.Corrupt] using v)⟩
  have idle {i run x} (u : w.Started i run x) : False := by obtain ⟨_, _, m⟩ := u; simp [w] at m
  have few (P) (no : ∀ c, ¬ P c) (a : (model N.form).Enough w h P) : False :=
    absurd (T2.symm.trans_le (le_trans a (card_le_card (t := duoL.corrupt) fun c m => (mem_filter.1 m).2.elim (fun u => (no c u).elim) (bad c)))) (by decide)
  have stays (strict new) (a : (model N.form).Agreed w strict h new) : False := by
    obtain ⟨aux, a⟩ := a
    cases strict
    · obtain ⟨c, -, i, -, run, u⟩ := a; exact idle u
    · exact few _ (fun c ⟨i, _, run, u⟩ => idle u) a
  refine ⟨fun strict => ⟨.inl ⟨key, mk, rfl, fun k u _ => ?_⟩, fun h' v => ?_⟩, stays, few, fun j hj => ⟨?_, ?_, rfl⟩, ?_⟩
  · rw [only k u]; exact ⟨rfl, Nat.le_add_right ..⟩
  · obtain rfl : h' = h := by
      induction v with
      | first => rfl
      | next _ a ih => subst ih; exact (stays _ _ a).elim
    exact ⟨(card_le_card (t := duoL.corrupt) fun c m => bad c (mem_filter.1 m).2).trans_lt (by rw [T2]; decide),
      (card_le_card (t := duoL.corrupt) fun c m => bad c (mem_filter.1 m).2).trans (by show _ ≤ _ - 1; rw [T2]; decide)⟩
  · obtain ⟨v, u⟩ := all j (mem_sdiff.1 hj).2
    refine ⟨duoL_tb_ok key home, rfl, (mem_sdiff.1 hj).1, ?_⟩
    simp only [t, share, State.share, Task.parties, (mem_sdiff.1 hj).1, if_true, Option.isSome_map]
    exact List.find?_isSome.2 ⟨(j, key, v), List.mem_map.2 ⟨_, List.mem_filter.2 ⟨u, by simp [home]⟩, if_pos rfl⟩, by simp⟩
  · show (mine kept j).map _ = kept.map _
    rw [mine, List.map_map]; exact List.map_congr_left fun y _ => by dsimp only [Function.comp]; split <;> rfl
  · let zero : Bytes := List.ofFn (0 : Dig)
    let parts : List Bytes := [text "moulin-h-1", [2], [4], zero, [3, 1, 2, 3], [], [2, 1, 2], zero, text "sealed"]
    have named : N.task (kept.map (·.2.1)) parts = some t := by
      obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨key, mk, by simp [N]⟩ : ((kept.map (·.2.1)).find? (N.name · = [])).isSome)
      cases only k (List.mem_of_find?_eq_some e)
      have S : ((duoL.members 0).filter fun i => ([3, 1, 2, 3] : Bytes).tail.contains (.ofNat 256 (duoL.point i))) = duoL.members 0 := by
        rw [duoL_on0]; decide
      have T : ((([2, 1, 2] : Bytes).tail.map (·.val)).toFinset) = {1, 2} := by decide
      simp only [Setting.task, parts, e, show N.home = 0 from rfl, S, T, Option.bind_some]
      rw [if_pos ⟨trivial, by rw [duoL_on0, show (univ : Finset (Party duoL)).sort (· ≤ ·) = List.finRange 3 from Fin.sort_univ 3]; decide +kernel,
        by rw [show ({1, 2} : Finset ℕ).sort (· ≤ ·) = [1, 2] from T ▸ (List.toFinset_sort (l := [1, 2]) _ (by decide)).2 (by decide)]; decide +kernel⟩]
      rfl
    refine ⟨encode parts, parts, named, ?_⟩
    have : decodeParts (encode parts) = some parts := Byte.decode_encode _ (lt_of_lt_of_le (b := 2 ^ 10) (by decide +kernel) (by norm_num))
    simp only [Setting.order, this, Option.bind_some, named, Option.map_some, t]
    show PMF.pure (if _ then _ else _) = _
    rw [if_pos ⟨rfl, rfl⟩, if_pos (show Task.slots _ = 0 from rfl), show ((0 : Fin (2 ^ 64)) : ℕ) + 2 ^ 64 * 2 = 2 ^ 65 by simp]
theorem met : Met := by
  obtain ⟨N, home, f, ap, y, my, key, mk, -, -, prot, -, -, adm, task⟩ := met_zero
  refine ⟨duoL, N, _, _, _, _, f, ap, y, my, key, mk, sizeD, prot true, ?_⟩
  rw [home]
  exact ⟨by decide, rfl, by rw [duoL_on0, univ_inter]; rfl, fun j hj => (adm j hj).1, task⟩

/-- One committee of 128 parties with large caps. -/
def large : Setup := ⟨128, 2 ^ 63, 1, 2 ^ 64, 1, 2 ^ 64, ∅, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩
theorem large_all : large.members 0 = univ := by ext j; simp [Setup.members, large]
theorem large_ok : large.Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left .., j.2⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, (card_le_card inter_subset_right).trans (Nat.zero_le _), ?_⟩⟩
  by_cases h : ρ = 0
  · exact .inr ⟨⟨le_rfl, (by decide : 1 < 3)⟩, by rw [h, large_all, card_univ, Fintype.card_fin]; exact (by decide : 3 ≤ 128), rfl⟩
  · exact .inl (eq_empty_of_forall_notMem fun j hj => h (mem_filter.1 hj).2.symm)
def bare : Setting large Unit := ⟨.ret ((), fun _ => false), fun _ _ => 3, 0, apart_bytes.choose, fun _ => []⟩
theorem bare_fits {n : ℕ} (h : n ≤ 2 ^ 200) : #(large.members bare.home) = 128 ∧ Fits bare.form 0 0 0 n (2 ^ 56) ∧ bare.Apart :=
  ⟨by rw [show bare.home = 0 from rfl, large_all, card_univ, Fintype.card_fin]; rfl, ⟨large_ok, ⟨trivial, trivial, trivial, trivial, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by norm_num [moves]⟩, (Nat.add_le_add_right (Nat.add_le_add_right h _) _).trans (by norm_num [own, large])⟩,
    apart_bytes.choose_spec _ _ large_ok rfl⟩
theorem roomy : Roomy := by
  obtain ⟨a, b, c⟩ := bare_fits (n := 2 ^ 128 + 4 * 2 ^ 56) (by norm_num)
  refine ⟨large, bare, a, rfl, b, c, ?_, by norm_num [loss, large]⟩
  unfold addedTerm own secrets
  dsimp only [Gains.counted, large]
  norm_num
theorem runsCost : RunsCost := fun G V N n₀ M₀ S₀ n M adv h hn ha => by
  have h0 := h.2.1.2.2.2.2.1
  rw [min_eq_right hn] at h0
  have h1 : (128 * M : ℝ) ≤ G.maxRuns := by exact_mod_cast (by omega : 128 * M ≤ G.maxRuns)
  have h2 : (0 : ℝ) ≤ ∑ κ ∈ range G.maxKeys, (1.07 * adv κ ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) :=
    sum_nonneg fun κ _ => by have := Real.rpow_nonneg (ha κ) (511 / 512 : ℝ); positivity
  have h3 : (0 : ℝ) ≤ G.maxRuns / 2 ^ 329 := by positivity
  have h4 : (M / 2 ^ 162 : ℝ) ≤ G.maxRuns / 2 ^ 169 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  unfold loss; linarith
theorem roomyQuantum : RoomyQuantum := by
  have root {x : ℝ} {k : ℕ} (h : x ≤ (1 / 2 ^ k) ^ 2) : √x ≤ 1 / 2 ^ k := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  obtain ⟨a, b, c⟩ := bare_fits (n := 2 * (2 ^ 128 + 2 ^ 32 + 2 ^ 64) + 4 * 2 ^ 56) (by norm_num)
  refine ⟨large, bare, a, b, c, ?_, ?_⟩
  · unfold rootTerm own secrets
    dsimp only [Gains.quantum, Gains.under, large]
    refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (root (k := 130) ?_) zero_le_two) (by norm_num)) (root (k := 99) ?_ |>.trans_eq' rfl))
      (mul_le_mul_of_nonneg_left (root (k := 111) ?_) zero_le_two)) ?_ <;> norm_num
  · have : √(2 * (3 * (2 : ℝ) ^ 32 + 2 * 2 ^ 64) * (3 * 2 ^ 128 + 2 * 2 ^ 64)) ≤ 2 ^ 98 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have e (n : ℕ) : (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).collide (1 + 1) n (1 / 2 ^ 512) ≤
        (2 * 2 ^ 98 + n) ^ 2 * ((3 * 2 ^ 128 + 2 * 2 ^ 64 + n) * (1 / 2 ^ 512)) := by
      simp only [Gains.quantum, show max ((2 : ℝ) * 2 - 1) 0 = 3 by norm_num, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num, Nat.cast_pow]
      gcongr
    unfold addedTerm
    refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl (e _)) le_rfl) le_rfl) le_rfl) le_rfl) ?_
    unfold own secrets
    dsimp only [Gains.quantum, Gains.under, large]
    norm_num
end MoulinHelped.Sealed.OnBytes
