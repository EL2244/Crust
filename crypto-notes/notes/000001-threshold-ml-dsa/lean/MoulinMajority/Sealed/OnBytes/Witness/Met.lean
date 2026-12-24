import MoulinMajority.Sealed.OnBytes.Witness
import MoulinMajority.Sealed.Witness.Short
import MoulinMajority.Proof.ByteEncode
/-! # The premises can be met -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Witness Shared.Games Moulin.Proof
open MoulinMajority.Linking.Mch
open MoulinMajority.Sessions (types holding mine drive drive_calls isStart startsBatch Room share)
variable {G : Setup} {V : Type}
set_option exponentiation.threshold 2100

/-- Bytes in which each place of a key holds its own number. -/
theorem apart_bytes : ∃ y : Bytes, ∀ (G : Setup) (N : Setting G Unit), G.Ok → N.committee = y → N.Apart := by
  obtain ⟨n, hn⟩ : ∃ n, 3 + 1568 * 128 ≤ n := ⟨_, le_rfl⟩
  refine ⟨(List.range n).map fun k => .ofNat 256 ((k - 3) / 1568), fun G N hG e i hi j hj u => ?_⟩
  have at' (j : Party G) : (N.key j)[0]? = some (.ofNat 256 (G.point j - 1)) := by
    have := hG.1 j
    rw [Setting.key, e, List.getElem?_take_of_lt (by norm_num), List.getElem?_drop, List.getElem?_map, List.getElem?_range (by omega), Option.map_some]
    congr 2; omega
  have a := congrArg Fin.val (Option.some.inj ((at' i).symm.trans ((congrArg (·[0]?) u).trans (at' j))))
  have := hG.1 i; have := hG.1 j
  simp only [Fin.val_ofNat] at a
  exact (hG.2 N.home).1.injOn hi hj (by omega)
theorem met : Met := by
  obtain ⟨g, key, xs, z, home, len, no, st, m, all⟩ := Short.keys
  obtain ⟨numbered, apart⟩ := apart_bytes
  let N : Setting quad Unit := ⟨((fun _ => ((), fun k => decide (k = key))) <$> drive xs : Sessions.Moves _ _), fun _ _ => 3, 0, numbered, fun _ => []⟩
  let o : (z : Octet quad) → Octet.Ans quad z := fun | .inl z => g z | .inr (.inl f) => ofBytes f 0 | .inr (.inr x) => x.law.support_nonempty.some
  let kept := z.2.stored.filter fun y => decide (y.2.1 = key) && decide (y.2.1.committee = 0)
  have mk : key ∈ kept.map (·.2.1) := let ⟨v, u⟩ := all ⟨1, by decide⟩ (by rw [quad_on0]; decide)
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨u, by simp [home]⟩, rfl⟩
  have only (k) (u : k ∈ kept.map (·.2.1)) : k = key := by
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 u
    exact of_decide_eq_true (Bool.and_eq_true_iff.1 (List.mem_filter.1 my).2).1
  have lift {c : Move quad → Bool} {n} (h : Law.Calls c (drive xs) n) : Law.Calls c N.form.driver n :=
    Law.calls_map (p := N.driver) (f := fun r => (r.1, fun k => r.2 k && decide (k.committee = N.home))) |>.2 (Law.calls_map.2 h)
  have calls (c : Move quad → Bool) : Law.Calls c N.form.driver 108 := lift (Law.calls_mono (drive_calls c xs) (List.countP_le_length.trans len))
  refine ⟨quad, N, 108, 108, 3, o, ⟨quad_ok, ⟨lift (no ▸ drive_calls startsBatch xs), calls _, calls _,
      lift (Law.calls_mono (n := xs.countP isStart) (by convert drive_calls isStart xs using 2; rename_i x; cases x <;> rfl) st),
      by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves]⟩, by norm_num [own, quad]⟩, apart _ _ quad_ok rfl,
    ((kept.map (·.2.1), ()), fun i => ((mine kept i, fun _ => 0, 0), {}), ()), ?_, key, mk, ⟨.inl ⟨key, mk, rfl, fun k u _ => ?_⟩, fun h u => ?_⟩,
    (by decide : 0 < quad.f 0), by rw [show N.home = 0 from rfl, quad_on0, univ_inter]; rfl, fun j hj => ?_, ?_⟩
  · show _ ∈ (fixed o (Prog.via _ (_ >>= _))).support
    rw [Hop.via_bind, fixed_bind, Common.via_via, fixed_via _ g o fun _ => rfl]
    rw [show N.form.driver = (fun _ => ((), fun k => decide (k = key) && decide (k.committee = 0))) <$> drive xs from Functor.map_map (f := Prog _ _) .., Threshold.serve_map', fixed_map]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · rw [only k u]; exact ⟨rfl, Nat.le_add_right ..⟩
  · have T3 : (holding quad Unit N.level (kept.map (·.2.1)) key).com.T = 3 := rfl
    have bad (c) (u : ¬ (model N.form).Honest ⟨(kept.map (·.2.1), ()), quad.corrupt.toList.map .corrupt⟩ (holding quad Unit N.level (kept.map (·.2.1)) key) c) :
        c ∈ quad.corrupt := by
      by_contra n
      exact u ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, v, _⟩ => n (by cases e; simpa [Threshold.Log.Corrupt] using v)⟩
    obtain rfl : h = holding _ Unit N.level (kept.map (·.2.1)) key := by
      induction u with
      | first => rfl
      | next _ a ih =>
        subst ih
        obtain ⟨aux, a⟩ := a
        refine absurd (T3.symm.trans_le (le_trans a (card_le_card (t := quad.corrupt) fun c m => (mem_filter.1 m).2.elim ?_ (bad c)))) (by decide)
        rintro ⟨i, -, run, _, _, m⟩; simp at m
    exact ⟨(card_le_card (t := quad.corrupt) fun c m => bad c (mem_filter.1 m).2).trans_lt (by rw [T3]; decide),
      (card_le_card (t := quad.corrupt) fun c m => bad c (mem_filter.1 m).2).trans (by show _ ≤ _ - 1; rw [T3]; decide)⟩
  · obtain ⟨v, u⟩ := all j hj
    refine ⟨⟨(by rw [home] : quad.members 0 ⊆ quad.members key.committee), ⟨j, (mem_sdiff.1 hj).1⟩, ?_, le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩, rfl, (mem_sdiff.1 hj).1, ?_⟩
    · show 3 ≤ #(quad.members 0); rw [quad_on0]; decide
    · simp only [share, State.share, Task.parties, (mem_sdiff.1 hj).1, if_true, Option.isSome_map]
      exact List.find?_isSome.2 ⟨(j, key, v), List.mem_map.2 ⟨_, List.mem_filter.2 ⟨u, by simp [home]⟩, if_pos rfl⟩, by simp⟩
  · let zero : Bytes := List.ofFn (0 : Dig)
    let parts : List Bytes := [text "moulin-m-1", [2], [4], zero, [4, 1, 2, 3, 4], [], zero, text "sealed"]
    have named : N.task (kept.map (·.2.1)) parts = some (.batch (quad.members 0) key 4) := by
      obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨key, mk, by simp [N]⟩ : ((kept.map (·.2.1)).find? (N.name · = [])).isSome)
      cases only k (List.mem_of_find?_eq_some e)
      have S : ((quad.members 0).filter fun i => ([4, 1, 2, 3, 4] : Bytes).tail.contains (.ofNat 256 (quad.point i))) = quad.members 0 := by
        rw [quad_on0]; decide
      simp only [Setting.task, parts, e, show N.home = 0 from rfl, S, Option.bind_some]
      rw [if_pos ⟨trivial, by rw [quad_on0, show (univ : Finset (Party quad)).sort (· ≤ ·) = List.finRange 4 from Fin.sort_univ 4]; decide +kernel⟩]
      rfl
    refine ⟨encode parts, parts, named, ?_⟩
    have : decodeParts (encode parts) = some parts := Byte.decode_encode _ (lt_of_lt_of_le (b := 2 ^ 10) (by decide +kernel) (by norm_num))
    simp only [Setting.order, this, Option.bind_some, named, Option.map_some]
    show PMF.pure (if _ then _ else _) = _
    rw [if_pos ⟨rfl, rfl⟩, if_pos (show Task.slots _ = 0 from rfl), show ((0 : Fin (2 ^ 64)) : ℕ) + 2 ^ 64 * 2 = 2 ^ 65 by simp]

/-- One committee of 128 parties with the largest caps. -/
def large : Setup := ⟨128, 2 ^ 64, 1, 2 ^ 64, 1, 2 ^ 64, ∅, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32⟩
theorem large_all : large.members 0 = univ := by ext j; simp [Setup.members, large]
theorem large_ok : large.Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left .., j.2⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, (card_le_card inter_subset_right).trans (Nat.zero_le _), ?_⟩⟩
  by_cases h : ρ = 0
  · exact .inr ⟨le_rfl, by rw [h, large_all, card_univ, Fintype.card_fin]; exact (by decide : 3 ≤ 128), rfl⟩
  · exact .inl (eq_empty_of_forall_notMem fun j hj => h (mem_filter.1 hj).2.symm)
def bare : Setting large Unit := ⟨.ret ((), fun _ => false), fun _ _ => 3, 0, apart_bytes.choose, fun _ => []⟩
theorem bare_fits {n : ℕ} (h : n ≤ 2 ^ 200) : #(large.members bare.home) = 128 ∧ Fits bare.form 0 0 0 n (2 ^ 56) ∧ bare.Apart :=
  ⟨by rw [show bare.home = 0 from rfl, large_all, card_univ, Fintype.card_fin]; rfl, ⟨large_ok, ⟨trivial, trivial, trivial, trivial, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by norm_num [moves]⟩, (Nat.add_le_add_right (Nat.add_le_add_right h _) _).trans (by norm_num [own, large])⟩,
    apart_bytes.choose_spec _ _ large_ok rfl⟩
theorem roomy : Roomy := by
  obtain ⟨a, b, c⟩ := bare_fits (n := 2 ^ 128 + 4 * 2 ^ 56) (by norm_num)
  refine ⟨large, bare, a, b, c, ?_⟩
  unfold addedTerm own secrets
  dsimp only [Gains.counted, large]
  norm_num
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
    refine le_trans (add_le_add (add_le_add (add_le_add le_rfl (e _)) le_rfl) le_rfl) ?_
    unfold own secrets
    dsimp only [Gains.quantum, Gains.under, large]
    norm_num
end MoulinMajority.Sealed.OnBytes
