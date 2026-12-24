import MoulinHelped.Adaptive.Witness.ReshareKey
import MoulinHelped.Adaptive.Witness.ReshareTest
import MoulinHelped.Adaptive.Witness.ReshareWalk
import MoulinHelped.Witness.Fast.HandEarly
/-! # A resharing from T parties in the static game, with no name in its last state -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Witness.Handover
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.More MoulinHelped.Fast.Witness
open Moulin.Proof.Box (Ora)
open Moulin.Engine (nth)

/-- Two committees of three parties with T = 2 and f = 1. -/
abbrev pair : Setup := ⟨6, 64, 64, 64, 64, 32, ∅, fun j => j.val / 3, fun j => j.val % 3 + 1, fun _ => 2, fun _ => .c32, fun _ => 1⟩
theorem pair_ok : pair.Ok := ⟨duoH_ok.1, fun ρ => ⟨(duoH_ok.2 ρ).1, by simp, (duoH_ok.2 ρ).2.2⟩⟩
theorem pair_inj (ρ : ℕ) {s : Finset (Party pair)} (h : s ⊆ pair.members ρ) : Set.InjOn pair.point s := (duoH_inj ρ).mono h
theorem pair_le (a : Party pair) : pair.point a ≤ 128 := (pair_ok.1 a).2
/-- The two old parties, and all parties of the resharing. -/
def olds : Finset (Party pair) := {0, 1}
def all5 : Finset (Party pair) := olds ∪ pair.members 1
theorem apart : ∀ i ∈ olds, i ∉ pair.members 1 := by decide
abbrev tk (key : KeyInfo) : Task pair := .reshare olds key 1
def said (n : ℕ) : Broadcast pair := if n = 0 then { nonces := fun j => if j ∈ all5 then .inl (numberedS all5 3 j) else .inr 0 } else {}
/-- The kept values: 0 but for the multiplier and the coin of the tag test, which are 1. -/
def ones : Vals := cat (5912, 2608) 0 fun k =>
  (if k / 8 = 3 ∨ k / 8 = 7 then (narrow 1 (k % 8)).1 else 0, if k / 16 = 3 ∨ k / 16 = 7 then (narrow 1 (k % 16)).2 else 0)
def T₁ : Table pair := fun i _ u => if i = 0 ∧ u = .point true then fun k => ones k else 0
def flatU : OutputShares := Pi.single .tagTest (skip (5912, 2608) (cut (5976, 2736) ones))
theorem flat_U : Flat flatU := by
  have h (k : ℕ) (hk : k < 8) : element (flatU .tagTest) k = if k = 3 ∨ k = 7 then 1 else 0 := by
    rw [flatU, Pi.single_eq_same, element]
    split_ifs with u
    · rw [← wide_narrow 1]
      refine wide_ext (fun c hc => ?_) fun c hc => ?_ <;> simp only [skip, cut, ones, cat]
      · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), show (5912 + (8 * k + c) - 5912) % 8 = c by omega]
      · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), show (2608 + (16 * k + c) - 2608) % 16 = c by omega]
    · refine Prod.ext (wide_fst_zero.2 fun c hc => ?_) (wide_snd_zero.2 fun c hc => ?_) <;> simp only [skip, cut, ones, cat]
      · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
      · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨Pi.single_eq_of_ne (show Output.keyMask ≠ .tagTest from nofun) _, fun k hk => ?_, by rw [h 3 (by omega)]; rfl, by rw [h 7 (by omega)]; rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rw [h k (by omega), if_neg (by omega)]
variable {g : Oracles} {key : KeyInfo} (δ : Row → ℕ → Pair)
theorem dealt {i : Party pair} (hi : i ∈ olds) {o : PartyState pair} (ho : o.streams = fun l => (T₁ i l, T₁ l i)) (x : ℕ) :
    o.curve (tk key) i true x = if i = 0 then nth fun k : Fin (2 ^ 21) => ones k else 0 := by
  have s : ((tk key).seeded true i).toFinset ⊆ pair.members 1 ∧ ((tk key).seeded true i).toFinset.Nonempty := by
    show ((((if i ∈ (if pair.members 1 = ∅ then olds else pair.members 1).sort (· ≤ ·) then olds.sort (· ≤ ·) else
      (if pair.members 1 = ∅ then olds else pair.members 1).sort (· ≤ ·)).rotate ((olds.sort (· ≤ ·)).idxOf i + 1)).take (1 + 1)).toFinset ⊆ _) ∧
      (((if i ∈ (if pair.members 1 = ∅ then olds else pair.members 1).sort (· ≤ ·) then olds.sort (· ≤ ·) else
      (if pair.members 1 = ∅ then olds else pair.members 1).sort (· ≤ ·)).rotate ((olds.sort (· ≤ ·)).idxOf i + 1)).take (1 + 1)).toFinset.Nonempty
    rw [if_neg (by decide : pair.members 1 ≠ ∅), if_neg (by rw [mem_sort]; exact apart i hi)]
    refine ⟨fun a m => (mem_sort _).1 (List.mem_rotate.1 (List.mem_of_mem_take (List.mem_toFinset.1 m))), List.toFinset_nonempty_iff _ |>.2 fun e => ?_⟩
    have := congrArg List.length e
    rw [List.length_take, List.length_rotate, length_sort] at this
    exact absurd this (by decide)
  rw [PartyState.curve, ho]
  refine Eq.trans ?_ (through_const (pair_inj 1 s.1) (fun a _ => pair_le a) s.2 _ x)
  refine congrArg (through _ _ · x) (funext fun l => ?_)
  simp only [T₁, and_true]
  split_ifs
  exacts [rfl, nth_zero']
theorem nth_ones {n : ℕ} (h : n < 5976) : nth (fun k : Fin (2 ^ 21) => ones k) n = ones n := dif_pos (by omega)
theorem width_one : (tk key).width = 1 := by show (olds.sort (· ≤ ·)).length - 1 = 1; rw [length_sort]; rfl
theorem points_new {j : Party pair} (hj : j ∈ pair.members 1) : (tk key).plan.points (tk key) j (own' (tk key) T₁ δ j) true = cut (5976, 2736) ones := by
  have hd : (tk key).dealers.toFinset = olds := sort_toFinset _ _
  have got (i) (hi : i ∈ olds) : cut (5976, 2736) (if i = j then (own' (tk key) T₁ δ j).curve (tk key) j true (pair.point j)
      else if (tk key).Unseeded true i j then (own' (tk key) T₁ δ j).received true i - nth (((own' (tk key) T₁ δ j).streams i).2 (.deal true))
      else nth (((own' (tk key) T₁ δ j).streams i).2 (.point true))) = cut (5976, 2736) (if i = 0 then ones else 0) := by
    have c : cut (5976, 2736) (if i = 0 then nth fun k : Fin (2 ^ 21) => ones k else 0) = cut (5976, 2736) (if i = 0 then ones else 0) := by
      split_ifs
      · funext n; simp only [cut]; ext <;> dsimp only <;> split_ifs <;> first | rfl | rw [nth_ones (by omega)]
      · rfl
    rw [if_neg fun e : i = j => apart i hi (e ▸ hj), ← c]
    split_ifs with u z z
    all_goals simp only [own', ownOf, Plan.entry, *, if_true, T₁, reduceCtorEq, and_false, if_false, nth_zero', sub_zero, add_zero, true_and, false_and]
    · rw [dealt (key := key) (i := 0) (by decide) rfl, if_pos rfl, width_one, if_pos (z ▸ u), show Plan.count (tk key) (tk key).plan true = (5976, 2736) from rfl, cut_cut]
      simp [Check.ceilDiv]
    · rw [dealt (key := key) hi rfl, if_neg z, cut_zero']
  rw [Plan.points, if_pos (by simpa [Task.dealtTo, Task.receivers, (by decide : pair.members 1 ≠ ∅)] using hj), Plan.outputs, hd, width_one]
  simp only [Nat.mod_one, pow_zero, one_mul, Nat.div_one]
  have e := sum_congr rfl got
  rw [show olds = {0, 1} from rfl, sum_pair (by decide), sum_pair (by decide), if_pos rfl, if_neg (by decide : (1 : Party pair) ≠ 0), cut_zero', add_zero] at e
  rw [← e]
  exact (congrArg (cut _) (funext fun n => sum_pair (by decide : (0 : Party pair) ≠ 1))).trans (map_add (cutL (5976, 2736)) _ _)
theorem part_old {i : Party pair} (hi : i ∈ olds) {o : PartyState pair} (ho : o.streams = fun l => (T₁ i l, T₁ l i)) :
    cut (5912, 2608) (padOver i olds o.streams .online - (tk key).plan.outputs (tk key) true [i] fun _ => o.curve (tk key) i true 0) = 0 := by
  rw [padOver_late i _ _ fun l => by simp [ho, T₁], dealt hi ho, Plan.outputs, width_one]
  funext n
  simp only [cut, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, sum_singleton, Nat.mod_one, pow_zero, one_mul, Nat.div_one, zero_sub, Pi.neg_apply,
    Prod.fst_neg, Prod.snd_neg, Pi.zero_apply]
  ext <;> dsimp only <;> split_ifs <;> first | rfl | exact neg_zero | (rw [nth_ones (by omega)]; simp [ones, cat, *])
theorem own_eq (P : List (SessionId pair × (Party pair → OutputShares))) (hP : ∀ y ∈ P, y.2 = 0) (s : State pair) {j : Party pair} (hj : j ∈ all5) :
    handOwn T₁ δ said olds key 1 P 2 (fun _ => handKept (tk key)) s j = if j ∈ olds then Pi.single .key ((s.share (tk key) j).getD 0) else flatU := by
  have ho : ownT T₁ (runAt (tk key) T₁ δ said (2 + 1) j) = own' (tk key) T₁ δ j := own_ge_two (tk key) T₁ δ said rfl (by norm_num) j
  have hv := passed_zero hP (rid₀ (tk key) T₁ δ said)
  funext x
  simp only [handOwn, handKeep, entryAt, ho, hv, Pi.zero_apply, add_zero]
  by_cases u : j ∈ olds
  · have := part_old (key := key) u (o := own' (tk key) T₁ δ j) rfl
    have n : j ∉ (tk key).receivers := apart j u
    cases x <;> simp [u, handKept, Task.padSet, n, Task.parties, Task.holders]
    exact this
  · have m : j ∈ pair.members 1 := (mem_union.1 hj).resolve_left u
    have z : cut (5912, 2608) (cut (5976, 2736) ones) = 0 := by
      rw [cut_cut]; exact (cut_cat _ _ _).trans (cut_zero' _)
    have p : padOver j ((tk key).padSet j) (own' (tk key) T₁ δ j).streams .online = 0 := padOver_late j _ _ fun l => by simp [own', ownOf, T₁]
    cases x <;> simp [u, handKept, points_new δ m, flatU, z, p]
theorem runAt_open {G : Setup} (t : Task G) (T δ r) (j : Party G) : ∀ n, (∀ m ≤ n, ∃ o k, after t j (L t T δ r m) = .send o k) → (runAt t T δ r n j).result = none
  | 0, _ => by simp only [runAt]; split <;> rfl
  | n + 1, h => by
    obtain ⟨o, k, e⟩ := h _ le_rfl
    simp only [runAt, e]; exact runAt_open t T δ r j n fun m hm => h m (by omega)
/-- The first message of each party after the commit point. -/
def firstSum (c : ℕ → Vals) (j : Party pair) : Vals := if j ∈ olds then cut (5912, 2608) (weightIn olds j • curve 1 c (pair.point j)) else 0
theorem first_sums (c : ℕ → Vals) : ∑ j ∈ olds, firstSum c j = cut (5912, 2608) (c 0) := by
  have h0 : ∑ j ∈ olds, weight pair.point olds j 0 • curve 1 c (pair.point j) = c 0 :=
    (through_curve (pair_inj 0 (by decide)) (fun a _ => pair_le a) (by decide) c 0).trans (by simp [curve, sum_range_succ'])
  rw [← h0]
  exact (sum_congr rfl fun j hj => by simp only [firstSum, weightIn, if_pos hj]; rfl).trans (map_sum (cutL (5912, 2608)) _ _).symm

/-- Run number c of new party i waits for the last list of the test on the sum d, with the entries l. -/
def Last (s : State pair) (key' : KeyInfo) (D : Transcript pair) (d : Vals) (i : Party pair) : Prop := let l := narrow (tagGap 1 d)
  ∃ (c : ℕ) (a : _) (f : _) (b : _) (k : _), s.runs[c]? = some a ∧ a.party = i ∧ a.transcript = D ∧ a.log.length = 5 ∧ a.result = none ∧ a.wait = some k ∧
    a.log.head? = some (f, b) ∧ (b.entry = fun _ => l) ∧ f.echo = pair.members 1 ∧ f.spread = false ∧ (i, D, fun _ => l) ∈ s.tags ∧
    ∀ r v, (∀ i ∈ pair.members 1, v i = l) →
      if tagGap 1 d = 0 then ∃ sh f' k', k r v = .ask (.store key' sh) (fun _ => .send f' k') ∧ sh a.own.2 = d else k r v = .fail
/-- The resharing, cut after round n (w₁) and after the first messages past the commit point (w', s₁), and what can follow. -/
structure Cut (g : Oracles) (key : KeyInfo) (c : ℕ → Vals) (n : ℕ) (s : State pair) (w w₁ w' : World pair) (s₁ : State pair) (no : ℕ)
    (I : SessionId pair) (D₀ : Transcript pair) : Prop where
  before : ∃ ys, PathN g (w, (s, false)) ys (w₁, (s, false))
  after : ∃ zs, PathN g (w₁, (s, false)) zs (w', (s₁, false))
  len : w₁.runs.length = 8 ∧ w'.runs.length = 8
  same : w₁.committed = w.committed
  table : w₁.tables.lookup I = some T₁ ∧ I.1 = tk key
  named : (∀ b ∈ w₁.runs, b.own.1.named = fun _ => none) ∧ ∀ b ∈ w'.runs, b.own.1.named = fun _ => none
  waits : ∀ j ∈ all5, ∃ a, w₁.runs[numberedS all5 3 j]? = some a ∧ a.party = j ∧ a.transcript.sid = some I ∧
    a.transcript.past.length = n ∧ a.wait.isSome ∧ a.result = none
  number : (w'.committed.map (·.1))[no]? = some I
  passed : ∀ j ∈ all5, ∃ a, w'.runs[numberedS all5 3 j]? = some a ∧ a.party = j ∧ a.transcript.sid = some I ∧ a.result.isSome
  fast : s₁.fast = s.fast
  sid : D₀.sid = some I
  first : ∀ j ∈ all5, ∃ a ∈ s₁.runs, a.party = j ∧ a.transcript = D₀ ∧ a.log.map (·.2.sum) = [firstSum c j]
  ends : ∃ zs s₂, PathN g (w', (s₁, false)) zs (w', (s₂, false)) ∧ (∀ j ∈ pair.members 1, (j, { key with runNo := no, committee := 1 }) ∈ s₂.reports ∧
    (j, { key with runNo := no, committee := 1 }, cut (5912, 2608) (c 0)) ∈ s₂.stored) ∧
    ∀ j ∈ all5, ∃ a ∈ s₂.runs, a.party = j ∧ a.transcript.task = tk key ∧ a.own.1 = no
  test : ∀ e, cut (5912, 2608) e = e → ∃ zs s₂ D, PathN g (w', (s₁, false)) zs (w', (s₂, false)) ∧ s₂.stored = s.stored ∧ D.past.drop 4 = D₀.past ∧
    (∃ r ∈ D.past[3]?, r.sum = cut (5912, 2608) (c 0) + e) ∧
    ∀ i ∈ pair.members 1, Last s₂ { key with runNo := no, committee := 1 } D (cut (5912, 2608) (c 0) + e) i
theorem handed {k : Pair} {c : ℕ → Vals} {w : World pair} {s : State pair} (hk : Made g 0 k key c w s) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2) :
    ∃ w₁ w' s₁ no I D₀, Cut g key c n s w w₁ w' s₁ no I D₀ := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hne : pair.members 1 ≠ ∅ := by decide
  have hlen : w.runs.length = 3 := hk.len.trans (by decide)
  have five : #all5 = 5 := by decide
  have hS : all5.Nonempty := ⟨0, by decide⟩
  have out (j) (_ : j ∈ all5) : j ∉ pair.corrupt := notMem_empty j
  have ht : (tk key).Ok := ⟨by show olds ⊆ pair.members key.committee; rw [hk.home]; decide, ⟨0, (by decide : (0 : Party pair) ∈ olds)⟩, (by decide : 2 ≤ #olds),
    by rw [hk.home]; decide, rfl, nonempty_iff_ne_empty.2 hne⟩
  have share (j) (hj : j ∈ olds) : s.share (tk key) j = some (curve 1 c (pair.point j)) := by
    rw [State.share, if_pos (show j ∈ (tk key).parties from hj)]
    cases hf : s.stored.find? fun y => y.1 = j ∧ y.2.1 = key with
    | none => simpa using List.find?_eq_none.1 hf _ (hk.held j ((by decide : olds ⊆ pair.members 0) hj)).2
    | some y =>
      have hy := List.find?_some hf
      simp only [decide_eq_true_eq] at hy
      rw [← hy.1]; exact congrArg some (hk.only y (List.mem_of_find?_eq_some hf)).2
  have hs : ∀ j ∈ ((tk key).parties ∪ (tk key).receivers) \ pair.corrupt, (later pair g).takes (tk key) j (s, false) = true := fun j _ => by
    show (s.share (tk key) j).isSome = true
    by_cases hj : j ∈ olds
    · rw [share j hj]; rfl
    · rw [State.share, if_neg (show j ∉ (tk key).parties from hj)]; rfl
  have hun : w.tables.lookup (rid₀ (tk key) T₁ δ said) = none := by
    obtain ⟨xs, hp⟩ := hk.path
    refine lookup_none_of (α := SessionId pair) (β := Table pair) fun p m hpe => ?_
    obtain ⟨a, ha, hrid⟩ := tables_runs hp.1 p.1 (List.mem_map_of_mem m)
    rw [hpe] at hrid
    obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 hrid
    have := congrArg Prod.fst hx
    simp only [rid₀, (hk.runs a ha).1] at this
    cases this
  have done (j) : after (tk key) j (L (tk key) T₁ δ said 3) = .done (handKept (tk key)) := after_three_hand (tk key) hne T₁ δ said j
  have calm : CalmS (tk key) T₁ δ said all5 3 := calmS_of_first (tk key) T₁ δ said hne _ (fun j _ => done j) fun m hm j _ κ' h => by
    interval_cases m
    · obtain ⟨k, hk'⟩ := after_zero (tk key) T₁ δ said j; rw [hk'] at h; cases h
    · obtain ⟨k, hk'⟩ := after_one (tk key) T₁ δ said j; rw [hk'] at h; cases h
    · obtain ⟨m, k, hk'⟩ := (hand_after_gen olds key 1 hne T₁ δ said j).1; rw [hk'] at h; cases h
  obtain ⟨w₀, hp₀, hr₀, -, htb₀, hpa₀⟩ := startsS g (tk key) T₁ δ said pins hδ ht (s, false) hs (all5.sort (· ≤ ·)) w (sort_nodup _ _)
    (fun j m => mem_sdiff.2 ⟨(mem_sort _).1 m, notMem_empty j⟩) (by rw [length_sort, hlen, five]; decide) fun j _ _ => by
      rw [List.countP_eq_zero.2 (fun a ha => by simp [(hk.runs a ha).1, Task.cap])]
      simp [Task.cap]
  have l₀ : w₀.runs.length = 8 := by rw [hr₀, List.length_append, List.length_map, length_sort, hlen, five]
  have hw₀ := first_halfS (tk key) T₁ δ said all5 w w₀ hr₀ (fun b hb i _ => (hk.runs b hb).2.2 i) (by rw [htb₀]; exact hun)
  rw [hlen] at hw₀
  have fly (m) (hm : m < 2) (j) (hj : j ∈ all5) : ∃ m' k', after (tk key) j (L (tk key) T₁ δ said (m + 1)) = .send m' k' := by
    obtain ⟨m', k', h, -⟩ := calm.fly (m + 1) (by omega) j hj; exact ⟨m', k', h⟩
  obtain ⟨y₁, w₁, hp₁, hw₁, l₁, q₁⟩ := rounds g (tk key) T₁ δ said all5 hδ out _ (numberedS_inj all5 3) hS calm (s, false) n 0 w₀
    (by omega) hw₀ (fun m _ h => fly m (by omega)) fun _ _ j hj => ⟨by simp [said, hj], fun j' i hi => by
      simp only [said, if_true] at hi
      split_ifs at hi with u
      cases hi
      have := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 u)
      rw [length_sort, five] at this; simp only [numberedS, l₀]; omega⟩
  rw [zero_add] at hw₁
  obtain ⟨y₂, w₂, hp₂, hw₂, l₂, q₂⟩ := rounds g (tk key) T₁ δ said all5 hδ out _ (numberedS_inj all5 3) hS calm (s, false) (2 - n) n w₁
    (by omega) hw₁ (fun m _ h => fly m (by omega)) fun h => absurd h (by omega)
  rw [show n + (2 - n) = 2 by omega] at hw₂
  obtain ⟨y₃, w', hp₃, hw', l₃, q₃⟩ := passes g (tk key) T₁ δ said all5 hδ out _ (numberedS_inj all5 3) (N := 3) (n := 2) (by omega) (by omega) calm
    (fun _ => handKept (tk key)) false (all5.sort (· ≤ ·)) ∅ w₂ s _ (sort_nodup _ _) (fun j m => ⟨(mem_sort _).1 m, notMem_empty _⟩) hw₂ (fun j _ => done j)
    (by rw [q₂, q₁, hpa₀]; exact enters_hand g T₁ δ said olds key 1 w.committed 2 _ s (all5.sort (· ≤ ·)) s rfl)
  rw [if_neg (List.ne_nil_of_mem ((mem_sort _).2 (by decide : (0 : Party pair) ∈ all5))), q₂, q₁, hpa₀] at q₃
  replace hw' : HalfS (tk key) T₁ δ said all5 (numberedS all5 3) 2 all5 w' := by simpa using hw'
  obtain ⟨no, hno⟩ : ∃ no, handNo T₁ δ said olds key 1 w.committed 2 (fun _ => handKept (tk key)) = fun _ => no := ⟨_, rfl⟩
  have num' : (w'.committed.map (·.1))[no]? = some (rid₀ (tk key) T₁ δ said) := by
    rw [q₃, ← congrFun hno 0]
    refine List.getElem?_idxOf ?_
    unfold passedAfter
    split
    · rename_i u
      obtain ⟨v, u⟩ := Option.isSome_iff_exists.1 u
      exact List.mem_map.2 ⟨_, lookup_mem u, rfl⟩
    · simp
  have hq : handQ₀ T₁ δ said olds key 1 w.committed 2 (fun _ => handKept (tk key)) = fun j => (fun _ => none) <$> resharing (tk key) j key 1 no :=
    funext fun j => by rw [handQ₀, hno]; rfl
  have hown := fun j => own_eq (key := key) δ w.committed hk.passed.2 s (j := j)
  have half := fun own h => lhalf_zero_hand g T₁ δ said olds key 1 all5 (pair.members 1) subset_union_right w.committed 2 (fun _ => handKept (tk key)) s
    { s with runs := s.runs ++ ((all5.sort (· ≤ ·)).map (handRun0 T₁ δ said olds key 1 w.committed 2 (fun _ => handKept (tk key)) s)) } s.runs.length rfl rfl (own := own) h
  rw [hno, hq] at half
  have run0 (j) (hj : j ∈ all5) : let a := handRun0 T₁ δ said olds key 1 w.committed 2 (fun _ => handKept (tk key)) s j
      a.party = j ∧ a.transcript = D (tk key) T₁ δ said 3 ∧ a.own.1 = no ∧ a.log.map (·.2.sum) = [firstSum c j] := by
    refine ⟨rfl, rfl, congrFun hno j, congrArg (fun v => [v]) ?_⟩
    show ((sent0 (tk key) 1 j).body (handOwn T₁ δ said olds key 1 w.committed 2 (fun _ => handKept (tk key)) s j)).sum = _
    rw [hown j hj, firstSum]
    by_cases u : j ∈ olds
    · simp [sent0, u, share j u, Task.parties]
    · have z := flat_U.zero
      simp only [sent0, Task.parties, if_neg u, triples, z 0 (by simp), z 2 (by simp), z 4 (by simp), z 5 (by simp), zero_mul, mul_zero, sub_zero, narrow_zero,
        cat_zero, smul_zero, show flatU .pad = 0 from Pi.single_eq_of_ne (show Output.pad ≠ .tagTest from nofun) _, add_zero, cut_zero']
  have at0 (j) (hj : j ∈ all5) : (s.runs ++ (all5.sort (· ≤ ·)).map (handRun0 T₁ δ said olds key 1 w.committed 2 (fun _ => handKept (tk key)) s))[
      numberedS all5 s.runs.length j]? = some (handRun0 T₁ δ said olds key 1 w.committed 2 (fun _ => handKept (tk key)) s j) := by
    simp only [numberedS]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_idxOf ((mem_sort _).2 hj)]; rfl
  have inj : Set.InjOn (numberedS all5 s.runs.length) (pair.members 1 : Finset _) := (numberedS_inj all5 _).mono (coe_subset.2 subset_union_right)
  have test (e : Vals) (he : cut (5912, 2608) e = e) : ∃ own : Party pair → OutputShares, (∀ j ∈ pair.members 1, own j = flatU) ∧
      ∑ j ∈ olds, ((sent0 (tk key) 1 j).body (own j)).sum = cut (5912, 2608) (c 0) + e := by
    refine ⟨fun j => if j ∈ olds then Pi.single .key (curve 1 c (pair.point j)) + Pi.single .pad (if j = 0 then e else 0) else flatU,
      fun j hj => if_neg fun u => apart j u hj, ?_⟩
    have : ∑ j ∈ olds, cut (5912, 2608) (if j = 0 then e else 0) = e := by
      rw [olds, sum_pair (by decide), if_pos rfl, if_neg (by decide), cut_zero', add_zero, he]
    refine Eq.trans (sum_congr rfl fun j u => ?_) (sum_add_distrib.trans (congrArg₂ (· + ·) (first_sums c) this))
    simp only [sent0, Task.parties, if_pos u, firstSum, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (show Output.key ≠ .pad from nofun),
      Pi.single_eq_of_ne (show Output.pad ≠ .key from nofun), add_zero, zero_add]
    exact map_add (cutL _) _ _
  have fixed' (e : Vals) (he : cut (5912, 2608) e = e) : cut (5912, 2608) (cut (5912, 2608) (c 0) + e) = cut (5912, 2608) (c 0) + e :=
    (map_add (cutL _) _ _).trans (by rw [cutL_apply, cutL_apply, cut_cut, he]; rfl)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨w₁, w', _, no, _, D (tk key) T₁ δ said 3, ⟨_, PathN.append g ⟨hp₀, quiet_map⟩ hp₁⟩, ⟨_, PathN.append g hp₂ hp₃⟩,
    ⟨l₁.trans l₀, l₃.trans (l₂.trans (l₁.trans l₀))⟩, q₁.trans hpa₀, ⟨hw₁.table (.inl h1), rfl⟩,
    ⟨fun b hb => funext fun i => hw₁.named b hb i (notMem_empty i), fun b hb => funext fun i => hw'.named b hb i (notMem_empty i)⟩,
    fun j hj => ?_, num', fun j hj => ?_, rfl, D_rid .., fun j hj => ⟨_, List.mem_of_getElem? (at0 j hj), (run0 j hj).1, (run0 j hj).2.1, (run0 j hj).2.2.2⟩, ?_, fun e he => ?_⟩
  · obtain ⟨o, k, e, -⟩ := calm.fly (m + 1) (by omega) j hj
    refine ⟨_, hw₁.runs j hj, ?_⟩
    rw [if_neg (notMem_empty _)]
    exact ⟨runAt_seat .., by rw [runAt_dg, D_rid], runAt_len .., by rw [(runAt_wait _ _ _ _ e nofun).1]; rfl,
      runAt_open _ _ _ _ _ _ fun i hi => let ⟨o, k, u, _⟩ := calm.fly i (by omega) j hj; ⟨o, k, u⟩⟩
  · refine ⟨_, hw'.runs j hj, ?_⟩
    rw [if_pos hj]
    exact ⟨runAt_seat .., by rw [runAt_dg, D_rid], by rw [runAt_kept (done j)]; rfl⟩
  · obtain ⟨own, ho, hd⟩ := test 0 (cut_zero' _)
    obtain ⟨-, h⟩ := test_rounds g olds key 1 own no hne (pair_inj 1 subset_rfl) (fun a _ => pair_le a) (by decide) flat_U ho
    rw [hd, add_zero, cut_cut, min_self, min_self] at h
    have gap : tagGap 1 (cut (5912, 2608) (c 0)) = 0 := TrueTags.gap (by rw [hk.zero.2.eq]; exact (withTags_parts _ _ _).2.2.2.2.2) _
    obtain ⟨zs, s₂, hp, hs₂, keep, -⟩ := late_rounds g (tk key) (pair.members 1) own (fun _ => no) (D (tk key) T₁ δ said 3) _ _ inj
      (calm_hand g own olds key 1 no hne le_rfl fun n hn j hj => if u : n < 5 then ((h j hj).1 n u).1 else (show n = 5 by omega) ▸ ((h j hj).2.2 gap).1)
      w' false 6 0 _ le_rfl (half own fun j hj => by rw [ho j hj, hown j (mem_union_right _ hj), if_neg fun u => apart j u hj])
    refine ⟨zs, s₂, hp, fun j hj => ⟨hs₂.reports j hj 6 (by simp) _ (by rw [((h j hj).2.2 gap).2.2]; exact List.mem_singleton_self _), ?_⟩, fun j hj => ?_⟩
    · have := hs₂.recs j hj 5 (by simp) _ _ (by rw [((h j hj).2.2 gap).2.1]; exact List.mem_singleton_self _)
      rwa [heldH, ho j hj, flat_U.mask, zero_add, cut_cut, min_self, min_self] at this
    · by_cases u : j ∈ pair.members 1
      · exact ⟨_, List.mem_of_getElem? (hs₂.runs j u), (lrunS_seat ..).1, (lrunS_seat ..).2, lrun_noS ..⟩
      · refine ⟨_, List.mem_of_getElem? ((keep _ fun i hi e => u ?_).trans (at0 j hj)), (run0 j hj).1, by rw [(run0 j hj).2.1]; rfl, (run0 j hj).2.2.1⟩
        exact numberedS_inj all5 _ hj (mem_union_right _ hi) e ▸ hi
  · obtain ⟨own, ho, hd⟩ := test e he
    obtain ⟨d0, h⟩ := test_rounds g olds key 1 own no hne (pair_inj 1 subset_rfl) (fun a _ => pair_le a) (by decide) flat_U ho
    rw [hd] at d0
    rw [hd, fixed' e he] at h
    obtain ⟨zs, s₂, hp, hs₂, -, st⟩ := late_rounds g (tk key) (pair.members 1) own (fun _ => no) (D (tk key) T₁ δ said 3) _ _ inj
      (calm_hand g own olds key 1 no hne (M := 5) (by omega) fun n hn j hj => ((h j hj).1 n hn).1)
      w' false 4 0 _ (by omega) (half own fun j hj => by rw [ho j hj, hown j (mem_union_right _ hj), if_neg fun u => apart j u hj])
    refine ⟨zs, s₂, _, hp, st fun m hm j hj => ((h j hj).1 m (by omega)).2, (rfl : (DlS g (tk key) (pair.members 1) own (D (tk key) T₁ δ said 3) _ 4).past.drop 4 = _),
      ⟨_, rfl, d0⟩, fun i hi => ?_⟩
    obtain ⟨f, k, hf, echo, spread, entry, last⟩ := (h i hi).2.1
    have fl := lrun_flyS g (tk key) (pair.members 1) own (fun _ => no) (D (tk key) T₁ δ said 3) _ hf
    have ln := lrun_len g (tk key) (pair.members 1) own (fun _ => no) (D (tk key) T₁ δ said 3) _ hf
    have ow := lrun_ownS_fly g (tk key) (pair.members 1) own (fun _ => no) (D (tk key) T₁ δ said 3) _ hf
    rw [← ho i hi] at entry
    refine ⟨_, _, f, _, k, by simpa using hs₂.runs i hi, (lrun_seatS ..).1, (lrun_seatS ..).2, ln.1, ln.2, fl.1, fl.2, entry, echo, spread,
      entry ▸ hs₂.tags i hi 4 (by simp) f k hf (echo ▸ hi), fun r v hv => ?_⟩
    have := last r v hv
    split_ifs at this ⊢
    · obtain ⟨k', u⟩ := this
      exact ⟨_, _, k', served_store g u, by rw [ow, heldH]; dsimp only; rw [ho i hi, flat_U.mask, zero_add, fixed' e he]⟩
    · exact served_stop g this
end MoulinHelped.Witness.Handover
