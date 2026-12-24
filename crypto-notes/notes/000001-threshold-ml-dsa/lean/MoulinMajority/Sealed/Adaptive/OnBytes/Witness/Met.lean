import MoulinMajority.Sealed.Adaptive.OnBytes.Witness.Keeps
import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.Games
/-! # The premises can be met, the goals can be reached, and the bound on falls is needed -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Witness
open Classical Finset Common Common.Threshold Common.Hop
open Function hiding eval
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Witness (Path script large afterAll afterAll_falls afterAll_stored path_falls large_bears large_fit)
open MoulinMajority.Adaptive.Witness.Won (script_calls script_falls script_moves)
open MoulinMajority.Adaptive.Sealed.Witness (key_path script_none script_mem share_of calls_any mem_mine one_call joined_curve share_own place_of)
open MoulinMajority.Witness.Keyed (s₁)
open Moulin.Proof.Box (Finds)
variable {G : Setup} {V α β : Type} {N : Setting G V} {o : Tables G}
set_option exponentiation.threshold 2100

/-! ## The premises at 128 parties -/
theorem form_calls {c n} (h : Law.Calls c N.driver n) : Law.Calls c N.form.driver n :=
  (Law.calls_map (p := N.driver) (f := fun r => (r.1, fun k => r.2 k && decide (k.committee = N.home)))).2 h
theorem fits_large {N : Setting large V} (h : Law.Calls (fun _ => true) N.driver (2 ^ 13)) (h' : Law.Calls startsBatch N.driver 0) : ∀ n ≤ 2 ^ 130,
    Fits N.form (2 ^ 13) (2 ^ 13) (2 ^ 13) n (2 ^ 56) := fun _ hn =>
  have h := form_calls h
  ⟨⟨form_calls h', calls_any _ h le_rfl, calls_any _ h le_rfl, calls_any _ h le_rfl, fun _ => ⟨calls_any _ h (by decide), calls_any _ h (by decide)⟩,
    by decide, by decide, by decide⟩, ⟨large_fit, le_rfl, le_rfl, le_rfl, by norm_num [moves]⟩,
    (Nat.add_le_add_right (Nat.add_le_add_right hn _) _).trans (by norm_num [own, large])⟩
theorem large_single : Single large := Sealed.Witness.large_single
/-- The key is made, k machines fall in the set-up and those of l₁ after it. H is constant and the matrix is 0. -/
theorem setting (numbered : Bytes) {k} (hk : k ≤ 63) : ∃ (xs : List (Act large)) (l₁ : List (Party large)) (key : KeyInfo) (l : Shares large) (v : ℕ → Vals),
    let N := keeps xs key numbered
    Law.Calls (fun _ => true) N.driver (2 ^ 13) ∧ Law.Calls startsBatch N.driver 0 ∧ l₁.length = 63 - k ∧ key.committee = 0 ∧ (∀ y ∈ l, y.2.1 = key) ∧
    Finds (Chain.table (.a key.rho)) key.t s₁ ∧ (∀ j u, (j, key, u) ∈ l ↔ u = curve 63 v (large.point j)) ∧
    Leaves (fun y => y.2.shared.length = k ∧ #(fallen y.2) = 63) (play N (afterFalls N l₁ ())) ∧
    ∀ l' ∈ [[], l₁], ∃ c : Config (onBytes N), (∀ o : Tables large, (∀ z, o (.inl z) = Chain.table z) → ∀ (α : Type) (a : α),
        (a, c) ∈ (fixed o (play N (afterFalls N l' a))).support) ∧
      c.log.pub.1 = l.map (·.2.1) ∧ #(fallen c) = k + l'.length ∧ (∀ i run x y n, .step i run x y n ∉ c.log.events) ∧
      ∀ j ∉ fallen c, (c.state j).1.1 = mine l j ∧ (c.state j).2.procs 0 = none := by
  obtain ⟨xs, z, key, v, len, no, hp, hf, home, hk'⟩ := key_path large_single Chain.table
  obtain ⟨F, -, hF⟩ := exists_subset_card_eq (s := (univ : Finset (Party large))) (n := 63) (by rw [card_fin]; decide)
  let l₀ := F.toList.take k; let l₁ := F.toList.drop k
  have e : l₀ ++ l₁ = F.toList := List.take_append_drop ..
  have n₀ : l₀.length = k := by simp only [l₀, List.length_take, length_toList, hF]; omega
  have n₁ : l₁.length = 63 - k := by simp only [l₁, List.length_drop, length_toList, hF]
  have nd : (l₀ ++ l₁).Nodup := e ▸ F.nodup_toList
  have nd₀ := (List.nodup_append.1 nd).1
  have bears : large.Bears l₀.toFinset := large_bears ((List.toFinset_card_le _).trans (by omega))
  let N := keeps (xs.map .move ++ l₀.map .fall) key numbered
  have count (c : Config (onBytes N)) (l') (u : l' ∈ [[], l₁]) (q : ∀ e, e ∈ c.log.events ↔ e ∈ l₀.map Event.corrupt ∨ ∃ i ∈ l', e = .corrupt i) :
      fallen c = (l₀ ++ l').toFinset ∧ #(fallen c) = k + l'.length := by
    have : fallen c = (l₀ ++ l').toFinset := by ext j; simp [mem_fallen, Log.Corrupt, q]
    refine ⟨this, ?_⟩
    rw [this, List.toFinset_card_of_nodup, List.length_append, n₀]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at u
    rcases u with rfl | rfl
    exacts [by rwa [List.append_nil], nd]
  refine ⟨xs.map .move ++ l₀.map .fall, l₁, key, kept z key, v, script_calls _ _ _ _ ?_, script_none _ _ fun x m => ?_, n₁, home, fun y m => kept_one m, hk'.1, fun j u => ?_, ?_, fun l' u => ?_⟩
  · simp only [List.length_append, List.length_map, n₀]
    have : xs.length ≤ 36 * 128 := len
    omega
  · rcases List.mem_append.1 m with m | m <;> obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
    exacts [no y m', rfl]
  · have := hk'.2.2 j (by rw [home, large_single.2.1]; exact mem_univ _) u
    rwa [Adaptive.Witness.large_f, ← mem_kept home] at this
  · have a : Leaves (fun r => r.2.falls = l₀) (N.driver.serve Stand.answer .init) := script_moves _ _ (fun z h => by
      rw [script_falls _ l₀ z (by rwa [h]) (by rwa [h])]; exact (afterAll_falls ..).trans (by rw [h]; rfl)) xs _ rfl
    have a' : Leaves (fun r => r.2.falls = l₀) (N.form.driver.serve Stand.answer .init) := by
      rw [show N.form.driver = Functor.map (f := Prog _ _) _ N.driver from rfl, MoulinMajority.Threshold.serve_map']
      exact Adaptive.Witness.Won.leaves_bind (fun _ h => h) _ a
    refine Adaptive.Witness.Won.leaves_bind (P := fun y => y.2.2 = l₀) (fun y hy => ?_) _
      (leaves_via (Adaptive.Witness.Won.leaves_bind (fun ⟨⟨_, _⟩, _⟩ hr _ _ => hr) _ (leaves_via a' _)) _)
    obtain ⟨pub, st, C⟩ := y
    obtain rfl : C = l₀ := hy
    obtain ⟨c, r, -, s, -, q⟩ := serve_falls (N := N) l₁ ⟨⟨pub, l₀.map .corrupt⟩, st, l₀⟩
    dsimp only
    rw [r]
    exact ⟨by rw [s]; exact n₀, by rw [(count c l₁ (by simp) q).2]; omega⟩
  · have hp' : Path Chain.table .init (xs.map .move ++ l₀.map .fall) (afterAll z l₀) := hp.append (path_falls (by rwa [hf]) (by rwa [hf]))
    have fl : (afterAll z l₀).falls = l₀ := by rw [afterAll_falls, hf]; rfl
    have kp : kept (afterAll z l₀) key = kept z key := by rw [kept, afterAll_stored]; rfl
    obtain ⟨c, r, st, -, p, q⟩ := serve_falls (N := N) l' (begun N () (afterAll z l₀) (kept (afterAll z l₀) key) 0 0)
    simp only [begun, fl] at q
    obtain ⟨a, b⟩ := count _ l' u q
    refine ⟨c, fun o ho α a => play_mem ((funext ho).symm ▸ hp') 0 0 (p := afterFalls N l' a (([], ()), fun _ => none)) ?_, by rw [p, ← kp]; rfl, b,
      fun i run x y n m => by simpa using (q _).1 m, fun j m => ?_⟩
    · rw [outcomes, r]; exact (PMF.mem_support_pure_iff ..).2 rfl
    · rw [st, begun, fl, kp]
      exact ⟨if_neg fun u => m (a ▸ List.mem_toFinset.2 (List.mem_append_left _ u)), rfl⟩
/-- What holds after the falls of a setting. -/
theorem standing {N : Setting large Unit} {key : KeyInfo} {l : Shares large} {v : ℕ → Vals} {c : Config (onBytes N)} (one : ∀ y ∈ l, y.2.1 = key)
    (mem : ∀ j u, (j, key, u) ∈ l ↔ u = curve 63 v (large.point j)) (pub : c.log.pub.1 = l.map (·.2.1)) (few : #(fallen c) ≤ 63)
    (quiet : ∀ i run x y n, .step i run x y n ∉ c.log.events) (st : ∀ j ∉ fallen c, (c.state j).1.1 = mine l j) :
    key ∈ c.log.pub.1 ∧ (∀ k ∈ c.log.pub.1, k = key) ∧ (∀ i run x, ¬ c.log.Started i run x) ∧ Budget (asRead c).log ∧ Stands (asRead c) key.keyNo ∧
      ∃ (no : ℕ) (u : Vals), c.log.pub.1[no]? = some key ∧ ∀ P, P u → Holds (asRead c) no P := by
  obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card (s := fallen c) (t := univ) (few.trans_lt (by rw [card_fin]; decide))
  have m := (mem j _).2 rfl
  obtain ⟨no, e⟩ := List.getElem?_of_mem m
  have e' : (c.state j).1.1[no]? = some (j, key, curve 63 v (large.point j)) := by
    rw [st j hj, mine, List.getElem?_map, e]; exact congrArg some (if_pos rfl)
  have up := (asRead_bad c j).not.2 (mem_fallen.not.1 hj)
  refine ⟨pub ▸ List.mem_map.2 ⟨_, m, rfl⟩, fun k u => ?_, fun _ _ _ ⟨_, _, u⟩ => quiet _ _ _ _ _ u, (budget_quiet quiet).2 (large_bears few),
    ⟨j, up, _, List.mem_of_getElem? e', rfl, rfl⟩, no, _, by rw [pub, List.getElem?_map, e]; rfl, fun P u => ⟨j, up, _, e', rfl, u⟩⟩
  rw [pub] at u
  obtain ⟨y, v, rfl⟩ := List.mem_map.1 u; exact one y v
theorem mine_names (l : Shares G) (i) : (mine l i).map (·.2.1) = l.map (·.2.1) := by
  rw [mine, List.map_map]; exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs <;> rfl
theorem met_at (numbered : Bytes) (apart : ∀ N : Setting large Unit, N.home = 0 → N.committee = numbered → N.Apart) : ∀ k ≤ 63, ∃ N : Setting large Unit,
    Shaped N numbered ∧ N.Apart ∧ (∀ n ≤ 2 ^ 130, Fits N.form (2 ^ 13) (2 ^ 13) (2 ^ 13) n (2 ^ 56)) ∧ Protected N k := fun k hk => by
  obtain ⟨xs, l₁, key, l, v, a, b, -, home, one, -, mem, -, h⟩ := setting numbered hk
  obtain ⟨c, m, pub, few, quiet, st⟩ := h [] (by simp)
  obtain ⟨mk, all, mute, bud, sta, -⟩ := standing one mem pub (by rw [few]; exact hk) quiet fun j u => (st j u).1
  refine ⟨_, keeps_shaped .., apart _ rfl rfl, fits_large a b, Chain.table, fun o ho => ⟨_, m o ho Unit (), key, mk, bud, few, given mk all home fun _ _ => rfl, sta,
    protects mk all home (fun _ _ => rfl) (fun _ _ _ _ _ => mute _ _ _) (by rw [few]; show k + 0 < 128; omega) _, ?_⟩⟩
  obtain ⟨task, parts, short, named, e⟩ := task_bytes (xs := xs) (numbered := numbered) large_single.2.1 le_rfl mk all o
  refine ⟨task, parts, short, e, fun j u => ?_⟩
  have names : (c.state j).1.1.map (·.2.1) = c.log.pub.1 := by rw [(st j u).1, mine_names, pub]
  refine starts u (st j u).2 ⟨⟨by show univ ⊆ large.members key.committee; rw [home, large_single.2.1], ⟨j, mem_univ _⟩, (card_fin 128).ge, le_rfl, by norm_num, dvd_rfl,
    .inl ⟨rfl, rfl⟩⟩, rfl, mem_univ _, ?_⟩ (names ▸ named) (names ▸ e)
  rw [(st j u).1, share_of (mem_mine.2 ((mem j _).2 rfl)) fun u m => (mem j u).1 (mem_mine.1 m)]; rfl
theorem met : Met := by
  have root {x : ℝ} {k : ℕ} (h : x ≤ (1 / 2 ^ k) ^ 2) : √x ≤ 1 / 2 ^ k := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  refine ⟨fun k hk => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, apart⟩ := apart_bytes
    obtain ⟨N, -, a, b, c⟩ := met_at y (fun N _ => apart _ N large_fit) k hk
    exact ⟨N, a, b _ (by norm_num), b _ (by norm_num), c⟩
  · exact (figure large large_fit).2.trans (by norm_num [large])
  · unfold addedTerm own secrets
    dsimp only [Gains.counted, large]
    norm_num
  · unfold rootTerm own secrets
    dsimp only [Gains.quantum, Gains.under, large]
    refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (root (k := 120) ?_) zero_le_two) (by norm_num)) (root (k := 99) ?_ |>.trans_eq' rfl))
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

/-! ## The goals -/
attribute [local irreducible] verify digest in
/-- With a constant H, Verify takes a short response under each key. -/
theorem verify_flat (ho : ∀ z, o (.inl z) = Chain.table z) (pub k m) :
    fixed o (((layered N.form).verify pub k m ⟨take 48 Chain.full, 0, fun _ => false⟩).via N.oracle) = .pure True := by
  have ok (k : PK) := MoulinMajority.Witness.More.verify_short k m (z := 0) (Finset.sup_le fun i _ => by simp [centred])
  have hh : Adaptive.hash = MoulinMajority.hash := rfl
  refine (fixed_low _).trans ?_
  rw [funext ho]
  simp only [KeyOnly.accepts, fixed_bind, call, fixed, PMF.pure_bind, hh, fixed_eval _ (MoulinMajority.Witness.More.noDraw_verify _ _ _), fixed_pure]
  exact congrArg PMF.pure (eq_true ⟨ok _, by simp [KeyOnly.weight]⟩)
/-- The table with a constant H and the matrix 0. -/
def flatTable (G : Setup) : Tables G | .inl z => Chain.table z | .inr z => (laws Fun.law Point.law z).support_nonempty.some
theorem calls_falls (c : Threshold.Move (onBytes N) → Bool) {e : ℕ} (h : ∀ i, (c (.corrupt i)).toNat = e) :
    ∀ (l : List (Party G)) (f : _ → α) (n : ℕ), e * l.length ≤ n → Law.Calls c (f <$> l.mapM (fall N)) n
  | [], _, _, _ => trivial
  | j :: l, f, n, u => by
    rw [List.mapM_cons, List.length_cons, mul_add_one] at *
    refine ⟨by rw [h]; omega, fun r => ?_⟩
    have := calls_falls c h l (fun v => f (r :: v)) (n - e) (by omega)
    rw [h]
    rwa [← Functor.map_map] at this
theorem falls_counted {l : List (Party G)} (h : l.length ≤ 63) (a : α) :
    (∀ i, Law.Calls Threshold.Move.isOracle (afterFalls N l a i) 0) ∧ Common.Sends Threshold.Move.isOracle (afterFalls N l a) 63 :=
  ⟨fun _ => calls_falls _ (e := 0) (fun _ => rfl) l _ _ (by omega), fun _ => calls_falls _ (e := 1) (fun _ => rfl) l _ _ (by omega)⟩
/-- The goals, on the path of a setting. -/
theorem wins (numbered : Bytes) {k} (hk : k ≤ 63) : ∃ (xs : _) (key : _) (l : List (Party large)) (f : _) (no : ℕ) (s : Pair) (x : _) (w : _)
    (c : Config (onBytes (keeps xs key numbered))), let N := keeps xs key numbered; let o := flatTable large
    Law.Calls (fun _ => true) N.driver (2 ^ 13) ∧ Law.Calls startsBatch N.driver 0 ∧ l.length = 63 - k ∧
    Leaves (fun y => y.2.shared.length = k ∧ #(fallen y.2) = 63) (play N (afterFalls N l ())) ∧
    (∀ (α : Type) (a : α), (a, c) ∈ (fixed o (play N (afterFalls N l a))).support) ∧ Budget (asRead c).log ∧
    fixed o ((forges f (asRead c)).via N.oracle) = .pure True ∧ Stands (asRead c) f.origin.com.label ∧
    (∀ level, fixed o (((model N.form).unapproved level f (asRead c)).via N.oracle) = .pure True) ∧
    ∀ a ∈ [Guess.key no s, .modP no x, .modQ no w], fixed o ((found a (asRead c)).via N.oracle) = .pure True := by
  obtain ⟨xs, l₁, key, l, v, a, b, len, home, one, fin, mem, leaves, h⟩ := setting numbered hk
  obtain ⟨c, m, pub, few, quiet, st⟩ := h l₁ (by simp)
  have few' : #(fallen c) < 128 := by rw [few, len]; omega
  obtain ⟨mk, all, mute, bud, sta, no, u, pl, holds⟩ := standing one mem pub (by rw [few, len]; omega) quiet fun j u => (st j u).1
  let f : Forgery (types large Unit) := ⟨holding large Unit (keeps xs key numbered).level c.log.pub.1 key, [], ⟨take 48 Chain.full, 0, fun _ => false⟩⟩
  refine ⟨xs, key, l₁, f, no, s₁, both fun k => (u k).1, fun k => (u k).2, c, a, b, len, leaves, m _ fun _ => rfl, bud, ?_, sta, fun level => ?_, fun y my => ?_⟩
  · rw [forges, Hop.via_bind, fixed_bind, verify_flat fun _ => rfl, PMF.pure_bind]
    refine congrArg PMF.pure (eq_true ⟨trivial, given mk all home fun _ _ => rfl, fun ⟨_, _, _, S, _, _, many, did⟩ => ?_, sta⟩)
    refine absurd (le_trans many (card_le_card fun j u => mem_fallen.2 (by_contra fun v => ?_))) (not_le.2 few')
    obtain ⟨_, _, _, u⟩ := did j u ((asRead_bad ..).not.2 v)
    exact mute _ _ _ ((asRead_started ..).1 u)
  · rw [Model.unapproved, Model.forged, Model.valid, Hop.via_bind, Hop.via_bind, fixed_bind, fixed_bind, verify_flat fun _ => rfl, PMF.pure_bind]
    exact (PMF.pure_bind ..).trans (congrArg PMF.pure (eq_true ⟨⟨trivial, protects mk all home (fun _ _ => rfl) (fun _ _ _ _ _ => mute _ _ _) few' _⟩,
      new_of (f := f) few' mute level⟩))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at my
    rcases my with rfl | rfl | rfl
    · rw [found, show (asRead c).log.pub.1[no]? = _ from pl]; exact congrArg PMF.pure (eq_true ⟨fin, holds _ trivial⟩)
    · exact congrArg PMF.pure (eq_true (holds _ rfl))
    · exact congrArg PMF.pure (eq_true (holds _ fun _ => rfl))
theorem won_at (numbered : Bytes) (apart : ∀ N : Setting large Unit, N.home = 0 → N.committee = numbered → N.Apart) : ∀ k ≤ 63, ∃ N : Setting large Unit,
    Shaped N numbered ∧ N.Apart ∧ (∀ n ≤ 2 ^ 130, Fits N.form (2 ^ 13) (2 ^ 13) (2 ^ 13) n (2 ^ 56)) ∧ Won N k := fun k hk => by
  obtain ⟨xs, key, l, f, no, s, x, w, c, a, b, len, leaves, m, bud, fg, sta, lv, fd⟩ := wins numbered hk
  refine ⟨_, keeps_shaped .., apart _ rfl rfl, fits_large a b, l, f, no, s, x, w, len, fun _ => falls_counted (by omega), leaves, reach_pos _ (m _ f) fg bud,
    fun level => reach_pos _ (m _ f) ?_ bud, fun y my => reach_pos _ (m _ y) (fd y my) bud⟩
  rw [Hop.via_bind, fixed_bind, lv, PMF.pure_bind]; exact congrArg PMF.pure (eq_true ⟨trivial, sta⟩)
theorem canBeWon : CanBeWon := fun k hk =>
  let ⟨y, apart⟩ := apart_bytes; let ⟨N, _, a, b, c⟩ := won_at y (fun N _ => apart _ N large_fit) k hk; ⟨N, a, b _ (by norm_num), c⟩
theorem play_ask (o : Tables G) (z) (A : Threshold.Adversary (onBytes N) α) : fixed o (play N fun i => .ask (.oracle z) fun _ => A i) = fixed o (play N A) :=
  (fixed_bind ..).trans (Eq.trans (congrArg (PMF.bind _) (funext fun ⟨_, _, _⟩ => rfl)) (fixed_bind ..).symm)
theorem canBeWonQuantum : CanBeWonQuantum := fun k hk => by
  obtain ⟨y, apart⟩ := apart_bytes
  obtain ⟨xs, key, l, f, -, -, -, -, c, a, b, len, -, m, bud, fg, -⟩ := wins y hk
  obtain ⟨u, v⟩ := falls_counted (N := keeps xs key y) (l := l) (by omega) f
  obtain ⟨A, caps, s⟩ := one_call (I := (types large Unit).Pub × (Party large → Option (onBytes (keeps xs key y)).State)) (x := .oracle (.inl (.h []))) rfl
    (u (([], ()), fun _ => none))
  refine ⟨_, l, f, .inl (.h []), A, apart _ _ large_fit rfl, fits_large a b _ (by norm_num), len, caps, ?_, s, ?_⟩ <;> rw [s]
  · exact fun i => ⟨Nat.zero_le _, fun _ => v i⟩
  · exact reach_pos (flatTable large) (y := (f, c)) ((play_ask _ _ (afterFalls _ l f)).symm ▸ m _ f) fg bud

/-! ## One fall too many -/
theorem eval_fall {g : Config (onBytes N)} {i} (h : ¬ g.log.Corrupt i) :
    eval o ((fall N i).serve (modelOnBytes N).answer g) = (some (g.state i), { g with log := g.log.add (.corrupt i) }) :=
  (eval_bind ..).trans (by rw [answer_fall h]; rfl)
theorem eval_each_fall {n : ℕ} (e : Fin n → Party G) (inj : Injective e) (F : Finset (Party G)) (g : Config (onBytes N)) (h : ∀ j, ¬ g.log.Corrupt (e j)) :
    ∃ w : List (Event (onBytes N)), eval o ((each n fun j => if e j ∈ F then fall N (e j) else pure none).serve (modelOnBytes N).answer g) =
      (fun j => if e j ∈ F then some (g.state (e j)) else none, { g with log := ⟨g.log.pub, w ++ g.log.events⟩ }) ∧
      ∀ x, x ∈ w ↔ ∃ j, e j ∈ F ∧ x = .corrupt (e j) := by
  induction n generalizing g with
  | zero => exact ⟨[], Prod.ext (Subsingleton.elim _ _) rfl, by simp⟩
  | succ n ih =>
    have ne (j : Fin n) : e j.succ ≠ e 0 := fun u => Fin.succ_ne_zero j (inj u)
    rw [each, serve_seq, eval_bind]
    by_cases c : e 0 ∈ F
    · obtain ⟨w, u, m⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) { g with log := g.log.add (.corrupt (e 0)) }
        fun j u => (List.mem_cons.1 u).elim (fun u => ne j (by injection u)) (h _)
      refine ⟨w ++ [.corrupt (e 0)], ?_, fun x => ?_⟩
      · rw [if_pos c, eval_fall (h 0)]
        dsimp only
        rw [serve_seq, eval_bind, u]
        refine Prod.ext (funext fun j => ?_) (by simp [Log.add])
        refine Fin.cases (if_pos c).symm (fun _ => rfl) j
      · rw [List.mem_append, m, List.mem_singleton, Fin.exists_fin_succ, or_comm]; simp [c]
    · obtain ⟨w, u, m⟩ := ih (fun j => e j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) g fun j => h _
      refine ⟨w, ?_, fun x => ?_⟩
      · rw [if_neg c]
        show eval o ((_ >>= _ : Net N _).serve (modelOnBytes N).answer g) = _
        rw [serve_seq, eval_bind, u]
        refine Prod.ext (funext fun j => ?_) rfl
        refine Fin.cases (if_neg c).symm (fun _ => rfl) j
      · rw [m, Fin.exists_fin_succ]; simp [c]
theorem past_at (hG : Single G) (numbered : Bytes) (apart : ∀ N : Setting G Unit, N.home = 0 → N.committee = numbered → N.Apart) (o : Tables G) :
    ∃ N : Setting G Unit, Shaped N numbered ∧ N.Apart ∧ Law.Calls (fun _ => true) N.driver (36 * G.n) ∧ Law.Calls startsBatch N.driver 0 ∧ Stolen N o := by
  obtain ⟨xs, z, key, v, len, no, hp, hf, home, fin, zero, hk⟩ := key_path hG fun y => o (.inl y)
  let N := keeps (xs.map .move) key numbered
  let g := begun N () z (kept z key) 0 0
  have ev : g.log.events = [] := by simp only [g, begun, hf, List.map_nil]
  have st (j) : (g.state j).1.1 = mine (kept z key) j := by simp only [g, begun, hf, List.not_mem_nil, if_false]
  have sh (j) : share (kept z key) (.batch univ key 4) j = some (curve (G.f 0) v (G.point j)) := by
    have := hk j (by rw [home, hG.2.1]; exact mem_univ _)
    rw [home] at this
    exact share_of ((mem_kept home).2 ((this _).2 rfl)) (fun u m => (this u).1 ((mem_kept home).1 m)) _
  have none : fallen g = ∅ := eq_empty_of_forall_notMem fun j u => by simpa [Log.Corrupt, ev] using mem_fallen.1 u
  refine ⟨N, keeps_shaped .., apart _ rfl rfl, script_calls _ _ _ _ (by rwa [List.length_map]), script_none _ _ fun x m => ?_, key, s₁,
    fun h => by simpa [s₁] using congrFun h ⟨768, by decide⟩, ((), g), play_mem hp 0 0 ((PMF.mem_support_pure_iff ..).2 rfl), none,
    (budget_quiet (by simp [ev])).2 (by rw [none]; exact fun _ => by simp), fun F hF => ?_⟩
  · obtain ⟨y, m', rfl⟩ := List.mem_map.1 m; exact no y m'
  obtain ⟨w, e, m⟩ := eval_each_fall (o := o) id injective_id F g (by simp [Log.Corrupt, ev])
  have run := MoulinMajority.Sealed.Seen.eval_mem o ((thief N key F).serve (modelOnBytes N).answer g)
  have js := joined_curve hG.1 (hG.2.1 ▸ subset_univ F) hF.ge fin.1 zero
    (v := fun i => ((if i ∈ F then some (g.state i) else .none).bind fun y => share y.1.1 (.batch univ key 4) i).getD 0) fun j u k _ => by
      rw [if_pos u, Option.bind_some, st, share_own, sh, Option.getD_some]
  let g' : Config (onBytes N) := ⟨⟨g.log.pub, w ++ g.log.events⟩, g.state, g.shared⟩
  rw [show eval o ((thief N key F).serve (modelOnBytes N).answer g) = (s₁, g') from
    (congrArg (eval o) (serve_seq ..)).trans ((eval_bind ..).trans (by erw [e]; exact Prod.ext js rfl))] at run
  have fl : fallen g' = F := by ext j; simp [g', fallen, Log.Corrupt, ev, m]
  obtain ⟨j, hj⟩ : Fᶜ.Nonempty := by
    have := Sealed.Witness.threshold_le hG
    rw [← card_pos, card_compl, Fintype.card_fin, hF, Setup.f]; omega
  obtain ⟨p, ep⟩ := place_of (sh j)
  refine ⟨_, run, fl, fun b => ?_, p, ?_⟩
  · have : #(G.members 0 ∩ _) ≤ G.f 0 := b.1 0
    rw [read_fallen, hG.2.1, univ_inter, fl] at this
    omega
  · rw [found, show (asRead g').log.pub.1[p]? = some key by rw [show (asRead g').log.pub.1 = (kept z key).map (·.2.1) from rfl, List.getElem?_map, ep]; rfl]
    refine congrArg PMF.pure (eq_true ⟨fin, j, (asRead_bad ..).not.2 fun c => mem_compl.1 hj (fl ▸ mem_fallen.2 c), (j, key, curve (G.f 0) v (G.point j)), ?_, rfl, trivial⟩)
    rw [show ((asRead g').state j).1.1 = _ from st j, mine, List.getElem?_map, ep]; exact congrArg some (if_pos rfl)
theorem pastBound : PastBound := by
  refine ⟨fun G V N z ρ h b => absurd (read_fallen (z := z) ▸ b.1 ρ) (not_le.2 h), large_single, fun G hG o => ?_⟩
  obtain ⟨y, apart⟩ := apart_bytes
  obtain ⟨N, -, h⟩ := past_at hG y (fun N _ => apart _ N hG.1) o
  exact ⟨N, h⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Witness
