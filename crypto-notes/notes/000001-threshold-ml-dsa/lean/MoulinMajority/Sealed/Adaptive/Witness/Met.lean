import MoulinMajority.Sealed.Adaptive.Witness.Key
import Moulin.Proof.Gauss.Top.Wit
import MoulinMajority.Adaptive.Main
import MoulinMajority.Threshold.Proof.Top
/-! # The premises can be met, and the goals can be reached -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Witness
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Adaptive.Witness (Path script large afterAll afterAll_falls afterAll_stored path_falls large_bears large_fit)
open MoulinMajority.Adaptive.Witness.Won (script_calls script_falls script_moves)
open MoulinMajority.Witness.Keyed (s₁)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α : Type}
set_option exponentiation.threshold 600

/-! ## Logs with falls -/
section
variable {D : Form G V} {w : Log (layered D)}
theorem mem_fallen {j} : j ∈ fallen w ↔ w.Corrupt j := by simp only [fallen, mem_filter, mem_univ, true_and]
theorem honest_iff {h c} : (model D).Honest w h c ↔ ¬ w.Corrupt c :=
  ⟨fun u v => u.2 ⟨c, rfl, v, fun x => x.1⟩, fun u => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, v, _⟩ => u (e ▸ v)⟩⟩
theorem dishonest_le (h : Holding (types G V)) : #{c ∈ h.com.parties | ¬ (model D).Honest w h c} ≤ #(fallen w) :=
  card_le_card fun _ m => mem_fallen.2 (not_not.1 (honest_iff.not.1 (mem_filter.1 m).2))
theorem not_enough {h : Holding (types G V)} {P} (few : #(fallen w) < h.com.T) (no : ∀ c, ¬ P c) : ¬ (model D).Enough w h P := fun u =>
  absurd (le_trans u (card_le_card fun _ m => mem_fallen.2 (not_not.1 (honest_iff.not.1 ((mem_filter.1 m).2.resolve_left (no _)))))) (not_le.2 few)
theorem not_agreed {h : Holding (types G V)} (few : #(fallen w) < h.com.T) (mute : ∀ i run h c x, ¬ w.Started i run (.reshare h c x)) (strict new) :
    ¬ (model D).Agreed w strict h new := fun ⟨x, a⟩ => by
  cases strict
  · obtain ⟨_, -, i, -, run, u⟩ := a; exact mute _ _ _ _ _ u
  · exact not_enough few (fun _ ⟨_, _, _, u⟩ => mute _ _ _ _ _ u) a
theorem given {key} (mk : key ∈ w.pub.1) (one : ∀ k ∈ w.pub.1, k = key) (home : key.committee = 0) (lv : ∀ l no, D.level l no = G.threshold 0) :
    Given D.level w.pub (holding G V D.level w.pub.1 key) := ⟨key, mk, rfl, fun k v _ => by rw [one k v, home]; exact ⟨rfl, (lv ..).le⟩⟩
/-- A key that all kept shares carry is protected while fewer machines than the threshold have fallen. -/
theorem protects {key} (mk : key ∈ w.pub.1) (one : ∀ k ∈ w.pub.1, k = key) (home : key.committee = 0) (lv : ∀ l no, D.level l no = G.threshold 0)
    (mute : ∀ i run h c x, ¬ w.Started i run (.reshare h c x)) (few : #(fallen w) < G.threshold 0) (strict) :
    (model D).Protects w strict (holding G V D.level w.pub.1 key) := by
  have few' : #(fallen w) < (holding G V D.level w.pub.1 key).com.T := few.trans_eq (lv ..).symm
  refine ⟨.inl (given mk one home lv), fun h v => ?_⟩
  obtain rfl : h = holding G V D.level w.pub.1 key := by
    induction v with
    | first => rfl
    | next _ a ih => subst ih; exact (not_agreed few' mute _ _ a).elim
  exact ⟨(dishonest_le _).trans_lt few', (dishonest_le _).trans (Nat.le_sub_one_of_lt few')⟩
/-- With no command each message is new. -/
theorem new_of {f : Forgery (types G V)} (few : #(fallen w) < f.origin.com.T) (mute : ∀ i run x, ¬ w.Started i run x) (level) :
    (model D).New w w.Approved false level f := fun h v u => by
  obtain rfl : h = f.origin := by
    clear u
    induction v with
    | first => rfl
    | next _ a _ _ ih => subst ih; exact (not_agreed few (fun _ _ _ _ _ => mute _ _ _) _ _ a).elim
  have no {c r} : ¬ w.Approved c r := fun ⟨_, _, _, u⟩ => mute _ _ _ u
  fin_cases level
  · obtain ⟨r, -, c, -, a⟩ := u; exact no a
  · exact not_enough few (fun _ ⟨_, _, a⟩ => no a) u
  · obtain ⟨r, -, a⟩ := u; exact not_enough few (fun _ => no) a
  · obtain ⟨r, -, a, -⟩ := u; exact not_enough few (fun _ => no) a
  · obtain ⟨r, -, a, -⟩ := u; exact not_enough few (fun _ => no) a
/-- The machines of l fall. -/
theorem serve_list : ∀ (l : List (Party G)) (c : Config (layered D)), ∃ r c', (l.mapM (fall D)).serve (model D).answer c = pure (r, c') ∧
    c'.state = c.state ∧ c'.shared = c.shared ∧ c'.log.pub = c.log.pub ∧ ∀ e, e ∈ c'.log.events ↔ e ∈ c.log.events ∨ ∃ i ∈ l, e = .corrupt i
  | [], c => ⟨[], c, rfl, rfl, rfl, rfl, by simp⟩
  | j :: l, c => by
    have e (c : Config (layered D)) : ((j :: l).mapM (fall D)).serve (model D).answer c =
        (model D).answer (.corrupt j) c >>= fun r => (List.cons r.1 <$> l.mapM (fall D)).serve (model D).answer r.2 := by
      rw [List.mapM_cons]; rfl
    rw [e, Model.answer]
    split_ifs with u
    · obtain ⟨r, c', a, b, d, p, q⟩ := serve_list l { c with log := c.log.add (.corrupt j) }
      refine ⟨_, c', by rw [pure_bind, MoulinMajority.Threshold.serve_map', a]; rfl, b, d, p, fun e => (q e).trans ?_⟩
      simp only [Log.add, List.mem_cons, exists_eq_or_imp]; tauto
    · obtain ⟨r, c', a, b, d, p, q⟩ := serve_list l c
      have : Event.corrupt j ∈ c.log.events := by_contra fun v => u ⟨trivial, v⟩
      refine ⟨_, c', by rw [pure_bind, MoulinMajority.Threshold.serve_map', a]; rfl, b, d, p, fun e => (q e).trans ?_⟩
      simp only [List.mem_cons, exists_eq_or_imp]
      exact ⟨Or.imp_right .inr, fun v => v.elim .inl fun v => v.elim (fun v => .inl (v ▸ this)) .inr⟩
theorem serve_falls (l : List (Party G)) (c : Config (layered D)) : ∃ c',
    (∀ (α : Type) (a : α) x, (afterFalls D l a x).serve (model D).answer c = pure (a, c')) ∧
    c'.state = c.state ∧ c'.shared = c.shared ∧ c'.log.pub = c.log.pub ∧ ∀ e, e ∈ c'.log.events ↔ e ∈ c.log.events ∨ ∃ i ∈ l, e = .corrupt i :=
  let ⟨_, c', a, b⟩ := serve_list l c
  ⟨c', fun _ _ _ => by rw [afterFalls, MoulinMajority.Threshold.serve_map', a]; rfl, b⟩
theorem full_support (o : Tables G) (z) : o z ∈ (Oracle.law G z).support := by
  rcases z with z | x
  · cases z <;> exact PMF.mem_support_uniformOfFintype _
  · cases x with
    | keyed _ u => cases u <;> exact PMF.mem_support_uniformOfFintype _
    | _ => exact PMF.mem_support_uniformOfFintype _
/-- A path on which the goal is reached gives a chance above 0. -/
theorem chance_pos {win : Goal (layered D) α} {A} (o : Tables G) {y} (m : y ∈ (fixed o (play D A)).support) (u : fixed o (win y.1 y.2) = .pure True) :
    0 < chance D win A := by
  rw [chance, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (full_support o)
    (MoulinMajority.Witness.walk_of_mem_fixed o _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [play, fixed_bind] at m
  obtain ⟨x, mx, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  rw [fixed_map, fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨x, mx, ?_⟩, by simp⟩
  dsimp only at m ⊢
  rw [fixed_bind]
  exact (PMF.mem_support_bind_iff ..).2 ⟨y, m, by rw [u]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
end

/-! ## The premises at 128 parties -/
theorem calls_any {Q : Type} {R : Q → Type} (c : Q → Bool) {p : Prog Q R α} {n m : ℕ} (h : Law.Calls (fun _ => true) p n) (e : n ≤ m) : Law.Calls c p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw q k ih => exact fun b u => ih b (h b u) e
  | ask x k ih =>
    have a : 1 ≤ n := h.1
    have := Bool.toNat_le (c x)
    exact ⟨by omega, fun r => ih r (h.2 r) (by show n - 1 ≤ _; omega)⟩
theorem fits_large {D : Form large V} (h : Law.Calls (fun _ => true) D.driver (2 ^ 13)) (h' : Law.Calls startsBatch D.driver 0) {n} (hn : n ≤ 2 ^ 129) :
    Fits D (2 ^ 13) (2 ^ 13) (2 ^ 13) n (2 ^ 56) :=
  ⟨⟨h', calls_any _ h le_rfl, calls_any _ h le_rfl, calls_any _ h le_rfl, fun _ => ⟨calls_any _ h (by decide), calls_any _ h (by decide)⟩,
    by decide, by decide, by decide⟩, ⟨large_fit, le_rfl, le_rfl, le_rfl, by norm_num [moves]⟩,
    (Nat.add_le_add_right (Nat.add_le_add_right hn _) _).trans (by norm_num [own, large])⟩
theorem large_single : Single large := ⟨large_fit, Adaptive.Witness.large_members, by decide, by decide, by decide⟩
theorem runsFit : RunsFit := ⟨large_single, fun _ _ _ _ _ h => fits_large (calls_any _ h.acts.1 (by decide)) h.acts.2 (by norm_num)⟩
/-- A code of length 0. The premises read no code. -/
def mute (G : Setup) : Wire G := ⟨fun _ _ _ => 0, fun _ _ _ _ => Fin.elim0, fun _ _ _ => by norm_num⟩
/-- The table with a constant H and the matrix 0. -/
def flatTable (G : Setup) : Tables G | .inl z => Chain.table z | .inr x => x.law.support_nonempty.some
/-- The key is made, the machines of l₀ fall in the set-up and those of l₁ after it. -/
theorem setting {k} (hk : k ≤ 63) : ∃ (D : Form large Unit) (l₁ : List (Party large)) (key : KeyInfo) (l : Shares large) (v : ℕ → Vals),
    Law.Calls (fun _ => true) D.driver (2 ^ 13) ∧ Law.Calls startsBatch D.driver 0 ∧ l₁.length = 63 - k ∧ key.committee = 0 ∧ (∀ y ∈ l, y.2.1 = key) ∧
    (∀ l no, D.level l no = 128) ∧ Finds (Chain.table (.a key.rho)) key.t s₁ ∧ (∀ j u, (j, key, u) ∈ l ↔ u = curve 63 v (large.point j)) ∧
    Leaves (fun y => y.2.shared.length = k ∧ #(fallen y.2.log) = 63) (play D (afterFalls D l₁ ())) ∧
    ∀ l' ∈ [[], l₁], ∃ c : Config (layered D), (∀ (α : Type) (a : α), (a, c) ∈ (fixed (flatTable large) (play D (afterFalls D l' a))).support) ∧
      c.log.pub.1 = l.map (·.2.1) ∧ #(fallen c.log) = k + l'.length ∧ (∀ i run x y n, .step i run x y n ∉ c.log.events) ∧
      ∀ j ∉ fallen c.log, (c.state j).1.1 = mine l j := by
  obtain ⟨xs, z, key, v, len, no, hp, hf, home, hk'⟩ := key_path large_single Chain.table
  obtain ⟨F, -, hF⟩ := exists_subset_card_eq (s := (univ : Finset (Party large))) (n := 63) (by rw [card_fin]; decide)
  let l₀ := F.toList.take k; let l₁ := F.toList.drop k
  have e : l₀ ++ l₁ = F.toList := List.take_append_drop ..
  have n₀ : l₀.length = k := by simp only [l₀, List.length_take, length_toList, hF]; omega
  have n₁ : l₁.length = 63 - k := by simp only [l₁, List.length_drop, length_toList, hF]
  have nd : (l₀ ++ l₁).Nodup := e ▸ F.nodup_toList
  have nd₀ := (List.nodup_append.1 nd).1
  have bears : large.Bears l₀.toFinset := large_bears ((List.toFinset_card_le _).trans (by omega))
  let D := form (xs.map .move ++ l₀.map .fall) key (mute large)
  have count (c : Config (layered D)) (l') (u : l' ∈ [[], l₁]) (q : ∀ e, e ∈ c.log.events ↔ e ∈ l₀.map Event.corrupt ∨ ∃ i ∈ l', e = .corrupt i) :
      fallen c.log = (l₀ ++ l').toFinset ∧ #(fallen c.log) = k + l'.length := by
    have : fallen c.log = (l₀ ++ l').toFinset := by ext j; simp [mem_fallen, Log.Corrupt, q]
    refine ⟨this, ?_⟩
    rw [this, List.toFinset_card_of_nodup, List.length_append, n₀]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at u
    rcases u with rfl | rfl
    exacts [by rwa [List.append_nil], nd]
  refine ⟨D, l₁, key, kept z key, v, script_calls _ _ _ _ ?_, script_none _ _ fun x m => ?_, n₁, home, fun y m => of_decide_eq_true (List.mem_filter.1 m).2,
    fun _ _ => rfl, hk'.1, fun j u => ?_, ?_, fun l' u => ?_⟩
  · simp only [List.length_append, List.length_map, n₀]
    have : xs.length ≤ 36 * 128 := len
    omega
  · rcases List.mem_append.1 m with m | m <;> obtain ⟨y, m', rfl⟩ := List.mem_map.1 m
    exacts [no y m', rfl]
  · have := hk'.2.2 j (by rw [home, large_single.2.1]; exact mem_univ _) u
    rw [Adaptive.Witness.large_f] at this
    simp only [kept, List.mem_filter, decide_true, and_true, this]
  · have a : Leaves (fun r => r.2.falls = l₀) (D.driver.serve Stand.answer .init) := script_moves _ _ (fun z h => by
      rw [script_falls _ l₀ z (by rwa [h]) (by rwa [h])]; exact (afterAll_falls ..).trans (by rw [h]; rfl)) xs _ rfl
    have b {β} {P : β → Prop} {p : X β} (h : Leaves P p) : Leaves P (p.via fun z => (.ask (.inl z) .ret : Prog (Oracle large) (Oracle.Ans large) _)) := by
      induction p with
      | ret a => exact h
      | draw q k ih => exact fun b => ih b (h b)
      | ask x k ih => exact fun b => ih b (h b)
    refine Adaptive.Witness.Won.leaves_bind (P := fun y => y.2.2 = l₀) (fun y hy => ?_) _
      (Adaptive.Witness.Won.leaves_bind (fun ⟨⟨_, _⟩, _⟩ hr _ _ => hr) _ (b a))
    obtain ⟨pub, st, C⟩ := y
    obtain rfl : C = l₀ := hy
    obtain ⟨c, r, -, s, -, q⟩ := serve_falls (D := D) l₁ ⟨⟨pub, l₀.map .corrupt⟩, st, l₀⟩
    dsimp only
    rw [r]
    exact ⟨by rw [s]; exact n₀, by rw [(count c l₁ (by simp) q).2]; omega⟩
  · have hp' : Path (fun y => flatTable large (.inl y)) .init (xs.map .move ++ l₀.map .fall) (afterAll z l₀) :=
      hp.append (path_falls (by rwa [hf]) (by rwa [hf]))
    have fl : (afterAll z l₀).falls = l₀ := by rw [afterAll_falls, hf]; rfl
    have kp : kept (afterAll z l₀) key = kept z key := by rw [kept, afterAll_stored]; rfl
    obtain ⟨c, r, st, -, p, q⟩ := serve_falls (D := D) l' (begun D (afterAll z l₀) key 0 0)
    simp only [begun, fl] at q
    obtain ⟨a, b⟩ := count _ l' u q
    refine ⟨c, fun α a => play_mem hp' 0 0 (p := afterFalls D l' a (([], ()), fun _ => none)) ?_, by rw [p, ← kp]; rfl, b,
      fun i run x y n m => by simpa using (q _).1 m, fun j m => ?_⟩
    · rw [outcomes, r]; exact (PMF.mem_support_pure_iff ..).2 rfl
    · rw [st, begun, fl, kp]
      exact if_neg fun u => m (a ▸ List.mem_toFinset.2 (List.mem_append_left _ u))
theorem mem_mine {l : Shares G} {j key u} : (j, key, u) ∈ mine l j ↔ (j, key, u) ∈ l := by
  refine ⟨fun m => ?_, fun m => List.mem_map.2 ⟨_, m, if_pos rfl⟩⟩
  obtain ⟨y, m, e⟩ := List.mem_map.1 m
  split_ifs at e with c
  exacts [e ▸ m, absurd (congrArg (·.1) e) c]

/-- What holds after the falls of a setting. -/
theorem standing {D : Form large Unit} {key : KeyInfo} {l : Shares large} {v : ℕ → Vals} {c : Config (layered D)} (one : ∀ y ∈ l, y.2.1 = key)
    (mem : ∀ j u, (j, key, u) ∈ l ↔ u = curve 63 v (large.point j)) (pub : c.log.pub.1 = l.map (·.2.1)) (few : #(fallen c.log) ≤ 63)
    (quiet : ∀ i run x y n, .step i run x y n ∉ c.log.events) (st : ∀ j ∉ fallen c.log, (c.state j).1.1 = mine l j) :
    key ∈ c.log.pub.1 ∧ (∀ k ∈ c.log.pub.1, k = key) ∧ (∀ i run x, ¬ c.log.Started i run x) ∧ Budget c.log ∧ Stands c key.keyNo ∧
      ∃ (no : ℕ) (u : Vals), c.log.pub.1[no]? = some key ∧ ∀ P, P u → Holds c no P := by
  obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card (s := fallen c.log) (t := univ) (few.trans_lt (by rw [card_fin]; decide))
  have m := (mem j _).2 rfl
  obtain ⟨no, e⟩ := List.getElem?_of_mem m
  have e' : (c.state j).1.1[no]? = some (j, key, curve 63 v (large.point j)) := by
    rw [st j hj, mine, List.getElem?_map, e]; exact congrArg some (if_pos rfl)
  refine ⟨pub ▸ List.mem_map.2 ⟨_, m, rfl⟩, fun k u => ?_, fun _ _ _ ⟨_, _, u⟩ => quiet _ _ _ _ _ u,
    ⟨large_bears few, fun _ _ _ _ _ _ _ _ u => (quiet _ _ _ _ _ u).elim⟩, ⟨j, mem_fallen.not.1 hj, _, List.mem_of_getElem? e', rfl, rfl⟩,
    no, _, by rw [pub, List.getElem?_map, e]; rfl, fun P u => ⟨j, mem_fallen.not.1 hj, _, e', rfl, u⟩⟩
  rw [pub] at u
  obtain ⟨y, v, rfl⟩ := List.mem_map.1 u; exact one y v

theorem met : Met := by
  have root {x : ℝ} {k : ℕ} (h : x ≤ (1 / 2 ^ k) ^ 2) : √x ≤ 1 / 2 ^ k := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  refine ⟨fun k hk => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨D, l₁, key, l, v, a, b, -, home, one, lv, -, mem, -, h⟩ := setting hk
    obtain ⟨c, m, pub, few, quiet, st⟩ := h [] (by simp)
    obtain ⟨mk, all, mute, bud, sta, -⟩ := standing one mem pub (by rw [few]; exact hk) quiet st
    refine ⟨D, fits_large a b (by norm_num), _, _, m Unit (), key, mk, few, bud, given mk all home lv, sta,
      protects mk all home lv (fun _ _ _ _ _ => mute _ _ _) (by rw [few]; show k + 0 < 128; omega) _, fun j u => ?_⟩
    refine ⟨⟨by show univ ⊆ large.members key.committee; rw [home, large_single.2.1], ⟨j, mem_univ _⟩, (card_fin 128).ge, le_rfl, by norm_num, dvd_rfl,
      .inl ⟨rfl, rfl⟩⟩, rfl, mem_univ _, ?_⟩
    rw [st j u, share_of (mem_mine.2 ((mem j _).2 rfl)) fun u m => (mem j u).1 (mem_mine.1 m)]; rfl
  · exact (figure large large_fit).2.trans (by norm_num [large])
  · unfold addedTerm own secrets
    dsimp only [Gains.counted, large]
    norm_num
  · unfold rootTerm own secrets
    dsimp only [Gains.quantum, large]
    refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (root (k := 120) ?_) zero_le_two) (by norm_num)) (root (k := 99) ?_ |>.trans_eq' rfl))
      (mul_le_mul_of_nonneg_left (root (k := 112) ?_) zero_le_two)) ?_ <;> norm_num
  · have : √(2 * (1 * (2 : ℝ) ^ 32 + 1 * 2 ^ 64) * (1 * 2 ^ 128 + 1 * 2 ^ 64)) ≤ 2 ^ 97 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have e (n : ℕ) : (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).collide 1 n (1 / 2 ^ 512) ≤
        (2 * 2 ^ 97 + n) ^ 2 * ((1 * 2 ^ 128 + 1 * 2 ^ 64 + n) * (1 / 2 ^ 512)) := by
      simp only [Gains.quantum, Nat.cast_one, show max ((2 : ℝ) * 1 - 1) 0 = 1 by norm_num, Nat.cast_pow, Nat.cast_ofNat]
      gcongr
    unfold addedTerm
    refine le_trans (add_le_add (add_le_add le_rfl (e _)) le_rfl) ?_
    unfold own secrets
    dsimp only [Gains.quantum, large]
    norm_num

attribute [local irreducible] verify digest in
/-- At the table with a constant H, Verify takes a short response under each key. -/
theorem verify_flat {D : Form G V} (pub k m) :
    fixed (flatTable G) ((layered D).verify pub k m ⟨take 48 Chain.full, 0, fun _ => false⟩) = .pure True := by
  have ok (k : PK) := MoulinMajority.Witness.More.verify_short k m (z := 0) (Finset.sup_le fun i _ => by simp [centred])
  have hh : Adaptive.hash = MoulinMajority.hash := rfl
  show fixed _ (Prog.via _ _) = _
  rw [fixed_left]
  simp only [KeyOnly.accepts, fixed_bind, call, fixed, PMF.pure_bind, hh, flatTable,
    fixed_eval _ (MoulinMajority.Witness.More.noDraw_verify _ _ _), fixed_pure]
  exact congrArg PMF.pure (eq_true ⟨ok _, by simp [KeyOnly.weight]⟩)
/-- The three goals, on the path of a setting. -/
theorem wins {k} (hk : k ≤ 63) : ∃ (D : Form large Unit) (l : List (Party large)) (f : _) (no : ℕ) (s : Pair) (x : _) (w : _) (c : Config (layered D)),
    Law.Calls (fun _ => true) D.driver (2 ^ 13) ∧ Law.Calls startsBatch D.driver 0 ∧ l.length = 63 - k ∧
    Leaves (fun y => y.2.shared.length = k ∧ #(fallen y.2.log) = 63) (play D (afterFalls D l ())) ∧
    (∀ (α : Type) (a : α), (a, c) ∈ (fixed (flatTable large) (play D (afterFalls D l a))).support) ∧ Budget c.log ∧
    fixed (flatTable large) (forges f c) = .pure True ∧ Stands c f.origin.com.label ∧ (∀ level, fixed (flatTable large) ((model D).unapproved level f c) = .pure True) ∧
    ∀ a ∈ [Guess.key no s, .modP no x, .modQ no w], fixed (flatTable large) (found a c) = .pure True := by
  obtain ⟨D, l₁, key, l, v, a, b, len, home, one, lv, fin, mem, leaves, h⟩ := setting hk
  obtain ⟨c, m, pub, few, quiet, st⟩ := h l₁ (by simp)
  have few' : #(fallen c.log) < 128 := by rw [few, len]; omega
  obtain ⟨mk, all, mute, bud, sta, no, u, pl, holds⟩ := standing one mem pub (by rw [few, len]; omega) quiet st
  let f : Forgery (types large Unit) := ⟨holding large Unit D.level c.log.pub.1 key, [], ⟨take 48 Chain.full, 0, fun _ => false⟩⟩
  refine ⟨D, l₁, f, no, s₁, both fun k => (u k).1, fun k => (u k).2, c, a, b, len, leaves, m, bud, ?_, sta, fun level => ?_, fun y my => ?_⟩
  · rw [forges, fixed_bind, verify_flat, PMF.pure_bind]
    refine congrArg PMF.pure (eq_true ⟨trivial, given mk all home lv, fun ⟨_, _, _, S, _, _, many, did⟩ => ?_, sta⟩)
    refine absurd (le_trans many (card_le_card fun j u => mem_fallen.2 (by_contra fun v => ?_))) (not_le.2 few')
    obtain ⟨_, _, _, u⟩ := did j u v
    exact mute _ _ _ u
  · rw [Model.unapproved, Model.forged, fixed_bind, Model.valid, fixed_bind, verify_flat, PMF.pure_bind, fixed_pure, PMF.pure_bind]
    exact congrArg PMF.pure (eq_true ⟨⟨trivial, protects mk all home lv (fun _ _ _ _ _ => mute _ _ _) few' _⟩,
      new_of (f := f) (few'.trans_eq (lv ..).symm) mute level⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at my
    rcases my with rfl | rfl | rfl
    · rw [found, pl]; exact congrArg PMF.pure (eq_true ⟨fin, holds _ trivial⟩)
    · exact congrArg PMF.pure (eq_true (holds _ rfl))
    · exact congrArg PMF.pure (eq_true (holds _ fun _ => rfl))
theorem calls_falls {D : Form G V} (o : Threshold.Move (layered D) → Bool) {e : ℕ} (h : ∀ i, (o (.corrupt i)).toNat = e) :
    ∀ (l : List (Party G)) (f : _ → α) (n : ℕ), e * l.length ≤ n → Law.Calls o (f <$> l.mapM (fall D)) n
  | [], _, _, _ => trivial
  | j :: l, f, n, u => by
    rw [List.mapM_cons, List.length_cons, mul_add_one] at *
    refine ⟨by rw [h]; omega, fun r => ?_⟩
    have := calls_falls o h l (fun v => f (r :: v)) (n - e) (by omega)
    rw [h]
    rwa [← Functor.map_map] at this
theorem falls_counted {D : Form G V} {l : List (Party G)} (h : l.length ≤ 63) (a : α) :
    (∀ i, Law.Calls Threshold.Move.isOracle (afterFalls D l a i) 0) ∧ Common.Sends Threshold.Move.isOracle (afterFalls D l a) 63 :=
  ⟨fun _ => calls_falls _ (e := 0) (fun _ => rfl) l _ _ (by omega), fun _ => calls_falls _ (e := 1) (fun _ => rfl) l _ _ (by omega)⟩
theorem canBeWon : CanBeWon := fun k hk => by
  obtain ⟨D, l, f, no, s, x, w, c, a, b, len, leaves, m, bud, fg, sta, lv, fd⟩ := wins hk
  refine ⟨D, l, f, no, s, x, w, fits_large a b (by norm_num), len, fun _ => falls_counted (by omega), leaves, chance_pos _ (m _ f) ?_, fun level => chance_pos _ (m _ f) ?_,
    fun y my => chance_pos _ (m _ y) ?_⟩ <;> dsimp only <;> rw [fixed_bind]
  · rw [fg, PMF.pure_bind]; exact congrArg PMF.pure (eq_true ⟨trivial, bud⟩)
  · rw [lv, PMF.pure_bind]; exact congrArg PMF.pure (eq_true ⟨trivial, bud, sta⟩)
  · rw [fd y my, PMF.pure_bind]; exact congrArg PMF.pure (eq_true ⟨trivial, bud⟩)
theorem play_ask {D : Form G V} (o : Tables G) (z) (A : Threshold.Adversary (layered D) α) :
    fixed o (play D fun i => .ask (.oracle z) fun _ => A i) = fixed o (play D A) := by
  exact (fixed_bind ..).trans (Eq.trans (congrArg (PMF.bind _) (funext fun ⟨_, _, _⟩ => rfl)) (fixed_bind ..).symm)
open Shared.Gauss.Top (mass_one after_caps layered_shadow) in
theorem one_call {I Q : Type} {R : Q → Type} {o : Q → Bool} {x : Q} (h : o x = true) {p : Prog Q R α} (u : Law.Calls o p 0) :
    ∃ A : Quantum.Attacker I Q R α, A.Caps o 1 1 1 0 ∧ A.shadow = fun _ => .ask x fun _ => p :=
  ⟨Shared.Gauss.Top.layered x p, ⟨mass_one, fun _ => ⟨fun _ => ⟨h, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ u⟩⟩, funext (layered_shadow _ _)⟩
theorem canBeWonQuantum : CanBeWonQuantum := fun k hk => by
  obtain ⟨D, l, f, -, -, -, -, c, a, b, len, -, m, bud, fg, -⟩ := wins hk
  obtain ⟨u, v⟩ := falls_counted (D := D) (l := l) (by omega) f
  obtain ⟨A, caps, s⟩ := one_call (I := (types large Unit).Pub × (Party large → Option (layered D).State)) (x := .oracle (.inl (.h []))) rfl
    (u (([], ()), fun _ => none))
  refine ⟨D, l, f, .inl (.h []), A, fits_large a b (by norm_num), len, caps, ?_, s, ?_⟩ <;> rw [s]
  · exact fun i => ⟨Nat.zero_le _, fun _ => v i⟩
  · refine chance_pos (flatTable large) (y := (f, c)) ((play_ask _ _ (afterFalls D l f)).symm ▸ m _ f) ?_
    dsimp only
    rw [fixed_bind, fg, PMF.pure_bind]; exact congrArg PMF.pure (eq_true ⟨trivial, bud⟩)
end MoulinMajority.Adaptive.Sealed.Witness
