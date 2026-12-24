import Graupel.Moves.Proof.OuterJoin
import Graupel.Proof.Resharing.OutRisk
/-! # Across resharing under adaptive corruption: repeated strings and collisions of the hash -/
noncomputable section
namespace Graupel.Reshare.Moves.Outside
open Classical Finset Function Common Common.Threshold Common.Hop
open Common (Game avg avg_pure)
open Graupel.Falls.Mirror (pure_le leaves_fixed odds_run)
open Graupel.Proof.Text (map_twice then_map leaves_serve leaves_then lazy_of_fixed)
open Graupel.Reshare.Out (Rare fails fails_le fails_none falls left_anti left_zero misses card_bytes)
open Graupel.Tamper.Release (Test)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (S : Source) (test test' : Test E) (pass : Keys → Bool)
attribute [local irreducible] Tamper.Short rings

/-- An event that reads the last state alone. -/
theorem judged_le (G) (P : Flat F → Prop) (f t) (i : ∀ _ : Read, Decidable (P t)) :
    fixed G ((fun r => @decide (P t) (i r)) <$> judging F f t) true ≤ PMF.pure (decide (P t)) true := by
  rw [fixed_map, map_true]
  exact le_trans (by exact avg_le_avg fun r _ => (avg_pure _ indB).ge.trans ((avg_true _).trans_le (pure_le id))) (avg_const ..).le

/-! ## Repeated strings -/
/-- The number of batches and runs that were started is at most this count. -/
def started (w : Log (scheme F)) : ℕ := blocks w + requests w
def counted (t : Flat F) : ℕ := t.1.elim (fun _ => 0) (started F ·.2.log)
/-- No string repeats, and each string belongs to a start. -/
def Unrepeated (t : Flat F) : Prop := ∀ b g, t.1 = .inr (b, g) → g.trace.strings.Nodup ∧ g.trace.strings.length ≤ started F g.log
theorem rare_step (G) (y) (t : Flat F) (good : Unrepeated F t) : Rare (fixed G (moving F S test pass y t)) (Unrepeated F ·.2) (counted F ·.2)
    (counted F t) (2 ^ 64 + 2 ^ 32) (2 ^ 384)⁻¹ := by
  have calm {p : Prog _ Query.Ans (Replies F S y × Flat F)} (h : Leaves (fun r => Unrepeated F r.2 ∧ counted F t ≤ counted F r.2) p) :
    Rare (fixed G p) (Unrepeated F ·.2) (counted F ·.2) (counted F t) (2 ^ 64 + 2 ^ 32) (2 ^ 384)⁻¹ := .inl (leaves_fixed G h)
  obtain ⟨⟨a, w⟩ | ⟨b, g⟩, v⟩ := t
  · rcases y with (y | d) | c
    · refine .inl fun r m => ?_
      rw [moving_early] at m
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact ⟨nofun, Nat.zero_le _⟩
    · cases a; · exact calm ⟨nofun, le_rfl⟩
      exact calm ⟨fun _ _ e => by cases e; exact ⟨List.nodup_nil, Nat.zero_le _⟩, Nat.zero_le _⟩
    · cases a; exacts [calm fun _ => ⟨nofun, le_rfl⟩, calm ⟨nofun, le_rfl⟩]
  have good := good b g rfl
  have keep {g' : Players F} (v') (e : g'.trace.strings = g.trace.strings) (le : started F g.log ≤ started F g'.log) :
      Unrepeated F (.inr (b, g'), v') ∧ counted F (.inr (b, g), v) ≤ counted F (.inr (b, g'), v') :=
    ⟨fun _ _ u => by cases u; exact e ▸ ⟨good.1, good.2.trans le⟩, le⟩
  rcases y with ((z | ⟨i, r, x⟩ | i | _) | d) | c
  rotate_left 3
  iterate 3 exact calm (keep _ rfl le_rfl)
  · rw [moving_late, playing, serve_map, map_twice]; exact calm (leaves_map _ fun _ => keep _ rfl le_rfl)
  swap
  · rw [moving_late, playing]
    split_ifs; · exact calm (keep _ rfl le_rfl)
    refine calm (leaves_then (leaves_serve (P := fun r => r.2 = { g with log := g.log.add (.corrupt i) })
      (leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => rfl) _ _) fun r e => ?_)
    rw [e]; exact keep _ rfl (Nat.add_le_add (Nat.le_add_left ..) (Nat.le_add_left ..))
  erw [moving_step]
  split_ifs with ok; swap; · exact calm (keep _ rfl le_rfl)
  have grows (u y) : started F g.log ≤ started F (stepped F test g i r x u y).log := Nat.add_le_add (Nat.le_add_left ..) (Nat.le_add_left ..)
  obtain ⟨nd, ⟨n, none⟩ | ⟨starts, -, one⟩⟩ := step_fed (knowing F (rolled F g x).1 (g.core i)) r x
  · refine calm fun u => leaves_then (leaves_serve (P := fun y => y.2.strings = g.trace.strings) ?_ _ _) fun y e => keep _ e (grows ..)
    unfold coded
    rw [fed_quiet n]
    generalize (knowing F (rolled F g x).1 (g.core i)).step r x = p at n none
    have all : ∀ l, Leaves (fun y => y.2.strings = l.strings) (p.serve (serving F g.handle i (rolled F g x).1 (g.marks.holds i)) l) := by
      induction p with
      | ret => exact fun _ => rfl
      | draw => exact n.elim
      | ask y k ih =>
        refine fun l => leaves_bind (serving_leaves F _ _ _ _ y l) fun a e => leaves_imp (ih a.1 (n _) ((Nat.zero_sub _) ▸ none.2 _) a.2) fun _ e' => ?_
        have := none.1
        cases h : stringOf y <;> simp_all
    exact all (traced F g x)
  have more (u y) : started F g.log < started F (stepped F test g i r x u y).log := by
    rcases starts with ⟨t, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact Nat.add_lt_add_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.succ_pos _)) (Nat.le_add_left ..)
    · exact Nat.add_lt_add_of_le_of_lt (Nat.le_add_left ..) (Nat.lt_add_of_pos_left Nat.one_pos)
  have cap (u y) : started F (stepped F test g i r x u y).log ≤ 2 ^ 64 + 2 ^ 32 := by
    refine Nat.add_le_add (le_of_eq_of_le ?_ ok.2.1.1) (le_of_eq_of_le ?_ ok.2.1.2.2) <;> rcases starts with ⟨t, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  refine .inr ⟨leaves_fixed G fun u => leaves_map _ fun _ => ⟨more .., cap ..⟩, ?_⟩
  refine (avg_bind ..).trans_le ((misses g.trace.strings.toFinset (fun _ => (avg_le_avg fun _ _ => fails_le _).trans (avg_const ..).le)
    fun u new => ?_).trans ?_)
  · refine fails_none (leaves_fixed G (leaves_then (leaves_serve (serving_strings F _ _ _ _ (nd u) (one u).1 (one u).2 _) _ _) ?_))
    rintro y ⟨m, le, e⟩ _ _ ⟨⟩
    have := more u y.1
    erw [e]
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · exact ⟨good.1, good.2.trans this.le⟩
    · exact ⟨List.nodup_cons.2 ⟨fun m => new (List.mem_toFinset.2 m), good.1⟩, Nat.succ_le_of_lt (good.2.trans_lt this)⟩
  · rw [card_bytes]; exact mul_le_mul_left (Nat.cast_le.2 ((List.toFinset_card_le _).trans good.2)) _
variable {S} (A : Adversary F S)
theorem strings_fixed (G) : fixed G (play (starting F) (moving F S test pass)
    (fun f t => (fun _ => @decide (¬ Unrepeated F t) (propDecidable _)) <$> judging F f t) A) true ≤ Out.left (2 ^ 64 + 2 ^ 32) 0 (2 ^ 384)⁻¹ := by
  rw [(fixes _ _ _ _ _ _ _ Query.law _ _ _ _).1 G, starting, fixed_bind, avg_bind]
  refine (avg_le_avg fun k _ => ?_).trans (avg_const ..).le
  rw [fixed_map, avg_map]
  refine (avg_le_avg fun d _ => ?_).trans (avg_const ..).le
  refine le_trans ?_ (falls _ (Unrepeated F) (counted F) _ _ (rare_step F S test pass G) (A (fill 0 d.1.table, k.1)) (waits F k d) fun _ _ e => by cases e)
  refine avg_le_avg fun r _ => (judged_le F G (¬ Unrepeated F ·) r.1 r.2 _).trans ?_
  unfold fails; beta_reduce; split_ifs with h; exacts [by simp [h], PMF.coe_le_one ..]
set_option exponentiation.threshold 400 in
theorem strings_le : (result F S test pass fun _ t _ => ¬ Unrepeated F t).chance A ≤ 1 / 2 ^ 256 := by
  have e : (1 / 2 ^ 256 : ℝ) = ((2 ^ 256)⁻¹ : ℝ≥0∞).toReal := by simp
  have top : ((2 ^ 256)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  have num : Out.left (2 ^ 64 + 2 ^ 32) 0 (2 ^ 384)⁻¹ ≤ (2 ^ 256)⁻¹ := (left_zero (m := 2 ^ 128) (by norm_num)).trans (by
    rw [show (2 ^ 384 : ℝ≥0∞) = 2 ^ 128 * 2 ^ 256 by rw [← pow_add], ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul])
  rw [result, flat, chance_on, e]
  refine ENNReal.toReal_mono top ((lazy_le Query.law _ (pure false) (pure false) 0 _
    fun G => le_add_left ((strings_fixed F test pass A G).trans num)).trans ?_)
  simp only [lazy_pure, zero_mul, zero_add, PMF.pure_apply, Bool.true_eq_false, if_false, le_refl]

/-! ## Collisions -/
/-- The record and the test at the change alter no reply. -/
theorem playing_blind (x) (g : Players F) (l) : (fun r => (r.1, { r.2 with record := [] })) <$> playing F test x g =
    (fun r => (r.1, { r.2 with record := [] })) <$> playing F test' x { g with record := l } := by
  rcases x with z | ⟨i, r, x⟩ | i | _
  · exact (map_twice ..).trans (Eq.symm (map_twice ..))
  · erw [playing_step, playing_step]
    split_ifs; swap; · rfl
    exact congrArg (Prog.draw _) (funext fun u => (map_twice ..).trans (Eq.symm (map_twice ..)))
  · simp only [playing]
    split_ifs; · rfl
    simp only [then_map, map_twice]
  · rfl
/-- The states differ in the record and in the test at the change alone. -/
inductive Blind : Flat F → Flat F → Prop
  | before (w v) : Blind (.inl w, v) (.inl w, v)
  | after (b g l v) : Blind (.inr (b, g), v) (.inr (true, { g with record := l }), v)
/-- Two inputs of the trace or two records have one hash. -/
def Twinned (t : Flat F) : Prop := (∃ b g, t.1 = .inr (b, g) ∧ (twins F g.trace.hashed).isSome) ∨ (twins F (records t.2.log)).isSome
theorem twins_spec {l x} (h : twins F l = some x) : x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2 :=
  of_decide_eq_true (List.find?_some (p := fun x : Hashed E L × Hashed E L => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) h)
theorem collision_le : (result F S test pass fun _ t _ => Twinned F t).chance A ≤ advCollision F A := by
  have e : advCollision F A = Game.chance (real F fun o v => decide (∃ x ∈ o.or (twins F (records v.log)), x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))
      ((players F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ g => pure (twins F g.trace.hashed)) none).run A) := by
    rw [advCollision, collision, toCollision, composes, odds_run, chance_eq]; rfl
  rw [e, real_eq, result, flat, flat]
  refine on_le Query.law (fun _ => Blind F) (fun G Φ Φ' le => ?_) (fun G y s t Φ Φ' h le => ?_) (fun G f s t h => ?_) A
  · simp only [starting, fixed_bind, fixed_map, avg_bind, avg_map]
    exact ENNReal.tsum_le_tsum fun k => mul_le_mul_right (avg_le_avg fun d _ => le _ _ _ (.before ..)) _
  · have now {a b} (h : Φ a ≤ Φ' b) : avg (.pure a) Φ ≤ avg (.pure b) Φ' := (avg_pure ..).trans_le (h.trans_eq (avg_pure ..).symm)
    rcases h with ⟨⟨a, w⟩, v⟩ | ⟨b, g, l, v⟩ <;> rcases y with (y | d) | c
    · rw [moving_early, moving_early, avg_map, avg_map]; exact avg_le_avg fun _ _ => le _ _ _ (.before ..)
    · cases a; exacts [now (le _ _ _ (.before ..)), now (le _ _ _ (.after _ _ [] _))]
    · cases a
      exacts [below_bind (S.draw c w.κ) (Rel := fun a b => Φ a ≤ Φ' b) (fun _ => below_pure rfl rfl (le _ _ _ (.before ..))) _ _ fun _ _ => id,
        now (le _ _ _ (.before ..))]
    · rw [moving_late, moving_late, fixed_map, fixed_map, avg_map, avg_map]
      have := congrArg (fun p => fixed G (p.serve (direct F) v)) (playing_blind F test (fun _ _ _ _ _ => True) y g l)
      simp only [serve_map, fixed_map] at this
      refine below_same _ _ this _ _ ?_
      rintro ⟨⟨_, ⟨⟩⟩, _⟩ ⟨⟨_, ⟨⟩⟩, _⟩ ⟨⟩
      exact le _ _ _ (.after ..)
    all_goals exact now (le _ _ _ (.after ..))
  · refine (judged_le F G (Twinned F) f s _).trans ?_
    have found {o o' : Option (Hashed E L × Hashed E L)} (a : ∀ x ∈ o, x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)
        (b : ∀ x ∈ o', x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2) (h : o.isSome ∨ o'.isSome) : ∃ x ∈ o.or o', x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2 := by
      cases o
      · obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (h.resolve_left nofun); exact ⟨x, rfl, b x rfl⟩
      · exact ⟨_, rfl, a _ rfl⟩
    rcases h with ⟨w, v⟩ | ⟨b, g, l, v⟩
    · exact pure_le fun h => found nofun (fun _ => twins_spec F) (.inr (h.resolve_left fun ⟨_, _, e, _⟩ => nomatch e))
    · exact pure_le fun h => found (fun _ => twins_spec F) (fun _ => twins_spec F) (h.imp_left fun ⟨_, _, e, h⟩ => by cases e; exact h)
end Graupel.Reshare.Moves.Outside
