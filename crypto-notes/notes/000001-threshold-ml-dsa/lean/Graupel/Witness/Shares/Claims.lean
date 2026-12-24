import Graupel.Proof.Release.Nearest
import Graupel.Witness.Correct
import Graupel.Witness.Reuse.Claims
import Graupel.Witness.Shares.Spec
/-! # Graupel: T shares give the signing key -/
noncomputable section
namespace Graupel.Shares
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Reuse Graupel.Live Graupel.Proof
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {msg : Bytes}

/-- The keys on which each encryption of c s1 has a small error. -/
def Short (κ : Keys) : Prop := ∀ c, GoodChallenge c →
  Within (fun i : Fin (5 * 256) => coefficients (phase κ.ok (κ.table.ctResponse c)) (i.castLE (by decide)))
    (fun i => (scale c κ.s.1 i : ℤ) / q) ((49 * 42200 + 49 * 15 * √1280 / 2) / realQ)
theorem long_rare : (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (¬ Short κ)) ≤ 2 ^ (-193 : ℝ) := by
  obtain ⟨⟨E, none⟩, idle⟩ := Evaluator.idle
  have h := inexact_le (E := E) (T := 1) (N := 1) (C := ∅) le_rfl (by decide) one_pos le_rfl (idle E none)
  have less : (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (¬ Short κ)) ≤
      (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (¬ Two.Up.Setup.Exact (setup E 1 1 ∅) κ.below)) :=
    random_mono fun g => fixed_mono (sure_all _ fun κ => by
      by_cases s : Short κ
      · exact (fixed_zero (p := pure _) (not_not.2 s)).trans_le zero_le
      · rw [fixed_one (p := pure (¬ Two.Up.Setup.Exact (setup E 1 1 ∅) κ.below)) fun e => s e.row]; exact PMF.coe_le_one ..)
  refine less.trans ?_
  rw [Env.Pr, Out.law_random, bind_pure_comp, lazy_map]
  exact ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg zero_le_two _) (by rw [zero_add] at h; exact h)
theorem opened_eq {κ : Keys} (s : Short κ) {c} (good : GoodChallenge c) :
    opened κ.table (ringElement κ.ok) c = scale c (modq κ.s.1) := funext fun i => by
  have root : √1280 ≤ 36 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  obtain ⟨e, small, near⟩ := Actual.Wit.Within.«at» (s c good) (by unfold realQ; positivity) i
  have same : scale c (modq κ.s.1) i = (scale c κ.s.1 i : ℤ) := by
    simp only [scale, ringMul, modq]; push_cast; exact sum_congr rfl fun _ _ => by split_ifs <;> simp
  rw [same]
  generalize (scale c κ.s.1 i : ℤ) = z at near ⊢
  have q0 : (0 : ℤ) < q := by decide
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z q0.ne')
  have lt : k < q := by exact_mod_cast hk ▸ Int.emod_lt_of_pos z q0
  have split : (z : ℝ) / q + e = k / q + e + (z / q : ℤ) := by
    have : (z : ℝ) = k + q * (z / q : ℤ) := by exact_mod_cast (hk ▸ Int.emod_add_mul_ediv z q).symm
    rw [this]; field_simp; ring
  have whole : (((z / q : ℤ) : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff _).2 ⟨z / q, by simp⟩
  rw [EqModOne, split, AddCircle.coe_add, whole, add_zero] at near
  refine (congrArg Nat.cast (Release.nearest_eq lt near ?_)).trans ?_
  · have : (49 * 42200 + 49 * 15 * √1280 / 2) / realQ ≤ 1 / 2 ^ 100 := by
      rw [div_le_iff₀ (by norm_num [realQ])]; norm_num [realQ]; linarith
    exact (mul_le_mul_of_nonneg_right (small.trans this) (by positivity)).trans_lt (by norm_num [q])
  · rw [← ZMod.intCast_mod z q, hk, Int.cast_natCast]
theorem joined_eq (pos : 0 < T) (many : T ≤ #C) {κ a K} {y : Party → Option (State E)}
    (h : ∀ i ∈ C, y i = some ((dealtBy F T N κ a K).state E T N i)) : joined C y = ringElement κ.ok :=
  (sum_congr rfl fun j m => by rw [h j m]; rfl).trans (Luck.Close.shares_open F (N := N) κ a pos many)
theorem regroup {α β γ δ : Type} (p : Prog Oracle Oracle.Ans α) (d : α → Prog Oracle Oracle.Ans β) (f : β → γ)
    (s : γ → Prog Oracle Oracle.Ans δ) (w : δ → Prog Oracle Oracle.Ans Prop) :
    (f <$> (p >>= d) >>= s) >>= w = p >>= fun a => (f <$> d a >>= s) >>= w := by
  simp only [LawfulMonad.bind_assoc, map_eq_pure_bind]
/-- An adversary that wins on all keys with short errors. -/
theorem on_short {α : Type} {win : Goal (scheme F T N) α} {A : Threshold.Adversary (scheme F T N) α}
    (h : ∀ g κ a K (y : Party → Option (State E)), Opens κ.table.pk (modq κ.s.1) → Short κ →
      (∀ i ∈ C, y i = some ((dealtBy F T N κ a K).state E T N i)) → Plays g (A (κ.table, y)) ((dealtBy F T N κ a K).start F C) fun r => Sure g (win r.1 r.2) id) :
    1 - 2 ^ (-193 : ℝ) ≤ (model F T N).adv (.random Oracle.dist) C win A := by
  obtain ⟨rest, game, sure⟩ : ∃ rest, (model F T N).game C win A = keyGen >>= rest ∧
      ∀ g κ, Opens κ.table.pk (modq κ.s.1) → Short κ → Sure g (rest κ) id := by
    refine ⟨_, regroup keyGen _ _ _ _, fun g κ o s => sure_bind.2 (sure_bind.2 (sure_map.2 ?_))⟩
    exact sure_skip fun a => sure_skip fun K => sure_pure.2 (h g κ a K _ o s fun _ m => if_pos m)
  have keys (g) : Sure g keyGen fun κ => Opens κ.table.pk (modq κ.s.1) :=
    fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ => opens_key _ _ hs
  have sum := random_le Oracle.dist (p := keyGen >>= fun _ => pure True) (p' := keyGen >>= rest)
    (p'' := keyGen >>= fun κ => pure (¬ Short κ)) fun g => fixed_le ((keys g).mono fun κ o => (PMF.coe_le_one ..).trans (by
      by_cases s : Short κ
      · rw [fixed_one (sure g κ o s)]; exact le_self_add
      · rw [fixed_one (p := pure (¬ Short κ)) s]; exact le_add_self))
  rw [chance_one (p := keyGen >>= fun _ => pure True) _ fun g => sure_skip fun _ => trivial, ← game] at sum
  exact sub_le_iff_le_add.2 (sum.trans (add_le_add le_rfl long_rare))
/-- The forger reaches each goal that a valid signature under the dealt key reaches at the start of the game. -/
theorem reaches {c c'} (good : GoodChallenge c) (good' : GoodChallenge c') (unit : UnitQ (c - c')) (pos : 0 < T) (many : T ≤ #C)
    {win : Goal (scheme F T N) (Forgery types)} (h : ∀ g (D : Dealt) σ, Sure g (accepts (fun x => call (Oracle.H x)) 55 D.table.pk msg σ) id →
      Sure g (win ⟨⟨D.table.pk, committee T N⟩, msg, σ⟩ (D.start F C)) id) :
    1 - 2 ^ (-193 : ℝ) ≤ (model F T N).adv (.random Oracle.dist) C win (thief F T N C c c' msg) :=
  on_short fun g κ a K y o s held => by
    have key : divide (c - c') (opened κ.table (ringElement κ.ok) c - opened κ.table (ringElement κ.ok) c') = modq κ.s.1 := by
      rw [opened_eq s good, opened_eq s good', scale_sub_left, divide_scale unit]
    rw [← key, ← joined_eq pos many held] at o
    refine Plays.map (Sure.mono (plays_asks (sure_signZero _) _) ?_)
    rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    exact h g (dealtBy F T N κ a K) _ (signedZero_accepted o)
/-- With no request, a valid signature counts if fewer than T members of the committee are corrupt. -/
theorem counts (few : #{j ∈ C | j.val < N} < T) (moment) (D : Dealt) (σ)
    (ok : Sure g (accepts (fun x => call (Oracle.H x)) 55 D.table.pk msg σ) id) :
    Sure g (goal F T N moment ⟨⟨D.table.pk, committee T N⟩, msg, σ⟩ (D.start F C)) id := by
  have h := shape_start (F := F) (T := T) (N := N) (C := C) D
  have short {k} {P : Party → Prop} (no : ∀ c, ¬ P c) :
      ¬ (model F T N).Enough (D.start F C : Conf F T N).log ⟨k, committee T N⟩ P := fun enough =>
    (few.trans_le (le_trans enough (card_le_card fun c m => mem_filter.2 ⟨not_not.1 ((honest_iff h ..).not.1
      ((mem_filter.1 m).2.resolve_left (no c))), (mem_filter.1 (mem_filter.1 m).1).2⟩))).false
  have reach {k} (l : (model F T N).Reach (D.start F C : Conf F T N).log true ⟨D.table.pk, committee T N⟩ k) :
      k = ⟨D.table.pk, committee T N⟩ := by
    induction l with
    | first => rfl
    | next _ s ih => subst ih; obtain ⟨aux, s⟩ := s; exact (short (fun _ ⟨_, _, _, u⟩ => h.started _ _ _ u) s).elim
  refine sure_map.2 (sure_map.2 (ok.mono fun _ v => ⟨⟨v, .inl rfl, fun k l => ?_⟩, ?_⟩))
  · rw [reach l]
    exact (card_le_card fun c m => mem_filter.2 ⟨not_not.1 ((honest_iff h ..).not.1 (mem_filter.1 m).2),
      (mem_filter.1 (mem_filter.1 m).1).2⟩).trans_lt few
  · cases moment <;> intro y k l <;> rw [line_eq h (fun _ _ _ _ _ => id) l] <;> rintro ⟨r, -, enough, -⟩
    exacts [short (fun _ ⟨_, _, _, u, _⟩ => h.started _ _ _ u) enough, short (fun _ ⟨_, _, _, _, u, _⟩ => h.started _ _ _ u) enough]
theorem claims : Claims := ⟨_, _, fun _ _ _ _ _ _ pos many =>
  ⟨fun _ => ⟨⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩,
  reaches Sign.cok_chal other_good differ pos many fun _ _ _ => id,
  fun few moment => reaches Sign.cok_chal other_good differ pos many fun _ => counts few moment⟩⟩
end Graupel.Shares
