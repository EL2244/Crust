import Flurry.Proof.UnreadLog
import Common.MLDSA
import Common.Tools.Mean
import Common.Basic
import Common.Dist
import Common.Prog
import Common.Oracle
/-! # The step Unread: an opening that is drawn when it is shown seldom meets a logged input -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {φ α : Type}

/-- The count of openings. -/
@[irreducible] def seeds : ℝ≥0∞ := Fintype.card Seed
theorem seeds_eq : seeds = 2 ^ 384 := by rw [seeds, card_Seed]
/-- A uniform opening meets an input of the log with probability at most the log's length over the count of openings. -/
theorem hit_le (st : Label G) (L : List ((GIn G ⊕ Bytes) × Dig)) :
    mean (unif Seed) (fun sd => ind (∃ d, (Sum.inl (GIn.commit st sd), d) ∈ L)) ≤ L.length / seeds := by
  rw [seeds]
  refine mean_unif_set {sd | ∃ d, (Sum.inl (GIn.commit st sd), d) ∈ L} _ ?_
  let e : (GIn G ⊕ Bytes) × Dig → Seed := fun | (.inl (.commit _ sd), _) => sd | _ => 0
  calc _ ≤ ((L.map e).toFinset : Set Seed).encard := Set.encard_le_encard fun sd hd => by
        obtain ⟨d, h⟩ : ∃ d, (Sum.inl (GIn.commit st sd), d) ∈ L := hd
        simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map]; exact ⟨_, h, rfl⟩
    _ ≤ _ := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast (List.toFinset_card_le _).trans (List.length_map e).le
/-- A write at an input that the log lacks is the same with or without the watch. -/
theorem write_eq (K : Mid G) (st : Label G) (sd : Seed) (v) (h : ¬ ∃ d, (Sum.inl (GIn.commit st sd), d) ∈ K.log) :
    K.write False st sd v = K.write True st sd v := by simp only [Mid.write, h, and_false]
theorem write_le (K : Mid G) (st : Label G) (v) (F : Seed → Mid G → ℝ≥0∞) (h : ∀ sd K, F sd K ≤ 1) :
    mean (unif Seed) (fun sd => F sd (K.write False st sd v)) ≤
      mean (unif Seed) (fun sd => F sd (K.write True st sd v)) + K.log.length / seeds := by
  refine le_trans ?_ (add_le_add le_rfl (hit_le st K.log))
  rw [← mean_add]
  refine mean_mono _ fun sd _ => ?_
  by_cases e : ∃ d, (Sum.inl (GIn.commit st sd), d) ∈ K.log
  · rw [ind, if_pos e]; exact (h ..).trans le_add_self
  · rw [write_eq K st sd v e]; exact le_self_add

variable (g : (z : Bytes ⊕ Own G) → Plain G z) (A : Mat) (rho : Rho)
theorem over_opened_open (w : Prop) (m : Mem G) (o : ℕ) (k : Key G) (K : Mid G) (F : Option Seed × Mid G → ℝ≥0∞) :
    amean g ((opened A w).open m o k) K F = mean (unif Seed) fun sp => F (some sp,
      (K.write w (.piece k.grp k.i) sp (k.ds k.i, k.body - ofPlain (image A (K.x o)))).piece o k (K.x o)) :=
  (over_sample ..).trans (congrArg _ (funext fun _ => over_modify ..))
theorem over_opened_reveal (w : Prop) (m : Mem G) (τ k a ct) (K : Mid G) (F : Option Seed × Mid G → ℝ≥0∞) :
    amean g ((opened A w).reveal m τ k a ct) K F = mean (unif Seed) fun sd =>
      F (some sd, K.write w (k.token k.i) sd (a.cm, a.sw - tokenPad A k (K.x τ))) :=
  (over_sample ..).trans (congrArg _ (funext fun _ => over_modify ..))
theorem amean_add {p : MidAct G α} {n : ℕ} (hp : Adds n α p) {K : Mid G} {F F' : Option α × Mid G → ℝ≥0∞} {e : ℝ≥0∞}
    (h : ∀ r, r.2.log.length ≤ K.log.length + n → F r ≤ F' r + e) : amean g p K F ≤ amean g p K F' + e := by
  rw [amean, amean, ← mean_const (Common.fixed g (p.run K)) e, ← mean_add]
  exact mean_mono _ fun r hr => h r ((hp _).fixed g K le_rfl r hr)

theorem H_eq {c c' : MidCode G} (h : c.g = c'.g) (e : c.note = c'.note) : c.callG = c'.callG := by
  funext x; unfold Code.callG; rw [h, e]
theorem fips_eq {c c' : MidCode G} (h : c.h = c'.h) (e : c.note = c'.note) : c.callH = c'.callH := by
  funext x; unfold Code.callH; rw [h, e]
theorem opened_H : (guard (opened (G := G) A False)).callG = (guard (opened A True)).callG :=
  H_eq (congrArg Code.g (opened_eq A False True) :) (congrArg Code.note (opened_eq A False True) :)
theorem opened_fips : (guard (opened (G := G) A False)).callH = (guard (opened A True)).callH :=
  fips_eq (congrArg Code.h (opened_eq A False True) :) (congrArg Code.note (opened_eq A False True) :)
theorem share_le {l l' : ℕ} (h : l ≤ l') : (l : ℝ≥0∞) / seeds ≤ l' / seeds := by gcongr
theorem open_le (m : Mem G) (o : ℕ) (k : Key G) (K : Mid G) (F : Option Seed × Mid G → ℝ≥0∞) (hF : ∀ r, F r ≤ 1) :
    amean g ((guard (opened A False)).open m o k) K F ≤
      amean g ((guard (opened A True)).open m o k) K F + K.log.length / seeds := by
  rw [over_guard_open, over_guard_open]
  split_ifs
  · rw [over_opened_open, over_opened_open]
    exact write_le K _ _ (fun sp K' => F (some sp, K'.piece o k (K.x o))) fun _ _ => hF _
  · exact le_self_add
theorem reveal_le (m : Mem G) (τ k a ct) (K : Mid G) (F : Option Seed × Mid G → ℝ≥0∞) (hF : ∀ r, F r ≤ 1) :
    amean g ((guard (opened A False)).reveal m τ k a ct) K F ≤
      amean g ((guard (opened A True)).reveal m τ k a ct) K F + K.log.length / seeds := by
  rw [over_guard_reveal, over_guard_reveal]
  split_ifs
  · exact le_self_add
  · rw [over_opened_reveal, over_opened_reveal]
    exact write_le K _ _ (fun sd K' => F (some sd, K')) fun _ _ => hF _

/-- One step differs in the two games only if its opening meets the log. -/
theorem unread_step (x : Call G) (m : Mem G) (K : Mid G) (F : x.Reply × Mem G × Mid G → ℝ≥0∞) (hF : ∀ r, F r ≤ 1) :
    mean (atFixed g (guard (opened A False)) rho A x (m, K)) F ≤
      mean (atFixed g (guard (opened A True)) rho A x (m, K)) F + (K.log.length + 2 : ℕ) / seeds := by
  by_cases hx : x.writes = false
  · unfold atFixed; rw [step_opened_other A rho x hx False True]; exact le_self_add
  have P := (parts_opened A True m).guard graded_adds
  cases x with
  | «open» o e sum =>
    rw [mean_open, mean_open, opened_H]
    rcases m.offers o with _ | a
    · simp only [Option.elim_none]; exact le_self_add
    simp only [Option.elim_some]
    split_ifs
    · refine amean_add g (P.h (.key e)).1 ?_
      rintro ⟨_ | kid, s⟩ hs
      · simp only [Option.elim_none]; exact le_self_add
      simp only [Option.elim_some]
      exact (open_le g A m o _ s _ fun _ => hF _).trans (add_le_add le_rfl (share_le (hs.trans (Nat.le_succ _))))
    · exact le_self_add
  | reveal κ τ salt S L sum msg =>
    rw [mean_reveal, mean_reveal, opened_fips]
    rcases m.keys κ with _ | k
    · simp only [Option.elim_none]; exact le_self_add
    simp only [Option.elim_some]
    rcases k.done with _ | d
    · simp only [Option.elim_none]; exact le_self_add
    rcases m.tokens τ with _ | a
    · simp only [Option.elim_none, Option.elim_some]; exact le_self_add
    simp only [Option.elim_some]
    split_ifs
    · have hm : Adds 2 _ (liftM (muOf (guard (opened (G := G) A True)).callH d.1 msg) : MidAct G Bytes) := by
        rw [lift_muOf]
        exact graded_adds.bind _ _ _ _ 1 1 (P.f _).1 fun _ => graded_adds.back (P.f _).1 _
      refine amean_add g hm ?_
      rintro ⟨_ | mu, s⟩ hs
      · simp only [Option.elim_none]; exact le_self_add
      simp only [Option.elim_some]
      exact (reveal_le g A m τ k a _ s _ fun _ => hF _).trans (add_le_add le_rfl (share_le hs))
    · exact le_self_add
  | _ => exact absurd rfl hx

theorem unread_worth (fin : φ → Mem G × Mid G → ℝ≥0∞) (hfin : ∀ a s, fin a s ≤ 1) (l : ℕ) (p : Prog (Call G) Call.Reply φ) :
    ∀ n s, p.Calls (!·.isHash) n → s.2.log.length + (2 * G.N + 8) * n ≤ l →
      worth (atFixed g (guard (opened A False)) rho A) fin p s ≤
        worth (atFixed g (guard (opened A True)) rho A) fin p s + n * (l / seeds) := by
  induction p with
  | ret f => intro n s _ _; rw [worth_ret, worth_ret]; exact le_self_add
  | draw q k ih =>
    intro n s h hl
    rw [worth_draw, worth_draw, ← mean_const q (n * (l / seeds)), ← mean_add]
    exact mean_mono _ fun b _ => ih b n s (h b) hl
  | ask x k ih =>
    rintro n ⟨m, K⟩ ⟨h1, h2⟩ hl
    rw [worth_ask, worth_ask]
    cases hx : x.isHash with
    | true =>
      have hw : x.writes = false := by cases x <;> first | rfl | simp [Call.isHash] at hx
      have e : atFixed g (guard (opened A False)) rho A x = atFixed g (guard (opened A True)) rho A x := by
        unfold atFixed; rw [step_opened_other A rho x hw False True]
      rw [e, ← mean_const (atFixed g (guard (opened A True)) rho A x (m, K)) (n * (l / seeds)), ← mean_add]
      refine mean_mono _ fun r hr => ih r.1 n r.2 (by simpa [hx] using h2 r.1) ?_
      rw [hash_keeps g _ rho A x hx _ r hr]; exact hl
    | false =>
      simp only [hx, Bool.not_false, Bool.toNat_true] at h1 h2
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h1
      refine (unread_step g A rho x m K _ fun r => worth_le _ _ hfin _ _).trans ?_
      rw [Nat.cast_succ n, add_mul, one_mul, ← add_assoc,
        ← mean_const (atFixed g (guard (opened A True)) rho A x (m, K)) (n * (l / seeds)), ← mean_add]
      dsimp only at hl
      refine add_le_add (mean_mono _ fun r hr => ih r.1 n r.2 (h2 r.1) ?_) (share_le (by nlinarith))
      have := fx_leaves g (log_step A True rho x (m, K)) r hr
      dsimp only at this
      nlinarith

theorem unread : Unread := by
  intro G E 𝒜 qS qD v _ _ hs
  have h : safe (opened · False) E 𝒜 ≤ 1 * safe (opened · True) E 𝒜 + qS * ((mine G qS : ℕ) / seeds) := by
    refine chance_le _ _ fun g => ?_
    rw [one_mul, mean_game, mean_game, ← mean_const (unif Mat) (qS * _), ← mean_add]
    refine mean_mono _ fun A _ => ?_
    simp only [show ∀ F, mean (pure (Mid.empty (G := G) 0)) F = F (.empty 0) from fun _ => mean_pure _ _]
    rw [← mean_const (unif Rho) (qS * _), ← mean_add]
    refine mean_mono _ fun rho _ => ?_
    rw [ends_eq g _ rho A (opened_fips A)]
    refine unread_worth g A rho _ (fun _ _ => mean_le _ fun _ _ => ?_) _ (𝒜 rho A) qS _ (hs rho A).1 ?_
    · unfold ind; split_ifs <;> simp
    · show 0 + _ ≤ (2 * G.N + 8) * (qS + 1)
      nlinarith
  rw [one_mul, seeds_eq] at h
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨chance_ne_top _, by finiteness⟩) h).trans (le_of_eq ?_)
  refine (ENNReal.toReal_add (chance_ne_top _) (by finiteness)).trans (congrArg _ ?_)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [← mul_div_assoc, mul_comm]
end Flurry
