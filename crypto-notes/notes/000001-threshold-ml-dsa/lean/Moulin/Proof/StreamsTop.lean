import Moulin.Proof.StreamsSend
/-! # Mask streams: the check of the seeds, and the theorem -/
noncomputable section
namespace Moulin.Streams
open Classical Common Finset Function
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {n N : ℕ} [Nonempty (Fin N)]

/-- The simulator has answered `x` with `v`. -/
def Read (p : Record N) (s : Sim n N) (x : MaskIn n N) (v : Mask) : Prop :=
  if p.Shows x.2.1 ∧ x.2.2 = s.ws (x.1, x.2.1) then s.str x.1 x.2.1 = some v.2 else s.M x = some v
def Grows (s s' : Sim n N) : Prop :=
  s'.ws = s.ws ∧ (∀ a i v, s.str a i = some v → s'.str a i = some v) ∧ ∀ x v, s.M x = some v → s'.M x = some v
theorem Read.grows {p : Record N} {s s' : Sim n N} {x v} (h : Read p s x v) (g : Grows s s') : Read p s' x v := by
  unfold Read at h ⊢
  rw [g.1]; split_ifs at h ⊢; exacts [g.2.1 _ _ _ h, g.2.2 _ _ h]
theorem mask_support {p : Record N} {s : Sim n N} {sum x r} (h : r ∈ (s.mask p sum x).support) :
    Read p r.2 x r.1 ∧ Grows s r.2 := by
  obtain ⟨a, i, w⟩ := x
  by_cases c : p.Shows i ∧ w = s.ws (a, i)
  · simp only [Sim.mask, if_pos c, PMF.mem_support_map_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    refine ⟨(if_pos c).mpr (by simp only [update_self]), rfl, fun b k u hu => ?_, fun _ _ h => h⟩
    by_cases e : b = a
    · subst e
      by_cases e : k = i
      · subst e
        rw [hu, Option.elim_some, PMF.mem_support_pure_iff] at hv
        simp only [update_self, hv]
      · simpa only [update_self, update_of_ne e] using hu
    · simpa only [update_of_ne e] using hu
  · simp only [Sim.mask, if_neg c, PMF.mem_support_map_iff, lookup] at h
    obtain ⟨u, hu, rfl⟩ := h
    rcases hT : s.M (a, i, w) with _ | v <;> rw [hT] at hu
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
      refine ⟨(if_neg c).mpr (update_self ..), rfl, fun _ _ _ h => h, fun y u hy => ?_⟩
      have : y ≠ (a, i, w) := fun e => by rw [e, hT] at hy; cases hy
      exact (update_of_ne this ..).trans hy
    · cases (PMF.mem_support_pure_iff ..).1 hu
      exact ⟨(if_neg c).mpr hT, rfl, fun _ _ _ h => h, fun _ _ h => h⟩
theorem readAll_support {p : Record N} {sum} {a : Fin n} {seeds} (l : List (Fin N)) : ∀ {s : Sim n N} {r},
    r ∈ (readAll p sum a seeds l s).support → (∀ j ∈ l, Read p r.2 (a, j, seeds j) (r.1 j)) ∧ Grows s r.2 := by
  induction l with
  | nil => intro s r h; cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨nofun, rfl, fun _ _ _ h => h, fun _ _ h => h⟩
  | cons j l ih =>
    intro s r h
    obtain ⟨u, hu, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    obtain ⟨r1, g1⟩ := mask_support hu
    obtain ⟨r2, g2⟩ := ih hv
    refine ⟨fun k hk => ?_, g2.1.trans g1.1, fun _ _ _ h => g2.2.1 _ _ _ (g1.2.1 _ _ _ h), fun _ _ h => g2.2.2 _ _ (g1.2.2 _ _ h)⟩
    by_cases e : k = j
    · subst e; simpa only [update_self] using r1.grows g2
    · simpa only [update_of_ne e] using r2 k ((List.mem_cons.1 hk).resolve_left e)

def reads (a : Fin n) (seeds : Fin N → Bits 512) (ω : Coins n N) (l : List (Fin N)) : Fin N → Mask :=
  l.foldr (fun j r => update r j (ω.2.1 (a, j, seeds j))) 0
def readsI (a : Fin n) (seeds : Fin N → Bits 512) (l : List (Fin N)) (t : Ideal n N) :
    PMF ((Fin N → Mask) × Ideal n N) :=
  (readAll (t.p a) (t.sum a) a seeds l t.s).map fun r => (r.1, { t with s := r.2 })
theorem reads_mem (a : Fin n) (seeds ω) {l : List (Fin N)} {j} (h : j ∈ l) : reads a seeds ω l j = ω.2.1 (a, j, seeds j) := by
  induction l with
  | nil => cases h
  | cons k l ih =>
    by_cases e : j = k
    · subst e; exact update_self ..
    · exact (update_of_ne e ..).trans (ih ((List.mem_cons.1 h).resolve_left e))
theorem couples_reads (a : Fin n) (seeds) (l : List (Fin N)) :
    Couples l.length (fun ω p => (reads a seeds ω l, p)) (readsI a seeds l) := by
  induction l with
  | nil =>
    intro m t G V V' V1 h
    have e : readsI a seeds [] t = .pure (0, t) := PMF.pure_map ..
    rw [e, mean_pure]
    exact h (0, t) (by rw [e]; exact (PMF.mem_support_pure_iff ..).2 rfl) G
  | cons j l ih =>
    intro m t G V V' V1 h
    have e : readsI a seeds (j :: l) t = (simulate (.mask (a, j, seeds j)) t).bind fun r =>
        (readsI a seeds l r.2).map fun r' => (update r'.1 j r.1, r'.2) := by
      simp only [readsI, readAll, simulate, PMF.bind_map, PMF.map_bind, PMF.map_comp]; rfl
    have := couples_mask (a, j, seeds j) (m + l.length) t G (fun v ω p => V (update (reads a seeds ω l) j v) ω p)
      (fun r => mean (readsI a seeds l r.2) fun r' => V' (update r'.1 j r.1, r'.2)) (fun _ _ _ => V1 ..) fun r hr g =>
        ih m r.2 g (fun u ω p => V (update u j r.1) ω p) _ (fun _ _ _ => V1 ..) fun r' hr' g' =>
          h (update r'.1 j r.1, r'.2) (by
            rw [e]; exact (PMF.mem_support_bind_iff ..).2 ⟨r, hr, (PMF.mem_support_map_iff ..).2 ⟨r', hr', rfl⟩⟩) g'
    rw [e, mean_bind]
    simp only [mean_map]
    exact this

theorem couples_check (a : Fin n) (i : Fin N) (seeds) :
    Couples N (fun ω p => answer ω (.check a i seeds) p) (simulate (.check a i seeds)) := by
  intro m t G V V' V1 h
  rcases c : ((t.p a).loaded.filter fun _ => ((t.p a).sent i).isSome) with _ | l
  · have e : simulate (.check a i seeds) t = .pure (none, t) := by simp only [simulate, c, Option.elim_none]
    rw [e, mean_pure]
    simp only [answer, c, Option.bind_none]
    exact (h (none, t) (by rw [e]; exact (PMF.mem_support_pure_iff ..).2 rfl) G).trans
      (add_le_add le_rfl (Φ_mono le_self_add t))
  have hl : (t.p a).loaded = some l := (Option.filter_eq_some_iff.1 c).1
  let out (r : Fin N → Mask) : Option Digits := if ∀ j ∈ (t.p a).places, (r j).1 = l.2 j then some (l.1 - ∑ j ∈ (t.p a).places, (r j).2) else none
  let out' (r : Fin N → Mask) : Option Digits := if ∀ j ∈ (t.p a).places, (r j).1 = l.2 j then (t.sum a).map (· + t.rest a) else none
  have e : simulate (.check a i seeds) t = (readsI a seeds (t.p a).places.toList t).map fun r => (out' r.1, r.2) := by
    simp only [simulate, c, Option.elim_some, readsI, PMF.map_comp]; rfl
  have := couples_reads a seeds (t.p a).places.toList m t G (fun r ω p => V (out r) ω p) (fun r => V' (out' r.1, r.2))
    (fun _ _ _ => V1 ..) fun r hr g => by
      have same : out r.1 = out' r.1 := by
        obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        have rd (j) (hj : j ∈ (t.p a).places) := (readAll_support _ hu).1 j (mem_toList.2 hj)
        have sub : (t.p a).H ⊆ (t.p a).places := fun j hj => mem_filter.2 ⟨mem_univ _, (G.fit a).2.2 j hj⟩
        refine if_ctx_congr Iff.rfl (fun pass => ?_) fun _ => rfl
        obtain ⟨own, ex, hrest, hex⟩ := g.fixed a l hl
        obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (g.began a (by show (t.p a).loaded.isSome; rw [hl]; rfl))
        have hf : (t.p a).first = some f := hf
        have hon (j) (hj : j ∈ (t.p a).H) : (t.p a).Shows j ∧ u.2.str a j = some (u.1 j).2 := by
          have := rd j (sub hj)
          unfold Read at this
          split_ifs at this with k
          · exact ⟨k.1, this⟩
          · refine absurd ((pass j (sub hj)).trans (own j hj)) ?_
            have := g.own a j hj f hf _ _ this
            show _ ≠ ((t.p a).first.getD 0).1 j
            rwa [hf]
        have cor (j) (hj : j ∈ (t.p a).places \ (t.p a).H) : (u.1 j).2 = ex j := by
          have := rd j (mem_sdiff.1 hj).1
          unfold Read at this
          rw [if_neg fun k => (mem_sdiff.1 hj).2 k.1.1] at this
          exact hex j (mem_sdiff.1 hj).2 _ _ this (pass j (mem_sdiff.1 hj).1)
        have left := g.all a (by show (t.p a).first.isSome; rw [hf]; rfl)
          (filter_false_of_mem fun j hj => by show ¬ u.2.str a j = none; rw [(hon j hj).2]; nofun)
        have left : ((t.p a).first.getD 0).2 - ∑ j ∈ (t.p a).H, t.x a j - ∑ j ∈ (t.p a).H, (u.1 j).2 = 0 := by
          rw [← left]
          exact congrArg _ (sum_congr rfl fun j hj => by show _ = (u.2.str a j).getD 0; rw [(hon j hj).2]; rfl)
        have hrest : t.rest a = l.1 - ((t.p a).first.getD 0).2 - ∑ j ∈ (t.p a).places \ (t.p a).H, ex j := hrest
        rw [Ideal.sum, if_pos (G.opened (by rw [hf]; rfl) fun j hj => (hon j hj).1), Option.map_some, hrest,
          ← sum_sdiff sub, sum_congr rfl cor, ← sub_eq_zero.1 left]
        congr 1; abel
      rw [same]
      exact h (out' r.1, r.2) (by rw [e]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩) g
  rw [e, mean_map]
  have len : m + (t.p a).places.toList.length ≤ m + N := by
    rw [length_toList]; exact Nat.add_le_add_left ((card_le_univ _).trans_eq (Fintype.card_fin N)) m
  refine le_of_eq_of_le (avg_congr fun ν => ?_) (this.trans (add_le_add le_rfl (Φ_mono len t)))
  have rd (j) (hj : j ∈ (t.p a).places) := reads_mem a seeds (t.plus ν) (mem_toList.2 hj)
  simp only [answer, c, Option.bind_some, out]
  exact congrArg (V · _ _) (if_congr (forall₂_congr fun j hj => by rw [rd j hj])
    (by rw [sum_congr rfl fun j hj => congrArg Prod.snd (rd j hj)]) rfl)

theorem card_bits (k : ℕ) : Fintype.card (Bits k) = 2 ^ k := by
  exact (Fintype.card_congr (β := Fin k → ZMod 2) (Equiv.refl _)).trans (by simp)
abbrev start (n N : ℕ) : Ideal n N := .start
theorem plus_start (ν : Noise n N) : (start n N).plus ν = ν.1 := by
  have on' (a : Fin n) (i d) : ¬ ((start n N).p a).On i d := fun ⟨_, h⟩ => nomatch h
  exact Prod.ext (funext fun z => if_neg fun ⟨_, _, h, _⟩ => on' _ _ _ h) (Prod.ext (funext fun z => if_neg fun h => nomatch h.2.1)
    (Prod.ext (funext fun z => if_neg fun ⟨_, h, _⟩ => on' _ _ _ (Ideal.at_on h))
      (funext fun z => by
        show (start n N).parts ν z = _
        rw [Ideal.parts, (start n N).at_none.2 fun _ => on' _ _ _]; rfl)))
theorem Φ_start (r : ℕ) : (Φ r (start n N)).toReal ≤ bound r := by
  have a : (start n N).sM = 0 := card_eq_zero.2 (filter_false_of_mem fun _ _ h => h rfl)
  have b : (start n N).cM = 0 := card_eq_zero.2 (filter_false_of_mem fun _ _ h => h.1 rfl)
  have c : (start n N).cT = 0 := card_eq_zero.2 (filter_false_of_mem fun _ _ h => h.1 rfl)
  have ne (k j : ℕ) : (k : ℝ≥0∞) * ((2 ^ j : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (by positivity)))
  rw [Φ, a, b, c, ε, δ, card_bits, card_bits, ENNReal.toReal_add (ne _ _) (ne _ _)]
  clear a b c
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_zero, zero_add, add_zero, bound]
  have : ((r.choose 2 : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]; have := r.cast_nonneg (α := ℝ); nlinarith
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, add_mul, pow_succ (2 : ℝ) 512, mul_comm _ (2 : ℝ),
    ← div_div, ← div_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv]
  gcongr
omit [Nonempty (Fin N)] in
theorem sealed : Sealed := fun n N hN q M A h1 h2 => by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have all (x : Call n N) : ∃ f g, Couples (cost N x) f g ∧ ∀ t : Ideal n N, ¬ Clashes x t.p →
      (∀ ω, f ω t.p = answer ω x t.p) ∧ g t = simulate x t := by
    cases x
    case send => exact ⟨_, _, couples_send _ _ _ _, fun _ c => ⟨fun _ => if_neg c, if_neg c⟩⟩
    all_goals refine ⟨_, _, ?_, fun _ _ => ⟨fun _ => rfl, rfl⟩⟩
    exacts [couples_mask _, couples_gate _, couples_load _ _ _ _, couples_loaded _ _ _, couples_check _ _ _]
  have G : (start n N).Good := ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, fun _ => ⟨fun _ => rfl, nofun, nofun⟩,
    fun ⟨_, _, _, _, _, _, ⟨_, h⟩, _⟩ => nomatch h⟩
  have one (φ : Prop → Prop) : mean ((real n N).law A) (fun b => ind (φ b)) ≤ winI φ A (start n N) + Φ (q + N * M) (start n N) := by
    have := run_le φ all A q M (start n N) h1 h2 G
    simp only [Ideal.avg, plus_start] at this
    rw [show mean (unif (Noise n N)) (fun ν => winR φ A ν.1 (start n N).p) = _ from mean_unif_prod _] at this
    simp only [mean_const] at this
    simp only [Env.law, real, mean_bind, mean_map]
    exact this
  have fin : Φ (q + N * M) (start n N) ≠ ⊤ := by
    unfold Φ ε δ
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩ <;>
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
  have en (E) : ends A E = (mean (lawWith simulate A .start) fun r => ind (E r.1 r.2.p)).toReal := by rw [ends, ← mean_ind_true, mean_map]
  have a := toReal_le_add (mean_ind_ne_top _ _) fin (one id)
  have split : winI Not A (start n N) ≤ (mean ((ideal n N).law A) fun b => ind (¬ b)) + mean (lawWith simulate A .start) fun r => ind (Clash r.2.p) := by
    simp only [winI, Env.law, ideal, mean_bind, mean_map, mean_pure]
    rw [← mean_add]
    refine mean_mono _ fun r _ => ?_
    by_cases c : Clash r.2.p
    · exact (ind_le_one _).trans ((ind_pos c).ge.trans le_add_self)
    · exact (ind_mono fun h => h.resolve_right c).trans le_self_add
  have b := toReal_le_add (ENNReal.add_ne_top.2 ⟨mean_ind_ne_top _ _, mean_ind_ne_top _ _⟩) fin ((one Not).trans (add_le_add split le_rfl))
  have tot (p : PMF Prop) : (mean p fun b => ind (¬ b)).toReal = 1 - (p True).toReal := by
    have := congrArg ENNReal.toReal (mean_ind_add_not p id)
    rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), show (mean p fun a => ind (id a)) = p True from mean_ind_true p] at this
    simp only [id, ENNReal.toReal_one] at this; linarith
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), tot, tot] at b
  rw [show (mean ((real n N).law A) fun b => ind (id b)) = _ from mean_ind_true _] at a
  have := Φ_start (n := n) (N := N) (q + N * M)
  rw [Env.Pr, Env.Pr, en, en]
  exact ⟨a.trans (add_le_add le_rfl this), by linarith⟩
theorem figure : Figure := fun r h => by
  have h' : (r : ℝ) ≤ 2 ^ 180 := by exact_mod_cast h
  calc bound r ≤ (2 ^ 180) ^ 2 / 2 ^ 513 + 2 * 2 ^ 180 / 2 ^ 512 + 2 ^ 180 / 2 ^ 256 := by unfold bound; gcongr
    _ = 1 / 2 ^ 153 + 1 / 2 ^ 331 + 1 / 2 ^ 76 := by
      rw [← pow_mul, ← pow_succ', show 513 = 180 * 2 + 153 from rfl, show 512 = 180 + 1 + 331 from rfl, show 256 = 180 + 76 from rfl,
        pow_add _ (180 * 2), pow_add _ (180 + 1), pow_add _ 180 76, ← div_div, ← div_div, ← div_div, div_self (by positivity),
        div_self (by positivity), div_self (by positivity)]
    _ ≤ 1 / 2 ^ 153 + 1 / 2 ^ 153 + 1 / 2 ^ 76 := by gcongr <;> norm_num
    _ = _ := by norm_num
end Moulin.Streams
