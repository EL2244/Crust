import Graupel.LockHides.Witness.Numbers
import Graupel.LockHides.Proof.Top
/-! # Runs in the witness setting -/
noncomputable section
namespace Graupel.Lock.Witness
open Classical Function Common Common.Hop
open scoped ENNReal

variable {Q α β σ E : Type} {R : Q → Type}
theorem met : Met := ⟨⟨fun _ => inferInstanceAs (Countable Out), by
  show (unif Out).map _ = _
  rw [unif_each, unif_each]; exact each_restrict _ (Fin.castLE_injective _), by decide⟩,
  fun _ _ => Law.calls_map.2 (calls_one _)⟩
theorem has_mono {c c' : ℝ} {f f' : Table base → ℝ≥0∞} (h : Has c f) (h' : Has c' f') (e : ∀ G, f G ≤ f' G) : c ≤ c' := by
  have : ∀ z, Countable (Low.Ans base z) := fun | .inl z => met.1.countable z | .inr _ => inferInstanceAs (Countable Family)
  obtain ⟨p, rfl, h⟩ := h
  obtain ⟨p', rfl, h'⟩ := h'
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simpa [lazy_pure] using lazy_le (Low.law base) p p' (pure false) 1 0 fun G => by
    rw [h, h', one_mul, add_zero]; exact (e G).trans le_self_add
theorem has_coin (q : PMF Bool) : Has (S := base) (q true).toReal fun _ => q true :=
  ⟨sample q, congrArg (fun q : PMF Bool => (q true).toReal) (PMF.bind_pure q).symm, fun _ => congrFun (congrArg _ (PMF.bind_pure q)) _⟩
theorem has_one {c : ℝ} {f : Table base → ℝ≥0∞} (h : Has c f) (e : ∀ G, f G = 1) : c = 1 :=
  (h.unique met.1 (has_coin (.pure true)) fun G => (e G).trans (by simp)).trans (by simp)
theorem val_bind (h : (x : Q) → σ → PMF (R x × σ)) (fin : β → σ → ℝ≥0∞) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    Hop.val h fin (p >>= f) s = avg (lawWith h p s) fun r => Hop.val h fin (f r.1) r.2 := by
  unfold Hop.val; rw [with_bind, avg_then]
theorem with_each (h : (x : Q) → σ → PMF (R x × σ)) {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} {s : σ}
    (e : ∀ i, lawWith h (f i) s = .pure (v i, s)) : lawWith h (each n f) s = .pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun a => PMF.pure (a, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each, with_bind, e, PMF.pure_bind, ih (v := fun i => v i.succ) fun i => e i.succ]
    exact congrArg (fun a => PMF.pure (a, s)) (Fin.cons_self_tail v)
section Cases
variable {S : Setting} {C : Rules S PMF σ E} {fin : α → Attempts S E × σ → ℝ≥0∞} {t : Attempts S E} {τ : S.Attempt} {s : σ}
theorem val_opens (h : t.Opens τ) (x k) : Hop.val C.serve fin (.ask (.challenge τ x) k) (t, s) = avg (C.opens τ s) fun w =>
    avg (C.select x w.1) fun b => avg (C.after t τ w b) fun r => Hop.val C.serve fin (k r.1) r.2 := by
  simp only [val_ask, serve_opens _ h, pmf_bind, avg_then]
theorem val_late (h : ¬ t.Opens τ) (x k) :
    Hop.val C.serve fin (.ask (.challenge τ x) k) (t, s) = Hop.val C.serve fin (k none) (t, s) := by
  rw [val_ask, serve_late _ h, pmf_pure, avg_pure]
theorem val_ready {c a e} (h : t.stage τ = .ready c a e) (q k) : Hop.val C.serve fin (.ask (.lock τ q) k) (t, s) =
    avg (C.answer (τ, c) a e q s) fun y => Hop.val C.serve fin (k (some y)) (t.close τ, s) := by
  rw [val_ask, serve_ready _ h, pmf_map, avg_push]
theorem val_idle (h : ¬ t.Waits τ) (q k) :
    Hop.val C.serve fin (.ask (.lock τ q) k) (t, s) = Hop.val C.serve fin (k none) (t, s) := by
  rw [val_ask, serve_idle _ h, pmf_pure, avg_pure]
theorem mark_self (x : Stage E) : (t.mark τ x).stage τ = x := by simp only [Attempts.mark, update_self]
end Cases
theorem avg_same {p : PMF α} {F : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, F a = c) : avg p F = c :=
  (congrArg _ (funext h)).trans (avg_const ..)
variable (G : Table base)
def chosen (x : Fin P4 × (Fin 32 → Bool)) (w : Fin 16 → Out) : Picked := ⟨.ofNat 16 (G (.inl (take 48 (w 0))) 0), x.1, x.2⟩
theorem armed_eq (x : base.Data) (w) : armed G x w = .pure (x.map (chosen G · w)) :=
  (told_map ..).trans ((congrArg _ (told_call ..)).trans (PMF.pure_map ..))
theorem opens_first : (Attempts.start : Attempts base E).Opens first := ⟨rfl, Nat.two_pow_pos 60⟩
theorem probe_val (C : Rules base PMF σ E) {v : σ → (z : Oracle base) → z.Ans base} (read : ∀ s z, C.read s z = .pure (v s z))
    (select : C.select = armed G) (k D test s) : Hop.val C.serve (fun b _ => indB b) (probe k D test ()) (.start, s) =
      avg (C.opens first s) fun w => let a := chosen G (aimed k) w.1; let key := (first, base.hash (w.1 a.pick))
        avg (C.picked key a w.2) fun e => avg (C.answer key a e.1 (single (-mask (fun j => v e.2 (.inr ⟨key, lockTag j 0⟩)) D
          (a.delta bottom) (a.rejected bottom) 0)) e.2) fun y => indB (test (y (0 : Fin 1))) := by
  refine (val_opens opens_first ..).trans (congrArg _ (funext fun w => ?_))
  refine (congrArg (avg · _) ((congrFun₂ select ..).trans (armed_eq G _ w.1))).trans ((avg_pure ..).trans ?_)
  refine (avg_push ..).trans (congrArg _ (funext fun e => (val_bind ..).trans ?_))
  refine (congrArg (avg · _) (with_each _ (v := fun j => v e.2 (.inr ⟨(first, base.hash (w.1 (chosen G (aimed k) w.1).pick)),
    lockTag j 0⟩)) fun j => (with_call ..).trans ?_)).trans ((avg_pure ..).trans ?_)
  · exact (congrArg _ (read ..)).trans (PMF.pure_map ..)
  · exact (val_ready (mark_self _) ..).trans (congrArg _ (funext fun y => val_ret ..))
theorem probe_all (C : Rules base PMF σ E) {v : σ → (z : Oracle base) → z.Ans base} (read : ∀ s z, C.read s z = .pure (v s z))
    (select : C.select = armed G) (k D) (start : PMF α) (f : α → σ) :
    worth (start.map fun a => (.start, f a)) C.serve (probe k D fun _ => true) = 1 :=
  (avg_push ..).trans (avg_same fun _ => (probe_val G C read select ..).trans (avg_same fun _ => avg_same fun _ => avg_same fun _ => rfl))
theorem lead_aimed (k j) : lead ((⟨j, (aimed k).1, (aimed k).2⟩ : Picked).delta bottom)
    ((⟨j, (aimed k).1, (aimed k).2⟩ : Picked).rejected bottom) = k := by
  rcases k with _ | m
  · exact lead_none.2 ⟨rfl, rfl⟩
  by_cases h : m = 4
  · subst h; rfl
  have lt : P ^ (3 - m.val) < P4 := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [lead_of (c := 1) (n := 3 - m.val) (by simp [Picked.delta, aimed, h, bottom, Nat.mod_eq_of_lt lt]) (by decide) (by decide)]
  revert m; decide

theorem rules_val (ans : Answer σ) (s : σ) : Hop.val (bare G ans).serve (fun b _ => indB b) (rules ()) (.start, s) = 1 := by
  have ne : second ≠ first := fun h => absurd (congrArg Prod.snd h) (by decide)
  refine (val_idle (fun ⟨_, _, _, h⟩ => by cases h) ..).trans ((val_opens opens_first ..).trans (avg_same fun w => ?_))
  refine (congrArg (avg · _) (armed_eq G _ w.1)).trans ((avg_pure ..).trans ((avg_push ..).trans ((avg_pure ..).trans ?_)))
  refine (val_late (fun h => by simpa [Attempts.mark] using h.1) ..).trans ((val_ready (mark_self _) ..).trans (avg_same fun y => ?_))
  refine (val_idle (fun h => (waits_close h).2 rfl) ..).trans ((val_opens
    ⟨(update_of_ne ne ..).trans (update_of_ne ne ..), Nat.one_lt_two_pow (by decide)⟩ ..).trans (avg_same fun w' => ?_))
  refine (congrArg (avg · _) (armed_eq G _ w'.1)).trans ((avg_pure ..).trans ((avg_pure ..).trans ?_))
  exact (val_idle (fun ⟨_, _, _, h⟩ => by simp [Attempts.mark] at h) ..).trans (val_ret ..)

theorem each_one (P : Fin 1 → PMF α) (φ : α → ℝ≥0∞) : avg (each 1 P) (fun y => φ (y 0)) = avg (P 0) φ := by
  rw [show P = fun _ => P 0 from funext fun i => by rw [Subsingleton.elim i 0]]
  exact (avg_push _ (fun y : Fin 1 → α => y 0) φ).symm.trans (congrArg (avg · φ) (each_at ..))
attribute [local irreducible] mask noisyReal lead
def lone (n : ℕ) (a : Picked) (F : Family) (D : Fin 5 → LockSecret) (u : ℝ) : PMF Symbol :=
  if ∃ k ∈ lead (a.delta bottom) (a.rejected bottom), turn k < n then unif Symbol
  else (noisyReal base.N 2 (mask (fun j => F (lockTag j 0)) D (a.delta bottom) (a.rejected bottom) 0 + u)).map Int.cast
theorem outcome_single (n a F u D) (test : Symbol → Bool) : avg (outcome base n a F (single u) D)
    (fun y => indB (test (y (0 : Fin 1)))) = (lone n a F D u).map test true := by
  rw [map_true, lone]
  split_ifs with h
  · exact (congrArg (avg · _) ((if_pos h).trans (unif_each 1 Symbol))).trans (each_one _ fun y => indB (test y))
  · exact (congrArg (avg · _) (if_neg h)).trans (each_one _ fun y => indB (test y))
theorem map_one (P : PMF Symbol) : P.map (fun y => decide (y = 1)) true = P 1 := by
  rw [PMF.map_apply, tsum_eq_single 1, if_pos (by simp)]
  exact fun y hy => if_neg (by simpa using hy)
theorem often {c : ℝ} {f : Table base → ℝ≥0∞} (h : Has c f)
    (e : ∀ G, f G = ((noisyReal base.N 2 0).map Int.cast).map (fun y : Symbol => decide (y = 1)) true) : 1 / 200 ≤ c := by
  refine le_trans ?_ (has_mono (has_coin _) h fun G => (e G).ge)
  rw [map_one]
  exact (ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).1 (one_ge _)
theorem probe_bare (n k D test) (law : PMF (Fin 5 → LockSecret)) {P : PMF Symbol} (h : ∀ D' ∈ law.support, ∀ j (F : Family),
    let a : Picked := ⟨j, (aimed k).1, (aimed k).2⟩
    lone n a F D' (-mask (fun j => F (lockTag j 0)) D (a.delta bottom) (a.rejected bottom) 0) = P) :
    worth (law.map fun s => (.start, s)) (bare G (outcome base n)).serve (probe k D test) = P.map test true := by
  refine (avg_push ..).trans ((avg_congr fun D' hD => ?_).trans (avg_const ..))
  refine (probe_val G (bare G _) (v := fun _ z => look G (fun _ => none) z) (fun _ _ => rfl) rfl k D test D').trans ?_
  refine (avg_push ..).trans (avg_same fun w => (avg_pure ..).trans ?_)
  exact (outcome_single n (chosen G (aimed k) w) (G (.inr (first, base.hash (w (chosen G (aimed k) w).pick)))) _ D' test).trans
    (congrArg (fun P : PMF Symbol => P.map test true) (h D' hD _ _))

theorem reaches : Reaches := fun k D => by
  have one (m b) : (problem base.N b).chance ((reduction base m).run (probe k D fun _ => true)) = 1 :=
    has_one (has_hybrid b m Moment.tables met.1 _) fun G => probe_all G (middle G _) (fun _ _ => rfl) rfl ..
  refine ⟨lead_aimed k, ⟨Nat.zero_le _, fun | some (w, some a) => ?_ | some (_, none) => trivial | none => trivial⟩,
    has_one (has_real Moment.tables _ _) fun G => probe_all G (bare G _) (fun _ _ => rfl) rfl ..,
    has_one (has_ideal Moment.tables _) fun G => probe_all G (bare G _) (fun _ _ => rfl) rfl .., one,
    Finset.sum_eq_zero fun m _ => ?_⟩
  · exact calls_add (n := 5 * 1) (m := 0) (calls_each fun _ => calls_one _) fun _ => ⟨le_rfl, fun _ => trivial⟩
  · have a : (problem base.N true).chance (fun _ => (reduction base m).run (probe k D fun _ => true) ()) = 1 := one m true
    have b : (problem base.N false).chance (fun _ => (reduction base m).run (probe k D fun _ => true) ()) = 1 := one m false
    rw [advantage, a, b, sub_self, abs_zero]
theorem refuses : Refuses :=
  ⟨has_one (has_real Moment.tables _ _) fun G => (avg_push ..).trans (avg_same fun _ => rules_val G ..),
    has_one (has_ideal Moment.tables _) fun G => (avg_push ..).trans (avg_same fun _ => rules_val G ..)⟩
theorem tells : Tells := by
  refine ⟨fun D k => often (has_real Moment.tables _ _) fun G => probe_bare G _ _ _ _ _ fun D' hD j F => ?_,
    fun D k => ((has_ideal Moment.tables _).unique met.1 (has_coin ((unif Symbol).map fun y => decide (y = 1))) fun G =>
      probe_bare G _ _ _ _ _ fun D' _ j F => ?_).trans (by rw [map_one, unif_wire, ENNReal.toReal_ofReal (by norm_num)]),
    fun D => often (has_ideal Moment.tables _) fun G => probe_bare G _ _ _ _ _ fun D' _ j F => ?_,
    often (has_real Moment.tables _ _) fun G => probe_bare G _ _ _ _ _ fun D' hD j F => ?_, ?_⟩
  · obtain rfl : D' = D := (PMF.mem_support_pure_iff ..).1 hD
    exact (if_neg (by simp)).trans (by rw [add_neg_cancel])
  · exact if_pos ⟨k, lead_aimed (some k) j, (by decide : ∀ k, turn k < 5) k⟩
  · have free := lead_aimed none j
    intro a
    have zero (A D x) : mask A D (a.delta bottom) (a.rejected bottom) x = 0 := (level a bottom).2.2 free A D x
    rw [lone, if_neg fun ⟨k, h, _⟩ => (by cases free.symm.trans h), zero, zero, add_neg_cancel]
  · obtain ⟨D'', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hD
    intro a
    rw [lone, if_neg (by simp), show a.delta bottom = 0 from rfl, mask_level, mask_level]
    simp [term_zero]
  · rw [cost.2.2.2, show base.cap = 2 ^ 60 from rfl, show (2 : ℝ) ^ 380 = 2 ^ 190 * 2 ^ 190 by rw [← pow_add]]
    norm_num
end Graupel.Lock.Witness
