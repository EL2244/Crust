import Graupel.Witness.Release.Bit
import Graupel.Witness.Release.Unlocked
open Graupel.Proof Common.Hop
/-! # Graupel: with the lock in place, no report gives a forgery -/
noncomputable section
namespace Graupel.Unlocked
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Luck.Tie
open scoped ENNReal
set_option maxRecDepth 100000
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {t : Task}
  {I : Finset Attempt} {msg : Bytes} {s : Scene E} {ct : Seed} {j₀ : Party} {r : Record} {w : Conf F T N} {n : Fin 5} {lie : Fin P4 → Fin P4}

/-- The response that the sum decodes to is short. -/
def Brief (sum : ResponseShare) (k : Fin 8192) : Prop :=
  size (centred ((fun i => ((((sum i).val + 2 ^ 7) / 2 ^ 8 : ℕ) : Fq)) + offset k)) < 524288 - 196
theorem brief_seldom (R : ResponseShare) (k) {fin : Fintype ResponseShare} {_ : ∀ m, Decidable ¬ Brief (R + m) k} :
    avg (@unif _ fin _) (fun m => if ¬ Brief (R + m) k then 0 else 1) ≤ 1 / 2 ^ 30 := by
  obtain rfl : fin = Pi.instFintype := Subsingleton.elim ..
  refine (avg_le_avg' fun m => ?_).trans (short_seldom R (offset k))
  by_cases u : Brief (R + m) k
  · rw [if_neg (not_not.2 u)]; exact (if_pos u).ge
  · rw [if_pos u]; exact zero_le
variable (F s ct j₀ n) in
/-- Calls the matrices and the masks, and tests that the string of j₀ stays hidden and the response is long. -/
def test : Prog Oracle Oracle.Ans Bool :=
  (each 5 fun j => if j = n then pure 0 else call (Oracle.lockMatrix s.rid s.a ct (lockTag j s.v'))) >>= fun B : Fin 5 → LockMatrix =>
  call (Oracle.lockMatrix s.rid s.a ct (lockTag n s.v')) >>= fun X : LockMatrix =>
  let L := ∑ i ∈ s.S, Scene.lockShare F { s with B := update B n X } i
  if Live.decodeString s.S j₀ L = s.unlock F j₀ then pure false else
    (each 128 fun j => if j ∈ s.S.erase j₀ then call (Oracle.zMask s.rid s.a j (s.unlock F j)) else pure 0) >>= fun m : Party → ResponseShare =>
    (each 128 fun j => if j ∈ s.S then call (Oracle.zMask s.rid s.a j (Live.decodeString s.S j L)) else pure 0) >>= fun m' : Party → ResponseShare =>
    call (Oracle.zMask s.rid s.a j₀ (s.unlock F j₀)) >>= fun m₀ : ResponseShare =>
    pure (decide (¬ Brief (∑ j ∈ s.S, (s.responseShare F j + m j - m' j) + m₀) s.k))
theorem test_low (h : Staged F T N C t lie r w s ct) (small : #s.S ≤ 4) (lead : LeadsIn s n) (usable : Usable (s.κ.g n)) (m : j₀ ∈ s.S) (first : Sums.rank s.S j₀ = 0)
    {Tb : Tab Oracle.Ans} (new : ∀ z, ¬ Early z → Tb z = none) : 1 ≤ lazy Oracle.dist (test F s ct j₀ n) Tb true + (1 / 2 ^ 27 + (1 / 2 ^ 30 + 0)) := by
  have flip {P : Prop} {_ : Decidable P} {_ : Decidable ¬ P} : (if ¬ P then 0 else 1 : ℝ≥0∞) = if P then 1 else 0 := by split_ifs <;> simp_all
  unfold test
  with_reducible refine low_any _ (K := fun z => ∃ j ≠ n, z = .lockMatrix s.rid s.a ct (lockTag j s.v')) (only_each fun j => ?_) fun B T₁ h₁ => ?_
  · split_ifs with u
    exacts [trivial, only_call ⟨j, u, rfl⟩]
  with_reducible refine low_but (draws_call _) ?_ le_rfl (fun X : LockMatrix => ¬ Live.decodeString s.S j₀
    (∑ i ∈ s.S, Scene.lockShare F { s with B := update B n X } i) = s.unlock F j₀) ?_ fun X T₂ hidden h₂ => ?_
  · rintro _ rfl
    refine (h₁ _ ?_).trans (new _ id)
    rintro ⟨j, u, e⟩
    have := (Oracle.lockMatrix.inj e).2.2.2
    fin_cases j <;> fin_cases n <;> simp [lockTag] at this u
  · simp only [flip]
    exact opens_seldom h.formed h.sound small lead usable m first B
  rw [if_neg hidden]
  let K (z : Oracle) : Prop := z ≠ .zMask s.rid s.a j₀ (s.unlock F j₀)
  with_reducible refine low_any _ (K := K) (only_each fun j => ?_) fun m₁ T₃ h₃ => low_any _ (K := K) (only_each fun j => ?_) fun m₂ T₄ h₄ => ?_
  · split_ifs with u
    exacts [only_call fun e => (mem_erase.1 u).1 (Oracle.zMask.inj e).2.2.1, trivial]
  · split_ifs with u
    exacts [only_call fun e => hidden ((Oracle.zMask.inj e).2.2.1 ▸ (Oracle.zMask.inj e).2.2.2), trivial]
  with_reducible refine low_but (draws_call _) ?_ le_rfl (fun m₀ : ResponseShare =>
    ¬ Brief (∑ j ∈ s.S, (s.responseShare F j + m₁ j - m₂ j) + m₀) s.k) ?_ fun m₀ _ long _ => ?_
  · rintro _ rfl
    rw [h₄ _ (not_not.2 rfl), h₃ _ (not_not.2 rfl), h₂ (.zMask ..) nofun, h₁ _ (by rintro ⟨_, -, ⟨⟩⟩)]
    exact new _ id
  · exact brief_seldom ..
  show _ ≤ PMF.pure (decide _) true + 0
  rw [decide_eq_true long, PMF.pure_apply_self, add_zero]
theorem sure_test (m : j₀ ∈ s.S) {shares : Party → LockShare × ResponseShare} (sent : ∀ j ∈ s.S, (shares j).1 = (lit g s ct).lockShare F j ∧
    (shares j).2 = s.responseShare F j + g (.zMask s.rid s.a j (s.unlock F j))) {pk} : Sure g (test F s ct j₀ n) fun b => b = true →
      ¬ size (centred (combined g pk s.S s.rid s.a (s.w, s.k, ct, s.c) shares).z) < 524288 - 196 := by
  unfold test
  with_reducible
    refine Sure.next (sure_each_eq (v := fun j => if j = n then 0 else g (.lockMatrix s.rid s.a ct (lockTag j s.v'))) fun j => ?_)
      (Sure.next (sure_ask _) ?_)
  · split_ifs; exacts [rfl, sure_ask _]
  have all : update (fun j : Fin 5 => if j = n then (0 : LockMatrix) else g (.lockMatrix s.rid s.a ct (lockTag j s.v'))) n
      (g (.lockMatrix s.rid s.a ct (lockTag n s.v'))) = (lit g s ct).B := funext fun j => by
    by_cases u : j = n
    · subst u; exact update_self ..
    · rw [update_of_ne u, if_neg u]; rfl
  dsimp only
  rw [all, show ∑ i ∈ s.S, Scene.lockShare F { s with B := (lit g s ct).B } i = ∑ i ∈ s.S, (shares i).1 from
    sum_congr rfl fun j m => (sent j m).1.symm]
  split_ifs
  · exact nofun
  with_reducible
    refine Sure.next (sure_each_eq (v := fun j => if j ∈ s.S.erase j₀ then g (.zMask s.rid s.a j (s.unlock F j)) else 0) fun j => ?_)
      (Sure.next (sure_each_eq (v := fun j => if j ∈ s.S then g (.zMask s.rid s.a j (Live.decodeString s.S j (∑ i ∈ s.S, (shares i).1))) else 0)
        fun j => ?_) (Sure.next (sure_ask _) (sure_pure.2 fun e => ?_)))
  · split_ifs; exacts [sure_ask _, rfl]
  · split_ifs; exacts [sure_ask _, rfl]
  refine fun short => of_decide_eq_true e (cast (congrArg (Brief · s.k) ?_) short)
  generalize (fun j => if j ∈ s.S then g (.zMask s.rid s.a j (Live.decodeString s.S j (∑ i ∈ s.S, (shares i).1))) else 0) = masks
  beta_reduce
  rw [← add_sum_erase _ _ m, ← add_sum_erase _ _ m, if_neg (notMem_erase j₀ _), (sent j₀ m).2,
    sum_congr rfl fun j u => show (shares j).2 - masks j = s.responseShare F j + (if j ∈ s.S.erase j₀ then g (.zMask s.rid s.a j (s.unlock F j))
      else 0) - masks j by rw [(sent j (mem_of_mem_erase u)).2, if_pos u]]
  abel
theorem long_rejected {pk σ} (long : ¬ size (centred (Sig.z σ)) < 524288 - 196) : Sure g (accepts (fun x => call (Oracle.H x)) 55 pk msg σ) Not := by
  unfold accepts verify
  refine sure_bind.2 (sure_skip fun ⟨_, _, _⟩ => sure_skip fun _ => sure_pure.2 (sure_pure.2 fun u => long u.1.1))
theorem sure_refused {κ : Keys} {l} {P : ByParty Output × Conf F T N → Prop}
    (round : Plays g (Control.round F T N 1 (.inr (.values fun a => (r.values a).map lie)) t.signers.toList) w P)
    (long : ∀ z, P z → ∀ a, ∀ c ∈ r.picks a, ¬ size (centred (combined g κ.table.pk t.signers r.rid a c
      fun j => (responsesIn (z.1 j) a).getD 0).z) < 524288 - 196) :
    Sure g ((close F T N lie t msg κ.table.pk r).serve (Release.answer F T N) (w, l) >>= fun z => Release.goal F T N z.2.2 z.1 z.2.1) Not := by
  refine sure_bind.2 (sure_serve_bind.2 (Sure.mono (Plays.noting round) fun z u => Noted.map (Sure.mono (Plays.noting (plays_asks
    (P := fun σ => Sure g (accepts (fun x => call (Oracle.H x)) 55 κ.table.pk msg σ) Not)
    ((sure_candidates ..).next (sure_map.2 (sure_all _ fun ok => ?_))) _)) fun _ v => ?_)))
  · cases e : ((List.finRange 56).find? fun a => decide (ok a)).bind fun a => (r.picks a).map fun c =>
      combined g κ.table.pk t.signers r.rid a c fun j => (responsesIn (z.1 j) a).getD 0
    · exact Reuse.void_rejected
    obtain ⟨a, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨c, pick, rfl⟩ := Option.map_eq_some_iff.1 e
    exact long_rejected (long _ u.1 a c pick)
  · exact sure_map.2 (sure_map.2 (v.1.1.mono fun _ v u => v u.1.1))
theorem refused : Refused := fun E F T N C t I msg few many good any has ε one small most pos right alike passes lie => by
  obtain ⟨a, rfl⟩ := card_eq_one.1 one
  have some : t.signers.Nonempty := card_pos.1 (by omega)
  have first : Sums.rank t.signers (t.signers.min' some) = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun _ m => (min'_le _ _ m).not_gt)
  let rest (y : Keys × Record × Conf F T N) := (close F T N lie t msg y.1.table.pk y.2.1).serve (Release.answer F T N) (y.2.2, []) >>= fun z =>
    Release.goal F T N z.2.2 z.1 z.2.1
  let inexact (κ : Keys) := ¬ Two.Up.Setup.Exact (setup E T N C) κ.below
  let Fine (κ : Keys) := ∀ n ∈ List.finRange 5, Usable (κ.g n)
  let Set (y : Keys × Record × Conf F T N) (p : Scene E × Seed × Fin 5) :=
    p.1.κ = y.1 ∧ p.1.a = a ∧ Staged F T N C t lie y.2.1 y.2.2 p.1 p.2.1 ∧ LeadsIn p.1 p.2.2 ∧ Fine y.1
  let probe (y : Keys × Record × Conf F T N) :=
    if h : ∃ p, Set y p then test F h.choose.1 h.choose.2.1 (t.signers.min' some) h.choose.2.2 else pure true
  let either := Live.opening F T N C t {a} msg >>= fun y => (fun x => ¬ x ∨ inexact y.1 ∨ ¬ Fine y.1) <$> rest y
  have low : 1 ≤ lazy Oracle.dist (Live.opening F T N C t {a} msg >>= probe) (fun _ => none) true + (1 / 2 ^ 27 + (1 / 2 ^ 30 + 0)) := by
    refine low_any _ only_opening fun y Tb new => ?_
    simp only [probe]
    split_ifs with h
    swap; · exact le_add_right (PMF.pure_apply_self true).ge
    obtain ⟨e, -, stage, lead, usable⟩ := h.choose_spec
    exact test_low stage (stage.signers ▸ small) lead (e ▸ usable _ (List.mem_finRange _)) (stage.signers.ge (min'_mem _ some)) ((congrArg (Sums.rank · _) stage.signers).trans first) new
  have up : lazy Oracle.dist (Live.opening F T N C t {a} msg >>= probe) (fun _ => none) true ≤ lazy Oracle.dist either (fun _ => none) True := by
    refine (Text.lazy_of_fixed (p' := (fun x => decide x) <$> either) _ fun g => ?_).trans_eq (by rw [lazy_map, decided])
    rw [Hop.fixed_map, decided, fixed_then, Hop.fixed_bind]
    refine (avg_le_avg (sure_support (P := fun y => fixed g (probe y) true ≤
      fixed g ((fun x => ¬ x ∨ inexact y.1 ∨ ¬ Fine y.1) <$> rest y) True) ?_)).trans_eq (PMF.bind_apply ..).symm
    refine sure_opening lie few many good any has passes fun κ a₀ K r w view kept _ told held logs => ?_
    dsimp only
    by_cases bad : inexact κ ∨ ¬ Fine κ
    · exact (PMF.coe_le_one ..).trans_eq (fixed_one (sure_map.2 (sure_all _ fun _ => .inr bad))).symm
    obtain ⟨exact, usable⟩ := not_or.1 bad
    have only b c (pick : c ∈ r.picks b) : b = a := mem_singleton.1 (by_contra fun n => by rw [Option.mem_def, told.out b n] at pick; cases pick)
    cases pick : r.picks a with
    | none =>
      refine (PMF.coe_le_one ..).trans_eq (fixed_one (sure_map.2 ((sure_refused (sure_all (P := fun _ => True) _ fun _ => trivial)
        fun _ _ b c m => ?_).mono fun _ => .inl))).symm
      obtain rfl := only b c m
      cases pick.symm.trans m
    | some y =>
      obtain ⟨b, u, ok, ⟨id, rfl⟩, made, -⟩ := told.made a (mem_singleton_self a)
      obtain ⟨v, stage, -⟩ := staged (lie := lie) told few many good small most (not_not.1 exact) alike pick (fun j m => ⟨made j m, rfl⟩) ok
      obtain ⟨s, es, eκ, ea, eα, ec⟩ : ∃ s, s = sceneOf F g κ t { r with values := fun a => (r.values a).map lie } w a y v
        (fun j => keptOf F ((dealtBy F T N κ a₀ K).state E T N j).secrets t.signers (u j) r.rid a
          (E.eval (dealtBy F T N κ a₀ K).table (g (.streams id)))) (g (.streams id)) view ∧ s.κ = κ ∧ s.a = a ∧ s.α = g (.streams id) ∧ s.c = y.2.2.2 := ⟨_, rfl, rfl, rfl, rfl, rfl⟩
      rw [← es] at stage
      by_cases shut : (s.value.val : ℤ) - s.v'.val ≠ 0 ∨ (Up.Sums.armed s.κ.below s.α s.a.position s.c).rejected s.v' = 1
      swap
      · obtain ⟨same, yes⟩ := not_or.1 shut
        have same : s.v' = s.value := Fin.ext (by omega)
        have yes : (rejectionTest (generate (seedOf s.κ.sk) s.α) s.a.position s.c s.κ.s s.κ.Γ).2 (rangeOf s.v') :=
          by_contra fun no => yes (if_neg no)
        refine (PMF.coe_le_one ..).trans_eq (fixed_one (sure_map.2 ((released_loses (test := Release.Opens) many good told held logs
          (fun _ w' => Plays.map (Sure.mono (plays_asks (sure_all (P := fun _ => True) _ fun _ => trivial) w') fun _ e => ⟨e.2, _, rfl⟩)) alike
          (ea ▸ stage.value) (fun w' held' j m k mk => ?_) 0).mono fun _ => .inl))).symm
        rw [made j m, pick] at mk
        cases mk
        rw [← stage.report]
        refine ((reads_clear held' few many (room_of many good) most (not_not.1 exact) (α := g (.streams id)) (a := a)
          (k := (keptOf F ((dealtBy F T N κ a₀ K).state E T N j).secrets t.signers (u j) r.rid a _, y.2.2)) rfl ok (ec ▸ stage.sound.good) j).2 _).2 ?_
        unfold Scene.value at same
        rw [eκ, ea, eα, ec] at same yes
        exact ⟨same, yes⟩
      obtain ⟨n, lead⟩ := some_leads s.κ.g (abs_lt.2 (by have := s.value.2; have := s.v'.2; simp only [P4, P] at *; omega)) shut
      have h : ∃ p, Set (κ, r, w) p := ⟨(s, y.2.2.1, n), eκ, ea, stage, lead, not_not.1 usable⟩
      clear es stage
      simp only [probe, dif_pos h]
      obtain ⟨-, e, stage, -⟩ := h.choose_spec
      generalize h.choose.1 = s at e stage; generalize h.choose.2.1 = ct at stage; generalize h.choose.2.2 = n
      by_cases yes : true ∈ (fixed g (test F s ct (t.signers.min' some) n)).support
      swap; · exact (not_not.1 yes).trans_le zero_le
      refine (PMF.coe_le_one ..).trans_eq (fixed_one (sure_map.2 ((sure_refused (stage.shares good) fun z sent b c m => ?_).mono fun _ => .inl))).symm
      obtain rfl := (only b c m).trans e.symm
      cases stage.pick.symm.trans m
      have := sure_support (sure_test (stage.signers.ge (min'_mem _ some)) sent (pk := κ.table.pk)) true yes rfl
      rwa [stage.signers, stage.rid] at this
  have split : (Env.random Oracle.dist).Pr either ≤ (Env.random Oracle.dist).Pr (Not <$> (Live.opening F T N C t {a} msg >>= rest)) +
      (Env.random Oracle.dist).Pr (Live.opening F T N C t {a} msg >>= fun y => pure (inexact y.1 ∨ ¬ Fine y.1)) := by
    rw [_root_.map_bind]
    refine random_le _ fun g => fixed_le (sure_all _ fun y => ?_)
    by_cases bad : inexact y.1 ∨ ¬ Fine y.1
    · rw [fixed_one (p := pure (inexact y.1 ∨ ¬ Fine y.1)) bad]; exact (PMF.coe_le_one ..).trans le_add_self
    · simp only [bad, or_false]; exact le_self_add
  have two : (Env.random Oracle.dist).Pr (Live.opening F T N C t {a} msg >>= fun y => pure (inexact y.1 ∨ ¬ Fine y.1)) ≤
      (Env.random Oracle.dist).Pr (Live.opening F T N C t {a} msg >>= fun y => pure (inexact y.1)) +
      (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (¬ Fine κ)) := by
    refine random_le _ fun g => ?_
    simp only [Live.opening, LawfulMonad.bind_assoc, bind_map_left]
    refine fixed_le (sure_all _ fun κ => ?_)
    by_cases b : Fine κ
    · simp only [b, not_true, or_false]; exact le_self_add
    · rw [fixed_one (p := pure (¬ Fine κ)) b]; exact (PMF.coe_le_one ..).trans le_add_self
  have three := opening_bad (F := F) (t := t) (I := {a}) (msg := msg) (room_of many good) most few pos right
  have four : (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (¬ Fine κ)) ≤ 5 / 2 ^ 30 := by
    rw [Env.Pr, Out.law_random, bind_pure_comp, lazy_map, ← mean_ind_true]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((avg_map' ..).trans_le ((avg_le_avg' fun κ => ?_).trans ((avg_all _ keys_usable (List.finRange 5)).trans_eq ?_)))
    · split_ifs with u
      exacts [(ind_neg (not_not.2 u)).le, ind_le_one _]
    · rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp [div_eq_mul_inv]
  have real : 1 - (1 / 2 ^ 27 + 1 / 2 ^ 30) ≤ (Env.random Oracle.dist).Pr either := by
    have := ENNReal.toReal_mono (by finiteness [PMF.apply_ne_top (lazy Oracle.dist either fun _ => none) True]) (low.trans (add_le_add_left up _))
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (by finiteness), add_zero, ENNReal.toReal_add (by finiteness) (by finiteness)] at this
    rw [Env.Pr, Out.law_random]
    norm_num at this ⊢
    linarith
  rw [pr_not] at split
  rw [Release.forge, play_first]
  have tiny : (2 : ℝ) ^ (-193 : ℝ) ≤ 1 / 2 ^ 30 := (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (-193 : ℝ) ≤ -30)).trans_eq (by
    rw [Real.rpow_neg zero_le_two, one_div]; norm_num)
  have big : (2 : ℝ) ^ (-26 : ℝ) = 1 / 2 ^ 26 := by rw [Real.rpow_neg zero_le_two, one_div]; norm_num
  have := real.trans (split.trans (add_le_add_right (two.trans (add_le_add (three.trans (add_le_add_right tiny _)) four)) _))
  rw [big]
  refine le_of_sub_nonneg ?_
  generalize (Env.random Oracle.dist).Pr _ = x at this ⊢
  linarith
theorem claims : Claims := ⟨forges, often, refused, notLast, short⟩
end Graupel.Unlocked
