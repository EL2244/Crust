import GyreHelped.Engine.Proof.Luck.EarlyCert
/-! # A move of the tapes that hides a coin of key generation

A coin of key generation is a coin of batch 1, the coin of the test of form, or a coin of batch 2 (`key_cases`). For the coin of
the test of form the shift moves the sixteen sharings of batch 1's tape that open it, and the mask of batch 1's degree test by
the opposite of their part in the test's sum. -/
noncomputable section
namespace GyreHelped.Engine.Luck.Hide
open Classical Finset Common Polynomial

variable {κ : ℕ} {S α β : Type}

theorem bind_coin {K : α → Plan κ S β} {t : Tag} {k} : ∀ {c : Plan κ S α} {V : List (Input κ)}, (c.bind K).run V = .coin t k →
    (∃ k', c.run V = .coin t k') ∨ ∃ V₁ V₂ a, V = V₁ ++ V₂ ∧ c.run V₁ = .pass a ∧ (K a).run V₂ = .coin t k := by
  intro c V h
  induction V generalizing c with
  | nil =>
    cases c with
    | pass a => exact .inr ⟨[], [], a, rfl, rfl, h⟩
    | coin t' k' => obtain ⟨rfl, -⟩ := Plan.coin.inj h; exact .inl ⟨k', rfl⟩
    | _ => cases h
  | cons e V ih =>
    by_cases hp : ∃ a, c = .pass a
    · obtain ⟨a, rfl⟩ := hp
      exact .inr ⟨[], e :: V, a, rfl, rfl, h⟩
    · rw [Plan.run_cons, Plan.bind_after _ (not_exists.1 hp)] at h
      exact (ih h).imp id fun ⟨V₁, V₂, a, h1, h2, h3⟩ => ⟨e :: V₁, V₂, a, by rw [h1]; rfl, h2, h3⟩

section Key
variable [AddCommGroup S] [Module Fq S] {L : Layer.LockField} (sl : Key.Slots L) (N M h : ℕ) (levels : List ℕ)
  (E : Rho → Mat) (pub : (Fin 1 → Fq) →ₗ[Fq] S) (F : Key.Forms S N M L.ℓ sl.d)
/-- Batch 1. -/
def batch1 (τ τ' : ℕ → S) : Plan 1 S (Option (Key.Out1 S)) :=
  batch (Key.geo M h) pub Key.tapeLen Key.showLen τ τ' (Key.circuit pub τ)
/-- The circuit of batch 2, after batch 1's result and `ρ`'s list. -/
def circ2 (τ : ℕ → S) (o : Key.Out1 S) (pr : List Fq[X]) : Circ 1 S (Fin N → Fin 256 → Fin sl.d → S) :=
  Key.products pub sl N F.key (sl.baseAt (E (Key.rhoOf (Key.atZero 32 pr))) o.s1) τ
/-- The end of key generation, after batch 2. -/
def keyEnd (o : Key.Out1 S) (pr pt : List Fq[X]) (x : Fin N → Fin 256 → Fin sl.d → S) : Plan 1 S (Key.Held S N L.ℓ sl.d) :=
  .echo (.pass ⟨o.s1, Key.sigmaOf sl N x, F.keyAt, Key.rhoOf (Key.atZero 32 pr), Key.atZero (6 * 256) pt⟩)
/-- The combinations of the test of form. -/
def combList (δ : Ext Fq) : List (S × ℕ) :=
  (List.ofFn (F.shareComb δ)).map (·, h) ++ levels.flatMap fun l => (List.ofFn (F.levelComb l δ)).map (·, l + h - 1)
theorem combList_length (δ : Ext Fq) : (combList sl N M h levels F δ).length = 16 + 16 * levels.length := by
  simp [combList, List.length_flatMap, mul_comm]
  omega
theorem rest_eq (τ τ' : ℕ → S) (o : Key.Out1 S) : Key.rest sl N M h levels E pub F τ τ' (some o) =
    .list ((List.ofFn o.coins).map (·, h)) fun _ => .coin .form fun δ => .echo <| .list (combList sl N M h levels F δ) fun l =>
      if Key.LaneTest levels l then .sealed ((List.ofFn o.rho).map (·, h)) fun pr =>
        if ∀ b, (Key.atZero 32 pr b).val < 256 then
          .sealed ((List.ofFn (Gyre.Circuit.matAct (E (Key.rhoOf (Key.atZero 32 pr))) o.s1 + o.s2)).map (·, h)) fun pt =>
            (batch (Key.geo M h) pub (N * 256 * sl.d) (N * 256 * sl.d) τ τ' (circ2 sl N M E pub F τ o pr)).bind
              (keyEnd sl N M F o pr pt)
        else .stop
      else .stop := rfl
/-- The inputs between the two batches pass their tests. -/
def Between (c l pr pt : List Fq[X]) : Prop := c.length = 16 ∧ l.length = 16 + 16 * levels.length ∧ Key.LaneTest levels l ∧
  pr.length = 32 ∧ (∀ b, (Key.atZero 32 pr b).val < 256) ∧ pt.length = 6 * 256
variable {levels} {c l pr pt : List Fq[X]}
theorem rest_run (hB : Between levels c l pr pt) (τ τ' : ℕ → S) (o : Key.Out1 S) (δ : Ext Fq) :
    (Key.rest sl N M h levels E pub F τ τ' (some o)).run [.listed c, .coin δ, .echoed, .listed l, .sealed pr, .sealed pt] =
      (batch (Key.geo M h) pub (N * 256 * sl.d) (N * 256 * sl.d) τ τ' (circ2 sl N M E pub F τ o pr)).bind
        (keyEnd sl N M F o pr pt) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
  rw [rest_eq, run_list (by simpa using h1), Plan.run_cons, Plan.after, Plan.run_cons, Plan.after,
    run_list (by rwa [combList_length]), if_pos h3, run_sealed (by simpa using h4), if_pos h5,
    run_sealed (by rwa [List.length_map, List.length_ofFn]), Plan.run_nil]
theorem rest_agree (hB : Between levels c l pr pt) (τ τ' τ₂ : ℕ → S) (o : Key.Out1 S) (δ : Ext Fq) :
    Agree (Key.rest sl N M h levels E pub F τ τ₂ (some o)) (Key.rest sl N M h levels E pub F τ τ' (some o))
      [.listed c, .coin δ, .echoed, .listed l, .sealed pr, .sealed pt] := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
  have e1 : c.length = ((List.ofFn o.coins).map (·, h)).length := by simpa using h1
  have e2 : l.length = (combList sl N M h levels F δ).length := by rwa [combList_length]
  have e4 : pr.length = ((List.ofFn o.rho).map (·, h)).length := by simpa using h4
  rw [rest_eq, rest_eq]
  simp only [Agree, Plan.after, if_pos e1, if_pos e2, if_pos h3, if_pos e4, if_pos h5, Same, and_self]
theorem rest_coin {τ τ' : ℕ → S} {o : Option (Key.Out1 S)} {V : List (Input 1)} {t : Tag} {k}
    (hV : (Key.rest sl N M h levels E pub F τ τ' o).run V = .coin t k) : ∃ o', o = some o' ∧ ((∃ c, V = [.listed c]) ∨
      ∃ c δ l pr pt V', V = [.listed c, .coin δ, .echoed, .listed l, .sealed pr, .sealed pt] ++ V' ∧ Between levels c l pr pt ∧
        ∃ k', (batch (Key.geo M h) pub (N * 256 * sl.d) (N * 256 * sl.d) τ τ' (circ2 sl N M E pub F τ o' pr)).run V' =
          .coin t k') := by
  cases o with
  | none => rw [Key.rest, Plan.run_stop] at hV; cases hV
  | some o =>
  refine ⟨o, rfl, ?_⟩
  have ns : ∀ {c : Plan 1 S (Key.Held S N L.ℓ sl.d)} {V}, c.run V = .coin t k → c.run V ≠ .stop :=
    fun e => ne_of_eq_of_ne e (by simp)
  rw [rest_eq] at hV
  rcases V with _ | ⟨e₁, V⟩
  · cases hV
  obtain ⟨c, rfl, h1⟩ := inv_list (ns hV)
  rw [run_list h1] at hV
  rcases V with _ | ⟨e₂, V⟩
  · exact .inl ⟨c, rfl⟩
  obtain ⟨δ, rfl⟩ := inv_coin (ns hV)
  rw [Plan.run_cons, Plan.after] at hV
  rcases V with _ | ⟨e₃, V⟩
  · cases hV
  obtain rfl := inv_echo (ns hV)
  rw [Plan.run_cons, Plan.after] at hV
  rcases V with _ | ⟨e₄, V⟩
  · cases hV
  obtain ⟨l, rfl, h2⟩ := inv_list (ns hV)
  rw [run_list h2] at hV
  split_ifs at hV with h3
  swap
  · rw [Plan.run_stop] at hV; cases hV
  rcases V with _ | ⟨e₅, V⟩
  · cases hV
  obtain ⟨pr, rfl, h4⟩ := inv_sealed (ns hV)
  rw [run_sealed h4] at hV
  split_ifs at hV with h5
  swap
  · rw [Plan.run_stop] at hV; cases hV
  rcases V with _ | ⟨e₆, V⟩
  · cases hV
  obtain ⟨pt, rfl, h6⟩ := inv_sealed (ns hV)
  rw [run_sealed h6] at hV
  refine .inr ⟨c, δ, l, pr, pt, V, rfl, ⟨by simpa using h1, by rwa [combList_length] at h2, h3, by simpa using h4, h5,
    by rwa [List.length_map, List.length_ofFn] at h6⟩, (bind_coin hV).resolve_right ?_⟩
  rintro ⟨V₁, V₂, x, -, -, e⟩
  match V₂, e with
  | [], e => cases e
  | [i], e => obtain rfl := inv_echo (ns e); cases e
  | i :: i' :: V₂, e => obtain rfl := inv_echo (ns e); exact ns e (pass_run_cons _ _ _)

/-- Key generation as a function of the tapes by take. -/
def keyOfTapes (levels : List ℕ) (τ : ℕ → ℕ → S) : Plan 1 S (Key.Held S N L.ℓ sl.d) :=
  .deal 0 0 (Key.plan sl N M h levels E pub F (τ 1) (τ 2) (τ 3) (τ 4))
theorem key_run (τ : ℕ → ℕ → S) : (keyOfTapes sl N M h E pub F levels τ).run [.dealt, .taken] =
    (batch1 M h pub (τ 1) (τ 2)).bind (Key.rest sl N M h levels E pub F (τ 3) (τ 4)) := rfl
theorem key_eq (τ : ℕ → ℕ → S) : keyOfTapes sl N M h E pub F levels τ =
    .deal 0 0 (.take ((batch1 M h pub (τ 1) (τ 2)).bind (Key.rest sl N M h levels E pub F (τ 3) (τ 4)))) := rfl
/-- **Where a coin of key generation stands.** -/
theorem key_cases {τ : ℕ → ℕ → S} {W : List (Input 1)} {ps : List Fq[X]} {t : Tag} {k}
    (hV : (keyOfTapes sl N M h E pub F levels τ).run (W ++ [.echoed, .listed ps]) = .coin t k) : ∃ W', W = [.dealt, .taken] ++ W' ∧
    ((∃ t k, (batch1 M h pub (τ 1) (τ 2)).run (W' ++ [.echoed, .listed ps]) = .coin t k) ∨
     (∃ o, (batch1 M h pub (τ 1) (τ 2)).run (W' ++ [.echoed]) = .pass (some o)) ∨
     ∃ V₁ o c δ l pr pt W₂, W' = V₁ ++ [.listed c, .coin δ, .echoed, .listed l, .sealed pr, .sealed pt] ++ W₂ ∧
       (batch1 M h pub (τ 1) (τ 2)).run V₁ = .pass (some o) ∧ Between levels c l pr pt ∧
       ∃ t k, (batch (Key.geo M h) pub (N * 256 * sl.d) (N * 256 * sl.d) (τ 3) (τ 4) (circ2 sl N M E pub F (τ 3) o pr)).run
         (W₂ ++ [.echoed, .listed ps]) = .coin t k) := by
  have hs := ne_of_eq_of_ne hV (show Plan.coin t k ≠ .stop by simp)
  obtain ⟨W', rfl⟩ : ∃ W', W = [.dealt, .taken] ++ W' := by
    rw [key_eq] at hs
    generalize (batch1 M h pub (τ 1) (τ 2)).bind (Key.rest sl N M h levels E pub F (τ 3) (τ 4)) = c at hs
    clear hV
    match W, hs with
    | [], hs => cases inv_deal hs
    | [_], hs => obtain rfl := inv_deal hs; cases inv_take (V := [.listed ps]) hs
    | _ :: e :: W', hs =>
      obtain rfl := inv_deal hs
      rw [List.cons_append, Plan.run_cons, Plan.after, List.cons_append] at hs
      obtain rfl := inv_take hs
      exact ⟨W', rfl⟩
  refine ⟨W', rfl, ?_⟩
  rw [List.append_assoc, Plan.run_append, key_run] at hV
  rcases bind_coin hV with ⟨k', e⟩ | ⟨V₁, V₂, a, e, h1, h2⟩
  · exact .inl ⟨t, k', e⟩
  obtain ⟨o, rfl, ⟨c, rfl⟩ | ⟨c, δ, l, pr, pt, V', rfl, hB, k', h3⟩⟩ := rest_coin sl N M h E pub F h2
  · obtain ⟨rfl, -⟩ := List.append_inj' (show W' ++ [.echoed] ++ [.listed ps] = V₁ ++ [.listed c] by simpa using e) rfl
    exact .inr (.inl ⟨o, h1⟩)
  · obtain ⟨W₀, ps₀, U, -, hV', -⟩ := (led_batch (Key.geo M h) pub _ _ _ _ _ []).pre h3
    obtain ⟨W₂, rfl⟩ : [Input.echoed, .listed ps] <:+ V' :=
      List.suffix_of_suffix_length_le (l₃ := W' ++ [.echoed, .listed ps]) (List.suffix_append _ _)
        (by rw [e, ← List.append_assoc]; exact List.suffix_append _ _) (by rw [hV']; simp; omega)
    exact .inr (.inr ⟨V₁, o, c, δ, l, pr, pt, W₂, List.append_cancel_right (e.trans (by simp)), h1, hB, t, k', h3⟩)
end Key

theorem batch_pass_counts [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) {n nC : ℕ}
    {τ τ' : ℕ → S} {c : Circ g.κ S α} {V : List (Input g.κ)} {a : α} (h : (batch g pub n nC τ τ' c).run V = .pass a) :
    takesIn V = 2 ∧ dealsIn V = 2 := by
  have := (shape_batch (cap := 2) (need := fun _ => 0) (fin := fun _ m => m.takes = 2 ∧ m.deals = 2) g pub n nC τ τ' c 0 false 0
    (by omega) (by omega) fun _ => ⟨rfl, rfl⟩).run V
  rw [h] at this
  exact ⟨(markOf_spec V).1.symm.trans this.1, (markOf_spec V).2.1.symm.trans this.2⟩
theorem alike_ask {v v' : List (Show S)} {k : List (Fin κ → Fq) → Circ κ S α} {k' : List (Fin κ → Fq) → Circ κ S β} (e : v = v')
    (h : ∀ o, Alike (k o) (k' o)) : Alike (.ask v k) (.ask v' k') := e ▸ .ask v k k' h

section Shape
variable [AddCommGroup S] [Module Fq S] {L : Layer.LockField} (sl : Key.Slots L) (N M h : ℕ) (E : Rho → Mat)
  (pub : (Fin 1 → Fq) →ₗ[Fq] S) (F : Key.Forms S N M L.ℓ sl.d)
/-- Batch 1's circuit does not show the sharings that open the coin of the test of form. -/
theorem circuit_alike {τ τ₂ : ℕ → S} (hτ : ∀ x, x < 5904 ∨ 5920 ≤ x → τ₂ x = τ x) :
    Alike (Key.circuit pub τ₂) (Key.circuit pub τ) := by
  have hB (i : ℕ) (hi : i < 264) : τ₂ (Key.bitPlace i) = τ (Key.bitPlace i) := hτ _ (by unfold Key.bitPlace; omega)
  have hT (i : ℕ) (hi : i < 5640) : τ₂ (Key.tritPlace i) = τ (Key.tritPlace i) := hτ _ (by unfold Key.tritPlace; omega)
  have hM (i : ℕ) : τ₂ (Key.maskPlace i) = τ (Key.maskPlace i) := hτ _ (by unfold Key.maskPlace; omega)
  rw [Key.circuit, Key.circuit]
  refine alike_ask ?_ fun o₁ => ?_
  · refine congrArg₂ (· ++ ·) (List.map_congr_left fun i hi => ?_) (List.map_congr_left fun i hi => ?_)
    · rw [hB i (List.mem_range.1 hi)]
    · rw [hT i (List.mem_range.1 hi), hM i]
  · dsimp only
    refine alike_ask (List.map_congr_left fun i hi => ?_) fun o₂ => .ret _ _
    rw [hT i (List.mem_range.1 hi), hM i]
theorem batch1_coins {τ τ' : ℕ → S} {V : List (Input 1)} {o : Key.Out1 S} (hV : (batch1 M h pub τ τ').run V = .pass (some o)) :
    o.coins = fun i : Fin 16 => τ (Key.coinPlace i) := by
  have : Led (fun a _ => ∀ o : Key.Out1 S, a = some o → o.coins = fun i : Fin 16 => τ (Key.coinPlace i))
      (batch1 M h pub τ τ') [] := by
    unfold batch1 batch
    refine led_ite ?_
    rw [Key.circuit]
    refine fun o₁ o₂ => led_check (Key.geo M h) pub _ _ _ _ (.pass _) (fun W _ => ?_) _
    refine fun o ho => ?_
    obtain ⟨_, -, ho⟩ := Option.bind_eq_some_iff.1 ho
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 ho
    rfl
  have := this.run V
  rw [hV] at this
  exact this o rfl
theorem circuit_shape (τ : ℕ → S) : (Key.circuit pub τ).map (forget S) (Option.map (Key.Out1.map (forget S))) =
    Key.circuit (0 : (Fin 1 → Fq) →ₗ[Fq] PUnit) 0 := by
  rw [← Key.circuit_map, LinearMap.zero_comp, Subsingleton.elim (forget S ∘ τ) 0]
theorem batch1_shape (τ τ' : ℕ → S) : (batch1 M h pub τ τ').map (forget S) (Option.map (Key.Out1.map (forget S))) =
    batch1 M h (0 : (Fin 1 → Fq) →ₗ[Fq] PUnit) 0 0 :=
  (batch_shape (Key.geo M h) pub _ _ τ τ' _ _).trans (congrArg _ (circuit_shape pub τ))
theorem circ2_shape (τ : ℕ → S) (o : Key.Out1 S) (pr : List Fq[X]) :
    (circ2 sl N M E pub F τ o pr).map (forget S) (fun x i p c => forget S (x i p c)) =
      Key.products (0 : (Fin 1 → Fq) →ₗ[Fq] PUnit) sl N 0 0 0 := by
  rw [circ2, ← Key.products_map, LinearMap.zero_comp, Subsingleton.elim (forget S ∘ τ) 0]
theorem batch1_pass {S' : Type} [AddCommGroup S'] [Module Fq S'] {pub' : (Fin 1 → Fq) →ₗ[Fq] S'} {τ₀ τ₀' : ℕ → S'}
    {V : List (Input 1)} {o₀ : Key.Out1 S'} (h₀ : (batch1 M h pub' τ₀ τ₀').run V = .pass (some o₀)) (τ τ' : ℕ → S) :
    ∃ o, (batch1 M h pub τ τ').run V = .pass (some o) := by
  have e := congrArg (·.run V) ((batch1_shape M h pub τ τ').trans (batch1_shape M h pub' τ₀ τ₀').symm)
  simp only [Plan.run_map, h₀] at e
  obtain ⟨a, ha, e⟩ := Plan.map_eq_pass e
  cases a with
  | none => cases e
  | some o => exact ⟨o, ha⟩
end Shape

/-- The move of sixteen sharings from place `i`. -/
def formMove (i : ℕ) (P : ℕ → Fq[X]) (x : ℕ) : Fq[X] := if i ≤ x ∧ x < i + 16 then P (x - i) else 0
/-- A coordinate of an element of the field of coins. -/
def coordAt (r : Ext Fq) (j : ℕ) : Fq := if h : j < 16 then r ⟨j, h⟩ else 0
/-- The shift for the coin of the test of form: its sharings from place `i` of a tape of `n`, and the degree test's mask from place
`m` under the coin `δ`. -/
def formShift (i n m : ℕ) (δ : Ext Fq) : Shift :=
  ⟨1, i, 16, fun P k x => if k = 1 then formMove i P x else if k = 2 ∧ m ≤ x ∧ x < m + 16 then
      -∑ u ∈ range n, coordAt (δ.pow (u + 1)) (x - m) • formMove i P u else 0,
    fun k => if k = 1 then i + 16 else if k = 2 then m + 16 else 0⟩
section Form
variable {i n m : ℕ} (δ : Ext Fq)
theorem formShift_ok {W : List (Input 1)} (hi : i + 16 ≤ 2 ^ 24) (hm : m + 16 ≤ 2 ^ 24) (ht : 1 < takesIn W) :
    (formShift i n m δ).Ok W where
  own P e he := by
    simp only [formShift] at he ⊢
    rw [if_pos trivial, formMove, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  small P k x h := by
    simp only [formShift] at h ⊢
    by_cases h1 : k = 1
    · rw [if_pos h1] at h ⊢
      exact if_neg (by omega)
    · rw [if_neg h1] at h ⊢
      exact if_neg fun h2 => by rw [if_pos h2.1] at h; omega
  bound k := by simp only [formShift]; split_ifs <;> omega
  first := rfl
  few k hk := by simp only [formShift]; rw [if_neg (by omega), if_neg (by omega)]
  span N P h k x := by
    have h1 (x) : formMove i P x ∈ N := by unfold formMove; split_ifs; exacts [h _, N.zero_mem]
    simp only [formShift]
    split_ifs
    exacts [h1 x, N.neg_mem (N.sum_mem fun u _ => N.smul_mem _ (h1 u)), N.zero_mem]
  took := ht
  many := le_rfl
variable (P : ℕ → Fq[X]) (τ : ℕ → ℕ → Fq) (V : List (Input κ)) (x : Fq)
theorem form_one {y : ℕ} (hy : y < i ∨ i + 16 ≤ y) : (τ + cut V ((formShift i n m δ).mv P) x) 1 y = τ 1 y := by
  simp only [Pi.add_apply, cut, formShift, if_true, formMove, if_neg (show ¬ (i ≤ y ∧ y < i + 16) by omega),
    eval_zero, ite_self, add_zero]
theorem form_two {y : ℕ} (hy : y < m) : (τ + cut V ((formShift i n m δ).mv P) x) 2 y = τ 2 y := by
  simp only [Pi.add_apply, cut, formShift, if_neg (show ¬ (2 = 1) by omega),
    if_neg (show ¬ (True ∧ m ≤ y ∧ y < m + 16) by omega), eval_zero, ite_self, add_zero]
/-- The degree test's sum stays. -/
theorem form_combine (h3 : 3 ≤ takesIn V) : combine (Ext.read ((τ + cut V ((formShift i n m δ).mv P) x) 2) m)
    ((τ + cut V ((formShift i n m δ).mv P) x) 1) n δ = combine (Ext.read (τ 2) m) (τ 1) n δ := by
  funext kk
  have := kk.2
  simp only [combine, Pi.add_apply, Finset.sum_apply, Ext.read, Ext.scale, cut, formShift, if_true,
    if_pos (show 1 < takesIn V by omega), if_neg (show ¬ (2 = 1) by omega), if_pos (show 2 < takesIn V by omega),
    if_pos (show True ∧ m ≤ m + kk ∧ m + kk < m + 16 from ⟨trivial, by omega, by omega⟩), eval_neg, eval_finset_sum,
    eval_smul, smul_eq_mul, Nat.add_sub_cancel_left, coordAt, dif_pos this, mul_add, sum_add_distrib]
  ring
end Form

section Cert
variable {L : Layer.LockField} (sl : Key.Slots L) (N M h : ℕ) (levels : List ℕ) (E : Rho → Mat)
theorem form_cert (pub : (Fin 1 → Fq) →ₗ[Fq] Fq) (F : Key.Forms Fq N M L.ℓ sl.d) {W₁ : List (Input 1)} {δ : Ext Fq}
    {l : List Fq[X]} {m : ℕ}
    (hpass : ∀ τ τ', ∃ o, (batch1 M h pub τ τ').run (W₁ ++ [.coin δ, .listed l] ++ [.echoed]) = .pass (some o))
    (hm : ∀ τ, batchMask (Key.circuit pub τ) (W₁ ++ [.coin δ, .listed l]) = m) (x : Fq) :
    Cert (formShift 5904 Key.tapeLen m δ) ([.dealt, .taken] ++ (W₁ ++ [.coin δ, .listed l])) x (keyOfTapes sl N M h E pub F levels) := by
  have ns (τ τ') : (batch1 M h pub τ τ').run (W₁ ++ [.coin δ, .listed l] ++ [.echoed]) ≠ .stop := by
    obtain ⟨o, ho⟩ := hpass τ τ'
    exact ne_of_eq_of_ne ho (by simp)
  have opens (τ : ℕ → ℕ → Fq) : ∃ k, (keyOfTapes sl N M h E pub F levels τ).run
      ([.dealt, .taken] ++ (W₁ ++ [.coin δ, .listed l]) ++ [.echoed]) =
        .list ((List.range 16).map fun e => (τ 1 (5904 + e), h)) k := by
    obtain ⟨o, ho⟩ := hpass (τ 1) (τ 2)
    rw [List.append_assoc, Plan.run_append, key_run, ← List.append_nil (_ ++ [Input.echoed]), Plan.run_bind_pass _ _ _ _ _ ho,
      Plan.run_nil, rest_eq, batch1_coins M h pub ho]
    refine ⟨_, congrArg (Plan.list · _) (List.ext_getElem (by simp) fun i h1 h2 => ?_)⟩
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range, Key.coinPlace]
  have last (τ : ℕ → ℕ → Fq) := (hpass (τ 1) (τ 2)).elim fun o ho =>
    batch_last (β := Option (Key.Out1 Fq)) (Key.geo M h) pub Key.tapeLen Key.showLen ho
  refine ⟨fun P τ V hV => ?_, fun τ => ⟨h, opens τ⟩, fun τ V r n k hV hk => ?_⟩
  · have h1 := fun y => form_one (i := 5904) (n := Key.tapeLen) (m := m) δ P τ V x (y := y)
    have h2 := fun y => form_two (i := 5904) (n := Key.tapeLen) (m := m) δ P τ V x (y := y)
    have h3 := form_combine (i := 5904) (n := Key.tapeLen) (m := m) δ P τ V x
    generalize τ + cut V ((formShift 5904 Key.tapeLen m δ).mv P) x = τ₂ at h1 h2 h3 ⊢
    have lift (U : List (Input 1)) (hU : U <+: W₁ ++ [.coin δ, .listed l] ++ [.echoed])
        (hA : Agree (batch1 M h pub (τ₂ 1) (τ₂ 2)) (batch1 M h pub (τ 1) (τ 2)) U) :
        Agree (keyOfTapes sl N M h E pub F levels τ₂) (keyOfTapes sl N M h E pub F levels τ) ([.dealt, .taken] ++ U) := by
      obtain ⟨U', hU'⟩ := hU
      rw [agree_append, key_run, key_run]
      exact ⟨⟨⟨rfl, rfl⟩, trivial, trivial⟩, agree_bind _ _ hA (ne_stop_prefix (U := U') (hU' ▸ ns _ _))⟩
    obtain ⟨ht, -, -, W₁', δ', l', e, hA⟩ := last τ
    obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
    obtain ⟨rfl, rfl⟩ : δ = δ' ∧ l = l' := by simpa using e'
    obtain ⟨a1, a2⟩ := hA (τ₂ 1) (τ₂ 2) _ (circuit_alike pub h1) (by rw [hm]; exact h2)
    by_cases h4 : 3 ≤ takesIn V
    · refine Agree.same (e := .echoed) ?_ hV
      rw [List.append_assoc]
      exact lift _ List.prefix_rfl (a2 (by rw [hm]; exact h3 h4))
    · refine Agree.same (e := .coin δ) (W := [.dealt, .taken] ++ W₁) ?_ ?_
      · rw [List.append_assoc]
        exact lift _ ⟨[.listed l, .echoed], by simp⟩ a1
      · rcases List.prefix_or_prefix_of_prefix hV (show [.dealt, .taken] ++ W₁ <+: _ from ⟨[.coin δ, .listed l], by simp⟩)
          with l' | l'
        · exact l'
        · have := takesIn_mono l'
          rw [takesIn_append] at this ht
          simp only [takesIn, List.filter_cons, List.filter_nil, List.length_cons, List.length_nil] at this ht h4
          simp at this ht h4
          omega
  · obtain ⟨k', ho⟩ := opens τ
    have hs := ne_of_eq_of_ne ho (show Plan.list _ k' ≠ .stop by simp)
    obtain ⟨-, hc, ⟨W₂, hW₂, hd₂, r', n', c', e, hr⟩, -⟩ := last τ
    simp only [formShift]
    split_ifs with hV1 hV2
    · obtain ⟨-, os, a, L', R, e₀, -⟩ := batch_start (Key.geo M h) pub Key.tapeLen Key.showLen (U := []) (ns (τ 1) (τ 2))
      obtain rfl := deal_unique (W₁ := [.dealt, .taken]) hs hV hk ⟨.taken :: (List.map .shown os ++ R), by rw [e₀]; rfl⟩ hV1
      rw [key_run, batch1, batch, if_neg hc] at hk
      obtain ⟨rfl, -⟩ := Plan.deal.inj hk
      unfold Key.tapeLen
      omega
    · obtain rfl := deal_unique (W₁ := [.dealt, .taken] ++ W₂) hs hV hk
        (by rw [List.append_assoc]; exact (List.prefix_append_right_inj _).2 hW₂) (by rw [dealsIn_append, hd₂, hV2]; rfl)
      rw [Plan.run_append, key_run, batch1, Plan.run_bind _ _ _ (no_pass_before (ne_of_eq_of_ne e (by simp))), e] at hk
      obtain ⟨rfl, -⟩ := Plan.deal.inj hk
      rw [← hm (τ 1)]
      exact hr
    · exact Nat.zero_le _

/-- Batch 1's result, once it has passed. -/
def outOf (c : Plan 1 Fq (Option (Key.Out1 Fq))) : Key.Out1 Fq :=
  match c with | .pass (some o) => o | _ => ⟨0, 0, 0, 0⟩
/-- **A shift for each coin of key generation**, the same for all helpers. -/
theorem key_cert {W : List (Input 1)} {ps : List Fq[X]} {pub₀ F₀ τ₀}
    (hW : ∃ t k, (keyOfTapes (S := Fq) sl N M h E pub₀ F₀ levels τ₀).run (W ++ [.echoed, .listed ps]) = .coin t k) :
    ∃ σ : Shift, σ.Ok W ∧ ∀ pub F x, Cert σ W x (keyOfTapes sl N M h E pub F levels) := by
  obtain ⟨t, k, hW⟩ := hW
  obtain ⟨W', rfl, hc | ⟨o₀, hc⟩ | ⟨V₁, o₀, c, δ, l, pr, pt, W₂, rfl, h₁, hB, hc⟩⟩ := key_cases sl N M h E pub₀ F₀ hW
  · have hi (pub : (Fin 1 → Fq) →ₗ[Fq] Fq) (τ) : batchCoin (Key.circuit pub τ) W' =
        batchCoin (Key.circuit (0 : (Fin 1 → Fq) →ₗ[Fq] PUnit) 0) W' := by
      rw [← circuit_shape pub τ, batchCoin, batchCoin, pairsOf_map]
    have hcoin (pub : (Fin 1 → Fq) →ₗ[Fq] Fq) (τ τ') :=
      (coin_of_shape (batch1_shape M h pub τ τ')).2 ((coin_of_shape (batch1_shape M h pub₀ _ _)).1 hc)
    obtain ⟨t, k, hc⟩ := hc
    obtain ⟨h1, h2, -⟩ := batch_coin (Key.geo M h) pub₀ _ _ hc
    have := batchMask_le le_rfl (Key.circuit pub₀ (τ₀ 1)) W'
    refine ⟨coinShift 2 (batchCoin (Key.circuit (0 : (Fin 1 → Fq) →ₗ[Fq] PUnit) 0) W') (coinShares 1),
      coinShift_ok (by omega) (by omega) (by rw [← hi pub₀ (τ₀ 1)]; exact h1.trans (Nat.le_of_add_right_le this))
        (by rw [takesIn_append, h2]; decide) (coinShares_le le_rfl).2, fun pub F x => ?_⟩
    exact cert_of_batch (Key.geo M h) pub Key.tapeLen Key.showLen (k₁ := 1) (c := fun τ => Key.circuit pub (τ 1))
      (K := fun τ => Key.rest sl N M h levels E pub F (τ 3) (τ 4)) (by omega) (key_run sl N M h E pub F)
      (fun τ τ₂ e => ⟨⟨⟨rfl, rfl⟩, trivial, trivial⟩, by rw [e 1 (by omega)]⟩) (fun τ => hcoin pub _ _) (fun τ => hi pub _) rfl x
  · have hm (pub : (Fin 1 → Fq) →ₗ[Fq] Fq) (τ) : batchMask (Key.circuit pub τ) W' =
        batchMask (Key.circuit (0 : (Fin 1 → Fq) →ₗ[Fq] PUnit) 0) W' := by
      rw [← circuit_shape pub τ, batchMask, batchMask, pairsOf_map]
    obtain ⟨ht, -, -, W₁, δ, l, rfl, -⟩ := batch_last (β := Unit) (Key.geo M h) pub₀ _ _ hc
    exact ⟨formShift 5904 Key.tapeLen _ δ, formShift_ok δ (by omega) (batchMask_le le_rfl _ _) (by rw [takesIn_append, ht]; decide),
      fun pub F x => form_cert sl N M h levels E pub F (batch1_pass M h pub hc) (hm pub) x⟩
  · have hi (pub : (Fin 1 → Fq) →ₗ[Fq] Fq) (F τ o) : batchCoin (circ2 sl N M E pub F τ o pr) W₂ =
        batchCoin (Key.products (0 : (Fin 1 → Fq) →ₗ[Fq] PUnit) sl N 0 0 0) W₂ := by
      rw [← circ2_shape sl N M E pub F τ o pr, batchCoin, batchCoin, pairsOf_map]
    have sh (pub : (Fin 1 → Fq) →ₗ[Fq] Fq) (F τ τ' o) := (batch_shape (Key.geo M h) pub (N * 256 * sl.d) (N * 256 * sl.d) τ τ' _
      _).trans (congrArg _ (circ2_shape sl N M E pub F τ o pr))
    have hcoin (pub F τ τ' o) := (coin_of_shape (sh pub F τ τ' o)).2 ((coin_of_shape (sh pub₀ F₀ _ _ o₀)).1 hc)
    obtain ⟨t, k, hc⟩ := hc
    obtain ⟨h1, h2, -⟩ := batch_coin (Key.geo M h) pub₀ _ _ hc
    obtain ⟨h3, h4⟩ := batch_pass_counts (Key.geo M h) pub₀ h₁
    have := batchMask_le le_rfl (circ2 sl N M E pub₀ F₀ (τ₀ 3) o₀ pr) W₂
    rw [← List.append_assoc]
    refine ⟨coinShift 4 (batchCoin (Key.products (0 : (Fin 1 → Fq) →ₗ[Fq] PUnit) sl N 0 0 0) W₂) (coinShares 1),
      coinShift_ok (by omega) (by omega) (by rw [← hi pub₀ F₀ (τ₀ 3) o₀]; exact h1.trans (Nat.le_of_add_right_le this))
        (by simp only [takesIn_append, h2, h3]; simp [takesIn]) (coinShares_le le_rfl).2, fun pub F x => ?_⟩
    have ho (τ : ℕ → ℕ → Fq) : (batch1 M h pub (τ 1) (τ 2)).run V₁ = .pass (some (outOf ((batch1 M h pub (τ 1) (τ 2)).run V₁))) := by
      obtain ⟨o, ho⟩ := batch1_pass M h pub h₁ (τ 1) (τ 2)
      rw [ho]; rfl
    have hr (τ : ℕ → ℕ → Fq) : ((batch1 M h pub (τ 1) (τ 2)).bind (Key.rest sl N M h levels E pub F (τ 3) (τ 4))).run V₁ =
        Key.rest sl N M h levels E pub F (τ 3) (τ 4) (some (outOf ((batch1 M h pub (τ 1) (τ 2)).run V₁))) := by
      rw [← List.append_nil V₁, Plan.run_bind_pass _ _ _ _ _ (ho τ), List.append_nil, Plan.run_nil]
    refine cert_of_batch (Key.geo M h) pub _ _ (k₁ := 3)
      (c := fun τ => circ2 sl N M E pub F (τ 3) (outOf ((batch1 M h pub (τ 1) (τ 2)).run V₁)) pr)
      (K := fun τ => keyEnd sl N M F (outOf ((batch1 M h pub (τ 1) (τ 2)).run V₁)) pr pt) (by omega) (fun τ => ?_)
      (fun τ τ₂ e => ⟨?_, by rw [e 1 (by omega), e 2 (by omega), e 3 (by omega)]⟩) (fun τ => hcoin pub F _ _ _)
      (fun τ => hi pub F _ _) (by simp only [dealsIn_append, h4]; simp [dealsIn]) x
    · rw [Plan.run_append, Plan.run_append, key_run, hr, rest_run sl N M h E pub F hB]
    · rw [agree_append, agree_append, key_run, key_run, hr, hr, e 1 (by omega), e 2 (by omega), e 3 (by omega)]
      exact ⟨⟨⟨rfl, rfl⟩, trivial, trivial⟩, agree_bind _ _ (agree_refl _ _) (ne_of_eq_of_ne (ho τ) (by simp)),
        rest_agree sl N M h E pub F hB _ _ _ _ _⟩
end Cert
end GyreHelped.Engine.Luck.Hide
