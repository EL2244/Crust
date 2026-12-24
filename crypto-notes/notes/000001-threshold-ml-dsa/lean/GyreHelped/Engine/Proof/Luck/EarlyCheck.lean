import GyreHelped.Engine.Proof.Luck.EarlyAgree
import GyreHelped.Engine.Proof.Basic
/-! # What a batch sends before a coin opens, for the whole batch

`batch_coin` and `batch_last`, from the folds (`folds_coin`, `folds_last`) through the check and the circuit. -/
noncomputable section
namespace GyreHelped.Engine.Luck.Hide
open Classical Finset Common Polynomial

variable {κ : ℕ} {S S' α β γ : Type}

/-- The count of pairs of the shows in a log. -/
def pairsIn (log : List (Show S × (Fin κ → Fq))) : ℕ := (log.map (·.1.pairs.length)).sum
/-- The place of the sharings of the coin that follows `n` coins. -/
def checkCoin (κ pairs : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => coinAt κ n (coinShares κ) pairs
/-- The place of the degree test's mask. -/
def checkMask (κ pairs : ℕ) : ℕ := lastAt κ 8 (coinShares κ) pairs
theorem pass_run_cons (a : α) (e : Input κ) (V : List (Input κ)) : (Plan.pass a : Plan κ S α).run (e :: V) = .stop :=
  Plan.run_stop V

section Check
variable [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (n : ℕ)
theorem lastOpen_long {τ τ' : ℕ → S} {i : ℕ} {F G H : Ext S} {a : α} {e₁ e₂ e₃ : Input g.κ} {V : List (Input g.κ)}
    (h : (lastOpen g n τ τ' i F G H (.pass a)).run (e₁ :: e₂ :: e₃ :: V) ≠ .stop) : ∃ δ l, e₁ = .echoed ∧ e₂ = .coin δ ∧
      e₃ = .listed l ∧ l.length = 64 ∧ (∀ s : Fin g.κ, (laneExt l 0 s).mul (laneExt l 16 s) = laneExt l 32 s) ∧
      (V = [] ∨ V = [.echoed]) := by
  obtain rfl := inv_echo h
  rw [lastOpen, Plan.run_cons, Plan.after] at h
  obtain ⟨δ, rfl⟩ := inv_coin h
  rw [Plan.run_cons, Plan.after] at h
  obtain ⟨l, rfl, hl⟩ := inv_list h
  rw [run_list hl] at h
  split_ifs at h with ht
  · refine ⟨δ, l, rfl, rfl, rfl, by simpa using hl, ht, ?_⟩
    match V, h with
    | [], _ => exact .inl rfl
    | [e], h => exact .inr (by rw [inv_echo h])
    | e :: e' :: V, h =>
      obtain rfl := inv_echo h
      exact absurd (pass_run_cons a e' V) h
  · exact absurd (Plan.run_stop _) h
theorem lastOpen_ne_coin (τ τ' : ℕ → S) (i : ℕ) (F G H : Ext S) (a : α) (W : List (Input g.κ)) (ps : List Fq[X]) {t : Tag} {k} :
    (lastOpen g n τ τ' i F G H (.pass a)).run (W ++ [.echoed, .listed ps]) ≠ .coin t k := fun h => by
  have hs := ne_of_eq_of_ne h (show Plan.coin t k ≠ .stop by simp)
  match W, hs with
  | [], hs => obtain ⟨_, e⟩ := inv_coin (t := .degree) hs; cases e
  | [_], hs => obtain ⟨_, _, -, e, -⟩ := lastOpen_long g n hs; cases e
  | [_, _], hs => obtain ⟨_, _, -, -, e, -⟩ := lastOpen_long g n hs; cases e
  | _ :: _ :: _ :: W, hs =>
    obtain ⟨_, _, -, -, -, -, -, e | e⟩ := lastOpen_long g n hs
    · simp at e
    · simpa using congrArg List.length e
theorem lastOpen_pass {τ τ' : ℕ → S} {i : ℕ} {F G H : Ext S} {a a' : α} {V : List (Input g.κ)}
    (h : (lastOpen g n τ τ' i F G H (.pass a)).run V = .pass a') : ∃ δ l, V = [.echoed, .coin δ, .listed l, .echoed] ∧
      ∀ (τ₁ τ₂ : ℕ → S) (a₂ : β), Agree (lastOpen g n τ₁ τ₂ i F G H (.pass a₂)) (lastOpen g n τ τ' i F G H (.pass a))
        [.echoed, .coin δ] ∧ (combine (Ext.read τ₂ i) τ₁ n δ = combine (Ext.read τ' i) τ n δ →
        Agree (lastOpen g n τ₁ τ₂ i F G H (.pass a₂)) (lastOpen g n τ τ' i F G H (.pass a)) V) := by
  have hs := ne_of_eq_of_ne h (show Plan.pass a' ≠ .stop by simp)
  match V, h, hs with
  | [], h, _ => cases h
  | [e], h, hs => obtain rfl := inv_echo hs; cases h
  | [e, e'], h, hs =>
    obtain rfl := inv_echo hs
    obtain ⟨δ, rfl⟩ := inv_coin (t := .degree) hs
    cases h
  | _ :: _ :: _ :: V, h, hs =>
    obtain ⟨δ, l, rfl, rfl, rfl, hl, ht, rfl | rfl⟩ := lastOpen_long g n hs
    · simp [lastOpen, Plan.after, hl, ht] at h
    · refine ⟨δ, l, rfl, fun τ₁ τ₂ a₂ => ⟨by simp [lastOpen, Agree, Same, Plan.after], fun e => ?_⟩⟩
      simp [lastOpen, Agree, Same, Plan.after, hl, ht, e]

/-- The check past its caps. -/
def checkBody (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α) (γ : Ext Fq) : Plan g.κ S α :=
  foldsTo g pub τ' (fun i F G H => lastOpen g n τ τ' i F G H k) 8 0 (coinShares g.κ) (pairsIn log)
    ((log.mapIdx fun t x => x.1.pairs.map fun p => (γ.pow (t + 1)).scale p.1).flatten.getD · 0)
    ((log.map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten.getD · 0)
    (log.mapIdx fun t x => (γ.pow (t + 1)).scale (pub x.2 - x.1.lin)).sum
theorem check_eq (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α) :
    check g pub n τ τ' log k = if 2 ^ 24 < n + log.length ∨ 16 ^ 8 < pairsIn log then .stop else
      .deal (checkCounts g.κ (pairsIn log)).1 (checkCounts g.κ (pairsIn log)).2 (.echo (.take (.echo
        (.list (coinList g τ' 0) fun _ => .coin (.coin 0) (checkBody g pub n τ τ' log k))))) :=
  check_to g pub n τ τ' log k
theorem check_start {τ τ' : ℕ → S} {log : List (Show S × (Fin g.κ → Fq))} {k : Plan g.κ S α} {V : List (Input g.κ)}
    (h : (check g pub n τ τ' log k).run V ≠ .stop) (hV : 4 ≤ V.length) : ¬ (2 ^ 24 < n + log.length ∨ 16 ^ 8 < pairsIn log) ∧
      ∃ V', V = .dealt :: .echoed :: .taken :: .echoed :: V' := by
  rw [check_eq] at h
  split_ifs at h with hc
  · exact absurd (Plan.run_stop _) h
  match V, hV, h with
  | _ :: _ :: _ :: _ :: V', _, h =>
    obtain rfl := inv_deal h
    obtain rfl := inv_echo (V := _ :: _ :: V') h
    obtain rfl := inv_take (V := _ :: V') h
    obtain rfl := inv_echo (V := V') h
    exact ⟨hc, V', rfl⟩
theorem check_run {τ τ' : ℕ → S} {log : List (Show S × (Fin g.κ → Fq))} {k : Plan g.κ S α}
    (hc : ¬ (2 ^ 24 < n + log.length ∨ 16 ^ 8 < pairsIn log)) (V : List (Input g.κ)) :
    (check g pub n τ τ' log k).run (.dealt :: .echoed :: .taken :: .echoed :: V) =
      (Plan.list (coinList g τ' 0) fun _ => .coin (.coin 0) (checkBody g pub n τ τ' log k)).run V := by
  rw [check_eq, if_neg hc]; rfl
theorem check_agree {τ τ' τ₁ τ₂ : ℕ → S} {log : List (Show S × (Fin g.κ → Fq))} {k : Plan g.κ S α} {k₂ : Plan g.κ S β}
    (hc : ¬ (2 ^ 24 < n + log.length ∨ 16 ^ 8 < pairsIn log)) {V : List (Input g.κ)}
    (h : Agree (Plan.list (coinList g τ₂ 0) fun _ => .coin (.coin 0) (checkBody g pub n τ₁ τ₂ log k₂))
      (Plan.list (coinList g τ' 0) fun _ => .coin (.coin 0) (checkBody g pub n τ τ' log k)) V) :
    Agree (check g pub n τ₁ τ₂ log k₂) (check g pub n τ τ' log k) (.dealt :: .echoed :: .taken :: .echoed :: V) := by
  rw [check_eq, check_eq, if_neg hc, if_neg hc]
  exact ⟨⟨rfl, rfl⟩, trivial, trivial, trivial, h⟩
theorem open_agree {τ' τ₂ : ℕ → S} (hτ : ∀ x < coinShares g.κ, τ₂ x = τ' x) {K : Ext Fq → Plan g.κ S α}
    {K₂ : Ext Fq → Plan g.κ S β} {ps : List Fq[X]} (hp : ps.length = (coinList g τ' 0).length) {r : Ext Fq}
    {V : List (Input g.κ)} (h : Agree (K₂ r) (K r) V) :
    Agree (Plan.list (coinList g τ₂ 0) fun _ => .coin (.coin 0) K₂) (Plan.list (coinList g τ' 0) fun _ => .coin (.coin 0) K)
      (.listed ps :: .coin r :: V) := by
  rw [coinList_congr g (τ' := τ') fun x hx => hτ x (by omega)]
  simpa [Agree, Same, Plan.after, hp] using h

/-- Up to the opening of a coin, the check reads its tape below the places of that coin's sharings. -/
theorem check_coin {τ τ' : ℕ → S} {log : List (Show S × (Fin g.κ → Fq))} {a : α} {W : List (Input g.κ)} {ps : List Fq[X]}
    {t : Tag} {k} (h : (check g pub n τ τ' log (.pass a)).run (W ++ [.echoed, .listed ps]) = .coin t k) :
    ¬ (2 ^ 24 < n + log.length ∨ 16 ^ 8 < pairsIn log) ∧
    checkCoin g.κ (pairsIn log) (coinsIn W) + coinShares g.κ ≤ checkMask g.κ (pairsIn log) ∧
    (∃ W', W = .dealt :: .echoed :: .taken :: W' ∧ takesIn W' = 0) ∧ ∀ (τ₂ : ℕ → S) (a₂ : α),
      (∀ x < checkCoin g.κ (pairsIn log) (coinsIn W), τ₂ x = τ' x) →
      Agree (check g pub n τ τ₂ log (.pass a₂)) (check g pub n τ τ' log (.pass a)) (W ++ [.echoed]) ∧
      ∃ k', (check g pub n τ τ₂ log (.pass a₂)).run (W ++ [.echoed]) =
        .list (coinList g τ₂ (checkCoin g.κ (pairsIn log) (coinsIn W))) k' := by
  have hs := ne_of_eq_of_ne h (show Plan.coin t k ≠ .stop by simp)
  match W, h, hs with
  | [], _, hs =>
    rw [check_eq] at hs
    split_ifs at hs
    · exact absurd (Plan.run_stop _) hs
    · cases inv_deal hs
  | [e], _, hs =>
    rw [check_eq] at hs
    split_ifs at hs
    · exact absurd (Plan.run_stop _) hs
    · obtain rfl := inv_deal hs
      exact (hs rfl).elim
  | [_, _], _, hs => obtain ⟨-, _, e⟩ := check_start g pub n hs (by simp); simp at e
  | [_, _, _], _, hs =>
    obtain ⟨hc, _, e⟩ := check_start g pub n hs (by simp)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, -, -⟩ := e
    exact ⟨hc, by simpa [checkCoin, coinsIn, checkMask] using le_lastAt g.κ 8 _ _, ⟨[], rfl, rfl⟩, fun τ₂ _ _ =>
      ⟨check_agree g pub n hc trivial, _, check_run g pub n hc []⟩⟩
  | _ :: _ :: _ :: _ :: W', h, hs =>
    obtain ⟨hc, _, e⟩ := check_start g pub n hs (by simp)
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
    simp only [List.cons_append] at h hs
    rw [check_run g pub n hc] at h hs
    match W', h, hs with
    | [], _, hs => obtain ⟨_, e, -⟩ := inv_list hs; cases e
    | [_], _, hs =>
      obtain ⟨ps', rfl, hp⟩ := inv_list hs
      rw [List.singleton_append, run_list hp] at hs
      obtain ⟨_, e⟩ := inv_coin hs; cases e
    | _ :: _ :: W₃, h, hs =>
      obtain ⟨ps', rfl, hp⟩ := inv_list hs
      simp only [List.cons_append] at h hs
      rw [run_list hp] at h hs
      obtain ⟨r, rfl⟩ := inv_coin hs
      obtain ⟨h1, h2, h3⟩ := folds_coin g pub τ' _ (fun i F G H W => lastOpen_ne_coin g n τ τ' i F G H a W ps) _ _ _ _ _ _ _ W₃ h
      have hcoins : coinsIn (.dealt :: .echoed :: .taken :: .echoed :: .listed ps' :: .coin r :: W₃) = coinsIn W₃ + 1 := by
        simp [coinsIn]
      rw [hcoins]
      refine ⟨hc, h1, ⟨_, rfl, by simpa [takesIn] using h2⟩, fun τ₂ a₂ hτ => ?_⟩
      have hm := (le_foldCoin _ _).trans (foldCoin_le_coinAt g.κ (coinsIn W₃) (coinShares g.κ) (pairsIn log))
      obtain ⟨a1, k', a2⟩ := h3 τ₂ (fun i F G H => lastOpen g n τ τ₂ i F G H (.pass a₂)) hτ
      refine ⟨check_agree g pub n hc (open_agree g (fun x hx => hτ x (hx.trans_le hm)) hp a1), k', ?_⟩
      simp only [List.cons_append]
      rw [check_run g pub n hc, run_list (by simpa [coinList] using hp)]
      exact a2

/-- Up to the last opening, the check reads its tape below the degree test's mask. -/
theorem check_last {τ τ' : ℕ → S} {log : List (Show S × (Fin g.κ → Fq))} {a a' : α} {V : List (Input g.κ)}
    (h : (check g pub n τ τ' log (.pass a)).run V = .pass a') : ¬ (2 ^ 24 < n + log.length ∨ 16 ^ 8 < pairsIn log) ∧
    ∃ W₁ δ l, V = .dealt :: .echoed :: .taken :: W₁ ++ [.coin δ, .listed l, .echoed] ∧ takesIn W₁ = 0 ∧
      ∀ (τ₁ τ₂ : ℕ → S) (a₂ : β), (∀ x < checkMask g.κ (pairsIn log), τ₂ x = τ' x) →
      Agree (check g pub n τ₁ τ₂ log (.pass a₂)) (check g pub n τ τ' log (.pass a))
        (.dealt :: .echoed :: .taken :: W₁ ++ [.coin δ]) ∧
      (combine (Ext.read τ₂ (checkMask g.κ (pairsIn log))) τ₁ n δ = combine (Ext.read τ' (checkMask g.κ (pairsIn log))) τ n δ →
        Agree (check g pub n τ₁ τ₂ log (.pass a₂)) (check g pub n τ τ' log (.pass a)) V) := by
  have hs := ne_of_eq_of_ne h (show Plan.pass a' ≠ .stop by simp)
  have hV : 4 ≤ V.length := by
    by_contra hl
    rw [check_eq] at h hs
    split_ifs at h hs
    · exact hs (Plan.run_stop _)
    match V, hl, h, hs with
    | [], _, h, _ => cases h
    | [_], _, h, hs => obtain rfl := inv_deal hs; cases h
    | [_, _], _, h, hs => obtain rfl := inv_deal hs; obtain rfl := inv_echo (V := []) hs; cases h
    | [_, _, _], _, h, hs =>
      obtain rfl := inv_deal hs; obtain rfl := inv_echo (V := [_]) hs; obtain rfl := inv_take (V := []) hs; cases h
    | _ :: _ :: _ :: _ :: _, hl, _, _ => simp at hl
  obtain ⟨hc, V', rfl⟩ := check_start g pub n hs hV
  rw [check_run g pub n hc] at h hs
  match V', h, hs with
  | [], h, _ => cases h
  | [_], h, hs => obtain ⟨ps, rfl, hp⟩ := inv_list hs; rw [run_list hp] at h; cases h
  | _ :: _ :: V₃, h, hs =>
    obtain ⟨ps, rfl, hp⟩ := inv_list hs
    rw [run_list hp] at h hs
    obtain ⟨r, rfl⟩ := inv_coin hs
    obtain ⟨V₁, V₂, F, G, H, rfl, h2, h3⟩ := folds_last g pub τ' _ _ _ _ _ _ _ _ V₃ h
    have e0 := (h3 τ' (fun i F G H => lastOpen g n τ τ' i F G H (.pass a)) fun _ _ => rfl).2
    change (checkBody g pub n τ τ' log (.pass a) r).run _ = _ at h
    rw [Plan.run_append, checkBody, e0] at h
    obtain ⟨δ, l, rfl, h4⟩ := lastOpen_pass (β := β) g n h
    refine ⟨hc, .echoed :: .listed ps :: .coin r :: V₁ ++ [.echoed], δ, l, by simp, by simpa [takesIn] using h2,
      fun τ₁ τ₂ a₂ hτ => ?_⟩
    have hm := le_lastAt g.κ 8 (coinShares g.κ) (pairsIn log)
    obtain ⟨a1, a2⟩ := h3 τ₂ (fun i F G H => lastOpen g n τ₁ τ₂ i F G H (.pass a₂)) hτ
    have both (U : List (Input g.κ)) (hU : Agree (lastOpen g n τ₁ τ₂ _ F G H (.pass a₂)) (lastOpen g n τ τ' _ F G H (.pass a)) U) :
        Agree (check g pub n τ₁ τ₂ log (.pass a₂)) (check g pub n τ τ' log (.pass a))
          (.dealt :: .echoed :: .taken :: .echoed :: .listed ps :: .coin r :: (V₁ ++ U)) :=
      check_agree g pub n hc (open_agree g (fun x hx => hτ x (hx.trans_le hm)) hp
        (agree_append.2 ⟨a1, by rw [checkBody, checkBody, a2, e0]; exact hU⟩))
    exact ⟨by simpa using both _ (h4 τ₁ τ₂ a₂).1, fun e => both _ ((h4 τ₁ τ₂ a₂).2 e)⟩
end Check

/-! ## The circuit -/

/-- Two circuits that show the same values. -/
inductive Alike : Circ κ S α → Circ κ S β → Prop
  | ret (a : α) (b : β) : Alike (.ret a) (.ret b)
  | ask (v : List (Show S)) (k : List (Fin κ → Fq) → Circ κ S α) (k' : List (Fin κ → Fq) → Circ κ S β) :
      (∀ o, Alike (k o) (k' o)) → Alike (.ask v k) (.ask v k')
theorem Alike.refl (c : Circ κ S α) : Alike c c := by
  induction c with
  | ret a => exact .ret a a
  | ask v k ih => exact .ask v k k ih
theorem circ_agree {δ ε : Type} {c₂ : Circ κ S α} {c : Circ κ S β} (h : Alike c₂ c)
    (K₂ : α → List (Show S × (Fin κ → Fq)) → Plan κ S δ) (K : β → List (Show S × (Fin κ → Fq)) → Plan κ S ε)
    (log : List (Show S × (Fin κ → Fq))) (V : List (Input κ))
    (hK : ∀ a L W, c.follow log V = some (a, L, W) → ∀ a₂, Agree (K₂ a₂ L) (K a L) W) :
    Agree (c₂.plan K₂ log) (c.plan K log) V := by
  induction h generalizing log V with
  | ret a b => exact hK b log V rfl a
  | ask v k k' _ ih =>
    cases V with
    | nil => trivial
    | cons e V =>
      refine ⟨rfl, ?_⟩
      cases e with
      | shown o =>
        simp only [Circ.plan, Plan.after]
        split_ifs with ho
        · exact ih o _ V fun a L W hW => hK a L W (by rw [follow_ask_shown, if_pos ho]; exact hW)
        · exact agree_stop V
      | _ => exact agree_stop V
theorem follow_map (f : S → S') (g : α → β) : ∀ (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) (V : List (Input κ)),
    (c.map f g).follow (mapLog f log) V = (c.follow log V).map fun x => (g x.1, mapLog f x.2.1, x.2.2)
  | .ret _, _, _ => rfl
  | .ask _ _, _, [] => rfl
  | .ask v c, log, e :: V => by
    cases e with
    | shown o =>
      rw [Circ.map, follow_ask_shown, follow_ask_shown, List.length_map]
      split_ifs
      · rw [← follow_map f g (c o)]
        simp [mapLog, List.zip_map_left]
      · rfl
    | _ => rfl
/-- The count of pairs of the circuit's shows along the inputs. -/
def pairsOf (c : Circ κ S α) (V : List (Input κ)) : ℕ := ((c.follow [] V).map fun x => pairsIn x.2.1).getD 0
theorem pairsOf_map (f : S → S') (g : α → β) (c : Circ κ S α) (V : List (Input κ)) : pairsOf (c.map f g) V = pairsOf c V := by
  have := follow_map f g c [] V
  rw [pairsOf, show (c.map f g).follow [] V = _ from this, pairsOf]
  cases c.follow [] V <;> simp [pairsIn, mapLog, Show.map, Function.comp_def]
/-- The place of the sharings of the coin that opens after the echo on `W`. -/
def batchCoin (c : Circ κ S α) (W : List (Input κ)) : ℕ := checkCoin κ (pairsOf c (W.drop 2)) (coinsIn W)
/-- The place of the degree test's mask along `W`. -/
def batchMask (c : Circ κ S α) (W : List (Input κ)) : ℕ := checkMask κ (pairsOf c (W.drop 2))
theorem counts_shown (os : List (List (Fin κ → Fq))) (V : List (Input κ)) : coinsIn (os.map .shown ++ V) = coinsIn V ∧
    takesIn (os.map .shown ++ V) = takesIn V ∧ dealsIn (os.map .shown ++ V) = dealsIn V := by
  induction os with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons o os ih => exact ih

section Batch
variable [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (n nC : ℕ)
/-- A batch that goes on past `W` to a node after an echo has run its circuit within `W`. -/
theorem batch_start {τ τ' : ℕ → S} {c : Circ g.κ S α} {W U : List (Input g.κ)}
    (h : (batch g pub n nC τ τ' c).run (W ++ .echoed :: U) ≠ .stop) : ¬ 2 ^ 24 < n + nC ∧ ∃ os a L R,
      W = .dealt :: .taken :: (List.map .shown os ++ R) ∧ ∀ R', c.follow [] (List.map .shown os ++ R') = some (a, L, R') := by
  unfold batch at h
  split_ifs at h with hc
  · exact absurd (Plan.run_stop _) h
  match W, h with
  | [], h => cases inv_deal h
  | [_], h => obtain rfl := inv_deal h; exact (h (Plan.run_stop _)).elim
  | _ :: _ :: W', h =>
    obtain rfl := inv_deal h
    obtain rfl := inv_take (V := W' ++ .echoed :: U) h
    change (c.plan _ []).run (W' ++ .echoed :: U) ≠ .stop at h
    cases hf : c.follow [] W' with
    | none =>
      rw [Plan.run_append] at h
      rcases run_plan_none _ c [] W' hf with e | ⟨v, k, e⟩ <;> rw [e] at h <;> exact (h (Plan.run_stop _)).elim
    | some x =>
      obtain ⟨os, e, hos⟩ := follow_split c [] W' x.1 x.2.1 x.2.2 hf
      exact ⟨hc, os, x.1, x.2.1, x.2.2, by rw [e], hos⟩
theorem batch_run {τ τ' : ℕ → S} {c : Circ g.κ S α} (hc : ¬ 2 ^ 24 < n + nC) {V R : List (Input g.κ)} {a L}
    (hf : c.follow [] V = some (a, L, R)) :
    (batch g pub n nC τ τ' c).run (.dealt :: .taken :: V) = (check g pub n τ τ' L (.pass a)).run R := by
  rw [batch, if_neg hc]
  exact run_plan_follow _ c [] V a L R hf
theorem batch_agree {τ τ' τ₁ τ₂ : ℕ → S} {c : Circ g.κ S α} {c₂ : Circ g.κ S β} (hA : Alike c₂ c) (hc : ¬ 2 ^ 24 < n + nC)
    {V R : List (Input g.κ)} {a L} (hf : c.follow [] V = some (a, L, R))
    (h : ∀ a₂ : β, Agree (check g pub n τ₁ τ₂ L (.pass a₂)) (check g pub n τ τ' L (.pass a)) R) :
    Agree (batch g pub n nC τ₁ τ₂ c₂) (batch g pub n nC τ τ' c) (.dealt :: .taken :: V) := by
  rw [batch, batch, if_neg hc, if_neg hc]
  refine ⟨⟨rfl, rfl⟩, trivial, circ_agree hA _ _ [] V fun a' L' W' e a₂ => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ : a = a' ∧ L = L' ∧ R = W' := by simpa using hf.symm.trans e
  exact h a₂
/-- The check's dealing along `W` deals the sharings of every coin and the degree test's mask. -/
def BigDeal (c : Plan g.κ S α) (m : ℕ) (W : List (Input g.κ)) : Prop :=
  ∃ W₁, W₁ ++ [.dealt] <+: W ∧ dealsIn W₁ = 1 ∧ ∃ r k c', c.run W₁ = .deal r k c' ∧ m ≤ r
theorem bigDeal {τ τ' : ℕ → S} {c : Circ g.κ S α} (hc : ¬ 2 ^ 24 < n + nC) {os a L} {R : List (Input g.κ)}
    (hf : ∀ R', c.follow [] (List.map .shown os ++ R') = some (a, L, R'))
    (hc' : ¬ (2 ^ 24 < n + L.length ∨ 16 ^ 8 < pairsIn L)) :
    BigDeal g (batch g pub n nC τ τ' c) (checkMask g.κ (pairsIn L) + 16) (.dealt :: .taken :: (List.map .shown os ++ .dealt :: R)) :=
  ⟨.dealt :: .taken :: (List.map .shown os ++ []), ⟨R, by simp⟩, by simpa [dealsIn] using (counts_shown os []).2.2, _, _, _,
    by rw [batch_run g pub n nC hc (hf []), check_eq, if_neg hc']; rfl, lastAt_le_counts _ _⟩

/-- **Up to the opening of a coin, a batch reads the check's tape below the places of that coin's sharings.** -/
theorem batch_coin {τ τ' : ℕ → S} {c : Circ g.κ S α} {W : List (Input g.κ)} {ps : List Fq[X]} {t : Tag} {k}
    (h : (batch g pub n nC τ τ' c).run (W ++ [.echoed, .listed ps]) = .coin t k) :
    batchCoin c W + coinShares g.κ ≤ batchMask c W ∧ takesIn W = 2 ∧
    BigDeal g (batch g pub n nC τ τ' c) (batchMask c W + 16) W ∧ ∀ τ₂ : ℕ → S, (∀ x < batchCoin c W, τ₂ x = τ' x) →
      Agree (batch g pub n nC τ τ₂ c) (batch g pub n nC τ τ' c) (W ++ [.echoed]) ∧
      ∃ k', (batch g pub n nC τ τ₂ c).run (W ++ [.echoed]) = .list (coinList g τ₂ (batchCoin c W)) k' := by
  obtain ⟨hc, os, a, L, R, rfl, hf⟩ := batch_start g pub n nC (ne_of_eq_of_ne h (by simp))
  simp only [List.cons_append, List.append_assoc] at h ⊢
  rw [batch_run g pub n nC hc (hf _)] at h
  obtain ⟨hc', h1, ⟨W', rfl, h2⟩, h3⟩ := check_coin g pub n h
  have hp : pairsOf c (List.map .shown os ++ .dealt :: .echoed :: .taken :: W') = pairsIn L := by rw [pairsOf, hf]; rfl
  have hn : coinsIn (.dealt :: .taken :: (List.map .shown os ++ .dealt :: .echoed :: .taken :: W')) =
      coinsIn (.dealt :: .echoed :: .taken :: W') := (counts_shown os _).1
  simp only [batchCoin, batchMask, List.drop_succ_cons, List.drop_zero, hp, hn]
  refine ⟨h1, ?_, bigDeal g pub n nC hc hf hc', fun τ₂ hτ => ?_⟩
  · have := (counts_shown os (.dealt :: .echoed :: .taken :: W')).2.1
    simp only [takesIn, List.filter_cons, List.length_cons] at this h2 ⊢
    simp [this, h2]
  · obtain ⟨-, k', a2⟩ := h3 τ₂ a hτ
    exact ⟨batch_agree g pub n nC (Alike.refl c) hc (hf _) fun a₂ => (h3 τ₂ a₂ hτ).1, k', by
      rw [batch_run g pub n nC hc (hf _)]; exact a2⟩

/-- **Up to the last opening, a batch reads the check's tape below the degree test's mask**, and of the program's tape what its
circuit shows; the last opening adds the degree test's sum. -/
theorem batch_last {τ τ' : ℕ → S} {c : Circ g.κ S α} {W : List (Input g.κ)} {a : α}
    (h : (batch g pub n nC τ τ' c).run (W ++ [.echoed]) = .pass a) : takesIn W = 2 ∧ ¬ 2 ^ 24 < n + nC ∧
    BigDeal g (batch g pub n nC τ τ' c) (batchMask c W + 16) W ∧ ∃ W₁ δ l, W = W₁ ++ [.coin δ, .listed l] ∧
      ∀ (τ₁ τ₂ : ℕ → S) (c₂ : Circ g.κ S β), Alike c₂ c → (∀ x < batchMask c W, τ₂ x = τ' x) →
      Agree (batch g pub n nC τ₁ τ₂ c₂) (batch g pub n nC τ τ' c) (W₁ ++ [.coin δ]) ∧
      (combine (Ext.read τ₂ (batchMask c W)) τ₁ n δ = combine (Ext.read τ' (batchMask c W)) τ n δ →
        Agree (batch g pub n nC τ₁ τ₂ c₂) (batch g pub n nC τ τ' c) (W ++ [.echoed])) := by
  obtain ⟨hc, os, a', L, R, rfl, hf⟩ := batch_start g pub n nC (ne_of_eq_of_ne h (by simp))
  simp only [List.cons_append, List.append_assoc] at h ⊢
  rw [batch_run g pub n nC hc (hf _)] at h
  obtain ⟨hc', W₁, δ, l, e, h2, h3⟩ := check_last (β := β) g pub n h
  obtain rfl : R = .dealt :: .echoed :: .taken :: (W₁ ++ [.coin δ, .listed l]) :=
    List.append_cancel_right (e.trans (by simp))
  have hp : pairsOf c (List.map .shown os ++ .dealt :: .echoed :: .taken :: (W₁ ++ [.coin δ, .listed l])) = pairsIn L := by
    rw [pairsOf, hf]; rfl
  simp only [batchMask, List.drop_succ_cons, List.drop_zero, hp]
  refine ⟨?_, hc, bigDeal g pub n nC hc hf hc', .dealt :: .taken :: (List.map .shown os ++ .dealt :: .echoed :: .taken :: W₁),
    δ, l, by simp, fun τ₁ τ₂ c₂ hA hτ => ⟨?_, fun e => batch_agree g pub n nC hA hc (hf _) fun a₂ => (h3 τ₁ τ₂ a₂ hτ).2 e⟩⟩
  · have := (counts_shown os (.dealt :: .echoed :: .taken :: (W₁ ++ [.coin δ, .listed l]))).2.1
    simp only [takesIn, List.filter_cons, List.length_cons] at this h2 ⊢
    simp [this, h2]
  · simpa using batch_agree g pub n nC hA hc (hf _) fun a₂ => (h3 τ₁ τ₂ a₂ hτ).1
end Batch
end GyreHelped.Engine.Luck.Hide
