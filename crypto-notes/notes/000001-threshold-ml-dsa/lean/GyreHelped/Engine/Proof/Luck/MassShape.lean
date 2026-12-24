import GyreHelped.Engine.Proof.Shape
/-! # Where a batch reads its coins

Each coin of a batch but the degree test's opens right after an echo: the input before that echo is a take or the lanes of shows,
then come the echo and the list of the coin's sharings. The coin of tag `coin j` has `j` coins before it, `j ≤ 8`, and the joining
coin comes after at most `2^24 - n` shows. The degree test's coin follows the last fold's coin and one more echo, and its mask
stands at a place of the check's tape that does not depend on the last fold's coin (`batch_coinAt`). Along one path each tag has
one such echo (`opening_eq_of_coins`, `opening_eq_of_plain`). -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Finset Function Common Polynomial

section Runs
variable {κ : ℕ} {S α : Type}

/-- An input that no honest point fixes: a dealing, a take, or the lanes of shows. -/
def Free : Input κ → Prop | .dealt => True | .taken => True | .shown _ => True | _ => False
/-- The view ends with such an input. -/
def Cut (V : List (Input κ)) : Prop := ∃ W e, V = W ++ [e] ∧ Free e
/-- The number of coins in a view. -/
def coinsIn (V : List (Input κ)) : ℕ := (V.filter fun i => i matches .coin _).length
theorem coinsIn_append (V W : List (Input κ)) : coinsIn (V ++ W) = coinsIn V + coinsIn W := by
  simp [coinsIn, List.filter_append]

theorem run_snoc (c : Plan κ S α) (V : List (Input κ)) (e : Input κ) : c.run (V ++ [e]) = (c.run V).after e :=
  Shape.run_append c V [e]
theorem run_ne_stop {c : Plan κ S α} {V W : List (Input κ)} (h : c.run (V ++ W) ≠ .stop) : c.run V ≠ .stop := fun e =>
  h (by rw [Shape.run_append, e, Shape.run_stop])

theorem after_opening {v : List (S × ℕ)} {t : Tag} {K : Ext Fq → Plan κ S α} {ps : List Fq[X]} (h : ps.length = v.length)
    (r : Ext Fq) : (((Plan.echo (.list v fun _ => .coin t K)).after .echoed).after (.listed ps)).after (.coin r) = K r := by
  simp only [Plan.after, if_pos h]

/-- Every coin node that the plan reaches, after the inputs `W`, meets `Q`. -/
def CoinsOk (Q : List (Input κ) → Tag → Prop) (c : Plan κ S α) (W : List (Input κ)) : Prop :=
  ∀ V t k, c.run V = .coin t k → Q (W ++ V) t
variable {Q : List (Input κ) → Tag → Prop} {W : List (Input κ)}
theorem coinsOk_step {c : Plan κ S α} (h0 : ∀ t k, c = .coin t k → Q W t) (h : ∀ e, CoinsOk Q (c.after e) (W ++ [e])) :
    CoinsOk Q c W := by
  intro V t k hV
  cases V with
  | nil => simpa using h0 t k hV
  | cons e V => simpa using h e V t k hV
theorem coinsOk_stop : CoinsOk Q (.stop : Plan κ S α) W := fun V t k h => by rw [Shape.run_stop] at h; cases h
theorem coinsOk_pass (a : α) : CoinsOk Q (.pass a : Plan κ S α) W :=
  coinsOk_step (by simp) fun e => by cases e <;> exact coinsOk_stop
theorem coinsOk_deal {r n : ℕ} {k : Plan κ S α} (h : CoinsOk Q k (W ++ [.dealt])) : CoinsOk Q (.deal r n k) W :=
  coinsOk_step (by simp) fun e => by cases e <;> first | exact h | exact coinsOk_stop
theorem coinsOk_echo {k : Plan κ S α} (h : CoinsOk Q k (W ++ [.echoed])) : CoinsOk Q (.echo k) W :=
  coinsOk_step (by simp) fun e => by cases e <;> first | exact h | exact coinsOk_stop
theorem coinsOk_take {k : Plan κ S α} (h : CoinsOk Q k (W ++ [.taken])) : CoinsOk Q (.take k) W :=
  coinsOk_step (by simp) fun e => by cases e <;> first | exact h | exact coinsOk_stop
theorem coinsOk_show {v : List (Show S)} {k : List (Fin κ → Fq) → Plan κ S α}
    (h : ∀ o, o.length = v.length → CoinsOk Q (k o) (W ++ [.shown o])) : CoinsOk Q (.show v k) W :=
  coinsOk_step (by simp) fun e => by
    cases e <;> simp only [Plan.after] <;> first | exact coinsOk_stop | (split_ifs with ho; exacts [h _ ho, coinsOk_stop])
theorem coinsOk_list {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α}
    (h : ∀ ps, ps.length = v.length → CoinsOk Q (k ps) (W ++ [.listed ps])) : CoinsOk Q (.list v k) W :=
  coinsOk_step (by simp) fun e => by
    cases e <;> simp only [Plan.after] <;> first | exact coinsOk_stop | (split_ifs with ho; exacts [h _ ho, coinsOk_stop])
theorem coinsOk_sealed {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α}
    (h : ∀ ps, ps.length = v.length → CoinsOk Q (k ps) (W ++ [.sealed ps])) : CoinsOk Q (.sealed v k) W :=
  coinsOk_step (by simp) fun e => by
    cases e <;> simp only [Plan.after] <;> first | exact coinsOk_stop | (split_ifs with ho; exacts [h _ ho, coinsOk_stop])
theorem coinsOk_coin {t : Tag} {k : Ext Fq → Plan κ S α} (h0 : Q W t) (h : ∀ r, CoinsOk Q (k r) (W ++ [.coin r])) :
    CoinsOk Q (.coin t k) W :=
  coinsOk_step (fun _ _ e => by cases e; exact h0) fun e => by cases e <;> first | exact h _ | exact coinsOk_stop

/-- No dealing, take or show is left in the plan. -/
def Plain : Plan κ S α → Prop
  | .deal .. => False
  | .show .. => False
  | .take _ => False
  | .echo k => Plain k
  | .list _ k => ∀ ps, Plain (k ps)
  | .coin _ k => ∀ r, Plain (k r)
  | .sealed _ k => ∀ ps, Plain (k ps)
  | .pass _ => True
  | .stop => True
theorem Plain.after {c : Plan κ S α} (h : Plain c) (e : Input κ) : Plain (c.after e) := by
  cases c <;> cases e <;> simp only [Plan.after] <;> first | exact h.elim | trivial | exact h | exact h _ | skip
  all_goals split_ifs; exacts [h _, trivial]
theorem Plain.run {c : Plan κ S α} (h : Plain c) (V : List (Input κ)) : Plain (c.run V) := by
  induction V generalizing c with
  | nil => exact h
  | cons e V ih => exact ih (h.after e)
theorem Plain.cut {c : Plan κ S α} (h : Plain c) {V : List (Input κ)} (hV : Cut V) : c.run V = .stop := by
  obtain ⟨W, e, rfl, he⟩ := hV
  have := h.run W
  rw [run_snoc]
  generalize c.run W = d at this
  cases d <;> cases e <;> first | rfl | exact this.elim | exact he.elim
theorem Cut.of_append {V W : List (Input κ)} (h : Cut (V ++ W)) (hW : W ≠ []) : Cut W := by
  obtain ⟨U, e, hU, he⟩ := h
  obtain ⟨W', e', rfl⟩ := (List.eq_nil_or_concat' W).resolve_left hW
  rw [← List.append_assoc] at hU
  obtain ⟨-, h2⟩ := List.append_inj' hU rfl
  exact ⟨W', e', rfl, (List.singleton_inj.1 h2) ▸ he⟩
end Runs

section Batch
variable {S α : Type} [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)

/-- Where the plan `P` of a batch, with `n` random sharings and the tapes `τ`, `τ'`, reads a coin of the tag `t` at the view `V`. After
a view `V₀` that ends with a take or shows comes an echo, then the list of a coin's sharings and that coin, of tag `coin j` with `j`
coins before it. Either this is the coin, or it is the last fold's coin and the degree test's coin follows it after one more
echo. -/
def CoinAt (P : Plan g.κ S α) (n : ℕ) (τ τ' : ℕ → S) (V : List (Input g.κ)) (t : Tag) : Prop :=
  ∃ V₀ v ps j K, Cut V₀ ∧ P.run V₀ = .echo (.list v fun _ => .coin (.coin j) K) ∧ ps.length = v.length ∧ coinsIn V₀ = j ∧
    ((t = .coin j ∧ j ≤ 8 ∧ V = V₀ ++ [.echoed, .listed ps] ∧ (j = 0 → showCount V₀ + n ≤ 2 ^ 24)) ∨
      (t = .degree ∧ (∃ ρ, V = V₀ ++ [.echoed, .listed ps, .coin ρ, .echoed]) ∧
        ∃ i a, ∀ r, K r = .stop ∨ ∃ F G H, K r = lastOpen g n τ τ' i F G H (.pass a)))

theorem fold_eq (τ' : ℕ → S) (f K lo : ℕ) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) (z : Ext S)
    (k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α) :
    ∃ sh vl i', ∃ Kf : List (Fin g.κ → Fq) → Ext Fq → Plan g.κ S α,
      fold g pub τ' f K lo a b i len u v z k = .show sh (fun o => .echo (.list vl fun _ => .coin (.coin (f + 1)) (Kf o))) ∧
      ∀ o r, Kf o r = .stop ∨ ∃ F G H, Kf o r = k i' r F G H := by
  refine ⟨_, _, i + 16 * ((List.range' lo (2 * K + 1 - 2 * lo)).filter (· ≠ K)).length + coinShares g.κ, _, rfl,
    fun o r => ?_⟩
  dsimp only
  split_ifs
  · exact .inl rfl
  · exact .inr ⟨_, _, _, rfl⟩

variable {g pub} {P : Plan g.κ S α} {n : ℕ} {τ τ' : ℕ → S}

theorem coinsOk_folds (a : α) : ∀ (fuel f i len : ℕ) (u v : ℕ → Ext S) (z : Ext S) (W : List (Input g.κ)),
    P.run W = foldsTo g pub τ' (fun i F G H => lastOpen g n τ τ' i F G H (.pass a)) fuel f i len u v z →
    coinsIn W = f + 1 → f + fuel ≤ 8 →
    CoinsOk (CoinAt g P n τ τ') (foldsTo g pub τ' (fun i F G H => lastOpen g n τ τ' i F G H (.pass a)) fuel f i len u v z) W
  | 0, _, _, _, _, _, _, _, _, _, _ => coinsOk_stop
  | fuel + 1, f, i, len, u, v, z, W, hW, hc, hf => by
    simp only [foldsTo] at hW ⊢
    split_ifs at hW ⊢
    · obtain ⟨sh, vl, i', Kf, e, hK⟩ := fold_eq g pub τ' f 16 1 0 0 i len u v z fun i' _ u' v' z' =>
        foldsTo g pub τ' (fun i F G H => lastOpen g n τ τ' i F G H (.pass a)) fuel (f + 1) i' ((len + 15) / 16) u' v' z'
      rw [e] at hW ⊢
      refine coinsOk_show fun o ho => coinsOk_echo <| coinsOk_list fun ps hps => ?_
      have h0 : P.run (W ++ [.shown o]) = .echo (.list vl fun _ => .coin (.coin (f + 1)) (Kf o)) := by
        rw [run_snoc, hW]; exact if_pos ho
      have hc0 : coinsIn (W ++ [.shown o]) = f + 1 := by rw [coinsIn_append, hc]; rfl
      refine coinsOk_coin ⟨W ++ [.shown o], vl, ps, f + 1, Kf o, ⟨W, .shown o, rfl, trivial⟩, h0, hps, hc0,
        .inl ⟨rfl, by omega, by simp, by omega⟩⟩ fun r => ?_
      rcases hK o r with h | ⟨F, G, H, h⟩
      · rw [h]; exact coinsOk_stop
      · rw [h]
        refine coinsOk_folds a fuel (f + 1) i' _ F G H _ ?_ ?_ (by omega)
        · rw [run_snoc, run_snoc, run_snoc, h0, ← h]
          exact after_opening hps r
        · simp only [coinsIn_append, hc]; rfl
    · obtain ⟨sh, vl, i', Kf, e, hK⟩ := fold_eq g pub τ' f (max len 1) 0 (Ext.read τ' i) (Ext.read τ' (i + 16)) (i + 32) len
        u v z fun i' _ u' v' z' => lastOpen g n τ τ' i' (u' 0) (v' 0) z' (.pass a)
      rw [e] at hW ⊢
      refine coinsOk_show fun o ho => coinsOk_echo <| coinsOk_list fun ps hps => ?_
      have h0 : P.run (W ++ [.shown o]) = .echo (.list vl fun _ => .coin (.coin (f + 1)) (Kf o)) := by
        rw [run_snoc, hW]; exact if_pos ho
      have hc0 : coinsIn (W ++ [.shown o]) = f + 1 := by rw [coinsIn_append, hc]; rfl
      refine coinsOk_coin ⟨W ++ [.shown o], vl, ps, f + 1, Kf o, ⟨W, .shown o, rfl, trivial⟩, h0, hps, hc0,
        .inl ⟨rfl, by omega, by simp, by omega⟩⟩ fun r => ?_
      rcases hK o r with h | ⟨F, G, H, h⟩
      · rw [h]; exact coinsOk_stop
      · rw [h]
        unfold lastOpen
        refine coinsOk_echo <| coinsOk_coin ⟨W ++ [.shown o], vl, ps, f + 1, Kf o, ⟨W, .shown o, rfl, trivial⟩, h0, hps, hc0,
          .inr ⟨rfl, ⟨r, by simp⟩, i', a, fun r' => (hK o r').imp id fun ⟨F, G, H, h⟩ => ⟨_, _, _, h⟩⟩⟩
          fun δ => coinsOk_list fun ps' _ => ?_
        split_ifs
        exacts [coinsOk_echo (coinsOk_pass a), coinsOk_stop]

theorem coinsOk_check (a : α) (log : List (Show S × (Fin g.κ → Fq))) (W : List (Input g.κ))
    (hW : P.run W = check g pub n τ τ' log (.pass a)) (hc : coinsIn W = 0) (hs : showCount W ≤ log.length) :
    CoinsOk (CoinAt g P n τ τ') (check g pub n τ τ' log (.pass a)) W := by
  simp only [check_to] at hW ⊢
  unfold checkTo at hW ⊢
  dsimp only at hW ⊢
  split_ifs at hW ⊢ with hcap
  · exact coinsOk_stop
  unfold coinPlan at hW ⊢
  refine coinsOk_deal <| coinsOk_echo <| coinsOk_take <| coinsOk_echo <| coinsOk_list fun ps hps => ?_
  have h0 := congrArg (fun c => Plan.run c [.dealt, .echoed, .taken]) hW
  simp only [← Shape.run_append] at h0
  have hc0 : coinsIn (W ++ [.dealt, .echoed, .taken]) = 0 := by rw [coinsIn_append, hc]; rfl
  have hs0 : showCount (W ++ [.dealt, .echoed, .taken]) = showCount W := by simp [showCount]
  refine coinsOk_coin ⟨_, _, ps, 0, _, ⟨W ++ [.dealt, .echoed], .taken, by simp, trivial⟩, h0, hps, hc0,
    .inl ⟨rfl, by omega, by simp, fun _ => by omega⟩⟩ fun γ => coinsOk_folds a 8 0 _ _ _ _ _ _ ?_ ?_ (by omega)
  · have : W ++ [.dealt] ++ [.echoed] ++ [.taken] ++ [.echoed] ++ [.listed ps] ++ [.coin γ] =
        W ++ [.dealt, .echoed, .taken] ++ [.echoed] ++ [.listed ps] ++ [.coin γ] := by simp
    rw [this, run_snoc, run_snoc, run_snoc, h0]
    exact after_opening hps γ
  · simp only [coinsIn_append, hc]; rfl

theorem coinsOk_circ {β : Type} {P : Plan g.κ S β} (c : Circ g.κ S β) : ∀ (log : List (Show S × (Fin g.κ → Fq)))
    (W : List (Input g.κ)), P.run W = c.plan (fun a log => check g pub n τ τ' log (.pass a)) log → coinsIn W = 0 →
    showCount W ≤ log.length → CoinsOk (CoinAt g P n τ τ') (c.plan (fun a log => check g pub n τ τ' log (.pass a)) log) W := by
  induction c with
  | ret a => exact fun log W hW hc hs => coinsOk_check a log W hW hc hs
  | ask v c ih =>
    intro log W hW hc hs
    refine coinsOk_show fun o ho => ih o _ _ ?_ ?_ ?_
    · rw [run_snoc, hW]; exact if_pos ho
    · rw [coinsIn_append, hc]; rfl
    · have : showCount (W ++ [.shown o]) = showCount W + o.length := by simp [showCount]
      rw [this, List.length_append, List.length_zip, ho, Nat.min_self]; omega

variable (g pub n τ τ')
/-- **Where a batch reads a coin.** -/
theorem batch_coinAt (nC : ℕ) (c : Circ g.κ S α) {V : List (Input g.κ)} {t : Tag} {k : Ext Fq → Plan g.κ S α}
    (h : (batch g pub n nC τ τ' c).run V = .coin t k) : n ≤ 2 ^ 24 ∧ CoinAt g (batch g pub n nC τ τ' c) n τ τ' V t := by
  have key : CoinsOk (fun V t => n ≤ 2 ^ 24 ∧ CoinAt g (batch g pub n nC τ τ' c) n τ τ' V t) (batch g pub n nC τ τ' c) [] := by
    by_cases hcap : 2 ^ 24 < n + nC
    · have : batch g pub n nC τ τ' c = .stop := if_pos hcap
      rw [this]; exact coinsOk_stop
    · have e : batch g pub n nC τ τ' c = .deal n nC (.take (c.plan (fun a log => check g pub n τ τ' log (.pass a)) [])) :=
        if_neg hcap
      have := coinsOk_circ (P := batch g pub n nC τ τ' c) c [] [.dealt, .taken] (by rw [e]; rfl) rfl (by simp [showCount])
      intro V t k hV
      rw [e] at hV
      exact ⟨by omega, (coinsOk_deal (coinsOk_take this) : CoinsOk _ _ []) V t k hV⟩
  simpa using key V t k h
end Batch

section Unique
variable {κ : ℕ} {S α : Type} {P : Plan κ S α} {V₀ V₁ : List (Input κ)} {v : List (S × ℕ)} {t : Tag} {K : Ext Fq → Plan κ S α}
/-- Along one path, an echo before a coin's opening is fixed by the count of coins before it. -/
theorem opening_eq_of_coins (h : P.run V₀ = .echo (.list v fun _ => .coin t K)) (hV : V₀ <+: V₁) (hc : Cut V₁)
    (hs : P.run V₁ ≠ .stop) (hn : coinsIn V₀ = coinsIn V₁) : V₀ = V₁ := by
  obtain ⟨Z, rfl⟩ := hV
  by_contra hne
  have hZ : Z ≠ [] := fun e => hne (by simp [e])
  obtain ⟨U, e, rfl, he⟩ := hc.of_append hZ
  rw [coinsIn_append] at hn
  have h0 : coinsIn (U ++ [e]) = 0 := by omega
  rw [Shape.run_append, h] at hs
  have stop : ∀ W : List (Input κ), (Plan.stop : Plan κ S α).run W = .stop := Shape.run_stop
  rcases U with _ | ⟨e₁, U⟩
  · cases e <;> first | exact hs rfl | exact he.elim
  cases e₁ <;> try exact hs (stop _)
  rcases U with _ | ⟨e₂, U⟩
  · cases e <;> first | exact hs rfl | exact he.elim
  cases e₂ <;> try exact hs (stop _)
  rename_i ps
  simp only [List.cons_append, Shape.run_cons, Plan.after] at hs
  split_ifs at hs
  · rcases U with _ | ⟨e₃, U⟩
    · cases e <;> first | exact hs rfl | exact he.elim
    cases e₃ <;> try exact hs (stop _)
    simp [coinsIn] at h0
  · exact hs (stop _)
/-- Along one path, the echo before the last coin's opening is fixed. -/
theorem opening_eq_of_plain (h : P.run V₀ = .echo (.list v fun _ => .coin t K)) (hK : ∀ r, Plain (K r)) (hV : V₀ <+: V₁)
    (hc : Cut V₁) (hs : P.run V₁ ≠ .stop) : V₀ = V₁ := by
  obtain ⟨Z, rfl⟩ := hV
  by_contra hne
  have hZ : Z ≠ [] := fun e => hne (by simp [e])
  rw [Shape.run_append, h] at hs
  exact hs (Plain.cut (c := .echo (.list v fun _ => .coin t K)) (fun _ => hK) (hc.of_append hZ))
end Unique

theorem plain_lastOpen {S α : Type} [AddCommGroup S] [Module Fq S] (g : Geometry) (n : ℕ) (τ τ' : ℕ → S) (i : ℕ)
    (F G H : Ext S) (a : α) : Plain (lastOpen g n τ τ' i F G H (.pass a)) := by
  intro δ ps
  dsimp only
  split_ifs <;> trivial
end GyreHelped.Engine.Luck
