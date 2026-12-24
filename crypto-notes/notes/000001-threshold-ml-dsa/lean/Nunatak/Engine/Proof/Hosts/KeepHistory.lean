import Nunatak.Engine.Proof.Hosts.KeepSeeds
import Nunatak.Engine.Proof.Facts.Claims
/-! # A run's history along the real engine

Each run of the real engine keeps its history (`RState.History`): each half that it sent is its half at that opening on its
present state, it sent at most the count of openings and at most one more than it received, both lists of halves are full
once a coin passed, it sent its end after five levels each way, and it sent one level for each coin that it took.

The proof has three parts. For one exchange, the signer's next body and the taking of a body keep the history (`Hist`), since
a half reads the openings before it alone (`Facts.Causal`). A signer's halves read its seeds only at the batch's name and at
the names of the plan's old nonces, where a read of seeds gives the seeds that the hook holds, and later draws keep them.
Last, each step of the engine changes at most one run's exchange, by its first body or by a taken body. -/
noncomputable section
namespace Nunatak.Engine.KeepHistory
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts

/-! ## Lists -/
section Lists
variable {α : Type}
/-- The numbers below `T` from `m` up to `t` are an interval. -/
theorem filter_range (p : ℕ → Bool) (m t : ℕ) (hp : ∀ o, p o = true ↔ m ≤ o ∧ o ≤ t) (T : ℕ) :
    (List.range T).filter p = List.range' m (min T (t + 1) - m) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : m ≤ T ∧ T ≤ t
    · have e : min (T + 1) (t + 1) - m = (min T (t + 1) - m) + 1 := by omega
      have e' : m + (min T (t + 1) - m) = T := by omega
      rw [e, List.range'_1_concat, e', List.filter_cons_of_pos ((hp T).2 h), List.filter_nil]
    · have e : min (T + 1) (t + 1) - m = min T (t + 1) - m := by omega
      rw [e, List.filter_cons_of_neg (fun h' => h ((hp T).1 h')), List.filter_nil, List.append_nil]
/-- A list built one value at a time over an interval, each value from the values before it. -/
theorem fold_spec (g : List α → ℕ → α) (d : α) (m n : ℕ) :
    ((List.range' m n).foldl (fun acc o => acc ++ [g acc o]) []).length = n ∧
    ∀ k < n, ((List.range' m n).foldl (fun acc o => acc ++ [g acc o]) []).getD k d =
      g (((List.range' m n).foldl (fun acc o => acc ++ [g acc o]) []).take k) (m + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range' m n).foldl (fun acc o => acc ++ [g acc o]) [] = l at ih ⊢
    obtain ⟨hl, hk⟩ := ih
    refine ⟨by simp [hl], fun k hkn => ?_⟩
    rw [List.take_append_of_le_length (by omega)]
    by_cases h : k < n
    · rw [List.getD_append _ _ _ _ (by omega)]; exact hk k h
    · have e : k = n := by omega
      subst e
      rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self, ← hl, List.take_length]; rfl
/-- A list and its extension agree below the list's length. -/
theorem getD_prefix {l l' : List α} (h : l <+: l') (d : α) {o : ℕ} (ho : o < l.length) : l'.getD o d = l.getD o d := by
  obtain ⟨t, rfl⟩ := h
  exact List.getD_append _ _ _ _ ho
end Lists

/-! ## One exchange -/
section Exchange
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- **The history of one exchange**: the clauses of `RState.History` for one signer's inputs, part and state. -/
def Hist (I : Inputs F M) (P : Part F M) (st : RunState F M) : Prop :=
  (∀ o (ho : o < (Inputs.halvesOf st true).length), (Inputs.halvesOf st true)[o] = I.myHalf P st o) ∧
  (Inputs.halvesOf st true).length ≤ I.total ∧ (Inputs.halvesOf st true).length ≤ (Inputs.halvesOf st false).length + 1 ∧
  ((Inputs.coinsIn st ≠ [] ∨ 0 < Inputs.coinsOut st) →
    (Inputs.halvesOf st true).length = I.total ∧ (Inputs.halvesOf st false).length = I.total) ∧
  ((st.mine.filterMap (·.fin)) ≠ [] → (Inputs.levelsIn st).length = 5 ∧ Inputs.levelsOut st = 5) ∧
  Inputs.levelsOut st = (Inputs.coinsIn st).length

/-- What the signer's next body holds: its halves from the first one not sent up to one past the last one received, each on the
halves before it; a coin exactly when both lists of halves are full and the coin's turn came; a level exactly when its coin
came; and an end only after five levels each way. -/
def Next (I : Inputs F M) (P : Part F M) (st : RunState F M) (b : Body F) : Prop :=
  b.halves.length = min I.total ((Inputs.halvesOf st false).length + 1) - (Inputs.halvesOf st true).length ∧
  (∀ k < b.halves.length, b.halves.getD k 0 =
    I.myHalf P { st with mine := st.mine ++ [⟨none, b.halves.take k, none, none, none⟩] }
      ((Inputs.halvesOf st true).length + k)) ∧
  (b.coin.isSome ↔ (Inputs.halvesOf st false).length = I.total ∧
    (Inputs.halvesOf st true).length + b.halves.length = I.total ∧ Inputs.coinsOut st < 5 ∧
    (Inputs.coinsOut st = 0 ∨ Inputs.coinsOut st ≤ (Inputs.levelsIn st).length)) ∧
  (b.level.isSome ↔ Inputs.levelsOut st < 5 ∧ Inputs.levelsOut st + 1 ≤ (Inputs.coinsIn st).length) ∧
  (b.fin.isSome → (Inputs.levelsIn st).length = 5 ∧ Inputs.levelsOut st + (if b.level.isSome then 1 else 0) = 5)

theorem nextBody_leaves (I : Inputs F M) (P : Part F M) (st : RunState F M) : Leaves (Next I P st) (I.nextBody P st) := by
  unfold Inputs.nextBody
  refine leaves_bind_all _ fun gs => ?_
  dsimp only
  rw [filter_range _ (Inputs.halvesOf st true).length (Inputs.halvesOf st false).length (fun o => by simp) I.total]
  obtain ⟨hl, hk⟩ := fold_spec (fun acc o => I.myHalf P { st with mine := st.mine ++ [⟨none, acc, none, none, none⟩] } o) 0
    (Inputs.halvesOf st true).length (min I.total ((Inputs.halvesOf st false).length + 1) - (Inputs.halvesOf st true).length)
  generalize (List.range' (Inputs.halvesOf st true).length
    (min I.total ((Inputs.halvesOf st false).length + 1) - (Inputs.halvesOf st true).length)).foldl
      (fun acc o => acc ++ [I.myHalf P { st with mine := st.mine ++ [⟨none, acc, none, none, none⟩] } o]) [] = hs at hl hk ⊢
  rw [List.length_range', ← hl]
  refine leaves_bind_all _ fun first => ?_
  refine leaves_bind_of (G := fun lv : Option (LevelVals F) =>
    lv.isSome ↔ Inputs.levelsOut st < 5 ∧ Inputs.levelsOut st + 1 ≤ (Inputs.coinsIn st).length) ?_ fun level hlv => ?_
  · refine Coin.lv_ite (fun h => ?_) fun h => ?_
    · exact leaves_map _ (leaves_true (fun _ => ⟨fun _ => h, fun _ => rfl⟩) _)
    · exact leaves_pure ⟨fun e => by simp at e, fun e => absurd e h⟩
  · have hc : ∀ (x : F.E × F.E) (q : Prop) [Decidable q], (if q then some x else none).isSome ↔ q := by
      intro x q _; split_ifs with h <;> simp [h]
    refine Coin.lv_ite (fun h => ?_) fun h => ?_
    · exact leaves_bind_all _ fun t => leaves_pure ⟨hl, fun k hk' => hk k (hl ▸ hk'), hc _ _, hlv, fun _ => ⟨h.2.1, h.2.2.2⟩⟩
    · exact leaves_pure ⟨hl, fun k hk' => hk k (hl ▸ hk'), hc _ _, hlv, fun e => by simp at e⟩
/-- What a taken body holds: halves up to the last opening, a coin only below five coins and the first one with or after the
last half, and a level only below five levels and after the coin before it. -/
def Acc (I : Inputs F M) (st : RunState F M) (b : Body F) : Prop :=
  (Inputs.halvesOf st false).length + b.halves.length ≤ I.total ∧
  (b.coin.isSome → (Inputs.coinsIn st).length < 5 ∧
    ((Inputs.coinsIn st).length = 0 → (Inputs.halvesOf st false).length + b.halves.length = I.total)) ∧
  (b.level.isSome → (Inputs.levelsIn st).length < 5 ∧ (Inputs.levelsIn st).length + 1 ≤ Inputs.coinsOut st)

theorem accepts_leaves (I : Inputs F M) (P : Part F M) (st : RunState F M) (b : Body F) :
    Leaves (fun ok : Prop => ok → Acc I st b) (I.accepts P st b) := by
  unfold Inputs.accepts
  refine leaves_bind_all _ fun gs => leaves_bind_all _ fun first => ?_
  obtain ⟨f, halves, coin, level, fin⟩ := b
  cases level <;> cases fin <;> simp only [pure_bind]
  all_goals
    repeat' refine leaves_bind_all _ fun _ => ?_
    rintro ⟨-, -, h₁, h₂, h₃, -⟩
    refine ⟨h₁, fun hc => ?_, fun hl => ?_⟩
    · rcases coin with _ | ⟨x, tag⟩
      · simp at hc
      · exact ⟨h₂.1, fun h0 => by simpa [h0] using h₂.2.1⟩
    · first | exact ⟨h₃.1, h₃.2.1⟩ | simp at hl

variable (st : RunState F M) (b : Body F)
theorem mine_sent : Inputs.halvesOf ({ st with mine := st.mine ++ [b] } : RunState F M) true =
    Inputs.halvesOf st true ++ b.halves := by simp [Inputs.halvesOf]
theorem theirs_taken : Inputs.halvesOf ({ st with theirs := st.theirs ++ [b] } : RunState F M) false =
    Inputs.halvesOf st false ++ b.halves := by simp [Inputs.halvesOf]
theorem coinsOut_sent : Inputs.coinsOut ({ st with mine := st.mine ++ [b] } : RunState F M) =
    Inputs.coinsOut st + if b.coin.isSome then 1 else 0 := by
  unfold Inputs.coinsOut; cases h : b.coin <;> simp [h]
theorem levelsOut_sent : Inputs.levelsOut ({ st with mine := st.mine ++ [b] } : RunState F M) =
    Inputs.levelsOut st + if b.level.isSome then 1 else 0 := by
  unfold Inputs.levelsOut; cases h : b.level <;> simp [h]
theorem coinsIn_taken : (Inputs.coinsIn ({ st with theirs := st.theirs ++ [b] } : RunState F M)).length =
    (Inputs.coinsIn st).length + if b.coin.isSome then 1 else 0 := by
  unfold Inputs.coinsIn; cases h : b.coin <;> simp [h]
theorem levelsIn_taken : (Inputs.levelsIn ({ st with theirs := st.theirs ++ [b] } : RunState F M)).length =
    (Inputs.levelsIn st).length + if b.level.isSome then 1 else 0 := by
  unfold Inputs.levelsIn; cases h : b.level <;> simp [h]
variable {st b}

/-- A half is the same on two states whose lists of halves agree below it. -/
theorem myHalf_of_prefix (hC : Facts.Causal) (I : Inputs F M) (P : Part F M) {st st' : RunState F M} {o : ℕ}
    (hm : Inputs.halvesOf st true <+: Inputs.halvesOf st' true) (ht : Inputs.halvesOf st false <+: Inputs.halvesOf st' false)
    (hom : o ≤ (Inputs.halvesOf st true).length)
    (hot : o ≤ (Inputs.halvesOf st false).length ∨ Inputs.halvesOf st false = Inputs.halvesOf st' false) :
    I.myHalf P st o = I.myHalf P st' o := by
  refine hC.1 F M I P st st' o fun o' ho' => ?_
  funext k c
  unfold Inputs.opened
  rw [getD_prefix hm 0 (by omega)]
  rcases hot with hot | hot
  · rw [getD_prefix ht 0 (by omega)]
  · rw [hot]

/-- The state before a body is sent: the halves sent are true and in step, a coin passed only with all the halves received,
no end was sent, and the levels sent are one for each coin taken, or one fewer. -/
def Pre (I : Inputs F M) (P : Part F M) (st : RunState F M) : Prop :=
  (∀ o (ho : o < (Inputs.halvesOf st true).length), (Inputs.halvesOf st true)[o] = I.myHalf P st o) ∧
  (Inputs.halvesOf st true).length ≤ I.total ∧ (Inputs.halvesOf st true).length ≤ (Inputs.halvesOf st false).length + 1 ∧
  ((Inputs.coinsIn st ≠ [] ∨ 0 < Inputs.coinsOut st) → (Inputs.halvesOf st false).length = I.total) ∧
  st.mine.filterMap (·.fin) = [] ∧
  (Inputs.levelsOut st = (Inputs.coinsIn st).length ∨
    (Inputs.levelsOut st + 1 = (Inputs.coinsIn st).length ∧ Inputs.levelsOut st < 5))

/-- **The next body keeps the history.** -/
theorem hist_send (hC : Facts.Causal) {I : Inputs F M} {P : Part F M} {st : RunState F M} {b : Body F} (h : Pre I P st)
    (hb : Next I P st b) : Hist I P { st with mine := st.mine ++ [b] } := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := hb
  have et : Inputs.halvesOf ({ st with mine := st.mine ++ [b] } : RunState F M) false = Inputs.halvesOf st false := rfl
  have eci : Inputs.coinsIn ({ st with mine := st.mine ++ [b] } : RunState F M) = Inputs.coinsIn st := rfl
  have eli : Inputs.levelsIn ({ st with mine := st.mine ++ [b] } : RunState F M) = Inputs.levelsIn st := rfl
  have len : (Inputs.halvesOf ({ st with mine := st.mine ++ [b] } : RunState F M) true).length =
      min I.total ((Inputs.halvesOf st false).length + 1) := by
    rw [mine_sent, List.length_append, n₁]; omega
  refine ⟨fun o ho => ?_, by omega, by rw [et]; omega, fun hc => ?_, fun hf => ?_, ?_⟩
  · rw [← List.getD_eq_getElem _ 0 ho]
    by_cases hom : o < (Inputs.halvesOf st true).length
    · rw [mine_sent, List.getD_append _ _ _ _ hom, List.getD_eq_getElem _ 0 hom, h₁ o hom]
      exact myHalf_of_prefix hC I P (by rw [mine_sent]; exact List.prefix_append _ _) (List.prefix_refl _) hom.le (.inr rfl)
    · obtain ⟨k, rfl⟩ : ∃ k, o = (Inputs.halvesOf st true).length + k := ⟨o - (Inputs.halvesOf st true).length, by omega⟩
      have hk : k < b.halves.length := by rw [mine_sent, List.length_append] at ho; omega
      rw [mine_sent, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, n₂ k hk]
      refine myHalf_of_prefix hC I P ?_ (List.prefix_refl _) ?_ (.inr rfl)
      · rw [mine_sent, mine_sent]; exact (List.prefix_append_right_inj _).2 (List.take_prefix _ _)
      · rw [mine_sent, List.length_append, List.length_take]; omega
  · rw [et, len]
    rw [eci, coinsOut_sent] at hc
    have ht : (Inputs.halvesOf st false).length = I.total := by
      by_cases hb : b.coin.isSome
      · exact (n₃.1 hb).1
      · exact h₄ (by simpa [hb] using hc)
    omega
  · rw [eli, levelsOut_sent]
    refine n₅ ?_
    rw [List.filterMap_append, h₅] at hf
    cases e : b.fin with
    | none => simp [e] at hf
    | some _ => rfl
  · rw [eci, levelsOut_sent]
    by_cases hl : b.level.isSome
    · rw [if_pos hl]; have := n₄.1 hl; omega
    · rw [if_neg hl]; have := mt n₄.2 hl; omega

/-- A state whose lists of halves, coins, levels and ends are those of a state with its history has its history. -/
theorem Hist.congr (hC : Facts.Causal) {I : Inputs F M} {P : Part F M} {st st' : RunState F M} (h : Hist I P st)
    (em : Inputs.halvesOf st' true = Inputs.halvesOf st true) (et : Inputs.halvesOf st' false = Inputs.halvesOf st false)
    (eci : (Inputs.coinsIn st').length = (Inputs.coinsIn st).length) (eco : Inputs.coinsOut st' = Inputs.coinsOut st)
    (eli : (Inputs.levelsIn st').length = (Inputs.levelsIn st).length) (elo : Inputs.levelsOut st' = Inputs.levelsOut st)
    (ef : st'.mine.filterMap (·.fin) ≠ [] → st.mine.filterMap (·.fin) ≠ []) : Hist I P st' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨fun o ho => ?_, em ▸ h₂, by rw [em, et]; exact h₃, fun hc => ?_, fun hf => ?_, by rw [elo, eci]; exact h₆⟩
  · have ho' : o < (Inputs.halvesOf st true).length := em ▸ ho
    rw [← List.getD_eq_getElem _ 0 ho, em, List.getD_eq_getElem _ 0 ho', h₁ o ho']
    exact myHalf_of_prefix hC I P (em ▸ List.prefix_refl _) (et ▸ List.prefix_refl _) ho'.le (.inr et.symm)
  · rw [em, et]
    refine h₄ (hc.imp (fun hc e => hc (List.length_eq_zero_iff.1 ?_)) fun hc => eco ▸ hc)
    rw [eci, e]; rfl
  · rw [eli, elo]; exact h₅ (ef hf)

/-- A taken body leaves a state from which the next body keeps the history, if no end was sent. -/
theorem pre_take (hC : Facts.Causal) {I : Inputs F M} {P : Part F M} {st : RunState F M} {b : Body F} (h : Hist I P st)
    (hb : Acc I st b) (hf : st.mine.filterMap (·.fin) = []) : Pre I P { st with theirs := st.theirs ++ [b] } := by
  obtain ⟨h₁, h₂, h₃, h₄, -, h₆⟩ := h
  obtain ⟨a₁, a₂, -⟩ := hb
  have em : Inputs.halvesOf ({ st with theirs := st.theirs ++ [b] } : RunState F M) true = Inputs.halvesOf st true := rfl
  have eco : Inputs.coinsOut ({ st with theirs := st.theirs ++ [b] } : RunState F M) = Inputs.coinsOut st := rfl
  have elo : Inputs.levelsOut ({ st with theirs := st.theirs ++ [b] } : RunState F M) = Inputs.levelsOut st := rfl
  refine ⟨fun o ho => ?_, h₂, ?_, fun hc => ?_, hf, ?_⟩
  · refine (h₁ o ho).trans (myHalf_of_prefix hC I P (List.prefix_refl _) ?_ (le_of_lt ho) (.inl ?_))
    · rw [theirs_taken]; exact List.prefix_append _ _
    · have : o < (Inputs.halvesOf st true).length := ho
      omega
  · rw [em, theirs_taken, List.length_append]; omega
  · rw [theirs_taken, List.length_append]
    by_cases hz : (Inputs.coinsIn st).length = 0 ∧ Inputs.coinsOut st = 0
    · refine (a₂ ?_).2 hz.1
      by_contra hn
      have e := coinsIn_taken st b
      rw [if_neg hn, hz.1] at e
      rcases hc with hc | hc
      · exact hc (List.length_eq_zero_iff.1 e)
      · rw [eco] at hc; omega
    · have := h₄ (by
        by_cases h0 : (Inputs.coinsIn st).length = 0
        · exact .inr (Nat.pos_of_ne_zero fun e => hz ⟨h0, e⟩)
        · exact .inl fun e => h0 (by rw [e]; rfl))
      omega
  · rw [elo, coinsIn_taken]
    by_cases hc : b.coin.isSome
    · rw [if_pos hc]; have := (a₂ hc).1; omega
    · rw [if_neg hc]; omega

/-- **A taken body keeps the history**, whether the run answers, sends, or fails. -/
theorem take_hist (hC : Facts.Causal) {I : Inputs F M} {P : Part F M} {st : RunState F M} (h : Hist I P st) (b : Body F) :
    Leaves (fun r => Hist I P r.2) (I.take P st b) := by
  unfold Inputs.take
  refine leaves_bind_of (accepts_leaves I P st b) fun ok hok => Coin.lv_ite (fun y => ?_) fun _ => ?_
  · have hb := hok y
    refine Coin.lv_ite (fun hf => leaves_pure ?_) fun hf => ?_
    · obtain ⟨li, lo⟩ := h.2.2.2.2.1 hf
      have ci : (Inputs.coinsIn st).length = 5 := by rw [← h.2.2.2.2.2, lo]
      have full := h.2.2.2.1 (.inl fun e => by rw [e] at ci; cases ci)
      have e : b.halves = [] := List.length_eq_zero_iff.1 (by have := hb.1; omega)
      refine h.congr hC rfl (by rw [theirs_taken, e, List.append_nil]) ?_ rfl ?_ rfl id
      · rw [coinsIn_taken, if_neg fun hc => by have := (hb.2.1 hc).1; omega]; rfl
      · rw [levelsIn_taken, if_neg fun hc => by have := (hb.2.2 hc).1; omega]; rfl
    · have pre := pre_take hC h hb (not_not.1 hf)
      unfold Inputs.send
      simp only [bind_assoc, pure_bind]
      refine leaves_bind_of (nextBody_leaves I P _) fun out hn => ?_
      have post := hist_send hC pre hn
      refine Coin.lv_ite (fun he => leaves_pure ?_) fun _ => leaves_pure post
      rw [he.1] at post
      refine post.congr hC ?_ rfl rfl ?_ rfl ?_ fun e => absurd (not_not.1 hf) e
      · rw [mine_sent]; exact (List.append_nil _).symm
      · rw [coinsOut_sent]; rfl
      · rw [levelsOut_sent]; rfl
  · exact leaves_pure (h.congr hC rfl rfl rfl rfl rfl rfl id)

/-- A state that has sent and taken nothing has its history, and the next body keeps it. -/
theorem hist_empty (I : Inputs F M) (P : Part F M) {st : RunState F M} (hm : st.mine = []) (ht : st.theirs = []) :
    Hist I P st ∧ Pre I P st := by
  have em : Inputs.halvesOf st true = [] := by simp [Inputs.halvesOf, hm]
  have ec : Inputs.coinsIn st = [] := by simp [Inputs.coinsIn, ht]
  have eo : Inputs.coinsOut st = 0 := by simp [Inputs.coinsOut, hm]
  have el : Inputs.levelsOut st = 0 := by simp [Inputs.levelsOut, hm]
  have e₀ : ∀ o, ¬ o < (Inputs.halvesOf st true).length := by simp [em]
  refine ⟨⟨fun o ho => absurd ho (e₀ o), ?_, ?_, ?_, ?_, ?_⟩, ⟨fun o ho => absurd ho (e₀ o), ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [em, ec, eo, el, hm]

/-- **The first body keeps the history.** -/
theorem send_hist (hC : Facts.Causal) (I : Inputs F M) (P : Part F M) {st : RunState F M} (hm : st.mine = [])
    (ht : st.theirs = []) : Leaves (fun r => Hist I P r.2) (I.send P st) := by
  unfold Inputs.send
  exact leaves_bind_of (nextBody_leaves I P st) fun _ hn => leaves_pure (hist_send hC (hist_empty I P hm ht).2 hn)

/-- **The order of the coins that a signer shows**: it showed at least one coin for each level that it took and at most one more,
and if it has not failed and took one to four levels, it showed one more. -/
def CoinsShown (st : RunState F M) : Prop :=
  (Inputs.levelsIn st).length ≤ Inputs.coinsOut st ∧ Inputs.coinsOut st ≤ (Inputs.levelsIn st).length + 1 ∧
  (st.failed = false → 1 ≤ (Inputs.levelsIn st).length → (Inputs.levelsIn st).length ≤ 4 →
    Inputs.coinsOut st = (Inputs.levelsIn st).length + 1)

/-- **A taken body keeps the order of the coins shown**, in a run with its history. -/
theorem take_coinsShown (hC : Facts.Causal) {I : Inputs F M} {P : Part F M} {st : RunState F M} (h : Hist I P st)
    (k : CoinsShown st) (b : Body F) : Leaves (fun r => CoinsShown r.2) (I.take P st b) := by
  obtain ⟨k₁, k₂, k₃⟩ := k
  unfold Inputs.take
  refine leaves_bind_of (accepts_leaves I P st b) fun ok hok => Coin.lv_ite (fun y => ?_) fun _ =>
    leaves_pure ⟨k₁, k₂, fun e => by cases e⟩
  have hb := hok y
  have eli := levelsIn_taken st b
  have eco : Inputs.coinsOut ({ st with theirs := st.theirs ++ [b] } : RunState F M) = Inputs.coinsOut st := rfl
  have step : (Inputs.levelsIn ({ st with theirs := st.theirs ++ [b] } : RunState F M)).length ≤ Inputs.coinsOut st ∧
      Inputs.coinsOut st ≤ (Inputs.levelsIn ({ st with theirs := st.theirs ++ [b] } : RunState F M)).length + 1 := by
    rw [eli]
    split_ifs with hl
    · have := hb.2.2 hl; omega
    · omega
  refine Coin.lv_ite (fun hf => leaves_pure ⟨step.1, step.2, fun _ _ h₄ => ?_⟩) fun hf => ?_
  · have := (h.2.2.2.2.1 hf).1
    dsimp only at h₄
    omega
  · have pre := pre_take hC h hb (not_not.1 hf)
    unfold Inputs.send
    simp only [bind_assoc, pure_bind]
    refine leaves_bind_of (nextBody_leaves I P _) fun out hn => ?_
    refine Coin.lv_ite (fun _ => leaves_pure ⟨step.1, step.2, fun e => by cases e⟩) fun _ => leaves_pure ?_
    obtain ⟨n₁, -, n₃, -⟩ := hn
    obtain ⟨-, p₂, -, p₄, -⟩ := pre
    have eco' := coinsOut_sent ({ st with theirs := st.theirs ++ [b] } : RunState F M) out
    have eli' : Inputs.levelsIn ({ st with theirs := st.theirs ++ [b], mine := st.mine ++ [out] } : RunState F M) =
      Inputs.levelsIn ({ st with theirs := st.theirs ++ [b] } : RunState F M) := rfl
    rw [eco] at n₃ p₄ eco'
    unfold CoinsShown
    dsimp only at eco' ⊢
    rw [eli', eco']
    by_cases hc : out.coin.isSome
    · rw [if_pos hc]
      have := n₃.1 hc
      refine ⟨by omega, by omega, fun _ _ _ => by omega⟩
    · rw [if_neg hc]
      refine ⟨by omega, by omega, fun e h₁ h₄ => ?_⟩
      by_cases hl : b.level.isSome
      · refine absurd (n₃.2 ?_) hc
        have := hb.2.2 hl
        rw [if_pos hl] at eli
        have ht := p₄ (.inr (by omega))
        omega
      · rw [if_neg hl] at eli
        have := k₃ e (by omega) (by omega)
        omega

/-- **The first body keeps the order of the coins shown.** -/
theorem send_coinsShown (I : Inputs F M) (P : Part F M) {st : RunState F M} (hm : st.mine = []) (ht : st.theirs = []) :
    Leaves (fun r => CoinsShown r.2) (I.send P st) := by
  unfold Inputs.send
  refine leaves_bind_all _ fun b => leaves_pure ?_
  have eo : Inputs.coinsOut st = 0 := by simp [Inputs.coinsOut, hm]
  have el : Inputs.levelsIn ({ st with mine := st.mine ++ [b] } : RunState F M) = [] := by simp [Inputs.levelsIn, ht]
  unfold CoinsShown
  dsimp only
  rw [el, coinsOut_sent, eo]
  split_ifs <;> simp
end Exchange

/-! ## The seeds that a run reads -/
section Seeds
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- The names at which the parties of a request read their seeds: its own name and the names of its plan's old nonces. -/
def Reads (rq : Request) (sd s' : Sid) : Prop := s' = sd ∨ s' ∈ rq.plan.old.map (·.1)

theorem noncePiece_congr {rq : Request} {sd : Sid} {f f' : Sid → Seed F M} (h : ∀ s', Reads rq sd s' → f s' = f' s') (j : ℕ) :
    noncePiece f sd rq.plan j = noncePiece f' sd rq.plan j := by
  unfold noncePiece
  split
  · rw [h sd (.inl rfl)]
  · rename_i s' n e
    unfold Plan.oldAt at e
    split_ifs at e
    rw [h s' (.inr (List.mem_map.2 ⟨(s', n), List.mem_of_getElem? e, rfl⟩))]

/-- A signer's halves read its seeds at the names that its request reads alone. -/
theorem myHalf_congr (I : Inputs F M) (d e : Sid → Seed F M) (hd : ∀ s', Reads I.rq I.sid s' → d s' = I.seedD s')
    (he : ∀ s', Reads I.rq I.sid s' → e s' = I.seedC s') (P : Part F M) :
    ({ I with seedD := d, seedC := e } : Inputs F M).myHalf P = I.myHalf P := by
  have ind : ∀ st, ({ I with seedD := d, seedC := e } : Inputs F M).indices st = I.indices st := by
    intro st
    funext s k c
    cases s
    · simp only [Inputs.indices, hd _ (.inl rfl), he _ (.inl rfl)]
    · simp only [Inputs.indices, hd _ (.inl rfl), he _ (.inl rfl), noncePiece_congr hd, noncePiece_congr he]
      rfl
  have loc : ∀ st, ({ I with seedD := d, seedC := e } : Inputs F M).loc P st = I.loc P st := by
    intro st
    funext s k c
    unfold Inputs.loc
    rw [ind]
    simp only [hd _ (.inl rfl)]
  funext st o
  unfold Inputs.myHalf
  rw [loc, ind]
  rfl

/-- A run's history is the same on seeds that agree at the names that its request reads. -/
theorem Hist.seeds {A : Mat} {r : Run F M} {rq : Request} {sd : Sid} {seed seed' : Piece → Sid → Seed F M}
    (e : ∀ K s', Reads rq sd s' → seed' K s' = seed K s') {P : Part F M} {st : RunState F M}
    (h : Hist (Run.inputs F M A r rq sd seed) P st) : Hist (Run.inputs F M A r rq sd seed') P st := by
  have hm := myHalf_congr (Run.inputs F M A r rq sd seed) (seed' (pieceOf r.me)) (seed' 2) (e _) (e _) P
  refine ⟨fun o ho => (h.1 o ho).trans (congrFun (congrFun hm st) o).symm, h.2⟩

end Seeds

/-! ## The steps of the engine -/
section Steps
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- The history of one run, on the seeds of the view under its roles. -/
def RunHist (A : Mat) (v : SeedView F M) (y : Run F M) : Prop :=
  ∀ rq sd P, y.request = some rq → y.sid = some sd → y.st.part = some P →
    Hist (Run.inputs F M A y rq sd (v.of rq.plan.roles)) P y.st
/-- The history of every run. -/
def AllHist (A : Mat) (v : SeedView F M) (z : RState F M) : Prop := ∀ y ∈ z.runs, RunHist A v y

theorem RunHist.of_none {A : Mat} {v : SeedView F M} {y : Run F M} (h : y.st.part = none) : RunHist A v y :=
  fun _ _ _ _ _ e => by rw [h] at e; cases e
theorem RunHist.fail (hC : Facts.Causal) {A : Mat} {v : SeedView F M} {y : Run F M} (h : RunHist A v y) :
    RunHist A v { y with st := { y.st with failed := true } } :=
  fun rq sd P e₁ e₂ e₃ => Hist.congr hC (st := y.st) (h rq sd P e₁ e₂ e₃) rfl rfl rfl rfl rfl rfl id
theorem AllHist.of_runs {A : Mat} {v : SeedView F M} {z z' : RState F M} (h : AllHist A v z) (e : z'.runs = z.runs) :
    AllHist A v z' := fun y hy => h y (e ▸ hy)
theorem AllHist.set {A : Mat} {v : SeedView F M} {z z' : RState F M} (h : AllHist A v z) {i : ℕ} {y : Run F M}
    (hy : RunHist A v y) (e : z'.runs = z.runs.set i y) : AllHist A v z' := fun x hx => by
  rcases List.mem_or_eq_of_mem_set (e ▸ hx) with hx | rfl
  exacts [h x hx, hy]
theorem AllHist.add {A : Mat} {v : SeedView F M} {z z' : RState F M} (h : AllHist A v z) {y : Run F M}
    (hy : y.st.part = none) (e : z'.runs = z.runs ++ [y]) : AllHist A v z' := fun x hx => by
  rcases List.mem_append.1 (e ▸ hx) with hx | hx
  · exact h x hx
  · rw [List.mem_singleton.1 hx]; exact RunHist.of_none hy
theorem AllHist.failRun (hC : Facts.Causal) {A : Mat} {v : SeedView F M} {z : RState F M} (h : AllHist A v z) {i : ℕ}
    {r : Run F M} (hi : z.runs[i]? = some r) : AllHist A v (z.failRun i r) :=
  h.set (i := i) ((h r (List.mem_of_getElem? hi)).fail hC) (by unfold RState.failRun; split_ifs <;> rfl)

variable (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey)
/-- Later draws keep the history of every run whose seeds were drawn. -/
theorem AllHist.grow {A : Mat} {z : RState F M} {st st' : RandState F M} (h : AllHist A (st.view c Fpr keys) z)
    (hH : z.Held c st) (g : Coin.Grow st st') : AllHist A (st'.view c Fpr keys) z := by
  intro y hy rq sd P e₁ e₂ e₃
  refine (h y hy rq sd P e₁ e₂ e₃).seeds fun K s' hs' => ?_
  obtain ⟨h₁, h₂⟩ := hH.1 y hy sd e₂
  rw [← (Run.request_some e₁).1] at h₁ h₂
  refine view_grow c Fpr keys g fun hK => ?_
  rcases hs' with rfl | hs'
  · exact h₁ K hK
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hs'
    exact h₂ o ho K hK

variable [EarlyRule] (W : World) (a : Rho × Mat) (s : Pair) (piece pc : Party → ModPair) (φ : Kernel W F M)
/-- The hook with random seeds whose batches join signing through `φ`. -/
abbrev hookWith : Hook F M W (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) (RandState F M) :=
  { Hook.random W c a s piece Fpr keys with settle := φ }

/-- A read of seeds keeps the seeds held and the runs, and gives the seeds of the view at the names that the request reads. -/
theorem seedsZ_reads (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M) :
    Leaves (fun q => Coin.Grow st q.2.2 ∧ q.2.1.runs = z.runs ∧
        ∀ K s', Reads rq sd s' → (q.2.2.view c Fpr keys).of rq.plan.roles K s' = q.1 K s')
      ((hookWith c Fpr keys W a s piece φ).seedsZ c rq sd z st) :=
  leaves_mono (leaves_and (seedsZ_view c Fpr keys W a s piece rq sd z st) (seedsZ_frame _ c rq sd z st))
    fun _ h => ⟨h.1.1, h.2.1, fun K s' hs' => view_of_seedAt c Fpr keys (h.1.2.2.1 K s' hs')⟩
/-- A program of the engine's oracles keeps the hook's state and what its results meet. -/
theorem run_reads {α : Type} {P : α → Prop} {p : Ask F M α} (hp : Leaves P p) (st : RandState F M) :
    Leaves (fun q => P q.1 ∧ q.2 = st) ((hookWith c Fpr keys W a s piece φ).run p st) :=
  leaves_and (leaves_hookRun _ hp st) (run_random c Fpr keys W a s piece p st)
/-- An oracle call keeps the hook's state. -/
theorem ora_reads (y : W.Q ⊕ Call F M) (st : RandState F M) :
    Leaves (fun q => q.2 = st) ((hookWith c Fpr keys W a s piece φ).ora y st) :=
  leaves_map _ (leaves_true (fun _ => rfl) _)

variable {c Fpr keys}
theorem take_allHist (hC : Facts.Causal) (hφ : ∀ seed rq sd z t, Leaves (fun q => Coin.Grow t q.1) (φ seed rq sd z t))
    {z : RState F M} {st : RandState F M} (hH : z.Held c st) (h : AllHist a.2 (st.view c Fpr keys) z) {i : ℕ} {r : Run F M}
    (hi : z.runs[i]? = some r) (b : Body F) :
    Leaves (fun q => AllHist a.2 (q.2.2.view c Fpr keys) q.2.1)
      (z.takeBody (hookWith c Fpr keys W a s piece φ) a.2 c pc i r b st) := by
  unfold RState.takeBody
  split
  · rename_i rq sd P hrq hsd hP
    refine Coin.lv_ite (fun _ => ?_) fun _ => leaves_pure h
    refine leaves_bind_of (seedsZ_reads c Fpr keys W a s piece φ rq sd z st) ?_
    rintro ⟨seed, z₁, s₁⟩ ⟨g, e₁, ev⟩
    dsimp only at g e₁ ev
    have hr := h.grow c Fpr keys hH g r (List.mem_of_getElem? hi) rq sd P hrq hsd hP
    refine leaves_bind_of (run_reads c Fpr keys W a s piece φ (leaves_and
      (take_hist hC (hr.seeds fun K s' hs' => (ev K s' hs').symm) b) (Inputs.take_leaves _ P r.st b)) s₁) ?_
    rintro ⟨⟨out, st'⟩, s₂⟩ ⟨⟨ht, hT⟩, rfl⟩
    -- After the body, every state below has the runs of the start with run `i` replaced, under any later draws.
    have key : ∀ (t : RandState F M) (z' : RState F M), Coin.Grow s₂ t → z'.runs = z.runs.set i (r.took st') →
        AllHist a.2 (t.view c Fpr keys) z' := by
      intro t z' g' e
      refine (h.grow c Fpr keys hH (g.trans g')).set (fun rq' sd' P' e₁' e₂' e₃' => ?_) e
      have a₁ : rq' = rq := Option.some.inj (e₁'.symm.trans hrq)
      have a₂ : sd' = sd := Option.some.inj (e₂'.symm.trans hsd)
      have a₃ : P' = P := Option.some.inj (e₃'.symm.trans (hT.1.trans hP))
      subst a₁ a₂ a₃
      refine Hist.seeds (r := r) (fun K s' hs' => ?_) ht
      rw [← ev K s' hs']
      obtain ⟨h₁, h₂⟩ := hH.1 r (List.mem_of_getElem? hi) sd' hsd
      rw [← (Run.request_some hrq).1] at h₁ h₂
      refine view_grow c Fpr keys g' fun hK => ?_
      have held : (st.seeds (rq'.plan.roles (lacking K), s')).isSome := by
        rcases hs' with rfl | hs'
        · exact h₁ K hK
        · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hs'
          exact h₂ o ho K hK
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 held
      rw [g _ _ hv]; rfl
    rcases out with _ | o
    · refine leaves_pure (key _ _ (Coin.Grow.refl _) ?_)
      dsimp only
      split_ifs <;> simp [RState.drop, RState.setRun, e₁, Run.took]
    · dsimp only
      refine Coin.lv_ite (fun _ => Coin.lv_ite (fun _ => ?_) fun _ => ?_) fun _ => ?_
      · refine leaves_bind_of (hφ _ _ _ _ _) ?_
        rintro ⟨s₃, idx⟩ g₃
        exact leaves_pure (key _ _ g₃ (by simp [RState.join, RState.keep, RState.setRun, e₁, Run.took]))
      · exact leaves_pure (key _ _ (Coin.Grow.refl _) (by simp [RState.keep, RState.setRun, e₁, Run.took]))
      · exact leaves_pure (key _ _ (Coin.Grow.refl _) (by simp [RState.setRun, e₁, Run.took]))
  · exact leaves_pure h

theorem part_allHist (hC : Facts.Causal) {z : RState F M} {st : RandState F M} (hz : z.Good c) (hH : z.Held c st)
    (h : AllHist a.2 (st.view c Fpr keys) z) {i : ℕ} {r : Run F M} (hi : z.runs[i]? = some r) {rq : Request} {sd : Sid}
    (hrq : r.request = some rq) (hsd : r.sid = some sd) (hp : r.st.part = none) (x : Part F M) (mac : B32) :
    Leaves (fun q => AllHist a.2 (q.2.2.view c Fpr keys) q.2.1)
      ((Ops.ofHook (hookWith c Fpr keys W a s piece φ) a.2 c pc).part i r rq sd x mac (z, st)) := by
  obtain ⟨hm, ht, -⟩ := hz.noPart r (List.mem_of_getElem? hi) hp
  refine leaves_bind_of (seedsZ_reads c Fpr keys W a s piece φ rq sd z st) ?_
  rintro ⟨seed, z₁, s₁⟩ ⟨g, e₁, ev⟩
  dsimp only at g e₁ ev
  have h₁ := h.grow c Fpr keys hH g
  refine leaves_bind_of (run_random c Fpr keys W a s piece _ s₁) ?_
  rintro ⟨mac', s₂⟩ rfl
  have runs : ∀ (k : Prop) (y : Run F M), ((z₁.slip .part k).setRun i y).runs = z.runs.set i y := fun k y => by
    rw [← e₁, ← RState.slip_runs z₁ .part k]; rfl
  -- A run that takes the part `P`, with its history on the seeds read, has its history on the view.
  have key : ∀ (k : Prop) (P : Part F M) (gs : Option (Fin 6 → B64)) (st' : RunState F M), st'.part = some P →
      Hist (Run.inputs F M a.2 r rq sd seed) P st' →
      AllHist a.2 (s₂.view c Fpr keys) ((z₁.slip .part k).setRun i { r with st := st', gs := gs }) := by
    intro k P gs st' a₃ hy
    refine h₁.set (fun rq' sd' P' b₁ b₂ b₃ => ?_) (runs k _)
    obtain rfl : rq' = rq := Option.some.inj (b₁.symm.trans hrq)
    obtain rfl : sd' = sd := Option.some.inj (b₂.symm.trans hsd)
    obtain rfl : P' = P := Option.some.inj (b₃.symm.trans a₃)
    exact Hist.seeds (r := r) ev hy
  refine Coin.lv_ite (fun _ => ?_) fun _ => leaves_pure (h₁.set (RunHist.of_none (by exact hp)) (runs _ _))
  refine leaves_bind_of (run_random c Fpr keys W a s piece _ s₂) ?_
  rintro ⟨gs, s₃⟩ rfl
  refine Coin.lv_ite (fun _ => ?_) fun _ => leaves_pure (key _ _ _ _ rfl (hist_empty _ _ (by exact hm) (by exact ht)).1)
  refine leaves_bind_of (run_reads c Fpr keys W a s piece φ
    (leaves_and (send_hist hC _ _ (by exact hm) (by exact ht)) (Inputs.send_leaves _ _ _)) s₃) ?_
  rintro ⟨⟨out, st'⟩, s₄⟩ ⟨⟨hs, es⟩, rfl⟩
  exact leaves_pure (key _ _ _ st' (by rw [show st' = _ from es]) hs)

/-- Every step keeps the history of every run, on the seeds of the view under its roles. -/
theorem engine_allHist (hC : Facts.Causal) (hφ : ∀ seed rq sd z t, Leaves (fun q => Coin.Grow t q.1) (φ seed rq sd z t))
    (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) {z : RState F M} {st : RandState F M} (hz : z.Good c) (hH : z.Held c st)
    (h : AllHist a.2 (st.view c Fpr keys) z) :
    Leaves (fun q => AllHist a.2 (q.2.2.view c Fpr keys) q.2.1)
      (engineWith c (Ops.ofHook (hookWith c Fpr keys W a s piece φ) a.2 c pc) x (z, st)) := by
  rcases x with y | x
  · refine leaves_bind_of (ora_reads c Fpr keys W a s piece φ y st) ?_
    rintro ⟨v, t⟩ rfl
    refine leaves_pure (h.of_runs ?_)
    rcases y with y | q
    · exact RState.slip_runs _ _ _
    · cases q
      all_goals first
        | exact RState.slip_runs _ _ _
        | exact (RState.slip_runs _ _ _).trans (RState.named_runs _ _ _)
  cases x with
  | start plan =>
    refine Coin.lv_ite (fun _ => leaves_bind_all _ fun n => leaves_pure ?_) fun _ => leaves_pure h
    exact (h.of_runs (z' := (z.slip .fresh _).reads plan) (RState.slip_runs _ _ _)).add (by rfl) rfl
  | join plan n₁ =>
    refine Coin.lv_ite (fun _ => leaves_bind_all _ fun n => ?_) fun _ => leaves_pure h
    refine leaves_bind_of (ora_reads c Fpr keys W a s piece φ _ st) ?_
    rintro ⟨sd, t⟩ rfl
    refine leaves_bind_of (seedsZ_reads c Fpr keys W a s piece φ _ sd _ t) ?_
    rintro ⟨seed, z₁, s₁⟩ ⟨g, e₁, -⟩
    have h₁ : AllHist a.2 (s₁.view c Fpr keys) z₁ :=
      (h.grow c Fpr keys hH g).of_runs (e₁.trans ((RState.named_runs _ _ _).trans (RState.slip_runs _ _ _)))
    exact leaves_pure (h₁.add (by rfl) rfl)
  | adopt i n₂ =>
    simp only [engineWith]
    split
    · rename_i r hr
      refine Coin.lv_ite (fun hg => ?_) fun _ => leaves_pure h
      refine leaves_bind_of (ora_reads c Fpr keys W a s piece φ _ st) ?_
      rintro ⟨sd, t⟩ rfl
      refine leaves_bind_of (seedsZ_reads c Fpr keys W a s piece φ _ sd _ t) ?_
      rintro ⟨seed, z₁, s₁⟩ ⟨g, e₁, -⟩
      dsimp only at e₁
      have hr' := List.mem_of_getElem? hr
      refine leaves_pure ((h.grow c Fpr keys hH g).set (i := i) (y := { r with other := some n₂, sid := some sd })
        (RunHist.of_none (hz.noName r hr' (hz.otherName r hr' hg.2)).1) ?_)
      simp [RState.setRun, e₁]
    · exact leaves_pure h
  | deal rq t₁ t₂ =>
    refine Coin.lv_ite (fun _ => ?_) fun _ => leaves_pure h
    refine leaves_bind_of (ora_reads c Fpr keys W a s piece φ _ st) ?_
    rintro ⟨sd, t⟩ rfl
    refine leaves_bind_of (seedsZ_reads c Fpr keys W a s piece φ _ sd _ t) ?_
    rintro ⟨seed, z₁, s₁⟩ ⟨g, e₁, -⟩
    have h₁ : AllHist a.2 (s₁.view c Fpr keys) z₁ := (h.grow c Fpr keys hH g).of_runs (e₁.trans (RState.named_runs _ _ _))
    refine Coin.lv_ite (fun _ => ?_) fun _ => leaves_pure h₁
    refine leaves_bind_of (run_random c Fpr keys W a s piece _ s₁) ?_
    rintro ⟨out, s₂⟩ rfl
    exact leaves_pure (h₁.of_runs rfl)
  | part i x mac =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · rename_i rq sd hrq hsd
        exact Coin.lv_ite (fun hg => part_allHist W a s piece pc φ hC hz hH h hr hrq hsd hg.1 x mac) fun _ => leaves_pure h
      · exact leaves_pure h
    · exact leaves_pure h
  | body i b =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · exact Coin.lv_ite (fun _ => take_allHist W a s piece pc φ hC hφ hH h hr b) fun _ => leaves_pure h
      · exact leaves_pure h
    · exact leaves_pure h
  | relay i =>
    simp only [engineWith]
    split
    · rename_i r hr
      split
      · refine Coin.lv_ite (fun _ => leaves_pure h) fun _ => ?_
        split
        · split
          · exact Coin.lv_ite (fun _ => take_allHist W a s piece pc φ hC hφ hH h hr _) fun _ => leaves_pure (h.failRun hC hr)
          · exact leaves_pure h
        · exact leaves_pure h
      · exact leaves_pure h
    · exact leaves_pure h
  | sign x =>
    cases x
    all_goals first
      | exact leaves_pure h
      | exact leaves_map _ (leaves_map _ (leaves_true (fun _ => h) _))
  | spoil i =>
    simp only [engineWith]
    split
    · rename_i r hr
      exact Coin.lv_ite (fun _ => leaves_pure (h.failRun hC hr)) fun _ => leaves_pure h
    · exact leaves_pure h
  | view i => exact leaves_pure h
  | onlineKey i =>
    simp only [engineWith]
    split
    · split
      · refine leaves_bind_of (seedsZ_reads c Fpr keys W a s piece φ _ _ z st) ?_
        rintro ⟨seed, z₁, s₁⟩ ⟨g, e₁, -⟩
        exact leaves_pure ((h.grow c Fpr keys hH g).of_runs e₁)
      · exact leaves_pure h
    · exact leaves_pure h

omit [EarlyRule] in
/-- The seeds of a request in the view, as a run reads them, are the view's seeds under its roles at the names that it reads. -/
theorem at_reads (v : SeedView F M) (rq : Request) (sd : Sid) (K : Piece) (s' : Sid) (h : Reads rq sd s') :
    v.at rq sd K s' = v.of rq.plan.roles K s' := by
  unfold SeedView.at SeedView.of
  split_ifs with h'
  · rfl
  · rcases h with rfl | h
    · rfl
    · rw [not_not.1 (not_and.1 h' h)]
omit [EarlyRule] in
/-- The history of the state is the history of every run. -/
theorem history_iff (A : Mat) (v : SeedView F M) (z : RState F M) : z.History A v ↔ AllHist A v z :=
  ⟨fun h y hy rq sd P e₁ e₂ e₃ => Hist.seeds (fun K s' e => (at_reads v rq sd K s' e).symm) (h y hy rq sd P e₁ e₂ e₃),
    fun h y hy rq sd P e₁ e₂ e₃ => Hist.seeds (at_reads v rq sd) (h y hy rq sd P e₁ e₂ e₃)⟩

/-- **Every step of the engine over the hook with random seeds keeps the history**, with any way `φ` of joining signing that keeps
the seeds held, from a state with the structural invariant whose runs' seeds were drawn. -/
theorem history_kernel (hC : Facts.Causal) (hφ : ∀ seed rq sd z t, Leaves (fun q => Coin.Grow t q.1) (φ seed rq sd z t))
    (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (z : RState F M) (st : RandState F M) (hz : z.Good c) (hH : z.Held c st)
    (h : z.History a.2 (st.view c Fpr keys)) :
    Leaves (fun q => q.2.1.History a.2 (q.2.2.view c Fpr keys))
      (engineWith c (Ops.ofHook { Hook.random W c a s piece Fpr keys with settle := φ } a.2 c pc) x (z, st)) :=
  leaves_mono (engine_allHist W a s piece pc φ hC hφ x hz hH ((history_iff _ _ _).1 h)) fun _ h' => (history_iff _ _ _).2 h'

/-- **Every step of the real engine with random seeds keeps the history**, from a state with the structural invariant whose
runs' seeds were drawn. -/
theorem history_kept (hC : Facts.Causal) (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (z : RState F M) (st : RandState F M)
    (hz : z.Good c) (hH : z.Held c st) (h : z.History a.2 (st.view c Fpr keys)) :
    Leaves (fun q => q.2.1.History a.2 (q.2.2.view c Fpr keys))
      (engineWith c (Ops.ofHook (Hook.random W c a s piece Fpr keys) a.2 c pc) x (z, st)) :=
  history_kernel W a s piece pc (Hook.random W c a s piece Fpr keys).settle hC
    (fun _ _ _ _ _ => leaves_pure fun _ _ e => e) x z st hz hH h
end Steps
end Nunatak.Engine.KeepHistory
