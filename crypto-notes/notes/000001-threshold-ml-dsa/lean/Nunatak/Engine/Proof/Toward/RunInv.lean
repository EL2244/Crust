import Nunatak.Engine.Proof.Toward.Dealer
/-! # The history of a run that faces a corrupt signer

What holds of the exchange of an honest signer on the stored values, whatever the corrupt signer sends. `Counts` reads the
shapes of the bodies alone and holds for all plug-ins. `TrueHalves` says that each half sent is the signer's half, and `TrueCoins`
that each coin taken is the seed's. -/
noncomputable section
namespace Nunatak.Engine.Toward
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine.Hosts Inputs

section Run
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- The counts of an exchange among `n` openings: the halves sent are at most `n` and at most one more than those taken; those
taken are at most `n`, and all `n` once a coin came; the levels sent are at most the coins taken; and once a level is sent, all
halves are sent. -/
structure Counts (n : ℕ) (st : RunState F M) : Prop where
  le : (halvesOf st true).length ≤ n
  step : (halvesOf st true).length ≤ (halvesOf st false).length + 1
  theirs : (halvesOf st false).length ≤ n
  full : coinsIn st ≠ [] → (halvesOf st false).length = n
  levels : levelsOut st ≤ (coinsIn st).length
  sent : 0 < levelsOut st → (halvesOf st true).length = n
/-- Each half of `mine` is the signer's half against the halves `mine` and `theirs`. -/
def TrueHalves (J : Inputs F M) (P : Part F M) (mine theirs : List (Opening .commit)) : Prop :=
  ∀ o < mine.length, mine.getD o 0 = J.myHalf P (Laws.runState mine theirs) o
/-- Each coin taken is the coin of `cs` at its place. -/
def TrueCoins (cs : Coins F) (st : RunState F M) : Prop :=
  ∀ k < (coinsIn st).length, ((coinsIn st).getD k (0, 0)).1 = shown cs ⟨k % 5, Nat.mod_lt _ (by norm_num)⟩

section Simp
variable (st : RunState F M) (b : Body F)
@[simp] theorem halves_mine_mine : halvesOf { st with mine := st.mine ++ [b] } true = halvesOf st true ++ b.halves := by
  simp [halvesOf]
@[simp] theorem halves_mine_theirs : halvesOf { st with mine := st.mine ++ [b] } false = halvesOf st false := rfl
@[simp] theorem halves_theirs_mine : halvesOf { st with theirs := st.theirs ++ [b] } true = halvesOf st true := rfl
@[simp] theorem halves_theirs_theirs : halvesOf { st with theirs := st.theirs ++ [b] } false = halvesOf st false ++ b.halves := by
  simp [halvesOf]
@[simp] theorem coinsIn_mine : coinsIn { st with mine := st.mine ++ [b] } = coinsIn st := rfl
theorem coinsIn_theirs : coinsIn { st with theirs := st.theirs ++ [b] } = coinsIn st ++ b.coin.toList := by
  simp only [coinsIn, List.filterMap_append]
  rcases h : b.coin with _ | x <;> simp [h]
@[simp] theorem levelsOut_theirs : levelsOut { st with theirs := st.theirs ++ [b] } = levelsOut st := rfl
theorem levels_mine : ({ st with mine := st.mine ++ [b] } : RunState F M).mine.filterMap (·.level) =
    st.mine.filterMap (·.level) ++ b.level.toList := by
  simp only [List.filterMap_append]
  rcases h : b.level with _ | x <;> simp [h]
@[simp] theorem halves_runState_mine (m t : List (Opening .commit)) : halvesOf (Laws.runState (F := F) (M := M) m t) true = m := by
  simp [halvesOf, Laws.runState]
@[simp] theorem halves_runState_theirs (m t : List (Opening .commit)) :
    halvesOf (Laws.runState (F := F) (M := M) m t) false = t := by simp [halvesOf, Laws.runState]
end Simp

theorem counts_init (n : ℕ) (P : Option (Part F M)) (f : Bool) : Counts n (⟨P, [], [], f⟩ : RunState F M) :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun h => absurd rfl h, le_rfl, fun h => absurd h (lt_irrefl 0)⟩
theorem nextOpenings_eq (n : ℕ) (st : RunState F M) : nextOpenings n st =
    List.range' (halvesOf st true).length (min n ((halvesOf st false).length + 1) - (halvesOf st true).length) := by
  unfold nextOpenings
  generalize (halvesOf st true).length = m
  generalize (halvesOf st false).length = t
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : m ≤ n ∧ n ≤ t
    · have e : min (n + 1) (t + 1) - m = (min n (t + 1) - m) + 1 := by omega
      rw [e, List.range'_concat]
      simp only [List.filter_cons, h, and_self, decide_true, if_true, List.filter_nil, one_mul]
      congr 2; omega
    · have e : min (n + 1) (t + 1) - m = min n (t + 1) - m := by omega
      rw [e]
      simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, if_false, List.filter_nil, List.append_nil]
/-- What a taken body meets. -/
theorem acceptsWith_leaves (I : Inputs F M) (P : Part F M) (st : RunState F M) (gs : Fin 6 → B64) (first : F.E × FinalPair F)
    (b : Body F) : Leaves (fun ok : Prop => ok → (halvesOf st false).length + b.halves.length ≤ I.total ∧
      (b.coin.isSome → coinsIn st = [] → (halvesOf st false).length + b.halves.length = I.total))
      (I.acceptsWith P st gs first b) := by
  unfold acceptsWith
  dsimp only
  rcases b.coin with _ | ⟨x, tag⟩ <;> rcases b.level with _ | lv <;> rcases b.fin with _ | t <;> dsimp only <;>
    repeat' first
      | exact leaves_pure fun h => ⟨h.2.2.1, fun hc => absurd hc Bool.false_ne_true⟩
      | exact leaves_pure fun h => ⟨h.2.2.1, fun _ h0 => by
          have := h.2.2.2.1.2.1
          rwa [if_pos (by rw [h0]; rfl)] at this⟩
      | refine leaves_bind_all _ fun _ => ?_
      | split
theorem Counts.take {n : ℕ} {st : RunState F M} (h : Counts n st) {b : Body F}
    (h₁ : (halvesOf st false).length + b.halves.length ≤ n)
    (h₂ : b.coin.isSome → coinsIn st = [] → (halvesOf st false).length + b.halves.length = n) :
    Counts n { st with theirs := st.theirs ++ [b] } := by
  refine ⟨h.le, ?_, ?_, fun hc => ?_, ?_, h.sent⟩
  · have := h.step; simp only [halves_theirs_mine, halves_theirs_theirs, List.length_append]; omega
  · simpa using h₁
  · rw [halves_theirs_theirs, List.length_append]
    by_cases e : coinsIn st = []
    · refine h₂ ?_ e
      rw [coinsIn_theirs, e] at hc
      rcases hb : b.coin with _ | x
      · simp [hb] at hc
      · rfl
    · have := h.full e; omega
  · have := h.levels; rw [coinsIn_theirs, List.length_append, levelsOut_theirs]; omega
theorem Counts.send {n : ℕ} {st : RunState F M} (h : Counts n st) {b : Body F}
    (h₁ : b.halves.length = (nextOpenings n st).length) (h₂ : b.level.isSome ↔ sendsLevel st) :
    Counts n { st with mine := st.mine ++ [b] } := by
  rw [nextOpenings_eq, List.length_range'] at h₁
  have hl : levelsOut { st with mine := st.mine ++ [b] } = levelsOut st + b.level.toList.length := by
    rw [levelsOut, levels_mine, List.length_append]; rfl
  have := h.le; have := h.step; have := h.theirs; have := h.levels
  refine ⟨?_, ?_, h.theirs, h.full, ?_, fun h0 => ?_⟩
  · rw [halves_mine_mine, List.length_append]; omega
  · rw [halves_mine_mine, halves_mine_theirs, List.length_append]; omega
  · rw [hl, coinsIn_mine]
    rcases hb : b.level with _ | x
    · simpa using h.levels
    · exact (h₂.1 (by simp [hb])).2
  · rw [halves_mine_mine, List.length_append]
    rw [hl] at h0
    rcases hb : b.level with _ | x
    · have := h.sent (by simpa [hb] using h0); omega
    · have h3 := (h₂.1 (by simp [hb])).2
      have := h.full (List.ne_nil_of_length_pos (by omega)); omega
theorem TrueCoins.take {cs : Coins F} {st : RunState F M} (h : TrueCoins cs st) {b : Body F}
    (hb : ∀ x ∈ b.coin, x.1 = shown cs ⟨(coinsIn st).length % 5, Nat.mod_lt _ (by norm_num)⟩) :
    TrueCoins cs { st with theirs := st.theirs ++ [b] } := by
  intro k hk
  rw [coinsIn_theirs] at hk ⊢
  by_cases e : k < (coinsIn st).length
  · rw [List.getD_append _ _ _ _ e]; exact h k e
  · rcases hc : b.coin with _ | x
    · simp [hc] at hk; omega
    · obtain rfl : k = (coinsIn st).length := by simp [hc] at hk; omega
      rw [List.getD_append_right _ _ _ _ le_rfl]
      simpa using hb x hc

variable (hC : Facts.Causal) (J : Inputs F M) (P : Part F M)
include hC
/-- A half reads the halves of both signers before it alone. -/
theorem myHalf_congr (st st' : RunState F M) (o : ℕ) (h₁ : ∀ k < o, (halvesOf st true).getD k 0 = (halvesOf st' true).getD k 0)
    (h₂ : ∀ k < o, (halvesOf st false).getD k 0 = (halvesOf st' false).getD k 0) : J.myHalf P st o = J.myHalf P st' o :=
  hC.1 F M J P st st' o fun k hk => by funext x y; simp only [opened, h₁ k hk, h₂ k hk]
theorem TrueHalves.more {J : Inputs F M} {P : Part F M} {m t : List (Opening .commit)} (h : TrueHalves J P m t)
    (hl : m.length ≤ t.length + 1) (more : List (Opening .commit)) : TrueHalves J P m (t ++ more) := fun o ho => by
  rw [h o ho]
  exact myHalf_congr hC J P _ _ o (fun k _ => by simp) fun k hk => by
    simp only [halves_runState_theirs]; rw [List.getD_append _ _ _ _ (by omega)]
theorem TrueHalves.snoc {J : Inputs F M} {P : Part F M} {m t : List (Opening .commit)} (h : TrueHalves J P m t) :
    TrueHalves J P (m ++ [J.myHalf P (Laws.runState m t) m.length]) t := fun o ho => by
  have e (o) (ho : o ≤ m.length) : J.myHalf P (Laws.runState m t) o =
      J.myHalf P (Laws.runState (m ++ [J.myHalf P (Laws.runState m t) m.length]) t) o :=
    myHalf_congr hC J P _ _ o (fun k hk => by
      simp only [halves_runState_mine]; rw [List.getD_append _ _ _ _ (by omega)]) fun k _ => by simp
  by_cases h' : o < m.length
  · rw [List.getD_append _ _ _ _ h', h o h', e o h'.le]
  · obtain rfl : o = m.length := by simp at ho; omega
    rw [List.getD_append_right _ _ _ _ le_rfl, ← e _ le_rfl]; simp
theorem secondTables_congr (I I' : Inputs F M) (st st' : RunState F M) (hA : I.A = I'.A) (hr : I.rq = I'.rq) (hs : I.sid = I'.sid)
    (hc : I.seedC = I'.seedC) (hg : I.gOld = I'.gOld) (hm : I.me = I'.me) (h₁ : halvesOf st true = halvesOf st' true)
    (h₂ : halvesOf st false = halvesOf st' false) (j : Signer) : I.secondTables st j = I'.secondTables st' j :=
  hC.2.1 F M I I' st st' j hA hr hs hc (fun _ _ => by rw [hg])
    (fun o _ => by rw [hm]; rcases decide (j = I'.me) <;> simp only [h₁, h₂])
    fun o _ => by funext x y; simp only [opened, h₁, h₂]
theorem secondTables_halves (I : Inputs F M) {st st' : RunState F M} (h₁ : halvesOf st true = halvesOf st' true)
    (h₂ : halvesOf st false = halvesOf st' false) : I.secondTables st I.me = I.secondTables st' I.me :=
  secondTables_congr hC I I st st' rfl rfl rfl rfl rfl rfl h₁ h₂ I.me
end Run

/-- What every result of a program meets, it meets with its calls answered by programs. -/
theorem leaves_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p)
    (k : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via k) := by
  induction p with
  | ret a => exact hp
  | draw l f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact leaves_bind_all (k x) fun r => ih r (hp r)

section Plug
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {Q : Type} {R : Q → Type} {σ : Type} (X : Plug F M Q R σ) (I : Inputs F M) (S : Stored F M)
  (cs : Coins F) (st : RunState F M)
theorem foldlM_leaves {α β : Type} (f : List β → α → Prog Q R β) (l : List α) (acc : List β) :
    Leaves (fun r => r.length = acc.length + l.length) (l.foldlM (fun acc o => do let x ← f acc o; pure (acc ++ [x])) acc) := by
  induction l generalizing acc with
  | nil => exact leaves_pure rfl
  | cons a l ih =>
    rw [List.foldlM_cons, bind_assoc]
    refine leaves_bind_all _ fun x => ?_
    rw [pure_bind]
    exact leaves_mono (ih _) fun r hr => by simp at hr ⊢; omega
theorem withEnd_leaves (b : Body F) : Leaves (fun b' => b'.first = b.first ∧ b'.halves = b.halves ∧ b'.coin = b.coin ∧
    b'.level = b.level) (X.withEnd I S st b) := by
  unfold Plug.withEnd
  split_ifs
  · exact leaves_bind_all _ fun _ => leaves_pure ⟨rfl, rfl, rfl, rfl⟩
  · exact leaves_pure ⟨rfl, rfl, rfl, rfl⟩
/-- The shape of the next body, for all plug-ins. -/
theorem nextBody_leaves : Leaves (fun b => b.halves.length = (nextOpenings I.total st).length ∧ (b.level.isSome ↔ sendsLevel st))
    (X.nextBody I S cs st) := by
  unfold Plug.nextBody
  refine leaves_bind_of (foldlM_leaves _ _ []) fun hs hl => ?_
  have : Leaves (fun lv => lv.isSome ↔ sendsLevel st) (X.nextLevel I S cs st hs) := by
    unfold Plug.nextLevel
    split_ifs with h
    · exact leaves_bind_all _ fun _ => leaves_map _ (leaves_true (fun _ => ⟨fun _ => h, fun _ => rfl⟩) _)
    · exact leaves_pure ⟨fun e => by simp at e, fun e => absurd e h⟩
  refine leaves_bind_of this fun lv hlv => leaves_mono (withEnd_leaves X I S st _) fun b hb => ?_
  rw [hb.2.1, hb.2.2.2]
  exact ⟨by simpa using hl, hlv⟩
/-- The halves of the next body, when the plug-in computes the signer's halves. -/
theorem nextHalves_true (hC : Facts.Causal) (J : Inputs F M) (P : Part F M)
    (hX : ∀ m t o, X.half I.rq I.sid I.me I.gOld m t o = pure (J.myHalf P (Laws.runState m t) o))
    (h : TrueHalves J P (halvesOf st true) (halvesOf st false)) :
    ∃ hs, X.nextHalves I st = pure hs ∧ hs.length = (nextOpenings I.total st).length ∧
      TrueHalves J P (halvesOf st true ++ hs) (halvesOf st false) := by
  unfold Plug.nextHalves
  rw [nextOpenings_eq, List.length_range']
  generalize min I.total ((halvesOf st false).length + 1) - (halvesOf st true).length = k
  induction k with
  | zero => exact ⟨[], rfl, rfl, by simpa using h⟩
  | succ k ih =>
    obtain ⟨hs, e, hl, ht⟩ := ih
    refine ⟨hs ++ [J.myHalf P (Laws.runState (halvesOf st true ++ hs) (halvesOf st false)) (halvesOf st true ++ hs).length],
      ?_, by simp [hl], ?_⟩
    · rw [List.range'_concat, List.foldlM_append, e, pure_bind, List.foldlM_cons, hX]
      simp [hl]
    · rw [← List.append_assoc]; exact ht.snoc hC
end Plug
end Nunatak.Engine.Toward
