import Nunatak.Engine.Proof.Honest.Agree
import Nunatak.Engine.Proof.Facts.Causal
import Nunatak.Engine.Proof.Check.HidesTop
/-! # What an honest signer's run holds of the values that it sent -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools Inputs
variable {F : Field₂} {M : EtaMac}

theorem filter_range (n m t : ℕ) :
    (List.range n).filter (fun o => m ≤ o ∧ o ≤ t) = List.range' m (min n (t + 1) - m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : m ≤ n ∧ n ≤ t
    · rw [show min (n + 1) (t + 1) - m = (min n (t + 1) - m) + 1 by omega, List.range'_concat]
      simp only [List.filter_cons, h, and_self, decide_true, if_true, List.filter_nil]
      congr 2; omega
    · simp only [List.filter_cons, h, decide_false, List.filter_nil, Bool.false_eq_true, if_false, List.append_nil]
      congr 1; omega
theorem foldl_snoc {β : Type} (d : β) (f : List β → ℕ → β) (l : List ℕ) (acc : List β) :
    acc <+: l.foldl (fun acc o => acc ++ [f acc o]) acc ∧
    (l.foldl (fun acc o => acc ++ [f acc o]) acc).length = acc.length + l.length ∧
    ∀ k < l.length, (l.foldl (fun acc o => acc ++ [f acc o]) acc).getD (acc.length + k) d =
      f ((l.foldl (fun acc o => acc ++ [f acc o]) acc).take (acc.length + k)) (l.getD k 0) := by
  induction l generalizing acc with
  | nil => simp
  | cons o l ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (acc ++ [f acc o])
    rw [List.foldl_cons]
    refine ⟨(List.prefix_append _ _).trans h₁, by rw [h₂]; simp; omega, fun k hk => ?_⟩
    rcases k with _ | k
    · obtain ⟨t, ht⟩ := h₁
      rw [← ht]; simp
    · have := h₃ k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
theorem getD_prefix {β : Type} {l l' : List β} (h : l <+: l') {k : ℕ} (hk : k < l.length) (d : β) : l'.getD k d = l.getD k d := by
  obtain ⟨t, rfl⟩ := h; exact List.getD_append _ _ _ _ hk

/-- The value of the table at a MAC. -/
def macAt (T : Tab (Call.Reply F M)) (k : B32) (m : MacIn F M) : Option B32 := T (.mac k m)
variable (T : Tab (Call.Reply F M)) (I : Inputs F M) (P : Part F M) (gs : Fin 6 → B64) (cj : Coins F) (st : RunState F M)
/-- Both lists of halves are full. -/
def Full : Prop := (halvesOf st true).length = I.total ∧ (halvesOf st false).length = I.total
/-- The level `i` of the signer's own proof on the weights `w`, its present tables and the coins `cj`. -/
def trueLevel (w : ℕ → F.E) (i : Fin 5) : LevelVals F :=
  Check.Field.level F (I.firstTables P st).1 (I.firstTables P st).2.1 (I.secondTables st I.me).2.1 (I.firstTables P st).2.2
    (I.secondTables st I.me).2.2 w ((I.seedD I.sid).proof I.me) ((I.seedC I.sid).proof I.me 0) (points cj) i
/-- What a run with inputs `I` and part `P` holds of the values that it sent and took, on the table `T`: its digests are `gs`;
its halves, coins, levels, ends and first part are those that it computes; and the coins that it took are `cj`. -/
structure Sound : Prop where
  dig : replay T (I.digests P) = some gs
  halves : ∀ o < (halvesOf st true).length, (halvesOf st true).getD o 0 = I.myHalf P st o
  len₁ : (halvesOf st true).length ≤ I.total
  len₂ : (halvesOf st false).length ≤ I.total
  ahead : (halvesOf st true).length ≤ (halvesOf st false).length + 1
  count : st.mine.length + I.me.val ≤ st.theirs.length + 1
  sent : ∀ n b, st.mine[n]? = some b → (∀ x ∈ b.coin, x = I.nextCoin P { st with mine := st.mine.take n }) ∧
    (∀ t ∈ b.fin, macAt T (I.seedC I.sid).exchangeMac (endIn I I.me gs (st.mine.take n) (st.theirs.take (n + I.me.val))
      { b with fin := none }) = some t) ∧ ∀ x ∈ b.first, replay T (I.firstPart P st) = some x
  coinFull : 0 < coinsOut st → Full I st
  heard : coinsIn st ≠ [] → (halvesOf st false).length = I.total
  coins : ∀ k < (coinsIn st).length, ((coinsIn st).getD k (0, 0)).1 = shown cj ⟨k % 5, Nat.mod_lt _ (by norm_num)⟩
  levelFull : 0 < levelsOut st → Full I st
  levels : ∀ i : Fin 5, i.val < levelsOut st → ∃ w, replay T (weightsOf cj.1) = some w ∧
    (st.mine.filterMap (·.level)).getD i 0 = trueLevel I P cj st w i
  endLevels : st.mine.filterMap (·.fin) ≠ [] → 0 < levelsOut st
variable {T I P gs cj st} {T' : Tab (Call.Reply F M)}
theorem Sound.init (h : replay T (I.digests P) = some gs) (p : Option (Part F M)) (f : Bool) :
    Sound T I P gs cj ⟨p, [], [], f⟩ := by
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [halvesOf, coinsOut, coinsIn, levelsOut]
  omega
theorem Sound.mono (h : Sound T I P gs cj st) (hT : Extends T T') : Sound T' I P gs cj st :=
  { h with
    dig := replayMono _ _ _ _ hT h.dig
    sent := fun n b e => ⟨(h.sent n b e).1, fun t ht => hT _ _ ((h.sent n b e).2.1 t ht),
      fun x hx => replayMono _ _ _ _ hT ((h.sent n b e).2.2 x hx)⟩
    levels := fun i hi => let ⟨w, a, b⟩ := h.levels i hi; ⟨w, replayMono _ _ _ _ hT a, b⟩ }
theorem Sound.fail (h : Sound T I P gs cj st) : Sound T I P gs cj { st with failed := true } :=
  { h with
    halves := fun o ho => (h.halves o ho).trans (congrFun (myHalf_eq I P fun _ => rfl) o)
    sent := fun n b e => ⟨(h.sent n b e).1, (h.sent n b e).2.1, fun x hx => firstPart_st I P st _ ▸ (h.sent n b e).2.2 x hx⟩
    levels := fun i hi => let ⟨w, a, b⟩ := h.levels i hi; ⟨w, a, b.trans (by
      unfold trueLevel
      rw [firstTables_st I P st { st with failed := true }, secondTables_eq I (st := st) (st' := { st with failed := true }) fun _ => rfl])⟩ }
theorem halves_theirs (b : Body F) : halvesOf ({ st with theirs := st.theirs ++ [b] } : RunState F M) false =
    halvesOf st false ++ b.halves := by simp [halvesOf]
theorem halves_mine (b : Body F) : halvesOf ({ st with mine := st.mine ++ [b] } : RunState F M) true =
    halvesOf st true ++ b.halves := by simp [halvesOf]
theorem trueLevel_eq {st' : RunState F M} (h : ∀ m, halvesOf st m = halvesOf st' m) :
    trueLevel I P cj st = trueLevel I P cj st' := by
  unfold trueLevel; rw [firstTables_st I P st st', secondTables_eq I h]
/-- A run that takes a body whose shape passes and whose coin is true. -/
theorem Sound.took (h : Sound T I P gs cj st) {b : Body F} (hs : shapeOk I.total st b)
    (hc : ∀ x ∈ b.coin, x.1 = shown cj ⟨(coinsIn st).length % 5, Nat.mod_lt _ (by norm_num)⟩) :
    Sound T I P gs cj { st with theirs := st.theirs ++ [b] } := by
  have hl := hs.2.2.1
  have same (hf : Full I st) (m : Bool) : halvesOf st m = halvesOf ({ st with theirs := st.theirs ++ [b] } : RunState F M) m := by
    cases m
    · rw [halves_theirs, List.length_eq_zero_iff.1 (show b.halves.length = 0 by have := hf.2; omega), List.append_nil]
    · rfl
  have full (hf : Full I st) : Full I { st with theirs := st.theirs ++ [b] } := ⟨hf.1, same hf false ▸ hf.2⟩
  have hin : coinsIn ({ st with theirs := st.theirs ++ [b] } : RunState F M) = coinsIn st ++ b.coin.toList := by
    simp only [coinsIn, List.filterMap_append, List.filterMap_cons]; cases b.coin <;> rfl
  refine ⟨h.dig, fun o ho => (h.halves o ho).trans (Facts.causal.1 F M I P _ _ o fun o' ho' => ?_), h.len₁,
    by rw [halves_theirs, List.length_append]; exact hl, ?_, ?_, fun n b' e => ⟨(h.sent n b' e).1, ?_, ?_⟩,
    fun h' => full (h.coinFull h'), fun h' => ?_, fun k hk => ?_, fun h' => full (h.levelFull h'), fun i hi => ?_, h.endLevels⟩
  · funext k c
    have : o' < (halvesOf st false).length := by have := h.ahead; change o < (halvesOf st true).length at ho; omega
    simp only [opened, halves_theirs, List.getD_append _ _ _ _ this]; rfl
  · rw [halves_theirs, List.length_append]; exact h.ahead.trans (by omega)
  · simp only [List.length_append]; exact h.count.trans (by omega)
  · have : n < st.mine.length := (List.getElem?_eq_some_iff.1 e).1
    have := h.count
    simp only [List.take_append_of_le_length (show n + I.me.val ≤ st.theirs.length by omega)]
    exact (h.sent n b' e).2.1
  · exact firstPart_st I P st _ ▸ (h.sent n b' e).2.2
  · rw [halves_theirs, List.length_append]
    by_cases h0 : coinsIn st = []
    · have hb : b.coin.isSome := by rw [hin, h0] at h'; cases hb : b.coin <;> simp_all
      simpa [h0] using (hs.2.2.2.1 hb).2
    · have := h.heard h0; omega
  · rw [hin] at hk ⊢
    by_cases hk' : k < (coinsIn st).length
    · rw [List.getD_append _ _ _ _ hk']; exact h.coins k hk'
    · rcases hb : b.coin with _ | x
      · simp [hb] at hk; omega
      · obtain rfl : k = (coinsIn st).length := by simp [hb] at hk; omega
        simpa using hc x hb
  · obtain ⟨w, a₁, a₂⟩ := h.levels i hi
    exact ⟨w, a₁, a₂.trans (congrFun (congrFun (trueLevel_eq (same (h.levelFull (by change i.val < levelsOut st at hi; omega)))) w) i)⟩

/-- What the replay of a next body gives. -/
theorem replay_next {out : Body F} (hg : replay T (I.digests P) = some gs) (h : replay T (I.nextBody P st) = some out) :
    out.halves = I.nextHalves P st ∧ out.coin = ((nextShape I.total st).coin.map fun _ => I.nextCoin P st) ∧
    (∀ x ∈ out.first, replay T (I.firstPart P st) = some x) ∧
    (if sendsLevel st then ∃ lv, out.level = some lv ∧ replay T (I.myLevel P (withHalves I P st) (levelPlace st)) = some lv
      else out.level = none) ∧
    ∀ t ∈ out.fin, sendsEnd st ∧
      macAt T (I.seedC I.sid).exchangeMac (endIn I I.me gs st.mine st.theirs { out with fin := none }) = some t := by
  rw [nextBody_eq] at h
  obtain ⟨gs', h₁, h⟩ := replay_bind_some.1 h
  obtain rfl : gs = gs' := Option.some.inj (hg.symm.trans h₁)
  obtain ⟨f, h₂, h⟩ := replay_bind_some.1 h
  obtain ⟨lv, h₃, h⟩ := replay_bind_some.1 h
  have hf : ∀ x ∈ f, replay T (I.firstPart P st) = some x := fun x hx => by
    split_ifs at h₂
    · rw [replay_map, Option.map_eq_some_iff] at h₂
      obtain ⟨y, a, rfl⟩ := h₂
      exact Option.some.inj hx ▸ a
    · obtain rfl := Option.some.inj h₂; cases hx
  have hl : if sendsLevel st then ∃ l, lv = some l ∧ replay T (I.myLevel P (withHalves I P st) (levelPlace st)) = some l
      else lv = none := by
    split_ifs at h₃ ⊢
    · rw [replay_map, Option.map_eq_some_iff] at h₃
      obtain ⟨y, a, rfl⟩ := h₃
      exact ⟨y, rfl, a⟩
    · exact (Option.some.inj h₃).symm
  dsimp only at h
  split_ifs at h with he
  · rw [replay_map, Option.map_eq_some_iff] at h
    obtain ⟨t, a, rfl⟩ := h
    rw [endCall, ask', replay_call] at a
    exact ⟨rfl, rfl, hf, hl, fun t' e => ⟨he, Option.some.inj e ▸ a⟩⟩
  · obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl, hf, hl, fun t' e => by cases e⟩
/-- A run that sends its next body. -/
theorem Sound.send (h : Sound T I P gs cj st) (hn : st.mine.length + I.me.val = st.theirs.length) {out : Body F}
    (ho : replay T (I.nextBody P st) = some out) : Sound T I P gs cj { st with mine := st.mine ++ [out] } := by
  obtain ⟨o₁, o₂, o₃, o₄, o₅⟩ := replay_next h.dig ho
  obtain ⟨-, f₂, f₃⟩ := foldl_snoc 0 (fun acc o => I.myHalf P { st with mine := st.mine ++ [⟨none, acc, none, none, none⟩] } o)
    (nextOpenings I.total st) []
  have hos : nextOpenings I.total st = _ := filter_range ..
  have hlen : out.halves.length = min I.total ((halvesOf st false).length + 1) - (halvesOf st true).length := by
    rw [o₁, nextHalves, f₂, hos]; simp
  have l₁ := h.len₁; have l₂ := h.len₂; have l₃ := h.ahead
  have full (hf : (halvesOf st false).length = I.total) : Full I { st with mine := st.mine ++ [out] } :=
    ⟨by rw [halves_mine, List.length_append]; omega, hf⟩
  have same (hf : Full I st) (m : Bool) : halvesOf st m = halvesOf ({ st with mine := st.mine ++ [out] } : RunState F M) m := by
    cases m
    · rfl
    · rw [halves_mine, List.length_eq_zero_iff.1 (show out.halves.length = 0 by have := hf.1; omega), List.append_nil]
  have hlv : levelsOut ({ st with mine := st.mine ++ [out] } : RunState F M) = levelsOut st + if sendsLevel st then 1 else 0 := by
    simp only [levelsOut, List.filterMap_append, List.length_append, List.filterMap_cons]
    split_ifs at o₄ ⊢
    · obtain ⟨l, e, -⟩ := o₄; simp [e]
    · simp [o₄]
  have hsl : sendsLevel st → (halvesOf st false).length = I.total := fun hs =>
    h.heard (List.length_pos_iff.1 (by have := hs.2; omega))
  refine ⟨h.dig, fun o ho => ?_, by rw [halves_mine, List.length_append]; omega,
    h.len₂, by rw [halves_mine, List.length_append]; change _ ≤ (halvesOf st false).length + 1; omega,
    by simp only [List.length_append, List.length_singleton]; omega, fun n b e => ?_, fun h' => ?_, h.heard, h.coins,
    fun h' => ?_, fun i hi => ?_, fun h' => ?_⟩
  · rw [halves_mine] at ho ⊢
    by_cases ho' : o < (halvesOf st true).length
    · rw [List.getD_append _ _ _ _ ho', h.halves o ho']
      refine Facts.causal.1 F M I P _ _ o fun o' h' => funext fun k => funext fun c => ?_
      simp only [opened, halves_mine, List.getD_append _ _ _ _ (h'.trans ho')]; rfl
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 ho')
      rw [List.length_append] at ho
      have hk : k < (nextOpenings I.total st).length := by rw [hos]; simp; omega
      have := f₃ k hk
      simp only [List.length_nil, zero_add] at this
      rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, o₁, nextHalves, this,
        show (nextOpenings I.total st).getD k 0 = (halvesOf st true).length + k by
          rw [List.getD_eq_getElem _ _ hk]; simp [hos]]
      refine Facts.causal.1 F M I P _ _ _ fun o' h' => funext fun k' => funext fun c => ?_
      simp only [opened, halves_mine, o₁]
      rw [getD_prefix (l := halvesOf st true ++ (I.nextHalves P st).take k) ((List.prefix_append_right_inj _).2 (List.take_prefix _ _))
        (by rw [List.length_append, List.length_take, ← o₁]; omega)]
      rfl
  · by_cases hlt : n < st.mine.length
    · rw [List.getElem?_append_left hlt] at e
      simp only [List.take_append_of_le_length hlt.le]
      exact ⟨(h.sent n b e).1, (h.sent n b e).2.1, firstPart_st I P st _ ▸ (h.sent n b e).2.2⟩
    · obtain ⟨rfl, rfl⟩ : n = st.mine.length ∧ b = out := by
        have := (List.getElem?_eq_some_iff.1 e).1
        simp only [List.length_append, List.length_singleton] at this
        obtain rfl : n = st.mine.length := by omega
        simp at e; exact ⟨rfl, e.symm⟩
      simp only [List.take_left', hn, List.take_length]
      refine ⟨fun x hx => ?_, fun t ht => (o₅ t ht).2, firstPart_st I P st _ ▸ o₃⟩
      rw [o₂, Option.mem_def, Option.map_eq_some_iff] at hx
      obtain ⟨_, -, rfl⟩ := hx; rfl
  · by_cases h0 : 0 < coinsOut st
    · exact full (h.coinFull h0).2
    · refine full ?_
      by_contra hne
      have : out.coin = none := by
        rw [o₂]; simp only [nextShape, if_neg (show ¬ sendsCoin I.total st from fun hs => hne hs.1)]; rfl
      simp [coinsOut, List.filterMap_append, this] at h' h0
      exact absurd h' (by simpa using h0)
  · rw [hlv] at h'
    split_ifs at h' with hs
    · exact full (hsl hs)
    · exact full (h.levelFull h').2
  · rw [hlv] at hi
    by_cases hi' : i.val < levelsOut st
    · obtain ⟨w, a₁, a₂⟩ := h.levels i hi'
      refine ⟨w, a₁, ?_⟩
      simp only [List.filterMap_append]
      rw [List.getD_append _ _ _ _ hi', a₂, trueLevel_eq (same (h.levelFull (by omega)))]
    · split_ifs at hi o₄ with hs
      swap; · omega
      obtain ⟨lv, e, a⟩ := o₄
      have hi₂ : i.val = levelsOut st := by omega
      obtain ⟨w, a₁, a₂⟩ := replay_bind_some.1 a
      have c0 := h.coins 0 (by have := hs.2; omega)
      refine ⟨w, by rw [← a₁]; exact congrArg (fun x => replay T (weightsOf x)) c0.symm, ?_⟩
      have : (List.filterMap (·.level) (st.mine ++ [out])).getD i 0 = lv := by
        simp only [List.filterMap_append, List.filterMap_cons, e, List.filterMap_nil]
        rw [List.getD_append_right _ _ _ _ hi₂.ge, hi₂]; simp [levelsOut]
      refine this.trans ((Option.some.inj a₂).symm.trans ?_)
      have hp : levelPlace st = i := Fin.ext (by simp only [levelPlace, ← hi₂]; exact Nat.mod_eq_of_lt i.2)
      have hh (m : Bool) : halvesOf (withHalves I P st) m = halvesOf ({ st with mine := st.mine ++ [out] } : RunState F M) m := by
        cases m
        · rfl
        · rw [withHalves, halves_mine, halves_mine, o₁]
      unfold trueLevel
      rw [hp, firstTables_st I P (withHalves I P st), secondTables_eq I hh]
      funext p
      refine congrFun (Check.levelReads _ _ _ _ _ _ _ _ _ _ _ _ i fun k hk => ?_) p
      have hk' : k.val < i.val := hk
      have := h.coins (k + 1) (by have := hs.2; omega)
      refine this.trans ?_
      refine (if_neg fun e => ?_).trans (congrArg (fun j => (cj.2 j).1) (Fin.ext ?_))
      · have := congrArg Fin.val e
        change (k.val + 1) % 5 = 0 at this; omega
      · change (k.val + 1) % 5 - 1 = k.val; omega
  · rw [hlv]
    by_cases h0 : st.mine.filterMap (·.fin) = []
    · rcases hf : out.fin with _ | t
      · simp [List.filterMap_append, h0, hf] at h'
      · have := (o₅ t hf).1.2.2.2; omega
    · have := h.endLevels h0; omega
end Nunatak.Engine.Honest
