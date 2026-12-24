import Nunatak.Engine.Proof.Delivers.Eval
/-! # A signer's steps under fixed oracles

The programs of a signer draw nothing. This file gives their values under fixed oracles in closed form: the next body, the
test of a body received, and the step that takes a body and answers. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol

variable {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x)

@[simp] theorem ev_ask' (x : Call F M) : ev o (ask' x) = o x := rfl
@[simp] theorem ev_mac (k : B32) (x : MacIn F M) : ev (α := B32) o (ask' (.mac k x)) = o (.mac k x) := rfl
@[simp] theorem ev_digest (k : B32) (s : Sid) (x : DigestIn F) :
    ev (α := B64) o (ask' (M := M) (.digest k s x)) = o (.digest k s x) := rfl
@[simp] theorem ev_coin (s : Sid) (gs : List B64) (cs : List F.E) :
    ev (α := Weights F × F.Point) o (ask' (M := M) (.coin s gs cs)) = o (.coin s gs cs) := rfl
@[simp] theorem ev_weights (x : F.E) : ev (α := Weights F) o (ask' (M := M) (.weights x)) = o (.weights x) := rfl
@[simp] theorem ev_sid (rq : Request) : ev (α := Sid) o (ask' (F := F) (M := M) (.sid rq)) = o (.sid rq) := rfl
theorem noDraw_ask' (x : Call F M) : NoDraw (ask' x) := noDraw_call x

section NoDraw
variable (I : Inputs F M) (P : Part F M) (st : RunState F M)
theorem noDraw_weightsOf (sd : F.E) : NoDraw (weightsOf (M := M) sd) := noDraw_bind (noDraw_ask' _) fun _ => trivial
theorem noDraw_digests : NoDraw (I.digests P) := by
  cases P with
  | inl p => trivial
  | inr p => exact fun _ _ _ _ _ _ => trivial
theorem noDraw_dealerCoins (gs : Fin 6 → B64) : NoDraw (I.dealerCoins gs) := fun _ _ _ _ _ _ => trivial
theorem noDraw_firstPart : NoDraw (I.firstPart P st) :=
  noDraw_bind (noDraw_digests I P) fun _ => noDraw_bind (noDraw_dealerCoins I _) fun _ => trivial
theorem noDraw_myLevel (i : Fin 5) : NoDraw (I.myLevel P st i) := noDraw_bind (noDraw_weightsOf _) fun _ => trivial
theorem noDraw_otherPasses (lv : List (LevelVals F)) : NoDraw (I.otherPasses P st lv) :=
  noDraw_bind (noDraw_weightsOf _) fun _ => trivial
theorem noDraw_nextBody : NoDraw (I.nextBody P st) :=
  noDraw_bind (noDraw_digests I P) fun _ =>
    noDraw_bind (noDraw_ite (noDraw_map _ (noDraw_firstPart I P st)) trivial) fun _ =>
      noDraw_bind (noDraw_ite (noDraw_map _ (noDraw_myLevel I P _ _)) trivial) fun _ =>
        noDraw_ite (noDraw_bind (noDraw_ask' _) fun _ => trivial) trivial
theorem noDraw_accepts (b : Body F) : NoDraw (I.accepts P st b) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  refine noDraw_bind (noDraw_digests I P) fun _ => noDraw_bind (noDraw_firstPart I P st) fun _ => ?_
  cases b4 with
  | none =>
    cases b5 with
    | none => trivial
    | some t => exact fun _ => trivial
  | some lv =>
    refine noDraw_bind (noDraw_ite (noDraw_otherPasses I P st _) trivial) fun _ => ?_
    cases b5 with
    | none => trivial
    | some t => exact fun _ => trivial
theorem noDraw_send : NoDraw (I.send P st) := noDraw_bind (noDraw_nextBody I P st) fun _ => trivial
theorem noDraw_take (b : Body F) : NoDraw (I.take P st b) :=
  noDraw_bind (noDraw_accepts I P st b) fun _ => noDraw_ite
    (noDraw_ite trivial (noDraw_bind (noDraw_send I P _) fun _ => noDraw_ite trivial trivial)) trivial
end NoDraw

section Next
variable (I : Inputs F M) (P : Part F M) (st : RunState F M)
/-- The openings whose halves the next body holds. -/
def opens : List ℕ := (List.range I.total).filter fun x =>
  (Inputs.halvesOf st true).length ≤ x ∧ x ≤ (Inputs.halvesOf st false).length
/-- The state with a body that holds the halves `hs` alone. -/
def withHalves (hs : List (Opening .commit)) : RunState F M := { st with mine := st.mine ++ [⟨none, hs, none, none, none⟩] }
/-- The halves of the next body. -/
def newHalves : List (Opening .commit) := (opens I st).foldl (fun acc x => acc ++ [I.myHalf P (withHalves st acc) x]) []
/-- The next body holds a coin. -/
def SendsCoin : Prop := (Inputs.halvesOf st false).length = I.total ∧
  (Inputs.halvesOf st true).length + (opens I st).length = I.total ∧ Inputs.coinsOut st < 5 ∧
  (Inputs.coinsOut st = 0 ∨ Inputs.coinsOut st ≤ (Inputs.levelsIn st).length)
/-- The next body holds a level. -/
def SendsLevel : Prop := Inputs.levelsOut st < 5 ∧ Inputs.levelsOut st + 1 ≤ (Inputs.coinsIn st).length
/-- The next body holds the end. -/
def SendsEnd : Prop := ¬ (st.mine.filterMap (·.fin)).length > 0 ∧ (Inputs.levelsIn st).length = 5 ∧ st.theirs ≠ [] ∧
  Inputs.levelsOut st + (if SendsLevel st then 1 else 0) = 5
/-- A count modulo five as a place. -/
def five (k : ℕ) : Fin 5 := ⟨k % 5, Nat.mod_lt _ (by norm_num)⟩
/-- The next body without its end. -/
def plain : Body F :=
  ⟨if st.mine = [] then some (ev o (I.firstPart P st)) else none, newHalves I P st,
    if SendsCoin I st then some (shown ((I.seedD I.sid).coins I.other) (five (Inputs.coinsOut st)),
      (Inputs.otherFromPart P).2 (five (Inputs.coinsOut st))) else none,
    if SendsLevel st then some (ev o (I.myLevel P (withHalves st (newHalves I P st)) (five (Inputs.levelsOut st)))) else none,
    none⟩
/-- The end of signer `i` on a transcript `T` and the body `b` that carries it. -/
def endOf (i : Signer) (T : List B64 × List (Body F)) (b : Body F) : B32 :=
  o (.mac (I.seedC I.sid).exchangeMac (.fin i (T.1, T.2 ++ [b])))
/-- The next body. -/
def next : Body F := { plain o I P st with
  fin := if SendsEnd st then some (endOf o I I.me (I.transcript (ev o (I.digests P)) st.mine st.theirs) (plain o I P st))
    else none }

theorem ev_nextBody : ev o (I.nextBody P st) = next o I P st := by
  have e1 : ev o (if st.mine = [] then some <$> I.firstPart P st else pure none) = (plain o I P st).first := by
    rw [ev_ite]; simp only [ev_map, ev_pure, plain]
  have e2 : ev o (if Inputs.levelsOut st < 5 ∧ Inputs.levelsOut st + 1 ≤ (Inputs.coinsIn st).length then
      some <$> I.myLevel P (withHalves st (newHalves I P st)) (five (Inputs.levelsOut st)) else pure none) =
      (plain o I P st).level := by
    rw [ev_ite]; simp only [ev_map, ev_pure, plain, SendsLevel]
    congr
  have e3 : ((plain o I P st).level.isSome = true) = SendsLevel st := by
    simp only [plain]; split <;> simp [*]
  unfold Inputs.nextBody
  simp only [ev_bind]
  rw [e1]
  erw [e2]
  have e4 : (if (Inputs.halvesOf st false).length = I.total ∧
      (Inputs.halvesOf st true).length + (opens I st).length = I.total ∧ Inputs.coinsOut st < 5 ∧
      (Inputs.coinsOut st = 0 ∨ Inputs.coinsOut st ≤ (Inputs.levelsIn st).length) then
      some (shown ((I.seedD I.sid).coins I.other) (five (Inputs.coinsOut st)),
        (Inputs.otherFromPart P).2 (five (Inputs.coinsOut st))) else none) = (plain o I P st).coin := by
    simp only [plain, SendsCoin]; congr
  erw [e4]
  rw [ev_ite]
  by_cases h : SendsEnd st
  · rw [if_pos (by simpa only [SendsEnd, e3] using h)]
    simp only [ev_bind, ev_pure, ev_ask', next, if_pos h]
    rfl
  · rw [if_neg (by simpa only [SendsEnd, e3] using h)]
    simp only [ev_pure, next, if_neg h]
    rfl

/-- The test of a body received, in closed form. -/
def Takes (b : Body F) : Prop :=
  (b.first.isSome ∨ b.halves ≠ [] ∨ b.coin.isSome ∨ b.level.isSome ∨ b.fin.isSome) ∧
  (b.first = none → st.theirs ≠ []) ∧
  (∀ x, b.first = some x → st.theirs = [] ∧ x.1 = (ev o (I.firstPart P st)).1 ∧
    (if I.me = 0 then Check.Field.test F (ev o (I.firstPart P st)).2 x.2 else Check.Field.test F x.2 (ev o (I.firstPart P st)).2)) ∧
  (Inputs.halvesOf st false).length + b.halves.length ≤ I.total ∧
  (∀ x, b.coin = some x → (Inputs.coinsIn st).length < 5 ∧
    (if (Inputs.coinsIn st).length = 0 then (Inputs.halvesOf st false).length + b.halves.length = I.total
      else (Inputs.coinsIn st).length ≤ Inputs.levelsOut st ∧ ∀ i, x.1 ≠ F.nd i) ∧
    x.2 = ((I.seedD I.sid).coinKeys I.me).1 * x.1 + ((I.seedD I.sid).coinKeys I.me).2 (five (Inputs.coinsIn st).length)) ∧
  (∀ lv, b.level = some lv → (Inputs.levelsIn st).length < 5 ∧ (Inputs.levelsIn st).length + 1 ≤ Inputs.coinsOut st ∧
    ((Inputs.levelsIn st).length = 4 → ev o (I.otherPasses P st (Inputs.levelsIn st ++ [lv])))) ∧
  (∀ t, b.fin = some t → st.theirs.filterMap (·.fin) = [] ∧
    t = endOf o I I.other (I.transcript (ev o (I.digests P)) st.mine st.theirs) { b with fin := none })

theorem ev_accepts (b : Body F) : ev o (I.accepts P st b) ↔ Takes o I P st b := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  unfold Inputs.accepts Takes
  simp only [ev_bind]
  rcases b1 with _ | ⟨x1, x2⟩ <;> rcases b3 with _ | ⟨y1, y2⟩ <;> rcases b4 with _ | lv <;> rcases b5 with _ | t <;>
    simp [ev_ite, endOf, five]

theorem ev_send : ev o (I.send P st) = (next o I P st, { st with mine := st.mine ++ [next o I P st] }) := by
  unfold Inputs.send
  simp only [ev_bind, ev_pure, ev_nextBody]

/-- The state once the body `b` is taken. -/
def took (b : Body F) : RunState F M := { st with theirs := st.theirs ++ [b] }
/-- The state once the body `b` is sent. -/
def sent (b : Body F) : RunState F M := { st with mine := st.mine ++ [b] }

theorem ev_take_refused {b : Body F} (h : ¬ Takes o I P st b) : ev o (I.take P st b) = (none, { st with failed := true }) := by
  unfold Inputs.take
  simp only [ev_bind, ev_ite, ev_accepts, h, if_false, ev_pure]
theorem ev_take_last {b : Body F} (h : Takes o I P st b) (hf : st.mine.filterMap (·.fin) ≠ []) :
    ev o (I.take P st b) = (some (none, decide (took st b).delivered), took st b) := by
  unfold Inputs.take
  simp only [ev_bind, ev_ite, ev_accepts, h, if_true, ev_pure, hf, ne_eq, not_false_eq_true, took]
  rfl
theorem ev_take_answer {b : Body F} (h : Takes o I P st b) (hf : st.mine.filterMap (·.fin) = [])
    (hn : next o I P (took st b) ≠ ⟨none, [], none, none, none⟩) :
    ev o (I.take P st b) = (some (some (next o I P (took st b)), decide (sent (took st b) (next o I P (took st b))).delivered),
      sent (took st b) (next o I P (took st b))) := by
  unfold Inputs.take
  simp only [ev_bind, ev_ite, ev_accepts, h, if_true, ev_pure, hf, ne_eq, not_true_eq_false, if_false, ev_send]
  rw [if_neg fun e => hn e.1]
  rfl
end Next
end Nunatak.Engine.Delivery
