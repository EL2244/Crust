import Refine.Nunatak.Proof.Signer.Codes
import Refine.Nunatak.Proof.Signer.Next
import Refine.Nunatak.Proof.Signer.Reader
/-! # The crate's checks against the model's signer and the byte game -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer} {own : Bytes}
variable {b : Body gfField}

theorem accepts_iff : val S.ans (I.accepts P st b) ↔
    (b.first.isSome ∨ b.halves ≠ [] ∨ b.coin.isSome ∨ b.level.isSome ∨ b.fin.isSome) ∧
    ((b.first = none → st.theirs ≠ []) ∧ ∀ y ∈ b.first, st.theirs = [] ∧ y.1 = (val S.ans (I.firstPart P st)).1 ∧
      if I.me = 0 then Check.test (val S.ans (I.firstPart P st)).2 y.2 else Check.test y.2 (val S.ans (I.firstPart P st)).2) ∧
    theirsN st + b.halves.length ≤ I.total ∧
    (∀ y ∈ b.coin, (coinsIn st).length < 5 ∧ (if (coinsIn st).length = 0 then theirsN st + b.halves.length = I.total
      else (coinsIn st).length ≤ levelsOut st ∧ ∀ i, y.1 ≠ gfNode i) ∧
      y.2 = ((I.seedD I.sid).coinKeys I.me).1 * y.1 + ((I.seedD I.sid).coinKeys I.me).2 (.ofNat 5 (coinsIn st).length)) ∧
    (∀ v ∈ b.level, (levelsIn st).length < 5 ∧ (levelsIn st).length + 1 ≤ coinsOut st ∧
      ((levelsIn st).length = 4 → val S.ans (I.otherPasses P st (levelsIn st ++ [v])))) ∧
    ∀ t ∈ b.fin, ¬ Ended st.theirs ∧ t = S.ans (.mac (I.seedC I.sid).exchangeMac (.fin I.other
      ((I.transcript (val S.ans (I.digests P)) st.mine st.theirs).1,
        (I.transcript (val S.ans (I.digests P)) st.mine st.theirs).2 ++ [{ b with fin := none }]))) := by
  obtain ⟨f, hs, c, l, t⟩ := b
  have pass (v) : val S.ans (if (levelsIn st).length = 4 then I.otherPasses P st (levelsIn st ++ [v]) else pure True) ↔
      ((levelsIn st).length = 4 → val S.ans (I.otherPasses P st (levelsIn st ++ [v]))) := by split <;> simp [*]
  cases l <;> cases t <;>
    simp only [Inputs.accepts, val_bind, val_pure, val_ask, pass, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq,
      false_imp_iff, implies_true, Ended, not_not] <;>
    refine and_congr Iff.rfl (and_congr ?_ (and_congr Iff.rfl (and_congr ?_ Iff.rfl))) <;>
    first
      | (cases f <;> simp only [reduceCtorEq, false_imp_iff, true_and, and_true, implies_true, Option.some.injEq, forall_eq',
          forall_const] <;> exact Iff.rfl)
      | (cases c <;> simp only [reduceCtorEq, false_imp_iff, implies_true, Option.some.injEq, forall_eq'] <;> exact Iff.rfl)
theorem take_val : val S.ans (I.take P st b) = if val S.ans (I.accepts P st b) then
    if Ended st.mine then (some (none, decide (RunState.delivered { st with theirs := st.theirs ++ [b] })),
      { st with theirs := st.theirs ++ [b] })
    else
      let out := val S.ans (I.nextBody P { st with theirs := st.theirs ++ [b] })
      let st' : St := { st with theirs := st.theirs ++ [b], mine := st.mine ++ [out] }
      if out = ⟨none, [], none, none, none⟩ ∧ ¬ st'.delivered then (none, { st with theirs := st.theirs ++ [b], failed := true })
      else (some (some out, decide st'.delivered), st')
    else (none, { st with failed := true }) := by
  unfold Inputs.take Inputs.send Ended
  rw [val_bind]
  split
  · dsimp only
    split
    · rfl
    · rw [val_bind, val_bind, val_pure]
      dsimp only
      split <;> rfl
  · rfl
theorem bare_iff : Bare b ↔ b = ⟨none, [], none, none, none⟩ := by
  obtain ⟨f, hs, c, l, t⟩ := b
  simp [Bare]
theorem took_halves (m : Bool) : halvesOf { st with theirs := st.theirs ++ [b] } m =
    halvesOf st m ++ if m then [] else b.halves := by cases m <;> simp [halvesOf]
theorem took_coins : coinsIn { st with theirs := st.theirs ++ [b] } = coinsIn st ++ b.coin.toList := by
  cases h : b.coin <;> simp [coinsIn, h]
theorem took_levels : levelsIn { st with theirs := st.theirs ++ [b] } = levelsIn st ++ b.level.toList := by
  cases h : b.level <;> simp [levelsIn, h]
/-- The counts of a signer that waits for a body. -/
theorem SignerAt.counts (h : SignerAt S I P st x) : theirsN st ≤ mineN st ∧ mineN st ≤ I.total ∧
    levelsOut st = (coinsIn st).length ∧ (coinsIn st).length ≤ 5 ∧ (0 < (coinsIn st).length → theirsN st = I.total) ∧
    (levelsIn st).length ≤ coinsOut st ∧ coinsOut st ≤ 5 := by
  obtain ⟨-, -, a, -, c⟩ := h.adding.counts
  obtain ⟨-, -, -, -, d, e, f, -⟩ := h.proving.counts
  refine ⟨a, c, h.begun.2, d.trans (min_le_left _ _), fun k => ?_, e, f⟩
  have := h.proving.prover
  split at this
  · have := h.begun.2; omega
  · exact this.1
/-- The counts that the checks read. -/
structure Turn (I : In) (st : St) : Prop where
  counts : theirsN st ≤ mineN st ∧ mineN st ≤ I.total ∧
    levelsOut st = (coinsIn st).length ∧ (coinsIn st).length ≤ 5 ∧ (0 < (coinsIn st).length → theirsN st = I.total) ∧
    (levelsIn st).length ≤ coinsOut st ∧ coinsOut st ≤ 5
  ended : Ended st.mine → levelsOut st = 5 ∧ (levelsIn st).length = 5 ∧ st.theirs ≠ []
  turn : ¬ st.delivered → st.mine.length + I.me.val = st.theirs.length + 1
  ok : I.rq.plan.Ok
theorem SignerAt.turn (h : SignerAt S I P st x) : Turn I st :=
  ⟨h.counts, h.linked.flags.2.2.2, fun live => h.linked.counts.2.2.2.resolve_right fun z => live z.1, h.fixed.plan.2⟩
theorem Turn.first (h : I.me = 1) (ok : I.rq.plan.Ok) : Turn I ⟨some P, [], [], false⟩ :=
  ⟨⟨le_rfl, Nat.zero_le _, rfl, Nat.zero_le _, fun x => absurd x (Nat.lt_irrefl 0), le_rfl, Nat.zero_le _⟩,
    fun e => (e rfl).elim, fun _ => by simp [h], ok⟩
/-- The checks of the crate up to its next body are those of accepts. -/
theorem checked_iff (h : Turn I st) : (Checked S I P st b ∧
    ¬ (0 < levelsOut st ∧ ∃ y ∈ (coinsIn st ++ b.coin.toList)[levelsOut st]?, ∃ i, y.1 = gfNode i) ∧
    ¬ (coinsIn st ++ b.coin.toList ≠ [] ∧ theirsN st + b.halves.length < I.total)) ↔ val S.ans (I.accepts P st b) := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, -, -⟩ := h.counts
  have at' : (coinsIn st ++ b.coin.toList)[levelsOut st]? = b.coin := by rw [c₃]; cases b.coin <;> simp
  rw [accepts_iff, at']
  constructor
  · rintro ⟨C, node, early⟩
    have n : theirsN st + b.halves.length ≤ I.total := by
      rcases Nat.eq_zero_or_pos b.halves.length with z | z
      · omega
      · have := C.halves (b.halves.length - 1) (by omega); omega
    refine ⟨?_, ⟨fun e z => ?_, fun y hy => ⟨?_, C.first y hy⟩⟩, n, fun y hy => ⟨(C.coin y hy).1.1, ?_, (C.coin y hy).2⟩,
      fun v hv => ⟨(C.level v hv).1.1, (C.level v hv).1.2, (C.level v hv).2⟩, C.fin⟩
    · by_contra z
      simp only [not_or, Option.not_isSome_iff_eq_none, not_not] at z
      exact C.some z
    · have := C.flag; simp [e, z] at this
    · have := C.flag; rw [Option.mem_def.1 hy] at this; simpa using this
    · split
      · have : ¬ theirsN st + b.halves.length < I.total := fun z => early ⟨by simp [Option.mem_def.1 hy], z⟩
        omega
      · exact ⟨c₃.ge, fun i z => node ⟨by omega, y, hy, i, z⟩⟩
  · rintro ⟨ne, ⟨f₁, f₂⟩, n, co, le, fi⟩
    refine ⟨⟨?_, fun y hy => (f₂ y hy).2, fun i hi => by omega, fun y hy => ⟨⟨(co y hy).1, ?_, c₃.ge⟩, (co y hy).2.2⟩,
      fun v hv => ⟨⟨(le v hv).1, (le v hv).2.1⟩, (le v hv).2.2⟩, fi, fun z => ?_⟩, ?_, ?_⟩
    · cases o : b.first with
      | none => simp [f₁ o]
      | some y => simp [(f₂ y o).1]
    · have := (co y hy).2.1
      split at this
      · omega
      · have := c₅ (by omega); omega
    · simp [z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2] at ne
    · rintro ⟨k, y, hy, i, z⟩
      have := (co y hy).2.1
      rw [if_neg (by omega)] at this
      exact this.2 i z
    · rintro ⟨k, z⟩
      rcases Nat.eq_zero_or_pos (coinsIn st).length with w | w
      · cases o : b.coin with
        | none => exact k (by simp [o, List.length_eq_zero_iff.1 w])
        | some y => have := (co y o).2.1; rw [if_pos w] at this; omega
      · have := c₅ w; omega
/-- Once the signer has ended, the body that it takes is the other's end, and nothing is left to send. -/
theorem ended_bare (h : Turn I st) (e : Ended st.mine) (a : val S.ans (I.accepts P st b)) :
    Bare (val S.ans (I.nextBody P { st with theirs := st.theirs ++ [b] })) ∧
      RunState.delivered { st with theirs := st.theirs ++ [b] } := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩ := h.counts
  obtain ⟨l₁, l₂, l₃⟩ := h.ended e
  obtain ⟨ne, ⟨-, f₂⟩, n, co, le, -⟩ := accepts_iff.1 a
  have t := c₅ (by omega)
  have b₁ : b.first = none := Option.eq_none_iff_forall_not_mem.2 fun y hy => l₃ (f₂ y hy).1
  have b₂ : b.halves = [] := List.length_eq_zero_iff.1 (by omega)
  have b₃ : b.coin = none := Option.eq_none_iff_forall_not_mem.2 fun y hy => by have := (co y hy).1; omega
  have b₄ : b.level = none := Option.eq_none_iff_forall_not_mem.2 fun y hy => by have := (le y hy).1; omega
  obtain ⟨y, b₅⟩ : ∃ y, b.fin = some y := by simpa [b₁, b₂, b₃, b₄, Option.isSome_iff_exists] using ne
  refine ⟨?_, e, by simp [b₅]⟩
  rw [nextBody_with]
  have v := view_withHalves (I := I) (P := P) (st := { st with theirs := st.theirs ++ [b] })
  have d₁ : coinsOut (withHalves I P { st with theirs := st.theirs ++ [b] }) = coinsOut st := congrArg Seen.shown v
  have d₂ : levelsOut (withHalves I P { st with theirs := st.theirs ++ [b] }) = levelsOut st := congrArg Seen.sent v
  refine ⟨if_neg (fun z : st.mine = [] => e (by rw [z]; rfl)), List.length_eq_zero_iff.1 (nextHalves_length.trans ?_),
    if_neg (by rw [d₁]; omega), if_neg (by rw [d₂]; omega), if_neg fun z => z.1 e⟩
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro o ho
  have : mineN { st with theirs := st.theirs ++ [b] } = mineN st := rfl
  simp only [List.mem_range, decide_eq_true_eq] at ho ⊢
  omega
theorem reply_took : reply S I P { st with theirs := st.theirs ++ [b] } =
    if 0 < levelsOut st ∧ ∃ y ∈ (coinsIn st ++ b.coin.toList)[levelsOut st]?, ∃ i, y.1 = gfNode i then .error .Malformed
    else if coinsIn st ++ b.coin.toList ≠ [] ∧ theirsN st + b.halves.length < I.total then .error .Order
    else if Bare (val S.ans (I.nextBody P { st with theirs := st.theirs ++ [b] })) then
      if RunState.delivered { st with theirs := st.theirs ++ [b] } then .ok none else .error .Order
    else .ok (some (val S.ans (I.nextBody P { st with theirs := st.theirs ++ [b] }))) := by
  have t : theirsN { st with theirs := st.theirs ++ [b] } = theirsN st + b.halves.length := by
    simp [theirsN, took_halves]
  unfold reply
  rw [took_coins, t]; rfl
/-- The checks and the reply of the crate on a body, against Inputs.take. -/
theorem checked_take (h : Turn I st) (out) :
    (Checked S I P st b ∧ reply S I P { st with theirs := st.theirs ++ [b] } = .ok out) ↔ ∃ d, val S.ans (I.take P st b) =
      (some (out, d), { st with theirs := st.theirs ++ [b], mine := st.mine ++ out.toList }) := by
  rw [reply_took, take_val]
  by_cases a : val S.ans (I.accepts P st b)
  · obtain ⟨C, n₁, n₂⟩ := (checked_iff h).2 a
    rw [if_neg n₁, if_neg n₂, if_pos a]
    by_cases e : Ended st.mine
    · obtain ⟨u, v⟩ := ended_bare h e a
      rw [if_pos u, if_pos v, if_pos e]
      constructor
      · rintro ⟨-, w⟩; cases w; exact ⟨decide (RunState.delivered { st with theirs := st.theirs ++ [b] }), by simp⟩
      · rintro ⟨d, w⟩; cases (Prod.mk.inj (Option.some.inj (Prod.mk.inj w).1)).1; exact ⟨C, rfl⟩
    · rw [if_neg e]
      dsimp only
      by_cases u : Bare (val S.ans (I.nextBody P { st with theirs := st.theirs ++ [b] }))
      · rw [if_pos u, if_neg (fun v : RunState.delivered { st with theirs := st.theirs ++ [b] } => e v.1), if_pos ⟨bare_iff.1 u, fun v => e (by
          have := v.1; rw [bare_iff.1 u] at this; simpa [Ended] using this)⟩]
        exact ⟨fun w => (nomatch w.2), fun ⟨_, w⟩ => (nomatch (Prod.mk.inj w).1)⟩
      · rw [if_neg u, if_neg fun v => u (bare_iff.2 v.1)]
        constructor
        · rintro ⟨-, w⟩; cases w; exact ⟨_, rfl⟩
        · rintro ⟨d, w⟩; cases (Prod.mk.inj (Option.some.inj (Prod.mk.inj w).1)).1; exact ⟨C, rfl⟩
  · rw [if_neg a]
    refine ⟨fun ⟨C, w⟩ => (a ((checked_iff h).1 ⟨C, fun n => ?_, fun n => ?_⟩)).elim, fun ⟨_, w⟩ => (nomatch (Prod.mk.inj w).1)⟩
    · rw [if_pos n] at w; cases w
    · split at w
      · cases w
      · cases w
theorem takes_turn (h : Turn I st) (y : Bytes) (b out) :
    ((readBody S I P st).run' y = .ok b ∧ reply S I P { st with theirs := st.theirs ++ [b] } = .ok out) ↔
    bodyAt I.rq.plan (atTheirs I st) y = some b ∧ ∃ d, val S.ans (I.take P st b) =
      (some (out, d), { st with theirs := st.theirs ++ [b], mine := st.mine ++ out.toList }) := by
  rw [readBody_iff, and_assoc, checked_take h out]
theorem takes : Takes := fun _ _ _ _ _ y h _ b out => takes_turn h.turn y b out
theorem take_some {out d} (h : val S.ans (I.take P st b) = (some (out, d), st')) :
    st' = { st with theirs := st.theirs ++ [b], mine := st.mine ++ out.toList } ∧ d = decide st'.delivered := by
  rw [take_val] at h
  dsimp only at h
  split_ifs at h
  · cases h; simp
  · cases h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-! ## The byte game -/

theorem weave_left {α : Type} (l l' : List α) (a : α) (h : l.length = l'.length) :
    Wire.weave (l ++ [a]) l' = Wire.weave l l' ++ [a] := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons => cases h
  | cons u l ih => cases l' with
    | nil => cases h
    | cons v l' => simp only [List.cons_append, Wire.weave, ih l' (Nat.succ.inj h)]
theorem weave_right {α : Type} (l l' : List α) (a : α) (h : l.length = l'.length + 1) :
    Wire.weave l (l' ++ [a]) = Wire.weave l l' ++ [a] := by
  induction l' generalizing l with
  | nil => match l, h with
    | [_], _ => rfl
  | cons v l' ih => cases l with
    | nil => cases h
    | cons u l => simp only [List.cons_append, Wire.weave, ih l (Nat.succ.inj h)]
theorem bodies_snoc {L} (C : Wire.Code gfField etaMac L) (p i) (l : List (Body gfField)) (b) :
    C.bodies p i (l ++ [b]) = C.bodies p i l ++ [C.enc p i (Wire.placeAfter l) b] := by
  unfold Wire.Code.bodies
  rw [List.mapIdx_concat, List.take_left']
  · congr 1
    exact List.ext_getElem (by simp) fun j h _ => by
      simp only [List.getElem_mapIdx]; rw [List.take_append_of_le_length (by simp at h; omega)]
  · rfl
theorem bodies_length {L} (C : Wire.Code gfField etaMac L) (p i) (l : List (Body gfField)) : (C.bodies p i l).length = l.length :=
  List.length_mapIdx
theorem transcript_link {L} (C : Wire.Code gfField etaMac L) : C.transcript (linkAt S I P st) =
    (List.ofFn (val S.ans (I.digests P))).flatMap C.dig ++ (if I.me = 0 then
      Wire.weave (C.bodies I.rq.plan I.me st.mine) (C.bodies I.rq.plan (1 - I.me) st.theirs)
      else Wire.weave (C.bodies I.rq.plan (1 - I.me) st.theirs) (C.bodies I.rq.plan I.me st.mine)).flatten := rfl
/-- While the signers take turns, the crate's transcript is the byte game's. -/
theorem told_eq (h : Coded) (n : ℕ) : ∀ st : St, st.mine.length + st.theirs.length = n →
    (st.mine.length + I.me.val = st.theirs.length ∨ st.mine.length + I.me.val = st.theirs.length + 1) →
    told S I P st = (crateCode h).transcript (linkAt S I P st) := by
  have me : I.me = 0 ∧ I.me.val = 0 ∨ I.me ≠ 0 ∧ I.me.val = 1 := by generalize I.me = i; revert i; decide
  induction n with
  | zero =>
    rintro ⟨p, m, t, f⟩ e -
    obtain ⟨rfl, rfl⟩ : m = [] ∧ t = [] := by simpa using e
    simp [told, transcriptBytes, Inputs.transcript, interleave, Wire.Code.transcript, Wire.Code.bodies, Wire.weave, linkAt,
      crateCode]
  | succ n ih =>
    rintro ⟨p, m, t, f⟩ e (turn | turn) <;> dsimp only at e turn
    · obtain ⟨t, b, rfl⟩ : ∃ t' b, t = t' ++ [b] := by
        rcases List.eq_nil_or_concat t with rfl | ⟨t, b, rfl⟩
        · simp only [List.length_nil] at e turn; omega
        · exact ⟨t, b, by simp⟩
      simp only [List.length_append, List.length_singleton] at e turn
      rw [told_take (st := ⟨p, m, t, f⟩) b turn, ih ⟨p, m, t, f⟩ (by dsimp only; omega) (.inr turn)]
      rw [transcript_link, transcript_link, bodies_snoc]
      dsimp only
      rcases me with ⟨a, c⟩ | ⟨a, c⟩
      · rw [if_pos a, if_pos a, weave_right _ _ _ (by simp only [bodies_length]; omega)]
        simp only [List.flatten_append, List.flatten_singleton, List.append_assoc]; rfl
      · rw [if_neg a, if_neg a, weave_left _ _ _ (by simp only [bodies_length]; omega)]
        simp only [List.flatten_append, List.flatten_singleton, List.append_assoc]; rfl
    · obtain ⟨m, b, rfl⟩ : ∃ m' b, m = m' ++ [b] := by
        rcases List.eq_nil_or_concat m with rfl | ⟨m, b, rfl⟩
        · have := I.me.isLt; simp only [List.length_nil] at e turn; omega
        · exact ⟨m, b, by simp⟩
      simp only [List.length_append, List.length_singleton] at e turn
      rw [told_send (st := ⟨p, m, t, f⟩) b (by dsimp only; omega),
        ih ⟨p, m, t, f⟩ (by dsimp only; omega) (.inl (by dsimp only; omega))]
      rw [transcript_link, transcript_link, bodies_snoc]
      dsimp only
      rcases me with ⟨a, c⟩ | ⟨a, c⟩
      · rw [if_pos a, if_pos a, weave_left _ _ _ (by simp only [bodies_length]; omega)]
        simp only [List.flatten_append, List.flatten_singleton, List.append_assoc]; rfl
      · rw [if_neg a, if_neg a, weave_right _ _ _ (by simp only [bodies_length]; omega)]
        simp only [List.flatten_append, List.flatten_singleton, List.append_assoc]; rfl
theorem addPad_eq {L : ℕ} (y : Bytes) (pad : Fin L → Fin 256) (f : ℕ → Fin 256) (h : ∀ j : Fin L, f j.val = pad j)
    (l : y.length ≤ L) : Wire.addPad y pad = xorWith y (Mldsa.read f 0 y.length) := by
  unfold Wire.addPad xorWith
  refine List.ext_getElem (by simp [Mldsa.read, l]) fun j a _ => ?_
  simp only [List.getElem_zipWith, List.getElem_ofFn, ← h]
  simp [Mldsa.read]; rfl
variable {gh pads}
theorem padOf_eq (k : Links S I gh pads) (i : Signer) {n : ℕ} (hn : n ≤ 1024) (T y : Bytes) (l : y.length ≤ padLen) :
    Wire.addPad y (pads (gh (.name I.sid T)) i (Wire.toIndex n)) = xorWith y (padOf S I i n T y.length) := by
  unfold padOf
  rw [k.padName]
  refine addPad_eq y _ _ (fun j => ?_) l
  rw [← k.pad, show (Wire.toIndex n).val = n from min_eq_left hn]
theorem step_eq {y m} (l : st.theirs.length < 1024) (u : unwrap S I I.other st.theirs.length (told S I P st) y = .ok m) :
    step S I P st y = (readBody S I P st).run' m >>= fun b => reply S I P { st with theirs := st.theirs ++ [b] } >>= fun out =>
      .ok (out.map fun b' => (sent S I P { st with theirs := st.theirs ++ [b] } b').1,
        { st with theirs := st.theirs ++ [b], mine := st.mine ++ out.toList }) := by
  unfold step
  rw [if_neg (by omega), u]
  refine congrArg ((readBody S I P st).run' m >>= ·) (funext fun b => congrArg (_ >>= ·) (funext fun out => ?_))
  cases out
  · simp only [Option.toList_none, List.append_nil]; rfl
  · rfl
theorem wired_turn (h : Coded) {gh pads} (k : Links S I gh pads) (y : Bytes) (a : Turn I st) (live : ¬ st.delivered) :
    let hash (y : Wire.Hash) : Prog Empty (fun e => e.elim) y.Reply := pure (gh y)
    let pad (s i n) : Prog Empty (fun e => e.elim) (Fin (padLen) → Fin 256) := pure (pads s i n)
    ∃ o, Wire.unwrap (crateCode h) hash (I.seedC I.sid).exchangeMac pad (linkAt S I P st) y = pure o ∧ match o with
      | none => ∃ e, step S I P st y = .error e
      | some b => match val S.ans (I.take P st b) with
        | (none, _) => ∃ e, step S I P st y = .error e
        | (some (out, d), st') => d = decide st'.delivered ∧ step S I P st y =
            .ok (out.map fun b' => (sent S I P { st with theirs := st.theirs ++ [b] } b').1, st') := by
  intro hash pad
  set key := (I.seedC I.sid).exchangeMac with hkey
  have turn := a.turn live
  have T := told_eq (S := S) (I := I) (P := P) h _ st rfl (.inr turn)
  unfold Wire.unwrap
  by_cases c₁ : st.theirs.length < 1024
  swap
  · exact ⟨none, if_neg fun z => c₁ z.1, .Order, by unfold step; rw [if_pos (by omega)]; rfl⟩
  by_cases c₂ : y.length < 32
  · refine ⟨none, if_neg fun z => by omega, .Malformed, ?_⟩
    unfold step unwrap; rw [if_neg (by omega), if_pos c₂]; rfl
  by_cases l : y.length ≤ padLen
  swap
  · refine ⟨none, if_neg fun z => l z.2.2, ?_⟩
    cases w : unwrap S I I.other st.theirs.length (told S I P st) y with
    | error e => exact ⟨e, by unfold step; rw [if_neg (by omega), w]; rfl⟩
    | ok m =>
      rw [step_eq c₁ w]
      cases r : (readBody S I P st).run' m with
      | error e => exact ⟨e, rfl⟩
      | ok b =>
        have := (readBody_bytes a.ok r).2.2
        unfold unwrap at w
        rw [if_neg c₂] at w
        split at w
        · cases w
        · cases w
          simp [xorWith, padOf, Mldsa.read] at this
          unfold padLen at l
          omega
  rw [if_pos ⟨c₁, by omega, l⟩]
  refine ⟨_, rfl, ?_⟩
  show match (if (Wire.addPad y (pads (gh (.name I.sid _)) I.other (Wire.toIndex st.theirs.length))).drop _ =
    List.ofFn (gh (.mac key I.other (_ ++ (Wire.addPad y (pads (gh (.name I.sid _)) I.other (Wire.toIndex st.theirs.length))).take _)))
    then bodyAt I.rq.plan (atTheirs I st) ((Wire.addPad y (pads (gh (.name I.sid _)) I.other
      (Wire.toIndex st.theirs.length))).take _) else none : Option (Body gfField)) with | none => _ | some b => _
  rw [← T, ← k.mac, padOf_eq k I.other c₁.le _ y l]
  generalize hz : xorWith y (padOf S I I.other st.theirs.length (told S I P st) y.length) = z
  by_cases c₃ : z.drop (y.length - 32) = bodyMac S I I.other (told S I P st) (z.take (y.length - 32))
  swap
  · rw [if_neg (by exact c₃)]
    refine ⟨.Mac, ?_⟩
    unfold step unwrap; rw [if_neg (by omega), if_neg c₂, hz, if_pos c₃]; rfl
  rw [if_pos (by exact c₃)]
  have E := step_eq (y := y) (m := z.take (y.length - 32)) c₁ (by unfold unwrap; rw [if_neg c₂, hz, if_neg (not_not.2 c₃)])
  have fails (no : ∀ b out, ¬ ((readBody S I P st).run' (z.take (y.length - 32)) = .ok b ∧
      reply S I P { st with theirs := st.theirs ++ [b] } = .ok out)) : ∃ e, step S I P st y = .error e := by
    rw [E]
    cases r : (readBody S I P st).run' (z.take (y.length - 32)) with
    | error e => exact ⟨e, rfl⟩
    | ok b =>
      cases o : reply S I P { st with theirs := st.theirs ++ [b] } with
      | error e => exact ⟨e, by show (reply S I P _ >>= _) = _; rw [o]; rfl⟩
      | ok out => exact (no b out ⟨r, o⟩).elim
  cases d : bodyAt I.rq.plan (atTheirs I st) (z.take (y.length - 32)) with
  | none => exact fails fun b out w => by have := ((takes_turn (S := S) (P := P) a _ b out).1 w).1; rw [d] at this; cases this
  | some b =>
    dsimp only
    rcases v : val S.ans (I.take P st b) with ⟨_ | ⟨out, dl⟩, st'⟩
    · refine fails fun b' out w => ?_
      obtain ⟨u, _, u'⟩ := (takes_turn (S := S) (P := P) a _ b' out).1 w
      obtain rfl : b = b' := Option.some.inj (d.symm.trans u)
      rw [v] at u'; cases (Prod.mk.inj u').1
    · obtain ⟨rfl, e⟩ := take_some v
      obtain ⟨r, o⟩ := (takes_turn (S := S) (P := P) a _ b out).2 ⟨d, dl, v⟩
      refine ⟨e, ?_⟩
      rw [E, r]
      show (reply S I P _ >>= _) = _
      rw [o]; rfl

theorem wired : Wired := by
  intro h S I P st gh pads k hash pad key
  refine ⟨fun b turn n l => ?_, fun x y a live => wired_turn h k y a.turn live⟩
  have T := told_eq (S := S) (I := I) (P := P) h _ st rfl (.inl turn)
  have len (m : Bytes) : (m ++ bodyMac S I I.me (told S I P st) m).length = m.length + 32 := by simp [bodyMac]
  have : (sent S I P st b).1.length = (bodyBytes gfEnc I.rq.plan (atMine I st) b).length + 32 := by
    simp [sent, wrap, xorWith, padOf, Mldsa.read, bodyMac]
  refine congrArg Prog.ret ?_
  show Wire.addPad (_ ++ List.ofFn (gh (.mac key I.me (_ ++ _)))) (pads (gh (.name I.sid _)) I.me (Wire.toIndex _)) = _
  rw [← T, ← k.mac]
  exact ((padOf_eq k I.me n _ _ ((len _).trans_le (this ▸ l))).trans (by rw [len]; rfl))

end Refine.Nunatak.Engine.Exchange
