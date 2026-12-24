import Refine.Nunatak.Proof.Signer.Read
import Refine.Nunatak.Proof.Signer.Next
import Refine.Nunatak.Proof.Signer.Seal
/-! # Signer::write -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open nunatak.engine

variable (S I P st) in
/-- A signer that is to answer in the state st, with the halves hs formed. -/
structure Pending (x : nunatak.engine.Signer) (mine : List (alloc.vec.Vec U64)) (hs : List (Opening .commit)) : Prop where
  core : CoreAt S I P { view st with mine := (view st).mine ++ hs } x
  halves : IsHalves I.rq.plan (mineN st) mine hs ∧ mineN st + hs.length = max (mineN st) (theirsN st)
  begun : theirsN st = I.total → x.prover.isSome
  told : bytes x.transcript.val = told S I P st ∧
    x.transcript.val.length ≤ 384 + 2 ^ 19 * (st.mine.length + st.theirs.length)
  normal : NormalRun I.rq.plan (I.transcript 0 st.mine st.theirs).2
  counts : x.count_sent.val = st.mine.length ∧ x.count_got.val = st.theirs.length ∧ st.theirs.length ≤ 1024
  flags : x.swapped = decide (st.theirs ≠ []) ∧ x.ended = decide (Ended st.mine) ∧ x.peer_ended = decide (Ended st.theirs) ∧
    (Ended st.mine → levelsOut st = 5 ∧ (levelsIn st).length = 5 ∧ st.theirs ≠ [])
  turn : st.mine.length + I.me.val = st.theirs.length
  run : st.part = some P ∧ st.failed = false
variable (S I P st) in
/-- The end of write. -/
def Wrote (x : nunatak.engine.Signer) (r : core.result.Result (alloc.vec.Vec U8) Abort) (x' : nunatak.engine.Signer) : Prop :=
  x'.failed = x.failed ∧ match reply S I P st with
    | .error e => r = .Err e ∨ e = .Order ∧ (x'.ended && x'.peer_ended) = false ∧ ∃ z, r = .Ok z ∧ z.val.length = 5
    | .ok none => x'.tags = x.tags ∧ SignerAt S I P st { x' with failed := false } ∧ ∃ z, r = .Ok z ∧ z.val.length = 5
    | .ok (some b) => x'.tags = x.tags ∧ SignerAt S I P (sent S I P st b).2 { x' with failed := false } ∧
        ∃ z, r = .Ok z ∧ z.val.length ≠ 5 ∧ bytes z.val = (sent S I P st b).1
theorem IsHalves.bytes {p o v hs} (h : IsHalves p o v hs) : (v.flatMap fun w => w.val.flatMap fun z => le 8 z.val) =
    hs.zipIdx.flatMap fun g => halfBytes p (o + g.2) g.1 := by
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  refine List.ext_getElem (by simp [h.1]) fun i a b => ?_
  simp only [List.length_map] at a
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  exact (h.2 i _ (List.getElem?_eq_getElem a) _ (List.getElem?_eq_getElem (h.1 ▸ a))).2
theorem total_le : I.total ≤ 31 ∧ 15 ≤ I.total := by
  unfold Nunatak.Engine.Inputs.total Nunatak.Engine.Inputs.nonceOpenings; split <;> omega
theorem IsHalves.short {o v hs} (ok : I.rq.plan.Ok) (h : IsHalves I.rq.plan o v hs) : ∀ w ∈ v, w.val.length ≤ 2 ^ 11 := by
  intro w hw
  obtain ⟨i, l, rfl⟩ := List.getElem_of_mem hw
  rw [(h.2 i _ (List.getElem?_eq_getElem l) _ (List.getElem?_eq_getElem (h.1 ▸ l))).1, halfWords]
  have a := ok.1; have b := ok.2.2.1
  cases sideAt I.rq.plan (o + i) <;> simp only [Nunatak.Engine.Plan.items, itemWords, cap, Side.coords] at * <;> omega
theorem ended_snoc {l : List (Body gfField)} {b} : Ended (l ++ [b]) ↔ Ended l ∨ b.fin.isSome := by
  unfold Ended; cases h : b.fin <;> simp [List.filterMap_append, h]
theorem delivered_iff : st.delivered ↔ Ended st.mine ∧ Ended st.theirs := Iff.rfl
/-- A body is its parts before the end, then the end. -/
theorem bodyBytes_parts (p a) (b : Body gfField) : bodyBytes gfEnc p a b =
    flag b.first.isSome ++ (b.first.elim [] fun x => gfEnc x.1 ++ gfEnc x.2.1 ++ gfEnc x.2.2) ++ [.ofNat 256 b.halves.length] ++
    (b.halves.zipIdx.flatMap fun h => halfBytes p (a.halves + h.2) h.1) ++ coinBytes b.coin ++
    levelBytes (a.count a.levels) b.level ++ flag b.fin.isSome ++ b.fin.elim [] b32Bytes := by
  simp only [bodyBytes, coinBytes, levelBytes, List.append_assoc]
theorem bodyBytes_fin (p a) (b : Body gfField) (h : b.fin = none) (t) : bodyBytes gfEnc p a { b with fin := t } =
    (bodyBytes gfEnc p a b).dropLast ++ flag t.isSome ++ t.elim [] b32Bytes := by
  rw [bodyBytes_parts, bodyBytes_parts p a b, h]
  simp only [Option.isSome_none, Option.elim, List.append_nil, flag, List.dropLast_concat]

variable [nunatak.Ext] (W : Words64) (R : Serves S I) (M : Methods S I P) {mine : alloc.vec.Vec (alloc.vec.Vec U64)}
  {hs : List (Opening .commit)}
include W R M
/-- The first part and the halves. -/
theorem head_spec {α : Type} {Q : α → Prop} (k : nunatak.field.Gf256 × nunatak.field.Gf256 → Bool → alloc.vec.Vec U8 → Result α) (f : Fixed S I P x)
    (h : IsHalves I.rq.plan (mineN st) mine.val hs) (few : hs.length ≤ 31) (n : x.count_sent.val = st.mine.length)
    (hk : ∀ z : alloc.vec.Vec U8, z.val.length < 2 ^ 20 → bytes z.val = flag (decide (st.mine = [])) ++
      ((if st.mine = [] then some (val S.ans (I.firstPart P st)) else none).elim [] fun x =>
        gfEnc x.1 ++ gfEnc x.2.1 ++ gfEnc x.2.2) ++ [.ofNat 256 hs.length] ++
      (hs.zipIdx.flatMap fun g => halfBytes I.rq.plan (mineN st + g.2) g.1) → k x.swap (decide (st.mine = [])) z ⦃ Q ⦄) : (do
      let i1 ← Signer.room x mine.deref
      let i2 ← Std.lift (UScalar.cast_fromBool .U8 (x.count_sent = 0#u32))
      let body1 ← (alloc.vec.Vec.with_capacity U8 i1).push i2
      let (p, first, body2) ← if x.count_sent = 0#u32 then do
          let s1 ← Std.lift (Array.to_slice x.last)
          let body3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body1 s1
          let (g, g1) := x.swap
          let body4 ← put body3 g
          let body5 ← put body4 g1
          ok (x.swap, true, body5)
        else ok (x.swap, false, body1)
      let i4 ← Std.lift (UScalar.cast .U8 mine.len)
      let body3 ← body2.push i4
      let body4 ← Signer.write_loop2 ⟨0#usize, mine.len⟩ mine body3
      k p first body4) ⦃ Q ⦄ := by
  have := room64 W
  have len := h.1
  have sz : x.level_sizes.val.length = 5 ∧ ∀ n ∈ x.level_sizes.val, n.val ≤ 2 ^ 20 := by
    refine ⟨by simpa [nats] using congrArg List.length f.sizes, fun n hn => ?_⟩
    have : n.val ∈ nats x.level_sizes.val := List.mem_map_of_mem hn
    rw [f.sizes] at this
    obtain ⟨j, hj, e⟩ := List.mem_map.1 this
    have := (normals S.ans I P st f.plan.2).2 j (List.mem_range.1 hj)
    omega
  refine WP.spec_bind (room_spec W _ (by simp; omega) (by simpa using h.short f.plan.2) sz) fun i₁ _ => ?_
  step as ⟨i₂, h₂⟩
  refine WP.spec_bind (alloc.vec.Vec.push_spec _ i₂ (by simp; omega)) fun z₁ e₁ => ?_
  have rest (z₂ : alloc.vec.Vec U8) (l : z₂.val.length ≤ 97) (e : bytes z₂.val = flag (decide (st.mine = [])) ++
      ((if st.mine = [] then some (val S.ans (I.firstPart P st)) else none).elim [] fun x =>
        gfEnc x.1 ++ gfEnc x.2.1 ++ gfEnc x.2.2)) : (do
      let i4 ← Std.lift (UScalar.cast .U8 mine.len)
      let body3 ← z₂.push i4
      let body4 ← Signer.write_loop2 ⟨0#usize, mine.len⟩ mine body3
      k x.swap (decide (st.mine = [])) body4) ⦃ Q ⦄ := by
    step as ⟨i₄, h₄⟩
    step as ⟨z₃, e₃⟩
    refine WP.spec_bind (halves_out mine mine.len (by simp) (h.short f.plan.2) z₃ (by simp [e₃]; omega)) fun z₄ ⟨l₄, e₄⟩ => ?_
    refine hk z₄ (by simp [e₃] at l₄; omega) ?_
    rw [e₄, e₃, bytes_append, e, h.bytes]
    congr 2
    simp [bytes, h₄, Fin.ext_iff, len]
  by_cases e : x.count_sent = 0#u32
  · have m : st.mine = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    rw [if_pos e]
    simp only [bind_assoc_eq, Std.lift, bind_tc_ok]
    refine WP.spec_bind (Pₘ := fun z₂ : alloc.vec.Vec U8 => z₂.val = z₁.val ++ x.last.to_slice.val) (by step*; simp [e₁]; omega)
      fun z₂ e₂ => ?_
    simp only [uncurry, bind_assoc_eq, bind_tc_ok]
    refine WP.spec_bind (M.put _ _ (by simp [e₂, e₁]; omega)) fun z₃ e₃ => ?_
    have l₃ := congrArg List.length e₃
    refine WP.spec_bind (M.put _ _ (by simp [e₂, e₁, bytes_length, fieldBytes] at l₃; omega)) fun z₄ e₄ => ?_
    have l₄ := congrArg List.length e₄
    have := rest z₄ (by simp [e₂, e₁, bytes_length, fieldBytes] at l₃ l₄; omega) (by
      have s := f.swap
      rw [M.first _ st] at s
      rw [e₄, e₃, e₂, e₁, bytes_append, Array.val_to_slice, s.1, if_pos m, Option.elim, ← s.2]
      simp [m, e, bytes, flag, Fin.ext_iff] at h₂ ⊢; exact h₂)
    simpa only [m, decide_true, Std.lift, bind_tc_ok, uncurry] using this
  · have m : st.mine ≠ [] := fun z => e (by simp [z] at n; scalar_tac)
    rw [if_neg e]
    have := rest z₁ (by simp [e₁]) (by simp [e₁, m, e, bytes, flag, Fin.ext_iff] at h₂ ⊢; exact h₂)
    simpa only [m, decide_false, Std.lift, bind_tc_ok, uncurry] using this
omit W R M in
variable (S I P st) in
/-- The signer x after its halves hs, its coin and its level lv, at a state s that holds the halves. -/
structure Formed (x₀ x : nunatak.engine.Signer) (s : St) (hs : List (Opening .commit)) (lv : Option (LevelVals gfField)) :
    Prop where
  kept : Kept x₀ x
  view : view s = { view st with mine := (view st).mine ++ hs }
  next : hs = nextHalves I P st ∧ mineN st + hs.length = min (theirsN st + 1) I.total
  core : CoreAt S I P { Exchange.view s with
    shown := (Exchange.view s).shown + (nextCoin I P s).toList.length, sent := (Exchange.view s).sent + lv.toList.length } x
  begun : theirsN st = I.total → x.prover.isSome
  coins : levelsOut st ≤ (coinsIn st).length ∧ (coinsIn st).length ≤ min 5 (levelsOut st + 1)
  node : ¬ (0 < levelsOut st ∧ ∃ c ∈ (coinsIn st)[levelsOut st]?, ∃ i, c.1 = gfNode i)
variable {x₀ : nunatak.engine.Signer} {v₀ hs₀} {s : St} {lv : Option (LevelVals gfField)}
omit W R M in
theorem Formed.ends (h : Pending S I P st x₀ v₀ hs₀) (F : Formed S I P st x₀ x s hs lv) : endsAt x =
    decide (¬ Ended st.mine ∧ (levelsIn st).length = 5 ∧ st.theirs ≠ [] ∧ levelsOut st + lv.toList.length = 5) := by
  obtain ⟨s₃, v₃, c₃⟩ := F.core.get
  have d := c₃.proving.counts
  obtain ⟨-, -, -, d₄, -, d₆, -, -⟩ := view_parts v₃
  rw [F.view] at d₄ d₆
  have d₄' : levelsIn s₃ = levelsIn st := d₄
  have d₆' : levelsOut s₃ = levelsOut st + lv.toList.length := d₆
  rw [endsAt, d.1, d.2.1, d.2.2.2.2.2.2.2.2.2, F.kept.2.2.2.2.1, F.kept.2.2.2.1, h.flags.1, h.flags.2.1, d₄', d₆', Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨a, b⟩, c⟩, _⟩, e⟩ => ⟨a, c, e, b⟩, fun ⟨a, c, e, b⟩ => ⟨⟨⟨⟨a, b⟩, c⟩, c⟩, e⟩⟩
omit W R M in
theorem Formed.level (F : Formed S I P st x₀ x s hs (nextLevel S I P s)) :
    levelsOut st + (nextLevel S I P s).toList.length = (coinsIn st).length := by
  obtain ⟨-, -, a₃, -, -, a₆, -, -⟩ := view_parts F.view
  have a₃' : coinsIn s = coinsIn st := a₃
  have a₆' : levelsOut s = levelsOut st := a₆
  have := F.coins
  unfold nextLevel; rw [a₃', a₆']; split <;> simp <;> omega
omit W R M in
/-- Nothing is left to send. -/
theorem wrote_bare (h : Pending S I P st x₀ v₀ hs₀) (F : Formed S I P st x₀ x s hs (nextLevel S I P s))
    (free : ¬ (coinsIn st ≠ [] ∧ theirsN st < I.total)) (B : Bare (val S.ans (I.nextBody P st))) {w : alloc.vec.Vec U8}
    (five : w.val.length = 5) : Wrote S I P st x₀ (.Ok w) { x with ended := x.ended || endsAt x } := by
  have body := nextBody_eq (S := S) (F.next.1 ▸ F.view)
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ := F.kept
  have lv := F.level
  obtain ⟨-, e₁, e₃, e₂, e₄⟩ := body ▸ B
  have e₁ : hs = [] := F.next.1.trans e₁
  have e₂ : nextLevel S I P s = none := e₂
  have e₃ : nextCoin I P s = none := e₃
  have no : endsAt x = false := by
    rw [F.ends h, decide_eq_false_iff_not]; intro z
    rw [if_pos (show EndsNow S I P st s from z)] at e₄; cases e₄
  refine ⟨k₈, ?_⟩
  rw [reply, if_neg F.node, if_neg free, if_pos B]
  by_cases dl : st.delivered
  · rw [if_pos dl]
    have c := (F.core st (by rw [F.view, e₁, e₂, e₃]; simp)).relink x.transcript x.count_sent x.count_got x.swapped
      (x.ended || endsAt x) x.peer_ended x.tags false
    exact ⟨k₇, ⟨c.fixed, c.adding, .inl (by simpa [e₁] using F.next.2), c.proving, ⟨F.begun, by simpa [e₂] using lv⟩,
      ⟨⟨k₁ ▸ h.told.1, k₁ ▸ h.told.2⟩, h.normal, ⟨k₂ ▸ h.counts.1, k₃ ▸ h.counts.2.1, h.counts.2.2,
        .inr ⟨dl, by have := h.turn; omega⟩⟩, k₄.trans h.flags.1, by simp [no, k₅, h.flags.2.1], k₆.trans h.flags.2.2.1,
        h.flags.2.2.2⟩, h.run.1, h.run.2, rfl⟩, w, rfl, five⟩
  · rw [if_neg dl]
    exact .inr ⟨rfl, by simpa [no, k₅, k₆, h.flags.2.1, h.flags.2.2.1, delivered_iff] using dl, w, rfl, five⟩
omit W R M in
/-- The next body goes out. -/
theorem wrote_sent (h : Pending S I P st x₀ v₀ hs₀) (F : Formed S I P st x₀ x s hs (nextLevel S I P s))
    (free : ¬ (coinsIn st ≠ [] ∧ theirsN st < I.total)) (B : ¬ Bare (val S.ans (I.nextBody P st))) {w y v : alloc.vec.Vec U8}
    {n : U32} (eb : bytes w.val = bodyBytes gfEnc I.rq.plan (atMine I st) (val S.ans (I.nextBody P st)))
    (ey : bytes y.val = wrap S I I.me x.count_sent.val (bytes x.transcript.val) (bytes w.val))
    (ly : y.val.length = w.val.length + 32) (ev : v.val = x.transcript.val ++ w.val) (en : n.val = x.count_sent.val + 1) :
    Wrote S I P st x₀ (.Ok y) { x with transcript := v, count_sent := n, ended := x.ended || endsAt x } := by
  have body := nextBody_eq (S := S) (F.next.1 ▸ F.view)
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ := F.kept
  have lv := F.level
  have ends := F.ends h
  obtain ⟨_, -, c₃⟩ := F.core.get
  have normal := (normals S.ans I P st c₃.fixed.plan.2).1
  have lb := nextBody_length (S := S) (P := P) (st := st) c₃.fixed.plan.2
  refine ⟨k₈, ?_⟩
  rw [reply, if_neg F.node, if_neg free, if_neg B]
  generalize val S.ans (I.nextBody P st) = b at *
  have p₂ : b.halves = hs := by rw [body]; exact F.next.1.symm
  have p₃ : b.coin = nextCoin I P s := by rw [body]; rfl
  have p₄ : b.level = nextLevel S I P s := by rw [body]; rfl
  have p₅ : b.fin.isSome = endsAt x := by
    have he : endsAt x = decide (EndsNow S I P st s) := ends.trans (decide_eq_decide.2 .rfl)
    rw [body, he]
    by_cases e : EndsNow S I P st s <;> simp [e]
  have c := (F.core { st with mine := st.mine ++ [b] } (by rw [view_send, p₂, p₃, p₄, F.view])).relink v n x.count_got x.swapped
    (x.ended || endsAt x) x.peer_ended x.tags false
  obtain ⟨-, -, -, -, -, lo, mo, -⟩ := view_parts (view_send (st := st) b)
  have lo : levelsOut { st with mine := st.mine ++ [b] } = levelsOut st + (nextLevel S I P s).toList.length := p₄ ▸ lo
  have mo : mineN { st with mine := st.mine ++ [b] } = mineN st + hs.length := by rw [mo, p₂, List.length_append]; rfl
  have turn := h.turn
  have t₂ := h.told.2
  rw [← eb, bytes_length] at lb
  refine ⟨k₇, ⟨c.fixed, c.adding, .inl (mo.trans F.next.2), c.proving, ⟨F.begun, lo.trans lv⟩,
    ⟨⟨?_, ?_⟩, ?_, ⟨?_, k₃ ▸ h.counts.2.1, h.counts.2.2, .inl ?_⟩, k₄.trans h.flags.1, ?_, k₆.trans h.flags.2.2.1, fun z => ?_⟩,
    h.run.1, h.run.2, rfl⟩, y, rfl, by omega, by rw [ey, k₂, h.counts.1, k₁, h.told.1, eb]; rfl⟩
  · exact (by rw [ev, bytes_append, k₁, h.told.1, eb] : bytes v.val = _).trans (told_send b turn).symm
  · simp only [sent, ev, k₁, List.length_append, List.length_singleton]; omega
  · exact (normal_send h.normal normal turn).1 ▸ (normal_send h.normal normal turn).2
  · simp [sent, en, k₂, h.counts.1]
  · simp only [sent, List.length_append, List.length_singleton]; omega
  · simp only [sent, ended_snoc, k₅, h.flags.2.1, p₅]; rw [Bool.eq_iff_iff]; simp
  · rcases ended_snoc.1 z with z | z
    · have := h.flags.2.2.2 z; have := F.coins; exact ⟨lo.trans (by omega), ‹_ ∧ _ ∧ _›.2⟩
    · rw [p₅, ends, decide_eq_true_eq] at z; exact ⟨lo.trans z.2.2.2, z.2.1, z.2.2.1⟩
/-- The end of write. -/
theorem close_spec (h : Pending S I P st x₀ v₀ hs₀) (F : Formed S I P st x₀ x s hs lv) (z : alloc.vec.Vec U8)
    (lz : z.val.length < 2 ^ 38) (eo : bytes z.val = (bodyBytes gfEnc I.rq.plan (atMine I st)
      ⟨if st.mine = [] then some (val S.ans (I.firstPart P st)) else none, hs, nextCoin I P s, lv, none⟩).dropLast)
    (which : lv = nextLevel S I P s ∧ ¬ (coinsIn st ≠ [] ∧ theirsN st < I.total) ∨
      lv = none ∧ levelsOut st = 0 ∧ (coinsIn st ≠ [] ∧ theirsN st < I.total) ∧ hs = [] ∧ st.mine ≠ []) :
    afterProofs x (decide (st.mine = [])) z mine ⦃ r x' _ => Wrote S I P st x₀ r x' ⦄ := by
  obtain ⟨_, -, c₃⟩ := F.core.get
  have ⟨k₁, k₂, _, _, k₅, _, _, k₈⟩ := F.kept
  have t₂ := h.told.2
  have n := h.counts
  have turn := h.turn
  have ends := F.ends h
  refine WP.spec_mono (after_spec W R M c₃.fixed _ z mine (by rw [k₁]; omega) lz (by rw [k₂]; omega))
    fun ⟨r', x', _⟩ ⟨w, ew, H⟩ => ?_
  rcases which with ⟨rfl, free⟩ | ⟨rfl, z₀, y, rfl, m⟩
  swap
  · have t : theirsN s = theirsN st := (view_parts F.view).2.2.2.2.2.2.2
    have c : nextCoin I P s = none := if_neg fun z => by omega
    have no : endsAt x = false := by rw [ends]; simp [z₀]
    have five : w.val.length = 5 := by
      have := congrArg List.length ew
      rw [eo, bodyBytes_parts] at this
      simpa [m, c, no, flag, coinBytes, levelBytes, bytes_length] using this
    rw [if_pos ⟨five, by simp [m]⟩] at H
    obtain ⟨rfl, rfl⟩ := H
    refine ⟨k₈, ?_⟩
    rw [reply, if_neg F.node, if_pos y]
    exact .inr ⟨rfl, by simp [no, k₅, h.flags.2.1, show ¬ Ended st.mine from fun z => by have := (h.flags.2.2.2 z).1; omega],
      w, rfl, five⟩
  have body := nextBody_eq (S := S) (F.next.1 ▸ F.view)
  have normal := (normals S.ans I P st c₃.fixed.plan.2).1
  have he : endsAt x = decide (EndsNow S I P st s) := ends.trans (decide_eq_decide.2 .rfl)
  rw [F.next.1] at eo
  have eb : bytes w.val = bodyBytes gfEnc I.rq.plan (atMine I st) (val S.ans (I.nextBody P st)) := by
    have no : Normal I.rq.plan (atMine I st) (nextOpen S I P st s) := by rw [body] at normal; exact normal
    have tag : b32Bytes (endTag S I P st (nextOpen S I P st s)) = _ :=
      R.fin I.me (.ofFn (val S.ans (I.digests P))) _ _ (by simp) rfl (normal_send h.normal no turn).2
    have data := end_mine (S := S) (P := P) (nextOpen S I P st s) rfl turn
    dsimp only at data
    erw [data] at tag
    rw [ew, k₁, h.told.1, eo, body, he]
    erw [← tag]
    rw [bodyBytes_fin _ _ (nextOpen S I P st s) rfl]
    by_cases e : EndsNow S I P st s <;> simp only [e, if_true, if_false, decide_true, decide_false, Bool.false_eq_true] <;> rfl
  have bare : w.val.length = 5 ↔ Bare (val S.ans (I.nextBody P st)) := by
    rw [← bytes_length, eb]
    refine bare_length c₃.fixed.plan.2 fun z => levelCount_pos c₃.fixed.plan.2 ?_
    rw [body] at z
    have z : (nextLevel S I P s).isSome := z
    have a₆ : levelsOut s = levelsOut st := (view_parts F.view).2.2.2.2.2.1
    unfold nextLevel at z
    split at z
    exacts [a₆.symm.trans_lt ‹_ ∧ _›.1, by cases z]
  split at H
  · obtain ⟨rfl, rfl⟩ := H
    exact wrote_bare h F free (bare.1 ‹_ ∧ _›.1) ‹_ ∧ _›.1
  · rename_i e
    obtain ⟨y, v, n, rfl, ey, ly, ev, en, rfl⟩ := H
    refine wrote_sent h F free (fun z => e ⟨bare.2 z, ?_⟩) eb ey ly ev en
    have := z.1
    rw [body] at this
    by_contra m
    simp [nextOpen, show st.mine = [] by simpa using m] at this
/-- Write, once the halves are those of the next body, or the signer waits for the other's last half with a coin in hand. -/
theorem rest_spec (core : CoreAt S I P { view st with mine := (view st).mine ++ hs } x)
    (halves : IsHalves I.rq.plan (mineN st) mine.val hs) (full : mineN st + hs.length = min (theirsN st + 1) I.total)
    (stuck : coinsIn st ≠ [] → theirsN st < I.total → hs = []) (h : Pending S I P st x₀ v₀ hs₀) (k : Kept x₀ x)
    (begun : theirsN st = I.total → x.prover.isSome) : writeRest x mine ⦃ r x' _ => Wrote S I P st x₀ r x' ⦄ := by
  obtain ⟨s₁, v₁, c₁⟩ := core.get
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := view_parts v₁
  have a₇' : mineN s₁ = mineN st + hs.length := by rw [a₇, List.length_append]; rfl
  have a₈' : theirsN s₁ = theirsN st := a₈
  have a₃' : coinsIn s₁ = coinsIn st := a₃
  have a₆' : levelsOut s₁ = levelsOut st := a₆
  have next : hs = nextHalves I P st := M.halves st s₁ x hs c₁.adding a₁ a₂ (a₇'.trans full)
  have tot := total_le (I := I)
  unfold writeRest
  refine head_spec W R M _ c₁.fixed halves (by omega) (k.2.1 ▸ h.counts.1) fun z lz ez => ?_
  unfold Signer.write_proofs
  rw [bind_assoc_eq]
  refine WP.spec_bind (M.writeCoin s₁ x z c₁ (a₈' ▸ begun) (by omega)) fun ⟨r, x₂, z₂⟩ ⟨r₂, e₂, k', q₂, core₂⟩ => ?_
  obtain rfl : r = .Ok () := r₂
  simp only [uncurry, res_branch_ok, bind_tc_ok]
  obtain ⟨s₂, v₂, c₂⟩ := core₂.get
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, -, -⟩ := view_parts v₂
  have b₃' : coinsIn s₂ = coinsIn st := b₃.trans a₃
  have b₆' : levelsOut s₂ = levelsOut st := b₆.trans a₆
  have level : nextLevel S I P s₂ = nextLevel S I P s₁ := by
    have m : I.myLevel P s₂ = I.myLevel P s₁ := by
      funext i
      simp only [Nunatak.Engine.Inputs.myLevel, b₃', a₃', firstTables_congr (st := s₂) (st' := s₁) b₁ b₂,
        secondTables_congr (st := s₂) (st' := s₁) b₁ b₂]
    simp only [nextLevel, b₃', b₆', a₃', a₆', m]
  have l₂ : z₂.val.length ≤ z.val.length + 65 := by
    have := congrArg List.length e₂
    simp only [bytes_length, List.length_append, coinBytes] at this
    cases o : nextCoin I P s₁ <;> simp [o, flag, gfEnc, fieldBytes] at this <;> omega
  refine WP.spec_bind (M.writeLevel s₂ x₂ z₂ c₂ (by omega)) fun ⟨r, x₃, z₃⟩ ⟨f₃, H⟩ => ?_
  have f : x₃.failed = x₀.failed := f₃.trans (k.trans k').2.2.2.2.2.2.2
  rw [b₃', b₆', level, q₂] at H
  have cn := c₁.proving.counts
  rw [a₃', a₆', a₈', a₇'] at cn
  have go (lv : Option (LevelVals gfField))
      (e₃ : bytes z₃.val = bytes z₂.val ++ levelBytes (levelCount I.rq.plan (levelsOut st)) lv) (k₃' : Kept x₂ x₃)
      (q₃ : x₃.prover.isSome = x.prover.isSome)
      (core₃ : CoreAt S I P { view s₂ with sent := (view s₂).sent + lv.toList.length } x₃)
      (node : ¬ (0 < levelsOut st ∧ ∃ c ∈ (coinsIn st)[levelsOut st]?, ∃ i, c.1 = gfNode i))
      (which : lv = nextLevel S I P s₁ ∧ ¬ (coinsIn st ≠ [] ∧ theirsN st < I.total) ∨
        lv = none ∧ levelsOut st = 0 ∧ (coinsIn st ≠ [] ∧ theirsN st < I.total) ∧ hs = [] ∧ st.mine ≠ []) :
      afterProofs x₃ (decide (st.mine = [])) z₃ mine ⦃ r x' _ => Wrote S I P st x₀ r x' ⦄ := by
    refine close_spec W R M h ⟨(k.trans k').trans k₃', v₁, ⟨next, full⟩, by rw [v₂] at core₃; exact core₃, fun z => q₃.trans (begun z),
      ⟨cn.2.2.2.1, cn.2.2.2.2.1⟩, node⟩ z₃ ?_ ?_ which
    · have := congrArg List.length e₃
      simp only [bytes_length, List.length_append, levelBytes] at this
      rcases which with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · unfold nextLevel at this
        split at this
        · rename_i y
          have := (normals S.ans I P st c₁.fixed.plan.2).2 _ (a₆' ▸ y.1)
          rename_i e
          simp [flag, gfEnc, fieldBytes, List.length_flatMap] at e; omega
        · simp [flag] at this; omega
      · simp [flag] at this; omega
    · rw [bodyBytes_parts, e₃, e₂, ez]
      simp only [atMine, Option.isSome_none, Option.elim, List.append_nil, flag, List.dropLast_concat]
      by_cases m : st.mine = [] <;> simp [m]
  split at H
  · rename_i e
    obtain ⟨rfl, rfl, e₃⟩ := H
    have pv := c₁.proving.prover
    rw [e, a₆'] at pv
    have lt : theirsN st < I.total := by
      have := c₁.adding.counts; have : theirsN st ≠ I.total := fun z => by simpa [e] using begun z
      omega
    refine go none e₃ (.refl _) (by rw [q₂]) (by simpa using M.at_ _ _ c₂) (fun z => by omega) ?_
    by_cases y : coinsIn st = []
    · exact .inl ⟨by simp [nextLevel, a₃', y], fun z => z.1 y⟩
    · refine .inr ⟨rfl, pv.1, ⟨y, lt⟩, stuck y lt, fun z => ?_⟩
      have := cn.2.2.2.2.2.2.2.2.1 y
      simp [stuck y lt, mineN, halvesOf, z] at this; omega
  rename_i e
  split at H
  · subst H
    simp only [uncurry]
    step
    exact ⟨f, by rw [reply, if_pos ‹_›]; exact .inl rfl⟩
  · obtain ⟨rfl, e₃, k₃', q₃, core₃⟩ := H
    have pv := c₁.proving.prover
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 e
    rw [hp, a₈'] at pv
    exact go _ e₃ k₃' (by rw [q₃, hp]; rfl) core₃ ‹_› (.inl ⟨rfl, fun z => by omega⟩)
theorem write_spec (h : Pending S I P st x mine.val hs) :
    Signer.write x mine ⦃ r x' _ => Wrote S I P st x r x' ⦄ := by
  obtain ⟨s₁, v₁, c₁⟩ := h.core.get
  obtain ⟨-, -, a₃, -, -, -, a₇, a₈⟩ := view_parts v₁
  have a₇' : mineN s₁ = mineN st + hs.length := by rw [a₇, List.length_append]; rfl
  have a₈' : theirsN s₁ = theirsN st := a₈
  obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := c₁.adding.counts
  have m := h.halves.2
  have tot := total_le (I := I)
  have room := room64 W
  have stuck (y : coinsIn st ≠ []) : mineN s₁ = I.total := c₁.proving.counts.2.2.2.2.2.2.2.2.1 (a₃ ▸ y)
  rw [write_eq]
  refine WP.spec_bind (M.total x c₁.fixed) fun n hn => ?_
  have plain (e : ¬ (theirsN st < I.total ∧ mineN s₁ = theirsN st)) := rest_spec W R M h.core h.halves.1 (by omega)
    (fun y z => List.eq_nil_of_length_eq_zero (by have := stuck y; omega)) h (.refl _) h.begun
  split
  · split
    · rename_i y₁ y₂
      have e : mineN s₁ = theirsN s₁ := by rw [← d₁, ← d₂, y₂]
      have l : theirsN s₁ < I.total := by rw [← d₁, ← hn]; exact y₁
      refine WP.spec_bind (M.half s₁ x c₁ e l) fun ⟨r, x₁⟩ ⟨v, hr, hv, k, q, sent, core⟩ => ?_
      obtain rfl : r = .Ok v := hr
      simp only [uncurry, res_branch_ok, bind_tc_ok]
      have := h.halves.1.1
      step as ⟨mine₁, e₁⟩
      step as ⟨i, hi⟩
      refine rest_spec W R M (hs := hs ++ [I.myHalf P s₁ (mineN s₁)]) (by simpa [v₁] using core i (sent ▸ hi))
        (e₁ ▸ h.halves.1.append (a₇' ▸ hv)) (by simp; omega) (fun y _ => by have := stuck y; omega) h k fun z => by omega
    · rename_i y
      exact plain fun z => y (UScalar.eq_of_val_eq (by omega))
  · rename_i y
    exact plain fun z => y (show x.done.val < n.val by omega)

end Refine.Nunatak.Engine.Exchange
