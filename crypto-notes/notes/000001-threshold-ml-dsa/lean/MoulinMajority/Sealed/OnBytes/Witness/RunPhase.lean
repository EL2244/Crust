import MoulinMajority.Sealed.OnBytes.Witness.RunBatch
import MoulinMajority.Sealed.OnBytes.Witness.RunWave
import MoulinMajority.Witness.SigningOnBytes.WaveWire
/-! # The online phase at one process -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (types holding Need Mac Memory Out In Batch Phase hear send asked proceed share Shares)
open MoulinMajority.ByteMove.Run (Tri Sit commonOf privateOf zeros handOf listOf Has ownOf outOf Early' Late')
open MoulinMajority.ByteMove.Run.Sign (wf Wv)
open MoulinMajority.Witness (tb servedW servedLog EveryL)
open MoulinMajority.Sealed.Seen (eval_mem eval_mapM eval_send eval_asked served_same)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Witness.More (fineTable)
variable {N : Setting Tri Unit} {key : KeyInfo} {g : (z : Oracle Tri) → Oracle.Ans Tri z} {T : Table Tri} {j : Sit} {l : Shares Tri}
  {a : Proc Tri} {n : ℕ} {ar : List (Request (types Tri Unit))} {own : Sit → OutputShares} {p : Sit → ReadyBatch} {msg : Bytes}
  (V : Wv fineTable (tb key) own (Witness.waveQ₀ fineTable p ⟨tb key, []⟩ [0] msg))

variable (j) in
def Wave (n : ℕ) (a : Proc Tri) : Prop := a.t = tb key ∧ a.live = true ∧ ∃ x₀ y s k rs rest, a.memory.batch = some x₀ ∧ a.memory.phases 1 = some y ∧ y.party = j ∧
  y.own = own j ∧ y.transcript = ⟨tb key, rs ++ { request := ([0], msg) } :: rest⟩ ∧ rs.length = n ∧ (∀ r ∈ rs, r.request.1 = []) ∧
  (n = 5 → (rs.headD {}).list = listOf (tb key) (wf (tb key) 4) (V.B 4)) ∧ V.q n j = .send s k ∧ y.wait = some k ∧ y.log.head? = some (s, V.B n j)
theorem Wave.phased (W : Wave j V n a) (u : n ≤ 5) : Phased key (faceOf a.memory 1) n := by
  obtain ⟨-, -, x₀, y, s, k, rs, rest, hb, hp, -, -, ht, len, bare, five, e, -, hl⟩ := W
  have fc : faceOf a.memory 1 = ⟨tb key, rs ++ { request := ([0], msg) } :: rest, s.step, s.echo, s.lists, s.spread⟩ := by simp only [faceOf, faceAt, hp, hl, ht]
  have dp : (faceOf a.memory 1).depth = n := by
    rw [fc, Face.depth, List.findIdx_append, if_neg (by rw [List.findIdx_eq_length.2 fun r v => by simp [bare r v]]; omega), len]; simp [List.findIdx_cons]
  have rq : (rs ++ ({ request := ([0], msg) } : Broadcast Tri) :: rest).getD n {} = { request := ([0], msg) } := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right len.le, len]; simp
  have lt : n < (rs ++ ({ request := ([0], msg) } : Broadcast Tri) :: rest).length := by simp; omega
  obtain ⟨sp, -, -, -, acc, -⟩ := wave_shape V u e
  obtain ⟨s', k', e', -, tv⟩ := V.flies n u j
  cases e.symm.trans e'
  refine ⟨by rw [fc], dp, by rw [fc]; exact lt, by rw [fc]; exact congrArg (·.request.1) rq, fun i => ?_, by rw [fc]; exact sp⟩
  unfold linkOf
  dsimp only
  rw [dp, if_pos (by rw [fc]; exact lt), fc]
  simp only [Link.fields, rq, List.length_singleton, one_ne_zero, if_false, Nat.sub_zero, wf]
  interval_cases n
  · rfl
  · rfl
  · rfl
  · obtain ⟨y, ey, c⟩ := (if_pos rfl).mp tv
    simp only [ey, c]; rfl
  · obtain ⟨y, ey, c⟩ := acc rfl
    simp only [ey, c]; rfl
  · have : ((rs ++ ({ request := ([0], msg) } : Broadcast Tri) :: rest).headD {}).list = listOf (tb key) (wf (tb key) 4) (V.B 4) := by
      rw [← five rfl]; cases rs with | nil => cases len | cons => rfl
    rw [this, V.taken.1]
    simp only [Option.elim, taken_one V]; rfl
theorem Wave.covers (R : Reads N key) (home : key.committee = 0) (W : Wave j V n a) (u : n < 5) : Covers N j (faceOf a.memory 1) (V.B n j) := fun _ i ne => by
  obtain ⟨-, -, z0, sd⟩ := R.entries _ n (V.B n) i (W.phased V u.le) u
  obtain ⟨s, k, e, bd, -⟩ := V.flies n u.le j
  obtain ⟨sp, -, -, l2, -, en⟩ := wave_shape V u.le e
  have ls := (V.late n u j s k e { list := listOf (tb key) (wf (tb key) n) (V.B n) } rfl).1
  suffices (V.B n j).entry i = (if n = 1 then handOf (tb key) (wf (tb key) n) (V.B n) i false else listOf (tb key) (wf (tb key) n) (V.B n)) j from this ▸ sd j ne.symm
  by_cases c : n = 1
  · subst c
    rw [if_pos rfl, show wf (tb key) 1 = [.batched "w" (true, 1536)] from rfl, hand_spread (t := tb key) (.inr ⟨key, home, rfl⟩) ne.symm, groups_tb, ← bd]
    exact ((en _ i).2.1 rfl).cut
  rw [if_neg c]
  by_cases d : n = 0
  · rw [z0 (by omega), ← bd]; exact (en _ i).1 d
  · rw [if_neg (by simp [sp, c])] at ls
    refine Eq.trans ?_ (ls (l2 (by omega) u)).symm
    rw [← bd]; exact (en _ i).2.2 (by omega) u j
theorem clear_eq {f : Face Tri} (ph : Phased key f n) (u : n ≤ 5) (b) {tags : Sit → Mac} (z : n < 5 → ∀ i ≠ j, tags i = 0) :
    N.wire.clear f j b tags = body (phaseAt (tb key) n j) b [] 0 := by
  have lf : (phaseAt (tb key) n j).fields = wf (tb key) n := rfl
  have lt := (linkOf_task f j).trans ph.1
  have pt : (phaseAt (tb key) n j).task = tb key := rfl
  have pp : (phaseAt (tb key) n j).party = j := rfl
  show body (linkOf f j) b [] tags = _
  generalize phaseAt (tb key) n j = l' at lf pt pp
  by_cases c : n = 5
  · subst c
    unfold body
    rw [ph.2.2.2.2.1, lf, lt, linkOf_party, pt, pp]
    refine List.flatMap_congr fun g m => ?_
    cases List.mem_singleton.1 (List.mem_filter.1 m).1
    rfl
  · refine body_congr (lt.trans pt.symm) ((linkOf_party ..).trans pp.symm) ((ph.2.2.2.2.1 j).trans lf.symm) b [] (by rw [linkOf_party]; exact z (by omega)) ?_
    rw [ph.2.2.2.2.1, lt, linkOf_party]
    have := not_self key j
    interval_cases n <;> simp [wf, onlineRounds, Linking.Field.Tags, Field.targets, this]
theorem sign_step (Q : Quiet g fineTable T) (R : Reads N key) (home : key.committee = 0) (S : Stand key 19 a) (E : Ready key j own (p j) a.memory) (img : (p j).image 0 ≠ none) (short : msg.length < 2 ^ 100)
    (inner : msg.take 1 ≠ [255]) (arm : (⟨holding Tri Unit N.level (l.map (·.2.1)) key, univ, msg, .attempts [0]⟩ : Request (types Tri Unit)) ∈ ar) :
    ∃ tags a', fed N g j l ar a (.sign 0 (encode [zeros 64, counted [0], msg])) = some (.clear (V.B 0 j) tags, a') ∧ Wave j V 0 a' ∧ ∀ i ≠ j, tags i = 0 := by
  obtain ⟨x₀, x, hb, hp, h1, ow, ht, res⟩ := E
  obtain ⟨s, k, e, bd, -⟩ := V.flies 0 (by decide) j
  have sv : (servedW fineTable ((fun _ => none) <$> signing (tb key) j (p j) [0] msg : PostCommit Tri (Option ReadyBatch))).2 = .send s k := by
    obtain ⟨k', e', -⟩ := Witness.signing_start (tb key) j (p j) [0] msg
    have := (V.first j).symm.trans e
    simp only [Witness.waveQ₀, Witness.waveQ, e'] at this
    rw [e', servedW]
    exact (congrArg (fun y => (servedW fineTable y).2) this).trans rfl
  have rd : eval (asks g j) (a.reads j N.form l (.sign 0 (encode [zeros 64, counted [0], msg]))) =
      .sign 0 ⟨holding Tri Unit N.level (l.map (·.2.1)) key, univ, msg, .attempts [0]⟩ := by
    rw [Proc.reads, eval_pure, ByteMove.Run.Sign.small (zeros 64) _ (List.length_replicate ..) short, S.task]
    exact if_pos ⟨by rw [S.rid]; exact (List.ofFn_const ..).symm, rfl, inner⟩
  obtain ⟨tags, ei, tz⟩ := inner_eq (N := N) (j := j) (l := l) (a := a) Q 0 0 0 1
    (.inl (.sign (⟨holding Tri Unit N.level (l.map (·.2.1)) key, univ, msg, .attempts [0]⟩ : Request (types Tri Unit))))
  simp only [Sessions.step, hb, hp, Option.elim_some, Sessions.sign, ht, res] at ei tz
  rw [if_pos ⟨h1, rfl, trivial, nofun, by decide, by simp, fun τ u => by cases List.mem_singleton.1 u; exact img⟩, eval_bind, proceed_eq Q, sv, eval_send, eval_pure] at ei tz
  unfold fed
  rw [rd, Proc.take, if_neg (by simp [S.live])]
  dsimp only
  rw [if_pos ⟨by simp [ready, hp, res], arm⟩, Proc.sign]
  dsimp only
  rw [eval_bind, ev_want, asks_hash Q, eval_bind]
  erw [ei]
  refine ⟨tags, _, (eval_pure ..).trans (congrArg (fun b => some (Word.clear b tags, _)) ((congrArg s.body ow).trans bd)),
    (fun W => ⟨W, tz _ (congrArg _ ((congrArg s.body ow).trans bd)) (Wave.covers V R home W (by decide))⟩) ⟨S.task, S.live, x₀,
    ⟨j, ⟨tb key, { request := ([0], msg) } :: x.transcript.past⟩, x.own, [(s, s.body x.own)], some k, none⟩, s, k, [], _, rfl, by dsimp only; exact update_self .., rfl, ow,
    rfl, rfl, nofun, nofun, e, rfl, congrArg (fun y => some (s, y)) ((congrArg s.body ow).trans bd)⟩⟩
theorem online_step (Q : Quiet g fineTable T) (R : Reads N key) (home : key.committee = 0) (W : Wave j V n a) (u : n < 5) :
    ∃ tags a', fed N g j l ar a (.online 0 (framed (tb key) (wf (tb key) n) (V.B n) j)) = some (.clear (V.B (n + 1) j) tags, a') ∧ Wave j V (n + 1) a' ∧
      (n + 1 < 5 → ∀ i ≠ j, tags i = 0) := by
  have ph := W.phased V u.le
  obtain ⟨ht, lv, x₀, y, s, k, rs, rest, hb, hp, hi, ow, tr, len, bare, -, e, hw, hl⟩ := W
  have fa : faceOf a.memory 1 = faceAt y := by simp only [faceOf, hp]
  have fc : faceAt y = ⟨tb key, y.transcript.past, s.step, s.echo, s.lists, s.spread⟩ := by simp only [faceAt, hl, tr]
  obtain ⟨sp, ec, l0, l2, -⟩ := wave_shape V u.le e
  obtain ⟨en, ul, z0, sd⟩ := R.entries _ n (V.B n) j ph u
  set x := if n = 1 then handOf (tb key) (wf (tb key) n) (V.B n) j false else listOf (tb key) (wf (tb key) n) (V.B n) with hx
  have whole : only a.t.signers x = x := funext fun i => if_pos (by rw [ht]; exact mem_univ i)
  rw [fa] at en ul sd ph
  have rd : eval (asks g j) (a.reads j N.form l (.online 0 (framed (tb key) (wf (tb key) n) (V.B n) j))) = .online 0 x 0 := by
    rw [Proc.reads, eval_pure]
    simp only [zero_add, hp, hw, hl, R.frame' n _ j u]
    rw [if_neg (by rw [fc]; dsimp only; rw [ec u]; exact ne_empty_of_mem (mem_univ j))]
    erw [en]
    dsimp only
    rw [whole, if_neg]
    rintro ⟨c, d, v⟩
    rw [fc] at c d
    refine v (ul ?_)
    by_contra w
    interval_cases n
    · exact Bool.false_ne_true ((l0 rfl).symm.trans c)
    · exact d sp
  obtain ⟨r, handed, fm, rl, rq, got⟩ : ∃ r handed, formed N.form (faceAt y) x = (r, handed) ∧ r.list = listOf (tb key) (wf (tb key) n) (V.B n) ∧ r.request.1 = [] ∧
      x = if s.spread then handed false else r.list := by
    unfold formed
    rw [fc]; dsimp only
    by_cases c : n = 1
    · rw [if_pos (by simp [sp, c])]; exact ⟨_, _, rfl, (z0 c.le).symm, rfl, by rw [if_pos (by simp [sp, c])]; rfl⟩
    have ns : ¬ s.spread = true := by simp [sp, c]
    rw [if_neg ns]
    by_cases d : n = 0
    · rw [if_neg (by simp [l0 d])]; exact ⟨_, _, rfl, (z0 (by omega)).symm, rfl, by rw [if_neg ns, hx, if_neg c, z0 (by omega)]⟩
    · rw [if_pos (l2 (by omega) u)]; exact ⟨_, _, rfl, if_neg c, rfl, (if_neg ns).symm⟩
  obtain ⟨ls, nx⟩ := V.late n u j s k e r rl
  have xe : (if s.spread then handOf (tb key) (wf (tb key) n) (V.B n) j false else r.list) = x := by rw [hx, rl, sp]; simp only [decide_eq_true_eq]
  rw [xe] at ls nx
  obtain ⟨s', k', e', bd, -⟩ := V.flies (n + 1) u j
  have hd := heard (N := N) (j := j) Q (t := x₀.transcript.task) (late := true) (r := r) (handed := handed) (rid := a.rid) (old := (a.phase 0).2)
    (f := faceAt y) hw hl x got (fun v => by rw [hi]; exact ls v) fun i v => sd i (hi ▸ ne_of_mem_erase v)
  obtain ⟨tags, ei, tz⟩ := inner_eq (N := N) (j := j) (l := l) (a := a) Q 0 (a.phase 0).2 0 1 (.inr (.reply r handed 0))
  simp only [Sessions.step, hb, hp, rq, ne_eq, not_true, if_false, fa] at ei tz
  rw [Sessions.replyAfter, eval_bind, hd] at ei tz
  simp only [Sum.elim_inr, eval_bind, proceed_eq Q, eval_pure, nx, e', eval_send] at ei tz
  unfold fed
  rw [rd, Proc.take, if_neg (by simp [lv]), Proc.online]
  simp only [zero_add, hp, hw, hl, whole, fm]
  rw [eval_bind, ev_want, asks_hash Q, eval_bind, ei]
  refine ⟨tags, _, (eval_pure ..).trans (congrArg (fun b => some (Word.clear b tags, _)) ((congrArg s'.body ow).trans bd)),
    (fun W => ⟨W, fun v => tz _ (congrArg _ ((congrArg s'.body ow).trans bd)) (Wave.covers V R home W v)⟩) ⟨ht, lv, x₀,
    { y with transcript := ⟨y.transcript.task, r :: y.transcript.past⟩, wait := some k', log := (s', s'.body y.own) :: y.log }, s', k', r :: rs, rest, hb,
    update_self (β := fun _ => Option (Phase Tri)) 1 _ a.memory.phases, hi, ow, by simp [tr], congrArg (· + 1) len, fun z v => (List.mem_cons.1 v).elim (fun w => by rw [w]; exact rq) (bare z), fun v => ?_, e', rfl,
    congrArg (fun y => some (s', y)) ((congrArg s'.body ow).trans bd)⟩⟩
  obtain rfl : n = 4 := by omega
  exact rl
end MoulinMajority.Sealed.OnBytes.Run
