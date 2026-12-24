import Refine.Nunatak.Proof.Keygen.Linked.Code
import Refine.Nunatak.Proof.Keygen.Linked.Keep
/-! # One public call against one step of advance -/
noncomputable section
namespace Refine.Nunatak.Keygen.Linked
open Classical Function Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open Game (Tables onto Phase hashesAt seedAt inputOf inputAt value slice value_of_spec slice_of_length honest_cases)

theorem value_ok {α : Type} (a : α) : value (ok a) = some a := by
  obtain ⟨b, e, p⟩ := value_of_spec (r := ok a) (P := (· = a)) ((spec_ok _).2 rfl)
  rw [e, p]
theorem headOf_length (p : Party) (d : Bytes) : (headOf p d).length = 21 + d.length := by
  have : (ascii "nunatak/keygen-bound").length = 20 := by decide
  simp [headOf, this]; omega
theorem headOf_inj {p : Party} {d d' : Bytes} (e : headOf p d = headOf p d') : d = d' := List.append_cancel_left e
theorem ends_of {i c : Party} (z : i ≠ c) :
    lower i = c ∧ higher i = third i c ∨ lower i ≠ c ∧ lower i = third i c ∧ higher i = c := by revert i c; decide
theorem flat_ends {i c : Party} (z : i ≠ c) (a y : Bytes) :
    ((List.finRange 3).flatMap fun j => if j = c then a else if j = third i c then y else []) =
      (if lower i = c then a else y) ++ if lower i = c then y else a := by
  show _ ++ (_ ++ (_ ++ [])) = _
  fin_cases i <;> fin_cases c <;> first | exact absurd rfl z | simp +decide
variable {B : Hashes} {c i : Party} {x : nunatak.keygen.Keygen} {bad : Bytes} {honest : Bool}
section Steps
variable {C : Game.Outside B} {T : Tables B} {u : Game.Table B} {y : Slice U8}
  (e : slice (inputAt c u i x.step.val bad honest) = some y) (nine : x.step.val ≠ 9)
include e nine
theorem step_err {k} (a : @nunatak.keygen.Keygen.advance (C.X T (u.fresh i) (u.coins i)) x y = ok (.Err k)) :
    Game.step C T c u i x bad honest = some (none, { u with phase := update u.phase i .stopped }) := by
  have : Game.step C T c u i x bad honest = (slice (inputAt c u i x.step.val bad honest)).bind _ := rfl
  rw [this, e, Option.bind_some, if_neg nine, a, value_ok]; rfl
theorem step_ok {x' v} (a : @nunatak.keygen.Keygen.advance (C.X T (u.fresh i) (u.coins i)) x y = ok (.Ok (x', v))) :
    Game.step C T c u i x bad honest = some (some (bytes v.val), { u with
      phase := update u.phase i (.live x'), sent := update u.sent x.step.val (update (u.sent x.step.val) i (some (bytes v.val))) }) := by
  have : Game.step C T c u i x bad honest = (slice (inputAt c u i x.step.val bad honest)).bind _ := rfl
  rw [this, e, Option.bind_some, if_neg nine, a, value_ok]; rfl
end Steps

abbrev Table.sending (t : Table B) (sent : ℕ → Party → Option Bytes) : Game.Table B := ⟨t.roles, t.fresh, t.coins, t.phase, sent⟩
variable (C : Outside B) (T : Tables B) (c) (keys : Identity)
/-- The claims on the calls, at each party's outside calls. -/
def Laws : Prop := ∀ n cs, @Calls (onto B (C.H T n cs)) (C.X T n cs) ∧ ∀ own, @BindCalls (onto B (C.H T n cs)) (C.X T n cs)
  (Holds _ own) (fun x st => next _ own st (early _ x st)) 9 fun st => roleByte st.roles
/-- The call p on the public calls and the step q of advance give one reply, up to the head, and keep the relation. -/
def Agrees (n : Memo) (i : Party) (bad : Bytes) (p : Option (Option Bytes × Table B)) (q : Option (Option Bytes × Game.Table B)) : Prop :=
  ∃ o t' u', p = some (o.map fun y => (n.output B c keys i bad y).1, t') ∧ q = some (o, u') ∧
    Rel C T c t' (o.elim n fun y => (n.output B c keys i bad y).2) u'
variable {C T c keys} {t : Table B} {n : Memo} {sent : ℕ → Party → Option Bytes} {st}
  (L : Laws C T) (R : Rel C T c t n (t.sending sent))
  (H : Holds (hashesAt C.toOutside T t.toTable i) (seedAt C.toOutside T t.toTable i) x st) (me : st.me = i) (ro : st.roles = t.roles)
  (s : n.stage i = st.stage) (l : ¬ 2 ^ 30 ≤ bad.length)
include L R H me ro s l
theorem plain_step (a : st.stage ≠ 1) (b : st.stage ≠ 2) (y : Bytes) : Agrees c C T keys n i bad (called c C T keys t i x bad y)
    (Game.step C.toOutside T c (t.sending sent) i x bad honest) := by
  let _ := C.X T (t.fresh i) (t.coins i)
  obtain ⟨-, xs, l9, -⟩ := H.place
  obtain ⟨z, ez, bz⟩ := slice_of_length (x := if x.step.val = 0 then [] else bad) (by split <;> [simp; omega])
  have ez' : slice (inputAt c (t.sending sent) i x.step.val bad honest) = some z := by
    rw [← ez, inputAt]; split
    · rfl
    · rw [if_pos (by omega)]
  unfold called
  rw [xs] at ez
  simp only [rounded_eq, xs, ez, Option.bind_some, a, b, if_false]
  by_cases nine : st.stage = 9
  · obtain ⟨r, er, -⟩ := spec_imp_exists ((L _ _).1.finish _ x st z H)
    have : Game.step C.toOutside T c (t.sending sent) i x bad honest =
      (slice (inputAt c (t.sending sent) i x.step.val bad honest)).bind _ := rfl
    rw [this, ez', Option.bind_some, if_pos (xs.trans nine), if_pos nine, er, value_ok]
    rcases r with y | _
    · refine ⟨some [], _, _, congrArg some (Prod.ext (by simp [Memo.output, s, nine]) rfl), rfl, ?_⟩
      simp only [Option.elim_some, Memo.output, s, nine]
      exact R.dead i (ph := .kept y) nofun _
    · exact ⟨none, _, _, rfl, rfl, R.stop i⟩
  obtain ⟨r, er, g⟩ := spec_imp_exists ((L _ _).1.advance _ x st z H)
  rw [if_neg nine, round_eq (by omega) (by omega), er, value_ok]
  rw [if_neg nine] at g
  rcases r with ⟨x', v⟩ | k
  swap; · exact ⟨none, _, _, rfl, step_err ez' (by omega) er, R.stop i⟩
  cases o : next (hashesAt C.toOutside T t.toTable i) (seedAt C.toOutside T t.toTable i) st (early _ x st) (bytes z.val) <;>
    rw [o] at g
  · exact g.elim
  obtain ⟨m₁, m₂, m₃⟩ := next_same o
  refine ⟨some (bytes v.val), _, _, congrArg some (Prod.ext (by simp [Memo.output, s, a]) rfl), step_ok ez' (by omega) er, ?_⟩
  simp only [Option.elim_some, Memo.output, s, xs, a, if_false]
  refine R.moved g.1 (m₁.trans me) (m₂.trans ro) m₃ (fun z => ⟨rfl, if_pos z, fun j ne => ?_, ?_⟩) (fun z => if_neg z)
    (fun z => absurd z a) fun _ => rfl
  · rw [g.2, early_length o (by omega) (j := j) (me ▸ ne), z, me, ro]
  · have := zero_heard o z
    rw [me] at this
    rw [g.2, z]; exact this
theorem bind_step (z : i ≠ c) (K : Keyed keys) (one : st.stage = 1)
    (own : helloBytes (hashesAt C.toOutside T t.toTable i) ((st.heard₀ i).getD default) = n.hello i) (y : Bytes) :
    Agrees c C T keys n i bad (called c C T keys t i x (inputAt c t.toTable i 1 bad honest) y)
      (Game.step C.toOutside T c (t.sending sent) i x bad honest) := by
  let _ := C.X T (t.fresh i) (t.coins i)
  obtain ⟨-, xs, -, -⟩ := H.place
  obtain ⟨n₁, n₂, -⟩ := Game.third_ne z
  have input : inputAt c t.toTable i 1 bad honest = (if honest then t.sent 0 (third i c) else none).elim [] fun y =>
      inputOf 0 fun j => if j = c then bad else if j = third i c then y else [] := rfl
  have heard (y) (e : (if honest then t.sent 0 (third i c) else none) = some y) :
      n.hello (third i c) = y ∧ y.length = messageLength t.roles 0 (third i c) i := by
    split at e
    · exact (R.zero.2 _ n₂ y e).imp id fun k => k i n₁.symm
    · cases e
  obtain ⟨v, ev, bv⟩ := slice_of_length (x := inputAt c t.toTable i 1 bad honest) (by
    rw [input]
    rcases e : (if honest then t.sent 0 (third i c) else none) with _ | y
    · simp
    · exact Game.input_length _ _ _ (by omega) ((heard y e).2.trans_le (Game.messageLength_le ..)))
  have ev' : slice (inputAt c (t.sending sent) i x.step.val bad honest) = some v := by
    rw [← ev, xs, one, input, ← show sent 0 = t.sent 0 from R.zero.1]; rfl
  unfold called
  simp only [listed_bind, xs, one, ev, Option.bind_some, if_true, if_false, Nat.one_ne_zero]
  obtain ⟨r, er, g⟩ := spec_imp_exists (((L _ _).2 _).bind x st keys v H K.2)
  obtain ⟨r', er', g'⟩ := spec_imp_exists ((L _ _).1.advance _ x st v H)
  rw [if_neg (by omega), if_neg (not_not.2 K.1)] at g
  rw [if_neg (by omega)] at g'
  rw [er, value_ok]
  cases o : next (hashesAt C.toOutside T t.toTable i) (seedAt C.toOutside T t.toTable i) st (early _ x st) (bytes v.val) <;>
    rw [o] at g g' <;> rcases r with ⟨b, reply⟩ | _ <;> rcases r' with ⟨x', ct⟩ | _ <;> try first | exact g.elim | exact g'.elim
  · exact ⟨none, _, _, rfl, step_err ev' (by omega) er', R.stop i⟩
  rename_i o'
  obtain ⟨_, eb⟩ := bind_state er
  obtain rfl : x' = b.state := by simpa using And.left (by simpa using er'.symm.trans eb)
  obtain ⟨m₁, m₂, m₃⟩ := next_same o
  obtain ⟨g₁, -, g₂, g₃⟩ := g
  have digest : B.sha (runInput (roleByte n.roles) (identityKeys keys) fun j => if j = c then bad else n.hello j) =
      bytes b.digest.val := by
    rw [g₂, digestOf, show n.roles = st.roles from R.same.2.2.2.2.trans ro.symm]
    unfold runInput
    simp only [List.append_assoc]
    refine Eq.trans ?_ (C.digest T (t.fresh i) (t.coins i) _).symm
    congr 5
    funext j
    rw [bv, input] at o
    rcases e : (if honest then t.sent 0 (third i c) else none) with _ | y <;> rw [e] at o
    · have := Game.next_error (early := early _ x st) (Game.opened_nil (own := seedAt C.toOutside T t.toTable i) (st := st) (by omega))
      rw [show next _ _ _ _ [] = _ from o] at this; cases this
    obtain ⟨hy, ly⟩ := heard y e
    have len (j) (a : j ≠ c) : (if j = c then bad else if j = third i c then y else []).length = messageLength st.roles 0 j st.me := by
      rw [if_neg a, me, ro]
      rcases honest_cases z a with rfl | rfl
      · simp [n₁.symm, messageLength, bodyLength]
      · rw [if_pos rfl, ly]
    by_cases lb : bad.length = messageLength st.roles 0 c st.me
    swap
    · obtain ⟨_, p⟩ := Game.opened_long (own := seedAt C.toOutside T t.toTable i) (r := 0) one (c := c)
        (w := fun j => if j = c then bad else if j = third i c then y else []) (by simpa using lb) len
      have := Game.next_error (early := early _ x st) p
      rw [show next _ _ _ _ (inputOf 0 _) = _ from o] at this; cases this
    rw [one_heard H one (fun j => if a : j = c then by simp [a, lb] else len j a) o j, me]
    by_cases a : j = c
    · simp [a, z.symm]
    rcases honest_cases z a with rfl | rfl
    · simp [a, own]
    · simp [a, n₁, hy]
  have ct' : bytes ct.val = sealed _ o'.2 1 o'.1 := one ▸ g'.2
  refine ⟨some (bytes ct.val), _, _, congrArg some (Prod.ext ?_ rfl), step_ok ev' (by omega) er', ?_⟩
  · simp only [Option.map_some, Memo.output, s, one, if_true, digest, g₃, me, ct']
  simp only [Option.elim_some, Memo.output, s, xs, one, if_true, digest]
  refine R.moved g₁ (m₁.trans me) (m₂.trans ro) (by omega) nofun (fun _ => if_neg (by omega))
    (fun _ => ⟨_, rfl, rfl, by rw [g₃, me, ct'], ?_⟩) (absurd rfl ·)
  rw [g'.2, early_length o (by omega) (j := c) (me ▸ z.symm), one, me]
  simp [messageLength, bodyLength, z]
theorem checked_step (z : i ≠ c) (two : st.stage = 2) {d} (bound : t.bound i = some d) (own : n.digest i = some (bytes d.val)) :
    Agrees c C T keys n i bad (called c C T keys t i x bad ((if honest then t.sent 1 (third i c) else none).getD []))
      (Game.step C.toOutside T c (t.sending sent) i x (n.input c i bad honest).1 (n.input c i bad honest).2) := by
  let _ := C.X T (t.fresh i) (t.coins i)
  obtain ⟨-, xs, -, -⟩ := H.place
  obtain ⟨n₁, n₂, -⟩ := Game.third_ne z
  have hl := (third i c).isLt
  have cl := c.isLt
  have ld : (bytes d.val).length = 64 := by simp
  generalize hw : (if honest then t.sent 1 (third i c) else none).getD [] = w
  have form : w = [] ∧ (honest → n.digest (third i c) = none) ∨ honest ∧ ∃ d' y, d'.length = 64 ∧ n.digest (third i c) = some d' ∧
      sent 1 (third i c) = some y ∧ w = headOf (third i c) d' ++ y ∧ y.length = (third i c).val * 1568 := by
    cases honest
    · exact .inl ⟨hw.symm, nofun⟩
    rcases R.one _ n₂ with ⟨a, -, b⟩ | ⟨d', y, a₁, a₂, a₃, a₄, a₅⟩
    · exact .inl ⟨by rw [← hw, a]; rfl, fun _ => b⟩
    · exact .inr ⟨rfl, d', y, a₁, a₂, a₃, by rw [← hw, a₄]; rfl, a₅⟩
  obtain ⟨zs, ez, bz⟩ := slice_of_length (x := bad) (by omega)
  obtain ⟨ws, ew, bw⟩ := slice_of_length (x := w) (by
    rcases form with ⟨rfl, -⟩ | ⟨-, d', y, a, -, -, rfl, b⟩
    · simp
    · rw [List.length_append, headOf_length]; omega)
  have pass : (n.input c i bad honest) = (bad.drop 85, decide (honest ∧ bad.take 85 = headOf c (bytes d.val) ∧
      n.digest (third i c) = some (bytes d.val))) := by
    simp [Memo.input, s, two, own]
  rw [pass]
  generalize hp : decide (honest ∧ bad.take 85 = headOf c (bytes d.val) ∧ n.digest (third i c) = some (bytes d.val)) = p
  have input : inputAt c (t.sending sent) i x.step.val (bad.drop 85) p = (if p then sent 1 (third i c) else none).elim [] fun y =>
      inputOf 1 fun j => if j = c then bad.drop 85 else if j = third i c then y else [] := by rw [xs, two]; rfl
  obtain ⟨v, ev, bv⟩ := slice_of_length (x := inputAt c (t.sending sent) i x.step.val (bad.drop 85) p) (by
    rw [input]
    rcases e : (if p then sent 1 (third i c) else none) with _ | y
    · simp
    refine Game.input_length _ _ _ (by rw [List.length_drop]; omega) ?_
    split at e
    · rcases R.one _ n₂ with ⟨-, a, -⟩ | ⟨_, _, -, -, a, -, b⟩ <;> cases a.symm.trans e
      omega
    · cases e)
  unfold called
  simp only [xs, two, ez, ew, bound, Option.bind_some, if_true, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  obtain ⟨r, er, g⟩ := spec_imp_exists (((L _ _).2 _).checked ⟨x, d⟩ st (if lower i = c then zs else ws) (if lower i = c then ws else zs)
    H two)
  obtain ⟨r', er', g'⟩ := spec_imp_exists ((L _ _).1.advance _ x st v H)
  rw [if_neg (by omega)] at g'
  rw [er, value_ok]
  have ends : lower i = c ∧ higher i = third i c ∨ lower i ≠ c ∧ lower i = third i c ∧ higher i = c := ends_of z
  have good {q : Party} {a : Bytes} : named q (q.val * 1568) (bytes d.val) a = .ok () ↔
      a.length = 85 + q.val * 1568 ∧ a.take 85 = headOf q (bytes d.val) := by
    unfold named; split_ifs <;> simp_all
  by_cases both : named c (c.val * 1568) (bytes d.val) bad = .ok () ∧
      named (third i c) ((third i c).val * 1568) (bytes d.val) w = .ok ()
  · obtain ⟨⟨a₁, a₂⟩, a₃, a₄⟩ := both.imp good.1 good.1
    obtain ⟨hon, d', y, b₁, b₂, b₃, rfl, b₅⟩ := form.resolve_left fun k => by rw [k.1, List.length_nil] at a₃; omega
    rw [List.take_left' (by rw [headOf_length]; omega)] at a₄
    obtain rfl := headOf_inj a₄
    obtain rfl : p = true := by rw [← hp]; simp [hon, a₂, b₂]
    have joined : bytes v.val = 2 :: ((bytes (if lower i = c then zs else ws).val).drop 85 ++
        (bytes (if lower i = c then ws else zs).val).drop 85) := by
      have dw : (bytes ws.val).drop 85 = y := by rw [bw, List.drop_left' (by rw [headOf_length]; omega)]
      rw [bv, input, if_pos rfl, b₃, Option.elim_some, inputOf, apply_ite (fun s : Slice U8 => (bytes s.val).drop 85),
        apply_ite (fun s : Slice U8 => (bytes s.val).drop 85), dw, bz]
      exact congrArg _ (flat_ends z _ _)
    have free : unbound st.me (bytes d.val) (bytes (if lower i = c then zs else ws).val) (bytes (if lower i = c then ws else zs).val) =
        .ok (bytes v.val) := by
      rw [joined, me, unbound]
      rcases ends with ⟨e₁, e₂⟩ | ⟨e₀, e₁, e₂⟩
      · simp only [e₁, e₂, if_true, bz, bw, both.1, both.2]; rfl
      · simp only [e₂, e₀, if_false, bz, bw, both.1]
        rw [e₁, both.2]; rfl
    rw [free] at g
    change Gives r (next _ _ st (early _ x st) (bytes v.val)) _ at g
    cases o : next (hashesAt C.toOutside T t.toTable i) (seedAt C.toOutside T t.toTable i) st (early _ x st) (bytes v.val) <;>
      rw [o] at g g' <;> rcases r with ⟨x₁, reply⟩ | _ <;> rcases r' with ⟨x', ct⟩ | _ <;> try first | exact g.elim | exact g'.elim
    · exact ⟨none, _, _, rfl, step_err ev (by omega) er', R.stop i⟩
    have lz : zs.val.length = 85 + c.val * 1568 := by rw [← a₁, ← bz]; simp
    have lw : ws.val.length = 85 + (third i c).val * 1568 := by rw [← a₃, ← bw]; simp
    have same := checked_state (by split <;> omega) (by split <;> omega) er joined
    obtain ⟨m₁, m₂, m₃⟩ := next_same o
    refine ⟨some (bytes reply.val), _, _, congrArg some (Prod.ext (by simp [Memo.output, s, two]) rfl), step_ok ev (by omega) same, ?_⟩
    simp only [Option.elim_some, Memo.output, s, xs, two]
    exact R.moved g.1 (m₁.trans me) (m₂.trans ro) (by omega) nofun (fun _ => if_neg (by omega)) nofun fun _ => if_neg (by omega)
  have refused : ∃ k, unbound st.me (bytes d.val) (bytes (if lower i = c then zs else ws).val)
      (bytes (if lower i = c then ws else zs).val) = .error k := by
    rw [me, unbound]
    rcases ends with ⟨e₁, e₂⟩ | ⟨e₀, e₁, e₂⟩
    · simp only [e₁, e₂, if_true, bz, bw]
      revert both
      cases named c _ _ bad <;> cases named (third i c) _ _ w <;> simp [Bind.bind, Except.bind]
    · simp only [e₂, e₀, if_false, bz, bw]
      rw [e₁]
      revert both
      cases named c _ _ bad <;> cases named (third i c) _ _ w <;> simp [Bind.bind, Except.bind]
  obtain ⟨k, e⟩ := refused
  rw [e] at g
  have stops : ∃ k, opened (hashesAt C.toOutside T t.toTable i) (seedAt C.toOutside T t.toTable i) st (bytes v.val) = .error k := by
    rw [bv, input]
    cases p
    · exact ⟨_, Game.opened_nil (by omega)⟩
    obtain ⟨hon, a, b⟩ := of_decide_eq_true hp
    obtain ⟨-, d', y, b₁, b₂, b₃, rfl, b₅⟩ := form.resolve_left fun k => by rw [k.2 hon] at b; cases b
    obtain rfl : d' = bytes d.val := Option.some.inj (b₂.symm.trans b)
    rw [if_pos rfl, b₃]
    refine Game.opened_long (r := 1) two (c := c) (fun lb => both ⟨good.2 ⟨?_, a⟩, good.2 ⟨?_, ?_⟩⟩) fun j a => ?_
    · have := congrArg List.length a
      rw [headOf_length, List.length_take] at this
      simp [messageLength, bodyLength, me, z.symm] at lb
      omega
    · rw [List.length_append, headOf_length]; omega
    · exact List.take_left' (by rw [headOf_length]; omega)
    · rw [if_neg a, me]
      rcases honest_cases z a with rfl | rfl
      · simp [n₁.symm, messageLength, bodyLength]
      · simp [n₁, messageLength, bodyLength, b₅]
  obtain ⟨k', p'⟩ := stops
  have := Game.next_error (early := early _ x st) p'
  cases o : next (hashesAt C.toOutside T t.toTable i) (seedAt C.toOutside T t.toTable i) st (early _ x st) (bytes v.val) <;>
    rw [o] at g' this
  swap; · cases this
  rcases r with _ | _
  · exact g.elim
  rcases r' with _ | _
  · exact g'.elim
  exact ⟨none, _, _, rfl, step_err ev (by omega) er', R.stop i⟩

end Refine.Nunatak.Keygen.Linked
