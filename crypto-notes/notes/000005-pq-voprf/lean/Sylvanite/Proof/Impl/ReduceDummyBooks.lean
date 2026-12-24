import Sylvanite.Proof.Impl.ReduceDummyDefs
import Sylvanite.Proof.Impl.ReducePubTry
import Sylvanite.Proof.Impl.ReduceTable
import Sylvanite.Proof.Impl.ProtoServe
import Sylvanite.Proof.Math.Cost.DummyLaw
import Sylvanite.Proof.Math.Final.LawsLast
/-! books.rs on requests and calls of H2, and the strings that the simulated client reads. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Dummy
open Final Cost Hash Params Consts Seeding Function
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-! ### Kinds -/

theorem not_two {b : Bytes} (h : kindOf b ≠ 2) : ¬ two b := by
  rw [Reduce.kindOf_getD] at h; simp only [two, Bool.and_eq_true, decide_eq_true_eq]; tauto

theorem notCoins_of {b : Bytes} (h : kindOf b ∉ [0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x47]) :
    notCoins b := by
  rw [Reduce.kindOf_getD] at h
  simp only [List.mem_cons, List.not_mem_nil] at h
  simp only [notCoins, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
    decide_eq_false_iff_not]
  omega

theorem near_blend {H H' : Bytes → Block} (h : Near H H') (F) : Near H (blend notCoins H' F) :=
  fun b h1 h2 => by rw [blend, if_pos h1, h b h1 h2]

theorem strm_blend (h : C.Fits) (H' F : Bytes → Block) {k : ℕ}
    (hk : k ∈ [0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x47]) (σ sid) :
    C.strm (blend notCoins H' F) k σ sid = C.strm F k σ sid := by
  funext j
  have hk' : k < 256 := by simp at hk; omega
  have e := kindOf_eq h.id hk' (by omega : 0 < 2 ^ 32)
    (wordAt_streamIn (tg C.id k 0) σ (BitVec.ofNat 64 sid) (BitVec.ofNat 64 j))
  rw [Reduce.kindOf_getD] at e
  refine if_neg ?_
  simp only [notCoins, e, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  refine ⟨by simp [streamIn, hashIn], ?_⟩
  simp at hk; omega

theorem blindTape_blend (h : C.Fits) (H' F : Bytes → Block) (σ) :
    C.blindTape (blend notCoins H' F) σ = C.blindTape F σ := by
  funext j
  rcases j with _ | _ | _ | _ | _ | _ | _ <;> exact strm_blend h _ _ (by simp) _ _

variable (T : Setting C N) {H O : Bytes → Block}

theorem notCoins_enc (q : (C.seeding N).Q) (hq : ∀ σ, q ≠ .inr (.btape σ)) (i) :
    notCoins (T.β.enc ⟨q, i⟩) := by
  refine notCoins_of ?_
  rcases q with (q | q | q) | q
  · have := kindOf_hEnc (w := T.E.w) N T.fits ⟨q, i⟩
    change kindOf (C.hEnc N T.E.w ⟨q, i⟩) ∉ _
    simp at this ⊢; omega
  · have := T.E.kcl ⟨q, i⟩
    change kindOf (T.E.cl.enc ⟨q, i⟩) ∉ _
    simp; omega
  · have := T.E.kpk ⟨q, i⟩
    change kindOf (T.E.pk.enc ⟨q, i⟩) ∉ _
    simp; omega
  · have hx := xTag_mem N T.fits ⟨q, i⟩
    change kindOf (C.xEnc N T.E.w ⟨q, i⟩) ∉ _
    rw [kindOf_eq T.fits.id (by have := hx.1; simp at this; omega) hx.2 (C.wordAt_xEnc N T.E.w ⟨q, i⟩)]
    rcases q with _ | _ | _ | _ | _ | _ | _ | σ
    case btape => exact absurd rfl (hq σ)
    case ktape =>
      rcases i with _ | x
      · simp [xTag]
      · have := keyKind_mem x.1; simp only [xTag]; simp at this ⊢; omega
    all_goals simp [xTag]

theorem typedFn_near (h : Near H O) {q : (C.seeding N).Q} (h2 : isH2 (.inr q) = false)
    (hq : ∀ σ, q ≠ .inr (.btape σ)) : T.β.typedFn O q = T.β.typedFn H q :=
  congrArg (fun w => (T.β.split q w).1) (funext fun i =>
    h _ (notCoins_enc T q hq i) (not_two (T.kindOf_enc q h2 i)))

theorem clFn_near (h : Near H O) : T.clFn O = T.clFn H :=
  funext fun q => typedFn_near T h (q := .inl (.inr (.inl q))) rfl fun _ e => by cases e

theorem hc_near (h : Near H O) (kid t ct y z) : T.β.typedFn O (.inl (.inl (.hc kid t ct y z))) =
    T.β.typedFn H (.inl (.inl (.hc kid t ct y z))) := typedFn_near T h rfl fun _ e => by cases e

/-- Strings, and typed calls of H2. -/
def wOut : TQ C N → ℕ
  | .inl _ => 1
  | q => if isH2 q then 1 else 0

theorem under_out : Under (wOut (C := C) (N := N)) 0 1 := by
  rintro ((( _ | _ | _ | _ | _ | _) | _) | _) <;> exact le_rfl

def wTape : (C.seeding N).Q → ℕ
  | .inr (.btape _) => 1
  | _ => 0

theorem lift_tape {α} (c : (C.suite N).M α) : ((C.seeding N).lift c).Cost wTape 0 := by
  refine Comp.Cost.subst (w := fun _ => 0) (fun q => ?_) (Comp.Cost.zero c)
  rcases q with (_ | _ | _ | _ | _ | _) | _
  case inl.kid =>
    exact .bind' (Comp.Cost.ask _) (fun _ => .bind (Comp.Cost.ask _) fun _ => Comp.Cost.ask _) le_rfl
  all_goals exact Comp.Cost.ask _

theorem up_tape {α} {c : (C.seeding N).M α} (h : c.Cost wTape 0) :
    (liftR c : Comp (TQ C N) (TR C N) α).Cost (Sum.elim (fun _ => 0) wTape) 0 := Comp.Cost.liftR h

theorem eval_near (h : Near H O) {α} {c : Comp (TQ C N) (TR C N) α} (h1 : c.Cost wOut 0)
    (h2 : c.Cost (Sum.elim (fun _ => 0) wTape) 0) :
    (c.subst T.β.lower).eval (R := Bridge.RB Bytes Block) O =
      (c.subst T.β.lower).eval (R := Bridge.RB Bytes Block) H := by
  rw [T.eval_subst_lower, T.eval_subst_lower]
  refine eval_unread ?_ (h1.add h2)
  rintro (b | q) e
  · simp [wOut] at e
  · refine typedFn_near T h ?_ ?_
    · by_contra c; simp [wOut, c] at e
    · rintro σ rfl; simp [wTape] at e

theorem out_validate (pk r) : (T.sch.validate pk r).Cost wOut 0 := by
  simpa using T.w_validate under_out pk r
theorem out_stored (sh r) : (T.sch.stored sh r).Cost wOut 0 :=
  (under_out.up ((w_loadShort sh).map _)).map _
theorem out_start (ck t l) : (T.sim.start ck t l).Cost wOut 0 := by
  simpa using T.w_start under_out ck t l

theorem validate_near (h : Near H O) (pk r) :
    (T.strS.validate pk r).eval O = (T.strS.validate pk r).eval H := by
  refine eval_near T h (out_validate T pk r) ((up_tape (Comp.Cost.map ?_ _)).map _)
  unfold wValidate; split
  exacts [lift_tape _, .pure _ _]

theorem stored_near (h : Near H O) (sh r) :
    (T.strS.stored sh r).eval O = (T.strS.stored sh r).eval H := by
  refine eval_near T h (out_stored T sh r) ((up_tape (Comp.Cost.map ?_ _)).map _)
  unfold loadShort; split
  · exact .pure _ _
  refine .bind (m := 0) (lift_tape _) fun r => ?_
  split
  swap; · exact .pure _ _
  exact .bind' (.bind (m := 0) (Comp.Cost.ask _) fun _ => Comp.Cost.ask _) (fun _ => .pure _ 0) le_rfl

theorem start_near (h : Near H O) (ck t l) :
    (T.strX.start ck t l).eval O = (T.strX.start ck t l).eval H := by
  refine eval_near T h (out_start T ck t l) ?_
  dsimp only [Setting.sim, clientSim]; split
  swap; · exact .pure _ _
  split_ifs
  exacts [.pure _ _, (up_tape (lift_tape _)).map _]

theorem lower_quiet {α} {c : Comp (TQ C N) (TR C N) α} (h : c.Cost wOut 0) :
    (c.subst T.β.lower).Cost (R := Bridge.RB Bytes Block) (fun b => if two b then 1 else 0) 0 := by
  induction c with
  | pure a => exact .pure _ _
  | sample p k ih => exact .sample _ _ _ fun b => ih b (h.of_sample b)
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h.of_query
    refine Comp.Cost.bind (m := 0) (n := 0) ?_ fun r => ih r (by simpa using h2 r)
    rcases q with b | q
    · simp [wOut] at h1
    have hq : isH2 (.inr q) = false := by by_contra c; simp [wOut, c] at h1
    suffices ∀ l, (T.β.readList q l).Cost (fun b => if two b then 1 else 0) 0 from (this _).map _
    intro l
    induction l with
    | nil => exact .pure _ _
    | cons i l ih' =>
      exact Comp.Cost.query' (n := 0) (fun _ => ih'.map _)
        (by rw [if_neg (not_two (T.kindOf_enc q hq i))])

theorem quiet : let w := fun b => if two b then 1 else 0
    (∀ pk r, (T.strS.validate pk r).Cost w 0) ∧ (∀ sh r, (T.strS.stored sh r).Cost w 0) ∧
    (∀ ck t l, (T.strX.start ck t l).Cost w 0) ∧ ∀ st r, (T.strX.finish st r).Cost w 0 :=
  ⟨fun pk r => lower_quiet T (out_validate T pk r), fun sh r => lower_quiet T (out_stored T sh r),
    fun ck t l => lower_quiet T (out_start T ck t l),
    fun st r => lower_quiet T (T.w_finish under_out st r)⟩

theorem parse_two (b) (h : ¬ two b) : T.strL.parse b = none := by
  change (partialInv (h2In C) b).map _ = none
  rw [partialInv_none.2, Option.map_none]
  rintro ⟨k, rfl⟩
  have := T.kindOf_h2In k
  rw [Reduce.kindOf_getD] at this
  refine h ?_
  simp only [two, this, decide_true, Bool.and_true, decide_eq_true_eq]
  simp [h2In, frame, Fips202.length_bytesOfLane]

/-! ### Outputs -/

theorem take_bytes (ws : List Word) (n) : (bytes ws).take (8 * n) = bytes (ws.take n) := by
  rcases Nat.le_total n ws.length with h | h
  · conv_lhs => rw [← List.take_append_drop n ws, bytes_append]
    exact List.take_left' (by simp [h])
  · rw [List.take_of_length_le h, List.take_of_length_le (by simp; omega)]

theorem lastOut (q r) : T.strL.out q r = (Hash.bytes (List.ofFn r)).take num(digestBytes) := by
  change bytes (List.ofFn (digest r)) = _
  rw [take_bytes _ num(digestWords)]
  refine congrArg _ (List.ext_getElem (by simp) ?_)
  intro i h1 h2
  simp only [digest, List.getElem_take, List.getElem_ofFn]; rfl

theorem patch (q r y) (hy : y.length = num(digestBytes)) :
    T.strL.patch q r y = block [y ++ (Hash.bytes (List.ofFn r)).drop num(digestBytes)] := by
  funext i
  change (if i.val < num(digestWords) then wordAt y i else r i) = wordAt (y ++ _) i
  split
  · unfold wordAt
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  · have : r i = wordAt (bytes (List.ofFn r)) i := by
      rw [wordAt_bytes, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [this]
    unfold wordAt
    rw [List.drop_append, List.drop_of_length_le (l := y) (by omega), List.nil_append, List.drop_drop, hy]
    congr 3; omega

/-! ### The code -/

theorem vec_of (s : Slice U8) : alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃ r => r.val = s.val ⦄ :=
  WP.spec_mono (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl) fun v h => by rw [h]; rfl

theorem join_val (a b : Slice U8) (h : a.length + b.length ≤ Usize.max) :
    books.join a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  unfold books.join
  step with vec_of as ⟨o, ho⟩
  step with Table.extend_u8 as ⟨r, hr⟩
  rw [hr, ho]

theorem req_id_spec (wf : Ctx.WF cx C) (p req : Slice U8) (h : p.length + req.length ≤ Usize.max) :
    books.req_id cx p req ⦃ k => bv k = bs p ++ T.strS.reqId (bs req) ∧ k.length ≤ p.length + req.length ⦄ := by
  change _ ⦃ k => _ = _ ++ (bs req).take (8 * P.ctWords) ∧ _ ⦄
  have e : ctLen P = P.ctWords := by simp only [ctWords, ctLen, mul_assoc]
  obtain ⟨-, -, -, -, a, b⟩ := wf.prods
  have := packed_le a wf.num.small.1 wf.num.comp.2.1
  have := packed_le b wf.num.small.1 wf.num.comp.2.2.2.2.1
  have um := usize_max_ge
  unfold books.req_id
  step with ct_words_spec wf as ⟨i, hi⟩
  have : 8 * i.val ≤ Usize.max := by rw [hi, ctLen]; omega
  step as ⟨n, hn⟩
  rw [← e, ← hi, ← hn]
  split
  · step with join_val as ⟨k, hk⟩
    rw [List.take_of_length_le (by simp; scalar_tac)]
    simp [bv, bs, hk, bytesV]
  · step as ⟨s, hs, hl⟩
    step with join_val as ⟨k, hk⟩
    refine ⟨?_, by simp [hk]; scalar_tac⟩
    simp [bv, bs, hk, hs, bytesV, List.slice]

theorem umax64 {n : ℕ} (h : n ≤ Usize.max) : n < 2 ^ 64 := by
  rw [Usize.max_def, Usize.numBits_def] at h
  cases System.Platform.numBits_eq <;> simp_all <;> omega

/-- The eight bytes at `o`. -/
def laneAt (b : Bytes) (o : ℕ) : Word := Fips202.laneOfBytes ((b.drop o).take 8)

theorem word_spec (b : Slice U8) (o : Usize) : books.word b o ⦃ r =>
    r.map (·.bv) = if o.val + 8 ≤ b.length then some (laneAt (bs b) o.val) else none ⦄ := by
  unfold books.word
  dsimp only
  split
  · rw [if_neg (by scalar_tac)]; simp
  step as ⟨i2, h2⟩
  split
  · rw [if_neg (by scalar_tac)]; simp
  rw [if_pos (by scalar_tac)]
  step as ⟨i3, h3⟩
  step as ⟨s, hs, hl⟩
  have e : bytesV s.val = ((bs b).drop o.val).take 8 := by
    simp [bs, hs, bytesV, List.slice, h3, List.map_take, List.map_drop]
  step with bytes_to_words_spec' as ⟨r, _, hr⟩
  obtain ⟨w, rfl, hw⟩ := hr [laneAt (bs b) o.val] (by
    rw [laneAt, ← e, bytes_cons, bytes_nil, List.append_nil,
      bytesOfLane_laneOfBytes (by simp; scalar_tac)])
  have hlen : w.val.length = 1 := by simpa [wordsV] using congrArg List.length hw
  step as ⟨x, hx⟩
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 hlen
  simp [wordsV, hy] at hw hx
  simp [hx, hw]

def fieldEnd (b : Bytes) (o : ℕ) : Option ℕ :=
  if o + 8 + (laneAt b o).toNat ≤ b.length then some (o + 8 + (laneAt b o).toNat) else none

theorem field_spec (b : Slice U8) (o : Usize) :
    books.field b o ⦃ r => r.map (·.val) = fieldEnd (bs b) o.val ⦄ := by
  have hb : (bs b).length = b.length := length_bytesV _
  unfold books.field fieldEnd
  step with word_spec as ⟨r, hr⟩
  split at hr
  swap
  · obtain rfl := Option.map_eq_none_iff.1 hr
    rw [if_neg (by omega)]; simp
  obtain ⟨n, rfl, hn⟩ := Option.map_eq_some_iff.1 hr
  have hn' : (laneAt (bs b) o.val).toNat = n.val := by rw [← hn]; rfl
  rw [hn', hb]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have h3 : (UScalar.cast .U64 i2).val = i2.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (umax64 (by scalar_tac))
  simp only [Std.lift, bind_tc_ok]
  split
  · rw [if_neg (by scalar_tac)]; simp
  rw [if_pos (by scalar_tac)]
  step as ⟨i4, h4⟩
  have h5 : (UScalar.cast .Usize n).val = n.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  step as ⟨i6, h6⟩
  simp [h6, h5, h4]

theorem fieldEnd_of {b p f rest : Bytes} {o : ℕ}
    (e : b = p ++ (Fips202.bytesOfLane (BitVec.ofNat 64 f.length) ++ (f ++ rest))) (ho : p.length = o)
    (hl : b.length < 2 ^ 64) : fieldEnd b o = some (o + 8 + f.length) := by
  have len := congrArg List.length e
  simp only [List.length_append, Fips202.length_bytesOfLane] at len
  have : (laneAt b o).toNat = f.length := by
    rw [laneAt, e, List.drop_left' ho, List.take_left' (Fips202.length_bytesOfLane _),
      laneOfBytes_bytesOfLane, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [fieldEnd, this, if_pos (by omega)]

/-- The field that starts at `o` and ends at `e`. -/
def fld (b : Bytes) (o e : ℕ) : Bytes := (b.drop (o + 8)).take (e - (o + 8))

theorem of_fieldEnd {b : Bytes} {o e : ℕ} (h : fieldEnd b o = some e) : o + 8 ≤ e ∧ e ≤ b.length ∧
    (fld b o e).length = e - (o + 8) ∧
    b.drop o = Fips202.bytesOfLane (BitVec.ofNat 64 (fld b o e).length) ++ (fld b o e ++ b.drop e) := by
  unfold fieldEnd at h
  split at h
  swap; · cases h
  obtain rfl := Option.some.inj h
  have l : (fld b o (o + 8 + (laneAt b o).toNat)).length = (laneAt b o).toNat := by simp [fld]; omega
  refine ⟨by omega, ‹_›, by omega, ?_⟩
  rw [l, BitVec.ofNat_toNat, BitVec.setWidth_eq, fld, Nat.add_sub_cancel_left,
    ← List.drop_drop (j := o + 8), List.take_append_drop, laneAt, bytesOfLane_laneOfBytes (by simp; omega), ← List.drop_drop,
    List.take_append_drop]

theorem exists_encD {b : Bytes} (h : b.length = num(digestBytes)) : ∃ d : Digest, encD d = b := by
  refine ⟨fun i => wordAt b i, ?_⟩
  have : ∀ n (b : Bytes), b.length = 8 * n → bytes (List.ofFn fun i : Fin n => wordAt b i) = b := by
    intro n
    induction n with
    | zero => intro b h; simp [List.length_eq_zero_iff.1 h]
    | succ n ih =>
      intro b h
      have l : (b.take 8).length = 8 := by simp; omega
      rw [List.ofFn_succ, bytes_cons]
      conv_rhs => rw [← List.take_append_drop 8 b, ← ih (b.drop 8) (by simp; omega),
        ← bytesOfLane_laneOfBytes l]
      congr 3
      funext i
      conv_lhs => rw [← List.take_append_drop 8 b]
      exact wordAt_succ l _ _
  exact this num(digestWords) b h

theorem shape {b : Bytes} {k} (e : h2In C k = b) (hl : b.length < 2 ^ 64) : 8 ≤ b.length ∧
    laneAt b 0 = tg C.id 2 0 ∧ fieldEnd b 8 = some num(digestBytes + 16) ∧ ∃ e1 e2, fieldEnd b num(digestBytes + 16) = some e1 ∧
      fieldEnd b e1 = some e2 ∧ fieldEnd b e2 = some b.length := by
  obtain ⟨d, t, x, F⟩ := k
  have ld : (encD d).length = num(digestBytes) := by simp [encD]
  have l8 := Fips202.length_bytesOfLane
  have e' := e.symm
  simp only [h2In, frame, List.flatMap_cons, List.flatMap_nil, List.append_assoc] at e'
  have len := congrArg List.length e'
  simp only [List.length_append, l8, ld, List.length_nil] at len
  refine ⟨by omega, e ▸ wordAt_frame .., ?_, num(digestBytes + 24) + t.length, num(digestBytes + 32) + t.length + x.length, ?_, ?_, ?_⟩
  · rw [fieldEnd_of e' (l8 _) hl, ld]
  · rw [← List.append_assoc, ← List.append_assoc] at e'
    exact fieldEnd_of e' (by simp [l8, ld]) hl
  · rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc] at e'
    rw [fieldEnd_of e' (by simp [l8, ld]; omega) hl]; congr 1; omega
  · rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc, ← List.append_assoc] at e'
    rw [fieldEnd_of e' (by simp [l8, ld]; omega) hl]; congr 1; omega

theorem of_shape {b : Bytes} {e1 e2} (h8 : 8 ≤ b.length) (h0 : laneAt b 0 = tg C.id 2 0)
    (h1 : fieldEnd b 8 = some num(digestBytes + 16)) (h2 : fieldEnd b num(digestBytes + 16) = some e1) (h3 : fieldEnd b e1 = some e2)
    (h4 : fieldEnd b e2 = some b.length) :
    ∃ d F, encD d = fld b 8 num(digestBytes + 16) ∧ b = h2In C (d, fld b num(digestBytes + 16) e1, fld b e1 e2, F) := by
  obtain ⟨-, -, l1, a1⟩ := of_fieldEnd h1
  obtain ⟨d, hd⟩ := exists_encD l1
  refine ⟨d, fld b e2 b.length, hd, ?_⟩
  simp only [h2In, frame, List.flatMap_cons, List.flatMap_nil, List.append_assoc, hd]
  have a4 := (of_fieldEnd h4).2.2.2
  rw [List.drop_length] at a4
  rw [← a4, ← (of_fieldEnd h3).2.2.2, ← (of_fieldEnd h2).2.2.2, ← a1, ← h0, laneAt, List.drop_zero,
    bytesOfLane_laneOfBytes (by simp; omega), List.take_append_drop]

theorem parse_spec (wf : Ctx.WF cx C) (b : Slice U8) : books.parse cx b ⦃ o =>
    o.map (fun x => (bv x.1, bv x.2.1, bv x.2.2)) = T.strL.parse (bs b) ∧
      ∀ x ∈ o, x.2.1.length + x.2.2.length ≤ b.length ⦄ := by
  have hb : (bs b).length = b.length := length_bytesV _
  have hl : (bs b).length < 2 ^ 64 := by rw [hb]; exact umax64 b.property
  have no : (∀ k, h2In C k ≠ bs b) → (.ok none : Result (Option (alloc.vec.Vec U8 × alloc.vec.Vec U8 ×
      alloc.vec.Vec U8))) ⦃ o => o.map (fun x => (bv x.1, bv x.2.1, bv x.2.2)) = T.strL.parse (bs b) ∧
      ∀ x ∈ o, x.2.1.length + x.2.2.length ≤ b.length ⦄ := fun h => (WP.spec_ok _).2 ⟨by
    change none = (partialInv (h2In C) _).map _
    rw [partialInv_none.2 fun ⟨k, e⟩ => h k e]; rfl, by simp⟩
  unfold books.parse params.DIGEST_BYTES
  simp only [bind_tc_ok, add_lit (a := 16#usize) (b := num(digestBytes)#usize) num(digestBytes + 16)#usize (by simp),
    add_lit (a := 24#usize) (b := num(digestBytes)#usize) num(digestBytes + 24)#usize (by simp)]
  step with word_spec as ⟨o, ho⟩
  rcases o with _ | w
  · refine no fun k e => ?_
    have := (shape e hl).1
    rw [if_pos (by rw [← hb]; simpa using this)] at ho; cases ho
  split at ho
  swap; · cases ho
  rename_i h8
  have ho : w.bv = laneAt (bs b) 0 := Option.some.inj ho
  dsimp only
  step with tag_spec wf as ⟨tw, ht⟩
  have ht : tw.bv = tg C.id 2 0 := by simpa [tags.H2] using ht
  split
  · rename_i c
    refine no fun k e => ?_
    have : w = tw := UScalar.eq_of_val_eq (congrArg BitVec.toNat (ho.trans ((shape e hl).2.1.trans ht.symm)))
    simp [this] at c
  rename_i c
  have c : w = tw := UScalar.eq_of_val_eq (by simpa using c)
  step with field_spec as ⟨o1, f0⟩
  change _ = fieldEnd _ 8 at f0
  rcases o1 with _ | e0
  · exact no fun k e => by rw [(shape e hl).2.2.1] at f0; cases f0
  have g0 : ∀ k, h2In C k = bs b → e0.val = num(digestBytes + 16) := fun k e =>
    Option.some.inj (f0.trans (shape e hl).2.2.1)
  step with field_spec as ⟨o2, f1⟩
  rcases o2 with _ | e1
  · refine no fun k e => ?_
    obtain ⟨-, -, -, _, _, a, -⟩ := shape e hl
    rw [g0 k e, a] at f1; cases f1
  step with field_spec as ⟨o3, f2⟩
  rcases o3 with _ | e2
  · refine no fun k e => ?_
    obtain ⟨-, -, -, _, _, a, a', -⟩ := shape e hl
    rw [g0 k e, a] at f1; obtain rfl := Option.some.inj f1
    rw [a'] at f2; cases f2
  step with field_spec as ⟨o4, f3⟩
  have g3 : ∀ k, h2In C k = bs b → fieldEnd (bs b) e2.val = some (bs b).length := fun k e => by
    obtain ⟨-, -, -, _, _, a, a', a''⟩ := shape e hl
    rw [g0 k e, a] at f1; obtain rfl := Option.some.inj f1
    rw [a'] at f2; obtain rfl := Option.some.inj f2
    exact a''
  rcases o4 with _ | e3
  · exact no fun k e => by rw [g3 k e] at f3; cases f3
  dsimp only
  split
  · rename_i c0
    exact no fun k e => by have := g0 k e; scalar_tac
  rename_i c0
  have c0 : e0.val = num(digestBytes + 16) := by scalar_tac
  split
  · rename_i c3
    refine no fun k e => ?_
    have := Option.some.inj (f3.trans (g3 k e)); scalar_tac
  rename_i c3
  have c3 : e3.val = (bs b).length := by scalar_tac
  simp only [Option.map_some] at f0 f1 f2 f3
  rw [c0] at f0 f1; rw [c3] at f3
  obtain ⟨d, F, hd, e⟩ := of_shape (by rw [hb]; simpa using h8) (ho.symm.trans (c ▸ ht)) f0.symm f1.symm f2.symm f3.symm
  obtain ⟨a1, a2, -⟩ := of_fieldEnd f1.symm
  obtain ⟨a3, a4, -⟩ := of_fieldEnd f2.symm
  have um := usize_max_ge
  step as ⟨r, hr⟩
  step as ⟨s, hs, ls⟩
  step with Table.extend_u8 as ⟨r1, hr1⟩
  step as ⟨s1, hs1, ls1⟩
  step with vec_of as ⟨v, hv⟩
  step as ⟨i3, h3⟩
  step as ⟨s2, hs2, ls2⟩
  step with vec_of as ⟨v1, hv1⟩
  refine ⟨?_, by
    rintro _ ⟨rfl⟩
    have := congrArg List.length hv; have := congrArg List.length hv1
    simp only [Slice.length, alloc.vec.Vec.length] at *; omega⟩
  change _ = (partialInv (h2In C) _).map _
  rw [e, parse_h2In _ (e ▸ hl)]
  simp only [Option.map_some, kref, hd, ← wf.num.id]
  simp [bv, bs, hr1, hr, hs, hv, hs1, hv1, hs2, h3, fld, bytesV, List.slice, List.map_take, List.map_drop]

end Sylvanite.Impl.Dummy
