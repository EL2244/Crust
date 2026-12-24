import DealtWrap.Protocol.Witness.Steps
/-! # A run in closed form -/
noncomputable section
namespace DealtWrap.Protocol.Witness
open Common Finset Classical Function
open Common.Hop (fixed_bind fixed_map fixed_pure)
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] lock check Test response setValues

/-- The fixed values with the draw for the set. -/
structure Base where (W : World) (ch : Change) (o : Side) (p : Plan) (sh : Party five → SetShare)
namespace Base
variable (b : Base)
def share : Party five → SetShare := b.ch.set ∘ b.sh
def sum : SetShare := b.o.forSet + ∑ i ∈ honest members, b.share i
def g : Signers five := ⟨members, b.o.holds, b.sum.1, if b.o.holds then 0 else b.W.G (.tag 0 b.sum.1.2.2.2.1), b.share⟩
def cor : SetStored := setValues b.o.holds b.W.A b.W.s b.sum.1 - b.sum.2
def outside : SetShare := b.o.forSet + (0, b.cor)
def D : Vec 5 Fq := 4 + (weight members 2 • b.W.points 2 + (b.share 2).1.2.2.1) + (weight members 3 • b.W.points 3 + (b.share 3).1.2.2.1) +
  weight members 1 • b.W.points 1 + b.o.forSet.1.2.2.1 + b.p.shift
def Ok : Prop := ∀ j, 8 ≤ (b.D j).val
def chk : Nine := (if b.Ok then check b.W.A b.W.t b.D (b.share 2) + check b.W.A b.W.t b.D (b.share 3) else 0 + 0) +
  check b.W.A b.W.t b.D b.outside
def Opens : Prop := b.ch = .check ∨ b.W.G (.tag 0 b.chk) = b.g.dg
def held : Log five := (Log.empty.hold 0 2 b.D).hold 0 3 b.D
def log : Log five := if b.o.holds then .empty else if b.Ok then (if b.Opens then (b.held.finish 0 2).finish 0 3 else b.held) else .empty
def y : SetShare × Option (Vec 5 Fq) × Nine := if b.o.holds then (b.outside, none, 0) else (b.outside, some b.D, b.chk)
/-- Both members can sign. -/
def Ready : Prop := b.o.holds ∨ (b.Ok ∧ b.Opens)
theorem log_records (a i) : b.log.records a i = none := by unfold log; split_ifs <;> rfl
theorem log_started : b.log.started = ∅ := by unfold log; split_ifs <;> rfl
theorem ready_iff {i} (hi : i = 2 ∨ i = 3) : (b.g.holds ∨ i ∈ b.log.ready 0) ↔ b.Ready := by
  unfold log Ready g
  by_cases h : b.o.holds
  · simp [h]
  · by_cases k : b.Ok
    · by_cases c : b.Opens
      · rcases hi with rfl | rfl <;> simp [h, k, c, Log.finish]
      · simp [h, k, c, held, Log.hold, Log.empty]
    · simp [h, k, Log.empty]
theorem log_vector (h : b.Ready) {i} (hi : i = 2 ∨ i = 3) : b.log.vector 0 i = b.y.2.1 := by
  unfold log y
  by_cases c : b.o.holds
  · simp only [if_pos c]; rfl
  · obtain ⟨k, c'⟩ := h.resolve_left c
    simp only [if_neg c, if_pos k, if_pos c']
    rcases hi with rfl | rfl <;> simp [Log.finish, held, Log.hold]
end Base
theorem two : (2 : Party five) ∈ honest members := by decide
theorem three : (3 : Party five) ∈ honest members := by decide
theorem one_update {V : Type} {_ : DecidableEq (Fin 1)} (f : Fin 1 → V) (v : V) : update f 0 v = fun _ => v :=
  funext fun i => by rw [Subsingleton.elim i 0, update_self]

theorem run_setup (W : World) (ch o p) : lawWith (serve W ch) (setup W.a₀ W.t (W.points 1) o p) ⟨fun _ => none, fun _ => none, .empty⟩ =
    (unif (Party five → SetShare)).map fun sh => let b : Base := ⟨W, ch, o, p, sh⟩; (b.y, St b.g (fun _ => none) b.log) := by
  have e : serve W ch (.set 0 members o.holds o.forSet) ⟨fun _ => none, fun _ => none, .empty⟩ = (unif (Party five → SetShare)).map fun sh =>
      let b : Base := ⟨W, ch, o, p, sh⟩; (some (b.cor, b.g.dg), St b.g (fun _ => none) .empty) := by
    rw [serve, changed, if_pos ⟨rfl, by decide⟩]
    refine congrArg _ (funext fun sh => ?_)
    let b : Base := ⟨W, ch, o, p, sh⟩
    refine Eq.trans (?_ : _ = PMF.pure (some (b.cor, b.g.dg), ⟨update (fun _ => none) 0 (some b.g), fun _ => none, .empty⟩))
      (by rw [one_update]; rfl)
    obtain ⟨holds, x, y, z⟩ := o
    cases holds <;> rfl
  rw [setup, lawWith_call_seq, e, PMF.bind_map, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun sh => ?_)
  let b : Base := ⟨W, ch, o, p, sh⟩
  simp only [comp, Option.getD_some]
  by_cases h : o.holds
  · rw [if_pos h, lawWith_pure, Base.y, Base.log, if_pos h, if_pos h]; rfl
  have hb : b.g.holds = false := Bool.eq_false_iff.2 h
  rw [if_neg h, Base.y, Base.log, if_neg h, if_neg h]
  rw [lawWith_call_seq, on_point (g := b.g) two hb, PMF.pure_bind, lawWith_call_seq, on_point (g := b.g) three hb, PMF.pure_bind]
  change (serve W ch (.check 2 0 b.D) _).bind _ = _
  by_cases k : b.Ok
  · rw [on_check two hb ⟨k, .inl rfl⟩, PMF.pure_bind]
    change (serve W ch (.check 3 0 b.D) _).bind _ = _
    rw [on_check three hb ⟨k, .inl rfl⟩, PMF.pure_bind, if_pos k]
    have ec : check W.A W.t b.D (b.share 2) + check W.A W.t b.D (b.share 3) + check W.A W.t b.D b.outside = b.chk := by
      rw [Base.chk, if_pos k]
    change (serve W ch (.ready 2 0 (check W.A W.t b.D (b.share 2) + check W.A W.t b.D (b.share 3) + check W.A W.t b.D b.outside))
      (St b.g _ b.held)).bind (fun r => (serve W ch (.ready 3 0 (check W.A W.t b.D (b.share 2) + check W.A W.t b.D (b.share 3) +
        check W.A W.t b.D b.outside)) r.2).bind fun r => .pure ((b.outside, some b.D, check W.A W.t b.D (b.share 2) +
          check W.A W.t b.D (b.share 3) + check W.A W.t b.D b.outside), r.2)) = _
    rw [ec]
    by_cases c : b.Opens
    · rw [on_ready (by simp [Base.held, Log.hold]) c, PMF.pure_bind, on_ready (by simp [Base.held, Log.hold, Log.finish]) c,
        PMF.pure_bind, if_pos c]
    · rw [no_ready (.inr c), PMF.pure_bind, no_ready (.inr c), PMF.pure_bind, if_neg c]
  · rw [no_check k, PMF.pure_bind]
    change (serve W ch (.check 3 0 b.D) _).bind _ = _
    rw [no_check k, PMF.pure_bind, if_neg k]
    change (serve W ch (.ready 2 0 _) _).bind (fun r => (serve W ch (.ready 3 0 _) r.2).bind fun r => .pure (_, r.2)) = _
    rw [no_ready (.inl rfl), PMF.pure_bind, no_ready (.inl rfl), PMF.pure_bind, Base.chk, if_neg k]; rfl

/-- The draws for the attempt. -/
structure Full extends Base where (sh' : Party five → TryShare) (κ : K) (m' : Vec 6 ℤ) (u : Vec 6 (ZMod 16))
namespace Full
variable (f : Full)
def tsum : TryShare := f.o.forTry + ∑ i ∈ honest members, f.sh' i
def m : Vec 5 ℤ := f.W.G (.stream slot f.κ)
def d : Drawn := .of f.W.A (Gyre.Online.maskSample f.W.A (f.m, f.m')) f.tsum.1.2 f.u
def textW : Text 1536 4 := .of 4 fun j => (f.d.w1 j).val
def textV : Text 1536 19 := .of 19 fun j => (f.d.V j).val / 16
def ctW₀ : Text 1536 4 := f.textW + f.W.G (.padW slot f.tsum.1.1)
def ctV₀ : Text 1536 19 := f.textV + f.W.G (.padV slot f.tsum.1.1)
def dg₀ : Dig := f.W.G (.dig slot f.tsum.1.1 f.ctW₀ (f.W.G (.digV slot f.ctV₀)))
def cor' : K := f.κ + onVec f.g.keys.1 f.tsum.1.2 + onDig f.g.keys.2.1 f.dg₀ - f.tsum.2
def e : Entry five := ⟨f.sh', f.dg₀, f.m, f.d⟩
def E : Slot five → Option (Entry five) := update (fun _ => none) slot (some f.e)
theorem E_slot : f.E slot = some f.e := update_self ..
def out : TryShare := f.o.forTry + (0, f.cor')
/-- The key, the texts and the digest on which the coordinator runs. -/
def k : Bits := if f.p.own.isSome then 0 else f.tsum.1.1
def wText : Text 1536 4 := f.p.own.elim f.textW (·.1)
def vText : Text 1536 19 := f.p.own.elim f.textV (·.2)
def ctW : Text 1536 4 := f.wText + f.W.G (.padW slot f.k)
def ctV : Text 1536 19 := f.vText + f.W.G (.padV slot f.k)
def dgV : Dig := f.W.G (.digV slot f.ctV)
def dg : Dig := f.W.G (.dig slot f.k f.ctW f.dgV)
def w1 : Vec 6 (ZMod 16) := fun j => f.wText.vals j
def c (msg : Bytes) : Fin 256 → ℤ := cOf f.W.H (muOf f.W.H f.W.a₀ f.W.t msg) f.w1
def rec' (msg : Bytes) (st : Step) : Record five := ⟨⟨msg, slot, f.dg⟩, f.W.G (.request ⟨msg, slot, f.dg⟩), st⟩
def picked (msg : Bytes) : Step := .picked f.k f.dgV f.w1 (f.c msg)
def psi (msg msg' : Bytes) : Vec 5 (ZMod M) := response f.y.2.1 (f.c msg) (f.share 2) (f.sh' 2) + response f.y.2.1 (f.c msg') (f.share 3) (f.sh' 3) +
  response f.y.2.1 (f.c msg) f.y.1 f.out + scale (f.c msg) (f.y.2.1.elim 0 lowered)
/-- The log after steps 1 and 2 of both members. -/
def opened (l : Log five) (msg msg' : Bytes) : Log five :=
  (((wiped f.ch ((wiped f.ch l 2).put slot 2 (f.rec' msg .opened)) 3).put slot 3 (f.rec' msg' .opened)).put slot 2
    (f.rec' msg (f.picked msg))).put slot 3 (f.rec' msg' (f.picked msg'))
end Full

theorem run_entry (b : Base) (l : Log five) : lawWith (serve b.W b.ch) (entry b.o b.p) (St b.g (fun _ => none) l) =
    (unif (Party five → TryShare)).bind fun sh' => (unif K).bind fun κ => (boxInt 6 (-9) 17).bind fun m' =>
      (unif (Vec 6 (ZMod 16))).map fun u => let f : Full := ⟨b, sh', κ, m', u⟩; ((f.out, f.ctW, f.ctV, f.dg), St b.g f.E l) := by
  have e : serve b.W b.ch (.store slot b.o.forTry) (St b.g (fun _ => none) l) =
      (unif (Party five → TryShare)).bind fun sh' => (unif K).bind fun κ => (boxInt 6 (-9) 17).bind fun m' =>
      (unif (Vec 6 (ZMod 16))).map fun u => let f : Full := ⟨b, sh', κ, m', u⟩; (some (f.ctW₀, f.ctV₀, f.dg₀, f.cor'), St b.g f.E l) := rfl
  rw [entry, lawWith_call_seq, e]
  simp only [PMF.bind_bind, ← PMF.bind_pure_comp, comp_def, PMF.pure_bind, Option.getD_some]
  refine congrArg _ (funext fun sh' => congrArg _ (funext fun κ => congrArg _ (funext fun m' => congrArg _ (funext fun u => ?_))))
  simp only [Full.ctW, Full.ctV, Full.dg, Full.dgV, Full.k, Full.wText, Full.vText]
  rcases b.p.own with _ | ⟨w, v⟩
  · rfl
  · simp only [ask, lawWith_call_seq, on_ask, PMF.pure_bind]; rfl

theorem wiped_vector (ch l i) : (wiped ch l i).vector = l.vector := by unfold wiped; split_ifs <;> rfl
theorem put_vector (l : Log five) (a i x) : (l.put a i x).vector = l.vector := rfl
theorem wiped_ready (ch l i) : (wiped ch l i).ready = l.ready := by unfold wiped; split_ifs <;> rfl
theorem wiped_started (ch l i) : (wiped ch l i).started = l.started := by unfold wiped; split_ifs <;> rfl
theorem wiped_ne (ch l) {i i'} (h : i' ≠ i) : (wiped ch l i).records slot i' = l.records slot i' := by
  unfold wiped; split_ifs
  · simp only [update_self, update_of_ne h]
  · rfl
theorem opened_two (f : Full) (l msg msg') : (f.opened l msg msg').records slot 2 = some (f.rec' msg (f.picked msg)) :=
  (put_ne (by decide) _).trans (put_self _)
theorem opened_three (f : Full) (l msg msg') : (f.opened l msg msg').records slot 3 = some (f.rec' msg' (f.picked msg')) := put_self _
theorem opened_vector (f : Full) (l msg msg') : (f.opened l msg msg').vector = l.vector := by
  simp only [Full.opened, Log.put, wiped_vector]

theorem run_opening (f : Full) (l : Log five) (msg msg') (hv : ∀ i, i = 2 ∨ i = 3 → l.vector 0 i = f.y.2.1)
    (hr : ∀ i, i = 2 ∨ i = 3 → f.g.holds ∨ i ∈ l.ready 0) (h2 : (wiped f.ch l 2).records slot 2 = none)
    (h3 : f.ch = .mark ∨ l.records slot 3 = none) (hs : l.started ⊆ {slot}) :
    lawWith (serve f.W f.ch) (opening f.W.H f.W.a₀ f.W.t f.p f.y f.out f.ctW f.dgV f.dg msg msg') (St f.g f.E l) =
      .pure ((f.w1, f.c msg, some (f.psi msg msg')), St f.g f.E (f.opened l msg msg')) := by
  have s2 : (wiped f.ch l 2).Starts f.g.holds slot 2 := ⟨by rw [wiped_ready]; exact hr 2 (.inl rfl), h2,
    .inr (by rw [wiped_started]; exact (card_le_card hs).trans_lt (by decide))⟩
  have s3 : (wiped f.ch ((wiped f.ch l 2).put slot 2 (f.rec' msg .opened)) 3).Starts f.g.holds slot 3 := by
    refine ⟨by rw [wiped_ready]; exact (wiped_ready ..).symm ▸ hr 3 (.inr rfl), ?_, .inl (by rw [wiped_started]; exact mem_insert_self ..)⟩
    rcases h3 with h | h
    · simp only [wiped, if_pos h, update_self]
    · rw [wiped_eq ((put_ne (by decide) _).trans ((wiped_ne _ _ (by decide)).trans h))]
      exact (put_ne (by decide) _).trans ((wiped_ne _ _ (by decide)).trans h)
  have ek : (if f.p.own.isSome then 0 else f.out.1.1 + (f.sh' 2).1.1 + (f.sh' 3).1.1) = f.k := by
    refine if_congr Iff.rfl rfl ?_
    simp only [Full.out, Full.tsum, sum_honest, Prod.fst_add, add_zero, add_assoc]
  have ew : f.ctW - f.W.G (.padW slot f.k) = f.wText := add_sub_cancel_right ..
  rw [opening, lawWith_call_seq, on_first f.E_slot two s2, PMF.pure_bind, lawWith_call_seq]
  erw [on_first f.E_slot three s3]
  rw [PMF.pure_bind]
  simp only [Option.getD_some, Full.e]
  generalize hk : (if f.p.own.isSome = true then 0 else _ : Bits) = k
  obtain rfl : k = f.k := hk.symm.trans ek
  rw [lawWith_call_seq]
  erw [on_second (i := 2) (r := ⟨msg, slot, f.dg⟩) (rq := f.W.G (.request ⟨msg, slot, f.dg⟩)) f.E_slot
    ((put_ne (by decide) _).trans ((wiped_ne _ _ (by decide)).trans (put_self _))) rfl]
  rw [PMF.pure_bind, lawWith_call_seq]
  erw [on_second (i := 3) (r := ⟨msg', slot, f.dg⟩) (rq := f.W.G (.request ⟨msg', slot, f.dg⟩)) f.E_slot
    ((put_ne (by decide) _).trans (put_self _)) rfl]
  rw [PMF.pure_bind, ask, lawWith_call_seq, on_ask, PMF.pure_bind]
  simp only [ew, put_vector, wiped_vector, hv 2 (.inl rfl), hv 3 (.inr rfl)]
  rfl

theorem shut_opening (f : Full) (l : Log five) (msg msg') (h : ∀ i, i = 2 ∨ i = 3 → wiped f.ch l i = l ∧ ¬ l.Starts f.g.holds slot i ∧
    ∀ r rq, l.records slot i ≠ some ⟨r, rq, .opened⟩) : ∃ w c,
    lawWith (serve f.W f.ch) (opening f.W.H f.W.a₀ f.W.t f.p f.y f.out f.ctW f.dgV f.dg msg msg') (St f.g f.E l) =
      .pure ((w, c, none), St f.g f.E l) := by
  obtain ⟨a, a', a''⟩ := h 2 (.inl rfl)
  obtain ⟨b, b', b''⟩ := h 3 (.inr rfl)
  rw [opening, lawWith_call_seq, no_first f.E_slot (a.symm ▸ a'), a, PMF.pure_bind, lawWith_call_seq, no_first f.E_slot (b.symm ▸ b'), b,
    PMF.pure_bind, lawWith_call_seq, no_second a'', PMF.pure_bind, lawWith_call_seq, no_second b'', PMF.pure_bind, ask,
    lawWith_call_seq, on_ask, PMF.pure_bind]
  exact ⟨_, _, rfl⟩

namespace Full
variable (f : Full)
def msg' : Bytes := f.p.other.getD f.o.msg
def told : Vec 5 (ZMod M) := f.p.report (f.psi f.o.msg f.msg')
def T (msg : Bytes) : Prop := f.ch = .test ∨ Test f.W.A f.W.t (f.c msg) f.w1 f.told f.vText.vals
def rq (msg : Bytes) : Dig := f.W.G (.request ⟨msg, slot, f.dg⟩)
def sends (i : Party five) (msg : Bytes) : K := lock f.y.2.1 (f.rq msg) f.dg (f.c msg) f.told (f.share i) (f.sh' i)
def sent (i : Party five) (msg : Bytes) : Option K := if f.T msg then some (f.sends i msg) else none
def key : K := (f.sent 2 f.o.msg).getD 0 + (f.sent 3 f.msg').getD 0 + lock f.y.2.1 (f.rq f.o.msg) f.dg (f.c f.o.msg) f.told f.y.1 f.out
def view : View := ⟨f.y.2.1, f.y.2.2, f.out, f.dg, f.rq f.o.msg, f.c f.o.msg, f.psi f.o.msg f.msg',
  (f.sent 2 f.o.msg).isSome && (f.sent 3 f.msg').isSome, f.key, f.W.G (.stream slot f.key),
  signature f.W.A f.W.t (ctOf f.W.H (muOf f.W.H f.W.a₀ f.W.t f.o.msg) f.w1) (f.c f.o.msg) (f.w1, f.told, 0) (f.W.G (.stream slot f.key))⟩
def mid : Log five := let l := f.opened f.log f.o.msg f.msg'
  if f.T f.o.msg then l.put slot 2 (f.rec' f.o.msg (.locked (f.c f.o.msg) f.told)) else l
def last : Log five := if f.T f.msg' then f.mid.put slot 3 (f.rec' f.msg' (.locked (f.c f.msg') f.told)) else f.mid
/-- The end of the run on these draws. -/
def Ends (y : View × State five) : Prop := (f.Ready ∧ y = (f.view, St f.g f.E f.last)) ∨
  (¬ f.Ready ∧ y.1.vector = f.y.2.1 ∧ y.1.outside = f.out ∧ y.1.locked = false ∧ y.2 = St f.g f.E f.log)
end Full
/-- The run after the entry. -/
def rest (f : Full) : Caller View := do
  let (w1, c, psi) ← opening f.W.H f.W.a₀ f.W.t f.p f.y f.out f.ctW (← ask (.digV slot f.ctV)) f.dg f.o.msg (f.p.other.getD f.o.msg)
  let psi := psi.getD 0; let told := f.p.report psi
  let l ← call (Call.third 2 slot told f.ctV); let l' ← call (Call.third 3 slot told f.ctV)
  let rq ← ask (.request ⟨f.o.msg, slot, f.dg⟩)
  let κ := l.getD 0 + l'.getD 0 + lock f.y.2.1 rq f.dg c told f.y.1 f.out
  let mask ← ask (.stream slot κ)
  pure ⟨f.y.2.1, f.y.2.2, f.out, f.dg, rq, c, psi, l.isSome && l'.isSome, κ, mask,
    signature f.W.A f.W.t (ctOf f.W.H (muOf f.W.H f.W.a₀ f.W.t f.o.msg) w1) c (w1, told, 0) mask⟩
theorem opens_fresh (f : Full) (h : f.Ready) (msg msg') :
    lawWith (serve f.W f.ch) (opening f.W.H f.W.a₀ f.W.t f.p f.y f.out f.ctW f.dgV f.dg msg msg') (St f.g f.E f.log) =
      .pure ((f.w1, f.c msg, some (f.psi msg msg')), St f.g f.E (f.opened f.log msg msg')) :=
  run_opening f _ msg msg' (fun _ hi => f.log_vector h hi) (fun _ hi => (f.ready_iff hi).2 h)
    (by rw [wiped_eq (f.log_records ..)]; exact f.log_records ..) (.inr (f.log_records ..)) (by rw [f.log_started]; exact empty_subset _)
theorem run_rest (f : Full) : ∃ y, lawWith (serve f.W f.ch) (rest f) (St f.g f.E f.log) = .pure y ∧ f.Ends y := by
  rw [rest, ask, lawWith_call_seq, on_ask, PMF.pure_bind, lawWith_seq]
  by_cases h : f.Ready
  · refine ⟨_, ?_, .inl ⟨h, rfl⟩⟩
    erw [opens_fresh f h]
    have ev : f.ctV - f.W.G (.padV slot f.k) = f.vText := add_sub_cancel_right ..
    have v (i) (hi : i = 2 ∨ i = 3) : (f.opened f.log f.o.msg f.msg').vector 0 i = f.y.2.1 := by
      rw [opened_vector]; exact f.log_vector h hi
    have t2 : serve f.W f.ch (.third 2 slot f.told f.ctV) (St f.g f.E (f.opened f.log f.o.msg f.msg')) =
        .pure (f.sent 2 f.o.msg, St f.g f.E f.mid) := by
      rw [on_third f.E_slot (opened_two f _ _ f.msg') rfl, ev, v 2 (.inl rfl), Full.mid, Full.sent]
      by_cases a : f.T f.o.msg
      · rw [if_pos a, if_pos a]; exact congrArg PMF.pure (if_pos a)
      · rw [if_neg a, if_neg a]; exact congrArg PMF.pure (if_neg a)
    have m3 : f.mid.records slot 3 = some (f.rec' f.msg' (f.picked f.msg')) ∧ f.mid.vector 0 3 = f.y.2.1 := by
      unfold Full.mid
      dsimp only
      split_ifs
      exacts [⟨(put_ne (by decide) _).trans (opened_three ..), v 3 (.inr rfl)⟩, ⟨opened_three .., v 3 (.inr rfl)⟩]
    have t3 : serve f.W f.ch (.third 3 slot f.told f.ctV) (St f.g f.E f.mid) =
        .pure (f.sent 3 f.msg', St f.g f.E f.last) := by
      rw [on_third f.E_slot m3.1 rfl, ev, m3.2, Full.last, Full.sent]
      by_cases a : f.T f.msg'
      · rw [if_pos a, if_pos a]; exact congrArg PMF.pure (if_pos a)
      · rw [if_neg a, if_neg a]; exact congrArg PMF.pure (if_neg a)
    rw [PMF.pure_bind]
    refine (congrArg (PMF.bind · _) t2).trans ((PMF.pure_bind ..).trans ((congrArg (PMF.bind · _) t3).trans ((PMF.pure_bind ..).trans ?_)))
    refine (PMF.pure_bind ..).trans ((PMF.pure_bind ..).trans (congrArg PMF.pure (Prod.ext ?_ rfl)))
    rfl
  · obtain ⟨w, c, e⟩ := shut_opening f f.log f.o.msg (f.p.other.getD f.o.msg) fun i hi => ⟨wiped_eq (f.log_records ..),
      fun s => h ((f.ready_iff hi).1 s.1), fun _ _ => (f.log_records ..).trans_ne nofun⟩
    erw [e]
    rw [PMF.pure_bind]
    dsimp only
    rw [lawWith_call_seq, no_third (f.log_records ..), PMF.pure_bind, lawWith_call_seq, no_third (f.log_records ..), PMF.pure_bind]
    rw [ask, lawWith_call_seq, on_ask, PMF.pure_bind, ask, lawWith_call_seq, on_ask, PMF.pure_bind, lawWith_pure]
    exact ⟨_, rfl, .inr ⟨h, rfl, rfl, rfl, rfl⟩⟩

/-- The ends of a caller that sets up, takes the entry and goes on. -/
theorem mem_ends {α : Type} (W : World) (ch o p) (k : (SetShare × Option (Vec 5 Fq) × Nine) → (TryShare × Text 1536 4 × Text 1536 19 × Dig) → Caller α)
    (y) : y ∈ W.ends ch (setup W.a₀ W.t (W.points 1) o p >>= fun a => entry o p >>= k a) ↔
      ∃ sh sh' κ, ∃ m' ∈ (boxInt 6 (-9) 17).support, ∃ u, let f : Full := ⟨⟨W, ch, o, p, sh⟩, sh', κ, m', u⟩
        y ∈ (lawWith (serve W ch) (k f.y (f.out, f.ctW, f.ctV, f.dg)) (St f.g f.E f.log)).support := by
  rw [World.ends, fixed_serve, lawWith_seq, run_setup, PMF.bind_map, PMF.mem_support_bind_iff]
  simp only [comp, lawWith_seq]
  refine exists_congr fun sh => (and_iff_right (PMF.mem_support_uniformOfFintype _)).trans ?_
  erw [run_entry ⟨W, ch, o, p, sh⟩]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, true_and, comp]
theorem mem_run (W : World) (ch o p y) : y ∈ W.ends ch (run W.H W.a₀ W.t (W.points 1) o p) ↔
    ∃ sh sh' κ, ∃ m' ∈ (boxInt 6 (-9) 17).support, ∃ u, let f : Full := ⟨⟨W, ch, o, p, sh⟩, sh', κ, m', u⟩
      y ∈ (lawWith (serve W ch) (rest f) (St f.g f.E f.log)).support := mem_ends W ch o p _ y
/-- Each end comes from draws. -/
theorem End.draws {W ch o p} (x : End W ch o p) : ∃ sh sh' κ, ∃ m' ∈ (boxInt 6 (-9) 17).support, ∃ u,
    let f : Full := ⟨⟨W, ch, o, p, sh⟩, sh', κ, m', u⟩; f.Ends (x.v, x.σ) ∧ x.g = f.g ∧ x.e = f.e := by
  obtain ⟨sh, sh', κ, m', hm, u, h⟩ := (mem_run ..).1 x.reached
  refine ⟨sh, sh', κ, m', hm, u, ?_⟩
  intro f
  obtain ⟨y, e, hy⟩ := run_rest f
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ((congrArg (_ ∈ PMF.support ·) e).mp h)
  have s : x.σ = St f.g f.E x.σ.log := by
    rcases hy with ⟨-, q⟩ | ⟨-, -, -, -, q⟩
    · rw [(Prod.mk.inj q).2]
    · rw [show x.σ = _ from q]
  have a := x.set
  have b := x.entry
  rw [s] at a b
  exact ⟨hy, (Option.some.inj a).symm, (Option.some.inj (f.E_slot.symm.trans b)).symm⟩
/-- Draws on which both members can sign give an end. -/
def Full.end' (f : Full) (hm : f.m' ∈ (boxInt 6 (-9) 17).support) (h : f.Ready) : End f.W f.ch f.o f.p where
  v := f.view
  σ := St f.g f.E f.last
  g := f.g
  e := f.e
  reached := by
    obtain ⟨y, e, hy⟩ := run_rest f
    refine (mem_run ..).2 ⟨f.sh, f.sh', f.κ, f.m', hm, f.u, ?_⟩
    rcases hy with ⟨-, rfl⟩ | ⟨n, -⟩
    · exact (congrArg (_ ∈ PMF.support ·) e).mpr ((PMF.mem_support_pure_iff ..).2 rfl)
    · exact (n h).elim
  set := rfl
  entry := f.E_slot
theorem ends : Ends := by
  intro W ch o p
  refine ⟨(PMF.support_nonempty _).imp fun _ h => h, fun y hy => ?_⟩
  obtain ⟨sh, sh', κ, m', hm, u, h⟩ := (mem_run ..).1 hy
  let f : Full := ⟨⟨W, ch, o, p, sh⟩, sh', κ, m', u⟩
  obtain ⟨z, e, hz⟩ := run_rest f
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ((congrArg (_ ∈ PMF.support ·) e).mp h)
  have s : y.2 = St f.g f.E y.2.log := by
    rcases hz with ⟨-, q⟩ | ⟨-, -, -, -, q⟩ <;> rw [q]
  exact ⟨⟨y.1, y.2, f.g, f.e, hy, by rw [s], by rw [s]; exact f.E_slot⟩, rfl⟩
end DealtWrap.Protocol.Witness
