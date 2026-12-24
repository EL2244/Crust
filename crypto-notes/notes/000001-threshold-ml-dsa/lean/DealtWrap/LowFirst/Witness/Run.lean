import DealtWrap.LowFirst.Witness.Statement
import DealtWrap.LowFirst.Proof.Second
import DealtWrap.Protocol.Witness.Sums
/-! # A run in closed form -/
noncomputable section
namespace DealtWrap.LowFirst.Witness
open Common Finset Classical Function DealtWrap.Protocol
open DealtWrap.Protocol.Witness (five members slot honest_eq sum_honest two three one_update)
open Common.Hop (fixed_bind fixed_map fixed_pure)
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] lock check Test response setValues Inside lowShare
variable (W : World) (ch : Change)

abbrev World.A := W.a₀.2
abbrev World.t := image W.a₀.2 W.s
def serve (x : Call five) (σ : State five) : PMF (x.Reply × State five) := fixed (ch.move W.G) (changed ch W.H W.a₀ W.s W.points x σ)
theorem fixed_serve {α : Type} (p : Caller α) (σ) :
    fixed (ch.move W.G) (p.serve (changed ch W.H W.a₀ W.s W.points) σ) = lawWith (serve W ch) p σ := by
  induction p generalizing σ with
  | ret a => rfl
  | draw q f ih => exact congrArg q.bind (funext fun b => ih b σ)
  | ask x f ih => exact (fixed_bind _ _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
abbrev St (g : Signers five) (E : Slot five → Option (Entry five)) (l : Log five) : State five := ⟨fun _ => some g, E, l⟩
section Steps
variable {W ch} {g : Signers five} {E : Slot five → Option (Entry five)} {l : Log five} {e : Entry five} {i : Party five}
theorem on_ask (z : Oracle five) (σ) : serve W ch (.oracle z) σ = .pure (ch.move W.G z, σ) := rfl
theorem on_point (hi : i ∈ honest g.members) (hb : g.holds = false) : serve W ch (.point i 0) (St g E l) =
    .pure (some (weight g.members i • W.points i + (g.share i).1.2.2.1), St g E l) := by
  simp only [serve, changed, answer, fixed_pure, Option.filter, hi, hb, Bool.false_eq_true, not_false_eq_true, and_self, decide_true,
    if_true, Option.map_some]
theorem on_check (hi : i ∈ honest g.members) (hb : g.holds = false) {D} (h : l.Takes 0 i D) : serve W ch (.check i 0 D) (St g E l) =
    .pure (some (check W.A W.t D (g.share i)), St g E (l.hold 0 i D)) := by
  simp only [serve, changed, answer, fixed_pure, hi, hb, h, Bool.false_eq_true, not_false_eq_true, and_self, if_true]
theorem no_check {D} (h : ¬ ∀ j, 8 ≤ (D j).val) : serve W ch (.check i 0 D) (St g E l) = .pure (none, St g E l) := by
  simp only [serve, changed, answer, fixed_pure, if_neg fun c : _ ∧ _ ∧ l.Takes 0 i D => h c.2.2.1]
theorem on_ready {κ} (hv : l.vector 0 i ≠ none) (h : W.G (.tag 0 κ) = g.dg) :
    serve W ch (.ready i 0 κ) (St g E l) = .pure (true, St g E (l.finish 0 i)) := by
  simp only [serve, changed, answer, if_pos hv]
  exact congrArg PMF.pure (if_pos h)
theorem no_ready {κ} (h : l.vector 0 i = none) : serve W ch (.ready i 0 κ) (St g E l) = .pure (false, St g E l) := by
  simp only [serve, changed, h, ne_eq, not_true_eq_false, if_false, answer, fixed_pure]
theorem on_first (he : E slot = some e) (hi : i ∈ honest g.members) (h : l.Starts g.holds slot i) (msg dg) :
    serve W ch (.first i ⟨msg, slot, dg⟩) (St g E l) = .pure (some (e.share i).1.1,
      St g E (l.put slot i ⟨⟨msg, slot, dg⟩, W.G (.request ⟨msg, slot, dg⟩), .opened⟩)) := by
  simp only [serve, changed, answer, he, if_pos (And.intro hi h)]; rfl
theorem no_first (he : E slot = some e) (h : ¬ l.Starts g.holds slot i) (msg dg) :
    serve W ch (.first i ⟨msg, slot, dg⟩) (St g E l) = .pure (none, St g E l) := by
  simp only [serve, changed, answer, he, if_neg fun c : _ ∧ _ => h c.2]; rfl
theorem on_second (he : E slot = some e) (hf : g.lowFirst) {r rq} (hr : l.records slot i = some ⟨r, rq, .opened⟩) {k ctW dgV}
    (hd : W.G (.dig slot k ctW dgV) = r.dg) : let w1 : Vec 6 (ZMod 16) := fun j => (ctW - W.G (.padW slot k)).vals j
    let c := cOf W.H (muOf W.H W.a₀ W.t r.msg) w1
    serve W ch (.second i slot k ctW dgV) (St g E l) = .pure (some (response (l.vector 0 i) c (g.share i) (e.share i),
      lowShare c (g.lows i) (e.more i).1), St g E (l.put slot i ⟨r, rq, .picked k dgV w1 c⟩)) := by
  simp only [serve, changed, answer, he, hr, if_pos hf]
  refine (fixed_bind ..).trans ((PMF.pure_bind ..).trans ?_)
  rw [if_pos (by exact hd)]; rfl
theorem on_third (he : E slot = some e) (hf : g.lowFirst) {r rq k dgV w1 c} (hr : l.records slot i = some ⟨r, rq, .picked k dgV w1 c⟩) {psi} :
    serve W ch (.thirdLow i slot psi) (St g E l) = .pure (if ch = .inside ∨ Inside psi then
        (some (lock (l.vector 0 i) rq r.dg c psi (g.share i) (e.share i)), St g E (l.put slot i ⟨r, rq, .locked c psi⟩))
      else (none, St g E l)) := by
  simp only [serve, changed, he, hr, hf, true_and, fixed_pure]
theorem on_fourth (he : E slot = some e) (hf : g.lowFirst) {r rq c psi} (hr : l.records slot i = some ⟨r, rq, .locked c psi⟩) {κ ct} :
    serve W ch (.fourth i slot κ ct) (St g E l) = .pure (if (ch = .digest ∨ W.G (.digL slot κ ct) = (l.kept slot i).1) ∧
      (ch = .test ∨ Test W.A W.t c (l.kept slot i).2 psi (ct - W.G (.padL slot κ)).vals) then some (e.more i).2 else none, St g E l) := by
  simp only [serve, changed, he, hr, hf, and_true]; rfl
theorem no_fourth (he : E slot = some e) (h : ∀ r rq c psi, l.records slot i ≠ some ⟨r, rq, .locked c psi⟩) {κ ct} :
    serve W ch (.fourth i slot κ ct) (St g E l) = .pure (none, St g E l) := by
  simp only [serve, changed, he]
  rcases hr : l.records slot i with _ | ⟨r, rq, _ | _ | _⟩ <;> first | rfl | exact (h _ _ _ _ hr).elim
theorem no_second (h : l.records slot i = none) {k ctW dgV} : serve W ch (.second i slot k ctW dgV) (St g E l) = .pure (none, St g E l) := by
  simp only [serve, changed, answer, h]
  rcases E slot with _ | e <;> rfl
theorem no_third (h : l.records slot i = none) {psi} : serve W ch (.thirdLow i slot psi) (St g E l) = .pure (none, St g E l) := by
  simp only [serve, changed, h]
  rcases E slot with _ | e <;> rfl
end Steps
theorem unchanged : Unchanged := by
  refine ⟨fun H a₀ s points => ?_, fun G => funext fun z => by cases z <;> rfl⟩
  funext x σ
  cases x with
  | thirdLow i a psi =>
    simp only [changed, answer, reduceCtorEq, false_or]
    rcases σ.sets a.1 with _ | g <;> rcases σ.entries a with _ | e <;> rcases σ.log.records a i with _ | ⟨_, _, _ | _ | _⟩ <;> rfl
  | fourth i a κ ct =>
    simp only [changed, answer, reduceCtorEq, false_or]
    rcases σ.sets a.1 with _ | g <;> rcases σ.entries a with _ | e <;> rcases σ.log.records a i with _ | ⟨_, _, _ | _ | _⟩ <;> rfl
  | _ => rfl

/-- The fixed values with all draws of the dealer. -/
structure Full where
  (W : World) (ch : Change) (o : Side) (p : Plan) (sh : Party five → SetShare) (lows : Party five → Vec 6 Fq)
  (sh' : Party five → TryShare) (mores : Party five → More) (κ : K) (m' : Vec 6 ℤ) (u : Vec 6 (ZMod 16))
namespace Full
variable (f : Full)
def sum : SetShare := f.o.forSet + ∑ i ∈ honest members, f.sh i
def g : Signers five := ⟨members, false, f.sum.1, f.W.G (.tag 0 f.sum.1.2.2.2.1), f.sh, true, f.lows⟩
def outside : SetShare := f.o.forSet + (0, setValues false f.W.A f.W.s f.sum.1 - f.sum.2)
def lowOut : Vec 6 Fq := f.o.forLow + (-f.W.A.app f.sum.1.2.2.1 - (f.o.forLow + ∑ i ∈ honest members, f.lows i))
def D : Vec 5 Fq := 4 + (weight members 2 • f.W.points 2 + (f.sh 2).1.2.2.1) + (weight members 3 • f.W.points 3 + (f.sh 3).1.2.2.1) +
  weight members 1 • f.W.points 1 + f.o.forSet.1.2.2.1
def Ok : Prop := ∀ j, 8 ≤ (f.D j).val
def log : Log five := if f.Ok then (((Log.empty.hold 0 2 f.D).hold 0 3 f.D).finish 0 2).finish 0 3 else .empty
def total : SetShare := (f.sum.1, setValues false f.W.A f.W.s f.sum.1)
theorem parts : f.sh 2 + f.sh 3 + f.outside = f.total := by
  unfold total outside
  generalize setValues false f.W.A f.W.s f.sum.1 = v
  rw [sum, sum_honest]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
theorem D_eq : f.D = modq f.W.s.1 + 4 + f.sum.1.2.2.1 := by
  have j := joins Protocol.Witness.Base.valid f.W.shared members (by decide)
  rw [show members = insert 1 (insert 2 {3}) from rfl, sum_insert (by decide), sum_pair (by decide)] at j
  have r : f.sum.1.2.2.1 = f.o.forSet.1.2.2.1 + ((f.sh 2).1.2.2.1 + (f.sh 3).1.2.2.1) := by rw [sum, sum_honest]; rfl
  rw [r, ← j, D]
  abel
theorem chk : check f.W.A f.W.t f.D (f.sh 2) + check f.W.A f.W.t f.D (f.sh 3) + check f.W.A f.W.t f.D f.outside = f.sum.1.2.2.2.1 := by
  rw [← check_add, ← check_add, parts, total, check_true, D_eq, show modq f.W.s.1 + 4 + f.sum.1.2.2.1 - 4 - f.sum.1.2.2.1 = modq f.W.s.1 by abel]
  simp only [checked_key f.W.A f.W.short, zero_smul, sum_const_zero, add_zero]
def tsum : TryShare := f.o.forTry + ∑ i ∈ honest members, f.sh' i
def msum : More := f.o.forMore + ∑ i ∈ honest members, f.mores i
def m : Vec 5 ℤ := f.ch.move f.W.G (.mask slot f.κ f.msum.2)
def d : Drawn := .of f.W.A (Gyre.Online.maskSample f.W.A (f.m, f.m')) f.tsum.1.2 f.u
def textW : Text 1536 4 := .of 4 fun j => (f.d.w1 j).val
def textV : Text 1536 19 := .of 19 fun j => (f.d.V j).val / 16
def ctW₀ : Text 1536 4 := f.textW + f.W.G (.padW slot f.tsum.1.1)
def ctV₀ : Text 1536 19 := f.textV + f.W.G (.padL slot f.κ)
def dgV₀ : Dig := f.W.G (.digL slot f.κ f.ctV₀)
def dg₀ : Dig := f.W.G (.dig slot f.tsum.1.1 f.ctW₀ f.dgV₀)
def cor : K := f.κ + onVec f.sum.1.1 f.tsum.1.2 + onDig f.sum.1.2.1 f.dg₀ - f.tsum.2
def e : Entry five := ⟨f.sh', f.mores, f.dg₀, f.m, f.d⟩
def E : Slot five → Option (Entry five) := update (fun _ => none) slot (some f.e)
theorem E_slot : f.E slot = some f.e := update_self ..
def mine : TryShare × More := (f.o.forTry + (0, f.cor), f.o.forMore + (f.d.x - f.msum.1, 0))
def k : Bits := if f.p.own.isSome then 0 else f.tsum.1.1
def wText : Text 1536 4 := f.p.own.elim f.textW (·.1)
def ctW : Text 1536 4 := f.wText + f.W.G (.padW slot f.k)
def ctV : Text 1536 19 := f.p.own.elim f.ctV₀ fun w => w.2 + f.W.G (.padL slot 0)
def dgV : Dig := f.p.own.elim f.dgV₀ fun _ => f.W.G (.digL slot 0 f.ctV)
def dg : Dig := f.W.G (.dig slot f.k f.ctW f.dgV)
def w1 : Vec 6 (ZMod 16) := fun j => f.wText.vals j
def c : Fin 256 → ℤ := cOf f.W.H (muOf f.W.H f.W.a₀ f.W.t f.o.msg) f.w1
def rq : Dig := f.W.G (.request ⟨f.o.msg, slot, f.dg⟩)
def rec' (st : Step) : Record five := ⟨⟨f.o.msg, slot, f.dg⟩, f.rq, st⟩
def psi : Vec 5 (ZMod M) := response (some f.D) f.c (f.sh 2) (f.sh' 2) + response (some f.D) f.c (f.sh 3) (f.sh' 3) +
  response (some f.D) f.c f.outside f.mine.1 + scale f.c (lowered f.D)
def low : Vec 6 Fq := lowShare f.c (f.lows 2) (f.mores 2).1 + lowShare f.c (f.lows 3) (f.mores 3).1 + lowShare f.c f.lowOut f.mine.2.1 -
  16 • scale f.c (f.W.t - f.W.A.app (f.D - 4))
def opened : Log five := (((f.log.put slot 2 (f.rec' .opened)).put slot 3 (f.rec' .opened)).put slot 2
  (f.rec' (.picked f.k f.dgV f.w1 f.c))).put slot 3 (f.rec' (.picked f.k f.dgV f.w1 f.c))
def L : Prop := f.ch = .inside ∨ Inside f.psi
def sent (i : Party five) : Option K := if f.L then some (lock (some f.D) f.rq f.dg f.c f.psi (f.sh i) (f.sh' i)) else none
def key : K := (f.sent 2).getD 0 + (f.sent 3).getD 0 + lock (some f.D) f.rq f.dg f.c f.psi f.outside f.mine.1
def last : Log five := if f.L then (f.opened.put slot 2 (f.rec' (.locked f.c f.psi))).put slot 3 (f.rec' (.locked f.c f.psi)) else f.opened
def shown : K × Text 1536 19 := if f.p.own.isSome then (0, f.ctV) else (f.key, f.p.fake.elim f.ctV (· + f.W.G (.padL slot f.key)))
def F : Prop := f.L ∧ (f.ch = .digest ∨ f.W.G (.digL slot f.shown.1 f.shown.2) = f.dgV) ∧
  (f.ch = .test ∨ Test f.W.A f.W.t f.c f.w1 f.psi (f.shown.2 - f.W.G (.padL slot f.shown.1)).vals)
def gives (i : Party five) : Option K := if f.F then some (f.mores i).2 else none
def free : K := f.mine.2.2 + (f.gives 2).getD 0 + (f.gives 3).getD 0
def mask : Vec 5 ℤ := f.ch.move f.W.G (.mask slot f.key f.free)
def view : View := ⟨f.D, f.mine, f.dg, f.c, f.psi, f.low, (f.sent 2).isSome && (f.sent 3).isSome, f.key, f.ctV - f.W.G (.padL slot f.key),
  f.shown, (f.gives 2).isSome && (f.gives 3).isSome, f.free, f.mask,
  signature f.W.A f.W.t (ctOf f.W.H (muOf f.W.H f.W.a₀ f.W.t f.o.msg) f.w1) f.c (f.w1, f.psi, 0) f.mask⟩
/-- The end of the run on these draws. -/
def Ends (y : View × State five) : Prop := (f.Ok ∧ y = (f.view, St f.g f.E f.last)) ∨
  (¬ f.Ok ∧ y.1.locked = false ∧ y.1.freed = false ∧ y.2 = St f.g f.E .empty)
theorem _root_.DealtWrap.LowFirst.Witness.put_vector (l : Log five) (a i x) : (l.put a i x).vector = l.vector := rfl
theorem log_records (a i) : f.log.records a i = none := by unfold log; split_ifs <;> rfl
theorem kept_self (l : Log five) (i r rq k d w c) : (l.put slot i ⟨r, rq, .picked k d w c⟩).kept slot i = (d, w) := by
  simp only [Log.put, update_self]
theorem opened_at {i} (hi : i = 2 ∨ i = 3) : f.opened.records slot i = some (f.rec' (.picked f.k f.dgV f.w1 f.c)) ∧
    f.opened.kept slot i = (f.dgV, f.w1) := by
  rcases hi with rfl | rfl
  · exact ⟨(put_ne _ _ (by decide) _).trans (put_self ..), (kept_ne _ _ (by decide) _).trans (kept_self ..)⟩
  · exact ⟨put_self .., kept_self ..⟩
theorem run_steps : ∃ y, lawWith (serve f.W f.ch) (steps f.W.H f.W.a₀ f.W.t f.o f.p (f.outside, f.lowOut, f.D)
    (f.mine, f.ctW, f.ctV, f.dgV, f.dg)) (St f.g f.E f.log) = .pure y ∧ f.Ends y := by
  rw [steps]
  by_cases h : f.Ok
  swap
  · have no (i) : ¬ (Log.empty : Log five).Starts f.g.holds slot i := fun s => by simpa [Log.empty, g] using s.1
    simp only [log, if_neg h, ask, lawWith_call_seq, no_first f.E_slot (no _), PMF.pure_bind, no_second (l := .empty) rfl, on_ask,
      no_third (l := .empty) rfl, no_fourth (l := .empty) f.E_slot fun _ _ _ _ => (Option.some_ne_none _).symm, lawWith_pure]
    exact ⟨_, rfl, .inr ⟨h, rfl, rfl, rfl⟩⟩
  refine ⟨_, ?_, .inl ⟨h, rfl⟩⟩
  have lg : f.log = (((Log.empty.hold 0 2 f.D).hold 0 3 f.D).finish 0 2).finish 0 3 := if_pos h
  have v (i) (hi : i = 2 ∨ i = 3) : f.log.vector 0 i = some f.D := by rw [lg]; rcases hi with rfl | rfl <;> simp [Log.finish, Log.hold]
  have rd (i) (hi : i = 2 ∨ i = 3) : i ∈ f.log.ready 0 := by rw [lg]; rcases hi with rfl | rfl <;> simp [Log.finish]
  have s2 : f.log.Starts f.g.holds slot 2 := ⟨.inr (rd 2 (.inl rfl)), f.log_records .., .inr (by rw [lg]; exact (by decide : 0 < 2))⟩
  have s3 : (f.log.put slot 2 (f.rec' .opened)).Starts f.g.holds slot 3 :=
    ⟨.inr (rd 3 (.inr rfl)), (put_ne _ _ (by decide) _).trans (f.log_records ..), .inl (mem_insert_self ..)⟩
  have ek : (if f.p.own.isSome then 0 else f.mine.1.1.1 + (f.sh' 2).1.1 + (f.sh' 3).1.1) = f.k := by
    refine if_congr Iff.rfl rfl ?_
    simp only [mine, tsum, sum_honest, Prod.fst_add, add_zero, add_assoc]
  have ew : f.ctW - f.W.G (.padW slot f.k) = f.wText := add_sub_cancel_right ..
  rw [lawWith_call_seq, on_first f.E_slot two s2, PMF.pure_bind, lawWith_call_seq]
  erw [on_first f.E_slot three s3]
  rw [PMF.pure_bind]
  simp only [Option.getD_some, e]
  generalize hk : (if f.p.own.isSome = true then 0 else _ : Bits) = k
  obtain rfl : k = f.k := hk.symm.trans ek
  rw [lawWith_call_seq]
  erw [on_second (i := 2) (r := ⟨f.o.msg, slot, f.dg⟩) (rq := f.rq) f.E_slot rfl ((put_ne _ _ (by decide) _).trans (put_self ..)) rfl]
  rw [PMF.pure_bind, lawWith_call_seq]
  erw [on_second (i := 3) (r := ⟨f.o.msg, slot, f.dg⟩) (rq := f.rq) f.E_slot rfl ((put_ne _ _ (by decide) _).trans (put_self ..)) rfl]
  rw [PMF.pure_bind, ask, lawWith_call_seq, on_ask, PMF.pure_bind]
  simp only [show f.ch.move f.W.G (.padW slot f.k) = f.W.G (.padW slot f.k) from rfl, ew, put_vector, v 2 (.inl rfl), v 3 (.inr rfl),
    Option.getD_some]
  let mid := if f.L then f.opened.put slot 2 (f.rec' (.locked f.c f.psi)) else f.opened
  have t2 : serve f.W f.ch (.thirdLow 2 slot f.psi) (St f.g f.E f.opened) = .pure (f.sent 2, St f.g f.E mid) := by
    rw [on_third f.E_slot rfl (f.opened_at (.inl rfl)).1, show f.opened.vector 0 2 = _ from v 2 (.inl rfl), sent]
    by_cases a : f.L
    · simp only [mid, if_pos a]; exact congrArg PMF.pure (if_pos a)
    · simp only [mid, if_neg a]; exact congrArg PMF.pure (if_neg a)
  have t3 : serve f.W f.ch (.thirdLow 3 slot f.psi) (St f.g f.E mid) = .pure (f.sent 3, St f.g f.E f.last) := by
    by_cases a : f.L
    · simp only [mid, last, sent, if_pos a]
      rw [on_third f.E_slot rfl ((put_ne _ _ (by decide) _).trans (f.opened_at (.inr rfl)).1),
        show (f.opened.put slot 2 _).vector 0 3 = _ from v 3 (.inr rfl)]
      exact congrArg PMF.pure (if_pos a)
    · simp only [mid, last, sent, if_neg a]
      rw [on_third f.E_slot rfl (f.opened_at (.inr rfl)).1]
      exact congrArg PMF.pure (if_neg a)
  have t4 (i) (hi : i = 2 ∨ i = 3) : serve f.W f.ch (.fourth i slot f.shown.1 f.shown.2) (St f.g f.E f.last) =
      .pure (f.gives i, St f.g f.E f.last) := by
    by_cases a : f.L
    · have r : f.last.records slot i = some (f.rec' (.locked f.c f.psi)) := by
        rw [last, if_pos a]
        rcases hi with rfl | rfl
        exacts [(put_ne _ _ (by decide) _).trans (put_self ..), put_self ..]
      have kp : f.last.kept slot i = (f.dgV, f.w1) := by rw [last, if_pos a]; exact (f.opened_at hi).2
      rw [on_fourth f.E_slot rfl r, kp, gives]
      exact congrArg (fun z => PMF.pure (z, _)) (if_congr (and_iff_right a).symm rfl rfl)
    · rw [no_fourth f.E_slot (by rw [last, if_neg a, (f.opened_at hi).1]; nofun), gives, if_neg fun c => a c.1]
  have e1 : (cOf f.W.H (muOf f.W.H f.W.a₀ f.W.t f.o.msg) fun j => f.wText.vals j) = f.c := rfl
  have e2 : response (some f.D) f.c (f.g.share 2) (f.sh' 2) + response (some f.D) f.c (f.g.share 3) (f.sh' 3) +
    response (some f.D) f.c f.outside f.mine.1 + scale f.c (lowered f.D) = f.psi := rfl
  have mv : f.ch.move f.W.G (.padW slot f.k) = f.W.G (.padW slot f.k) := rfl
  simp only [e1, e]
  rw [mv, ew, v 2 (.inl rfl), v 3 (.inr rfl), e1, e2]
  rw [lawWith_call_seq]
  erw [t2]
  rw [PMF.pure_bind, lawWith_call_seq]
  erw [t3]
  rw [PMF.pure_bind, ask, lawWith_call_seq, on_ask, PMF.pure_bind, ask, lawWith_call_seq, on_ask, PMF.pure_bind, lawWith_call_seq]
  erw [t4 2 (.inl rfl)]
  rw [PMF.pure_bind, lawWith_call_seq]
  erw [t4 3 (.inr rfl)]
  rw [PMF.pure_bind, ask, lawWith_call_seq, on_ask, PMF.pure_bind, lawWith_pure]
  rfl
end Full

theorem law_run (W : World) (ch o p) : lawWith (serve W ch) (run W.H W.a₀ W.t (W.points 1) o p) ⟨fun _ => none, fun _ => none, .empty⟩ =
    (unif _).bind fun sh => (unif _).bind fun lows => (unif _).bind fun sh' => (unif _).bind fun mores => (unif K).bind fun κ =>
      (boxInt 6 (-9) 17).bind fun m' => (unif (Vec 6 (ZMod 16))).bind fun u => let f : Full := ⟨W, ch, o, p, sh, lows, sh', mores, κ, m', u⟩
        lawWith (serve W ch) (steps W.H W.a₀ W.t o p (f.outside, f.lowOut, f.D) (f.mine, f.ctW, f.ctV, f.dgV, f.dg)) (St f.g f.E f.log) := by
  have e : serve W ch (.set 0 members false true o.forSet o.forLow) ⟨fun _ => none, fun _ => none, .empty⟩ =
      (unif _).bind fun sh => (unif _).bind fun lows => let f : Full := ⟨W, ch, o, p, sh, lows, 0, 0, 0, 0, 0⟩
        .pure (some (setValues false W.A W.s f.sum.1 - f.sum.2, f.g.dg, -W.A.app f.sum.1.2.2.1 - (o.forLow + ∑ i ∈ honest members, lows i)),
          St f.g (fun _ => none) .empty) := by
    rw [serve, changed, answer, if_pos ⟨rfl, by decide, .inr rfl, by decide⟩]
    · refine congrArg _ (funext fun sh => congrArg _ (funext fun lows => ?_))
      exact congrArg (fun z => PMF.pure (_, (⟨z, fun _ => none, .empty⟩ : State five))) (one_update _ _)
    all_goals nofun
  rw [run, lawWith_seq, setup, lawWith_call_seq, e, PMF.bind_bind, PMF.bind_bind]
  refine congrArg _ (funext fun sh => ?_)
  rw [PMF.bind_bind]
  refine congrArg _ (funext fun lows => ?_)
  let b : Full := ⟨W, ch, o, p, sh, lows, 0, 0, 0, 0, 0⟩
  have load : lawWith (serve W ch) (do
      let x ← call (Call.check 2 0 b.D); let x' ← call (Call.check 3 0 b.D)
      let κ := x.getD 0 + x'.getD 0 + check W.A W.t b.D b.outside
      let _ ← call (Call.ready 2 0 κ); let _ ← call (Call.ready 3 0 κ)
      pure (b.outside, b.lowOut, b.D) : Caller _) (St b.g (fun _ => none) .empty) =
      .pure ((b.outside, b.lowOut, b.D), St b.g (fun _ => none) b.log) := by
    by_cases k : b.Ok
    · rw [lawWith_call_seq, on_check two rfl ⟨k, .inl rfl⟩, PMF.pure_bind, lawWith_call_seq, on_check three rfl ⟨k, .inl rfl⟩, PMF.pure_bind]
      simp only [Option.getD_some]
      erw [b.chk]
      rw [lawWith_call_seq, on_ready (by simp [Log.hold]) rfl, PMF.pure_bind, lawWith_call_seq, on_ready (by simp [Log.hold, Log.finish]) rfl,
        PMF.pure_bind, Full.log, if_pos k, lawWith_pure]
    · rw [lawWith_call_seq, no_check k, PMF.pure_bind, lawWith_call_seq, no_check k, PMF.pure_bind, lawWith_call_seq, no_ready rfl,
        PMF.pure_bind, lawWith_call_seq, no_ready rfl, PMF.pure_bind, Full.log, if_neg k, lawWith_pure]
  rw [PMF.pure_bind]
  dsimp only
  rw [lawWith_call_seq, on_point (g := b.g) two rfl, PMF.pure_bind, lawWith_call_seq, on_point (g := b.g) three rfl,
    PMF.pure_bind]
  refine (congrArg (PMF.bind · _) load).trans ((PMF.pure_bind ..).trans ?_)
  have st : serve W ch (.store slot o.forTry o.forMore) (St b.g (fun _ => none) b.log) = (unif _).bind fun sh' => (unif _).bind fun mores =>
      (unif K).bind fun κ => (boxInt 6 (-9) 17).bind fun m' => (unif (Vec 6 (ZMod 16))).bind fun u =>
        let f : Full := ⟨W, ch, o, p, sh, lows, sh', mores, κ, m', u⟩
        .pure (some ((f.ctW₀, f.ctV₀, f.dg₀, f.cor), some (f.dgV₀, f.d.x - f.msum.1)), St b.g f.E b.log) := rfl
  rw [lawWith_seq, entry, lawWith_call_seq, st]
  simp only [PMF.bind_bind, PMF.pure_bind, Option.getD_some]
  refine congrArg _ (funext fun sh' => congrArg _ (funext fun mores => congrArg _ (funext fun κ => congrArg _ (funext fun m' =>
    congrArg _ (funext fun u => ?_)))))
  simp only [Full.ctW, Full.ctV, Full.dg, Full.dgV, Full.k, Full.wText]
  rcases p with ⟨_ | ⟨w, v⟩, fake⟩
  · exact PMF.pure_bind ..
  · simp only [ask, lawWith_call_seq, on_ask, PMF.pure_bind, lawWith_pure]; rfl
theorem mem_run (W : World) (ch o p y) : y ∈ W.ends ch (run W.H W.a₀ W.t (W.points 1) o p) ↔ ∃ f : Full, f.W = W ∧ f.ch = ch ∧ f.o = o ∧
    f.p = p ∧ f.m' ∈ (boxInt 6 (-9) 17).support ∧ y ∈ (lawWith (serve f.W f.ch) (steps f.W.H f.W.a₀ f.W.t f.o f.p (f.outside, f.lowOut, f.D)
      (f.mine, f.ctW, f.ctV, f.dgV, f.dg)) (St f.g f.E f.log)).support := by
  rw [World.ends, fixed_serve, law_run]
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, true_and]
  exact ⟨fun ⟨sh, lows, sh', mores, κ, m', hm, u, h⟩ => ⟨⟨W, ch, o, p, sh, lows, sh', mores, κ, m', u⟩, rfl, rfl, rfl, rfl, hm, h⟩,
    by rintro ⟨f, rfl, rfl, rfl, rfl, hm, h⟩; exact ⟨_, _, _, _, _, _, hm, _, h⟩⟩
theorem ends_of {W ch o p y} (h : y ∈ World.ends W ch (run W.H W.a₀ W.t (W.points 1) o p)) : ∃ f : Full, f.W = W ∧ f.ch = ch ∧ f.o = o ∧
    f.p = p ∧ f.m' ∈ (boxInt 6 (-9) 17).support ∧ f.Ends y ∧ y.2.sets 0 = some f.g ∧ y.2.entries slot = some f.e := by
  obtain ⟨f, a, b, c, d, hm, h⟩ := (mem_run ..).1 h
  obtain ⟨z, e, hz⟩ := f.run_steps
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ((congrArg (_ ∈ PMF.support ·) e).mp h)
  refine ⟨f, a, b, c, d, hm, hz, ?_⟩
  rcases hz with ⟨-, q⟩ | ⟨-, -, -, q⟩ <;> rw [q] <;> exact ⟨rfl, f.E_slot⟩
theorem End.draws {W ch o p} (x : End W ch o p) : ∃ f : Full, f.W = W ∧ f.ch = ch ∧ f.o = o ∧ f.p = p ∧
    f.m' ∈ (boxInt 6 (-9) 17).support ∧ f.Ends (x.v, x.σ) ∧ x.g = f.g ∧ x.e = f.e := by
  obtain ⟨f, a, b, c, d, hm, hz, s, e⟩ := ends_of x.reached
  exact ⟨f, a, b, c, d, hm, hz, Option.some.inj (x.set.symm.trans s), Option.some.inj (x.entry.symm.trans e)⟩
def Full.end' (f : Full) (hm : f.m' ∈ (boxInt 6 (-9) 17).support) (h : f.Ok) : End f.W f.ch f.o f.p where
  v := f.view
  σ := St f.g f.E f.last
  g := f.g
  e := f.e
  reached := by
    obtain ⟨y, e, hy⟩ := f.run_steps
    refine (mem_run ..).2 ⟨f, rfl, rfl, rfl, rfl, hm, ?_⟩
    rcases hy with ⟨-, rfl⟩ | ⟨n, -⟩
    · exact (congrArg (_ ∈ PMF.support ·) e).mpr ((PMF.mem_support_pure_iff ..).2 rfl)
    · exact (n h).elim
  set := rfl
  entry := f.E_slot
theorem ends : Ends := fun W ch o p => ⟨(PMF.support_nonempty _).imp fun _ h => h, fun y hy => by
  obtain ⟨f, -, -, -, -, -, -, s, e⟩ := ends_of hy
  exact ⟨⟨y.1, y.2, f.g, f.e, hy, s, e⟩, rfl⟩⟩
end DealtWrap.LowFirst.Witness
