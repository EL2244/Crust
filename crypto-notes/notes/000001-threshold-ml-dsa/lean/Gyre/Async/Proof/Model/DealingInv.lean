import Gyre.Async.Proof.Model.DealingAlg
import Gyre.Async.Statement.Model.Step

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Gyre.Async

namespace Dealing

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P}

def OneHeld (c : Ctx K A P) : Prop :=
  ∀ σ, c.Reachable Faults.none σ → ∀ e e', σ.Had (.held e) → σ.Had (.held e') → e.dec = e'.dec → e = e'

def HonestHd (c : Ctx K A P) (s : Sid P A) (i : ℕ) (H : Header P A) : Prop := ∃ keys sh, HonestWith c s i H keys sh

def Dealt (σ : State P A) (s : Sid P A) (i : ℕ) (H : Header P A) : Prop :=
  ∃ x ∈ σ.procs, ∃ keys sh, Fact.joined s i sh ∈ x.mem ∧ Fact.dealt s keys H ∈ x.mem

def HeldPrev (c : Ctx K A P) (x : Proc P A) (s : Sid P A) (H : Header P A) : Prop :=
  ∃ ds : List (Stmts P A), (∀ (b : ℕ) D, ds[b]? = some D → Fact.held (.deal s (b + 1) D) ∈ x.mem) ∧
    H.prev = c.shapes Faults.none s ds

def RelayOf (c : Ctx K A P) (s : Sid P A) (i : ℕ) (H : Header P A) (r l : ℕ) (xs : List A) : Prop :=
  ∃ (hs : List ℕ) (k : ℕ → A) (lf : ℕ → Leaf P A), memberSet s hs = true ∧ hs.length = s.f + 1 ∧
    (∀ h ∈ hs, c.leafOk Faults.none s i H h r (lf h) = true ∧ c.agree s i H h (k h) = true) ∧
    xs = c.atPosition s.f (c.cols s H.prev).length hs (fun h => List.zipWith (· + ·) (lf h).frag
      (c.slice s H.prev (fun v => c.stream s H.b i h [k h] (.point v)) r)) l

def PtsFrom (c : Ctx K A P) (s : Sid P A) (i : ℕ) (H : Header P A) (j : ℕ) (xs : List A) : Prop :=
  (j = i ∧ ∃ keys sh, HonestWith c s i H keys sh ∧
      xs = (c.layout s H.prev).map fun v => c.dealPt s i H.prev H.N keys sh v i) ∨
    (∃ key item, c.pass s i H j key item = true ∧ xs = (c.layout s H.prev).map (c.ptFrom s i H j key item)) ∨
    (∃ lvs, c.leavesOk Faults.none s i H j lvs = true ∧ c.agreeOn s i H j lvs = true ∧
      xs = (c.layout s H.prev).map (c.ptFrom s i H j (c.keyFrom s lvs) (c.itemFrom s i H j lvs))) ∨
    ∃ (hs : List ℕ) (vec : ℕ → List A), memberSet s hs = true ∧ hs.length = 2 * s.f + 1 ∧
      c.onDeg s.f (c.cols s H.prev).length hs vec = true ∧
      (OneHeld c → ∀ r ∈ hs, c.honest s r = true → RelayOf c s i H r j (vec r)) ∧
      xs = (c.layout s H.prev).map (c.fromSlices s H.prev (hs.take (s.f + 1)) vec)

def DealOk (c : Ctx K A P) (σ : State P A) (s : Sid P A) (b : ℕ) (sts : Stmts P A) : Prop :=
  memberSet s (sts.map (·.1)) = true ∧ (∀ z ∈ sts, Ctx.stmtOk Faults.none (c.auth σ) s b z.1 z.2 = true) ∧ s.t ≤ s.m

def LogOk (c : Ctx K A P) (σ : State P A) : Entry P A → Prop
  | .opn s => s.t ≤ s.m
  | .deal s b sts => DealOk c σ s b sts
  | _ => True

def MadeOk (c : Ctx K A P) (x : Proc P A) (s : Sid P A) (l : ℕ) : Pay P A → Prop
  | .deal H key item => ∃ j sh keys, Fact.joined s j sh ∈ x.mem ∧ Fact.dealt s keys H ∈ x.mem ∧
      key = Ctx.keyOf keys l ∧ item = c.mkItem s j H.prev H.N keys sh l
  | .answer _ _ lvs => ∀ lf ∈ lvs, lf.sid = s ∧ lf.h = l
  | .forward _ _ lf => lf.sid = s ∧ lf.l = l
  | .complaint i _ lvs => (OneHeld c → c.honest s i = false) ∧ ∀ lf ∈ lvs, lf.sid = s ∧ lf.i = i
  | .help i b k lf => (OneHeld c → c.honest s i = false) ∧ ∃ j sh sts H key item, Fact.joined s j sh ∈ x.mem ∧
      Fact.held (.deal s b sts) ∈ x.mem ∧ Ctx.countedAt Faults.none s b sts i = some H ∧
      c.pass s i H j key item = true ∧ k = key.headD 0 ∧ lf = c.mkLeaf s i H.prev H.N j key item l
  | .relay i b xs => (OneHeld c → c.honest s i = false) ∧ ∃ j sh sts H, Fact.joined s j sh ∈ x.mem ∧
      Fact.held (.deal s b sts) ∈ x.mem ∧ Ctx.countedAt Faults.none s b sts i = some H ∧ RelayOf c s i H j l xs
  | _ => True

def FactOk (c : Ctx K A P) (σ : State P A) (x : Proc P A) : Fact P A → Prop
  | .ok t => ∀ r, t = .committee r → c.committeeOk r = true
  | .joined s j sh => s.party j = some x.party ∧ c.committeeOk s.committee = true ∧ ShareOk c s j sh ∧
      s.life j = some x.life ∧ s.t ≤ s.m
  | .dealt s keys H => HeldPrev c x s H ∧ ∃ j sh, Fact.joined s j sh ∈ x.mem ∧ HonestWith c s j H keys sh
  | .first s i H => (∃ j sh, Fact.joined s j sh ∈ x.mem ∧ (i = j → ∃ keys, Fact.dealt s keys H ∈ x.mem)) ∧
      (c.honest s i = true → Dealt σ s i H)
  | .good s i H key item => HeldPrev c x s H ∧ ∃ j sh, Fact.joined s j sh ∈ x.mem ∧
      ((j = i ∧ HonestHd c s i H) ∨ c.pass s i H j key item = true)
  | .keyed s i H k => HeldPrev c x s H ∧ ∃ j sh, Fact.joined s j sh ∈ x.mem ∧ ∃ lvs,
      c.leavesOk Faults.none s i H j lvs = true ∧ c.agreeOn s i H j lvs = true ∧ k = (c.keyFrom s lvs).headD 0
  | .pts s i H xs => HeldPrev c x s H ∧ ∃ j sh, Fact.joined s j sh ∈ x.mem ∧ PtsFrom c s i H j xs
  | .echoed e | .held e => ∀ s b sts, e = .deal s b sts → DealOk c σ s b sts ∧ c.committeeOk s.committee = true
  | .failed s _ i q => (OneHeld c → c.cor q = true) ∧ s.party i = some q
  | .made s l pay => MadeOk c x s l pay
  | .got s h (.relay i b xs) => ∃ j sh, Fact.joined s j sh ∈ x.mem ∧ (c.honest s h = true →
      (OneHeld c → c.honest s i = false) ∧ ∃ z ∈ σ.procs, ∃ sts H, Fact.held (.deal s b sts) ∈ z.mem ∧ Ctx.countedAt Faults.none s b sts i = some H ∧
        RelayOf c s i H h j xs)
  | .got s h (.ask ..) => h ∈ s.members
  | _ => True

def OnceOk (x : Proc P A) : Prop :=
  (∀ s i H H', Fact.first s i H ∈ x.mem → Fact.first s i H' ∈ x.mem → H.b = H'.b → H = H') ∧
    ∀ s j sh j' sh', Fact.joined s j sh ∈ x.mem → Fact.joined s j' sh' ∈ x.mem → j = j' ∧ sh = sh'

def NetOk (σ : State P A) (y : Ev P (P × Msg P A)) : Prop :=
  ∀ fr, y.x.2 = .frame fr → fr.sid.party fr.dst = some y.x.1 ∧
    (fr.pay = .hello ∨ ∃ x ∈ σ.procs, ∃ sh, Fact.joined fr.sid fr.src sh ∈ x.mem ∧ Fact.made fr.sid fr.dst fr.pay ∈ x.mem)

def StmtInv (x : Proc P A) (st : Stmt P A) : Prop :=
  ∀ i say, 1 ≤ i → st.on i = some say → Fact.first st.sid i say.hd ∈ x.mem ∧
    (say.good = true ∨ say.done = true → ∃ key item, Fact.good st.sid i say.hd key item ∈ x.mem)

def SigOk (σ : State P A) (y : Ev P (Signed P A)) : Prop :=
  ∀ st, y.x = .stmt st → ∃ x ∈ σ.procs, x.party = y.p ∧ StmtInv x st

structure Inv (c : Ctx K A P) (σ : State P A) : Prop where
  honest : ∀ x ∈ σ.procs, c.cor x.party = false
  facts : ∀ x ∈ σ.procs, ∀ y ∈ x.mem, FactOk c σ x y
  once : ∀ x ∈ σ.procs, OnceOk x
  net : ∀ y ∈ σ.net, NetOk σ y
  sigs : ∀ y ∈ σ.sigs, SigOk σ y
  logs : ∀ x ∈ σ.procs, ∀ w, ∀ e ∈ x.logs w, LogOk c σ e

theorem inv_init : Inv c (State.init : State P A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [State.init]

def Grows (x x' : Proc P A) : Prop :=
  x'.party = x.party ∧ x'.life = x.life ∧ (∀ y ∈ x.mem, y ∈ x'.mem) ∧ ∀ w, ∀ e ∈ x.logs w, e ∈ x'.logs w

def Ext (σ σ' : State P A) : Prop :=
  (∀ x ∈ σ.procs, ∃ x' ∈ σ'.procs, Grows x x') ∧ ∀ y ∈ σ.sigs, y ∈ σ'.sigs

theorem Grows.refl (x : Proc P A) : Grows x x := ⟨rfl, rfl, fun _ h => h, fun _ _ h => h⟩

theorem auth_mono {σ σ' : State P A} (he : Ext σ σ') {q : P} {b : Signed P A} (h : c.auth σ q b = true) :
    c.auth σ' q b = true := by
  unfold Ctx.auth at *
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at *
  rcases h with h | ⟨y, hy, hy'⟩
  · exact Or.inl h
  · exact Or.inr ⟨y, he.2 y hy, hy'⟩

theorem stmtOk_mono {σ σ' : State P A} (he : Ext σ σ') {s : Sid P A} {b h : ℕ} {st : Stmt P A}
    (hok : Ctx.stmtOk Faults.none (c.auth σ) s b h st = true) : Ctx.stmtOk Faults.none (c.auth σ') s b h st = true := by
  unfold Ctx.stmtOk at *
  simp only [Bool.and_eq_true] at *
  refine ⟨hok.1, ?_⟩
  have h2 := hok.2
  cases hp : s.party h with
  | none => simp [hp] at h2
  | some p =>
    simp only [hp, Option.any_some] at h2 ⊢
    exact auth_mono he h2

theorem dealOk_mono {σ σ' : State P A} (he : Ext σ σ') {s : Sid P A} {b : ℕ} {sts : Stmts P A}
    (h : DealOk c σ s b sts) : DealOk c σ' s b sts :=
  ⟨h.1, fun z hz => stmtOk_mono he (h.2.1 z hz), h.2.2⟩

theorem logOk_mono {σ σ' : State P A} (he : Ext σ σ') {e : Entry P A} (h : LogOk c σ e) : LogOk c σ' e := by
  cases e with
  | deal s b sts => exact dealOk_mono he h
  | _ => exact h

theorem dealt_mono {σ σ' : State P A} (he : Ext σ σ') {s : Sid P A} {i : ℕ} {H : Header P A}
    (h : Dealt σ s i H) : Dealt σ' s i H := by
  obtain ⟨x, hx, keys, sh, h1, h2⟩ := h
  obtain ⟨x', hx', hg⟩ := he.1 x hx
  exact ⟨x', hx', keys, sh, hg.2.2.1 _ h1, hg.2.2.1 _ h2⟩

theorem netOk_mono {σ σ' : State P A} (he : Ext σ σ') {y : Ev P (P × Msg P A)} (h : NetOk σ y) : NetOk σ' y :=
  fun fr e => ⟨(h fr e).1, (h fr e).2.imp_right fun ⟨x, hx, sh, h1, h2⟩ =>
    let ⟨x', hx', hg⟩ := he.1 x hx
    ⟨x', hx', sh, hg.2.2.1 _ h1, hg.2.2.1 _ h2⟩⟩

theorem heldPrev_mono {x x' : Proc P A} (hm : ∀ y ∈ x.mem, y ∈ x'.mem) {s : Sid P A} {H : Header P A}
    (h : HeldPrev c x s H) : HeldPrev c x' s H :=
  h.imp fun _ k => ⟨fun b D e => hm _ (k.1 b D e), k.2⟩

theorem factOk_mono {σ σ' : State P A} (he : Ext σ σ') {x x' : Proc P A} (hg : Grows x x') {y : Fact P A}
    (h : FactOk c σ x y) : FactOk c σ' x' y := by
  obtain ⟨hp, hl, hm, _⟩ := hg
  cases y with
  | ok t => exact h
  | joined s j sh => exact ⟨by rw [hp]; exact h.1, h.2.1, h.2.2.1, by rw [hl]; exact h.2.2.2.1, h.2.2.2.2⟩
  | dealt s keys H =>
    obtain ⟨h0, j, sh, h1, h2⟩ := h
    exact ⟨heldPrev_mono hm h0, j, sh, hm _ h1, h2⟩
  | first s i H =>
    obtain ⟨⟨j, sh, h1, h2⟩, h3⟩ := h
    exact ⟨⟨j, sh, hm _ h1, fun e => (h2 e).imp fun _ k => hm _ k⟩, fun hi => dealt_mono he (h3 hi)⟩
  | good s i H key item =>
    obtain ⟨h0, j, sh, h1, h2⟩ := h
    exact ⟨heldPrev_mono hm h0, j, sh, hm _ h1, h2⟩
  | keyed s i H k =>
    obtain ⟨h0, j, sh, h1, h2⟩ := h
    exact ⟨heldPrev_mono hm h0, j, sh, hm _ h1, h2⟩
  | pts s i H xs =>
    obtain ⟨h0, j, sh, h1, h2⟩ := h
    exact ⟨heldPrev_mono hm h0, j, sh, hm _ h1, h2⟩
  | echoed e => exact fun s b sts e' => (h s b sts e').imp_left (dealOk_mono he)
  | held e => exact fun s b sts e' => (h s b sts e').imp_left (dealOk_mono he)
  | failed s b i q => exact h
  | made s l pay =>
    cases pay with
    | deal H key item =>
      obtain ⟨j, sh, keys, h1, h2, h3⟩ := h
      exact ⟨j, sh, keys, hm _ h1, hm _ h2, h3⟩
    | help i b k lf =>
      obtain ⟨h0, j, sh, sts, H, key, item, h1, h2, h3⟩ := h
      exact ⟨h0, j, sh, sts, H, key, item, hm _ h1, hm _ h2, h3⟩
    | relay i b xs =>
      obtain ⟨h0, j, sh, sts, H, h1, h2, h3⟩ := h
      exact ⟨h0, j, sh, sts, H, hm _ h1, hm _ h2, h3⟩
    | _ => exact h
  | got s h pay =>
    cases pay with
    | relay i b xs =>
      obtain ⟨j, sh, h1, h2⟩ := h
      refine ⟨j, sh, hm _ h1, fun hh => ?_⟩
      obtain ⟨h0, z, hz, sts, H, h3, h4⟩ := h2 hh
      obtain ⟨z', hz', hg⟩ := he.1 z hz
      exact ⟨h0, z', hz', sts, H, hg.2.2.1 _ h3, h4⟩
    | ask H hs => exact h
    | _ => trivial
  | _ => trivial

theorem stmtInv_mono {x x' : Proc P A} (hg : Grows x x') {st : Stmt P A} (h : StmtInv x st) : StmtInv x' st := by
  intro i say hi hs
  obtain ⟨h1, h2⟩ := h i say hi hs
  exact ⟨hg.2.2.1 _ h1, fun g => (h2 g).imp fun _ k => k.imp fun _ k' => hg.2.2.1 _ k'⟩

theorem sigOk_mono {σ σ' : State P A} (he : Ext σ σ') {y : Ev P (Signed P A)} (h : SigOk σ y) : SigOk σ' y := by
  intro st hst
  obtain ⟨x, hx, hp, hi⟩ := h st hst
  obtain ⟨x', hx', hg⟩ := he.1 x hx
  exact ⟨x', hx', hg.1.trans hp, stmtInv_mono hg hi⟩

def PlainPay : Pay P A → Prop
  | .deal .. | .ask .. | .answer .. | .forward .. | .complaint .. | .help .. | .relay .. => False
  | _ => True

def Plain : Fact P A → Prop
  | .ok _ | .joined .. | .dealt .. | .first .. | .good .. | .keyed .. | .pts .. | .failed .. | .echoed _ | .held _ =>
    False
  | .made _ _ pay => PlainPay pay
  | .got _ _ pay => (∀ i b xs, pay ≠ .relay i b xs) ∧ ∀ H hs, pay ≠ .ask H hs
  | _ => True

def Keyed : Fact P A → Prop
  | .first .. | .joined .. => True
  | _ => False

theorem plain_factOk {σ : State P A} {x : Proc P A} {y : Fact P A} (h : Plain y) : FactOk c σ x y := by
  cases y with
  | made s l pay => cases pay <;> simp_all [Plain, PlainPay, FactOk, MadeOk]
  | got s l pay => cases pay <;> first | trivial | exact absurd rfl (h.1 _ _ _) | exact absurd rfl (h.2 _ _)
  | _ => simp_all [Plain, FactOk]

theorem plain_not_keyed {y : Fact P A} (h : Plain y) : ¬ Keyed y := by
  cases y <;> simp_all [Plain, Keyed]

theorem onceOk_append {x : Proc P A} {l : List (Fact P A)} (h : OnceOk x) (hl : ∀ y ∈ l, ¬ Keyed y) :
    OnceOk { x with mem := l ++ x.mem } := by
  refine ⟨fun s i H H' h1 h2 => ?_, fun s j sh j' sh' h1 h2 => ?_⟩
  · simp only [List.mem_append] at h1 h2
    rcases h1 with h1 | h1
    · exact absurd trivial (hl _ h1)
    · rcases h2 with h2 | h2
      · exact absurd trivial (hl _ h2)
      · exact h.1 s i H H' h1 h2
  · simp only [List.mem_append] at h1 h2
    rcases h1 with h1 | h1
    · exact absurd trivial (hl _ h1)
    · rcases h2 with h2 | h2
      · exact absurd trivial (hl _ h2)
      · exact h.2 s j sh j' sh' h1 h2

theorem onceOk_add_first {x : Proc P A} {l : List (Fact P A)} (h : OnceOk x) {s : Sid P A} {i : ℕ}
    {H : Header P A} (hl : ∀ y ∈ l, y = .first s i H ∨ ¬ Keyed y)
    (hnone : ∀ H', H'.b = H.b → Fact.first s i H' ∉ x.mem) : OnceOk { x with mem := l ++ x.mem } := by
  have hfirst : ∀ s' i' H', Fact.first s' i' H' ∈ l → s' = s ∧ i' = i ∧ H' = H := by
    intro s' i' H' hm
    rcases hl _ hm with e | e
    · simp only [Fact.first.injEq] at e
      exact e
    · exact absurd trivial e
  have hj : ∀ s' j sh, Fact.joined s' j sh ∉ l := fun s' j sh hm => by
    rcases hl _ hm with e | e
    · cases e
    · exact e trivial
  refine ⟨fun s' i' H1 H2 h1 h2 hb => ?_, fun s' j1 sh1 j2 sh2 h1 h2 => ?_⟩
  · rcases List.mem_append.1 h1 with h1 | h1 <;> rcases List.mem_append.1 h2 with h2 | h2
    · rw [(hfirst _ _ _ h1).2.2, (hfirst _ _ _ h2).2.2]
    · obtain ⟨rfl, rfl, rfl⟩ := hfirst _ _ _ h1
      exact absurd h2 (hnone _ hb.symm)
    · obtain ⟨rfl, rfl, rfl⟩ := hfirst _ _ _ h2
      exact absurd h1 (hnone _ hb)
    · exact h.1 _ _ _ _ h1 h2 hb
  · rcases List.mem_append.1 h1 with h1 | h1
    · exact absurd h1 (hj _ _ _)
    · rcases List.mem_append.1 h2 with h2 | h2
      · exact absurd h2 (hj _ _ _)
      · exact h.2 _ _ _ _ _ h1 h2

theorem mem_toAll {s : Sid P A} {j : ℕ} {pay : ℕ → Pay P A} {y : Fact P A} (h : y ∈ toAll s j pay) :
    ∃ l, y = .got s j (pay l) ∨ y = .made s l (pay l) := by
  unfold toAll at h
  obtain ⟨l, _, rfl⟩ := List.mem_map.1 h
  by_cases e : l = j
  · exact ⟨l, Or.inl (by simp [e])⟩
  · exact ⟨l, Or.inr (by simp [e])⟩

theorem plain_toAll {s : Sid P A} {j : ℕ} {pay : ℕ → Pay P A} (hp : ∀ l, PlainPay (pay l)) :
    ∀ y ∈ toAll s j pay, Plain y := by
  intro y hy
  obtain ⟨l, rfl | rfl⟩ := mem_toAll hy
  · exact ⟨fun i b xs e => by have := hp l; rw [e] at this; exact this,
      fun H hs e => by have := hp l; rw [e] at this; exact this⟩
  · exact hp l

theorem toPosition_ok {σ : State P A} {x : Proc P A} {s : Sid P A} {j l : ℕ} {pay : Pay P A} (h : MadeOk c x s l pay)
    (hk : (∀ i b xs, pay ≠ .relay i b xs) ∧ ∀ H hs, pay ≠ .ask H hs := by simp) :
    FactOk c σ x (toPosition s j l pay) ∧ ¬ Keyed (toPosition s j l pay) := by
  unfold toPosition
  split
  · exact ⟨plain_factOk (y := .got s j pay) hk, fun k => k⟩
  · exact ⟨h, fun k => k⟩

theorem joinedAt_mem {x : Proc P A} {s : Sid P A} {y : ℕ × Share A} (h : x.joinedAt s = some y) :
    Fact.joined s y.1 y.2 ∈ x.mem := by
  obtain ⟨z, hz, hz'⟩ := List.exists_of_findSome?_eq_some h
  cases z with
  | joined s' j sh =>
    by_cases e : s' = s
    · subst e
      simp only [if_true, Option.some.injEq] at hz'
      subst hz'
      exact hz
    · simp [e] at hz'
  | _ => simp at hz'

theorem live_joined {x : Proc P A} {s : Sid P A} {y : ℕ × Share A} (h : c.live x s = some y) :
    Fact.joined s y.1 y.2 ∈ x.mem := by
  unfold Ctx.live at h
  split at h
  · exact joinedAt_mem h
  · simp at h

theorem firstHd_mem {x : Proc P A} {s : Sid P A} {b i : ℕ} {H : Header P A} (h : x.firstHd s b i = some H) :
    Fact.first s i H ∈ x.mem ∧ H.b = b := by
  obtain ⟨z, hz, hz'⟩ := List.exists_of_findSome?_eq_some h
  cases z with
  | first s' i' H' =>
    by_cases e : s' = s ∧ i' = i ∧ H'.b = b
    · obtain ⟨rfl, rfl, hb⟩ := e
      simp only [hb, and_self, if_true, Option.some.injEq] at hz'
      subst hz'
      exact ⟨hz, hb⟩
    · simp only [e, if_false] at hz'
      cases hz'
  | _ => simp at hz'

theorem firstHd_none {x : Proc P A} {s : Sid P A} {b i : ℕ} (h : x.firstHd s b i = none) (H : Header P A)
    (hb : H.b = b) : Fact.first s i H ∉ x.mem := by
  intro hm
  have := List.findSome?_eq_none_iff.1 h _ hm
  simp [hb] at this

theorem goodOn_mem {x : Proc P A} {s : Sid P A} {i : ℕ} {H : Header P A} {g : List A × List A}
    (h : x.goodOn s i H = some g) : Fact.good s i H g.1 g.2 ∈ x.mem := by
  obtain ⟨z, hz, hz'⟩ := List.exists_of_findSome?_eq_some h
  cases z with
  | good s' i' H' key item =>
    by_cases e : s' = s ∧ i' = i ∧ H' = H
    · obtain ⟨rfl, rfl, rfl⟩ := e
      simp only [and_self, if_true, Option.some.injEq] at hz'
      subst hz'
      exact hz
    · simp [e] at hz'
  | _ => simp at hz'

theorem dealtHd_mem {x : Proc P A} {s : Sid P A} {b : ℕ} {H : Header P A} (h : x.dealtHd s b = some H) :
    ∃ keys, Fact.dealt s keys H ∈ x.mem := by
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨z, hz, hz'⟩ := List.exists_of_findSome?_eq_some hg
  cases z with
  | dealt s' keys H' =>
    by_cases e : s' = s ∧ H'.b = b
    · obtain ⟨rfl, hb⟩ := e
      simp only [hb, and_self, if_true, Option.some.injEq] at hz'
      subst hz'
      exact ⟨keys, hz⟩
    · simp only [e, if_false] at hz'
      cases hz'
  | _ => simp at hz'

theorem dealtHd_none {x : Proc P A} {s : Sid P A} {b : ℕ} (h : x.dealtHd s b = none) (keys : List (List A))
    (H : Header P A) (hb : H.b = b) : Fact.dealt s keys H ∉ x.mem := by
  intro hm
  have h' : x.dealtAt s b = none := by simpa [Proc.dealtHd] using h
  have := List.findSome?_eq_none_iff.1 h' _ hm
  simp [hb] at this

theorem gateDeal_mem {x : Proc P A} {s : Sid P A} {b : ℕ} {sts : Stmts P A}
    (h : Ctx.gateDeal Faults.none x s b = some sts) : Fact.held (.deal s b sts) ∈ x.mem := by
  simp only [Ctx.gateDeal, Ctx.gateDec, Faults.none, Bool.false_eq_true, if_false, Option.bind_eq_some_iff] at h
  obtain ⟨e, he, hm⟩ := h
  obtain ⟨z, hz, hz'⟩ := List.exists_of_findSome?_eq_some he
  cases z with
  | held e' =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hz'
    obtain ⟨hd, rfl⟩ := hz'
    cases e' with
    | deal s' b' sts' =>
      simp only [Entry.dec, Option.some.injEq, Prod.mk.injEq, Dec.deal.injEq] at hd hm
      obtain ⟨rfl, rfl⟩ := hd
      subst hm
      exact hz
    | _ => simp at hm
  | _ => simp at hz'

theorem mapM_range' {β : Type} (g : ℕ → Option β) : ∀ (k a : ℕ) (ys : List β), (List.range' a k).mapM g = some ys →
    ys.length = k ∧ ∀ (b : ℕ) y, ys[b]? = some y → g (a + b) = some y
  | 0, a, ys, h => by
    simp only [List.range'_zero, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | k + 1, a, ys, h => by
    rw [List.range'_succ, List.mapM_cons] at h
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y0, h0, rest, hr, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_range' g k (a + 1) rest hr
    refine ⟨by simp [h1], fun b y hb => ?_⟩
    cases b with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      exact h0
    | succ b =>
      rw [List.getElem?_cons_succ] at hb
      rw [← h2 b y hb]
      congr 1
      omega

theorem shapes_length {F : Faults} {s : Sid P A} (ds : List (Stmts P A)) : (c.shapes F s ds).length = ds.length := by
  simp [Ctx.shapes]

theorem prevFor_spec {x : Proc P A} {s : Sid P A} {b : ℕ} {prev : List Shape}
    (h : c.prevFor Faults.none x s b = some prev) : prev.length = b - 1 ∧ ∃ ds : List (Stmts P A),
      (∀ (k : ℕ) D, ds[k]? = some D → Fact.held (.deal s (k + 1) D) ∈ x.mem) ∧ prev = c.shapes Faults.none s ds := by
  obtain ⟨ds, hds, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := mapM_range' _ _ _ _ hds
  exact ⟨by rw [shapes_length, h1], ds, fun k D e => by rw [Nat.add_comm]; exact gateDeal_mem (h2 k D e), rfl⟩

theorem onHeld_spec {x : Proc P A} {s : Sid P A} {H : Header P A} (h : c.onHeld Faults.none x s H = true) :
    HeldPrev c x s H :=
  (prevFor_spec (of_decide_eq_true h)).2

theorem aboveMark_fresh {x : Proc P A} {s : Sid P A} (h : c.aboveMark x s = true) (j : ℕ) (sh : Share A) :
    Fact.joined s j sh ∉ x.mem := by
  intro hm
  unfold Ctx.aboveMark at h
  have := List.all_eq_true.1 h _ hm
  simp at this

theorem party_positionIn {s : Sid P A} {p : P} {j : ℕ} (h : positionIn s.committee p = some j) : s.party j = some p := by
  unfold positionIn at h
  split at h
  · rename_i hp
    cases h
    have hlt : s.committee.ps.idxOf p < s.committee.ps.length := List.idxOf_lt_length_iff.2 hp
    simp [Sid.party, Committee.party, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
  · simp at h

theorem party_position {s : Sid P A} {j : ℕ} {p : P} (h : s.party j = some p) : j ∈ s.positions := by
  unfold Sid.party Committee.party at h
  split at h
  · simp at h
  · rename_i hj
    have hlt : j - 1 < s.committee.ps.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at h
      simp at h
    exact mem_positions.2 ⟨by omega, by unfold Sid.n Committee.n; omega⟩

theorem member_of_life {s : Sid P A} {j u : ℕ} {p : P} (h : s.party j = some p) (hl : s.life j = some u) :
    j ∈ s.members := List.mem_filter.2 ⟨party_position h, by simp [hl]⟩

theorem frame_mem {x : Proc P A} {s : Sid P A} {h : ℕ} {nm : Name} {pay : Pay P A} (hp : x.frame s h nm = some pay) :
    Fact.got s h pay ∈ x.mem ∧ pay.name = nm := by
  refine ⟨?_, by simpa using List.find?_some hp⟩
  obtain ⟨z, hz, e⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some hp)
  cases z <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
  exact hz

theorem party_inj {s : Sid P A} (hnd : s.committee.ps.Nodup) {j j' : ℕ} {p : P} (h : s.party j = some p)
    (h' : s.party j' = some p) : j = j' := by
  have hj := mem_positions.1 (party_position h)
  have hj' := mem_positions.1 (party_position h')
  unfold Sid.party Committee.party at h h'
  rw [if_neg (by omega)] at h h'
  rw [List.getElem?_eq_getElem (by unfold Sid.n Committee.n at hj; omega)] at h
  rw [List.getElem?_eq_getElem (by unfold Sid.n Committee.n at hj'; omega)] at h'
  have := (List.Nodup.getElem_inj_iff hnd).1 ((Option.some.inj h).trans (Option.some.inj h').symm)
  omega

theorem dealt_honest {σ : State P A} (h : Inv c σ) {s : Sid P A} {i : ℕ} {H : Header P A} (hd : Dealt σ s i H) :
    HonestHd c s i H ∧ ∃ x ∈ σ.procs, HeldPrev c x s H := by
  obtain ⟨x, hx, keys, sh, h1, h2⟩ := hd
  obtain ⟨h0, j, sh', hj, hw⟩ := h.facts x hx _ h2
  obtain ⟨rfl, -⟩ := (h.once x hx).2 _ _ _ _ _ hj h1
  exact ⟨⟨keys, sh', hw⟩, x, hx, h0⟩

theorem net_dealt {σ : State P A} (h : Inv c σ) {y : Ev P (P × Msg P A)} (hy : y ∈ σ.net) {fr : Frame P A}
    {H : Header P A} (e : y.x.2 = .frame fr) (hH : fr.pay.dealerHd = some H) : Dealt σ fr.sid fr.src H := by
  rcases (h.net y hy fr e).2 with k | ⟨x, hx, sh, h1, h2⟩
  · simp [k, Pay.dealerHd] at hH
  · cases hp : fr.pay <;> simp only [hp, Pay.dealerHd, Option.some.injEq, reduceCtorEq] at hH h2
    subst hH
    obtain ⟨j, sh', keys, -, hk, -⟩ := h.facts x hx _ h2
    exact ⟨x, hx, keys, sh, h1, hk⟩

theorem running_spec {σ : State P A} {pid : ℕ} {x : Proc P A} (h : σ.running pid = some x) :
    σ.procs[pid]? = some x := by
  unfold State.running at h
  cases hp : σ.procs[pid]? with
  | none => simp [hp] at h
  | some x0 =>
    rw [hp] at h
    simp only [Option.filter] at h
    split at h
    · cases h
      rfl
    · simp at h

theorem running_mem {σ : State P A} {pid : ℕ} {x : Proc P A} (h : σ.running pid = some x) : x ∈ σ.procs :=
  List.mem_of_getElem? (running_spec h)

theorem ext_set {σ σ' : State P A} {pid : ℕ} {x x' : Proc P A} (hx : σ.procs[pid]? = some x) (hg : Grows x x')
    (hp : σ'.procs = σ.procs.set pid x') (hs : ∀ y ∈ σ.sigs, y ∈ σ'.sigs) : Ext σ σ' ∧ x' ∈ σ'.procs := by
  have hlt : pid < σ.procs.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hx
    simp at hx
  have hx' : x' ∈ σ'.procs := by
    rw [hp]
    exact List.mem_of_getElem? (List.getElem?_set_self hlt)
  refine ⟨⟨fun z hz => ?_, hs⟩, hx'⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hz
  by_cases e : k = pid
  · subst e
    rw [hx] at hk
    cases hk
    exact ⟨x', hx', hg⟩
  · refine ⟨z, ?_, Grows.refl z⟩
    rw [hp]
    exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm e)]; exact hk)

theorem inv_set {σ σ' : State P A} {pid : ℕ} {x x' : Proc P A} {newNet : List (Ev P (P × Msg P A))}
    {newSigs : List (Ev P (Signed P A))} (h : Inv c σ) (hx : σ.procs[pid]? = some x) (hg : Grows x x')
    (hp : σ'.procs = σ.procs.set pid x') (hsig : σ'.sigs = newSigs ++ σ.sigs) (hnet : σ'.net = σ.net ++ newNet)
    (hf : ∀ y ∈ x'.mem, y ∈ x.mem ∨ FactOk c σ' x' y) (ho : OnceOk x') (hn : ∀ m ∈ newNet, NetOk σ' m)
    (hgs : ∀ y ∈ newSigs, SigOk σ' y) (hl : ∀ w, ∀ e ∈ x'.logs w, e ∈ x.logs w ∨ LogOk c σ e) : Inv c σ' := by
  have hxm : x ∈ σ.procs := List.mem_of_getElem? hx
  obtain ⟨he, _⟩ := ext_set hx hg hp (fun y hy => by rw [hsig]; exact List.mem_append_right _ hy)
  have hmem : ∀ z ∈ σ'.procs, z ∈ σ.procs ∨ z = x' := fun z hz => by
    rw [hp] at hz
    exact List.mem_or_eq_of_mem_set hz
  refine ⟨fun z hz => ?_, fun z hz y hy => ?_, fun z hz => ?_, fun y hy => ?_, fun y hy => ?_,
    fun z hz w e he' => ?_⟩
  · rcases hmem z hz with hz | rfl
    · exact h.honest z hz
    · rw [hg.1]
      exact h.honest x hxm
  · rcases hmem z hz with hz | rfl
    · exact factOk_mono he (Grows.refl z) (h.facts z hz y hy)
    · rcases hf y hy with hy | hy
      · exact factOk_mono he hg (h.facts x hxm y hy)
      · exact hy
  · rcases hmem z hz with hz | rfl
    · exact h.once z hz
    · exact ho
  · rw [hnet] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact netOk_mono he (h.net y hy)
    · exact hn y hy
  · rw [hsig] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hgs y hy
    · exact sigOk_mono he (h.sigs y hy)
  · rcases hmem z hz with hz | rfl
    · exact logOk_mono he (h.logs z hz w e he')
    · rcases hl w e he' with k | k
      · exact logOk_mono he (h.logs x hxm w e k)
      · exact logOk_mono he k

theorem grows_add (x : Proc P A) (r : Res P A) : Grows x { x with mem := r.facts ++ x.mem } :=
  ⟨rfl, rfl, fun _ hy => List.mem_append_right _ hy, fun _ _ h => h⟩

theorem ext_add {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A} (hx : σ.running pid = some x) :
    Ext σ (σ.add pid x r) ∧ { x with mem := r.facts ++ x.mem } ∈ (σ.add pid x r).procs :=
  ext_set (running_spec hx) (grows_add x r) rfl (fun _ hy => List.mem_append_right _ hy)

def ActOk (c : Ctx K A P) (σ : State P A) (pid : ℕ) (x : Proc P A) (r : Res P A) : Prop :=
  (∀ y ∈ r.facts, FactOk c (σ.add pid x r) { x with mem := r.facts ++ x.mem } y) ∧
    OnceOk { x with mem := r.facts ++ x.mem } ∧
    (∀ m ∈ r.posts, NetOk (σ.add pid x r) (⟨pid, x.party, m⟩ : Ev P (P × Msg P A))) ∧
    ∀ b ∈ r.sigs, SigOk (σ.add pid x r) (⟨pid, x.party, b⟩ : Ev P (Signed P A))

theorem inv_add {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A} (h : Inv c σ) (hx : σ.running pid = some x)
    (ha : ActOk c σ pid x r) : Inv c (σ.add pid x r) := by
  obtain ⟨hf, ho, hn, hgs⟩ := ha
  refine inv_set h (running_spec hx) (grows_add x r) rfl rfl rfl (fun y hy => ?_) ho (fun m hm => ?_)
    (fun y hy => ?_) (fun w e he => Or.inl he)
  · rcases List.mem_append.1 hy with hy | hy
    · exact Or.inr (hf y hy)
    · exact Or.inl hy
  · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    exact hn m' hm'
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact hgs b hb

theorem actOk_facts {σ : State P A} {pid : ℕ} {x : Proc P A} {fs : List (Fact P A)} (h : Inv c σ)
    (hx : σ.running pid = some x) (hf : ∀ y ∈ fs, FactOk c σ x y ∧ ¬ Keyed y) : ActOk c σ pid x { facts := fs } :=
  ⟨fun y hy => factOk_mono (ext_add hx).1 (grows_add x _) (hf y hy).1,
    onceOk_append (h.once x (running_mem hx)) fun y hy => (hf y hy).2, fun m hm => by simp at hm,
    fun b hb => by simp at hb⟩

theorem actOk_plain {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A} (h : Inv c σ)
    (hx : σ.running pid = some x) (hf : ∀ y ∈ r.facts, Plain y)
    (hn : ∀ m ∈ r.posts, NetOk (σ.add pid x r) (⟨pid, x.party, m⟩ : Ev P (P × Msg P A)))
    (hs : ∀ b ∈ r.sigs, ∀ st, b ≠ .stmt st) : ActOk c σ pid x r :=
  ⟨fun y hy => plain_factOk (hf y hy), onceOk_append (h.once x (running_mem hx))
    fun y hy => plain_not_keyed (hf y hy), hn, fun b hb st e => absurd e (hs b hb st)⟩

end Dealing

end Gyre.Async
