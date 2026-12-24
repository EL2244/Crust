import Mathlib.Order.Monotone.Basic
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.SplitIfs
/-! No double spend at transaction level: parts, ck ports, cover list, pointer rule,
monotone lowest anchor, era table. -/
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace NoDoubleSpend
variable {Note Node Pay Key CK : Type}

/-- A record with the key multiset under its root. J = [lo, hi). -/
structure Rec (Node Key : Type) where
  v : Node
  lo : Nat
  hi : Nat
  ks : List Key
deriving DecidableEq

/-- The port rule and three weakened forms (used only in counterexamples). -/
inductive PortRule | inOrder | anyAnchor | freeFirst | unordered
deriving DecidableEq

structure Params (Note Node Pay Key CK : Type) where
  lo : Nat → Nat                 -- lowest anchor of block t (t - G_a)
  ep : Nat → Nat
  f0 : Nat → Nat
  f : Nat → Nat
  inI : Node → Nat → Bool        -- v is admissible and x is in I_v
  birth : Note → Nat             -- s0 inside lam
  pub : Note → Nat → Pay
  key : Note → Node → Key
  ext : Pay × Nat → Node → Key
  conf : Pay × Nat → Pay × Nat → Bool
  ck : Note → Nat → Nat → CK     -- ck(c, ctr) under mk
  rule : PortRule

structure Good (P : Params Note Node Pay Key CK) : Prop where
  lo : Monotone P.lo
  ep : Monotone P.ep
  f0 : Monotone P.f0
  le : ∀ h, P.f0 h ≤ P.f h
  ext : ∀ n e v, P.inI v e = true → P.ext (P.pub n e, e) v = P.key n v
  conf : ∀ n h h1, P.f h1 ≤ P.ep h → P.f h ≤ P.ep h1 →
    P.conf (P.pub n (P.ep h), P.ep h) (P.pub n (P.ep h1), P.ep h1) = true
  rule : P.rule = .inOrder

structure State (Note Node Pay Key CK : Type) where
  t : Nat
  win : List (Pay × Nat)
  hist : List (Pay × Nat)
  tiles : List (Rec Node Key)
  covers : List (List (Rec Node Key) × Nat)
  outs : List (Note × Nat)
  ckl : List (CK × Nat)
  spent : List (Note × Nat)

inductive Src where
  | root (t0 : Nat)
  | tree (c ctr t0 : Nat)
  | prev (c : Nat)
  | port (c ctr : Nat)

structure Wit (Note Node Key : Type) where
  n : Note
  src : Src
  cov : List (Rec Node Key × Bool)   -- true = used
  tc : Nat                           -- height at which the cover was listed

inductive Slot (Note Node Pay Key : Type) where
  | dummy (p : Pay)
  | ckpt (w : Wit Note Node Key) (c' : Nat) (p : Pay)
  | spend (w : Wit Note Node Key)

inductive Out (Note CK : Type) where
  | note (n : Note)
  | ck (x : CK) (ctr : Nat)

structure Part (Note Node Pay Key CK : Type) where
  h : Nat
  pin : Option CK
  pout : Option CK
  pctr : Nat
  slots : List (Slot Note Node Pay Key)
  outs : List (Out Note CK)

inductive Event (Note Node Pay Key CK : Type) where
  | tick
  | admit (T : Rec Node Key)
  | cover (C : List (Rec Node Key))
  | mint (n : Note)
  | tx (ps : List (Part Note Node Pay Key CK))

section
variable [DecidableEq Note] [DecidableEq Node] [DecidableEq Key] [DecidableEq CK]
variable (P : Params Note Node Pay Key CK)

def srcC (n : Note) : Src → Nat
  | .root _ => P.birth n
  | .tree c _ _ => c
  | .prev c => c
  | .port c _ => c

/-- pin is the port-in for slot 0 and none later; prev is slot l-1's checkpoint. -/
def srcOK (st : State Note Node Pay Key CK) (h : Nat) (pin : Option CK)
    (prev : Option (Note × Nat)) (n : Note) : Src → Prop
  | .root t0 => (n, t0) ∈ st.outs ∧ t0 ≤ h
  | .tree c r t0 => (P.ck n c r, t0) ∈ st.ckl ∧ t0 ≤ h
  | .prev c => prev = some (n, c)
  | .port c r => pin = some (P.ck n c r)
instance (st h pin prev n s) : Decidable (srcOK P st h pin prev n s) := by
  cases s <;> (unfold srcOK; infer_instance)

/-- Skip, or start ≤ z, key absent, z := end. Ends with tgt ≤ z. -/
def ptr (n : Note) (tgt : Nat) : Nat → List (Rec Node Key × Bool) → Prop
  | z, [] => tgt ≤ z
  | z, (_, false) :: r => ptr n tgt z r
  | z, (T, true) :: r => (T.lo ≤ z ∧ P.key n T.v ∉ T.ks) ∧ ptr n tgt T.hi r
instance decPtr (n : Note) (tgt) : ∀ z r, Decidable (ptr P n tgt z r)
  | _, [] => by unfold ptr; infer_instance
  | z, (_, false) :: r => by unfold ptr; exact decPtr n tgt z r
  | _, (T, true) :: r => by
      unfold ptr
      have := decPtr n tgt T.hi r
      infer_instance

def witOK (st : State Note Node Pay Key CK) (h : Nat) (pin : Option CK)
    (prev : Option (Note × Nat)) (w : Wit Note Node Key) (tgt : Nat) : Prop :=
  srcOK P st h pin prev w.n w.src ∧ ptr P w.n tgt (srcC P w.n w.src) w.cov ∧
  ((∀ x ∈ w.cov, x.2 = false) ∨ ((w.cov.map Prod.fst, w.tc) ∈ st.covers ∧ w.tc ≤ h))
instance (st h pin prev w tgt) : Decidable (witOK P st h pin prev w tgt) := by
  unfold witOK; infer_instance

def slotCk : Slot Note Node Pay Key → Option (Note × Nat)
  | .ckpt w c' _ => some (w.n, c')
  | _ => none

def slotOK (st : State Note Node Pay Key CK) (h : Nat) (pin : Option CK)
    (prev : Option (Note × Nat)) : Slot Note Node Pay Key → Prop
  | .dummy _ => True
  | .ckpt w c' _ => witOK P st h pin prev w c'
  | .spend w => witOK P st h pin prev w (P.f h)
instance (st h pin prev s) : Decidable (slotOK P st h pin prev s) := by
  cases s <;> (unfold slotOK; infer_instance)

def slotsOK (st : State Note Node Pay Key CK) (h : Nat) :
    Option CK → Option (Note × Nat) → List (Slot Note Node Pay Key) → Prop
  | _, _, [] => True
  | pin, prev, s :: r => slotOK P st h pin prev s ∧ slotsOK st h none (slotCk s) r
instance decSlots (st h) : ∀ pin prev r, Decidable (slotsOK P st h pin prev r)
  | _, _, [] => by unfold slotsOK; infer_instance
  | _, _, s :: r => by
      unfold slotsOK
      have := decSlots st h none (slotCk s) r
      infer_instance

def ckOf (s : Option (Slot Note Node Pay Key)) (ctr : Nat) : Option CK :=
  (s.bind slotCk).map (fun x => P.ck x.1 x.2 ctr)

/-- The output rule; consensus writes s0 = e(t) into the leaf. -/
def outOK (t : Nat) (sl : List (Slot Note Node Pay Key)) (j : Nat) : Out Note CK → Prop
  | .note n => P.birth n = P.ep t
  | .ck x r => 0 < j ∧ ckOf P sl[j]? r = some x
instance (t sl j o) : Decidable (outOK P t sl j o) := by
  cases o <;> (unfold outOK; infer_instance)

/-- Part validity and the leaf relation against the chain state. -/
def partOK (st : State Note Node Pay Key CK) (p : Part Note Node Pay Key CK) : Prop :=
  (P.lo st.t ≤ p.h ∧ p.h < st.t) ∧ slotsOK P st p.h p.pin none p.slots ∧
  (∀ o ∈ p.outs.zipIdx, outOK P st.t p.slots o.2 o.1) ∧
  (p.pout = none ∨ p.pout = ckOf P p.slots.getLast? p.pctr)
instance (st p) : Decidable (partOK P st p) := by unfold partOK; infer_instance

def chain (sameH : Bool) : Option CK → Nat → List (Part Note Node Pay Key CK) → Bool
  | o, _, [] => decide (o = none)
  | o, h, p :: r => decide (p.pin = o) && (decide (o = none) || !sameH || decide (p.h = h)) &&
      chain sameH p.pout p.h r

/-- The port rule. -/
def portOK (ps : List (Part Note Node Pay Key CK)) : PortRule → Bool
  | .inOrder => chain true none 0 ps
  | .anyAnchor => chain false none 0 ps
  | .freeFirst => match ps with
      | [] => true
      | p :: r => chain true p.pout p.h r
  | .unordered => ps.all fun p => decide (p.pin = none) ||
      ps.any fun q => decide (q.pout = p.pin) && decide (q.h = p.h)

def entry (h : Nat) : Slot Note Node Pay Key → Pay × Nat
  | .dummy p => (p, P.ep h)
  | .ckpt _ _ p => (p, P.ep h)
  | .spend w => (P.pub w.n (P.ep h), P.ep h)

def spends (h : Nat) : Slot Note Node Pay Key → List (Note × Nat)
  | .spend w => [(w.n, P.ep h)]
  | _ => []

def file1 (st : State Note Node Pay Key CK) (x : Nat × Slot Note Node Pay Key) :
    State Note Node Pay Key CK :=
  { st with win := entry P x.1 x.2 :: st.win, hist := entry P x.1 x.2 :: st.hist,
            spent := spends P x.1 x.2 ++ st.spent }

/-- In order, each entry conflicts with nothing in the window, then joins it. -/
def file (st : State Note Node Pay Key CK) :
    List (Nat × Slot Note Node Pay Key) → Option (State Note Node Pay Key CK)
  | [] => some st
  | x :: r => if ∀ b ∈ st.win, P.conf (entry P x.1 x.2) b = false then file (file1 P st x) r
              else none

def noteOf : Out Note CK → Option Note | .note n => some n | _ => none
def ckvOf : Out Note CK → Option CK | .ck x _ => some x | _ => none

def append (st : State Note Node Pay Key CK) (os : List (Out Note CK)) :
    State Note Node Pay Key CK :=
  { st with outs := (os.filterMap noteOf).map (·, st.t) ++ st.outs,
            ckl := (os.filterMap ckvOf).map (·, st.t) ++ st.ckl }

/-- What the listing rule must guarantee of an admitted tile: J inside I_v, closed, holds all filed keys. -/
def tileOK (st : State Note Node Pay Key CK) (T : Rec Node Key) : Prop :=
  (∀ x < T.hi, T.lo ≤ x → P.inI T.v x = true) ∧ T.hi ≤ P.ep (P.lo st.t) ∧
  ∀ a ∈ st.hist, T.lo ≤ a.2 → a.2 < T.hi → P.ext a T.v ∈ T.ks
instance (st T) : Decidable (tileOK P st T) := by unfold tileOK; infer_instance

def isNull (T : Rec Node Key) : Prop := T.lo = 2 ^ 63 ∧ T.hi = 0
instance (T : Rec Node Key) : Decidable (isNull T) := by unfold isNull; infer_instance

def step (st : State Note Node Pay Key CK) :
    Event Note Node Pay Key CK → Option (State Note Node Pay Key CK)
  | .tick => some { st with t := st.t + 1,
                            win := st.win.filter (fun a => P.f0 (P.lo (st.t + 1)) ≤ a.2) }
  | .admit T => if tileOK P st T then some { st with tiles := T :: st.tiles } else none
  | .cover C => if ∀ T ∈ C, T ∈ st.tiles ∨ isNull T then
      some { st with covers := (C, st.t) :: st.covers } else none
  | .mint n => if P.birth n = P.ep st.t then some (append st [.note n]) else none
  | .tx ps => if portOK ps P.rule = true ∧ ∀ p ∈ ps, partOK P st p then
      (file P st (ps.flatMap fun p => p.slots.map (p.h, ·))).map
        (append · (ps.flatMap (·.outs))) else none

def init : State Note Node Pay Key CK := ⟨0, [], [], [], [], [], [], []⟩

def run (st : State Note Node Pay Key CK) :
    List (Event Note Node Pay Key CK) → Option (State Note Node Pay Key CK)
  | [] => some st
  | ev :: r => (step P st ev).bind (fun s => run s r)

/-! The inputs on which the checks of an event evaluate the checkpoint hash. -/
def srcCall (n : Note) : Src → List (Note × Nat × Nat)
  | .tree c r _ => [(n, c, r)]
  | .port c r => [(n, c, r)]
  | _ => []
def slotCalls : Slot Note Node Pay Key → List (Note × Nat × Nat)
  | .dummy _ => []
  | .ckpt w _ _ => srcCall w.n w.src
  | .spend w => srcCall w.n w.src
def ckCall (s : Option (Slot Note Node Pay Key)) (ctr : Nat) : List (Note × Nat × Nat) :=
  ((s.bind slotCk).map fun x => (x.1, x.2, ctr)).toList
def outCalls (sl : List (Slot Note Node Pay Key)) : Out Note CK × Nat → List (Note × Nat × Nat)
  | (.ck _ r, j) => ckCall sl[j]? r
  | _ => []
def Part.calls (p : Part Note Node Pay Key CK) : List (Note × Nat × Nat) :=
  p.slots.flatMap slotCalls ++ p.outs.zipIdx.flatMap (outCalls p.slots) ++ ckCall p.slots.getLast? p.pctr
def ckCalls : Event Note Node Pay Key CK → List (Note × Nat × Nat)
  | .tx ps => ps.flatMap Part.calls
  | _ => []
/-- Two different inputs in L have the same checkpoint string. -/
def Collide (L : List (Note × Nat × Nat)) : Prop :=
  ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ P.ck a.1 a.2.1 a.2.2 = P.ck b.1 b.2.1 b.2.2

/-- Pointer semantics. -/
theorem ptr_sem (n : Note) (tgt : Nat) : ∀ r z, ptr P n tgt z r →
    ∀ x, z ≤ x → x < tgt → ∃ T, (T, true) ∈ r ∧ T.lo ≤ x ∧ x < T.hi ∧ P.key n T.v ∉ T.ks
  | [], z, h, x, h2, h3 => by unfold ptr at h; omega
  | (_, false) :: r, z, h, x, h2, h3 => by
      unfold ptr at h
      obtain ⟨T, a, b⟩ := ptr_sem n tgt r z h x h2 h3
      exact ⟨T, List.mem_cons_of_mem _ a, b⟩
  | (T, true) :: r, z, h, x, h2, h3 => by
      unfold ptr at h
      by_cases hx : T.hi ≤ x
      · obtain ⟨T, a, b⟩ := ptr_sem n tgt r _ h.2 x hx h3
        exact ⟨T, List.mem_cons_of_mem _ a, b⟩
      · exact ⟨T, List.mem_cons_self, h.1.1.trans h2, by omega, h.1.2⟩

variable (L : List (Note × Nat × Nat))

/-- No spend of n, past or future, is filed below c; n exists; born by e(h). -/
structure Fact (st : State Note Node Pay Key CK) (n : Note) (c h : Nat) : Prop where
  past : ∀ e, (n, e) ∈ st.spent → c ≤ e
  fut : c ≤ P.birth n ∨ c ≤ P.ep (P.lo st.t)
  ex : ∃ t0, (n, t0) ∈ st.outs
  born : P.birth n ≤ P.ep h

def CkFact (st : State Note Node Pay Key CK) (x : CK) (h : Nat) : Prop :=
  ∃ n c r, (x = P.ck n c r ∧ (n, c, r) ∈ L) ∧ Fact P st n c h

structure Inv (st : State Note Node Pay Key CK) : Prop where
  sp : ∀ n e, (n, e) ∈ st.spent → P.birth n ≤ e ∧ (∃ t0, (n, t0) ∈ st.outs) ∧
        (P.pub n e, e) ∈ st.hist ∧
        ∃ h1, (P.f h1 ≤ P.birth n ∨ P.f h1 ≤ P.ep (P.lo st.t)) ∧ e = P.ep h1
  win : ∀ a ∈ st.hist, P.f0 (P.lo st.t) ≤ a.2 → a ∈ st.win
  tl : ∀ T ∈ st.tiles, tileOK P st T
  cv : ∀ C ∈ st.covers, ∀ T ∈ C.1, T ∈ st.tiles ∨ isNull T
  ck : ∀ x t0, (x, t0) ∈ st.ckl → CkFact P L st x t0
  pos : ∀ n t0, (n, t0) ∈ st.outs → P.birth n ≤ P.ep t0
  nd : (st.spent.map Prod.fst).Nodup

variable {P L}

theorem Fact.mono (g : Good P) {st n c h h'} (F : Fact P st n c h) (hh : h ≤ h') :
    Fact P st n c h' := ⟨F.past, F.fut, F.ex, F.born.trans (g.ep hh)⟩

theorem CkFact.use (nc : ¬ Collide P L) {st n c r h} (m : (n, c, r) ∈ L) (F : CkFact P L st (P.ck n c r) h) :
    Fact P st n c h := by
  obtain ⟨n', c', r', ⟨e, m'⟩, F⟩ := F
  have : (n, c, r) = (n', c', r') := by_contra fun ne => nc ⟨_, m, _, m', ne, e⟩
  cases this
  exact F

theorem wit_fact (g : Good P) (nc : ¬ Collide P L) {st} (I : Inv P L st) {h pin prev w tgt}
    (m : srcCall w.n w.src ⊆ L)
    (hp : ∀ x, pin = some x → CkFact P L st x h)
    (hq : ∀ n c, prev = some (n, c) → Fact P st n c h)
    (hw : witOK P st h pin prev w tgt) : Fact P st w.n tgt h := by
  obtain ⟨hs, hc, hm⟩ := hw
  have S : Fact P st w.n (srcC P w.n w.src) h := by
    generalize w.src = s at hs m
    cases s with
    | root t0 =>
      exact ⟨fun e he => (I.sp _ e he).1, Or.inl le_rfl, ⟨t0, hs.1⟩,
        (I.pos _ t0 hs.1).trans (g.ep hs.2)⟩
    | tree c r t0 => exact ((I.ck _ _ hs.1).use nc (m List.mem_cons_self)).mono g hs.2
    | prev c => exact hq _ _ hs
    | port c r => exact (hp _ hs).use nc (m List.mem_cons_self)
  have tile : ∀ T x, (T, true) ∈ w.cov → x < T.hi → tileOK P st T := by
    intro T x hT hx
    rcases hm with hm | hm
    · cases hm _ hT
    · rcases I.cv _ hm.1 T (List.mem_map.2 ⟨_, hT, rfl⟩) with a | a
      · exact I.tl T a
      · have := a.2; omega
  refine ⟨fun e he => ?_, ?_, S.ex, S.born⟩
  · by_contra hlt
    obtain ⟨T, hT, hlo, hhi, hk⟩ := ptr_sem P _ _ _ _ hc e (S.past e he) (by omega)
    obtain ⟨-, -, ha, -⟩ := I.sp _ e he
    obtain ⟨w1, -, w3⟩ := tile T e hT hhi
    have := w3 _ ha hlo hhi
    rw [g.ext _ e _ (w1 e hhi hlo)] at this
    exact hk this
  · have := S.fut
    by_cases hle : tgt ≤ srcC P w.n w.src
    · omega
    · obtain ⟨T, hT, -, hhi, -⟩ := ptr_sem P _ _ _ _ hc (tgt - 1) (by omega) (by omega)
      have := (tile T _ hT hhi).2.1
      omega

variable (P) in
def SlotFact (st : State Note Node Pay Key CK) (h : Nat) : Slot Note Node Pay Key → Prop
  | .dummy _ => True
  | .ckpt w c' _ => Fact P st w.n c' h
  | .spend w => Fact P st w.n (P.f h) h

theorem SlotFact.ck {st h s n c} (F : SlotFact P st h s) (e : slotCk s = some (n, c)) :
    Fact P st n c h := by
  cases s <;> simp only [slotCk] at e <;> cases e
  exact F

theorem slots_fact (g : Good P) (nc : ¬ Collide P L) {st} (I : Inv P L st) {h} : ∀ sl pin prev,
    (∀ s ∈ sl, slotCalls s ⊆ L) →
    (∀ x, pin = some x → CkFact P L st x h) → (∀ n c, prev = some (n, c) → Fact P st n c h) →
    slotsOK P st h pin prev sl → ∀ s ∈ sl, SlotFact P st h s
  | [], _, _, _, _, _, _ => by simp
  | s :: r, pin, prev, m, hp, hq, hs => by
      have F : SlotFact P st h s := by
        have := hs.1
        have m := m s List.mem_cons_self
        cases s with
        | dummy => trivial
        | ckpt => exact wit_fact g nc I m hp hq this
        | spend => exact wit_fact g nc I m hp hq this
      intro s' hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact F
      · exact slots_fact g nc I r none _ (fun t ht => m t (List.mem_cons_of_mem _ ht)) (by simp) (fun n c e => F.ck e) hs.2 s' hm

theorem ckOf_fact {st h} {sl : List (Slot Note Node Pay Key)} (F : ∀ s ∈ sl, SlotFact P st h s)
    {o r x} (ho : ∀ s, o = some s → s ∈ sl) (m : ckCall o r ⊆ L) (e : ckOf P o r = some x) : CkFact P L st x h := by
  simp only [ckOf, Option.map_eq_some_iff, Option.bind_eq_some_iff] at e
  obtain ⟨⟨n, c⟩, ⟨s, h1, h2⟩, rfl⟩ := e
  exact ⟨n, c, r, ⟨rfl, m (by simp [ckCall, h1, h2])⟩, (F s (ho s h1)).ck h2⟩

/-- Ports run forward under one anchor, so every slot's claim is grounded. -/
theorem parts_fact (g : Good P) (nc : ¬ Collide P L) {st} (I : Inv P L st) : ∀ ps o h0,
    (∀ p ∈ ps, Part.calls p ⊆ L) →
    (∀ x, o = some x → CkFact P L st x h0) → chain true o h0 ps = true →
    (∀ p ∈ ps, partOK P st p) → ∀ p ∈ ps, ∀ s ∈ p.slots, SlotFact P st p.h s
  | [], _, _, _, _, _, _ => by simp
  | p :: r, o, h0, m, ho, hc, hk => by
      have mp := m p List.mem_cons_self
      simp only [Part.calls, List.append_subset] at mp
      simp only [chain, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_true,
        Bool.false_eq_true, or_false] at hc
      obtain ⟨⟨ca, c2⟩, c3⟩ := hc
      obtain ⟨-, k2, -, k4⟩ := hk p List.mem_cons_self
      have F := slots_fact g nc I p.slots p.pin none
        (fun s hs _ ha => mp.1.1 (List.mem_flatMap.2 ⟨s, hs, ha⟩)) (fun x e => by
        rw [ca] at e
        rcases c2 with c | c
        · rw [c] at e; cases e
        · rw [c]; exact ho x e) (by simp) k2
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact F
      · refine parts_fact g nc I r p.pout p.h (fun p hp => m p (List.mem_cons_of_mem _ hp)) (fun x e => ?_) c3
          (fun p hp => hk p (List.mem_cons_of_mem _ hp)) q hq
        rcases k4 with k | k
        · rw [k] at e; cases e
        · exact ckOf_fact F (fun s hs => List.mem_of_getLast? hs) mp.2 (k ▸ e)

theorem mem_spends {h} {s : Slot Note Node Pay Key} {n e} (hm : (n, e) ∈ spends P h s) :
    ∃ w, s = .spend w ∧ n = w.n ∧ e = P.ep h := by
  cases s <;> simp [spends] at hm
  exact ⟨_, rfl, hm.1, hm.2⟩

theorem fact_file1 (g : Good P) {st h s} (ha : P.lo st.t ≤ h) (F : SlotFact P st h s)
    {n c k} (G : Fact P st n c k) : Fact P (file1 P st (h, s)) n c k := by
  refine ⟨fun e he => ?_, G.fut, G.ex, G.born⟩
  rcases List.mem_append.1 he with he | he
  · obtain ⟨w, rfl, rfl, rfl⟩ := mem_spends he
    have := Fact.born F
    have := g.ep ha
    have := G.fut
    simp only; omega
  · exact G.past e he

theorem inv_file1 (g : Good P) {st} (I : Inv P L st) {h s} (ha : P.lo st.t ≤ h)
    (F : SlotFact P st h s) (hfr : ∀ b ∈ st.win, P.conf (entry P h s) b = false) :
    Inv P L (file1 P st (h, s)) := by
  have hm := g.ep ha
  have he2 : (entry P h s).2 = P.ep h := by cases s <;> rfl
  refine ⟨?_, ?_, ?_, I.cv, ?_, I.pos, ?_⟩
  · intro n e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨w, rfl, rfl, rfl⟩ := mem_spends he
      have F' : Fact P st w.n (P.f h) h := F
      exact ⟨F'.born, F'.ex, List.mem_cons_self, h, F'.fut, rfl⟩
    · obtain ⟨a, b, hx, c⟩ := I.sp n e he
      exact ⟨a, b, List.mem_cons_of_mem _ hx, c⟩
  · intro a hm hf
    rcases List.mem_cons.1 hm with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (I.win a hm hf)
  · intro T hT
    obtain ⟨w1, w2, w3⟩ := I.tl T hT
    refine ⟨w1, w2, fun a hm' h1 h2 => ?_⟩
    rcases List.mem_cons.1 hm' with rfl | hm'
    · exfalso; simp only [he2] at h2; omega
    · exact w3 a hm' h1 h2
  · intro x t0 hx
    obtain ⟨n, c, r, e, G⟩ := I.ck x t0 hx
    exact ⟨n, c, r, e, fact_file1 g ha F G⟩
  · cases s with
    | dummy => exact I.nd
    | ckpt => exact I.nd
    | spend w =>
      simp only [file1, spends, List.singleton_append, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, I.nd⟩
      obtain ⟨⟨m, e⟩, he, e'⟩ := List.mem_map.1 hm
      simp only at e'; subst e'
      have h1 := Fact.past F e he
      have hb := Fact.born F
      obtain ⟨-, -, hah, k, hk, rfl⟩ := I.sp _ e he
      have hw := I.win _ hah (((g.f0 ha).trans (g.le h)).trans h1)
      have ca := hfr _ hw
      simp only [entry] at ca
      rw [g.conf _ h k (by omega) h1] at ca
      cases ca

theorem inv_file (g : Good P) : ∀ (l) {st st'}, Inv P L st →
    (∀ x ∈ l, P.lo st.t ≤ x.1 ∧ SlotFact P st x.1 x.2) → file P st l = some st' →
    Inv P L st' ∧ st'.t = st.t ∧ ∀ n c k, Fact P st n c k → Fact P st' n c k
  | [], _, _, I, _, h => by
      simp only [file, Option.some.injEq] at h; subst h; exact ⟨I, rfl, fun _ _ _ => id⟩
  | (h, s) :: r, st, st', I, hl, hf => by
      simp only [file] at hf; split_ifs at hf with hc
      obtain ⟨a, F⟩ := hl _ List.mem_cons_self
      obtain ⟨J, e, K⟩ := inv_file g r (inv_file1 g I a F hc) (fun x hx => by
        obtain ⟨b, G⟩ := hl x (List.mem_cons_of_mem _ hx)
        refine ⟨b, ?_⟩
        obtain ⟨h', s'⟩ := x
        cases s' with
        | dummy => trivial
        | ckpt => exact fact_file1 g a F G
        | spend => exact fact_file1 g a F G) hf
      exact ⟨J, e, fun n c k G => K n c k (fact_file1 g a F G)⟩

theorem inv_append {st} (I : Inv P L st) {os : List (Out Note CK)}
    (h1 : ∀ n, .note n ∈ os → P.birth n ≤ P.ep st.t)
    (h2 : ∀ x r, .ck x r ∈ os → CkFact P L st x st.t) : Inv P L (append st os) := by
  have up : ∀ x k, CkFact P L st x k → CkFact P L (append st os) x k := by
    rintro x k ⟨n, c, r, e, a, b, ⟨t0, d⟩, f⟩
    exact ⟨n, c, r, e, a, b, ⟨t0, List.mem_append_right _ d⟩, f⟩
  refine ⟨?_, I.win, I.tl, I.cv, ?_, ?_, I.nd⟩
  · intro m e he
    obtain ⟨a, ⟨t0, b⟩, c⟩ := I.sp m e he
    exact ⟨a, ⟨t0, List.mem_append_right _ b⟩, c⟩
  · intro x t0 hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
      cases e
      obtain ⟨o, ho, e⟩ := List.mem_filterMap.1 hy
      cases o <;> simp only [ckvOf] at e <;> cases e
      exact up _ _ (h2 _ _ ho)
    · exact up _ _ (I.ck x t0 hx)
  · intro n t0 hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
      cases e
      obtain ⟨o, ho, e⟩ := List.mem_filterMap.1 hy
      cases o <;> simp only [noteOf] at e <;> cases e
      exact h1 _ ho
    · exact I.pos n t0 hx

theorem inv_step (g : Good P) (nc : ¬ Collide P L) {st st'} (I : Inv P L st) {ev} (m : ckCalls ev ⊆ L)
    (hs : step P st ev = some st') : Inv P L st' := by
  cases ev with
  | tick =>
    simp only [step, Option.some.injEq] at hs; subst hs
    have h0 : P.lo st.t ≤ P.lo (st.t + 1) := g.lo (by omega)
    have h1 := g.ep h0
    have h2 := g.f0 h0
    refine ⟨?_, ?_, ?_, I.cv, ?_, I.pos, I.nd⟩
    · intro n e he
      obtain ⟨a, b, c, k, d, d'⟩ := I.sp n e he
      exact ⟨a, b, c, k, d.imp id (fun x => x.trans h1), d'⟩
    · intro a ha hl
      exact List.mem_filter.2 ⟨I.win a ha (h2.trans hl), by simpa using hl⟩
    · intro T hT
      obtain ⟨w1, w2, w3⟩ := I.tl T hT
      exact ⟨w1, w2.trans h1, w3⟩
    · intro x t0 hm
      obtain ⟨n, c, r, e, a, b, d, f⟩ := I.ck x t0 hm
      exact ⟨n, c, r, e, a, b.imp id (fun x => x.trans h1), d, f⟩
  | admit T =>
    simp only [step] at hs; split_ifs at hs with hc
    simp only [Option.some.injEq] at hs; subst hs
    refine ⟨I.sp, I.win, ?_, ?_, ?_, I.pos, I.nd⟩
    · intro T' hT
      rcases List.mem_cons.1 hT with rfl | hT
      · exact hc
      · exact I.tl T' hT
    · exact fun C hC S hS => (I.cv C hC S hS).imp (List.mem_cons_of_mem _) id
    · intro x t0 hm
      obtain ⟨n, c, r, e, a, b, d, f⟩ := I.ck x t0 hm
      exact ⟨n, c, r, e, a, b, d, f⟩
  | cover C =>
    simp only [step] at hs; split_ifs at hs with hc
    simp only [Option.some.injEq] at hs; subst hs
    refine ⟨I.sp, I.win, I.tl, ?_, ?_, I.pos, I.nd⟩
    · intro D hD
      rcases List.mem_cons.1 hD with rfl | hD
      · exact hc
      · exact I.cv D hD
    · intro x t0 hm
      obtain ⟨n, c, r, e, a, b, d, f⟩ := I.ck x t0 hm
      exact ⟨n, c, r, e, a, b, d, f⟩
  | mint n =>
    simp only [step] at hs; split_ifs at hs with hc
    simp only [Option.some.injEq] at hs; subst hs
    refine inv_append I (fun m hm => ?_) (by simp)
    cases List.mem_singleton.1 hm; exact hc.le
  | tx ps =>
    simp only [step] at hs; split_ifs at hs with hc
    obtain ⟨s1, hf, rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨hc1, hk⟩ := hc
    rw [g.rule] at hc1
    have mp : ∀ p ∈ ps, Part.calls p ⊆ L := fun p hp _ ha => m (List.mem_flatMap.2 ⟨p, hp, ha⟩)
    have F := parts_fact g nc I ps none 0 mp (by simp) hc1 hk
    obtain ⟨J, et, K⟩ := inv_file g _ I (fun x hx => by
      obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      exact ⟨(hk p hp).1.1, F p hp s hs⟩) hf
    have O : ∀ o ∈ ps.flatMap (·.outs), ∃ p ∈ ps, ∃ j, outOK P st.t p.slots j o ∧ outCalls p.slots (o, j) ⊆ L := by
      intro o ho
      obtain ⟨p, hp, ho⟩ := List.mem_flatMap.1 ho
      obtain ⟨j, hj⟩ := List.getElem?_of_mem ho
      have z : (o, j) ∈ p.outs.zipIdx := List.mem_zipIdx_iff_getElem?.2 hj
      exact ⟨p, hp, j, (hk p hp).2.2.1 (o, j) z, fun _ ha => mp p hp
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, z, ha⟩)))⟩
    refine inv_append J (fun n hn => ?_) (fun x r hx => ?_)
    · obtain ⟨p, -, j, o, -⟩ := O _ hn
      rw [et]; exact Eq.le o
    · obtain ⟨p, hp, j, o, mo⟩ := O _ hx
      obtain ⟨n, c, r', e, G⟩ := ckOf_fact (F p hp) (fun s hs => List.mem_of_getElem? hs) mo o.2
      exact ⟨n, c, r', e, (K _ _ _ G).mono g (by have := (hk p hp).1.2; omega)⟩

theorem inv_init : Inv P L (init : State Note Node Pay Key CK) := by
  constructor <;> simp [init]

theorem inv_run (g : Good P) (nc : ¬ Collide P L) :
    ∀ (evs) {st st'}, evs.flatMap ckCalls ⊆ L → Inv P L st → run P st evs = some st' → Inv P L st'
  | [], _, _, _, I, h => by simp only [run, Option.some.injEq] at h; exact h ▸ I
  | ev :: r, st, _, m, I, h => by
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨s, h1, h2⟩ := h
      simp only [List.flatMap_cons, List.append_subset] at m
      exact inv_run g nc r m.2 (inv_step g nc I m.1 h1) h2

/-- Notes named by the spend slots of an event list, read off the events. -/
def spendSlots : Event Note Node Pay Key CK → List Note
  | .tx ps => (ps.flatMap fun p => p.slots.map (p.h, ·)).filterMap fun x =>
      match x.2 with | .spend w => some w.n | _ => none
  | _ => []

theorem file_spent : ∀ (l) {st st' : State Note Node Pay Key CK}, file P st l = some st' →
    st'.spent.map Prod.fst = (l.filterMap fun x =>
      match x.2 with | .spend w => some w.n | _ => none).reverse ++ st.spent.map Prod.fst
  | [], _, _, h => by simp only [file, Option.some.injEq] at h; simp [h]
  | (h, s) :: r, st, st', hf => by
      simp only [file] at hf; split_ifs at hf
      rw [file_spent r hf]
      cases s <;> simp [file1, spends]

theorem run_spent : ∀ (evs) {st st' : State Note Node Pay Key CK}, run P st evs = some st' →
    st'.spent.map Prod.fst = (evs.flatMap spendSlots).reverse ++ st.spent.map Prod.fst
  | [], _, _, h => by simp only [run, Option.some.injEq] at h; simp [h]
  | ev :: r, st, _, h => by
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨s, h1, h2⟩ := h
      have : s.spent.map Prod.fst = (spendSlots ev).reverse ++ st.spent.map Prod.fst := by
        cases ev <;> simp only [step] at h1
        · cases h1; rfl
        · split_ifs at h1; cases h1; rfl
        · split_ifs at h1; cases h1; rfl
        · split_ifs at h1; cases h1; rfl
        · split_ifs at h1
          obtain ⟨s1, hf, rfl⟩ := Option.map_eq_some_iff.1 h1
          exact file_spent (st' := s1) _ hf
      rw [run_spent r h2, this]; simp

/-- On an accepted chain, either two checkpoint calls of the chain collide, or no two spend slots (of any transaction and part)
name the same note, and each names a note that was created. -/
theorem no_double_spend (g : Good P) (evs) {st} (h : run P init evs = some st) :
    Collide P (evs.flatMap ckCalls) ∨
    ((evs.flatMap spendSlots).Nodup ∧ ∀ n ∈ evs.flatMap spendSlots, n ∈ st.outs.map Prod.fst) := by
  refine or_iff_not_imp_left.2 fun nc => ?_
  have I := inv_run g nc evs (List.Subset.refl _) inv_init h
  have e := run_spent evs h
  simp only [init, List.map_nil, List.append_nil] at e
  refine ⟨(List.reverse_perm _).nodup_iff.1 (e ▸ I.nd), fun n hn => ?_⟩
  obtain ⟨⟨m, k⟩, he, rfl⟩ := List.mem_map.1 (e ▸ List.mem_reverse.2 hn : n ∈ st.spent.map Prod.fst)
  obtain ⟨-, ⟨t0, h0⟩, -⟩ := I.sp m k he
  exact List.mem_map.2 ⟨_, h0, rfl⟩
end

/-! Era table instance. Node = era (inl j) or inner (inr v). Entry = id, labels by slot, bridge. -/
section era
variable {In Id Lab : Type} [DecidableEq Id]

structure Era (Note In Id Lab Key CK : Type) where
  lo : Nat → Nat
  ep : Nat → Nat
  f0 : Nat → Nat
  start : Nat → Nat
  era : Nat → Nat
  brs : Nat → Nat                -- first bridged epoch of era j (start (j+1) - B when the bridge is the last B epochs)
  sched : Nat → List In          -- nid_1..nid_4 of epoch e, pad words included
  slot : In → Nat
  a : In → Nat
  b : In → Nat
  adm : In → Bool                -- nodes the listing rule may use
  eraOf : In → Nat               -- era of the node, stored in its record
  birth : Note → Nat
  p : Note → Nat → Id
  r : Note → In → Lab
  kE : Id → Key
  kI : Option Lab → Id → Key
  ck : Note → Nat → Nat → CK
  byValue : Bool                 -- conflict ignores the era index

abbrev EPay (Id Lab : Type) := Id × List Lab × Option Id

def Era.offers (X : Era Note In Id Lab Key CK) (a : EPay Id Lab × Nat) : List (Nat × Id) :=
  (X.era a.2, a.1.1) :: a.1.2.2.toList.map (X.era a.2 + 1, ·)

def Era.params (X : Era Note In Id Lab Key CK) : Params Note (Nat ⊕ In) (EPay Id Lab) Key CK where
  lo := X.lo
  ep := X.ep
  f0 := X.f0
  f := fun h => max (X.f0 h) (if X.era (X.ep h) = 0 then 0 else X.brs (X.era (X.ep h) - 1))
  inI := fun v x => match v with
    | .inl j => decide (X.start j ≤ x ∧ x < X.start (j + 1))
    | .inr v => X.adm v && decide (X.a v ≤ x ∧ x < X.b v)
  birth := X.birth
  pub := fun n e => (X.p n (X.era e), (X.sched e).map (X.r n),
    if X.brs (X.era e) ≤ e then some (X.p n (X.era e + 1)) else none)
  key := fun n v => match v with
    | .inl j => X.kE (X.p n j)
    | .inr v => X.kI (some (X.r n v)) (X.p n (X.eraOf v))
  ext := fun a v => match v with
    | .inl _ => X.kE a.1.1
    | .inr v => X.kI a.1.2.1[X.slot v]? a.1.1
  conf := fun a b => (X.offers a).any fun x => (X.offers b).any fun y =>
    (X.byValue || decide (x.1 = y.1)) && decide (x.2 = y.2)
  ck := X.ck
  rule := .inOrder

structure Era.OK (X : Era Note In Id Lab Key CK) : Prop where
  lo : Monotone X.lo
  ep : Monotone X.ep
  f0 : Monotone X.f0
  era : ∀ e, X.start (X.era e) ≤ e ∧ e < X.start (X.era e + 1)
  start : Monotone X.start
  len : ∀ j, X.start j ≤ X.brs j                        -- the bridge starts no earlier than its era
  node : ∀ v x, X.adm v = true → X.a v ≤ x → x < X.b v →
    (X.sched x)[X.slot v]? = some v ∧ X.eraOf v = X.era x

theorem Era.OK.lt {X : Era Note In Id Lab Key CK} (k : X.OK) {j e} (h : X.start j ≤ e) :
    j ≤ X.era e := by
  have m := k.start
  by_contra c
  have := m (show X.era e + 1 ≤ j by omega)
  have := (k.era e).2
  omega

theorem Era.OK.adj {X : Era Note In Id Lab Key CK} (k : X.OK) {j e} (h1 : X.era e < j)
    (h2 : (if j = 0 then 0 else X.brs (j - 1)) ≤ e) :
    X.era e + 1 = j ∧ X.brs (X.era e) ≤ e := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have l := k.len i
  simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at h2
  have := k.lt (j := i) (e := e) (by omega)
  have e' : X.era e = i := by omega
  rw [e']; omega

theorem Era.good (X : Era Note In Id Lab Key CK) (k : X.OK) : Good X.params := by
  refine ⟨k.lo, k.ep, k.f0, fun h => le_max_left _ _, ?_, ?_, rfl⟩
  · rintro n e (j | v) hv
    · simp only [Era.params, decide_eq_true_eq] at hv ⊢
      have m := k.start
      have h1 := k.lt hv.1
      have : X.era e = j := by
        by_contra c
        have := m (show j + 1 ≤ X.era e by omega)
        have := (k.era e).1
        omega
      rw [this]
    · simp only [Era.params, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      obtain ⟨a, b⟩ := k.node v e hv.1 hv.2.1 hv.2.2
      simp [List.getElem?_map, a, b]
  · intro n h h1 hlt hfr
    simp only [Era.params] at hlt hfr ⊢
    have d := (le_max_right _ _).trans hlt
    have d1 := (le_max_right _ _).trans hfr
    generalize X.ep h = e at *
    generalize X.ep h1 = e1 at *
    rcases Nat.lt_trichotomy (X.era e) (X.era e1) with c | c | c
    · obtain ⟨a, b⟩ := k.adj c d
      simp [Era.offers, b, ← a]
    · simp [Era.offers, c]
    · obtain ⟨a, b⟩ := k.adj c d1
      simp [Era.offers, b, ← a]

theorem era_no_double_spend [DecidableEq Note] [DecidableEq In] [DecidableEq Key] [DecidableEq CK]
    (X : Era Note In Id Lab Key CK) (k : X.OK) (evs) {st} (h : run X.params init evs = some st) :
    Collide X.params (evs.flatMap ckCalls) ∨
    ((evs.flatMap spendSlots).Nodup ∧ ∀ n ∈ evs.flatMap spendSlots, n ∈ st.outs.map Prod.fst) :=
  no_double_spend (X.good k) evs h

end era

/-! Examples. One block per epoch, G_a = 2, f0 h = h - 3, eras [0,3), [3,5), [5,9), ..; B = 2.
Units (y, y+1) in slot 0; node (2,4) is written at epoch 2 and straddles the end of era 0. -/
abbrev N2 := Nat × Nat
def exStart (j : Nat) : Nat := if j = 0 then 0 else if j = 1 then 3 else 4 * j - 3
def exEra (e : Nat) : Nat := if e < 3 then 0 else if e < 5 then 1 else (e + 3) / 4
def ex : Era Nat N2 Nat Nat Nat (Nat × Nat × Nat) :=
  { lo := fun t => t - 2, ep := id, f0 := fun h => h - 3, start := exStart, era := exEra,
    brs := fun j => exStart (j + 1) - 2,
    sched := fun e => [(e, e + 1), if e = 2 then (2, 4) else (e, 0)],
    slot := fun v => if v.2 = v.1 + 1 then 0 else 1, a := Prod.fst, b := Prod.snd,
    adm := fun v => v.2 = v.1 + 1, eraOf := fun v => exEra v.1, birth := id,
    p := fun n j => 10 * n + j, r := fun _ v => 1 + 10 * v.1 + v.2, kE := id,
    kI := fun l i => 1000 * l.getD 0 + i, ck := fun n c r => (n % 16, c % 16, r % 16), byValue := false }

/-- The hypotheses are met by a table with unequal eras and a checkpoint hash with 4,096 values. -/
theorem ex_ok : ex.OK := by
  refine ⟨fun a b h => ?_, fun _ _ h => h, fun a b h => ?_, fun e => ?_, fun a b h => ?_,
    fun j => ?_, ?_⟩
  · simp only [ex]; omega
  · simp only [ex]; omega
  · simp only [ex, exStart, exEra]; split_ifs <;> first | omega | contradiction
  · simp only [ex, exStart]; split_ifs <;> first | omega | contradiction
  · simp only [ex, exStart]; split_ifs <;> first | omega | contradiction
  · rintro ⟨a, b⟩ x h1 h2 h3
    simp only [ex, decide_eq_true_eq] at h1 h2 h3 ⊢
    have : x = a := by omega
    subst this h1; simp

abbrev R := Rec (Nat ⊕ N2) Nat
abbrev Sl := Slot Nat (Nat ⊕ N2) (EPay Nat Nat) Nat
abbrev Ev := Event Nat (Nat ⊕ N2) (EPay Nat Nat) Nat (Nat × Nat × Nat)
def u (y : Nat) : R := ⟨.inr (y, y + 1), y, y + 1, []⟩
def nul : R := ⟨.inl 0, 2 ^ 63, 0, []⟩
def d (i : Nat) : EPay Nat Nat := (900 + i, [], none)
def tk (n : Nat) : List Ev := List.replicate n .tick
def sp (h n : Nat) (s : Src) (c : List (R × Bool)) (tc i : Nat) : Ev :=
  .tx [⟨h, none, none, 0, [.spend ⟨n, s, c, tc⟩, .dummy (d i)], []⟩]
def res (P : Params Nat (Nat ⊕ N2) (EPay Nat Nat) Nat (Nat × Nat × Nat)) (l : List Ev) :=
  (run P init l).map fun s => (s.spent, s.outs)

def pre : List Ev := [.mint 0] ++ tk 5 ++
  [.admit (u 0), .admit (u 1), .admit (u 2), .cover [u 0, nul], .cover [u 1, u 2], .tick]
def cks : List Sl := [.ckpt ⟨0, .root 0, [(u 0, true), (nul, false)], 5⟩ 1 (d 1),
  .ckpt ⟨0, .prev 1, [(u 1, true), (u 2, false)], 5⟩ 2 (d 2)]
def viaPort : Ev := .tx [⟨5, none, some (0, 2, 7), 7, cks, []⟩,
  ⟨5, some (0, 2, 7), none, 0,
    [.spend ⟨0, .port 2 7, [(u 1, false), (u 2, true)], 5⟩, .dummy (d 3)], [.note 6]⟩]
def viaTree : List Ev := [.tx [⟨5, none, none, 0, cks, [.note 6, .ck (0, 2, 7) 7]⟩], .tick,
  sp 6 0 (.tree 2 7 6) [(u 1, false), (u 2, true)] 5 4]
-- accepted: root, ck-prev, ck-port; root, ck-prev, ck-tree
example : res ex.params (pre ++ [viaPort]) = some ([(0, 5)], [(6, 6), (0, 0)]) := by decide
example : res ex.params (pre ++ viaTree) = some ([(0, 6)], [(6, 6), (0, 0)]) := by decide
instance (P : Params Nat (Nat ⊕ N2) (EPay Nat Nat) Nat (Nat × Nat × Nat)) (L) : Decidable (Collide P L) := by
  unfold Collide; infer_instance
/-- Both chains evaluate the checkpoint hash, without a collision, and spend note 0. -/
theorem ex_spends : ∀ l ∈ [pre ++ [viaPort], pre ++ viaTree], (run ex.params init l).isSome ∧
    l.flatMap ckCalls ≠ [] ∧ ¬ Collide ex.params (l.flatMap ckCalls) ∧ l.flatMap spendSlots = [0] := by decide
/-- With a collision, the checkpoint of note 0 lets note 16 be spent, which was never created. -/
theorem collision_wins : let l := pre ++ viaTree.take 2 ++ [sp 6 16 (.tree 2 7 6) [(u 1, false), (u 2, true)] 5 4]
    res ex.params l = some ([(16, 6)], [(6, 6), (0, 0)]) ∧ Collide ex.params (l.flatMap ckCalls) := by decide
-- refused: second spend; spend without tiles
example : res ex.params (pre ++ viaTree ++
    [sp 6 0 (.tree 2 7 6) [(u 1, false), (u 2, true)] 5 5]) = none := by decide
example : res ex.params (pre ++ [sp 5 0 (.root 0) [] 0 1]) = none := by decide

-- ports with unequal anchors: the spend is filed before birth, then repeated
def atk1 : List Ev := [.tick, .mint 1, .tick,
  .tx [⟨1, none, some (1, 1, 0), 0, [.dummy (d 1), .ckpt ⟨1, .root 1, [], 0⟩ 1 (d 2)], []⟩,
       ⟨0, some (1, 1, 0), none, 0, [.spend ⟨1, .port 1 0, [], 0⟩, .dummy (d 3)], []⟩],
  .tick, .tick, sp 3 1 (.root 1) [] 0 4]
example : res { ex.params with rule := .anyAnchor } atk1 = some ([(1, 3), (1, 0)], [(1, 1)]) := by
  decide
example : res ex.params atk1 = none := by decide
-- port-in on part 0: a note that was never created is spent
def atk2 : List Ev := [.tick,
  .tx [⟨0, some (0, 0, 0), none, 0, [.spend ⟨0, .port 0 0, [], 0⟩, .dummy (d 1)], []⟩]]
example : res { ex.params with rule := .freeFirst } atk2 = some ([(0, 0)], []) := by decide
example : res ex.params atk2 = none := by decide
-- ports matched without order: a part feeds itself
def atk3 : List Ev := [.tick,
  .tx [⟨0, some (0, 9, 0), some (0, 9, 0), 0,
        [.ckpt ⟨0, .port 9 0, [], 0⟩ 9 (d 1), .ckpt ⟨0, .prev 9, [], 0⟩ 9 (d 2)], []⟩,
       ⟨0, some (0, 9, 0), none, 0, [.spend ⟨0, .port 9 0, [], 0⟩, .dummy (d 3)], []⟩]]
example : res { ex.params with rule := .unordered } atk3 = some ([(0, 0)], []) := by decide
example : res ex.params atk3 = none := by decide
-- Q_1 = 2 < B = 3
def atk4 : List Ev := tk 2 ++ [.mint 2, .tick, sp 2 2 (.root 2) [] 0 1] ++ tk 3 ++
  [sp 5 2 (.root 2) [] 0 2]
example : res { ex with brs := fun j => exStart (j + 1) - 3 }.params atk4
    = some ([(2, 5), (2, 2)], [(2, 2)]) := by decide
example : res ex.params atk4 = none := by decide
-- a node that crosses the era end is admitted whole
def T24 : R := ⟨.inr (2, 4), 2, 4, [31021, 901]⟩
def atk5 : List Ev := tk 2 ++ [.mint 2] ++ tk 2 ++ [sp 3 2 (.root 2) [] 0 1] ++ tk 2 ++
  [.admit T24, .cover [T24]] ++ tk 3 ++ [sp 7 2 (.root 2) [(T24, true)] 6 2]
example : res { ex with adm := fun _ => true }.params atk5
    = some ([(2, 7), (2, 3)], [(2, 2)]) := by decide
example : res ex.params atk5 = none := by decide
-- entries of the last epochs carry no bridge while f uses start - B
def atk6 : List Ev := tk 2 ++ [.mint 2, .tick, sp 2 2 (.root 2) [] 0 1, .tick,
  sp 3 2 (.root 2) [] 0 2]
example : res { ex.params with pub := { ex with brs := fun j => exStart (j + 1) }.params.pub } atk6
    = some ([(2, 3), (2, 2)], [(2, 2)]) := by decide
example : res ex.params atk6 = none := by decide
-- G_a raised from 2 to 4 at t = 8 (two blocks per epoch): f0 stays monotone, closed epochs stay
-- closed, yet a node that pruned its window accepts a double spend
def exHalf := { ex with ep := fun h => h / 2, f0 := fun h => (h - 3) / 2 }
def lo2 (t : Nat) : Nat := if t < 8 then t - 2 else t - 4
def atk7 : List Ev := [.mint 0, .tick, sp 0 0 (.root 0) [] 0 1] ++ tk 7 ++ [sp 4 0 (.root 0) [] 0 2]
example : res { exHalf with lo := lo2 }.params atk7 = some ([(0, 2), (0, 0)], [(0, 0)]) := by decide
example : Monotone fun t => lo2 t / 2 := fun a b h => by
  simp only [lo2]; split_ifs <;> first | omega | contradiction
example : res exHalf.params atk7 = none := by decide
-- a tile fixed before its epoch closed (early certificate, or one kept from another branch)
example : (run ex.params { (init : State _ _ _ _ _) with tiles := [u 0] }
    ([.mint 0, .tick, sp 0 0 (.root 0) [] 0 1, .tick, .tick, .cover [u 0], .tick,
      sp 3 0 (.root 0) [(u 0, true)] 3 2] : List Ev)).map (·.spent) = some [(0, 3), (0, 0)] := by
  decide
example : res ex.params [.tick, .tick, .admit (u 0)] = none := by decide

#print axioms no_double_spend
#print axioms ex_spends
#print axioms collision_wins
#print axioms era_no_double_spend
#print axioms ex_ok
end NoDoubleSpend
