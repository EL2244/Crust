import Proof.Arm.MemFrame
import Proof.Arm.Step
import Proof.Common.EventLists
import Proof.Common.LoadStore

/-!
# A symbolic run that the kernel evaluates

`block` runs a range of the words of a program on terms over the state at its start: each register
holds a term, and the stores and the accesses are lists. `surely_block` is that the model takes
a state to one that has the values of those terms (`Holds`), where the regions that the range loads
and stores are apart (`Laid`). A proof evaluates `block` and a check of its last state by
`decide +kernel`.
-/

namespace FrodoAsm.Arm.Term

open trace_event

/-! ## Terms -/

/-- A term over the state at the start of a run. -/
inductive T where
  | x (r : Nat)
  | q (r : Nat)
  | c (n : Nat)
  | ld (wide : Bool) (region off : Nat)
  | addc (a : T) (n : Nat)
  | opx (f : FX) (k : Nat) (a b : T)
  | opq (f : FQ) (k : Nat) (a b c : T)

/-- The state at the start of a run, and the addresses of the regions. -/
structure Env where
  regs : BitVec 5 → BitVec 64
  simd : BitVec 5 → BitVec 128
  mem : Memory
  addrs : List (BitVec 64)

/-- The address at offset off of a region. -/
def place (addrs : List (BitVec 64)) (i off : Nat) : BitVec 64 :=
  addrs.getD i 0#64 + BitVec.ofNat 64 off

/-- What a load of 8 or of 16 bytes reads. -/
def loaded (m : Memory) (a : BitVec 64) : Bool → V
  | false => ⟨load64 a m, 0#128⟩
  | true => ⟨0#64, load128 a m⟩

/-- The value of a term. -/
def T.eval (e : Env) : T → V
  | .x r => ⟨e.regs (BitVec.ofNat 5 r), 0#128⟩
  | .q r => ⟨0#64, e.simd (BitVec.ofNat 5 r)⟩
  | .c n => ⟨BitVec.ofNat 64 n, 0#128⟩
  | .ld wide i off => loaded e.mem (place e.addrs i off) wide
  | .addc a n => ⟨(a.eval e).x + BitVec.ofNat 64 n, 0#128⟩
  | .opx f k a b => ⟨f.eval k (a.eval e) (b.eval e), 0#128⟩
  | .opq f k a b c' => ⟨0#64, f.eval k (a.eval e) (b.eval e) (c'.eval e)⟩

/-- Two terms are the same. -/
def T.beq : T → T → Bool
  | .x r, t => match t with | .x r' => Nat.beq r r' | _ => false
  | .q r, t => match t with | .q r' => Nat.beq r r' | _ => false
  | .c n, t => match t with | .c n' => Nat.beq n n' | _ => false
  | .ld w i o, t =>
    match t with | .ld w' i' o' => w == w' && Nat.beq i i' && Nat.beq o o' | _ => false
  | .addc a n, t => match t with | .addc a' n' => Nat.beq n n' && a.beq a' | _ => false
  | .opx f k a b, t =>
    match t with
    | .opx f' k' a' b' => decide (f = f') && Nat.beq k k' && a.beq a' && b.beq b'
    | _ => false
  | .opq f k a b c1, t =>
    match t with
    | .opq f' k' a' b' c' => decide (f = f') && Nat.beq k k' && a.beq a' && b.beq b' && c1.beq c'
    | _ => false

theorem T.eq_of_beq {a b : T} (h : a.beq b = true) : a = b := by
  induction a generalizing b <;> cases b <;> simp_all [T.beq] <;> grind

/-- A term as a term and a number that is added to it. -/
def T.split : T → T × Nat
  | .addc a n => (a, n)
  | t => (t, 0)

theorem T.eval_split (e : Env) (t : T) :
    (t.eval e).x = (t.split.1.eval e).x + BitVec.ofNat 64 t.split.2 := by
  cases t <;> simp [T.split, T.eval]

/-- The sum of a term and a number. -/
def T.plus (t : T) (n : Nat) : T :=
  match t with
  | .c m => .c ((m + n) % W)
  | .addc a m => .addc a ((m + n) % W)
  | t => match n with | 0 => t | n + 1 => .addc t (n + 1)

private theorem ofNat_mod_W (n : Nat) : BitVec.ofNat 64 (n % W) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [W]

theorem T.eval_plus (e : Env) (t : T) (n : Nat) {v : BitVec 64} (h : t.eval e = ⟨v, 0#128⟩) :
    (t.plus n).eval e = ⟨v + BitVec.ofNat 64 n, 0#128⟩ := by
  have other : (match n with | 0 => t | n + 1 => T.addc t (n + 1)).eval e =
      ⟨v + BitVec.ofNat 64 n, 0#128⟩ := by
    cases n with
    | zero => simp [h]
    | succ n => simp only [T.eval, h]
  cases t with
  | c m =>
    simp only [T.eval, V.mk.injEq, and_true] at h
    simp only [T.plus, T.eval, ofNat_mod_W, BitVec.ofNat_add, h]
  | addc a m =>
    simp only [T.eval, V.mk.injEq, and_true] at h
    simp only [T.plus, T.eval, ofNat_mod_W, BitVec.ofNat_add, ← h, BitVec.add_assoc]
  | _ => exact other

/-- The decoder of the model gives each word that `dec` reads the steps of its parts. -/
def Sound (dec : BitVec 32 → Option Ins) : Prop :=
  ∀ w i, dec w = some i → decode w = some i.rel

/-! ## The symbolic state -/

/-- A region of memory: len bytes from lo bytes after the value of base. -/
structure Region where
  base : T
  lo : Nat
  len : Nat
  w : Bool

/-- An access: len bytes at an offset of a region. -/
structure Acc where
  store : Bool
  region : Nat
  off : Nat
  len : Nat

/-- A store of a term. -/
structure Store where
  wide : Bool
  region : Nat
  off : Nat
  val : T

def width : Bool → Nat
  | false => 8
  | true => 16

/-- The symbolic state. -/
structure Sym where
  x : Nat → T
  q : Nat → T
  zf : Option (T × T)
  stores : List Store
  accs : List Acc

/-- The state at the start. -/
def Sym.init : Sym := ⟨.x, .q, none, [], []⟩

def set (f : Nat → T) (d : Nat) (t : T) : Nat → T := fun j => cond (Nat.beq j d) t (f j)

/-- The first region from index i that has an access, and the offset in it. -/
def find (store : Bool) (b : T) (c len : Nat) : List Region → Nat → Option (Nat × Nat)
  | [], _ => none
  | r :: rs, i =>
    cond (b.beq r.base && (r.w || !store) && Nat.ble ((c + (W - r.lo % W)) % W + len) r.len)
      (some (i, (c + (W - r.lo % W)) % W)) (find store b c len rs (i + 1))

def Sym.find (σ : Sym) (L : List Region) (store : Bool) (rn : BitVec 5) (off len : Nat) :
    Option (Nat × Nat) :=
  Term.find store (σ.x rn.toNat).split.1 ((σ.x rn.toNat).split.2 + off) len L 0

/-- The term that a load reads, under the stores. -/
def look (wide : Bool) (i off : Nat) : List Store → Option T
  | [] => some (.ld wide i off)
  | s :: ss =>
    cond (Nat.beq i s.region)
      (cond (Nat.beq off s.off && wide == s.wide) (some s.val)
        (cond ((Nat.ble (off + width wide) s.off && Nat.ble (s.off + width s.wide) W) ||
            (Nat.ble (s.off + width s.wide) off && Nat.ble (off + width wide) W))
          (look wide i off ss) none))
      (look wide i off ss)

def Sym.src (σ : Sym) : Src → T
  | .c n => .c n
  | .x r => σ.x r.toNat
  | .q r => σ.q r.toNat

def Sym.load (σ : Sym) (L : List Region) (wide : Bool) (rn : BitVec 5) (off : Nat) : Option T :=
  (σ.find L false rn off (width wide)).bind fun p => look wide p.1 p.2 σ.stores

def Sym.store (σ : Sym) (L : List Region) (wide : Bool) (rn : BitVec 5) (off : Nat) (t : T) :
    Option Sym :=
  (σ.find L true rn off (width wide)).map fun p =>
    { σ with stores := ⟨wide, p.1, p.2, t⟩ :: σ.stores }

def Sym.putx (σ : Sym) (d : BitVec 5) (t : T) : Sym := { σ with x := set σ.x d.toNat t }
def Sym.putq (σ : Sym) (d : BitVec 5) (t : T) : Sym := { σ with q := set σ.q d.toNat t }

/-- The symbolic state after a part of an instruction. -/
def Sym.step (L : List Region) (σ : Sym) : Micro → Option Sym
  | .setx d f k a b => some (σ.putx d (.opx f k (σ.src a) (σ.src b)))
  | .setq d f k a b c => some (σ.putq d (.opq f k (σ.src a) (σ.src b) (σ.src c)))
  | .setc d n => some (σ.putx d (.c n))
  | .addc d a n => some (σ.putx d ((σ.x a.toNat).plus n))
  | .cmp a b => some { σ with zf := some (σ.src a, σ.src b) }
  | .ev st rn off len =>
    (σ.find L st rn off len).map fun p => { σ with accs := ⟨st, p.1, p.2, len⟩ :: σ.accs }
  | .ldx d rn off => (σ.load L false rn off).map (σ.putx d)
  | .ldq d rn off => (σ.load L true rn off).map (σ.putq d)
  | .ldd d rn off => (σ.load L false rn off).map fun t => σ.putq d (.opq .zx 0 t (.c 0) (.c 0))
  | .stx a rn off => σ.store L false rn off (σ.x a.toNat)
  | .stq a rn off => σ.store L true rn off (σ.q a.toNat)
  | .std a rn off => σ.store L false rn off (.opx .half 0 (σ.q a.toNat) (.c 0))

def Sym.steps (L : List Region) : List Micro → Sym → Option Sym
  | [], σ => some σ
  | m :: ms, σ => match σ.step L m with | some σ' => Sym.steps L ms σ' | none => none

/-- The stack pointer is that of the start plus a multiple of sixteen. -/
def Sym.spOk (σ : Sym) : Bool :=
  (σ.x 31).split.1.beq (.x 31) && Nat.beq ((σ.x 31).split.2 % 16) 0

/-- The symbolic run of a list of words. -/
def Sym.run (dec : BitVec 32 → Option Ins) (L : List Region) : List (BitVec 32) → Sym → Option Sym
  | [], σ => some σ
  | w :: ws, σ =>
    match dec w with
    | some i =>
      cond (!i.sp || σ.spOk)
        (match σ.steps L i.parts with | some σ' => Sym.run dec L ws σ' | none => none) none
    | none => none

/-! ## What a symbolic state says of a state -/

/-- The memory under the stores. -/
def stored (e : Env) : List Store → Memory
  | [] => e.mem
  | s :: ss =>
    match s.wide with
    | false => store64 (place e.addrs s.region s.off) (s.val.eval e).x (stored e ss)
    | true => store128 (place e.addrs s.region s.off) (s.val.eval e).q (stored e ss)

/-- The events of the accesses. -/
def events_of (addrs : List (BitVec 64)) (accs : List Acc) : List trace_event :=
  accs.map fun a => access a.store (place addrs a.region a.off) a.len

/-- An access is inside its region, which is one that is written if the access is a store. -/
def inside (L : List Region) (store : Bool) (i off len : Nat) : Prop :=
  ∃ r, L[i]? = some r ∧ (store = true → r.w = true) ∧ off + len ≤ r.len

/-- The regions at their addresses. -/
def regions (addrs : List (BitVec 64)) (L : List Region) : List (BitVec 64 × Nat) :=
  (addrs.zip L).map fun p => (p.1, p.2.len)

/-- The regions that are written, at their addresses. -/
def written (addrs : List (BitVec 64)) (L : List Region) : List (BitVec 64 × Nat) :=
  ((addrs.zip L).filter fun p => p.2.w).map fun p => (p.1, p.2.len)

/-- What a run assumes of the addresses. -/
structure Laid (e : Env) (L : List Region) (pc : BitVec 64) (n : Nat) : Prop where
  len : e.addrs.length = L.length
  base : ∀ p, p ∈ e.addrs.zip L → p.1 = (p.2.base.eval e).x + BitVec.ofNat 64 p.2.lo
  apart : (e.addrs.zip L).Pairwise fun p r =>
    (p.2.w || r.2.w) = true → no_overlap (p.1, p.2.len) (r.1, r.2.len)
  code : ∀ r, r ∈ written e.addrs L → no_overlap (pc, n) r
  stack : aligned 16 (e.regs 31#5)

/-- The state has the values of the terms. -/
structure Holds (e : Env) (L : List Region) (ev : List trace_event) (σ : Sym) (s : ArmState) :
    Prop where
  x : ∀ i : BitVec 5, (σ.x i.toNat).eval e = ⟨s.registers i, 0#128⟩
  q : ∀ i : BitVec 5, (σ.q i.toNat).eval e = ⟨0#64, s.vregs i⟩
  zf : ∀ a b, σ.zf = some (a, b) → s.z = decide ((a.eval e).x = (b.eval e).x)
  mem : s.memory = stored e σ.stores
  events : s.events = events_of e.addrs σ.accs ++ ev
  stores : ∀ t, t ∈ σ.stores → inside L true t.region t.off (width t.wide) ∧
    (t.wide = false → (t.val.eval e).q = 0#128) ∧ (t.wide = true → (t.val.eval e).x = 0#64)
  accs : ∀ a, a ∈ σ.accs → inside L a.store a.region a.off a.len

variable {e : Env} {L : List Region} {pc : BitVec 64} {n : Nat} {ev : List trace_event}

private theorem mem_zip (hlen : e.addrs.length = L.length) {i : Nat} {r : Region}
    (h : L[i]? = some r) : (e.addrs.zip L)[i]? = some (e.addrs.getD i 0#64, r) := by
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.getElem?_zip_eq_some]
  refine ⟨?_, h⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hi)]

private theorem find_spec {store : Bool} {b : T} {c len : Nat} {rs : List Region} {i0 i o : Nat}
    (h : find store b c len rs i0 = some (i, o)) :
    ∃ r, i0 ≤ i ∧ rs[i - i0]? = some r ∧ b = r.base ∧ (store = true → r.w = true) ∧
      o + len ≤ r.len ∧ o = (c + (W - r.lo % W)) % W := by
  induction rs generalizing i0 with
  | nil => cases h
  | cons r rs ih =>
    unfold find at h
    rw [cond_eq_ite] at h
    split at h
    next hc =>
      simp only [Bool.and_eq_true, Nat.ble_eq] at hc
      cases h
      refine ⟨r, Nat.le_refl _, by simp, T.eq_of_beq hc.1.1, fun hs => ?_, hc.2, rfl⟩
      simpa [hs] using hc.1.2
    next =>
      obtain ⟨r', h1, h2, h3⟩ := ih h
      refine ⟨r', by omega, ?_, h3⟩
      rw [show i - i0 = i - (i0 + 1) + 1 by omega]
      exact h2

private theorem find_sound (hl : Laid e L pc n) {σ : Sym} {s : ArmState} (h : Holds e L ev σ s)
    {store : Bool} {rn : BitVec 5} {off len : Nat} {p : Nat × Nat}
    (hf : σ.find L store rn off len = some p) :
    s.registers rn + BitVec.ofNat 64 off = place e.addrs p.1 p.2 ∧
      inside L store p.1 p.2 len := by
  obtain ⟨i, o⟩ := p
  obtain ⟨r, -, hr, hb, hw, hle, ho⟩ := find_spec hf
  refine ⟨?_, r, hr, hw, hle⟩
  have hbase := hl.base _ (List.mem_of_getElem? (mem_zip hl.len hr))
  have hx := T.eval_split e (σ.x rn.toNat)
  rw [h.x rn, hb] at hx
  simp only [Nat.sub_zero] at hbase hx
  rw [place, hbase, hx, ho]
  generalize (r.base.eval e).x = B
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, W]
  omega

private theorem apart_of (hl : Laid e L pc n) {i j oi oj li lj : Nat} (hne : i ≠ j)
    (hi : inside L false i oi li) (hj : inside L true j oj lj) :
    no_overlap (place e.addrs i oi, li) (place e.addrs j oj, lj) := by
  obtain ⟨ri, hri, -, hli⟩ := hi
  obtain ⟨rj, hrj, hw, hlj⟩ := hj
  obtain ⟨bi, ei⟩ := List.getElem?_eq_some_iff.1 (mem_zip hl.len hri)
  obtain ⟨bj, ej⟩ := List.getElem?_eq_some_iff.1 (mem_zip hl.len hrj)
  have hp := List.pairwise_iff_getElem.1 hl.apart
  refine no_overlap_of_regions ?_ rfl rfl hli hlj
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hp i j bi bj h
    rw [ei, ej] at this
    exact this (by simp [hw rfl])
  · have := hp j i bj bi h
    rw [ei, ej] at this
    exact no_overlap_symm (this (by simp [hw rfl]))

private theorem loaded_stored {wide : Bool} {a : BitVec 64} {t : Store} {ss : List Store}
    (h : no_overlap (a, width wide) (place e.addrs t.region t.off, width t.wide)) :
    loaded (stored e (t :: ss)) a wide = loaded (stored e ss) a wide := by
  obtain ⟨tw, ti, to, tv⟩ := t
  cases wide <;> cases tw <;> simp only [loaded, stored, V.mk.injEq, and_true, true_and] <;>
    exact load_word_of_no_overlap _ _ _ _ _ _ h

private theorem look_sound (hl : Laid e L pc n) {wide : Bool} {i off : Nat} {ss : List Store}
    (hss : ∀ t, t ∈ ss → inside L true t.region t.off (width t.wide) ∧
      (t.wide = false → (t.val.eval e).q = 0#128) ∧ (t.wide = true → (t.val.eval e).x = 0#64))
    (hin : inside L false i off (width wide)) {t : T} (h : look wide i off ss = some t) :
    t.eval e = loaded (stored e ss) (place e.addrs i off) wide := by
  induction ss with
  | nil => cases h; rfl
  | cons s ss ih =>
    have ih := ih fun t ht => hss t (List.mem_cons_of_mem _ ht)
    have hs := hss s List.mem_cons_self
    unfold look at h
    simp only [cond_eq_ite] at h
    split at h
    next hi =>
      have hi := Nat.eq_of_beq_eq_true hi
      split at h
      next hsame =>
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hsame
        cases h
        obtain ⟨sw, si, so, sv⟩ := s
        obtain ⟨rfl, rfl⟩ := hsame
        subst hi
        cases wide
        · simp only [loaded, stored, load_store64, ← hs.2.1 rfl]
        · simp only [loaded, stored, load_store128, ← hs.2.2 rfl]
      next =>
        split at h
        next hd =>
          rw [loaded_stored (e := e) (a := place e.addrs i off)
            (no_overlap_of_offsets (a := e.addrs.getD i 0#64) rfl (by rw [hi]; rfl) hd), ih h]
        next => cases h
    next hi =>
      rw [loaded_stored (apart_of hl (fun h => hi (by simp [h])) hin hs.1), ih h]

private theorem src_sound {σ : Sym} {s : ArmState} (h : Holds e L ev σ s) (a : Src) :
    (σ.src a).eval e = a.read s := by
  cases a with
  | c n => rfl
  | x r => exact h.x r
  | q r => exact h.q r

private theorem set_apply (f : Nat → T) (d i : BitVec 5) (t : T) :
    set f d.toNat t i.toNat = if i = d then t else f i.toNat := by
  simp only [set, cond_eq_ite, Nat.beq_eq, BitVec.toNat_inj]

private theorem holds_putx {σ : Sym} {s : ArmState} (h : Holds e L ev σ s) (d : BitVec 5) {t : T}
    {v : BitVec 64} (ht : t.eval e = ⟨v, 0#128⟩) : Holds e L ev (σ.putx d t) (putx s d v) := by
  refine ⟨fun i => ?_, h.q, h.zf, h.mem, h.events, h.stores, h.accs⟩
  simp only [Sym.putx, putx, set_apply, upd]
  split
  · exact ht
  · exact h.x i

private theorem holds_putq {σ : Sym} {s : ArmState} (h : Holds e L ev σ s) (d : BitVec 5) {t : T}
    {v : BitVec 128} (ht : t.eval e = ⟨0#64, v⟩) : Holds e L ev (σ.putq d t) (putq s d v) := by
  refine ⟨h.x, fun i => ?_, h.zf, h.mem, h.events, h.stores, h.accs⟩
  simp only [Sym.putq, putq, set_apply, upd]
  split
  · exact ht
  · exact h.q i

private theorem load_sound (hl : Laid e L pc n) {σ : Sym} {s : ArmState} (h : Holds e L ev σ s)
    {wide : Bool} {rn : BitVec 5} {off : Nat} {t : T} (ht : σ.load L wide rn off = some t) :
    t.eval e = loaded s.memory (s.registers rn + BitVec.ofNat 64 off) wide := by
  obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.1 ht
  obtain ⟨ha, hin⟩ := find_sound hl h hp
  rw [ha, h.mem]
  exact look_sound hl h.stores hin ht

private theorem step_sound (hl : Laid e L pc n) {σ σ' : Sym} {s : ArmState}
    (h : Holds e L ev σ s) {m : Micro} (hm : σ.step L m = some σ') :
    Holds e L ev σ' (m.step s) := by
  have store {wide : Bool} {rn : BitVec 5} {off : Nat} {t : T} {m' : Memory}
      (hm : σ.store L wide rn off t = some σ')
      (h1 : wide = false → (t.eval e).q = 0#128) (h2 : wide = true → (t.eval e).x = 0#64)
      (hm' : ∀ i o, s.registers rn + BitVec.ofNat 64 off = place e.addrs i o →
        m' = stored e (⟨wide, i, o, t⟩ :: σ.stores)) :
      Holds e L ev σ' (putm s m') := by
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hm
    obtain ⟨ha, hin⟩ := find_sound hl h hp
    refine ⟨h.x, h.q, h.zf, hm' _ _ ha, h.events, fun t ht => ?_, h.accs⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨hin, h1, h2⟩
    · exact h.stores t ht
  cases m with
  | setx d f k a b =>
    cases hm
    exact holds_putx h d (by simp only [T.eval, src_sound h])
  | setq d f k a b c =>
    cases hm
    exact holds_putq h d (by simp only [T.eval, src_sound h])
  | setc d n => cases hm; exact holds_putx h d rfl
  | addc d a n => cases hm; exact holds_putx h d (T.eval_plus e _ n (h.x a))
  | cmp a b =>
    cases hm
    refine ⟨h.x, h.q, fun a' b' hz => ?_, h.mem, h.events, h.stores, h.accs⟩
    cases hz
    rw [src_sound h, src_sound h]
    rfl
  | ev st rn off len =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hm
    obtain ⟨ha, hin⟩ := find_sound hl h hp
    refine ⟨h.x, h.q, h.zf, h.mem, ?_, h.stores, fun t ht => ?_⟩
    · simp only [Micro.step, ha, h.events, events_of, List.map_cons, List.cons_append]
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact hin
      · exact h.accs t ht
  | ldx d rn off =>
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hm
    exact holds_putx h d (load_sound hl h ht)
  | ldq d rn off =>
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hm
    exact holds_putq h d (load_sound hl h ht)
  | ldd d rn off =>
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hm
    exact holds_putq h d (by simp only [T.eval, load_sound hl h ht, FQ.eval, loaded])
  | stx a rn off =>
    exact store hm (fun _ => by rw [h.x]) nofun fun i o ha => by
      simp only [stored, ha, h.mem, h.x]
  | stq a rn off =>
    exact store hm nofun (fun _ => by rw [h.q]) fun i o ha => by
      simp only [stored, ha, h.mem, h.q]
  | std a rn off =>
    exact store hm (fun _ => rfl) nofun fun i o ha => by
      simp only [stored, ha, h.mem, h.q, T.eval, FX.eval]

private theorem steps_sound (hl : Laid e L pc n) {ms : List Micro} {σ σ' : Sym} {s : ArmState}
    (h : Holds e L ev σ s) (hm : σ.steps L ms = some σ') :
    Holds e L ev σ' (ms.foldl Micro.step s) ∧ (ms.foldl Micro.step s).PC = s.PC := by
  induction ms generalizing σ s with
  | nil => cases hm; exact ⟨h, rfl⟩
  | cons m ms ih =>
    unfold Sym.steps at hm
    split at hm
    next σ1 h1 =>
      obtain ⟨h2, h3⟩ := ih (step_sound hl h h1) hm
      refine ⟨h2, h3.trans ?_⟩
      cases m <;> rfl
    next => cases hm

private theorem mem_written (hlen : e.addrs.length = L.length) {i : Nat} {r : Region}
    (h : L[i]? = some r) (hw : r.w = true) : (e.addrs.getD i 0#64, r.len) ∈ written e.addrs L :=
  List.mem_map.2 ⟨_, List.mem_filter.2 ⟨List.mem_of_getElem? (mem_zip hlen h), hw⟩, rfl⟩

/-- The memory differs from that of the start only in the regions that are written. -/
theorem Holds.outside (hl : Laid e L pc n) {σ : Sym} {s : ArmState} (h : Holds e L ev σ s) :
    agrees_outside (written e.addrs L) e.mem s.memory := by
  rw [h.mem]
  have hss := fun t ht => (h.stores t ht).1
  generalize σ.stores = ss at hss
  induction ss with
  | nil => exact agrees_outside_refl _ _
  | cons t ss ih =>
    have ih := ih fun t ht => hss t (List.mem_cons_of_mem _ ht)
    obtain ⟨r, hr, hw, hle⟩ := hss t List.mem_cons_self
    have hmem := mem_written hl.len hr (hw rfl)
    obtain ⟨tw, ti, to, tv⟩ := t
    cases tw
    · exact agrees_outside_store64 ih to _ hmem rfl hle
    · exact agrees_outside_store128 ih to _ hmem rfl hle

/-- The accesses are inside the regions. -/
theorem Holds.inbounds (hl : Laid e L pc n) {σ : Sym} {s : ArmState} (h : Holds e L ev σ s) :
    trace_within (events_of e.addrs σ.accs) (regions e.addrs L) (written e.addrs L) := by
  have hss := h.accs
  generalize σ.accs = ss at hss
  induction ss with
  | nil => exact trace_within_nil _ _
  | cons t ss ih =>
    have ih := ih fun t ht => hss t (List.mem_cons_of_mem _ ht)
    obtain ⟨r, hr, hw, hle⟩ := hss t List.mem_cons_self
    obtain ⟨ts, ti, to, tl⟩ := t
    cases ts
    · exact trace_within_load to tl
        (List.mem_map.2 ⟨_, List.mem_of_getElem? (mem_zip hl.len hr), rfl⟩) rfl hle ih
    · exact trace_within_store to tl (mem_written hl.len hr (hw rfl)) rfl hle ih

/-- What the last state has in 8 or 16 bytes of a region. -/
def Sym.cell (σ : Sym) (L : List Region) (wide : Bool) (i off : Nat) : Option T :=
  match L[i]? with
  | some r => cond (Nat.ble (off + width wide) r.len) (look wide i off σ.stores) none
  | none => none

theorem Holds.cell (hl : Laid e L pc n) {σ : Sym} {s : ArmState} (h : Holds e L ev σ s)
    {wide : Bool} {i off : Nat} {t : T} (ht : σ.cell L wide i off = some t) :
    loaded s.memory (place e.addrs i off) wide = t.eval e := by
  unfold Sym.cell at ht
  split at ht
  next r hr =>
    rw [cond_eq_ite] at ht
    split at ht
    next hle =>
      rw [h.mem]
      exact (look_sound hl h.stores ⟨r, hr, nofun, Nat.le_of_ble_eq_true hle⟩ ht).symm
    next => cases ht
  next => cases ht

private theorem sp_sound (hl : Laid e L pc n) {σ : Sym} {s : ArmState} (h : Holds e L ev σ s)
    (hsp : σ.spOk = true) : aligned 16 (s.registers 31#5) := by
  simp only [Sym.spOk, Bool.and_eq_true, Nat.beq_eq] at hsp
  have hx := T.eval_split e (σ.x 31)
  rw [T.eq_of_beq hsp.1, show σ.x 31 = σ.x (31#5).toNat from rfl, h.x] at hx
  have h2 := hl.stack
  have h3 := hsp.2
  simp only [T.eval] at hx
  unfold aligned at h2 ⊢
  rw [hx, BitVec.toNat_add, BitVec.toNat_ofNat]
  show ((e.regs 31#5).toNat + (σ.x 31).split.2 % 2 ^ 64) % 2 ^ 64 % 16 = 0
  have h4 : (e.regs 31#5).toNat % 16 = 0 := h2
  omega

private theorem run_sound {dec : BitVec 32 → Option Ins} (hdec : Sound dec)
    (hret : dec 0xd65f03c0#32 = none)
    {prog : List (BitVec 32)} (hl : Laid e L pc (bytes_of_words prog).length)
    (hcode : program_at e.mem pc prog) (ws : List (BitVec 32)) (lo : Nat)
    (hws : ws <+: prog.drop lo) {σ σ' : Sym} (hrun : Sym.run dec L ws σ = some σ') (s : ArmState)
    (hpc : s.PC = pc + BitVec.ofNat 64 (4 * lo)) (h : Holds e L ev σ s) :
    surely arm_body
      (fun s' => s'.PC = pc + BitVec.ofNat 64 (4 * (lo + ws.length)) ∧ Holds e L ev σ' s') s := by
  induction ws generalizing lo s σ with
  | nil => cases hrun; exact .now ⟨hpc, h⟩
  | cons w ws ih =>
    unfold Sym.run at hrun
    split at hrun
    next i hi =>
      rw [cond_eq_ite] at hrun
      split at hrun
      next hsp =>
        split at hrun
        next σ1 h1 =>
          have hd := hdec w i hi
          obtain ⟨t, ht⟩ := hws
          have hw : prog[lo]? = some w := by
            have := congrArg List.head? ht
            rw [List.head?_drop] at this
            exact this.symm
          have hws' : ws <+: prog.drop (lo + 1) := by
            refine ⟨t, ?_⟩
            have := congrArg List.tail ht
            rwa [List.tail_drop] at this
          have hcode' : program_at s.memory pc prog :=
            program_at_of_agrees_outside hcode (h.outside hl) hl.code
          refine surely_body_step pc prog lo w hw (fun e => by rw [e, hret] at hi; cases hi) hcode' hpc hd ?_
          have h' : Holds e L ev σ ({ s with PC := (pc + BitVec.ofNat 64 (4 * (lo + 1))) }) :=
            ⟨h.x, h.q, h.zf, h.mem, h.events, h.stores, h.accs⟩
          refine ⟨⟨_, fun _ => rfl⟩, fun s1 hs1 => ?_⟩
          obtain rfl := hs1 fun hs => sp_sound hl h' (by simpa [hs] using hsp)
          obtain ⟨h2, h3⟩ := steps_sound hl h' h1
          refine surely_mono (fun s2 hs2 => ⟨?_, hs2.2⟩) (ih (lo + 1) hws' hrun _ h3 h2)
          rw [hs2.1, List.length_cons, Nat.add_assoc, Nat.add_comm 1]
        next => cases hrun
      next => cases hrun
    next => cases hrun

/-! ## A block -/

/-- The symbolic state after the words lo to hi - 1 of a program. -/
def block (dec : BitVec 32 → Option Ins) (L : List Region) (prog : List (BitVec 32))
    (lo hi : Nat) : Option Sym :=
  cond (Nat.ble lo hi && Nat.ble hi prog.length)
    (Sym.run dec L ((prog.drop lo).take (hi - lo)) .init) none

/-- The block runs, and its last state passes the check. -/
def passes (b : Option Sym) (chk : Sym → Bool) : Bool :=
  match b with
  | some σ => chk σ
  | none => false

/-- The events of a block, which are a function of the addresses of the regions. -/
def block_events (b : Option Sym) (addrs : List (BitVec 64)) : List trace_event :=
  match b with
  | some σ => events_of addrs σ.accs
  | none => []

/-- The run of a block. -/
theorem surely_block {dec : BitVec 32 → Option Ins} (hdec : Sound dec)
    (hret : dec 0xd65f03c0#32 = none)
    {prog : List (BitVec 32)} {lo hi : Nat} {chk : Sym → Bool}
    (hok : passes (block dec L prog lo hi) chk = true) {Q : ArmState → Prop}
    {regs : BitVec 5 → BitVec 64} {simd : BitVec 5 → BitVec 128} {fl : Bool} {mem : Memory}
    (addrs : List (BitVec 64)) (hcode : program_at mem pc prog)
    (hl : Laid ⟨regs, simd, mem, addrs⟩ L pc (4 * prog.length))
    (hQ : ∀ (σ : Sym) (regs' : BitVec 5 → BitVec 64) (simd' : BitVec 5 → BitVec 128)
        (fl' : Bool) (mem' : Memory), chk σ = true →
      Holds ⟨regs, simd, mem, addrs⟩ L ev σ ⟨pc + BitVec.ofNat 64 (4 * hi), regs', simd', fl', mem',
        block_events (block dec L prog lo hi) addrs ++ ev⟩ →
      trace_within (block_events (block dec L prog lo hi) addrs) (regions addrs L)
        (written addrs L) →
      surely arm_body Q ⟨pc + BitVec.ofNat 64 (4 * hi), regs', simd', fl', mem',
        block_events (block dec L prog lo hi) addrs ++ ev⟩) :
    surely arm_body Q ⟨pc + BitVec.ofNat 64 (4 * lo), regs, simd, fl, mem, ev⟩ := by
  generalize hb : block dec L prog lo hi = b at hok hQ
  cases b with
  | none => cases hok
  | some σ =>
    unfold block at hb
    rw [cond_eq_ite] at hb
    split at hb
    next hle =>
      simp only [Bool.and_eq_true, Nat.ble_eq] at hle
      rw [← length_bytes_of_words] at hl
      have h0 : Holds ⟨regs, simd, mem, addrs⟩ L ev .init
          ⟨pc + BitVec.ofNat 64 (4 * lo), regs, simd, fl, mem, ev⟩ := by
        refine ⟨fun i => ?_, fun i => ?_, nofun, rfl, rfl, nofun, nofun⟩ <;>
          simp [Sym.init, T.eval]
      refine surely_trans (fun s' hs' => ?_)
        (run_sound hdec hret hl hcode _ lo (List.take_prefix _ _) hb _ rfl h0)
      obtain ⟨p, r, v, f, m, es⟩ := s'
      obtain ⟨hp, hh⟩ := hs'
      have hlen : lo + ((prog.drop lo).take (hi - lo)).length = hi := by
        rw [List.length_take, List.length_drop]
        omega
      rw [hlen] at hp
      have hes := hh.events
      simp only at hp hes
      subst hp hes
      exact hQ σ r v f m hok hh (hh.inbounds hl)
    next => cases hb

end FrodoAsm.Arm.Term
