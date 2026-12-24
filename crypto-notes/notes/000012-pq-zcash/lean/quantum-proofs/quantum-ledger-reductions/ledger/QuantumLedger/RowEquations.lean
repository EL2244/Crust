import QuantumLedger.TreesAndOpenings
import FlatLedger.SlhVerifyRows
/-! At word level: the row equations of the ledger, with each call read as its function (call_iff,
sponge_iff) and each named value as one variable, against the relation BindingLedger.Par.Rel. The witness is an explicit map of
the bits. -/
open Finset
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace BindingLedger.Gate
open FlatLedger.Gate
variable {W : Type} [AddCommGroup W] [Module F W] (P : Par W) [AddCommGroup P.K] [Module F P.K]

/-- Formats: words are F2-spaces; inputs of calls (I) are affine in the gated parts; the signer is SLH-DSA-128f. -/
structure Fmt where
  (I V M : Type)
  [gI : AddCommGroup I] [mI : Module F I] [gV : AddCommGroup V] [mV : Module F V]
  xor : ∀ a b, P.xor a b = a + b
  wxor : ∀ a b, P.wxor a b = a + b
  zero : P.zero = 0
  X : P.X = 2 ^ 12
  top : P.top + 1 = 2 ^ 256
  hh : I → W
  /-- (s, pid; 0; f; tag dm), the word c in second place, tag nf + tag dm -/
  base : P.K → ℕ → I
  cw : P.Cm → I
  td : I
  nf : ∀ k c f, P.h (.nf k c f) = hh (base k f + cw c + td)
  dm : ∀ k f, P.h (.dm k f) = hh (base k f)
  slh : Slh V M
  (seed root : P.VK → V)
  msg : P.K → M
  words : P.Sig → ℕ → V
  ver : ∀ vk m σ, P.Ver vk m σ ↔ slh.Verify (seed vk) (root vk) (msg m) (words σ)
  sx : ∀ a b c, c = P.sxor a b ↔ ∀ j < 1068, words a j + words b j = words c j
attribute [instance] Fmt.gI Fmt.mI Fmt.gV Fmt.mV

theorem Fmt.lt (Φ : Fmt P) : P.top < 2 ^ 256 := Φ.top ▸ Nat.lt_succ_self _
theorem Fmt.le (Φ : Fmt P) (u : Lane) : val 256 u ≤ P.top := Nat.le_of_lt_succ ((val_lt _ _).trans_eq Φ.top.symm)
def Small (ρ : Par.Read W) : Prop := ρ.k0 < 2 ^ 256 ∧ ρ.k1 < 2 ^ 256 ∧ ρ.k2 < 2 ^ 256 ∧ ρ.k3 < 2 ^ 256
/-- The Add of v and the low 51 bits of ky(rv), zero-filled; only bits 0 to 50 of s are read. -/
def Vx (v : Lane) (rv : P.K) (s : Lane) : Prop := Add64 v (bits (P.vpad rv % 2 ^ 51)) s
theorem val_low (s : Lane) : val 51 s = val 64 s % 2 ^ 51 := by
  rw [← val_bits]; exact val_congr fun i hi => val_inj (val_bits_lt (val_lt 64 s)).symm i (by omega)
theorem Vx.sound {v rv s} (h : Vx P v rv s) : val 51 s = P.msk (val 64 v) rv := by
  rw [val_low, ((add64_iff _ _ _).mp h).2.2, val_bits_lt (by omega), Par.msk]; omega
theorem Vx.complete {v} (h : v < 2 ^ 51) (rv) : Vx P (bits v) rv (bits (v + P.vpad rv % 2 ^ 51)) := by
  rw [Vx, add64_iff, val_bits_lt (by omega), val_bits_lt (by omega), val_bits_lt (by omega)]; omega
/-- The fields a, j of idle inputs fit too. -/
def Idle (w : P.Wit) (n : ℕ) : Prop := ∀ i < n, (w.ins i).a < 2 ^ 256 ∧ (w.ins i).j < 2 ^ 8

/-- Nodes with free selectors. -/
structure Climb (W : Type) where
  side : Lane
  (c u u' : ℕ → W)
def Climb.Rows (C : Climb W) (tr : Bool) (n : ℕ) (x : W) : Prop :=
  C.c 0 = x ∧ ∀ z < n, C.c z = mux (C.side z) (C.u z) (C.u' z) ∧ C.c (z + 1) = P.h (.nd tr (z + 1) (C.u z) (C.u' z))
def Climb.step (C : Climb W) (z : ℕ) : Bool × W := (decide (C.side z = 1), C.u z + C.u' z + C.c z)
def Climb.path (C : Climb W) (n : ℕ) : List (Bool × W) := (List.range' 0 n).map C.step
variable {P}
theorem Climb.Rows.sound {C : Climb W} {tr n x} (h : C.Rows P tr n x) : P.climb tr 0 x (C.path n) = C.c n := by
  have e1 : ∀ a b : W, a + b + a = b := fun a b => by rw [add_comm a b, add_assoc, two_zero, add_zero]
  have e2 : ∀ a b : W, a + b + b = a := fun a b => by rw [add_assoc, two_zero, add_zero]
  have : ∀ k ht, ht + k = n → P.climb tr ht (C.c ht) ((List.range' ht k).map C.step) = C.c n := by
    intro k; induction k with
    | zero => rintro ht rfl; rfl
    | succ k ih =>
      intro ht e
      obtain ⟨a, b⟩ := h.2 ht (by omega)
      rw [List.range'_succ, List.map_cons, Par.climb, ← ih (ht + 1) (by omega), b]
      congr 2
      rcases bit01 (C.side ht) with s | s <;> simp [Par.up, Climb.step, a, s, e1, e2]
  exact h.1 ▸ this n 0 (zero_add n)
theorem Climb.complete (tr : Bool) (x : W) (l : List (Bool × W)) :
    ∃ C : Climb W, C.Rows P tr l.length x ∧ C.c l.length = P.climb tr 0 x l := by
  obtain ⟨c, u, u', h0, -, h⟩ := (climb_iff (fun z a b => P.h (.nd tr (z + 1) a b)) l.length
    (fun z => if (l.getD z (false, 0)).1 then 1 else 0) x (fun z => (l.getD z (false, 0)).2) _).mpr rfl
  have r : Climb.Rows P ⟨fun z => if (l.getD z (false, 0)).1 then 1 else 0, c, u, u'⟩ tr l.length x := ⟨h0, fun z hz => ⟨(h z hz).1, (h z hz).2.2⟩⟩
  refine ⟨_, r, r.sound.symm.trans (congrArg _ (List.ext_getElem (by simp [Climb.path]) fun z _ hz => ?_))⟩
  have := (h z hz).2.1
  simp only [List.getD_eq_getElem _ _ hz] at this
  simp only [Climb.path, Climb.step, List.getElem_map, List.getElem_range', zero_add, one_mul, ← this,
    List.getD_eq_getElem _ _ hz]
  rcases l[z] with ⟨_ | _, y⟩ <;> simp

/-- A read: four keys, two selectors, the window, the climb. -/
structure RdB (W : Type) where
  (k0 k1 k2 k3 : Lane)
  (s1 s2 : F)
  up : Climb W
def RdB.win (r : RdB W) : Lane × Lane :=
  (r.k0, r.k1) + r.s1 • ((r.k0, r.k1) + (r.k2, r.k3)) + r.s2 • ((r.k0, r.k1) + (r.k1, r.k2))
variable (P) in
def RdB.rd (r : RdB W) : Par.Read W := ⟨val 256 r.k0, val 256 r.k1, val 256 r.k2, val 256 r.k3, r.up.path P.dF⟩
variable (P) in
def RdB.Rows (r : RdB W) (nm : Lane) (top : W) : Prop :=
  r.s1 * r.s2 = 0 ∧ Less 256 r.win.1 nm ∧ Less 256 nm r.win.2 ∧ r.up.Rows P true P.dF (P.h (P.rcall (r.rd P))) ∧
    r.up.c P.dF = top
theorem RdB.Rows.sound {r : RdB W} {nm top} (h : r.Rows P nm top) : (r.rd P).Gap (val 256 nm) ∧ (r.rd P).path.length = P.dF ∧
    P.climb true 0 (P.h (P.rcall (r.rd P))) (r.rd P).path = top := by
  obtain ⟨s, a, b, c, d⟩ := h
  refine ⟨?_, by simp [RdB.rd, Climb.path], c.sound.trans d⟩
  rw [less_iff] at a b
  rcases (window_iff _ _ _ r.win).mp ⟨_, _, s, rfl⟩ with e | e | e <;> rw [e] at a b
  exacts [.inl ⟨a, b⟩, .inr (.inr ⟨a, b⟩), .inr (.inl ⟨a, b⟩)]
theorem RdB.complete (ρ : Par.Read W) (sm : Small ρ) (nm : Lane) (g : ρ.Gap (val 256 nm)) (len : ρ.path.length = P.dF) :
    ∃ r : RdB W, r.Rows P nm (P.climb true 0 (P.h (P.rcall ρ)) ρ.path) := by
  obtain ⟨C, c1, c2⟩ := Climb.complete (P := P) true (P.h (P.rcall ρ)) ρ.path
  rw [len] at c1 c2
  have v0 := val_bits_lt sm.1; have v1 := val_bits_lt sm.2.1; have v2 := val_bits_lt sm.2.2.1; have v3 := val_bits_lt sm.2.2.2
  have : ∃ x : Lane × Lane, (x = (bits ρ.k0, bits ρ.k1) ∨ x = (bits ρ.k2, bits ρ.k3) ∨ x = (bits ρ.k1, bits ρ.k2)) ∧
      val 256 x.1 < val 256 nm ∧ val 256 nm < val 256 x.2 := by
    rcases g with g | g | g
    · exact ⟨_, .inl rfl, by rw [v0, v1]; exact g⟩
    · exact ⟨_, .inr (.inr rfl), by rw [v1, v2]; exact g⟩
    · exact ⟨_, .inr (.inl rfl), by rw [v2, v3]; exact g⟩
  obtain ⟨x, hx, a, b⟩ := this
  obtain ⟨s1, s2, s, rfl⟩ := (window_iff _ _ _ x).mpr hx
  refine ⟨⟨bits ρ.k0, bits ρ.k1, bits ρ.k2, bits ρ.k3, s1, s2, C⟩, s, (less_iff _ _ _).mpr a, (less_iff _ _ _).mpr b, ?_, c2⟩
  simp only [Par.rcall, RdB.rd, v0, v1, v2, v3]
  exact c1
/-- Idle reads climb the empty file. -/
theorem RdB.idle (ht : P.top < 2 ^ 256) (nm : Lane) (h0 : 0 < val 256 nm) (h1 : val 256 nm < P.top) :
    ∃ r : RdB W, r.Rows P nm (P.fileRoot []) := by
  let lf := fun j => P.h (P.fcall [] j)
  let C : Climb W := ⟨fun _ => 0, fun z => P.tn true lf z 0, fun z => P.tn true lf z 0, fun z => P.tn true lf z 1⟩
  have c : C.Rows P true P.dF (P.h (P.rcall ⟨0, P.top, P.top, P.top, C.path P.dF⟩)) :=
    ⟨by simp [C, lf, Par.tn, Par.fcall, Par.key, Par.rcall], fun z _ => ⟨(mux_zero _ _).symm, rfl⟩⟩
  have := RdB.complete (P := P) ⟨0, P.top, P.top, P.top, C.path P.dF⟩ ⟨by positivity, ht, ht, ht⟩ nm (.inl ⟨h0, h1⟩)
    (by simp [Climb.path])
  rwa [c.sound] at this

variable (P) in
structure InB where
  real : F
  (bl nk rcm s' : P.K)
  (v β a j : Lane)
  path : Climb W
  lv : Lane
  read : ℕ → RdB W
variable (P) in
structure Bits where
  vk : P.VK
  uw : W
  σ : P.Sig
  (k θ : P.K)
  (w cap lmax : Lane)
  rv : ℕ → P.K
  /-- values of outputs; sums of the Adds for vx, inputs and outputs -/
  (v' xi xo : ℕ → Lane)
  ins : ℕ → InB P
def InB.wit (b : InB P) : P.InW :=
  ⟨decide (b.real = 1), b.bl, b.nk, b.rcm, val 64 b.v, val 256 b.a, val 8 b.j, val 64 b.β, b.s', b.path.path (P.dE + P.dN),
    fun f => (b.read f).rd P⟩
/-- The witness read off the bits. -/
def Bits.wit (b : Bits P) : P.Wit :=
  ⟨b.vk, b.uw, b.σ, b.k, b.θ, val 64 b.w, val 64 b.cap, val 64 b.lmax, b.rv, fun j => val 64 (b.v' j), fun i => (b.ins i).wit⟩
def InB.op (b : InB P) (kd : W) : P.Opening := ⟨kd, b.bl, b.nk, b.rcm, val 64 b.v, val 256 b.a, val 8 b.j⟩
def Bits.op (b : Bits P) (i : ℕ) : P.Opening := (b.ins i).op (P.kd b.vk b.uw)
/-- The cm that the rows compute, on the low bits of the Add. -/
def Bits.c (b : Bits P) (i : ℕ) : P.Cm := P.com { (b.op i).op with x := val 51 (b.xi i) } (b.op i).a (b.op i).j
def Bits.kx (b : Bits P) (i : ℕ) : P.K := P.kx (b.ins i).nk (b.ins i).rcm (b.c i)

variable (Φ : Fmt P) (K : ℕ) (x : P.Stmt) (q : P.Ports)
/-- Input i and its reads; c, kx, pd name the values that the calls up to cm, k1, k2, w1, w2 compute. -/
structure InRows (k : P.K) (i : ℕ) (c : P.Cm) (kx pd : P.K) (b : InB P) : Prop where
  fv : Fill 51 64 b.v
  fβ : Fill 12 64 b.β
  path : b.path.Rows P false (P.dE + P.dN) (P.leaf c (val 64 b.β))
  top : b.real • (b.path.c (P.dE + P.dN) + x.rt) = 0
  kx : b.real • (b.s' + kx) = 0
  wr : b.real • (q.wr i + (k + pd)) = 0
  v0 : ∀ z < 64, (1 + b.real) * b.v z = 0
  y0 : q.y0 i = Φ.hh (Φ.base b.s' (P.ix x.f.l) + b.real • Φ.cw c + b.real • Φ.td)
  y1 : q.y1 i = (if P.pb x.f.l then (1 : F) else 0) •
    Φ.hh (Φ.base b.s' (P.ix x.f.l + 1) + b.real • Φ.cw c + b.real • Φ.td)
  age : ∀ f < K, Age (bits f) b.β (b.lv f)
  read : ∀ f < K, (b.read f).Rows P (bits (P.name (Φ.hh (Φ.base b.s' f + b.real • Φ.cw c + Φ.td))))
    (mux (b.lv f) (P.fileRoot []) (x.R.getD f (P.fileRoot [])))
structure Rows (b : Bits P) : Prop where
  ins0 : ∀ i < x.f.sd.n, InRows Φ K x q b.k i (b.c i) (b.kx i)
    (P.xor (P.c32 (P.h (.w1 (b.kx i) q.ν i))) (P.c32 (P.h (.w2 (b.ins i).bl q.ν i)))) (b.ins i)
  xi : ∀ i < x.f.sd.n, Vx P (b.ins i).v (P.rv (b.ins i).rcm) (b.xi i)
  outs : ∀ j < x.f.sd.n, (q.out j).tv = P.tg .cv (b.rv j) ∧ Vx P (b.v' j) (b.rv j) (b.xo j) ∧ (q.out j).x = val 51 (b.xo j)
  fv : ∀ j < x.f.sd.n, Fill 51 64 (b.v' j)
  fw : Fill 51 64 b.w
  fc : Fill 56 64 b.cap
  fl : Fill 56 64 b.lmax
  B : q.B = (P.tg .pl b.θ, P.hxor (P.hd (val 64 b.w, val 64 b.cap, val 64 b.lmax)) (P.c24 (P.ky .pl b.θ).2),
    (List.range x.f.sd.n).map fun i => (b.ins i).real • P.leaf (b.c i) 0 + P.sb (P.ky .pl b.θ).1 i)
  bal : ∃ s, Sum64 x.f.sd.n (fun i => (b.ins i).v) (bits (-x.f.sd.vbal).toNat) s ∧
    Sum64 x.f.sd.n (fun j => if j = 0 then b.w else b.v' j) (bits x.f.sd.vbal.toNat) s
  chg : Add64 (b.v' 0) (bits x.f.fee) b.w
  fee : ∃ d, Add64 (bits x.f.fee) d b.cap
  cap : ∃ d, Add64 b.cap d b.w
  last : ∃ d, Add64 (bits x.f.l) d b.lmax
  ct : ∀ j < 1068, Φ.words b.σ j + Φ.words (P.st b.k) j = Φ.words q.ct j
  sig : Φ.slh.SigRows (Φ.seed b.vk) (Φ.root b.vk) (Φ.msg (P.tid x.f.sd)) (Φ.words b.σ)
/-- What the lemma uses of the validator's tests and of the type. -/
structure Pub : Prop where
  n0 : 0 < x.f.sd.n
  n16 : x.f.sd.n ≤ 16
  len : x.R.length = P.ix x.f.l
  eK : P.ix x.f.l ≤ K
  K56 : K < 2 ^ 56
  e12 : P.ix x.f.l < 2 ^ 12
  l : x.f.l < 2 ^ 64
  fee : x.f.fee < 2 ^ 51
  vbal : x.f.sd.vbal.natAbs < 2 ^ 51

variable {Φ K x q}
theorem name_val (Φ : Fmt P) (y : W) : val 256 (bits (P.name y)) = P.name y := val_bits_lt ((P.fmt_lt _).trans Φ.lt)
theorem sum_outs {n : ℕ} (n0 : 0 < n) (w : Lane) (v' : ℕ → Lane) :
    ∑ j ∈ range n, val 64 (if j = 0 then w else v' j) = val 64 w + ∑ j ∈ Ico 1 n, val 64 (v' j) := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot n0, if_pos rfl]
  exact congrArg _ (sum_congr rfl fun j hj => by rw [if_neg (by have := mem_Ico.mp hj; omega)])

theorem Bits.c_eq {b : Bits P} {i} (h : Vx P (b.ins i).v (P.rv (b.ins i).rcm) (b.xi i)) : b.c i = (b.op i).cm := by
  rw [Bits.c, h.sound]; rfl
theorem Rows.ins {b : Bits P} (h : Rows Φ K x q b) (i) (hi : i < x.f.sd.n) :
    InRows Φ K x q b.k i (b.op i).cm (b.op i).kx ((b.op i).pad q.ν i) (b.ins i) := by
  have := h.ins0 i hi
  rw [Bits.kx, Bits.c_eq (h.xi i hi)] at this; exact this
/-- The rows, first half: every solution of the rows gives a witness of the relation. -/
theorem rows_sound (pub : Pub K x) {b : Bits P} (h : Rows Φ K x q b) : Par.Rel x q b.wit ∧ Idle P b.wit x.f.sd.n := by
  have re : ∀ i, (b.wit.ins i).real = true → (b.ins i).real = 1 := fun i hi => of_decide_eq_true hi
  have ycall : ∀ i < x.f.sd.n, ∀ f, Φ.hh (Φ.base (b.ins i).s' f + (b.ins i).real • Φ.cw (b.op i).cm + (b.ins i).real • Φ.td) =
      P.h (b.wit.ycall i f) := by
    intro i hi f
    have kx := (kill_iff _ _ _).mp (h.ins i hi).kx
    rcases bit01 (b.ins i).real with r | r
    · have : (b.wit.ins i).real = false := decide_eq_false (by rw [r]; decide)
      rw [Par.Wit.ycall, this, r, zero_smul, zero_smul, add_zero, add_zero, if_neg (by simp), Φ.dm]; rfl
    · have : (b.wit.ins i).real = true := decide_eq_true r
      rw [Par.Wit.ycall, this, r, one_smul, one_smul, if_pos rfl, Φ.nf, kx r]; rfl
  have f51 : ∀ {u}, Fill 51 64 u → val 64 u < 2 ^ 51 := fun h => (fill_iff (by norm_num)).mp h
  have vfee : val 64 (bits x.f.fee) = x.f.fee := val_bits_lt (pub.fee.trans (by norm_num))
  have vb := pub.vbal
  refine ⟨⟨fun i hi r => ?_, fun i hi => (h.ins i hi).y0.trans (ycall i hi _), fun i hi => ?_, fun i hi r => ?_,
    fun i hi _ => ⟨f51 (h.ins i hi).fv, Φ.le _ _, val_lt 8 _⟩, fun i hi r f h1 h2 => ?_, fun j hj => ⟨(h.outs j hj).1,
      (h.outs j hj).2.2.trans (h.outs j hj).2.1.sound, f51 (h.fv j hj)⟩, ?_, ?_, ?_, f51 h.fw, ?_,
    (fill_iff (by norm_num)).mp h.fl, ?_, ?_, (Φ.ver _ _ _).mpr ((Slh.sig_iff _ _ _ _ _).mp h.sig), (Φ.sx _ _ _).mpr h.ct,
    fun i hi r => ?_⟩, fun i _ => ⟨val_lt _ _, val_lt _ _⟩⟩
  · refine ⟨?_, by simp [Bits.wit, InB.wit, Climb.path], (h.ins i hi).path.sound.trans
      ((kill_iff _ _ _).mp (h.ins i hi).top (re i r))⟩
    rw [Φ.X]; exact (fill_iff (by norm_num)).mp (h.ins i hi).fβ
  · rw [(h.ins i hi).y1, ycall i hi, Φ.zero]; split_ifs <;> simp
  · have r0 : (b.ins i).real = 0 := (bit01 _).resolve_right (of_decide_eq_false r)
    have : ∀ z < 64, (b.ins i).v z = bits 0 z := fun z hz => by simpa [r0, bits] using (h.ins i hi).v0 z hz
    exact (val_congr this).trans (val_bits_lt (by norm_num))
  · have r1 := re i r
    have fK : f < K := h2.trans_le pub.eK
    have := ((h.ins i hi).read f fK).sound
    have K56 := pub.K56
    have vf : val 64 (bits f) = f := val_bits_lt (by omega)
    have vβ := (fill_iff (by norm_num)).mp (h.ins i hi).fβ
    have lv := (age_iff (by omega) (by omega) _).mp ((h.ins i hi).age f fK)
    rw [vf, thr, if_pos (show val 64 (b.ins i).β ≤ f from h1)] at lv
    rw [name_val Φ, lv, mux_one, r1, one_smul,
      (kill_iff _ _ _).mp (h.ins i hi).kx r1, ← Φ.nf] at this
    have hl : f < x.R.length := pub.len ▸ h2
    refine ⟨this.1, ⟨Φ.le _ _, Φ.le _ _, Φ.le _ _, Φ.le _ _⟩, this.2.1, ?_⟩
    rw [List.getElem?_eq_getElem hl, ← List.getD_eq_getElem _ (P.fileRoot []) hl, ← this.2.2]; rfl
  · have := ((add64_iff _ _ _).mp h.chg).2.2; rw [vfee] at this; exact this.symm
  · obtain ⟨d, a⟩ := h.fee; have := le_of_add a; rwa [vfee] at this
  · obtain ⟨d, a⟩ := h.cap; exact le_of_add a
  · obtain ⟨d, a⟩ := h.last; have := le_of_add a; rwa [val_bits_lt pub.l] at this
  · obtain ⟨s, a, c⟩ := h.bal
    have := (sum64_sound a).symm.trans (sum64_sound c)
    rw [sum_outs pub.n0, val_bits_lt (by omega), val_bits_lt (by omega)] at this
    change ((∑ i ∈ range x.f.sd.n, val 64 (b.ins i).v : ℕ) : ℤ) =
      ((∑ j ∈ Ico 1 x.f.sd.n, val 64 (b.v' j) : ℕ) : ℤ) + (val 64 b.w : ℕ) + x.f.sd.vbal
    omega
  · refine h.B.trans (Prod.ext rfl (Prod.ext rfl (List.map_congr_left fun i hi => ?_)))
    rw [Φ.wxor, Bits.c_eq (h.xi i (List.mem_range.mp hi))]
    change _ = P.cw (b.wit.c i) + _
    rcases bit01 (b.ins i).real with r | r
    · have : (b.wit.ins i).real = false := decide_eq_false (by rw [r]; decide)
      rw [Par.Wit.c, this, r, zero_smul, if_neg (by simp), ← Φ.zero]; rfl
    · have : (b.wit.ins i).real = true := decide_eq_true r
      rw [Par.Wit.c, this, r, one_smul, if_pos rfl]; rfl
  · rw [Φ.xor]; exact (kill_iff _ _ _).mp (h.ins i hi).wr (re i r)

theorem vlt {w : P.Wit} (h : Par.Rel x q w) (i) (hi : i < x.f.sd.n) : (w.ins i).v < 2 ^ 51 ∧ w.v' i < 2 ^ 51 :=
  ⟨by cases r : (w.ins i).real; exacts [h.dummy i hi r ▸ by norm_num, (h.fits i hi r).1], (h.outs i hi).2.2⟩
theorem in_complete (pub : Pub K x) {w : P.Wit} (h : Par.Rel x q w) (ks : Idle P w x.f.sd.n) (i : ℕ) (hi : i < x.f.sd.n) :
    ∃ b : InB P, InRows Φ K x q w.k i (w.op i).cm (w.op i).kx ((w.op i).pad q.ν i) b ∧ b.op (P.kd w.vk w.uw) = w.op i ∧
      b.real = (if (w.ins i).real then 1 else 0) ∧ b.v = bits (w.ins i).v := by
  have vv : val 64 (bits (w.ins i).v) = (w.ins i).v := val_bits_lt ((vlt h i hi).1.trans (by norm_num))
  have idle := fun y => RdB.idle (P := P) Φ.lt (bits (P.name y)) (by rw [name_val Φ]; exact P.fmt_pos _)
    (by rw [name_val Φ]; exact P.fmt_lt _)
  have late : ∀ f, P.ix x.f.l ≤ f → x.R.getD f (P.fileRoot []) = P.fileRoot [] := fun f hf =>
    List.getD_eq_default _ _ (pub.len ▸ hf)
  have age : ∀ β < 2 ^ 12, val 64 (bits β) = β ∧ ∀ f < K, Age (bits f) (bits β) (thr β f) := fun β hβ => by
    have e : val 64 (bits β) = β := val_bits_lt (by omega)
    have K56 := pub.K56
    refine ⟨e, fun f hf => ?_⟩
    have vf : val 64 (bits f) = f := val_bits_lt (by omega)
    rw [age_iff (by omega) (by omega), e, vf]
  have y0 := h.y0 i hi; have y1 := h.y1 i hi
  rw [Φ.zero] at y1
  cases r : (w.ins i).real
  · obtain ⟨C, c1, -⟩ := Climb.complete (P := P) false (P.leaf (w.op i).cm (P.ix x.f.l))
      (List.replicate (P.dE + P.dN) (false, 0))
    rw [List.length_replicate] at c1
    choose rd hrd using fun f => idle (Φ.hh (Φ.base (w.ins i).s f + (0 : F) • Φ.cw (w.op i).cm + Φ.td))
    obtain ⟨a1, a2⟩ := age _ pub.e12
    simp only [Par.Wit.ycall, r, Bool.false_eq_true, if_false, Φ.dm] at y0 y1
    refine ⟨⟨0, (w.ins i).bl, (w.ins i).nk, (w.ins i).rcm, (w.ins i).s, bits (w.ins i).v, bits (P.ix x.f.l),
        bits (w.ins i).a, bits (w.ins i).j, C, thr (P.ix x.f.l), rd⟩,
      ⟨fill_bits (vlt h i hi).1, fill_bits pub.e12, by rw [a1]; exact c1, zero_smul _ _, zero_smul _ _, zero_smul _ _,
        fun z _ => ?_, ?_, ?_, a2, fun f hf => ?_⟩, by rw [InB.op, vv, val_bits_lt (ks i hi).1, val_bits_lt (ks i hi).2]; rfl, rfl, rfl⟩
    · simp [h.dummy i hi r, bits]
    · simpa using y0
    · rw [y1]; split_ifs <;> simp
    · have : mux (thr (P.ix x.f.l) f) (P.fileRoot []) (x.R.getD f (P.fileRoot [])) = P.fileRoot [] := by
        unfold thr; split_ifs with c
        · rw [mux_one, late f (by omega)]
        · exact mux_zero _ _
      rw [this]; exact hrd f
  · obtain ⟨p1, p2, p3⟩ := h.path i hi r
    rw [Φ.X] at p1
    obtain ⟨C, c1, c2⟩ := Climb.complete (P := P) false (P.leaf (w.op i).cm (w.ins i).β) (w.ins i).path
    rw [p2] at c1 c2
    have : ∀ f, ∃ rd : RdB W, f < K → rd.Rows P (bits ((w.op i).nf f))
        (mux (thr (w.ins i).β f) (P.fileRoot []) (x.R.getD f (P.fileRoot []))) := by
      intro f
      by_cases c : (w.ins i).β ≤ f ∧ f < P.ix x.f.l
      · obtain ⟨g, ft, len, e⟩ := h.read i hi r f c.1 c.2
        obtain ⟨rd, hrd⟩ := RdB.complete (P := P) _ ⟨ft.1.trans_lt Φ.lt, ft.2.1.trans_lt Φ.lt, ft.2.2.1.trans_lt Φ.lt,
          ft.2.2.2.trans_lt Φ.lt⟩ (bits ((w.op i).nf f))
          (by rw [Par.Opening.nf, name_val Φ]; exact g) len
        refine ⟨rd, fun _ => ?_⟩
        rw [thr, if_pos (by omega), mux_one, List.getD_eq_getElem?_getD, e]; exact hrd
      · obtain ⟨rd, hrd⟩ := idle ((w.op i).y f)
        refine ⟨rd, fun hf => ?_⟩
        unfold thr; split_ifs with d
        · rw [mux_one, late f (by omega)]; exact hrd
        · rw [mux_zero]; exact hrd
    choose rd hrd using this
    obtain ⟨a1, a2⟩ := age _ p1
    simp only [Par.Wit.ycall, r, if_true, Φ.nf] at y0 y1
    refine ⟨⟨1, (w.ins i).bl, (w.ins i).nk, (w.ins i).rcm, (w.op i).kx, bits (w.ins i).v, bits (w.ins i).β,
        bits (w.ins i).a, bits (w.ins i).j, C, thr (w.ins i).β, rd⟩,
      ⟨fill_bits (vlt h i hi).1, fill_bits p1, by rw [a1]; exact c1, (kill_iff _ _ _).mpr fun _ => c2.trans p3,
        (kill_iff _ _ _).mpr fun _ => rfl, (kill_iff _ _ _).mpr fun _ => (h.wr i hi r).trans (Φ.xor _ _),
        fun z _ => ?_, ?_, ?_, a2, fun f hf => ?_⟩, by rw [InB.op, vv, val_bits_lt (ks i hi).1, val_bits_lt (ks i hi).2]; rfl, rfl, rfl⟩
    · rw [add_self', zero_mul]
    · simpa using y0
    · rw [y1]; split_ifs <;> simp
    · rw [one_smul, ← Φ.nf]; exact hrd f hf

/-- The rows, second half: every witness in range gives a solution; one shape serves every witness. -/
theorem rows_complete' (pub : Pub K x) {w : P.Wit} (h : Par.Rel x q w) (ks : Idle P w x.f.sd.n) :
    ∃ b, Rows Φ K x q b ∧ ∀ i < x.f.sd.n, b.op i = w.op i := by
  have all : ∀ i, ∃ b : InB P, i < x.f.sd.n → InRows Φ K x q w.k i (w.op i).cm (w.op i).kx ((w.op i).pad q.ν i) b ∧ b.op (P.kd w.vk w.uw) = w.op i ∧
      b.real = (if (w.ins i).real then 1 else 0) ∧ b.v = bits (w.ins i).v := fun i => by
    by_cases hi : i < x.f.sd.n
    · obtain ⟨b, hb⟩ := in_complete (Φ := Φ) pub h ks i hi; exact ⟨b, fun _ => hb⟩
    · obtain ⟨b, -⟩ := in_complete (Φ := Φ) pub h ks 0 pub.n0; exact ⟨b, fun c => absurd c hi⟩
  choose ins hin using all
  have wl := h.wlt; have cw := h.cap; have fc := h.fee; have lm := h.lmx; have la := h.last; have ch := h.chg
  have vb := pub.vbal
  have v64 : ∀ {m}, m < 2 ^ 56 → val 64 (bits m) = m := fun h => val_bits_lt (by omega)
  have vw := v64 (m := w.w) (by omega); have vc := v64 (m := w.cap) (by omega); have vl := v64 lm
  have vf := v64 (m := x.f.fee) (by omega)
  have vo : ∀ j < x.f.sd.n, val 64 (bits (w.v' j)) = w.v' j := fun j hj => v64 (by have := (vlt h j hj).2; omega)
  let b : Bits P := ⟨w.vk, w.uw, w.σ, w.k, w.θ, bits w.w, bits w.cap, bits w.lmax, w.rv, fun j => bits (w.v' j),
    fun i => bits ((w.ins i).v + P.vpad (P.rv (ins i).rcm) % 2 ^ 51), fun j => bits (w.v' j + P.vpad (w.rv j) % 2 ^ 51), ins⟩
  have xi : ∀ i < x.f.sd.n, Vx P (b.ins i).v (P.rv (b.ins i).rcm) (b.xi i) := fun i hi =>
    (hin i hi).2.2.2 ▸ Vx.complete P (vlt h i hi).1 _
  have eo : ∀ i < x.f.sd.n, b.op i = w.op i := fun i hi => (hin i hi).2.1
  refine ⟨b, ⟨fun i hi => ?_, xi, fun j hj => ⟨(h.outs j hj).1, Vx.complete P (vlt h j hj).2 _, ?_⟩,
    fun j hj => fill_bits (vlt h j hj).2, fill_bits wl, fill_bits (by omega), fill_bits lm, ?_, ?_, ?_, ?_, ?_, ?_,
    (Φ.sx _ _ _).mp h.ct, (Slh.sig_iff _ _ _ _ _).mpr ((Φ.ver _ _ _).mp h.ver)⟩, eo⟩
  · have := (hin i hi).1
    rw [← eo i hi] at this
    rw [Bits.kx, Bits.c_eq (xi i hi)]; exact this
  · rw [(h.outs j hj).2.1, ← vo j hj]; exact (Vx.complete P (vlt h j hj).2 _).sound.symm
  · refine h.B.trans (Prod.ext rfl (Prod.ext (by simp only [b, vw, vc, vl]; rfl) (List.map_congr_left fun i hi => ?_)))
    have hi := List.mem_range.mp hi
    rw [Φ.wxor, Bits.c_eq (xi i hi), eo i hi, show (b.ins i).real = _ from (hin i hi).2.2.1]
    change P.cw (w.c i) + _ = _
    rw [Par.Wit.c]; split_ifs
    · rw [one_smul]; rfl
    · rw [zero_smul, ← Φ.zero]; rfl
  all_goals simp only [b]
  · refine (balance_iff pub.n0 pub.n16 _ _ _ _ (fun j hj => ?_) (fill_bits (by omega))).mpr ?_
    · rw [(hin j hj).2.2.2]; exact fill_bits (vlt h j hj).1
    · have e1 : ∑ j ∈ range x.f.sd.n, val 64 (ins j).v = ∑ j ∈ range x.f.sd.n, (w.ins j).v := sum_congr rfl fun j hj => by
        rw [(hin j (mem_range.mp hj)).2.2.2, v64 (by have := (vlt h j (mem_range.mp hj)).1; omega)]
      have e2 : ∑ j ∈ Ico 1 x.f.sd.n, val 64 (bits (w.v' j)) = ∑ j ∈ Ico 1 x.f.sd.n, w.v' j :=
        sum_congr rfl fun j hj => vo j (mem_Ico.mp hj).2
      have := h.bal
      rw [sum_outs pub.n0, e1, e2, vw, v64 (by omega), v64 (by omega)]
      omega
  · rw [add64_iff, vo 0 pub.n0, vf, vw]; omega
  · rw [le_iff _ _ (by rw [vc]; omega), vf, vc]; exact fc
  · rw [le_iff _ _ (by rw [vw]; omega), vc, vw]; exact cw
  · rw [le_iff _ _ (by rw [vl]; omega), vl, v64 (by omega)]; exact la

theorem rows_complete (pub : Pub K x) {w : P.Wit} (h : Par.Rel x q w) (ks : Idle P w x.f.sd.n) : ∃ b, Rows Φ K x q b :=
  (rows_complete' pub h ks).imp fun _ h => h.1

/-- The rows have a solution if and only if the relation has a witness in range. -/
theorem rows_iff_form (pub : Pub K x) : (∃ b, Rows Φ K x q b) ↔ ∃ w, Par.Rel x q w ∧ Idle P w x.f.sd.n :=
  ⟨fun ⟨_, h⟩ => ⟨_, rows_sound pub h⟩, fun ⟨_, h, ks⟩ => rows_complete pub h ks⟩
end BindingLedger.Gate
