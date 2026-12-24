import Proof.Model.Events
import Proof.Model.X86.Aes
import Proof.Model.X86.WideOps

/-!
# What straight-line code computes in registers of 512 bits

`wide_state` is the general registers, the whole vector registers, the zero flag where it is known,
the memory and the events. An instruction of the class `wide_class` is one of the few operations
`wide_operation`, and `wide_step` is the function of the state that it computes.
`Proof/Model/X86/Execute.lean` takes it as the meaning of the instruction.
-/

namespace FrodoAsm.X86

open trace_event

/-! ## More functions of lanes and of words -/

/-- The conjunction of the complement of `x` and `y`. -/
def pandn (x y : BitVec 128) : BitVec 128 := ~~~x &&& y

/-- The disjunction. -/
def por (x y : BitVec 128) : BitVec 128 := x ||| y

/-- The bytes of `x` that the bytes of `ix` select, and zero where one has its top bit set. -/
def pshufb (x ix : BitVec 128) : BitVec 128 :=
  of_lanes 16 fun j =>
    let c := (bits_at ix (8 * j) 8 : BitVec 8).toNat
    if c < 128 then (bits_at x (8 * (c % 16)) 8 : BitVec 8) else 0#8

/-- The 64-bit fields shifted left. -/
def psllq (k : Nat) (x : BitVec 128) : BitVec 128 :=
  move_elements 64 .up (fun _ => k) x

/-- The 64-bit fields shifted right. -/
def psrlq (k : Nat) (x : BitVec 128) : BitVec 128 :=
  move_elements 64 .down (fun _ => k) x

/-- The exclusive or. -/
def pxor (x y : BitVec 128) : BitVec 128 := x ^^^ y

/-- The 64 bits from bit `p` of `x` below those of `y`. -/
def punpckqdq (p : Nat) (x y : BitVec 128) : BitVec 128 :=
  glue (bits_at y p 64 : BitVec 64) (bits_at x p 64 : BitVec 64)

/-- The low 16 bits of the products of the 16-bit fields. -/
def pmullw (x y : BitVec 128) : BitVec 128 :=
  both8 ((· * ·) : BitVec 16 → BitVec 16 → BitVec 16) x y

/-- The 16-bit fields shifted left. -/
def psllw (k : Nat) (x : BitVec 128) : BitVec 128 :=
  move_elements 16 .up (fun _ => k) x

/-- The 16-bit fields shifted right. -/
def psrlw (k : Nat) (x : BitVec 128) : BitVec 128 :=
  move_elements 16 .down (fun _ => k) x

/-- The 16-bit fields shifted right with copies of their top bits. -/
def psraw (k : Nat) (x : BitVec 128) : BitVec 128 :=
  move_elements 16 .down_signed (fun _ => k) x

/-- The sums of the 32-bit fields of `d` and of `pmaddwd x y`. -/
def pdpwssd (d x y : BitVec 128) : BitVec 128 := paddd d (pmaddwd x y)

/-- The low `n` bits of a lane in each field of `n` bits. -/
def pdup (n : Nat) (x : BitVec 128) : BitVec 128 := replicate_to (zero_ext x : BitVec n)

/-- The low `n` bits of a lane under zeros. -/
def plow (n : Nat) (x : BitVec 128) : BitVec 128 := zero_ext (zero_ext x : BitVec n)

/-- `x` with the low 64 bits of `y` as its 64-bit field `k`. -/
def pinsrq (k : Nat) (x y : BitVec 128) : BitVec 128 :=
  put_bits x (64 * k) 64 (zero_ext y : BitVec 64)

/-- Lane `k` of a register in lane 0. -/
def wextract (k : Nat) (x : BitVec 512) : BitVec 512 := wjoin V128 fun _ => zlane x k

/-- The two low lanes of `x`, with lane 0 of `y` as lane `k`. -/
def winsert (k : Nat) (x y : BitVec 512) : BitVec 512 :=
  wjoin V256 fun l => if l = k then zlane y 0 else zlane x l

/-- Lane 0 or 1 of `x` below lane 0 or 1 of `y`, as bits 0 and 1 of `imm` select. -/
def wshuf256 (imm : BitVec 8) (x y : BitVec 512) : BitVec 512 :=
  wjoin V256 fun l => if l = 0 then zlane x (imm.toNat % 2) else zlane y (imm.toNat / 2 % 2)

/-- The 32-bit fields of `y` where the bit of `m` is set, and of `x` where it is clear. -/
def pblendd (m : BitVec 4) (x y : BitVec 128) : BitVec 128 :=
  of_lanes 4 fun j => (bits_at (if m.getLsbD j then y else x) (32 * j) 32 : BitVec 32)

/-- `pblendd` of two lanes, each under its half of `imm`. -/
def wblendd (imm : BitVec 8) (x y : BitVec 512) : BitVec 512 :=
  wjoin V256 fun l => pblendd (bits_at imm (4 * l) 4) (zlane x l) (zlane y l)

/-- The lane that four bits of the immediate of `VPERM2I128` select. The low two count through the
two lanes of `x` and then the two of `y`, and the top one selects zero. -/
def perm2_lane (od : BitVec 4) (x y : BitVec 512) : BitVec 128 :=
  if od.toNat < 8 then zlane (if od.toNat % 4 < 2 then x else y) (od.toNat % 2) else 0#128

/-- The two lanes that the two halves of `imm` select. -/
def wperm2 (imm : BitVec 8) (x y : BitVec 512) : BitVec 512 :=
  wjoin V256 fun l => perm2_lane (bits_at imm (4 * l) 4) x y

/-- The low 16 bits of each 32-bit field, in the low 256 bits. -/
def wmovdw (x : BitVec 512) : BitVec 512 :=
  zero_ext (each16 (zero_ext : BitVec 32 → BitVec 16) x : BitVec 256)

/-- The low 32 bits of a word under zeros. -/
def low32 (x : BitVec 64) : BitVec 64 := (x.setWidth 32).setWidth 64

/-! ## The state and the operations -/

/-- The address of a memory operand at the registers `r`: a base and a displacement, or a base, a
scaled index and a displacement. -/
def mem_address (r : BitVec 4 → BitVec 64) : address_form → BitVec 64
  | Ea b none disp => r b + disp
  | Ea b (some (i, k)) disp => r b + (BitVec.ofNat 64 (2 ^ k.toNat) * r i + disp)

/-- The general registers, the vector registers, the zero flag where it is known, the memory and
the events, the latest first. -/
structure wide_state where
  /-- The general registers. -/
  regs : BitVec 4 → BitVec 64
  /-- The vector registers. -/
  zmm : BitVec 5 → BitVec 512
  /-- The zero flag where it is known. -/
  zf : Option Bool
  /-- The memory. -/
  mem : Memory
  /-- The events, the latest first. -/
  ev : List trace_event

/-- The last source of a vector instruction: a register, memory of 128 bits or more under zeros,
a smaller word of memory in every field of its width, or a general register under zeros. -/
def wide_source (r : BitVec 4 → BitVec 64) (z : BitVec 5 → BitVec 512) (m : Memory) :
    operand → BitVec 512
  | VecReg b _ => z b
  | InMem M512 a => load512 (mem_address r a) m
  | InMem M256 a => zero_ext (load256 (mem_address r a) m)
  | InMem M128 a => zero_ext (load128 (mem_address r a) m)
  | InMem M64 a => replicate_to (load64 (mem_address r a) m)
  | InMem M32 a => replicate_to (load32 (mem_address r a) m)
  | InMem M16 a => replicate_to (load16 (mem_address r a) m)
  | GenReg i _ => zero_ext (r i)
  | _ => 0

/-- The last source of a general instruction: a register, an immediate, or a word of memory. -/
def gpr_source (r : BitVec 4 → BitVec 64) (m : Memory) : operand → BitVec 64
  | GenReg i _ => r i
  | Imm8 i => sign_ext i
  | Imm32 i => sign_ext i
  | Imm64 i => i
  | InMem M64 a => load64 (mem_address r a) m
  | _ => 0

/-- The event of the load of a source. -/
def wide_loads (r : BitVec 4 → BitVec 64) : operand → List trace_event
  | InMem w a => [Loads (mem_address r a) (mem_bits w / 8)]
  | _ => []

/-- The memory after a store of the low bits of a vector register. -/
def wide_store (w : mem_width) (a : BitVec 64) (x : BitVec 512) (m : Memory) : Memory :=
  match w with
  | M512 => store512 a x m
  | M256 => store256 a (zero_ext x) m
  | M128 => store128 a (zlane x 0) m
  | M64 => store64 a (zero_ext (zlane x 0)) m
  | _ => m

/-- What an operation leaves in the zero flag: what it held, a value that is not followed, whether
the result is zero, or whether the two sources are equal. -/
inductive zero_flag where
  | kept | lost | result | equal
  deriving DecidableEq

/-- The zero flag after an operation with the sources `x` and `y` and the result `z`. -/
def zero_flag.after (f : zero_flag) (zf : Option Bool) (x y z : BitVec 64) : Option Bool :=
  match f with
  | .kept => zf
  | .lost => none
  | .result => some (decide (z = 0#64))
  | .equal => some (decide (x = y))

/-- The operations. `d` is the register that is written, `a` one that is read, and `o` the last
source. -/
inductive wide_operation where
  | vec1 (d : BitVec 5) (g : BitVec 512 → BitVec 512) (o : operand)
  | vec2 (d : BitVec 5) (g : BitVec 512 → BitVec 512 → BitVec 512) (a : BitVec 5) (o : operand)
  | vec3 (d : BitVec 5) (g : BitVec 512 → BitVec 512 → BitVec 512 → BitVec 512) (a : BitVec 5)
      (o : operand)
  | vstore (w : mem_width) (e : address_form) (g : BitVec 512 → BitVec 512) (a : BitVec 5)
  | zeroupper
  | gpr1 (d : BitVec 4) (g : BitVec 64 → BitVec 64) (f : zero_flag) (o : operand)
  | gpr2 (d : BitVec 4) (g : BitVec 64 → BitVec 64 → BitVec 64) (f : zero_flag) (a : BitVec 4)
      (o : operand)
  | compare (g : BitVec 64 → BitVec 64 → BitVec 64) (f : zero_flag) (a : BitVec 4) (o : operand)
  | gstore (e : address_form) (a : BitVec 4)
  | lea (d : BitVec 4) (e : address_form)
  | fromvec (d : BitVec 4) (a : BitVec 5)
  | other

/-- The state after an operation. -/
def wide_operation.step (p : wide_operation) (v : wide_state) : wide_state :=
  match p with
  | .vec1 d g o =>
    ⟨v.regs, upd v.zmm d (g (wide_source v.regs v.zmm v.mem o)), v.zf, v.mem,
      wide_loads v.regs o ++ v.ev⟩
  | .vec2 d g a o =>
    ⟨v.regs, upd v.zmm d (g (v.zmm a) (wide_source v.regs v.zmm v.mem o)), v.zf, v.mem,
      wide_loads v.regs o ++ v.ev⟩
  | .vec3 d g a o =>
    ⟨v.regs, upd v.zmm d (g (v.zmm d) (v.zmm a) (wide_source v.regs v.zmm v.mem o)), v.zf, v.mem,
      wide_loads v.regs o ++ v.ev⟩
  | .vstore w e g a =>
    ⟨v.regs, v.zmm, v.zf, wide_store w (mem_address v.regs e) (g (v.zmm a)) v.mem,
      Stores (mem_address v.regs e) (mem_bits w / 8) :: v.ev⟩
  | .zeroupper =>
    ⟨v.regs, fun r => if r.toNat < 16 then wlow V128 (v.zmm r) else v.zmm r, v.zf, v.mem, v.ev⟩
  | .gpr1 d g f o =>
    ⟨upd v.regs d (g (gpr_source v.regs v.mem o)), v.zmm,
      f.after v.zf 0#64 0#64 (g (gpr_source v.regs v.mem o)), v.mem, wide_loads v.regs o ++ v.ev⟩
  | .gpr2 d g f a o =>
    ⟨upd v.regs d (g (v.regs a) (gpr_source v.regs v.mem o)), v.zmm,
      f.after v.zf (v.regs a) (gpr_source v.regs v.mem o)
        (g (v.regs a) (gpr_source v.regs v.mem o)), v.mem, wide_loads v.regs o ++ v.ev⟩
  | .compare g f a o =>
    ⟨v.regs, v.zmm, f.after v.zf (v.regs a) (gpr_source v.regs v.mem o)
      (g (v.regs a) (gpr_source v.regs v.mem o)), v.mem, wide_loads v.regs o ++ v.ev⟩
  | .gstore e a =>
    ⟨v.regs, v.zmm, v.zf, store64 (mem_address v.regs e) (v.regs a) v.mem,
      Stores (mem_address v.regs e) 8 :: v.ev⟩
  | .lea d e => ⟨upd v.regs d (mem_address v.regs e), v.zmm, v.zf, v.mem, v.ev⟩
  | .fromvec d a => ⟨upd v.regs d (zero_ext (zlane (v.zmm a) 0)), v.zmm, v.zf, v.mem, v.ev⟩
  | .other => v

/-! ## The operation of an instruction -/

/-- The operation of an instruction of the class. -/
def wide_op : instruction → wide_operation
  | VAESENC (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz aesenc) a o
  | VAESENCLAST (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz aesenclast) a o
  | VPADDW (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz paddw) a o
  | VPCMPGTW (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz pcmpgtw) a o
  | VPMULLW (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz pmullw) a o
  | VPROLVQ (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz prolvq) a o
  | VPSLLVQ (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz psllvq) a o
  | VPSRLVQ (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz psrlvq) a o
  | VPBLENDD (VecReg d _) (VecReg a _) o (Imm8 i) =>
    .vec2 d (wblendd i) a o
  | VPERM2I128 (VecReg d _) (VecReg a _) o (Imm8 i) =>
    .vec2 d (wperm2 i) a o
  | VPSUBW (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz psubw) a o
  | VPUNPCKHDQ (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz (punpckdq 64)) a o
  | VPUNPCKHQDQ (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz (punpckqdq 64)) a o
  | VPUNPCKHWD (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz (punpckwd 64)) a o
  | VPUNPCKLDQ (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz (punpckdq 0)) a o
  | VPUNPCKLQDQ (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz (punpckqdq 0)) a o
  | VPUNPCKLWD (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz (punpckwd 0)) a o
  | VPXOR (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz pxor) a o
  | VPXORQ (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz pxor) a o
  | VPROLQ (VecReg d sz) o (Imm8 i) => .vec1 d (wmap1 sz (prolq (i.toNat % 64))) o
  | VPSLLD (VecReg d sz) o (Imm8 i) => .vec1 d (wmap1 sz (pslld i.toNat)) o
  | VPSLLW (VecReg d sz) o (Imm8 i) => .vec1 d (wmap1 sz (psllw i.toNat)) o
  | VPSRAW (VecReg d sz) o (Imm8 i) => .vec1 d (wmap1 sz (psraw i.toNat)) o
  | VPSRLD (VecReg d sz) o (Imm8 i) => .vec1 d (wmap1 sz (psrld i.toNat)) o
  | VPSRLW (VecReg d sz) o (Imm8 i) => .vec1 d (wmap1 sz (psrlw i.toNat)) o
  | VPANDN (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz pandn) a o
  | VPOR (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz por) a o
  | VPSHUFB (VecReg d sz) (VecReg a _) o =>
    .vec2 d (wmap2 sz pshufb) a o
  | VPSLLQ (VecReg d sz) o (Imm8 i) => .vec1 d (wmap1 sz (psllq i.toNat)) o
  | VPSRLQ (VecReg d sz) o (Imm8 i) => .vec1 d (wmap1 sz (psrlq i.toNat)) o
  | VPSHUFD (VecReg d sz) o (Imm8 i) => .vec1 d (wmap1 sz (pshufd i)) o
  | VPDPWSSD (VecReg d sz) (VecReg a _) o =>
    .vec3 d (wmap3 sz pdpwssd) a o
  | VPTERNLOGQ (VecReg d sz) (VecReg a _) o (Imm8 i) =>
    .vec3 d (wmap3 sz (truth_table i)) a o
  | VPERMI2W (VecReg d _) (VecReg a _) o => .vec3 d permi2w a o
  | VSHUFI64X2 (VecReg d V512) (VecReg a _) o (Imm8 i) =>
    .vec2 d (shufi64x2 i) a o
  | VSHUFI64X2 (VecReg d V256) (VecReg a _) o (Imm8 i) =>
    .vec2 d (wshuf256 i) a o
  | VINSERTI128 (VecReg d _) (VecReg a _) o (Imm8 i) =>
    .vec2 d (winsert (i.toNat % 2)) a o
  | VPINSRQ (VecReg d _) (VecReg a _) o (Imm8 i) =>
    .vec2 d (wmap2 V128 (pinsrq (i.toNat % 2))) a o
  | VEXTRACTI128 (VecReg d _) o (Imm8 i) => .vec1 d (wextract (i.toNat % 2)) o
  | VEXTRACTI128 (InMem w e) (VecReg a _) (Imm8 i) =>
    .vstore w e (wextract (i.toNat % 2)) a
  | VEXTRACTI32X4 (VecReg d _) (VecReg a sa) (Imm8 i) =>
    .vec1 d (wextract (i.toNat % wlanes sa)) (VecReg a sa)
  | VEXTRACTI32X4 (InMem w e) (VecReg a sa) (Imm8 i) =>
    .vstore w e (wextract (i.toNat % wlanes sa)) a
  | VPMOVDW (VecReg d _) o => .vec1 d wmovdw o
  | VMOVDQA (VecReg d sz) o => .vec1 d (wlow sz) o
  | VMOVDQA64 (VecReg d sz) o => .vec1 d (wlow sz) o
  | VMOVDQU (VecReg d sz) o => .vec1 d (wlow sz) o
  | VMOVDQU (InMem w e) (VecReg a _) => .vstore w e id a
  | VMOVDQU64 (VecReg d sz) o => .vec1 d (wlow sz) o
  | VMOVDQU64 (InMem w e) (VecReg a _) => .vstore w e id a
  | VMOVD (VecReg d _) o => .vec1 d (wmap1 V128 (plow 32)) o
  | VMOVQ (VecReg d _) o => .vec1 d (wmap1 V128 (plow 64)) o
  | VMOVQ (InMem w e) (VecReg a _) => .vstore w e id a
  | VMOVQ (GenReg d _) (VecReg a _) => .fromvec d a
  | VPBROADCASTW (VecReg d sz) o => .vec1 d (wdup sz (pdup 16)) o
  | VPBROADCASTD (VecReg d sz) o => .vec1 d (wdup sz (pdup 32)) o
  | VPBROADCASTQ (VecReg d sz) o => .vec1 d (wdup sz (pdup 64)) o
  | VBROADCASTI128 (VecReg d sz) o => .vec1 d (wdup sz id) o
  | VBROADCASTI32X4 (VecReg d sz) o => .vec1 d (wdup sz id) o
  | VZEROUPPER => .zeroupper
  | MOV (GenReg d G64) o => .gpr1 d id .kept o
  | MOV (GenReg d G32) o => .gpr1 d low32 .kept o
  | MOV (InMem _ e) (GenReg a _) => .gstore e a
  | LEA (GenReg d _) e => .lea d e
  | ADD (GenReg d _) o => .gpr2 d (fun x y => x + y) .result d o
  | SUB (GenReg d G64) o => .gpr2 d (fun x y => x - y) .equal d o
  | SUB (GenReg d G32) o => .gpr2 d (fun x y => low32 (x - y)) .result d o
  | AND (GenReg d _) o => .gpr2 d (fun x y => x &&& y) .result d o
  | XOR (GenReg d G64) o => .gpr2 d (fun x y => x ^^^ y) .lost d o
  | XOR (GenReg d G32) _ => .gpr1 d id .lost (Imm64 0#64)
  | ANDN (GenReg d _) (GenReg a _) o => .gpr2 d (fun x y => ~~~x &&& y) .lost a o
  | IMUL (GenReg d _) o => .gpr2 d (fun x y => x * y) .lost d o
  | CMP (GenReg a _) o => .compare (fun x y => x - y) .equal a o
  | SHL (GenReg d s) (Imm8 i) =>
    .gpr1 d (fun x => x <<< (i.toNat % 64)) .lost (GenReg d s)
  | SHR (GenReg d s) (Imm8 i) =>
    .gpr1 d (fun x => x >>> (i.toNat % 64)) .lost (GenReg d s)
  | SAR (GenReg d s) (Imm8 i) =>
    .gpr1 d (fun x => x.sshiftRight (i.toNat % 64)) .lost (GenReg d s)
  | RORX (GenReg d _) o (Imm8 i) => .gpr1 d (fun x => BitVec.rotateRight x (i.toNat % 64)) .kept o
  | _ => .other

/-- The last sources of a general instruction of 64 bits: a register, an immediate, or a word in
memory. -/
def mem_sourced : operand → Bool
  | GenReg _ G64 | Imm8 _ | Imm32 _ | Imm64 _ | InMem M64 _ => true
  | _ => false

/-- The last sources of a vector instruction of the length `sz`: a register or memory of that
length. -/
def wide_sourced (sz : vec_width) : operand → Bool
  | VecReg _ s => s == sz
  | InMem w _ => w == vec_mem_width sz
  | _ => false

/-- The sources of an element of the size `w`: the low lane of a vector register where `x` is
true, memory, or a general register of 32 or 64 bits. -/
def element_sourced (x : Bool) (w : mem_width) : operand → Bool
  | VecReg _ s => x && s == V128
  | InMem u _ => u == w
  | GenReg _ s => s == G64 && w == M64 || s == G32 && w == M32
  | _ => false

/-- A register and a source of its length, which `p` takes. -/
def class2 (p : vec_width → Bool) : operand → operand → Bool
  | VecReg _ sz, o => p sz && wide_sourced sz o
  | _, _ => false

/-- Two registers and a source of one length, which `p` takes. -/
def class3 (p : vec_width → Bool) : operand → operand → operand → Bool
  | VecReg _ sz, VecReg _ sa, o =>
    p sz && sa == sz && wide_sourced sz o
  | _, _, _ => false

/-- A vector register of a length that `p` takes. -/
def is_vector (p : vec_width → Bool) : operand → Bool
  | VecReg _ sz => p sz
  | _ => false

/-- A general register of the size `s`. -/
def is_general (s : gpr_width) : operand → Bool
  | GenReg _ t => t == s
  | _ => false

/-- Memory of the size `w`. -/
def is_memory (w : mem_width) : operand → Bool
  | InMem u _ => u == w
  | _ => false

/-- An immediate of eight bits. -/
def is_byte : operand → Bool
  | Imm8 _ => true
  | _ => false

/-- Every length. -/
def any_length (_ : vec_width) : Bool := true

/-- The class of instructions. -/
def wide_class : instruction → Bool
  | VAESENC d a o => class3 any_length d a o
  | VAESENCLAST d a o => class3 any_length d a o
  | VPADDW d a o => class3 any_length d a o
  | VPCMPGTW d a o => class3 any_length d a o
  | VPMULLW d a o => class3 (· == V256) d a o
  | VPROLVQ d a o => class3 any_length d a o
  | VPSLLVQ d a o => class3 any_length d a o
  | VPSRLVQ d a o => class3 any_length d a o
  | VPBLENDD d a o i => is_byte i && class3 (· == V256) d a o
  | VPERM2I128 d a o i => is_byte i && class3 (· == V256) d a o
  | VPSUBW d a o => class3 (· != V128) d a o
  | VPUNPCKHDQ d a o => class3 any_length d a o
  | VPUNPCKHQDQ d a o => class3 any_length d a o
  | VPUNPCKHWD d a o => class3 any_length d a o
  | VPUNPCKLDQ d a o => class3 any_length d a o
  | VPUNPCKLQDQ d a o => class3 (· != V128) d a o
  | VPUNPCKLWD d a o => class3 any_length d a o
  | VPXOR d a o => class3 (· != V512) d a o
  | VPXORQ d a o => class3 any_length d a o
  | VPROLQ d o i => is_byte i && class2 any_length d o
  | VPSLLD d o i => is_byte i && class2 (· != V128) d o
  | VPSLLW d o i => is_byte i && class2 (· == V256) d o
  | VPSRAW d o i => is_byte i && class2 (· == V256) d o
  | VPSRLD d o i => is_byte i && class2 (· != V128) d o
  | VPSRLW d o i => is_byte i && class2 (· == V256) d o
  | VPANDN d a o => class3 (· == V256) d a o
  | VPOR d a o => class3 (· == V256) d a o
  | VPSHUFB d a o => class3 (· == V256) d a o
  | VPSLLQ d o i => is_byte i && class2 (· == V256) d o
  | VPSRLQ d o i => is_byte i && class2 (· == V256) d o
  | VPSHUFD d o i => is_byte i && class2 any_length d o
  | VPDPWSSD d a o => class3 any_length d a o
  | VPTERNLOGQ d a o i => is_byte i && class3 any_length d a o
  | VPERMI2W d a o => class3 (· == V512) d a o
  | VSHUFI64X2 d a o i => is_byte i && class3 (· != V128) d a o
  | VINSERTI128 d a o i =>
    is_byte i && is_vector (· == V256) d && is_vector (· == V256) a &&
      wide_sourced V128 o
  | VPINSRQ d a o i =>
    is_byte i && is_vector (· == V128) d && is_vector (· == V128) a &&
      element_sourced false M64 o
  | VEXTRACTI128 o a i =>
    is_byte i && is_vector (· == V256) a && wide_sourced V128 o
  | VEXTRACTI32X4 o a i =>
    is_byte i && is_vector (· != V128) a && wide_sourced V128 o
  | VPMOVDW d a => is_vector (· == V256) d && is_vector (· == V512) a
  | VMOVDQA d a => class3 (· == V128) d a a
  | VMOVDQA64 d a => class3 any_length d a a
  | VMOVDQU d o => class2 (· != V512) d o || class2 (· != V512) o d
  | VMOVDQU64 d o => class2 any_length d o || class2 any_length o d
  | VMOVD d o => is_vector (· == V128) d && element_sourced false M32 o
  | VMOVQ d o =>
    is_vector (· == V128) d && element_sourced false M64 o ||
      is_vector (· == V128) o && is_memory M64 d ||
      is_vector (· == V128) o && is_general G64 d
  | VPBROADCASTW d o => is_vector (· == V256) d && is_memory M16 o
  | VPBROADCASTD d o => is_vector (· != V128) d && element_sourced false M32 o
  | VPBROADCASTQ d o => is_vector (fun sz => element_sourced (sz == V256) M64 o) d
  | VBROADCASTI128 d o => is_vector (· == V256) d && is_memory M128 o
  | VBROADCASTI32X4 d o => is_vector (· != V128) d && is_memory M128 o
  | VZEROUPPER => true
  | MOV d o =>
    is_general G64 d && mem_sourced o || is_memory M64 d && is_general G64 o ||
      is_general G32 d && (is_general G32 o || o matches Imm32 _)
  | LEA d _ => is_general G64 d
  | ADD d o => is_general G64 d && mem_sourced o
  | SUB d o => is_general G64 d && mem_sourced o || is_general G32 d && is_byte o
  | AND d o => is_general G64 d && mem_sourced o
  | XOR d o => is_general G64 d && mem_sourced o || is_general G32 d && o == d
  | ANDN d a o => is_general G64 d && is_general G64 a && mem_sourced o
  | IMUL d o => is_general G64 d && mem_sourced o
  | CMP d o => is_general G64 d && mem_sourced o
  | SHL d i => is_byte i && is_general G64 d
  | SHR d i => is_byte i && is_general G64 d
  | SAR d i => is_byte i && is_general G64 d
  | RORX d o i => is_byte i && is_general G64 d && mem_sourced o
  | _ => false

/-- The state after an instruction of the class. -/
def wide_step (i : instruction) (v : wide_state) : wide_state := (wide_op i).step v

/-- The state after a list of instructions. -/
def wide_run : List instruction → wide_state → wide_state
  | [], v => v
  | i :: is, v => wide_run is (wide_step i v)

/-- A run of two lists is a run of the first and then of the second. -/
theorem wide_run_append (is js : List instruction) (v : wide_state) :
    wide_run (is ++ js) v = wide_run js (wide_run is v) := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih => exact ih (wide_step i v)

end FrodoAsm.X86
