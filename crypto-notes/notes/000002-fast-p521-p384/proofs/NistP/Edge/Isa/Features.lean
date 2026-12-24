import Isa.Instr
/-!
# What a processor reports, and what an instruction needs

The bits are those of the vendors' manuals.  `test/` compares them with the compilers' headers, and the needs of the
instructions with two assemblers and with processors.
-/
namespace NistP.Edge.Isa
open Isa.Core Isa.X86

/-- The answers of CPUID (leaf, subleaf, register: eax, ebx, ecx, edx) and the register XCR0. -/
structure Cpu where
  id : Nat → Nat → Nat → UInt32
  xcr0 : UInt64

/-- The leaf and the subleaf exist, and the bit is set. -/
def Cpu.bit (c : Cpu) (leaf sub reg i : Nat) : Prop :=
  leaf ≤ (c.id (leaf &&& 0x80000000) 0 0).toNat ∧ sub ≤ (c.id leaf 0 0).toNat ∧ (c.id leaf sub reg).toNat.testBit i

/-- The leaves in use that have no subleaves. -/
def plainLeaves : List Nat := [0, 1, 0x80000000, 0x80000001, 0x8000001a]

/-- XGETBV may run. -/
def Cpu.osxsave (c : Cpu) : Prop := c.bit 1 0 2 27

inductive Feature where
  | movbe | popcnt | lzcnt | bmi1 | bmi2 | adx | avx | avx2 | fma
  | avx512f | avx512dq | avx512bw | avx512vl | ifma | vbmi | vbmi2 | gfni | avxifma | prfchw
  deriving DecidableEq, Repr

/-- Subleaf 1 for AVX-IFMA, else 0. -/
def Feature.sub : Feature → Nat
  | .avxifma => 1
  | _ => 0

/-- Leaf, register and bit; the parts of the state that the system has to save (bits of XCR0). -/
def Feature.place : Feature → Nat × Nat × Nat × List Nat
  | .movbe => (1, 2, 22, []) | .popcnt => (1, 2, 23, []) | .lzcnt => (0x80000001, 2, 5, []) | .prfchw => (0x80000001, 2, 8, [])
  | .bmi1 => (7, 1, 3, []) | .bmi2 => (7, 1, 8, []) | .adx => (7, 1, 19, []) | .gfni => (7, 2, 8, [])
  | .avx => (1, 2, 28, [1, 2]) | .avx2 => (7, 1, 5, [1, 2]) | .fma => (1, 2, 12, [1, 2]) | .avxifma => (7, 0, 23, [1, 2])
  | .avx512f => (7, 1, 16, [1, 2, 5, 6, 7]) | .avx512dq => (7, 1, 17, [1, 2, 5, 6, 7])
  | .avx512bw => (7, 1, 30, [1, 2, 5, 6, 7]) | .avx512vl => (7, 1, 31, [1, 2, 5, 6, 7])
  | .ifma => (7, 1, 21, [1, 2, 5, 6, 7]) | .vbmi => (7, 2, 1, [1, 2, 5, 6, 7]) | .vbmi2 => (7, 2, 6, [1, 2, 5, 6, 7])

def Cpu.has (c : Cpu) (f : Feature) : Prop :=
  c.bit f.place.1 f.sub f.place.2.1 f.place.2.2.1 ∧ ∀ i ∈ f.place.2.2.2, c.osxsave ∧ c.xcr0.toNat.testBit i

/-- Beyond what every x86-64 processor has. -/
def scalarNeeds : SMn → Option (List Feature)
  | .movbe => some [.movbe] | .popcnt => some [.popcnt] | .lzcnt => some [.lzcnt]
  | .adcx | .adox => some [.adx]
  | .andn | .blsi | .blsr | .blsmsk | .tzcnt => some [.bmi1]
  | .mulx | .shlx | .shrx | .sarx | .rorx | .bzhi | .pdep | .pext => some [.bmi2]
  | .jcc _ | .cmov _ | .set _ => some []
  | m => if [.nop, .ud, .lfence, .fwait, .mov, .movzx, .movsx, .lea, .xchg, .bswap, .cqo, .cdq, .add, .adc, .sub, .sbb, .cmp, .neg, .inc, .dec, .and, .or,
      .xor, .not, .test, .mul, .imul, .shl, .shr, .sar, .rol, .ror, .rcl, .rcr, .shld, .shrd, .bt, .bts, .btr, .btc, .clc, .stc, .cmc,
      .repStosq, .push, .pop, .leave, .call, .ret, .jmp].contains m then some [] else none

/-- SSE2 at most. -/
def plain : List VMn :=
  [.movdqa, .movdqu, .movaps, .movups, .movq, .movd, .pxor, .pand, .pandn, .por, .xorps,
   .prefetcht0, .prefetcht1, .prefetcht2, .prefetchnta, .ldmxcsr, .stmxcsr]

/-- With an encoding in AVX or AVX2. -/
def vex : List VMn :=
  [.vzeroupper, .vzeroall, .vldmxcsr, .vstmxcsr, .vmovdqa, .vmovdqu, .vmovapd, .vmovaps, .vmovupd, .vmovups,
   .vmovq, .vmovd, .vmovsd, .vmovhps, .vmovhpd, .vmovlps, .vmovlpd, .vmovhlps, .vmovlhps, .vmovddup, .vmovshdup, .vmovsldup,
   .vpinsrb, .vpinsrw, .vpinsrd, .vpinsrq, .vpextrb, .vpextrw, .vpextrd, .vpextrq,
   .vpbroadcastb, .vpbroadcastw, .vpbroadcastd, .vpbroadcastq, .vbroadcastsd, .vbroadcastss,
   .vbroadcasti128, .vbroadcastf128, .vinserti128, .vinsertf128, .vextracti128, .vextractf128,
   .vpaddb, .vpaddw, .vpaddd, .vpaddq, .vpsubb, .vpsubw, .vpsubd, .vpsubq, .vpaddusb, .vpsubusb, .vpminub, .vpmaxub,
   .vpminud, .vpmaxud, .vpminsd, .vpmaxsd, .vpackuswb, .vpackusdw, .vpsignb, .vpsignw, .vpsignd, .vpabsd,
   .vpmuludq, .vpmuldq, .vpmulld, .vpand, .vpandn, .vpor, .vpxor, .vandpd, .vandnpd, .vorpd, .vxorpd, .vandps, .vandnps,
   .vorps, .vxorps, .vpsllw, .vpslld, .vpsllq, .vpsrlw, .vpsrld, .vpsrlq, .vpsraw, .vpsrad, .vpsllvd, .vpsllvq, .vpsrlvd,
   .vpsrlvq, .vpsravd, .vpslldq, .vpsrldq, .vpcmpeqb, .vpcmpeqw, .vpcmpeqd, .vpcmpeqq, .vpcmpgtb, .vpcmpgtw, .vpcmpgtd,
   .vpcmpgtq, .vptest, .vtestpd, .vtestps, .vpmovmskb, .vmovmskpd, .vmovmskps,
   .vpmovzxbw, .vpmovzxbd, .vpmovzxbq, .vpmovzxwd, .vpmovzxwq, .vpmovzxdq, .vpmovsxbw, .vpmovsxbd, .vpmovsxbq, .vpmovsxwd,
   .vpmovsxwq, .vpmovsxdq, .vpblendd, .vpblendw, .vblendpd, .vblendps, .vpblendvb, .vblendvpd, .vblendvps,
   .vpunpcklbw, .vpunpckhbw, .vpunpcklwd, .vpunpckhwd, .vpunpckldq, .vpunpckhdq, .vpunpcklqdq, .vpunpckhqdq, .vunpcklpd,
   .vunpckhpd, .vunpcklps, .vunpckhps, .vpshufb, .vpshufd, .vshufpd, .vshufps, .vpermilpd, .vpermilps, .vpalignr,
   .vperm2i128, .vperm2f128, .vpermd, .vpermq, .vpermps, .vpermpd, .vaddpd, .vsubpd, .vmulpd, .vaddsd, .vsubsd, .vmulsd,
   .vpabsb, .vpmaxsw, .vpacksswb]

/-- With an encoding in FMA. -/
def fused : List VMn :=
  [.vfmadd132pd, .vfmadd213pd, .vfmadd231pd, .vfmsub132pd, .vfmsub213pd, .vfmsub231pd, .vfnmadd132pd, .vfnmadd213pd,
   .vfnmadd231pd, .vfnmsub132pd, .vfnmsub213pd, .vfnmsub231pd, .vfmadd132sd, .vfmadd213sd, .vfmadd231sd, .vfmsub132sd,
   .vfmsub213sd, .vfmsub231sd, .vfnmadd132sd, .vfnmadd213sd, .vfnmadd231sd, .vfnmsub132sd, .vfnmsub213sd, .vfnmsub231sd]

/-- In AVX-512 F, DQ, BW or VL only. -/
def wide : List VMn :=
  [.kandb, .kandw, .kandd, .kandq, .kandnb, .kandnw, .kandnd, .kandnq, .korb, .korw, .kord, .korq, .kxorb, .kxorw, .kxord,
   .kxorq, .kxnorb, .kxnorw, .kxnord, .kxnorq, .knotb, .knotw, .knotd, .knotq, .kmovb, .kmovw, .kmovd, .kmovq, .kshiftlb,
   .kshiftlw, .kshiftld, .kshiftlq, .kshiftrb, .kshiftrw, .kshiftrd, .kshiftrq, .kortestb, .kortestw, .kortestd, .kortestq,
   .vmovdqa32, .vmovdqa64, .vmovdqu8, .vmovdqu16, .vmovdqu32, .vmovdqu64,
   .vbroadcasti32x4, .vbroadcastf32x4, .vbroadcasti64x2, .vbroadcastf64x2, .vbroadcasti64x4, .vbroadcastf64x4,
   .vinserti32x4, .vinsertf32x4, .vinserti64x2, .vinsertf64x2, .vinserti64x4, .vinsertf64x4,
   .vextracti32x4, .vextractf32x4, .vextracti64x2, .vextractf64x2, .vextracti64x4, .vextractf64x4,
   .vpminuq, .vpmaxuq, .vpminsq, .vpmaxsq, .vpabsq, .vpmullq, .vpandd, .vpandq, .vpandnd, .vpandnq, .vpord, .vporq, .vpxord,
   .vpxorq, .vpternlogd, .vpternlogq, .vpsraq, .vpsravq, .vprolq, .vprorq, .vprolvq, .vprorvq,
   .vpcmpb, .vpcmpw, .vpcmpd, .vpcmpq, .vpcmpub, .vpcmpuw, .vpcmpud, .vpcmpuq,
   .vptestmb, .vptestmw, .vptestmd, .vptestmq, .vptestnmb, .vptestnmw, .vptestnmd, .vptestnmq,
   .vpmovb2m, .vpmovw2m, .vpmovd2m, .vpmovq2m, .vpmovm2b, .vpmovm2w, .vpmovm2d, .vpmovm2q,
   .vpblendmb, .vpblendmw, .vpblendmd, .vpblendmq, .vblendmpd, .vblendmps, .valignd, .valignq,
   .vshufi64x2, .vshuff64x2, .vshufi32x4, .vshuff32x4, .vpermw, .vpermi2w, .vpermi2d, .vpermi2q, .vpermi2ps, .vpermi2pd,
   .vpermt2w, .vpermt2d, .vpermt2q, .vpermt2ps, .vpermt2pd, .vpexpandq, .vreducepd, .vcvtqq2pd, .vcvtpd2qq]

/-- In AVX-512 with a further extension. -/
def further : List (VMn × Feature) :=
  [(.vpmadd52luq, .ifma), (.vpmadd52huq, .ifma), (.vpermb, .vbmi), (.vpermi2b, .vbmi), (.vpermt2b, .vbmi),
   (.vpmultishiftqb, .vbmi), (.vpshldq, .vbmi2), (.vpshrdq, .vbmi2), (.vpshldvq, .vbmi2), (.vpshrdvq, .vbmi2)]

def avx512 : List Feature := [.avx512f, .avx, .avx2, .avx512dq, .avx512bw, .avx512vl]

/-- Masks, broadcasts, 512 bits, the registers from 16 on, the prefix, and three shapes that AVX2 lacks ask for AVX-512. -/
def asksWide (m : VMn) (i : Instr) : Bool :=
  let imm := i.ops.any (· matches .imm _)
  i.evex || i.mask != 0 || i.zero ||
  i.ops.any (fun | .k _ => true | .v n w => 16 ≤ n || 256 < w | .mem a => a.bcast | _ => false) ||
  ([.vpermq, .vpermpd].contains m && !imm) ||
  ([.vpbroadcastb, .vpbroadcastw, .vpbroadcastd, .vpbroadcastq].contains m && i.ops.any (· matches .r ..)) ||
  ([.vpsllw, .vpslld, .vpsllq, .vpsrlw, .vpsrld, .vpsrlq, .vpsraw, .vpsrad, .vpslldq, .vpsrldq].contains m && imm &&
    i.ops.any (· matches .mem _))

/-- Features that suffice for the instruction as the assembler encodes it; nothing for one that is not listed. -/
def needs (i : Instr) : Option (List Feature) :=
  if let .s m := i.mn then scalarNeeds m
  else if let .v m := i.mn then
    if i.vex then (if [.vpmadd52luq, .vpmadd52huq].contains m && !asksWide m i then some [.avxifma, .avx] else none) else
    if plain.contains m then some []
    else if m = .prefetchw then some [.prfchw]
    else if wide.contains m then some avx512
    else if vex.contains m then some (if asksWide m i then avx512 else [.avx, .avx2])
    else if fused.contains m then some (.fma :: if asksWide m i then avx512 else [.avx])
    else if m = .vgf2p8affineqb then some (.gfni :: if asksWide m i then avx512 else [.avx])
    else (further.lookup m).map (· :: avx512)
  else none

/-- The processor reports what the instructions of the program need. -/
def Cpu.runs (c : Cpu) (p : Program) : Prop := ∀ i ∈ p.code, ∃ l, needs i = some l ∧ ∀ f ∈ l, c.has f

/-- The program computes on double-precision floating point. -/
def doubles (p : Program) : Bool := p.code.any fun i =>
  (List.append fused [.vaddpd, .vsubpd, .vmulpd, .vaddsd, .vsubsd, .vmulsd, .vreducepd, .vcvtqq2pd, .vcvtpd2qq]).any (i.mn == Mn.v ·)

/-- "GenuineIntel" and "AuthenticAMD" in ebx, edx, ecx of leaf 0. -/
def Cpu.vendor (c : Cpu) (v : List Nat) : Prop := [(c.id 0 0 1).toNat, (c.id 0 0 3).toNat, (c.id 0 0 2).toNat] = v
def intel : List Nat := [0x756e6547, 0x49656e69, 0x6c65746e]
def amd : List Nat := [0x68747541, 0x69746e65, 0x444d4163]

/-- What the feature bits promise: ADX, AVX2, AVX512F, IFMA128, IFMA256, IFMA512, AVXIFMA. -/
def backends : List (Nat × List Feature) :=
  let adx := [.movbe, .popcnt, .lzcnt, .bmi1, .bmi2, .adx, .avx, .avx2]
  let wide := .fma :: adx ++ [.avx512f, .avx512dq, .avx512bw, .avx512vl]
  let ifma := wide ++ [.ifma, .vbmi, .vbmi2, .gfni]
  [(1, adx), (2, .fma :: adx), (3, wide), (4, ifma), (5, ifma), (6, ifma), (7, .fma :: adx ++ [.avxifma, .gfni])]

end NistP.Edge.Isa
