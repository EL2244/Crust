import Proof.Sample.Bytes
import Proof.Kem.Table
import Proof.Dsa.Table
import Proof.Dsa.Claims.Pieces
/-! # From the statement on samplers to `Acts` -/
namespace PQ.Sample
open Isa Isa.Core X86 Sym
open Spec.Keccak (little)
open Math.Dsa (digits digit)

def Shape.call (g : Shape) (b al : Nat) (pub : Bool) : Sig where
  a64 := g.a64
  status := true
  params := [.buffer g.room al [(0, 256 * g.entry)] [(0, 256 * g.entry)] [(256 * g.entry, g.room)] pub,
    .buffer (g.block * b + g.over) 1 [(0, g.block * b), (g.block * b, g.block * b + g.over)] [] [] false] ++
    (if g.blocks = 0 then [] else [.const b]) ++ [.word true]

def Shape.Gives (g : Shape) (i o : List Bytes) : Prop :=
  let l := ((digits (8 * g.entry) (little i[0]!) 256).take (little i[3]!) ++ g.accepted i[1]!).take 256
  little o[1]! = l.length ∧ (digits (8 * g.entry) (little o[0]!) 256).take l.length = l

theorem entries_digits (g : Shape) (m : Mem) (a : W) {n : Nat} (h : n ≤ 256) :
    g.entries m a n = (digits (8 * g.entry) (little (m.bytes a (256 * g.entry))) 256).take n := by
  rw [Math.Dsa.digits, ← List.map_take, List.take_range, Nat.min_eq_left h]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  apply Nat.eq_of_testBit_eq
  intro i
  rw [digit, readNat_bit, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Sig.little_number, Sig.number_bit]
  by_cases c : i < 8 * g.entry
  · have : g.entry * (j + 1) ≤ g.entry * 256 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add] at this
    have lt : g.entry * j + i / 8 < 256 * g.entry := by omega
    rw [Nat.mul_assoc, show (8 * (g.entry * j) + i) / 8 = g.entry * j + i / 8 by omega, show (8 * (g.entry * j) + i) % 8 = i % 8 by omega]
    simp [Mem.bytes, List.getD_eq_getElem?_getD, lt, c, BitVec.ofNat_add, BitVec.add_assoc]
  · simp [c]

theorem Samples.acts {p name g} (h : Samples p name g) (tm : g.timed = true) {b al pub} {μ : Meaning} (hs : μ.sig = g.call b al pub)
    (hb : 1 ≤ b ∧ b ≤ max 1 g.blocks ∧ b < 2 ^ 64) (h8 : g.block * b % 8 = 0 ∧ g.over % 8 = 0) (h0 : 0 < g.entry ∧ 0 < g.block)
    (pre : ∀ i, μ.pre i → little i[3]! < 256) (post : ∀ i o, little i[3]! < 256 → g.Gives i o → μ.post i o)
    (φ : List Bytes → List Bool × List Nat)
    (shows : ∀ i, φ (μ.shows i) = (g.pattern i[1]!, if g.known then g.candidates i[1]! else [])) : PQ.Acts p name μ := by
  obtain ⟨e, h1, h3⟩ := h
  refine ⟨e, h1, fun env hl => ?_⟩
  obtain ⟨T, hT⟩ := h3 env hl
  obtain ⟨sig, P0, R0, sh, fl⟩ := μ
  dsimp only at hs pre post shows ⊢
  subst hs
  generalize hn : p.data.length = nD
  let k1 := 32 * g.entry
  let k2 := k1 + g.block * b / 8
  let k3 := k2 + g.over / 8
  let ci := if g.blocks = 0 then 2 else 3
  refine ⟨fun β l s => T ([β (nD + 1), β (nD + 2), β nD, l.headD 0], b,
    (l.tail.getD (((g.call b al pub).contract nD e).pub.idxOf k3) 0).toNat, φ s), fun β x s u L low P px => ?_⟩
  have rm : 256 * g.entry ≤ g.room := Nat.le_add_right ..
  have bp : 0 < g.block * b := Nat.mul_pos h0.2 hb.1
  have ins : (g.call b al pub).ins nD = (Span.cells (nD + 1) (0, 256 * g.entry)).map (·, pub) ++
      ((Span.cells (nD + 2) (0, g.block * b)).map (·, false) ++ ((Span.cells (nD + 2) (g.block * b, g.block * b + g.over)).map (·, false) ++
      [(.reg (g.sig.arg ci), true)])) := by
    by_cases z : g.blocks = 0 <;> simp [Sig.ins, Shape.call, z, ci, Sig.arg, Shape.sig, List.zipIdx]
  have sizes : (g.call b al pub).inSizes = [256 * g.entry, g.block * b, g.over, 8] := by
    by_cases z : g.blocks = 0 <;> simp [Sig.inSizes, Shape.call, z]
  have outs : (g.call b al pub).outs nD = Span.cells (nD + 1) (0, 256 * g.entry) ++ [.reg g.sig.value] := by
    by_cases z : g.blocks = 0 <;> simp [Sig.outs, Shape.call, z, Sig.value, Shape.sig, List.zipIdx] <;> rfl
  have osizes : (g.call b al pub).outSizes = [256 * g.entry, 8] := by
    by_cases z : g.blocks = 0 <;> simp [Sig.outSizes, Shape.call, z]
  have junk : (g.call b al pub).junk nD = Span.cells (nD + 1) (256 * g.entry, g.room) := by
    by_cases z : g.blocks = 0 <;> simp [Sig.junk, Shape.call, z, List.zipIdx, Span.cells]
  have r1 : (⟨nD + 1, 0, g.room, true⟩ : Region) ∈ (g.call b al pub).regions nD := by
    simp [Sig.regions, Shape.call, List.zipIdx, show g.room ≠ 0 by omega]
  have r2 : (⟨nD + 2, 0, g.block * b + g.over, false⟩ : Region) ∈ (g.call b al pub).regions nD := by
    simp [Sig.regions, Shape.call, List.zipIdx, show ¬ (g.block * b = 0) by omega]
  have r0 : g.a64 = false → (⟨nD, 0, 8, false⟩ : Region) ∈ (g.call b al pub).regions nD := fun a => by
    simp [Sig.regions, Shape.call, a]
  subst hn
  have eo : g.out s = β (p.data.length + 1) :=
    (Sig.pre_pointer P (a := (.reg ((g.call b al pub).arg 0), .ptr (p.data.length + 1) 0)) (List.mem_cons_self ..)).trans (BitVec.add_zero _)
  have ei : g.inp s = β (p.data.length + 2) :=
    (Sig.pre_pointer P (a := (.reg ((g.call b al pub).arg 1), .ptr (p.data.length + 2) 0))
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))).trans (BitVec.add_zero _)
  have es : s.reg g.sig.sp = β p.data.length := (Sig.pre_sp P).trans (BitVec.add_zero _)
  have em : g.many s = b := by
    unfold Shape.many
    split
    · omega
    · rename_i z
      have := Sig.pre_pointer P (a := (.reg (g.sig.arg 2), .c (BitVec.ofNat 64 b))) (by simp [Sig.pointers, Shape.call, List.zipIdx, Sig.arg, Shape.sig, z]; rfl)
      rw [show s.reg (g.sig.arg 2) = _ from this, BitVec.toNat_ofNat]; omega
  have l1 : ((Span.cells (p.data.length + 1) (0, 256 * g.entry)).map (·, pub)).length = k1 := by simp only [List.length_map, Sig.cells_length, k1]; omega
  have at3 : ((g.call b al pub).ins p.data.length)[k3]? = some (.reg (g.sig.arg ci), true) := by
    rw [ins, ← List.append_assoc, ← List.append_assoc, List.getElem?_append_right, List.getElem?_singleton, ite_eq_left] <;>
      simp only [List.length_append, List.length_map, Sig.cells_length, k1, k2, k3] <;> omega
  have lt3 : k3 < (g.call b al pub).size := Sig.ins_length (g := g.call b al pub) p.data.length ▸ (List.getElem?_eq_some_iff.1 at3).1
  have ec : g.count s = (x.getD k3 0).toNat := congrArg BitVec.toNat (Sig.pre_in P at3)
  have b0 := Sig.in_span P (o := 0) (n := 256 * g.entry) (k := 0) (A := []) r1 rfl (by omega) (by rw [Nat.zero_add]; exact ins) rfl
  have b1 := Sig.in_span P (o := 0) (n := g.block * b) r2 rfl (by omega) (by rw [Nat.zero_add]; exact ins) l1
  simp only [addr, BitVec.add_zero, List.drop_zero, ← eo, ← ei] at b0 b1
  rw [sizes] at px ⊢
  have i0 : (cut [256 * g.entry, g.block * b, g.over, 8] ((g.call b al pub).words x))[0]! = s.mem.bytes (g.out s) (256 * g.entry) := b0.symm
  have i1 : (cut [256 * g.entry, g.block * b, g.over, 8] ((g.call b al pub).words x))[1]! = g.bytes s := by
    rw [Shape.bytes, em, b1, show k1 = (256 * g.entry + 7) / 8 by simp only [k1]; omega]; rfl
  have i3 : little (cut [256 * g.entry, g.block * b, g.over, 8] ((g.call b al pub).words x))[3]! = g.count s := by
    rw [ec, ← Sig.words_get lt3, ← Sig.getD_drop, ← Sig.little_word, show k3 = (256 * g.entry + 7) / 8 + (g.block * b + 7) / 8 + (g.over + 7) / 8 by
      simp only [k1, k2, k3]; omega, ← List.drop_drop, ← List.drop_drop]; rfl
  generalize cut [256 * g.entry, g.block * b, g.over, 8] ((g.call b al pub).words x) = i at *
  have cnt := pre i px
  have up {r} (h : r ∈ (g.call b al pub).regions p.data.length) : r ∈ ((g.call b al pub).contract p.data.length e).all p := List.mem_append_right _ h
  have lo := low (p.data.length + 1); have li := low (p.data.length + 2); have ls := low p.data.length
  have Q : g.Pre env p e s := by
    refine ⟨P.rip, by omega, by omega, fun a => Sig.pre_mx P a rfl, by rw [eo, ei, es]; omega, ⟨?_, fun a => ?_⟩, fun j d hd => ?_⟩
    · have := L.sep _ (up r1) _ (up r2) rfl (by simp)
      rw [eo, ei, em]; simp only [Apart] at *; omega
    · have := L.sep _ (up r1) _ (up (r0 a)) rfl (by simp)
      rw [eo, es]; simp only [Apart] at *; omega
    · rw [eo]; exact Sig.data_of L P.data r1 (by omega) j d hd
  have bk : g.back s = x.getD ((g.call b al pub).size + (g.call b al pub).saved.length) 0 := Sig.pre_link P rfl
  obtain ⟨n, s', tr, run, Z, safe, tt⟩ := hT s u Q
  have : tr = T ([β (p.data.length + 1), β (p.data.length + 2), β p.data.length,
      x.getD ((g.call b al pub).size + (g.call b al pub).saved.length) 0], b,
      ((((g.call b al pub).contract p.data.length e).pub.map (x.getD · 0)).getD
        (((g.call b al pub).contract p.data.length e).pub.idxOf k3) 0).toNat, φ (sh i)) := by
    rw [tt tm, Sig.pub_get (Sig.pub_in at3), shows, Shape.shown, eo, ei, es, em, ec, bk, i1]
  simp only [List.headD_cons, List.tail_cons, ← this]
  refine ⟨s', _, steps_iff.2 ⟨n, run⟩, Sig.post_of P rfl (Z.rip.trans bk) Z.sp Z.kept fun a => ?_, post _ _ cnt ?_, fun ev hev => ?_⟩
  · by_cases c : Within a (g.out s) g.room
    case neg => exact .inl (Z.mem a c)
    rw [eo, Within] at c
    refine .inr ⟨_, r1, rfl, a.toNat - (β (p.data.length + 1)).toNat, ⟨rfl, Nat.zero_le _, by simp only []; omega⟩, ?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      have := a.isLt
      rw [addr_val (by simp only []; omega)]; simp only []; omega
    · rw [outs, junk]
      by_cases d : a.toNat - (β (p.data.length + 1)).toNat < 256 * g.entry
      · exact List.mem_append_left _ (List.mem_append_left _ (Sig.mem_cells (Nat.zero_le _) d))
      · exact List.mem_append_right _ (Sig.mem_cells (by simp only []; omega) (by simp only []; omega))
  · have o0 := Sig.out_span (β := β) (s' := s') (o := 0) (n := 256 * g.entry) (k := 0) (A := []) rfl (by rw [Nat.zero_add]; exact outs) rfl
    simp only [addr, BitVec.add_zero, List.drop_zero, ← eo] at o0
    have o1 : little (cut [256 * g.entry, 8] (((g.call b al pub).outs p.data.length).map (Sig.held β s')))[1]! = (s'.reg g.sig.value).toNat := by
      show little (bytesOf _ 8) = _
      rw [Sig.little_word, Sig.getD_drop, outs, List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append_right, List.map_singleton,
        List.getElem?_singleton, ite_eq_left]
      · rfl
      all_goals simp only [List.length_map, Sig.cells_length]; omega
    have v := Z.value
    have r := Z.result
    rw [entries_digits g _ _ (by omega), entries_digits g _ _ (by omega), o0] at r
    have len := congrArg List.length r
    rw [osizes, Shape.Gives, i0, i1, i3, o1, ← len, ← r]
    simp only [List.length_take, Math.Dsa.digits, List.length_map, List.length_range, show min (s'.reg g.sig.value).toNat 256 = (s'.reg g.sig.value).toNat by omega]
    exact ⟨trivial, rfl⟩
  · rcases safe ev hev with z | ⟨_, a, c⟩ | ⟨w, (⟨a, c⟩ | ⟨a, c, d⟩) | ⟨j, d, hd, a, c⟩⟩
    · exact .inl z
    · exact Sig.safe_in (up r1) (by rw [← eo]; exact a) (by rw [← eo]; exact c) fun _ => rfl
    · exact Sig.safe_in (up r2) (by rw [← ei]; exact a) (by rw [← ei, ← em, ← Nat.add_assoc]; exact c) (by simp [w])
    · exact Sig.safe_in (up (r0 a)) (by rw [c, es]; exact Nat.le_refl _) (by rw [c, d, es]) (by simp [w])
    · exact Sig.safe_in (Sig.data_region hd) (by rw [(L.data j d hd).1]; exact a) (by rw [(L.data j d hd).1]; exact c) (by simp [w])

theorem Samples.kem_acts {p name a b} (h : Samples p name (kemSample a)) (hb : 1 ≤ b ∧ b ≤ 5) : PQ.Acts p name (Kem.sample a b) :=
  h.acts rfl (b := b) (al := 64) (pub := false) rfl ⟨hb.1, hb.2, by omega⟩ ⟨by show 168 * b % 8 = 0; omega, by cases a <;> decide⟩ (by cases a <;> decide)
    (fun _ h => h) (fun _ _ _ h => h) (fun s => ((kemSample a).pattern s[0]!, (kemSample a).candidates s[0]!)) fun _ => rfl

def signed (c d : Nat) : Int := if 2 ^ c ≤ 2 * d then (d : Int) - (2 ^ c : Nat) else d

theorem toList_signed (c : Nat) (b : Bytes) :
    (Spec.Dsa.poly (Dsa.field c true b)).toList = (Math.Dsa.digits c (little b) 256).map (signed c) := by
  rw [Math.Dsa.toList_eq, Math.Dsa.digits, List.map_map]
  exact List.map_congr_left fun j hj => by rw [Math.Dsa.at_poly _ (List.mem_range.1 hj), Dsa.field_signed]; rfl

theorem Shape.Gives.appends {g : Shape} {i o found} (h : g.Gives i o) (e : (g.accepted i[1]!).map (signed (8 * g.entry)) = found) :
    Dsa.Appends (fun b => Spec.Dsa.poly (Dsa.field (8 * g.entry) true b)) found i o := by
  simp only [Dsa.Appends, Math.Dsa.fill, toList_signed, ← e, ← List.map_take, ← List.map_append, List.length_map]
  exact ⟨h.1, congrArg _ h.2⟩

theorem Samples.dsa_acts {p name b} {T : Dsa.Target} (h : Samples p name (dsaSample T.a64)) (hb : 1 ≤ b ∧ b ≤ 5) :
    PQ.Acts p name (Dsa.sample T 0 b) :=
  h.acts rfl (b := b) (al := 4) (pub := false) rfl ⟨hb.1, hb.2, by omega⟩ ⟨by show 168 * b % 8 = 0; omega, by cases T.a64 <;> decide⟩ (by cases T.a64 <;> decide)
    (fun _ h => h) (fun i _ _ h => h.appends (by
      rw [← dsa_accepted T.a64]
      refine List.map_congr_left fun x hx => ?_
      have := (Math.Dsa.triples_range i[1]! x (dsa_accepted T.a64 _ ▸ List.mem_map_of_mem hx)).2
      exact ite_eq_right (by simp only [Spec.Dsa.q, dsaSample] at *; omega)))
    (fun s => ((dsaSample T.a64).pattern s[0]!, (dsaSample T.a64).candidates s[0]!)) fun _ => rfl

theorem signed_byte {η : Nat} (h : η ≤ 4) (z : Bytes) : ((Math.Dsa.halves η z).map byte).map (signed 8) = Math.Dsa.halves η z := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (Math.Dsa.halves η z)]
  refine List.map_congr_left fun x hx => ?_
  have := Math.Dsa.halves_range η z x hx
  show signed 8 (byte x) = x
  unfold signed
  split <;> simp only [byte] at * <;> omega

/-- The rejections that `Dsa.eta` leaks are the pattern of the shape. -/
theorem eta_pattern {g : Shape} {η : Nat} (hs : g.stride = 4) (hb : g.bits = 4)
    (r : ∀ x, x < 16 → (g.rule.take x).isSome = (Spec.Dsa.coeffFromHalfByte η x).isSome) :
    ∀ z : Bytes, (Dsa.verdicts η z).map (· == 1) = g.pattern z := by
  intro z
  induction z with
  | nil => simp [Shape.pattern, Shape.verdicts, Dsa.verdicts]
  | cons y z ih =>
    have := y.isLt
    have e := Shape.verdicts_append (g := g) (by omega) (by omega) [y] z (n := 2) (by simp [hs])
    have c0 : g.candidate [y] 0 = y.toNat % 16 := by simp [Shape.candidate, hs, hb, number]
    have c1 : g.candidate [y] 1 = y.toNat / 16 := by simp only [Shape.candidate, hs, hb, number, Nat.shiftRight_eq_div_pow]; omega
    have one : ∀ o : Bool, ((if o then 1 else 0 : Spec.Byte) == 1) = o := by decide
    simp only [Shape.pattern, Dsa.verdicts] at ih ⊢
    rw [← List.singleton_append, e, List.map_append, ← ih, List.flatMap_append, List.map_append]
    congr 1
    simp [Shape.verdicts, hs, List.range_succ, c0, c1, r _ (Nat.mod_lt _ (by decide)), r (y.toNat / 16) (by omega)]
    exact ⟨one _, one _⟩

theorem Samples.eta2_acts {p name} {T : Dsa.Target} (h : Samples p name (dsaEta2 T.a64)) : PQ.Acts p name (Dsa.eta T 0 2) :=
  h.acts rfl (b := 1) (al := 1) (pub := false) rfl (by cases T.a64 <;> decide) (by cases T.a64 <;> decide) (by cases T.a64 <;> decide)
    (fun _ h => h) (fun _ _ _ h => h.appends (by rw [eta2_accepted]; exact signed_byte (by decide) _))
    (fun s => (s[0]!.map (· == 1), [])) fun _ => congrArg (·, []) (eta_pattern rfl rfl (by cases T.a64 <;> decide) _)

theorem Samples.eta4_acts {p name} {T : Dsa.Target} (h : Samples p name (dsaEta4 T.a64)) : PQ.Acts p name (Dsa.eta T 0 4) :=
  h.acts rfl (b := 1) (al := 1) (pub := false) rfl (by cases T.a64 <;> decide) (by cases T.a64 <;> decide) (by cases T.a64 <;> decide)
    (fun _ h => h) (fun _ _ _ h => h.appends (by rw [eta4_accepted]; exact signed_byte (by decide) _))
    (fun s => (s[0]!.map (· == 1), [])) fun _ => congrArg (·, []) (eta_pattern rfl rfl (by cases T.a64 <;> decide) _)

end PQ.Sample
