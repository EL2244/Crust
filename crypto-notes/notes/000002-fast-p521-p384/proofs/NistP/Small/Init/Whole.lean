import NistP.Small.Init.Chain
import NistP.Small.Init.Joins
import NistP.Small.Init.Mulx384
import NistP.Small.Init.Ifma384
import NistP.Small.Init.Neon521
import NistP.Small.Clang.Ifma384Key
import NistP.Small.Clang.Mulx384Key
import NistP.Small.Clang.Neon521Key
import NistP.Small.Text.Mulx384Clang2x4
import NistP.Small.Text.Neon521Clang4x4
import NistP.Small.Text.Ifma384Token4x163
/-! # fastp_init, fastp_prepare_key and fastp_verify_prepared in a row, over the assembly -/
namespace NistP.Small.Init
open Isa NistP.Edge NistP.Edge.Sym NistP.Small.Text NistP.Small.Prep
section
variable [Routines]

/-- The arguments of a call of u hold the words w. -/
def Ready (P : Program) (u : Sum) (m : Mem) (args : List Edge.Val) (w : List W) : Prop := P.Loaded m ∧ Sym.Ins m u.objs u.params args w ∧ (u.params.zip args).Pairwise (PairOk u)

/-- Init ends and writes the words head (the first known of them) and tables u.  Then prepare_key ends with status 0 just for points of the curve, and writes v.
Then verify_prepared, on the tables of u and v, gives the answer of ECDSA for digests of n bytes. -/
def Verifies (Y Y' Y'' : Outside) (C : Curve) (X : Format C.p) (D : Dump) (P P' P'' : Program) (head : List ℕ) (known n : ℕ) : Prop :=
  ∀ m args w, Ready P (entry D head.length) m args w → ∃ u, Edge.Call P Y (entry D head.length).name args m ((entry D head.length).Gives m args u) ∧ u.take known = (head.take known).map (BitVec.ofNat 64) ∧
    ∀ ι (x y seed : Bytes) m args w, ι 3 = values x → ι 4 = values y → ι 5 = values seed → x.length = C.bytes → y.length = C.bytes → seed.length = 32 → Ready P' (Prep.entry D 0) m args w →
      (∀ g ∈ pointGiven D ++ Dump.bytesGiven (seedAt D 0) 5 32, g.Holds X ι w) → ∃ v, Edge.Call P' Y' (Prep.entry D 0).name args m ((Prep.entry D 0).Gives m args v) ∧
        (v.getD (Seam.words D 0 + 18) 0 = 0 ↔ ∃ Q, Names C x y Q) ∧ (v.getD (Seam.words D 0 + 18) 0 = 0 →
          ∀ κ h r s ok m args w, Plain C κ (min n D.form.size) [] [] h x y r s ok 4 → Ready P'' (Text.entry D 4 n) m args w → (∀ g ∈ strings D (min n D.form.size), g.Holds (Seam.flat X D.form.limbs) κ w) →
            (∀ j < Seam.words D 0, w.getD (72 + j) 0 = u.getD (head.length + j) 0 ∧ w.getD (start D 0 + j) 0 = v.getD j 0) →
            ∃ o out, Edge.Call P'' Y'' (Text.entry D 4 n).name args m ((Text.entry D 4 n).Gives m args o) ∧
              Shows X (o.getLastD 0 :: o.dropLast) (resultWant (outBytes C.bytes 4)) out ∧ Answer C [] [] h x y r s ok 4 out)

/-- The same, where the functions outside the texts are those that the calls of the assembly perform. -/
def Whole (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (run : Dump → List ℕ → Run) (st : List ℕ) (C : Curve) (X : Format C.p) (D : Dump) (now : List ℕ) (P P' P'' : Program) (head : List ℕ) (known n : ℕ) : Prop :=
  ∃ (g g' : ℕ → List W → List W) (g'' : ℕ → ℕ → List W → List W), (∀ v ∈ now, ∀ k (hk : k < ((both D).pieces 0).length), Performs env p A (call (run (D.paced v) ((both D).pieces 0)[k].1)) 0 (g k)) ∧
    (∀ v ∈ now, ∀ k (hk : k < (D.pieces 0).length), Performs env p A (call (run (D.paced v) (D.pieces 0)[k].1)) 0 (g' k)) ∧ (∀ i ∈ D.numbers, ∀ v ∈ pacesOf i, Performs env p A (call ((D.paced v).runOf i)) i (g'' v i)) ∧
    ∀ (J J' J'' : ℕ → List W → List W) control, (∀ i x, (J'' i x).length = memoryWords) →
      Verifies (Prep.outside ((both D).pieces 0).length (fun k => merged st (g k) (J k)) control) (Prep.outside (D.pieces 0).length (fun k => merged st (g' k) (J' k)) control)
        (outside D (fun i x => (List.range (D.runOf i).results).map ((g'' (Small.paceOf (pacesOf i) (D.runOf i) x) i x).getD · 0)) J'' control) C X D P P' P'' head known n

theorem Whole.of {env p A call run st C X D all now P P' P'' head known n R wide} (c : laid D) (a : Joined env p A call run st C X D wide all now) (b : Prep.Joined env p A call run st C X D 0 wide all now)
    (e : Text.JoinedAt env p A call C D R X wide pacesOf) (h : Makes C X D P head known) (h' : Prepares C X D P' 0) (h'' : AnswersOver C D R X P'' 4 n) : Whole env p A call run st C X D now P P' P'' head known n := by
  obtain ⟨-, g, a, h1⟩ := a
  obtain ⟨-, g', b, -, h2⟩ := b
  obtain ⟨-, g'', e, h3⟩ := e
  refine ⟨g, g', g'', fun v hv k hk => (a v hv k hk).2, fun v hv k hk => (b v hv k hk).2, fun i hi v hv => (e i hi v hv).2, fun J J' J'' control l m args w r => ?_⟩
  obtain ⟨u, cu, mu⟩ := h1 J control _ _ _ h m args w r.1 r.2.1 r.2.2
  refine ⟨u, cu, mu.2.1, fun ι x y seed m args w e3 e4 e5 lx ly ls r g => ?_⟩
  obtain ⟨v, cv, pv⟩ := h2 J' control _ h' ι x y seed e3 e4 e5 lx ly ls m args w r.1 r.2.1 r.2.2 (fun z hz => g z (List.mem_append_left _ hz)) fun z hz => g z (List.mem_append_right _ hz)
  have iff : v.getD (Seam.words D 0 + 18) 0 = 0 ↔ ∃ Q, Names C x y Q := by
    unfold Prepared at pv
    split at pv
    · exact ⟨fun _ => ‹_›, fun _ => pv.1⟩
    · exact ⟨fun z => absurd (pv.1.symm.trans z) (by decide), fun z => absurd z ‹_›⟩
  refine ⟨v, cv, iff, fun z κ h r s ok m args w St rd gs t => chained_answer c (by decide) (h3 J'' control l _ _ _ h'') mu (fun _ => ⟨?_, ?_, fun j hj => (t j hj).2⟩) nofun (fun _ j hj => (t j hj).1) St gs rd.1 rd.2.1 rd.2.2⟩
  · simpa [Prepared] using pv
  · unfold Prepared at pv; rw [if_pos (iff.1 z)] at pv; exact pv.2.1
end

variable {env : Isa.Core.Env}

/-- STATUS: P-384 with SHA-384 on x86-64 (mulx384, cpu 2), all as clang reads it. -/
theorem whole384 (hl : Isa.Core.Loaded env X86.machine) : let D := Text.Mulx384.dump 2
    Whole env X86.machine sysV (X86.call X86.machine (X86.field "mulx384")) X86.writerRun (X86.state D) P384 formatMulx384 D [0, 4]
      (written% (Mulx384.maker 2 1)) (written% (Clang.Mulx384.writer 2 0 0 none)) (written% (Text.Mulx384.clang 2 6 4 48)) (Text.Mulx384.head 2) (Mulx384.known 2) 48 :=
  .of (all_laid Seam.Mulx384.D (by simp [dumps]) Seam.Mulx384.D.constants) (joined_mulx384 hl 2) (Prep.joined_mulx384 hl 2 0 (by decide)) (Text.joined_mulx384 hl 2)
    Mulx384.init2 Clang.Mulx384.key_2_0_none Text.Mulx384.clang4_2_48

/-- STATUS: P-384 with SHA-384 on x86-64 (ifma384, cpu 163, where the word PACE of the shims, 2 and 6, chooses other units); verify_prepared from the source. -/
theorem whole_ifma (hl : Isa.Core.Loaded env X86.machine) : let D := Text.Ifma384.dump 163
    Whole env X86.machine sysV (X86.call X86.machine (X86.field "ifma384")) X86.writerRun (X86.state D) P384 X86.formatIfma384 D [2, 6]
      (written% (Ifma384.maker 163 7)) (written% (Clang.Ifma384.writer 163 2 0 none)) (written% (Text.Ifma384.text 163 0 4 48 "own")) (Text.Ifma384.head 163) (Ifma384.known 163) 48 :=
  .of (all_laid Seam.Ifma384.D (by simp [dumps]) Seam.Ifma384.D.constants) (joined_ifma384 hl 163) (Prep.joined_ifma384 hl 163 0 (by decide)) (Text.joined_ifma384 hl 163)
    Ifma384.init163 Clang.Ifma384.key_163_2_none Text.Ifma384.function4_163_48_0_own

/-- STATUS: P-521 with SHA-512 on AArch64 (neon521, cpu 4), all as clang reads it. -/
theorem whole521 (hl : Isa.Core.Loaded env A64.machine) : ∀ dit ∈ [0, 1], let D := Text.Neon521.dump 4
    Whole env A64.machine (A64.aapcs dit) (A64.call A64.machine A64.field521) A64.writerRun A64.state P521 neon521 D (List.range 16)
      (written% (Neon521.maker 4 1)) (written% (Clang.Neon521.writer 4 0 0 none)) (written% (Text.Neon521.clang 4 0 4 64)) (Text.Neon521.head 4) (Neon521.known 4) 64 := fun _ h =>
  .of (all_laid Seam.Neon521.D (by simp [dumps]) _) (joined_neon521 hl 4 _ h) (Prep.joined_neon521 hl 4 _ h 0 (by decide)) (Text.joined_neon521 hl 4 _ h) Neon521.init4 Clang.Neon521.key_4_0_none Text.Neon521.clang4_4_64

end NistP.Small.Init
