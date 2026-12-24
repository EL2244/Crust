import NistP.Small.Init.Whole
/-! # Init, prepare and the call that takes the key or peer in a row, with all that passes from one to the next -/
namespace NistP.Small.Init
open Isa NistP.Edge NistP.Edge.Sym NistP.Small.Text NistP.Small.Prep
set_option maxRecDepth 100000
section
variable [Routines]
variable {C : Curve} {D : Dump} {X : Format C.p}

/-- The bytes that a key keeps behind its stamp are x and y. -/
def Kept (C : Curve) (D : Dump) (v : List W) (x y : Bytes) : Prop :=
  ∀ j < 2 * C.bytes, (v.getD (Seam.words D 0 + j / 8) 0).toNat / 2 ^ (8 * (j % 8)) % 2 ^ 8 = (values (x ++ y)).getD j 0

theorem Kept.eq {v} {x y x' y' : Bytes} (a : Kept C D v x y) (b : Kept C D v x' y') (lx : x.length = C.bytes) (ly : y.length = C.bytes) (lx' : x'.length = C.bytes) (ly' : y'.length = C.bytes) : x' = x ∧ y' = y := by
  refine List.append_inj (List.ext_getElem (by simp [*]) fun j h1 h2 => ?_) (lx'.trans lx.symm)
  have hj : j < 2 * C.bytes := by simp [lx, ly] at h2; omega
  have := (b j hj).symm.trans (a j hj)
  simp only [values, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, Option.getD_some] at this
  exact UInt8.toNat_inj.1 this

/-- Init makes the curve u.  Prepare (a = 4: a key, a = 5: a peer) is Prepared, with the results v.  If v counts as valid, function a, given a valid stamp, the combs of u, and the tables of v with
the point (a = 4) or the seed (a = 5) that v keeps, answers for the point that was prepared. -/
def Hands (Y Y' Y'' : Outside) (C : Curve) (X : Format C.p) (D : Dump) (P P' P'' : Program) (head : List ℕ) (known a n : ℕ) : Prop :=
  let i := 3 * (a - 4)
  ∀ m args w, Ready P (entry D head.length) m args w → ∃ u, Edge.Call P Y (entry D head.length).name args m ((entry D head.length).Gives m args u) ∧ Made C X D head known u ∧
    ∀ ι (x y seed : Bytes) m args w, ι 3 = values x → ι 4 = values y → ι 5 = values seed → x.length = C.bytes → y.length = C.bytes → seed.length = 32 → Ready P' (Prep.entry D i) m args w →
      (∀ g ∈ pointGiven D ++ Dump.bytesGiven (seedAt D i) 5 32, g.Holds X ι w) → ∃ v, Edge.Call P' Y' (Prep.entry D i).name args m ((Prep.entry D i).Gives m args v) ∧ Prepared C X D i x y seed v ∧
        (v.getD (Seam.words D i + 17) 0 ≠ 0 → ∀ κ d h x' y' r s ok m args w, ok ≠ 0 → Plain C κ (min n D.form.size) d [] h x' y' r s ok a → Ready P'' (Text.entry D a n) m args w →
          (∀ g ∈ strings D (min n D.form.size), g.Holds (Seam.flat X D.form.limbs) κ w) → (∀ j < Seam.words D i, w.getD (start D i + j) 0 = v.getD j 0) →
          (a = 4 → Kept C D v x' y' ∧ ∀ j < Seam.words D 0, w.getD (72 + j) 0 = u.getD (head.length + j) 0) → (a = 5 → ∀ j < 4, w.getD (45 + j) 0 = v.getD (Seam.words D 3 + j) 0) →
            ∃ o out, Edge.Call P'' Y'' (Text.entry D a n).name args m ((Text.entry D a n).Gives m args o) ∧
              Shows X (o.getLastD 0 :: o.dropLast) (resultWant (outBytes C.bytes a)) out ∧ Answer C d [] h x y r s 1 a out)

/-- As Whole, for Hands. -/
def Handed (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (run : Dump → List ℕ → Run) (st : List ℕ) (C : Curve) (X : Format C.p) (D : Dump) (now : List ℕ) (P P' P'' : Program) (head : List ℕ) (known a n : ℕ) : Prop :=
  let i := 3 * (a - 4)
  ∃ (g g' : ℕ → List W → List W) (g'' : ℕ → ℕ → List W → List W), (∀ v ∈ now, ∀ k (hk : k < ((both D).pieces 0).length), Performs env p A (call (run (D.paced v) ((both D).pieces 0)[k].1)) 0 (g k)) ∧
    (∀ v ∈ now, ∀ k (hk : k < (D.pieces i).length), Performs env p A (call (run (D.paced v) (D.pieces i)[k].1)) 0 (g' k)) ∧ (∀ j ∈ D.numbers, ∀ v ∈ pacesOf j, Performs env p A (call ((D.paced v).runOf j)) j (g'' v j)) ∧
    ∀ (J J' J'' : ℕ → List W → List W) control, (∀ i x, (J'' i x).length = memoryWords) →
      Hands (Prep.outside ((both D).pieces 0).length (fun k => merged st (g k) (J k)) control) (Prep.outside (D.pieces i).length (fun k => merged st (g' k) (J' k)) control)
        (outside D (fun i x => (List.range (D.runOf i).results).map ((g'' (Small.paceOf (pacesOf i) (D.runOf i) x) i x).getD · 0)) J'' control) C X D P P' P'' head known a n

/-- STATUS: the joins with Makes, Prepares and AnswersOver give Handed, for keys and for peers, over each field. -/
theorem Handed.of {env p A call run st all now P P' P'' head known a n R wide} (ha : a = 4 ∨ a = 5) (c : laid D) (hs : 32 ≤ C.bytes ∧ D.form.size = C.bytes) (j : Joined env p A call run st C X D wide all now)
    (b : Prep.Joined env p A call run st C X D (3 * (a - 4)) wide all now) (e : Text.JoinedAt env p A call C D R X wide pacesOf) (h : Makes C X D P head known) (h' : Prepares C X D P' (3 * (a - 4)))
    (h'' : AnswersOver C D R X P'' a n) : Handed env p A call run st C X D now P P' P'' head known a n := by
  obtain ⟨-, g, j, h1⟩ := j
  obtain ⟨-, g', b, -, h2⟩ := b
  obtain ⟨-, g'', e, h3⟩ := e
  refine ⟨g, g', g'', fun v hv k hk => (j v hv k hk).2, fun v hv k hk => (b v hv k hk).2, fun i hi v hv => (e i hi v hv).2, fun J J' J'' control l m args w r => ?_⟩
  obtain ⟨u, cu, mu⟩ := h1 J control _ _ _ h m args w r.1 r.2.1 r.2.2
  refine ⟨u, cu, mu, fun ι x y seed m args w e3 e4 e5 lx ly ls r g => ?_⟩
  obtain ⟨v, cv, pv⟩ := h2 J' control _ h' ι x y seed e3 e4 e5 lx ly ls m args w r.1 r.2.1 r.2.2 (fun z hz => g z (List.mem_append_left _ hz)) fun z hz => g z (List.mem_append_right _ hz)
  refine ⟨v, cv, pv, fun z κ d h x' y' r s ok m args w k St rd gs t t4 t5 => ?_⟩
  have St' : Plain C κ (min n D.form.size) d [] h x y r s ok a := by
    obtain rfl | rfl := ha
    · have q := pv
      unfold Prepared at q
      split at q
      · obtain ⟨rfl, rfl⟩ := Kept.eq (C := C) (D := D) (q.2.2.1 rfl) (t4 rfl).1 lx ly (St.point (by decide)).1.2 (St.point (by decide)).2.2; exact St
      · exact absurd q.2.1 z
    · exact ⟨St.scalar, St.nonce, St.digest, fun q => absurd q (by decide), St.signature, St.bound, St.seed⟩
  obtain ⟨o, out, c1, c2, c3⟩ := chained_kept c (by omega) (h3 J'' control l _ _ _ h'') mu ls hs (fun _ => ⟨pv, z, t, t5⟩) (fun q => by simp at q; omega)
    (fun q => (t4 (by simp at q; omega)).2) St' gs rd.1 rd.2.1 rd.2.2
  refine ⟨o, out, c1, c2, ?_⟩
  obtain rfl | rfl := ha <;> simp only [Answer] at c3 ⊢ <;> split at c3 <;> rename_i q
  · rw [if_pos ⟨one_ne_zero, q.2⟩]; exact c3
  · rw [if_neg fun z => q ⟨k, z.2⟩]; exact c3
  · rw [if_pos ⟨q.1, fun _ => one_ne_zero, q.2.2⟩]; exact c3
  · rw [if_neg fun z => q ⟨z.1, fun _ => k, z.2.2⟩]; exact c3
end

variable {env : Isa.Core.Env}

/-- STATUS: whole384, with all that passes. -/
theorem handed384 (hl : Isa.Core.Loaded env X86.machine) : let D := Text.Mulx384.dump 2
    Handed env X86.machine sysV (X86.call X86.machine (X86.field "mulx384")) X86.writerRun (X86.state D) P384 formatMulx384 D [0, 4]
      (written% (Mulx384.maker 2 1)) (written% (Clang.Mulx384.writer 2 0 0 none)) (written% (Text.Mulx384.clang 2 6 4 48)) (Text.Mulx384.head 2) (Mulx384.known 2) 4 48 :=
  .of (.inl rfl) (all_laid Seam.Mulx384.D (by simp [dumps]) Seam.Mulx384.D.constants) ⟨by decide, by kernel_decide⟩ (joined_mulx384 hl 2) (Prep.joined_mulx384 hl 2 0 (by decide)) (Text.joined_mulx384 hl 2)
    Mulx384.init2 Clang.Mulx384.key_2_0_none Text.Mulx384.clang4_2_48

/-- STATUS: whole_ifma, with all that passes. -/
theorem handed_ifma (hl : Isa.Core.Loaded env X86.machine) : let D := Text.Ifma384.dump 163
    Handed env X86.machine sysV (X86.call X86.machine (X86.field "ifma384")) X86.writerRun (X86.state D) P384 X86.formatIfma384 D [2, 6]
      (written% (Ifma384.maker 163 7)) (written% (Clang.Ifma384.writer 163 2 0 none)) (written% (Text.Ifma384.text 163 0 4 48 "own")) (Text.Ifma384.head 163) (Ifma384.known 163) 4 48 :=
  .of (.inl rfl) (all_laid Seam.Ifma384.D (by simp [dumps]) Seam.Ifma384.D.constants) ⟨by decide, by kernel_decide⟩ (joined_ifma384 hl 163) (Prep.joined_ifma384 hl 163 0 (by decide)) (Text.joined_ifma384 hl 163)
    Ifma384.init163 Clang.Ifma384.key_163_2_none Text.Ifma384.function4_163_48_0_own

/-- STATUS: whole521, with all that passes. -/
theorem handed521 (hl : Isa.Core.Loaded env A64.machine) : ∀ dit ∈ [0, 1], let D := Text.Neon521.dump 4
    Handed env A64.machine (A64.aapcs dit) (A64.call A64.machine A64.field521) A64.writerRun A64.state P521 neon521 D (List.range 16)
      (written% (Neon521.maker 4 1)) (written% (Clang.Neon521.writer 4 0 0 none)) (written% (Text.Neon521.clang 4 0 4 64)) (Text.Neon521.head 4) (Neon521.known 4) 4 64 := fun _ h =>
  .of (.inl rfl) (all_laid Seam.Neon521.D (by simp [dumps]) _) ⟨by decide, by kernel_decide⟩ (joined_neon521 hl 4 _ h) (Prep.joined_neon521 hl 4 _ h 0 (by decide)) (Text.joined_neon521 hl 4 _ h) Neon521.init4 Clang.Neon521.key_4_0_none Text.Neon521.clang4_4_64

end NistP.Small.Init
