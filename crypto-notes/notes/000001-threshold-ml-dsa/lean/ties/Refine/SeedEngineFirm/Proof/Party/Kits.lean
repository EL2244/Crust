import Refine.SeedEngineFirm.Proof.Party.Tally
import Refine.SeedEngine.Proof.Gr.Lifts
/-! # Firm parties: the claims in work, in each ring -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives)
open seed_engine.program.firm (Test Tallied)
variable {P : Plan} {t : Test} {c : Tallied} {m : ℕ}

theorem elL_mod {n : ℕ} {a b : Array U64 256#usize} (e : nats b.val = (nats a.val).map (· % 2 ^ n)) : elL n b = elL n a := by
  rw [elL, elL, ← along_mod (two_pow_L le_rfl) (genL n) 256 ((nats a.val)[·]!)]
  refine along_congr _ fun i hi => ?_
  have hi : i < (nats a.val).length := by rw [nats_length, show a.val.length = 256 from a.property]; exact hi
  rw [e, getElem!_pos _ i (by simpa using hi), List.getElem_map, getElem!_pos _ i hi]
theorem readAt_elL {n k : ℕ} (le : n ≤ k) (a : Array U64 256#usize) : readAt (genL n) (elL k a) = elL n a := by
  rw [← down_eq le, elL, along_map, down_gen, elL]

theorem cut_all_spec (l : Slice lam.Lam) (n : Usize) (h1 : 1 ≤ n.val) (h2 : n.val < 64) : run.firm.cut_all l n ⦃ u =>
    u.val.length = l.val.length ∧ (∀ a ∈ u.val, Under n.val a.val) ∧ u.val.map (elL n.val) = l.val.map (elL n.val) ⦄ := by
  unfold run.firm.cut_all run.firm.cut_all_loop
  refine spec_mono (set_loop (·.val) _ (fun j (a : lam.Lam) => Under n.val a.val ∧ elL n.val a = elL n.val l.val[j]!) (fun _ => True) _ _ l
    (by simp) (by simp) trivial ?_ ?_) ?_
  · intro i it it' y _ hi e ly _ same
    have hi : i.val < y.val.length := by simpa [ly] using hi
    simp only [run.firm.cut_all_loop.body, e, bind_tc_ok]
    step as ⟨a, back, ha, hb⟩
    simp only [Array.to_slice_mut, lift, bind_tc_ok, Std.uncurry_apply_pair]
    step with Gr.cut_spec as ⟨u, hu⟩
    have lu : u.val.length = 256 := by simpa [show a.val.length = 256 from a.property] using congrArg List.length hu
    have v : (a.from_slice u).val = u.val := by simp [Array.from_slice, lu]
    refine ⟨_, a.from_slice u, rfl, by simp [hb], fun z hz => ?_, ?_⟩
    · have : z.val ∈ nats u.val := List.mem_map_of_mem (v ▸ hz)
      obtain ⟨w, -, e⟩ := List.mem_map.1 (hu ▸ this)
      exact e ▸ Nat.mod_lt _ (by positivity)
    · rw [elL_mod (a := a) (by rw [v, hu, to_slice_val]), ← same, ha, getElem!_pos y.val _ hi]
  · intro it it' y e
    simp only [run.firm.cut_all_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rintro u ⟨lu, -, h, -⟩
    have h (j : ℕ) (hj : j < u.val.length) := h j (by simp) (by simpa [← lu] using hj)
    refine ⟨lu, fun a ha => ?_, List.ext_getElem (by simp [lu]) fun j a b => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      simpa [getElem!_pos u.val j hj] using (h j hj).1
    · have hj : j < u.val.length := by simpa using a
      simpa [getElem!_pos u.val j hj, getElem!_pos l.val j (lu ▸ hj)] using (h j hj).2

/-- What the steps need of the field of a test. -/
structure Kit {R T : Type} [CommRing R] (C : Field R T) (mk : alloc.vec.Vec (check.Side T) → check.slots.Sides) (P : Plan) (t : Test) : Prop where
  calls : Slots.CallsOn C P mk
  rules : Slots.TestOk C P t
  cut : ∀ d y, C.Holds d y → run.firm.cut d t.ring ⦃ u => IsVec (deg P) 1 t.ring y.length u (C.wrap y) ⦄
  read : ∀ n d v, IsVec (deg P) 1 (widened t.ring) n d v → v.There → C.Holds d (C.values v) ∧ (C.values v).length = n

theorem kitK (B : Below) (W : Words64) (h : TestIn P c t) (e : t.ring = .K) : Kit fieldK .K P t := by
  refine ⟨(B.spreads W P).1, ?_, ?_, ?_⟩
  · rcases h.rules with r | r | r | ⟨-, r⟩ <;> first | exact r | exact absurd (e ▸ r.ring) nofun
  · rintro _ _ ⟨l, rfl, -, rfl⟩
    simp [run.firm.cut, fieldK, e, IsVec, Check.checkK, elsK]
  · intro n d v h th
    obtain ⟨a, rfl, rfl, l⟩ := IsVec.k (e ▸ h) th
    exact ⟨⟨a, rfl, fun _ _ => trivial, rfl⟩, by simpa [fieldK, Check.checkK, Vec.ks, elsK] using l⟩
theorem kitF (B : Below) (W : Words64) (h : TestIn P c t) (e : t.ring = .F) : Kit fieldF .F P t := by
  refine ⟨(B.spreads W P).2.1, ?_, ?_, ?_⟩
  · rcases h.rules with r | r | r | ⟨-, r⟩ <;> first | exact r | exact absurd (e ▸ r.ring) nofun
  · rintro _ _ ⟨l, rfl, g, rfl⟩
    simpa [run.firm.cut, fieldF, e, IsVec, Check.checkF, elsF, RedF] using g
  · intro n d v h th
    obtain ⟨a, rfl, rfl, l, g⟩ := IsVec.f (e ▸ h) th
    exact ⟨⟨a, rfl, g, rfl⟩, by simpa [fieldF, Check.checkF, Vec.fs, elsF] using l⟩
theorem kitP (B : Below) (W : Words64) (h : TestIn P c t) (e : t.ring = .P26) : Kit fieldP .P P t := by
  refine ⟨(B.spreads W P).2.2.1, ?_, ?_, ?_⟩
  · rcases h.rules with r | r | r | ⟨-, r⟩ <;> first | exact r | exact absurd (e ▸ r.ring) nofun
  · rintro _ _ ⟨l, rfl, g, rfl⟩
    simpa [run.firm.cut, fieldP, e, IsVec, Check.checkP, elsP, RedPs] using g
  · intro n d v h th
    obtain ⟨a, rfl, rfl, l, g⟩ := IsVec.p26 (e ▸ h) th
    exact ⟨⟨a, rfl, g, rfl⟩, by simpa [fieldP, Check.checkP, Vec.ts, elsP] using l⟩
theorem wide_bits (F : FirmOk P) (h : TestIn P c t) {a : Usize} (e : t.ring = .L a) :
    a.val = firmBits P ∧ 1 ≤ firmBits P ∧ Slots.TestOk (fieldL (deg P) (firmBits P)) P t := by
  have := F.rings.1
  rcases h.rules with r | r | r | ⟨b, r⟩
  iterate 3 exact absurd (e ▸ r.ring) nofun
  have q : Ring.L a = .L ⟨.ofNat _ (firmBits P)⟩ := e ▸ r.ring
  cases q
  exact ⟨usize_mk_val _ (by have := usize_big; omega), b, r⟩
theorem kitL (B : Below) (W : Words64) (F : FirmOk P) (h : TestIn P c t) {a : Usize} (e : t.ring = .L a) :
    Kit (fieldL (deg P) a.val) .L P t := by
  obtain ⟨q, b, r⟩ := wide_bits F h e
  have := F.rings.1
  refine ⟨(B.spreads W P).2.2.2 _ (by omega) (by omega), q ▸ r, ?_, ?_⟩
  · rintro _ _ ⟨l, rfl, -, rfl⟩
    simp only [run.firm.cut, fieldL, e, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, Std.uncurry_apply_pair]
    step with cut_all_spec as ⟨u, h1, h2, h3⟩
    exact ⟨⟨a, rfl, rfl, by omega, by omega⟩, by rw [List.length_map]; exact h1, h2, h3⟩
  · intro n d v h th
    obtain ⟨u, rfl, rfl, -, l, -⟩ := IsVec.lam (n := 32#usize) (by simpa [e, widened] using h) th
    refine ⟨⟨u, rfl, fun _ _ => trivial, ?_⟩, by simpa [fieldL, Vec.ls] using l⟩
    simp only [fieldL, Vec.ls, List.map_map]
    exact List.map_congr_left fun y _ => (readAt_elL (show a.val ≤ 32 by omega) y).symm

end Refine.SeedEngineFirm.Proof
