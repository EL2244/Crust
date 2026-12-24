import Refine.MoulinMajorityFull.Proof.PackedProgLandWidePost
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandRoots
open Common Moulin MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem Has.node {m : Prog} {v : Wv} {k : ℕ} {f : (ℕ → Fp) → ℕ → Fp} (h : m.Has v k f) (n : ℕ) (g w) :
    (m.node n g w).2.Has v k f := by
  refine ⟨h.len, h.listed, fun i hi => ⟨?_, fun ys => ?_⟩⟩
  · have := (h.val i hi).1; simp only [Prog.node]; omega
  · have h1 := (h.val i hi).1
    have h2 := (h.val i hi).2 ys
    simp only [Prog.node]
    rw [if_neg (by omega)]; exact h2

theorem LandCtx.plainPost {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}
    {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
    {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
    {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
    {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
    {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
    {x : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)} {i2 : Usize}
    {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    (wv r.delta).listed = 0 ∧ ∀ q, (wv (outW r q)).listed = 0 := by
  set L := laterOf latV with hLd
  have hP := ctx.later
  have hcd : c.delta = c0.delta := by rw [ctx.hcs]
  have hco : c.outs = c0.outs := by rw [ctx.hcs]
  refine ⟨?_, fun q => ?_⟩
  · by_cases hex : ∃ j < L.length, (L.getD j (.Receives, 0, 0, 0)).1 = .Roots
    · obtain ⟨j, hj, hR⟩ := hex
      rw [← (hP.delta.2 j hj hR).1]
      rfl
    · push_neg at hex
      rw [hP.delta.1 hex]
      show (wv c.delta).listed = 0
      rw [hcd]; exact ctx.hI0.plain.1
  · by_cases hex : ∃ j < L.length, qOf (L.getD j (.Receives, 0, 0, 0)).1 = some q
    · obtain ⟨j, hj, hq⟩ := hex
      rcases he : (L.getD j (.Receives, 0, 0, 0)).1 with _ | _ | m | _ | q' | q' <;> rw [he] at hq <;> simp [qOf] at hq
      · subst hq
        rw [← (hP.outs.2.2 j hj q' he).1]
        rfl
      · subst hq
        rw [← (hP.outsClear j hj q' he).1]
        rfl
    · push_neg at hex
      rw [hP.outs.2.1 q hex]
      show (wv (outW c q)).listed = 0
      simp only [outW, hco]
      exact ctx.hI0.plain.2 q

theorem LandCtx.masksPost {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}
    {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
    {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
    {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
    {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
    {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
    {x : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)} {i2 : Usize}
    {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    ∀ e ∈ c.named.val, ∀ m, e.2.2 = .Mixed m → IsW r.wide m (wv m) ∧
      (landW t seat V' (γ 3) n mw).Has (wv m) e.2.1.covers.val.length
        (fun _ j => V' false (e.2.1.covers.val.getD j 0#u32).val) ∧
      ∀ a ∈ e.2.1.covers.val, a.val < Packed.width t * mixing t := by
  intro e he m hm
  have hn : c.named = c0.named := by rw [ctx.hcs]
  have hw0 : c.wide = c0.wide := by rw [ctx.hcs]
  rw [hn] at he
  obtain ⟨h1, h2, h3⟩ := ctx.hI0.masks e he m hm
  have hext : Ext c0.wide r.wide := by
    rw [← hw0]; exact ctx.wide.2.1.trans ctx.later.ext.1
  refine ⟨h1.ext_of hext.1 hext.2.1, ?_, h3⟩
  have hz := sized ctx.hI0.okT
  have hpl : ∀ j < e.2.1.covers.val.length, (e.2.1.covers.val.getD j 0#u32).val < place t false n := by
    intro j hj
    have ha := h3 _ (List.getElem_mem hj)
    rw [List.getD_eq_getElem _ _ hj]
    have e3 : place t false 3 = (count t false).1 := by simp [place, Finset.sum_range_succ, gives]
    have hc : Packed.width t * mixing t ≤ (count t false).1 := by
      have : rest t false = Packed.width t * mixing t := by simp [rest]
      have : (count t false).1 = rest t false + start t 11 + 24 := by simp [count]
      omega
    have := place_mono t false ctx.hI0.round.1
    omega
  have h2' : mw.Has (wv m) e.2.1.covers.val.length (fun _ j => V' false (e.2.1.covers.val.getD j 0#u32).val) :=
    h2.congr fun ys j hj => (ctx.hV false _ (hpl j hj)).symm
  unfold landW
  dsimp only
  split_ifs <;> first | exact Has.node (Has.land h2' _) _ _ _ | exact Has.land h2' _

theorem LandCtx.widePost {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}
    {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
    {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
    {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
    {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
    {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
    {x : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)} {i2 : Usize}
    {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5) :
    Prog.Is r.wide (landW t seat V' (γ 3) n mw) ∧ (landW t seat V' (γ 3) n mw).Fine (ptsW t V') ∧
      (landW t seat V' (γ 3) n mw).follows = !seat := by
  have hv : vals.map fpOf = (List.range (openedIn t n)).map (landedAt t V' (γ 3) n) := ctx.vals_eq
  have hwide := laterModels_wide_landW (t := t) (seat := seat) (toS := to_s.val) (toW := to_w.val) (clr := clear.val)
    (cov := covOf c.in_transit) (L := laterOf latV) (mw := mw) (ms := ms) (n := n) (V := V') (r := γ 3) hv ctx.roots3 ctx.rootsN
  have hI := ctx.hI0
  have hF : mw.Fine (ptsW t V') := by
    refine fineW_agree hI.wide.2.1 ctx.hV hI.round.1 hI.dealt.1 ?_
    have : rest t false = Packed.width t * mixing t := by simp [rest]
    have : (count t false).1 = rest t false + start t 11 + 24 := by simp [count]
    omega
  have hpl : mw.PreLand ((List.range (openedIn t n)).map (landedAt t V' (γ 3) n)) := by
    unfold Prog.PreLand
    rw [ctx.hB0.count, hI.places.2.2, hI.places.2.1]
    simp [landedTo_length]
  have hFl := hF.land hpl
  refine ⟨by rw [← hwide]; exact ctx.later.wide, ?_, ?_⟩
  · unfold landW; dsimp only
    split_ifs <;> first | exact (Prog.node_adds hFl _ _ _).fine | exact hFl
  · unfold landW; dsimp only
    split_ifs <;> simp [Prog.land, Prog.given, Prog.node, hI.wide.2.2]
end Refine.MoulinMajorityFull.Packed
