import LargeTables.Proof.Join.Blank.Pass.Items
import LargeTables.Proof.Join.Blank.Compare
import Common.Tools.RingConj
import Common.Tools.Challenge

/-! # The first pass of the second batch -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (KeyTest gram cross)
open MoulinCores.Circuits (Bit number)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {X : F.Rules} {M : Mode F} {k₀ : Option Public}

theorem lifted_keyAt (s : Pair) (e : Entry) : lifted s (F.keyAt e) = coefficient s e + 4 := by
  have h : ∃ e', F.keyAt e' = F.keyAt e := ⟨e, rfl⟩
  rw [lifted, dif_pos h, F.keyAt.injective h.choose_spec]
theorem tested_mem {s : Pair} (h : KeyTest s) (i : Bool) : 0 ≤ tested s i ∧ tested s i ≤ cap i := by
  have z {n : ℕ} (v : Vec n ℤ) : 0 ≤ cross v v 0 := by
    rw [cross, Finset.sum_apply]
    exact sum_nonneg fun j _ => by rw [← Negacyclic.dot_eq]; exact sum_nonneg fun _ _ => mul_self_nonneg _
  cases i
  · exact ⟨add_nonneg (z s.1) (mul_nonneg (by norm_num) (z s.2)), h.1⟩
  · exact ⟨by simp only [tested, if_true, MoulinCores.sideSquares]; positivity, h.2⟩
theorem laned_used (ok : F.Ok) (ρ) : (F.shape ρ .laned).used = univ := (ok.shapes ρ .laned).1
theorem plain_used (ok : F.Ok) (ρ) : (F.shape ρ .plain).used = univ := (ok.shapes ρ .plain).1

/-- A carried wire with lanes starts with the slots of the first batch. -/
theorem carried_value (ok : Setup F X C C') (hw : Rewrites C' M.change) {s} (h : Reach C C' X M k₀ s) {g} (a : Passed s.2 .first g) {P : F.setting.Program}
    {ρ x} (ro : P.role ρ x = .carried ρ g x (F.same ρ)) (sh : P.shape ρ x = F.shape ρ .laned) (out : (F.firstBatch.program (X .first)).output ρ x)
    (sh₀ : (F.firstBatch.program (X .first)).shape ρ x = F.shape ρ .laned) (pv piece shift) :
    (P.start C' (givenOf s.2 P) pv piece shift).1 ρ x = slotsAt s.2 g ρ x := by
  obtain ⟨r, B, y, hr, hx, hg⟩ := a
  obtain ⟨w, z, c⟩ := h.filled ok hw hr hg
  have pr : F.firstBatch.program (X .first) = B.prog := Option.some.inj (h.1.program hr hx)
  rw [← pr] at c
  have gv : givenOf s.2 P ρ x = fun j => point (s.2.outs j g) ρ x := by
    funext j
    simp [givenOf, Program.given, ro, sh, point, outs_eq c, Program.outs, out, sh₀, Frame.same]
  funext a
  simp only [Program.start, ro, gv, sh]
  rw [Ring.Shape.values_on _ _ _ (laned_used ok.frame ρ ▸ mem_univ a)]; rfl

/-- A sum of outputs with all slots has equal points if it has equal slots. -/
theorem line_points {ρ} (l : F.setting.Line ρ) {P : F.setting.Program} {e e' : F.setting.Func} {g W W' y} (h : e.made g = some (P.outs C' W y))
    (h' : e'.made g = some (P.outs C' W' y)) (ho : ∀ t ∈ l.terms, P.output ρ t.2 ∧ (P.shape ρ t.2).used = univ)
    (eq : ∀ a, l.at (W.1 ρ · a) = l.at (W'.1 ρ · a)) (j) : l.at (point (e.outs j g) ρ) = l.at (point (e'.outs j g) ρ) := by
  have has {e : F.setting.Func} {W} (h : e.made g = some (P.outs C' W y)) : (F.kind ρ).toRing.Has (.id _) univ (#C' + #(univ : Finset F.σ) - 1)
      (fun j => l.at (point (e.outs j g) ρ)) fun a => l.at (W.1 ρ · a) := by
    refine (Ring.Has.list_sum l.terms (y := fun t j => t.1 * point (e.outs j g) ρ t.2) (m := fun t a => t.1 * W.1 ρ t.2 a) fun t ht => ?_).add (.const ..)
    obtain ⟨m, em, hm⟩ := Ring.has_fill (k := (F.kind ρ).toRing) univ C' (W.1 ρ t.2) (y ρ t.2) univ
    exact (hm.congr (fun j _ => by rw [point_outs h (ho t ht).1, (ho t ht).2]) fun a => em a (mem_univ a)).const_mul t.1
  rw [(has h).eq_fill (subset_univ C') ⟨F.base, mem_univ _⟩ le_rfl (mem_univ j), (has h').eq_fill (subset_univ C') ⟨F.base, mem_univ _⟩ le_rfl (mem_univ j)]
  exact congrFun (Ring.fill_congr (fun a _ => eq a) fun l hl => by rw [known_congr h h' hl]) j

namespace Case
variable {c : Case} {μ b : Sums} {u v : Right c.F}
theorem Pair'.second_pass (h : c.Pair' μ b u v) {i n rid g g₀ o x piece shift y} {B B' : c.F.setting.Record} (hB : u.1.2.records rid = some B)
    (hB' : v.1.2.records rid = some B') (hx : B.x = .inl (.second g₀ o, x)) (new : u.1.2.made g = none) (hp : piece ∈ B.prog.pieces.support) (hs : B.prog.Within shift) :
    Seconds c.key.2 (Over.firstAt u.1.2 i n rid g B (B.prog.outs c.C' (valuesOf c.C' u.1.2 B piece shift) y))
      (Over.firstAt v.1.2 i n rid g B' (B.prog.outs c.C' (valuesOf c.C' v.1.2 B' piece shift) y)) g₀ o g := by
  have tw := veiled_eq (show veiled c.C' B = veiled c.C' B' by simpa [hB, hB'] using h.alike.funcs.records rid)
  have a := h.left.second_first hB hx
  have a' := h.right.second_first hB' (tw.1 ▸ hx)
  have ne : g₀ ≠ g := fun e => by have := h.made_of a; rw [e, new] at this; cases this
  have pr : (c.F.secondBatch g₀ o).program (c.X (.second g₀ o)) = B.prog := Option.some.inj (h.left.1.program hB hx)
  have fs := (h.alike.firsts g₀ a).1
  simp only [valuesOf, ← tw.2.1]
  rw [← pr] at hp hs ⊢
  set P := (c.F.secondBatch g₀ o).program (c.X (.second g₀ o))
  have hP : P.Sane := sane_sketch c.ok.frame (o := .second g₀ o) rfl _
  have hw := begins_start hP c.C' (givenOf u.1.2 P) (fun j => (B.priv j).getD 0) hp hs
  have hw' := begins_start hP c.C' (givenOf v.1.2 P) (fun j => (B'.priv j).getD 0) hp hs
  have cv {ρ z} (ro : P.role ρ z = .carried ρ g₀ z (c.F.same ρ)) sh out sh₀ := carried_value c.ok (rewrites_setKey c.key) h.left a ro sh out sh₀ (fun j => (B.priv j).getD 0) piece shift
  have cv' {ρ z} (ro : P.role ρ z = .carried ρ g₀ z (c.F.same ρ)) sh out sh₀ :=
    carried_value c.ok (rewrites_blank c.dealer (shownKey c.key)) h.right a' ro sh out sh₀ (fun j => (B'.priv j).getD 0) piece shift
  generalize P.start c.C' (givenOf u.1.2 P) (fun j => (B.priv j).getD 0) piece shift = w at *
  generalize P.start c.C' (givenOf v.1.2 P) (fun j => (B'.priv j).getD 0) piece shift = w' at *
  have m₁ : (Over.firstAt u.1.2 i n rid g B (P.outs c.C' (P.last w) y)).made g = some (P.outs c.C' (P.last w) y) := by simp [Over.firstAt]
  have m₂ : (Over.firstAt v.1.2 i n rid g B' (P.outs c.C' (P.last w') y)).made g = some (P.outs c.C' (P.last w') y) := by simp [Over.firstAt]
  refine ⟨fun e z => ?_, fun ho j k => ?_⟩
  · have us : z ∈ (P.shape .res (.copy e)).used := (plain_used c.ok.frame .res).symm ▸ mem_univ z
    rw [slotsAt_outs c.ok m₁ ⟨_, rfl, rfl⟩ us, slotsAt_outs c.ok m₂ ⟨_, rfl, rfl⟩ us, second_copy c.ok.frame hw, second_copy c.ok.frame hw',
      RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, copyOf, copyOf, cv (ρ := .res) (z := .r _ _) rfl rfl ⟨_, rfl, rfl⟩ rfl,
      cv' (ρ := .res) (z := .r _ _) rfl rfl ⟨_, rfl, rfl⟩ rfl, fs.r, lifted_keyAt]
    ring
  · rw [trueOpened_same (outs_ne ne)] at ho
    have b₁ (t) := cv (ρ := .bit) (z := .maskBit t) rfl rfl ⟨_, rfl, rfl⟩ rfl
    have b₂ (t) := cv' (ρ := .bit) (z := .maskBit t) rfl rfl ⟨_, rfl, rfl⟩ rfl
    refine line_points (ρ := .bit) _ m₁ m₂ (fun t ht => ?_) (fun z => ?_) j
    · simp only [lin, wire, List.mem_flatMap, List.mem_map, List.mem_singleton] at ht
      obtain ⟨q, -, _, rfl, rfl⟩ := ht
      exact ⟨⟨_, rfl, rfl⟩, laned_used c.ok.frame .bit⟩
    · rw [second_less c.ok.frame hw (fun t a => by rw [b₁]; exact (fs.bits t a).1), second_less c.ok.frame hw' fun t a => by rw [b₂]; exact (fs.bits t a).2]
      refine congrArg _ (funext fun l => sum_congr rfl fun q hq => ?_)
      rw [← (mem_filter.1 hq).2]
      have r₁ : (number fun t => bitAt w (.maskBit t) (c.F.maskAt q)) = maskIn u.1.2 g₀ (c.F.maskAt q) := by simp only [bitAt, b₁, maskIn]
      have r₂ : (number fun t => bitAt w' (.maskBit t) (c.F.maskAt q)) = o.number q := by rw [ho, ← (fs.mask q).1]; simp only [bitAt, b₂, maskIn]
      obtain ⟨t₀, t₁⟩ := tested_mem c.test q
      have hD := (fs.mask q).2; rw [← ho] at hD
      have := compare_same (R := maskIn u.1.2 g₀ (c.F.maskAt q)) (Y := (tested c.key.2 q).toNat) (y := cap q) (D := o.number q) (number_lt _) (by omega)
        (by cases q <;> norm_num [cap]) (by cases q <;> norm_num [cap]) (by omega)
      rw [r₁, r₂]; exact congrArg (fun x : Bit => (x.val : c.F.bits.A)) this
end Case

end LargeTables.Run.Blank
