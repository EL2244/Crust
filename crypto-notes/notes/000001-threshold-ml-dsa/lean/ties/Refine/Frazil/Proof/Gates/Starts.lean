import Refine.Frazil.Proof.Gates.Computes
import Refine.Frazil.Proof.Batch.Layout
import Refine.Frazil.Proof.Tables.Laws
import Refine.SeedEngine.Proof.Program.Spread
/-! # The written top tables, the empty program and fair bits -/
noncomputable section
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil frazil.tables.data Refine.SeedEngine Refine.SeedEngine.Batch
open frazil.tables (Table)
open frazil.batch (Builder)
open seed_engine.program (Program Wire)
namespace Starts

def VariedAt (T : ℕ × List (U64 × U8)) (w k₀ : ℕ) : Prop := k₀ + 1 < 2 ^ w ∧ (∃ j < 2 ^ w, ∃ b < T.1, (T.2[j]!).1.val.testBit b) ∧
  ∃ j < 2 ^ w, (j = 0 ↔ (T.2[j]!).2.val ≠ 0)
instance (T w k) : Decidable (VariedAt T w k) := by unfold VariedAt; infer_instance
theorem varied_of {T : Table} {v w k} (e : read T = v) (h : VariedAt v w k) : Varied T w k := by subst e; exact h
theorem varied (row : profile.Row) : tables.constants row ⦃ κ => Varied κ.top (Nat.log 2 (model row).cells) (model row).k₀ ⦄ := by
  cases row
  · exact spec_mono three_spec fun _ h => varied_of h.2.2.2 (by decide +kernel)
  · exact spec_mono two_spec fun _ h => varied_of h.2.2.2 (by decide +kernel)
  · exact spec_mono small_spec fun _ h => varied_of h.2.2.2 (by decide +kernel)

theorem empty {c : Program} (all fixed) (h : Spread.Built c 0) : let b : Builder := ⟨c, all, fixed, vector []⟩
    Room b 0 ∧ ∀ k x u, Clear k c.plan x u := by
  have a := h.sound.lengths.1
  have l := h.sound.lines_le
  refine ⟨⟨⟨0, le_rfl, h⟩, by simp [vector]⟩, fun k x u => ⟨fun w _ _ i _ => by have := i.1; omega, fun L hL => ?_⟩⟩
  have := List.length_pos_of_mem hL; omega

/-- b' adds drawn wires to b, and nothing that a record reads. -/
structure Go (b b' : Builder) : Prop where
  ext : Build.Extends b.program b'.program
  lines : b'.program.plan.lines = b.program.plan.lines
  same : b'.fixed = b.fixed ∧ b'.opened = b.opened
  on : ∀ b₀, Continues b₀ b → Continues b₀ b'
  drawn : ∀ w, b.program.plan.nodes.val.length ≤ w → w < b'.program.plan.nodes.val.length → ∃ g i, (node b'.program.plan w).op = .Drawn g i
variable {b b' b'' : Builder} {k : ℕ}
theorem Go.op (g : Go b b') {w} (h : w < b.program.plan.nodes.val.length) : (node b'.program.plan w).op = (node b.program.plan w).op := by
  rw [(g.ext.nodes.2 w h).1]
theorem Go.refl (b : Builder) : Go b b := ⟨.refl _, rfl, ⟨rfl, rfl⟩, fun _ h => h, fun _ _ _ => by omega⟩
theorem Go.trans (g : Go b b') (h : Go b' b'') : Go b b'' := ⟨g.ext.trans h.ext, h.lines.trans g.lines, ⟨h.same.1.trans g.same.1, h.same.2.trans g.same.2⟩,
  fun a t => h.on a (g.on a t),
  fun w x y => (lt_or_ge w b'.program.plan.nodes.val.length).elim (fun z => h.op z ▸ g.drawn w x z) fun z => h.drawn w z y⟩

variable (W : Words64)
include W
theorem source_go {s : ℕ} (n : Usize) (h : Room b s) (hs : s + (2 * n.val + 4) < 2 ^ 31) :
    Frazil.Batch.call (fun _ => Script.source .Bit n.val) b ⦃ r => Room r.2 (s + (2 * n.val + 4)) ∧ Go b r.2 ∧
      r.1.val = b.program.plan.nodes.val.length ∧ Build.Has r.2.program r.1.val ∧ IsWire r.2.program.plan r.1.val .Bit n.val ⦄ := by
  obtain ⟨⟨r, hr, B⟩, ho⟩ := h
  have S := B.sound
  have ok : (Build.Call.source .All .Bit n).Ok b.program := .inl (.inl rfl)
  have ck : (Build.Call.source .All .Bit n).cost b.program ≤ 2 * n.val + 4 := by simp only [Build.Call.cost, Build.room]; omega
  have e := ((Spread.calls_holds.1 W).2 b.program).2.2.1 .All .Bit n ⟨r, B, ok, by omega⟩
  have x := S.extends _ ok (by omega)
  have len := S.lengths.1
  obtain ⟨y, nd, y1, y2, g, i, y3⟩ : ∃ y : seed_engine.program.Node, (Build.source .All .Bit n b.program).2.plan.nodes.val =
      b.program.plan.nodes.val ++ [y] ∧ y.ring = .Bit ∧ y.count = n ∧ ∃ g i, y.op = .Drawn g i := ⟨_, S.snoc_nodes _, rfl, rfl, _, _, rfl⟩
  have v : (Build.source .All .Bit n b.program).1.val = b.program.plan.nodes.val.length :=
    Build.word_val (n := b.program.plan.nodes.val.length) (by omega)
  have nn : node (Build.source .All .Bit n b.program).2.plan b.program.plan.nodes.val.length = y := by simp [node, nd]
  unfold Frazil.Batch.call Script.source
  dsimp only
  rw [Refine.Frazil.Batch.word_self, e, Frazil.Batch.map_ok]
  refine .ret ⟨⟨⟨_, le_rfl, .call _ B ok (by omega) hs⟩, by dsimp only; omega⟩, ⟨x, rfl, ⟨rfl, rfl⟩,
    fun _ t => Gates.continues_up (Gates.go_call B (.source .All .Bit n) trivial ok (by omega)) t, fun w a d => ?_⟩, v, ?_, ?_⟩
  · dsimp only at d ⊢
    obtain rfl : w = b.program.plan.nodes.val.length := by rw [nd] at d; simp at d; omega
    exact ⟨g, i, by rw [nn, y3]⟩
  · dsimp only
    rw [v]
    refine ⟨by simp [nd], fun t ht _ q => ?_⟩
    obtain ⟨a, ha, q⟩ := Option.map_eq_some_iff.1 q
    have := (S.steps t ht).2.2.2.2 a ha
    omega
  · dsimp only
    rw [v]
    exact ⟨by simp [nd], by rw [nn, y1], by rw [nn, y2]⟩
theorem fair_go (n : Usize) : ∀ (l : List ℕ) (b : Builder) (s : ℕ), Room b s → s + l.length * (2 * n.val + 4) < 2 ^ 31 →
    l.mapM (fun _ => Frazil.Batch.call fun _ => Script.source .Bit n.val) b ⦃ r => Room r.2 (s + l.length * (2 * n.val + 4)) ∧ Go b r.2 ∧
      r.1.length = l.length ∧ r.1.Nodup ∧ ∀ w ∈ r.1, b.program.plan.nodes.val.length ≤ w.val ∧ Build.Has r.2.program w.val ∧
        IsWire r.2.program.plan w.val .Bit n.val ⦄
  | [], b, s, h, _ => .ret ⟨by simpa using h, .refl b, rfl, by simp, by simp⟩
  | a :: l, b, s, h, hs => by
    rw [List.length_cons, show s + (l.length + 1) * (2 * n.val + 4) = s + (2 * n.val + 4) + l.length * (2 * n.val + 4) by ring] at *
    rw [List.mapM_cons, run_bind]
    refine spec_bind (source_go W n h (by omega)) fun ⟨w, d⟩ ⟨p1, p2, p3, p4, p5⟩ => ?_
    rw [run_bind]
    refine spec_bind (fair_go n l d _ p1 hs) fun ⟨ws, d'⟩ ⟨q1, q2, q3, q4, q5⟩ => ?_
    dsimp only at *
    refine .ret ⟨q1, p2.trans q2, by simp [q3], List.nodup_cons.2 ⟨fun m => ?_, q4⟩, List.forall_mem_cons.2 ⟨⟨p3.ge, q2.ext.has _ p4, q2.ext.isWire p5⟩,
      fun y hy => ⟨p2.ext.nodes.1.trans (q5 y hy).1, (q5 y hy).2⟩⟩⟩
    have := (q5 w m).1; have := p5.1; omega
end Starts

theorem builderStarts [frazil.Ext] (W : Words64) : BuilderStarts := by
  refine ⟨Starts.varied, fun p t a all fixed v => ?_, fun b s count k h hs => ?_⟩
  · have B : Spread.Built (Build.new t a) 0 := .new _ _ 0 v (by norm_num)
    rw [Frazil.Batch.program_on, (Spread.calls_holds.1 W).1 t a v, bind_tc_ok]
    split
    · exact .ret (Starts.empty all fixed B)
    · rw [(Spread.calls_holds.2 _).1]
      exact .ret (Starts.empty all fixed B.onCovering)
  · obtain ⟨y, e, p1, p2, p3, p4, p5⟩ := spec_imp_exists (Starts.fair_go W k (List.range count.val) b s h (by simpa using hs))
    have q := ((Frazil.Batch.fair_sim b count k).mono fun a z r => (Prod.ext (by simpa using r.1) r.2.2 : (a.1.val, a.2) = z)).eq
    rw [show Frazil.Batch.fair count.val k.val b = ok y from e, map_eq_pure_bind] at q
    obtain ⟨r, e1, e2⟩ := bind_inv q
    obtain rfl : (r.1.val, r.2) = y := Result.ok_injective e2
    rw [e1]
    rw [List.length_range] at p1 p3
    exact .ret ⟨p1, p2.same.2, p2.on _ (Gates.continues_refl b), p3, p4,
      fun w hw => ⟨(p5 w hw).1, p2.drawn _ (p5 w hw).1 (p5 w hw).2.2.1, fun _ _ => ⟨(p5 w hw).2.1, (p5 w hw).2.2, fun _ => rfl⟩⟩⟩

end Refine.Frazil.Tables.Proof
