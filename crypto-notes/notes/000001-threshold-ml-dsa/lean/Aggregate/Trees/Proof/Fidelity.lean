import Aggregate.High.Proof.Parts
import Aggregate.Trees.Proof.Nodes
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Inner.Tables

/-! # Witnesses give nodes -/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Tree.Rec Aggregate.Descent
open Aggregate.Iop.Fidelity.Tie (read mats addrOf Cert layOf)
open Aggregate.Iop.Fields (K E2 E4)

variable {σ : ℕ → K} {tables : Size → List (ClaimFold.Entry E4)} {c : Size}

open Aggregate.Iop.Fidelity.OneMessagePinned Aggregate.Iop.Fidelity.PinsTie in
open Aggregate.Iop.Fidelity.Pinned (opened tied_unit parts_ok) in
theorem inner_forced {f : Files} (hc : c ∈ sizes) {t} (ht : t ∈ pinnedClasses) (hn : t.1.n = c.ln) {L}
    (hL : Tie.read (f.middle c) = some L) (h : Stack.listOk (Stack.wants t.2) c.lay c.ln 19 L = true) :
    ∃ x ∈ PinsTie.classes, x.c.n = c.ln ∧ InnerForced f.entries c x := by
  obtain ⟨x, hx, v, e, hv, hw, hxn, hp⟩ : ∃ x ∈ PinsTie.classes, ∃ v, c.inner = (rekey x v).c ∧ v.length = 7 ∧
      (∀ a ∈ v, a < 2 ^ 64) ∧ x.c.n = c.ln ∧ x.pins.n = x.c.n := by
    simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨⟨Pins.c8, pins8, tabs8⟩, .head _, inner8.vk, rfl, rfl, by decide, rfl, rfl⟩
    all_goals exact ⟨⟨Pins.c10, pins10, tabs10⟩, .tail _ (.head _), inner10.vk, rfl, rfl, by decide, rfl, rfl⟩
  have cz : 19 = max 19 (t.1.n + 9) := by
    simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> rw [hn] <;> rfl
  have hk := (High.stacked_of ht hL cz (hn ▸ h)).2
  rw [Pinned.class_of hx ht (hn.trans (hp.trans hxn).symm)] at hk
  refine ⟨x, hx, hxn, fun σ lanes com bm => ?_⟩
  have T := tied_unit limbs.U
  obtain ⟨⟨c1, c2, c3, c4, c5, c6, -⟩, -⟩ := class_all x hx false stack
  have mem : ((kind x).cls.pins, (kind x).cls.tabs) ∈ pinnedClasses := by
    rw [← has_all.1]; exact List.mem_map.2 ⟨x, hx, rfl⟩
  have bk := before_kind x hx
  simp only [kind, List.append_assoc, List.append_cancel_left_eq] at bk
  have F := Top.forces_wide pinned_tables Top.inner_sound Q (Shown.unit limbs.U) embAlg Q.limb σ _ _
    ((rekey x v).c.top false stack) (All.parts ops Q.limb x.c false) (kind (rekey x v)).cls (salt ops) (opened σ) _ _ _ _
    19 (Stack.keyOf L) lanes com bm T mem c1 c2 (congrArg (· + 20) c3) c4 c5 hv
    (((List.append_assoc _ _ _).trans (congrArg (v ++ ·) bk)).trans (List.append_assoc _ _ _).symm) fun b s cl m =>
      have hH := has_wide x b s cl m 0
      have a := (agree_all x hx false stack _ rfl hH).1
      ⟨⟨a.1, a.2, ⟨a.3.1, a.3.2.1, a.3.2.2.1, a.3.2.2.2.1, fun z hz => (List.mem_append.1 hz).elim (hw z) fun hz =>
          a.3.2.2.2.2.1 z (List.mem_append_right _ hz), by
          have := a.3.2.2.2.2.2; rw [c6] at this; exact (hv.symm ▸ this :)⟩, a.4, a.5, a.6⟩, hk _ _ _ rfl,
        fun hZ => have p := parts_ok T hx false stack rfl σ hH rfl hZ
          ⟨p.1, p.2, p.3, p.4, p.5, p.6, p.7⟩⟩
  rw [e, show f.entries c = Stack.keyOf L by rw [Files.entries, hL]; rfl, ← hxn]
  refine F.mono fun o h1 ⟨_, a, e⟩ => ⟨five a, fun m hm => ?_⟩
  have e := e m hm
  have su := steps_unit (rekey x v) stack limbs.U
  erw [su] at e
  exact forces_salt (fun l _ => vk_var (X := limbs) _) e

/-- The middle system with the field of the outer proof, which the relation does not read. -/
def narrow (z : More.Pinned) (ty : ℕ) (Ms : ℕ → Fin 4 → ℕ → ℕ → E4) (st : List K) : Sys K E2 E4 :=
  ⟨z.ly, 0, z.MU, z.M, z.lty, ty, Ms, p0L, p1L, β, st⟩

theorem wrap_passes (hF : Core.FoldStmt) (hc : c ∈ sizes) {x} (hx : x ∈ PinsTie.classes) (hn : x.c.n = c.ln)
    (hI : InnerForced tables c x) (hs : small c = true) (g : Fidelity.Good limbs σ (wholeWrap ops Q.limb c {}).2) :
    Passes tables (wrapNode tables c σ) ∧ ∃ u y, wrapNode tables c σ = .wrap (middleOf tables c (stated σ)) u y := by
  have S : Spec limbs σ (wholeWrap ops Q.limb c) _ := spec_wrap hF hc hx hn hI
  have := (S {} g).2
  unfold small at hs
  unfold wrapNode
  generalize (wholeWrap ops Q.limb c {}).1 = r at this hs ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hs
  obtain ⟨solid, a, -, b⟩ := Built.shortLog_view (X := limbs) (σ := σ) hs.1
  refine ⟨this ⟨a, b, fun o ho w hw => ?_, solid⟩, _, _, rfl⟩
  have eo : (Top.runOf limbs embAlg σ (c.inner.top false stack) (Pinned.opened σ) r.1.left.rest).opened =
      (r.1.left.rest.1.opened ++ r.1.left.rest.1.rest.opened).map (Paths.Opn.read σ) := by rw [List.map_append]; rfl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (eo ▸ ho)
  obtain ⟨p1, -, p2⟩ := (Built.shortPath_iff (hs.2 q hq)).map (vk σ)
  exact (List.mem_cons.1 hw).elim (· ▸ p1) (p2 w)
theorem join_passes (hR : Core.RowsStmt) (hF : Core.FoldStmt) (hc : c ∈ sizes) (g : Fidelity.Good limbs σ (wholeJoin ops c {}).2) :
    Passes tables (joinNode tables c σ) ∧ ∃ y z s, joinNode tables c σ = .join (middleOf tables c (stated σ)) y z s := by
  have S : Spec limbs σ (wholeJoin ops c) _ := spec_join (tables := tables) hR hF hc
  have := (S {} g).2
  rw [show joinNode tables c σ = joinOf tables c σ (wholeJoin ops c {}).1 from rfl]
  generalize (wholeJoin ops c {}).1 = r at this ⊢
  obtain ⟨y, z, e, p⟩ := this
  obtain ⟨kids, sw, a⟩ := r
  obtain rfl : kids = [y, z] := e
  exact ⟨p, _, _, _, rfl⟩
theorem outer_passes (hR : Core.RowsStmt) (hF : Core.FoldStmt) (hc : c ∈ sizes) {k : ℕ} (hk : 0 < k ∧ k ≤ 4)
    (g : Fidelity.Good limbs σ (wholeOuter ops c k {}).2) : Passes tables (outerNode tables c σ k) ∧
      ∃ ys, outerNode tables c σ k = .outer (c, publicAt c (stated σ) c.lowerKey) (setAt (stated σ) 216 c.words)
        (c, accOf (stated σ)) ys ∧ (∀ y ∈ ys, 2 * y.1.level + 63 ≤ stated σ c.bound) ∧
        ∀ i ∈ setAt (stated σ) 216 c.words, ∃ y ∈ ys, ∃ r, i ∈ (y.1.tuple r).set := by
  have S : Spec limbs σ (wholeOuter ops c k) _ := spec_outer (tables := tables) hR hF hc hk
  have := (S {} g).2
  unfold outerNode
  generalize (wholeOuter ops c k {}).1 = r at this ⊢
  exact ⟨this.1, _, rfl, this.2⟩

theorem witness_narrow {y : More.Pinned} {ty Ms st W} (h : (y.system ty Ms st).sys.Witness W) :
    (narrow y ty Ms st).Witness W := by
  have e (j x) : (narrow y ty Ms st).MW W j x = (y.system ty Ms st).sys.MW W j x := by
    unfold Sys.MW; rfl
  obtain ⟨a, ⟨⟨b, c⟩, d, f⟩, g⟩ := h
  exact ⟨a, ⟨⟨by simp only [e]; exact b, by simp only [e]; exact c⟩, by simp only [e]; exact d, f⟩, g⟩
theorem middle_good {y : More.Pinned} {ly ty bytes P s st W} (h : Rec.tie ly ty bytes P s = true)
    (hl : ∀ ty Ms st, layOf (narrow y ty Ms st) = ly) (h1 : st.head? = some 1)
    (hW : (y.system ty ((Tie.read bytes).elim 0 mats) st).sys.Witness W) :
    Fidelity.Good limbs (fun v => W (y.ly.phys (addrOf ly P v))) s ∧
      ∀ i < 2 ^ y.ly.sl, stated (fun v => W (y.ly.phys (addrOf ly P v))) i = numbers st i :=
  good_of_tie (S := narrow y ty ((Tie.read bytes).elim 0 mats) st) h (hl _ _ _) rfl rfl h1 (witness_narrow hW)
theorem middle_lay (hc : c ∈ sizes) :
    (∀ ty Ms st, layOf (narrow (Core.pinned c) ty Ms st) = c.lay) ∧ c.kind.len ≤ 2 ^ (Core.pinned c).ly.sl := by
  simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> exact ⟨fun _ _ _ => rfl, by decide⟩
attribute [local irreducible] wrapNode joinNode
theorem node_one (f : Files) (c W) : f.node c 1 W =
    wrapNode f.entries c fun v => W ((Core.pinned c).ly.phys (addrOf c.lay (f.middlePlace c 1) v)) := by
  rw [Files.node, if_pos rfl]
theorem node_zero (f : Files) (c W) : f.node c 0 W =
    joinNode f.entries c fun v => W ((Core.pinned c).ly.phys (addrOf c.lay (f.middlePlace c 0) v)) := by
  rw [Files.node, if_neg zero_ne_one]

theorem middle_of (hR : Core.RowsStmt) (hF : Core.FoldStmt) : MiddleFidelity := by
  intro f hT c hc code hcode st W h1 hW x
  obtain ⟨t0, t1, sm, t, ht, hn, L, hL, hs⟩ := hT.1 c hc
  have lay := middle_lay hc
  obtain rfl | rfl : code = 1 ∨ code = 0 := by omega
  · obtain ⟨g, e⟩ := middle_good t1 lay.1 h1 hW
    obtain ⟨y, hy, hn', hI⟩ := inner_forced hc ht hn hL hs
    obtain ⟨p, u, z, q⟩ := wrap_passes hF hc hy hn' hI sm g
    rw [middle_congr fun i hi => e i (hi.trans_le lay.2)] at q
    rw [node_one]
    exact ⟨p, .inl ⟨u, z, q⟩⟩
  · obtain ⟨g, e⟩ := middle_good t0 lay.1 h1 hW
    obtain ⟨p, u, z, s, q⟩ := join_passes (tables := f.entries) hR hF hc g
    rw [middle_congr fun i hi => e i (hi.trans_le lay.2)] at q
    rw [node_zero]
    exact ⟨p, .inr ⟨u, z, s, q⟩⟩

theorem outers_fit : ∀ o ∈ outers, o.2.1.bound < 2 ^ o.2.2.2.sl ∧ 0 < o.2.2.1 ∧ o.2.2.1 ≤ 4 := by decide
theorem outers_size : ∀ o ∈ outers, o.2.1 ∈ sizes := by simp [outers, sizes]

theorem outer_of (hR : Core.RowsStmt) (hF : Core.FoldStmt) : OuterFidelity := by
  intro f hT o ho S W hl hty hβ hM h1 hW c w n
  obtain ⟨g, e⟩ := good_of_tie (hT.2 o ho) hl hβ (by rw [hty, hM]) h1 hW
  obtain ⟨p, ys, q, r, t⟩ := outer_passes (tables := f.entries) hR hF (outers_size o ho) (outers_fit o ho).2 g
  clear g
  generalize hσ : (fun v => W (S.ly.phys (addrOf o.2.2.2 (f.outerPlace o.1) v))) = σ at e q r t
  have e' : ∀ i ≤ c.bound, stated σ i = w i := fun i hi => e i (by
    rw [show S.ly.sl = o.2.2.2.sl from congrArg (·.sl) hl]; exact hi.trans_lt (outers_fit o ho).1)
  have b : c.bound = 216 + c.words + 34 := rfl
  have s : setAt (stated σ) 216 c.words = setAt w 216 c.words :=
    filter_congr fun i hi => by rw [e' _ (by have := mem_range.1 hi; omega)]
  have u : publicAt c (stated σ) c.lowerKey = publicAt c w c.lowerKey := List.map_congr_left fun i hi => e' i (by
    simp only [List.mem_append, List.mem_range'_1, Size.lowerKey, Size.message] at hi; omega)
  have a : accOf (stated σ) = accOf w := by
    have : ∀ i ≤ 45, ((List.range 4).map fun l => Fields.word (stated σ (32 + 4 * i + l))) =
        (List.range 4).map fun l => Fields.word (w (32 + 4 * i + l)) := fun i hi =>
      List.map_congr_left fun l hl => by rw [e' _ (by have := List.mem_range.1 hl; omega)]
    exact Prod.ext (funext fun k => congrArg (Fold.el limbs embAlg) (this _ (by omega)))
      (congrArg (Fold.el limbs embAlg) (this _ le_rfl))
  rw [s, u, a] at q
  rw [s] at t
  rw [e' _ le_rfl] at r
  subst hσ
  exact ⟨p, ys, q, r, t⟩

end Aggregate.Tree
