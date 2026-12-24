import Refine.SeedEngineFirm.Statement.HonestBatch
import Refine.SeedEngineFirm.Proof.Builder.Built
import Refine.SeedEngineFirm.Proof.Builder.Closes.Stages
import Refine.SeedEngine.Proof.Full.Finish.Keep
/-! # The link of a built batch enters values on shown wires -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Parts
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngineFirm.Builder Refine.SeedEngineFirm.Builder.Closing
open seed_engine.program hiding Ring Unit
open Build (word vec snoc need opening ownersOf word_val vec_val snoc_val need_refused Makes)
open Full (Firm everyLine)
open Full.Closed (Good)
variable {c d e : Program} {k n : ℕ} {w : Wire}

/-- d has the wires of c and at most k more. -/
def Ext (k : ℕ) (c d : Program) : Prop := c.plan.nodes.val <+: d.plan.nodes.val ∧ d.plan.nodes.val.length ≤ c.plan.nodes.val.length + k
theorem Ext.trans (a : Ext k c d) (b : Ext n d e) : Ext (k + n) c e := ⟨a.1.trans b.1, by have := a.2; have := b.2; omega⟩
theorem Ext.of {l} (h : d.plan.nodes.val = c.plan.nodes.val ++ l) : Ext l.length c d := ⟨h ▸ List.prefix_append .., by simp [h]⟩
def Told (c : Program) (w : Wire) : Prop := w.val < c.plan.nodes.val.length ∧ (node c.plan w.val).op = .Shown
theorem Told.mono (h : Told c w) (p : c.plan.nodes.val <+: d.plan.nodes.val) : Told d w :=
  ⟨h.1.trans_le p.length_le, by rw [show node d.plan w.val = node c.plan w.val from Build.getElem!_prefix p h.1]; exact h.2⟩
theorem ext_drawn (h : c.plan.nodes.val.length + 1 < 2 ^ 32) (u y r k z) : Ext 1 c (Full.drawn u y r k z c).2 :=
  let ⟨_, _, e⟩ := Full.Code.drawn_nodes h u y r k z; .of e
theorem ext_masked (h : c.plan.nodes.val.length + 2 < 2 ^ 32) (s y U) : Ext 2 c (Full.masked s y U c).2 ∧ Told (Full.masked s y U c).2 (Full.masked s y U c).1 := by
  obtain ⟨x, e⟩ := Full.Code.masked_nodes h s y U
  have v : (Full.masked s y U c).1.val = c.plan.nodes.val.length + 1 := word_val (n := c.plan.nodes.val.length + 1) (by omega)
  refine ⟨.of e, ?_⟩
  unfold Told node
  rw [v, e]
  simp
theorem ext_given (h : c.plan.nodes.val.length + 1 < 2 ^ 32) (r k t U) : Ext 1 c (Full.given r k t U c).2 :=
  .of (l := [_]) (snoc_val (v := c.plan.nodes) _ h)
theorem ext_dealer (h : c.plan.nodes.val.length + 6 < 2 ^ 32) (after all j) : let r := Full.dealer after all j c
    Ext 6 c r.2 ∧ ∀ u ∈ r.1.sums.val, ∃ j, (j, u) ∈ all := by
  rw [Full.Closed.dealer_eq]
  dsimp only
  refine ⟨?_, fun u hu => ?_⟩
  · generalize hx : (Full.masked _ _ _ _).2 = x
    have x1 : Ext 2 c x := hx ▸ (ext_masked (c := need c _) (by show c.plan.nodes.val.length + 2 < _; omega) ..).1
    have y (z : Program) (i) (q : Ext i c z) (li : i < 6) (r t U) := q.trans (ext_given (c := z) (by have := q.2; omega) .K r t U)
    generalize word (Full.Closed.depthOf ..) = r
    generalize word (after + 4) = t
    have a := y _ _ x1 (by omega) r t 0#u32
    generalize Full.given _ r t _ x = z at a ⊢
    replace a := y _ _ a (by omega) r t 0#u32
    generalize Full.given _ r t _ z.2 = z at a ⊢
    replace a := y _ _ a (by omega) r t 0#u32
    generalize Full.given _ r t _ z.2 = z at a ⊢
    exact y _ _ a (by omega) c.plan.terms.slots t 0#u32
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (Full.mem_vec hu)
    exact ⟨y.1, List.mem_of_mem_filter hy⟩
theorem ext_loop {α β : Type} (f : α → Makes β) (Q : β → Program → Prop) (mono : ∀ y c d, c.plan.nodes.val <+: d.plan.nodes.val → Q y c → Q y d)
    (l : List α) (hf : ∀ a ∈ l, ∀ d, c.plan.nodes.val <+: d.plan.nodes.val → d.plan.nodes.val.length + k < 2 ^ 32 →
      Ext k d (f a d).2 ∧ Q (f a d).1 (f a d).2) (h : c.plan.nodes.val.length + k * l.length < 2 ^ 32) :
    (Ext (k * l.length) c (l.mapM f c).2 ∧ ∀ y ∈ (l.mapM f c).1, Q y (l.mapM f c).2) ∧ (l.mapM f c).1.length = l.length :=
  Build.mapM_inv f l (fun i a d => Ext (k * i) c d ∧ ∀ y ∈ a, Q y d) c ⟨⟨List.prefix_rfl, le_rfl⟩, nofun⟩ fun i hi a d _ ⟨x, q⟩ => by
    have := Nat.mul_le_mul_left k (show i + 1 ≤ l.length from hi)
    have := x.2
    rw [Nat.mul_succ] at *
    obtain ⟨x', q'⟩ := hf _ (List.getElem_mem hi) d x.1 (by omega)
    exact ⟨x.trans x', fun y hy => (List.mem_append.1 hy).elim (fun m => mono _ _ _ x'.1 (q y m)) fun m => List.mem_singleton.1 m ▸ q'⟩
theorem link_told (h : c.plan.nodes.val.length ≤ 2 ^ 31) : ∀ D ∈ dealers (Full.link c).plan, ∀ u ∈ D.sums.val,
    Told (Full.link c) u.nu_bits ∧ Told (Full.link c) u.quotients := by
  have o1 : (ownersOf c.plan).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
  have coin {d : Program} (h : d.plan.nodes.val.length + 1 < 2 ^ 32) (t) : Ext 1 d (Full.coin t d).2 := ext_drawn h ..
  rw [Full.Closed.link_eq]
  dsimp only
  generalize Build.afterOf c.plan = after
  generalize hp : ((ownersOf c.plan).flatMap fun j => ([0, 1].filter (Full.Deals c.plan j)).map fun m => (j, m)) = pairs
  have p1 : pairs.length ≤ 64 := by
    rw [← hp, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 2 fun x hx => ?_).trans (by simp; omega)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    simpa using List.length_filter_le _ [0, 1]
  obtain ⟨⟨A, QA⟩, la⟩ := ext_loop (c := c) (k := 3) (fun x : ℕ × ℕ => Full.firstSums x.1 x.2) (fun y d => Told d y.2.2.2) (fun _ _ _ p q => q.mono p) pairs
    (fun x _ d _ b => by
      have a := ext_drawn (c := d) (by omega) .Source (.Known (word x.1) 0#u32) (if x.2 = 0 then .Residue else .Short) (word (if x.2 = 0 then 9 else 20)) false
      have := a.2
      exact (ext_masked (c := need _ _) (by exact lt_of_le_of_lt (Nat.add_le_add_right this 2) b) ..).imp_left a.trans) (by omega)
  generalize pairs.mapM (m := Makes) (fun x => Full.firstSums x.1 x.2) c = a at *
  have a2 := A.2
  have B := coin (d := a.2) (by omega) after
  generalize Full.coin after a.2 = b at *
  have b2 := B.2
  obtain ⟨⟨S, QS⟩, ls⟩ := ext_loop (c := b.2) (k := 2) (Full.secondSums after) (fun y d => Told d y.2.nu_bits ∧ Told d y.2.quotients)
    (fun _ _ _ p q => ⟨q.1.mono p, q.2.mono p⟩) a.1 (fun x hx d p t => by
      obtain ⟨x1, x2⟩ := ext_masked (c := need (Build.told _ d).2 _) (by exact t) _ (.Known (word x.1) 0#u32) (Build.one (word x.1))
      exact ⟨x1, (QA x hx).mono (B.1.trans (p.trans x1.1)), x2⟩) (by omega)
  generalize a.1.mapM (m := Makes) (Full.secondSums after) b.2 = s at *
  have s2 := S.2
  have E := coin (d := s.2) (by omega) (after + 2)
  generalize Full.coin (after + 2) s.2 = e at *
  have e2 := E.2
  obtain ⟨⟨D, QD⟩, ld⟩ := ext_loop (c := e.2) (k := 6) (Full.dealer after s.1) (fun y _ => ∀ u ∈ y.sums.val, ∃ j, (j, u) ∈ s.1) (fun _ _ _ _ q => q)
    (ownersOf c.plan) (fun j _ d _ t => ext_dealer t ..) (by omega)
  generalize (ownersOf c.plan).mapM (m := Makes) (Full.dealer after s.1) e.2 = d at *
  intro y hy u hu
  obtain ⟨j, m⟩ := QD y (Full.mem_vec hy) u hu
  exact ⟨(QS _ m).1.mono (E.1.trans D.1), (QS _ m).2.mono (E.1.trans D.1)⟩
theorem entered (h : Built c n) (hn : n + 2 ^ 24 < 2 ^ 31) : ∀ P ∈ finish c, Entered P := fun P e => by
  have S := h.sound
  unfold finish at e
  split at e
  swap
  · cases e
  obtain ⟨ok0, hr, -⟩ := ‹_ ∧ _›
  obtain rfl := Option.some.inj e
  obtain ⟨g, r, u⟩ := S.ruled ok0
  have nb := u.streams hr
  obtain ⟨E0, f0⟩ := widened_edit S.firm
  have G1 := E0.good ⟨S.firm, fun _ => ⟨g, r, hr, fun G hG => by rcases nb G hG with y | y <;> rw [y] <;> rfl⟩⟩ f0
  have cl : closed c = let d := weigh (if c.plan.ties.val ≠ [] then Full.link (opening (Builder.widened c)) else opening (Builder.widened c))
      ending (tallied (everyLine d.plan) d.plan.weighed.val (searched d)).2 := by
    obtain ⟨o, b, y⟩ := E0.same
    unfold closed; rw [y]; rfl
  obtain ⟨o, b', e0⟩ := E0.same
  rw [e0] at G1 cl
  obtain ⟨i1, -⟩ := Full.Closed.linked_spec G1 S.small (fun _ => nb) u.none
  have T : let d := if c.plan.ties.val ≠ [] then Full.link (opening { c with plan.firm := o, refused := b' }) else
      opening { c with plan.firm := o, refused := b' }; ∀ D ∈ dealers d.plan, ∀ u ∈ D.sums.val, Told d u.nu_bits ∧ Told d u.quotients := by
    dsimp only
    split
    · exact link_told (S.firm.lengths.1.trans S.small.le)
    · simp [dealers, opening, u.none.2]
  dsimp only at cl T
  generalize (if c.plan.ties.val ≠ [] then Full.link (opening { c with plan.firm := o, refused := b' }) else
    opening { c with plan.firm := o, refused := b' }) = d0 at *
  obtain ⟨-, w2⟩ := weighed_facts i1.1
  have wv : (weigh d0).plan.weighed.val = weighedOf d0 := word_val (n := weighedOf d0) (by omega)
  obtain ⟨i2, -⟩ : Good (weigh d0) (n + 2 ^ 20) ∧ Full.Closed.Grown d0 (weigh d0) := Full.Closed.retag_spec i1 d0.plan.own_wires (word (weighedOf d0))
    d0.plan.link (.inl rfl) i1.1.lengths.2.2.2.2.1 fun y => ((need_refused ..).1 y).1
  have f2 : Firm (searched (weigh d0)) (n + 2 ^ 20) := firm_onSame (i2.1.need _)
    ({ · with owners := vec (owners (weigh d0).plan) }) (fun _ => rfl) fun F y => { i2.1.extra F y with }
  have E1 : Edit (weigh d0) (searched (weigh d0)) := edit_onFirm _ _ _ (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => rfl
  have G2 := E1.good i2 f2
  obtain ⟨x, m, k, -, -, M, eT, -⟩ := tallied_stage (after := (weigh d0).plan.weighed.val) (lines := everyLine (weigh d0).plan) f2
    ⟨List.nodup_range, fun _ => List.mem_range.1⟩ (by omega) fun y => ⟨(G2.2 y).1, (G2.2 y).2.1⟩
  obtain ⟨N, U, L, a, -⟩ := M.app
  rw [cl, eT]
  intro D hD u hu
  have p : d0.plan.nodes.val <+: x.plan.nodes.val := a.nodes ▸ List.prefix_append ..
  obtain ⟨t1, t2⟩ := T D (by rw [dealers, ← show x.plan.link = d0.plan.link from a.same.2.2.2.2.2.2.1]; exact hD) u hu
  exact ⟨(t1.mono p).2, (t2.mono p).2⟩

end Refine.SeedEngineFirm.Honest.Parts
