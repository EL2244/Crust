import RobustTables.Proof.Batches.Over.Basic
import MoulinTables.Proof.Engine.CollectMatch

/-! # What a party learns from a result is what the named points, the values and the tables give -/
noncomputable section
namespace RobustTables.Batch.Over.Collect
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {X : Rules F C C'} {ε : ℝ}
open MoulinTables.Run.Over.Collect (map_fill own_known)
variable {g : Ora Y} {o : Request F} {B : (F.setting C C').Record} {t k : F.Streams} {rid d : F.Dg} {j : p.Party} {got} {y : (F.setting C C').Outs}
  {V : Vault p} {n : Name} {a : F.Index} {r : Name → Sets p.Party p.f → Fin 256 → Short}

variable (vo : ValuesOut) (ok : F.Ok) (req : B.req.prog = o.program (X.layout o)) (deep : F.depth ≤ B.stage)
include vo ok req deep
/-- The point and the value that a pass gives for an output. -/
theorem held_of {s : Sort' p} {m : F.Made s} {u} (hu : o.out (C := C) (C' := C') s m = some u) : ∃ v, Holds C' t s m v ∧
    (((B.result t () rid j d got y).held s m).map (·.point)).getD 0 = (F.kind s).pts.fill ((F.kind s).slot u.wire.slot) C'.1 v (y s m) j ∧
    (((B.result t () rid j d got y).held s m).bind (·.value)).getD 0 = if j ∈ u.knows then v else 0 := by
  have e : (o.program (X.layout o)).out s m = some u := hu
  have c : p.seeds + 1 = Fintype.card (Sets p.Party p.f) := by rw [ok.seeds, Fintype.card_finset_len, Fintype.card_fin]
  refine ⟨_, vo p F C C' (X.layout o) o (B.hand t) (B.privs ()) B.named B.stage ok c deep s m u e, ?_⟩
  simp only [Record.result, Record.run, req, e, Option.map_some, Option.getD_some, Option.bind_some]
  exact ⟨rfl, by split_ifs <;> rfl⟩
omit vo ok deep in
theorem held_none {s : Sort' p} {m : F.Made s} (hu : o.out (C := C) (C' := C') s m = none) :
    (((B.result t () rid j d got y).held s m).map (·.point)).getD 0 = 0 := by
  have e : (o.program (X.layout o)).out s m = none := hu
  simp only [Record.result, req, e, Option.map_none, Option.getD_none]

theorem matches_attempt (ha : a.val < o.nonces) (hx : (V.nonces n).x = nonceX t a) (hμ : (V.nonces n).mask = ∑ U, (t U).1.μ a) :
    Matches C' g V j (owned (B.result t () rid j d got y) a (.attempt n)) (namedFor k y r V a (.attempt n)) (.attempt n) := by
  simp only [Matches, owned, namedFor, naming, hx, hμ]
  refine ⟨trivial, fun i => ?_, fun i => ?_, funext fun i => ?_, fun i s hs => ?_⟩
  · obtain ⟨v, hv, e, -⟩ := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) vo ok req deep (s := .ring 16) (m := (a, .inl i))
      (if_pos ⟨ha, rfl⟩)
    rw [e]
    exact (map_fill F.down₁ _ _ ok.down₁.1 (F.words.isSlot _) (ok.down₁.2.1 _) _ _ _ _).trans (congrArg (F.R.pts₁.fill _ _ · _ j) hv)
  · obtain ⟨v, hv, e, -⟩ := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) vo ok req deep (s := .ring 15) (m := (a, .inr i))
      (if_pos ⟨ha, rfl⟩)
    rw [e]
    exact (map_fill F.down₂ _ _ ok.down₂.1 (F.words.isSlot _) (ok.down₂.2.1 _) _ _ _ _).trans (congrArg (F.R.pts₂.fill _ _ · _ j) hv)
  · obtain ⟨v, hv, e, -⟩ := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) vo ok req deep (s := .zero) (m := (a, i)) (if_pos ha)
    rw [e, show v = _ from hv]
    simp only [Named.atZero, Finset.sum_apply]
  · obtain ⟨v, hv, e, -⟩ := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) vo ok req deep (s := .lane s) (m := (a, i))
      (if_pos ⟨ha, hs⟩)
    refine (sum_eq_single s (fun s' _ ne => held_none req (s := .lane s') (m := (a, i)) (if_neg fun c => ne (Fin.ext (c.2.symm.trans hs))))
      (by simp)).trans ?_
    rw [e, show v = _ from hv]
    simp only [Finset.sum_apply]
    exact congrArg (F.R.ptsQ.fill _ _ _ · j) (funext fun l => (sum_eq_single (f := fun s' => (y (.lane s') (a, i) l : Fq)) s
      (fun s' h ne => (ne (Fin.ext ((mem_filter.1 h).2.symm.trans hs))).elim) (by simp [hs])).symm)
theorem matches_kit (ha : a.val < o.kits) (hV : V.kits n = kitOf C' t a) (kn : ∀ U, U ≠ C' → t U = k U) {ck} (hk : Run.Over.Keys C' t a ck (g.kitKeys n)) :
    Matches C' g V j (owned (B.result t () rid j d got y) a (.kit n)) (namedFor k y r V a (.kit n)) (.kit n) := by
  have seed (l) (b) : ownOf t l (·.seed a l b) = let s := (naming k y a (.kit n)).seeds C'.1 (g.kitKeys n) l; if b then s.2 else s.1 := by
    simp only [Named.seeds, naming]
    by_cases hl : l ∈ C'.1
    · rw [if_pos hl, ownOf, own_known kn hl (·.seed a l b)]; cases b <;> rfl
    · rw [if_neg hl]; cases b
      exacts [((hk l).1 hl).1, ((hk l).1 hl).2.1]
  have guard (l) : ownOf t l (·.guard a l false) = (naming k y a (.kit n)).guardKey C'.1 (g.kitKeys n) l := by
    simp only [Named.guardKey, naming]
    by_cases hl : l ∈ C'.1
    · rw [if_pos hl, ownOf, own_known kn hl (·.guard a l false)]
    · rw [if_neg hl]; exact ((hk l).1 hl).2.2.1
  have hs (l b) := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) vo ok req deep (s := .key) (m := (a, l, b)) (if_pos ha)
  have hg (l) := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) vo ok req deep (s := .guard) (m := (a, l, false)) (if_pos ha)
  have hg' (l) := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) vo ok req deep (s := .guard) (m := (a, l, true)) (if_pos ha)
  simp only [Holds, exists_eq_left, seed, guard, Bool.false_eq_true, if_false, if_true, mem_singleton, fun l => (hk l).2.1] at hs hg hg'
  simp only [Matches, owned, namedFor, hV]
  refine ⟨rfl, ?_, fun b => ?_, fun l => Prod.ext (hs l false).1 (hs l true).1, fun l => Prod.ext (hg l).1 (hg' l).1,
    Prod.ext ((hs j false).2.trans (if_pos rfl)) ((hs j true).2.trans (if_pos rfl)), (hg j).2.trans (if_pos rfl)⟩
  · obtain ⟨v, hv, e, -⟩ := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) vo ok req deep (s := .wide) (m := (a, none)) (if_pos ha)
    exact e.trans (congrArg (F.R.ptsL.fill _ _ · _ j) hv)
  · obtain ⟨v, hv, e, -⟩ := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) vo ok req deep (s := .bit) (m := (a, b)) (if_pos ha)
    rw [e]
    exact (map_fill F.embE _ _ F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) _ _ _ _).trans (congrArg (F.R.ptsK.fill _ _ · _ j) hv)
theorem matches_coin (ha : a.val < o.coins) (hV : F.R.enc (V.coins n) = tossOf t a) (kn : ∀ U, U ≠ C' → t U = k U) {kk}
    (hk : Run.Over.Keys C' t a (g.coinKeys n) kk) :
    Matches C' g V j (owned (B.result t () rid j d got y) a (.coin n)) (namedFor k y r V a (.coin n)) (.coin n) := by
  have gate (l) : ownOf t l (·.toss a (.inr (l, 0))) = (naming k y a (.coin n)).gateKey C'.1 (g.coinKeys n) l := by
    simp only [Named.gateKey, naming]
    by_cases hl : l ∈ C'.1
    · rw [if_pos hl, ownOf, own_known kn hl (·.toss a (.inr (l, 0)))]
    · rw [if_neg hl]; exact ((hk l).1 hl).2.2.2
  have h (x) := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) vo ok req deep (s := .toss) (m := (a, x)) (if_pos ha)
  simp only [Matches, owned, namedFor, hV]
  refine ⟨Prod.ext ?_ ?_, fun l => Prod.ext ?_ (Prod.ext ?_ ?_), ?_⟩
  · obtain ⟨v, hv, e, -⟩ := h (.inl false); exact e.trans (congrArg (F.R.ptsK.fill _ _ · _ j) hv)
  · obtain ⟨v, hv, e, -⟩ := h (.inl true); exact e.trans (congrArg (F.R.ptsK.fill _ _ · _ j) hv)
  · obtain ⟨v, hv, e, -⟩ := h (.inr (l, 0)); exact e.trans (congrArg (F.R.ptsK.fill _ _ · _ j) (Eq.trans hv (gate l)))
  · obtain ⟨v, hv, e, -⟩ := h (.inr (l, 1)); exact e.trans (congrArg (F.R.ptsK.fill _ _ · _ j) (Eq.trans hv (hk l).2.2.1))
  · obtain ⟨v, hv, e, -⟩ := h (.inr (l, 2)); exact e.trans (congrArg (F.R.ptsK.fill _ _ · _ j) (Eq.trans hv (hk l).2.2.2))
  · obtain ⟨v, hv, -, e⟩ := h (.inr (j, 0)); exact e.trans ((if_pos (mem_singleton_self j)).trans (Eq.trans hv (gate j)))

end RobustTables.Batch.Over.Collect
