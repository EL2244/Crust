import Potluck.Tight.Pairs
import Potluck.Tight.Silent
import Potluck.Tight.TwinView
/-! With a real tree, the true value and the decoy can be exchanged. -/
namespace Faest.Tight
open Prog hiding pure bind
open Quantum
open Single (openingOf lastOf)
variable {C : Ctx} {d : Nat} {α : Type}

namespace Twin
open Ctx Quantum.Sim
open Quantum.Marked (grid)
variable {β : Type} (H : Fn C.P.M) (k : C.Key) (pk : PK C.P) (ch1 : C.Ans)

/-- The expectation of `early`, from any table. -/
noncomputable def evE (p : Prog C.O α) (tb : Cache C.P.M) (f : α × Cache C.P.M → Rat) : Rat :=
  (p.simulate (fun (q : Query) tb =>
    if q.tag = .H21 then .pure (ch1, (q, ch1) :: tb) else (ask (S := C.O) q).bind fun a => .pure (a, tb)) tb).ev H f

theorem evE_other {p : Prog C.O α} (h : p.AtMost (hasTag .H21) 0) (g : α → Prog C.O β) (tb f) :
    evE H ch1 (p.bind g) tb f = p.ev H fun a => evE H ch1 (g a) tb f := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun i => ih i (h i)
  | query q k ih =>
    by_cases e : q.tag = .H21 <;> simp [AtMost, hasTag, e] at h
    refine Eq.trans ?_ (ih _ (h (H q)))
    simp only [evE, Prog.bind, Prog.simulate, ite_eq_right e]; rfl

theorem evE_first (i n) (g : BitVec n → Prog C.O β) (tb f) :
    evE H ch1 ((C.hash .H21 i n).bind g) tb f = evE H ch1 (g (ch1.setWidth n)) ((⟨.H21, i⟩, ch1) :: tb) f := rfl

theorem evE_pure (a : α) (tb f) : evE H ch1 (.pure a) tb f = f (a, tb) := rfl

theorem ev_draft (lbl δ) (o : C.TreeOut) (g : View C → Rat) :
    ((early C ch1 (treeDraft C k pk lbl δ o)).ev H fun r => g (r.1.pub, r.2, r.1.a)) =
      g (view H k pk lbl ch1 o.ivpre (ivV H o.ivpre lbl) (C.openedComs δ o.coms (lvV H (ivV H o.ivpre lbl) δ o.nodes))
        (C.signerPre (C.setHid (C.streams (ivV H o.ivpre lbl) (lvV H (ivV H o.ivpre lbl) δ o.nodes)) δ o.hid) o.uhi)) := by
  rw [show ∀ (p : Prog C.O (Single.Draft C)) f, (early C ch1 p).ev H f = evE H ch1 p [] f from fun _ _ => rfl]
  simp only [treeDraft, bind_eq, pure_eq]
  rw [evE_other H ch1 (by exact atMost_hash ..), sev_hash, evE_other H ch1 (by exact atMost_uhash _), sev_uhash,
    evE_other H ch1 (by exact atMost_hashComs _), sev_hashComs,
    evE_other H ch1 (by exact atMost_mapList (n := 0) fun _ _ => Ctx.AtMost.bind0 (atMost_hash .H5 ..) fun _ => (atMost_hash .H5 ..).map _),
    ev_pairs, evE_first, evE_other H ch1 (by exact atMost_hash ..), sev_hash, evE_pure]
  rfl

/-- What the tree with root `r` gives, with `ξ` added at `δ`. -/
def treeView (ivpre : BitVec 128) (r : C.Key) (δ : C.Chal) (ξ : Offset C) : View C :=
  let iv := ivV H ivpre (lblV H pk)
  view H k pk (lblV H pk) ch1 ivpre iv ((C.leaves (C.uhV H iv) iv (C.fullKeys iv r)).map (·.map (·.2)))
    (C.signerPre (grid (addAt (fun i j => C.stream iv i (C.leafAt (C.uhV H iv) iv (C.fullKeys iv r) i j).1) δ (rows ξ)))
      (C.prg r iv (2 ^ 31 - 1) _))

theorem ev_real_draft (hP : ParamsOK C.P) (ivpre r δ ξ) (g : View C → Rat) :
    ((early C ch1 (treeDraft C k pk (lblV H pk) δ (addOffset C ξ
      (C.outOfTree δ ivpre r (ivV H ivpre (lblV H pk)) (C.uhV H (ivV H ivpre (lblV H pk))))))).ev H
        fun r => g (r.1.pub, r.2, r.1.a)) = g (treeView H k pk ch1 ivpre r δ ξ) := by
  rw [ev_draft]
  simp only [addOffset, outOfTree, lvV, treeView]
  generalize ivV H ivpre (lblV H pk) = iv
  generalize C.uhV H iv = uh
  have hn := List.take_of_length_le (l := (C.revealed δ).map fun α => (C.fullKeys iv r).getD α 0)
    (i := (C.revealed δ).length) (by simp)
  rw [openedComs_honest uh iv hP r δ hn fun i hi => vector_ofFn_getD _ _ hi]
  refine congrArg (fun R => g (view H k pk _ ch1 ivpre iv _ (C.signerPre R _))) ?_
  refine (streams_set_leaves ..).trans (range_map_congr fun i hi => range_map_congr fun j hj => ?_)
  rw [addAt]
  split
  next e => rw [vector_ofFn_getD _ _ hi, e]; simp only [Fin.getElem_fin, Vector.getElem_ofFn, rows]
  next e => rw [leafAt_honest uh iv hP r δ hn hi hj e]; exact BitVec.xor_zero.symm

theorem second_lift {S S' : Sig} (g : (q : S.Q) → Prog S' (S.R q)) (δ n) : (second C δ n).lift g = second C δ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [second, lift_bind, lift_bits, apply_ite (Prog.lift g), ih, lift_pure]

theorem partner_lift {S S' : Sig} (g : (q : S.Q) → Prog S' (S.R q)) (ans) : (partner C ans).lift g = partner C ans := by
  unfold partner
  generalize 2 ^ 32 = n
  rw [apply_ite (Prog.lift g), second_lift, lift_pure]

theorem ev_chosen (hP : ParamsOK C.P) (ans ξ dc) (g : View C → Vector C.K 7 → Rat) :
    (((chosen C k pk ch1 ans (addOffset C ξ) dc).lift C.treeReal).ev H fun c => c.decoy.elim 0 (g (c.ses.pub, c.first, c.ses.a))) =
      avg fun ivpre => avg fun r => (fun v => g v (dc v.2.2)) (treeView H k pk ch1 ivpre r (openingOf C ans) ξ) := by
  have e : ∀ q, (Quantum.treeRO C q).lift C.treeReal = ask (S := C.O) q := fun _ => rfl
  simp only [chosen, lift_bind, lift_pure, Sim.lift_back (S := C.O) e, lift_ask (S := C.TreeSig) C.treeReal (.tree _ _),
    ev_bind, ev_pure, ev_label, ev_treeReal, Option.elim, fixed]
  exact avg_congr fun ivpre => avg_congr fun r => ev_real_draft H k pk ch1 hP ivpre r _ ξ fun v => g v (dc v.2.2)

end Twin

open Twin in
theorem card_swap (G : Good C) (w l k pk) (H : Fn C.P.M) {f : C.Pub → Cache C.P.M → Vector C.K 7 → Rat} (hf : ∀ p t a, 0 ≤ f p t a) :
    (((card C w l true k pk).lift C.treeReal).ev H fun c => c.decoy.elim 0 fun _ => f c.ses.pub c.first c.ses.a) ≤
      1001 / 1000 * ((card C w l true k pk).lift C.treeReal).ev H fun c => c.decoy.elim 0 (f c.ses.pub c.first) := by
  have hP := G.ok.params
  have swap := fun ch1 => pair_swap G H (f := fun δ δ' => avg fun x => avg fun ivpre => avg fun r =>
      (fun v : View C => f v.1 v.2.1 v.2.2) (treeView H k pk ch1 ivpre r δ (silent C ch1 (δ ^^^ δ') x)))
    fun _ _ => avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => hf ..
  have twin (ch1 ivpre r δ δ' x) : treeView H k pk ch1 ivpre r δ' (silent C ch1 (δ' ^^^ δ) x) =
      (treeView H k pk ch1 ivpre r δ (silent C ch1 (δ ^^^ δ') x)).map (decoyOf C (δ ^^^ δ') (silent C ch1 (δ ^^^ δ') x)) := by
    rw [BitVec.xor_comm δ']
    exact view_twin _ _ _ _ _ _ _ _ hP G.ok.tables _ _ (silent_spec G ..)
  unfold card
  generalize 2 ^ 32 = n at swap ⊢
  simp only [lift_bind, lift_bits, ev_bind, ev_bits, ← avg_mul_left]
  refine avg_mono fun ch1 => avg_mono fun coin => ?_
  split
  · have e1 := fun ans ξ dc => ev_chosen H k pk ch1 hP ans ξ dc fun v _ => f v.1 v.2.1 v.2.2
    have e2 := fun ans ξ dc => ev_chosen H k pk ch1 hP ans ξ dc fun v => f v.1 v.2.1
    dsimp only at e1 e2
    simp only [ite_true, lift_bind, lift_bits, Ctx.sampleUntil_lift, Twin.partner_lift, ev_bind, ev_bits, e1, e2]
    refine Rat.le_trans (swap ch1) (Rat.mul_le_mul_of_nonneg_left ?_ (by decide +kernel))
    refine ev_mono _ _ fun ans => ev_mono _ _ fun δ' => avg_mono fun x => avg_mono fun ivpre => avg_mono fun r => ?_
    rw [twin]
    generalize treeView .. = v
    exact Rat.le_refl
  · simp only [lift_bind, lift_pure, ev_bind, ev_pure, Option.elim, ev_const, Rat.mul_zero, Rat.le_refl]

end Faest.Tight
