import Aggregate.Unregistered.Proof.Fidelity.Fold
import Aggregate.Unregistered.Proof.Fidelity.Outer
import Aggregate.Unregistered.Proof.Fidelity.ShownFold
import Aggregate.Unregistered.Proof.Fidelity.ShownInner
open Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Circuit.Unregistered Aggregate.Iop.ClaimFold Aggregate.Iop.Fields

open Classical Finset
open Aggregate.Circuit.Unregistered.KDefine (Entry GameK RulesK yK)

namespace Aggregate.Iop.Fidelity.Shown.Any

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.WalkGame hiding entries
open Aggregate.Iop.Fidelity.Ran (num e4 entries started)
open Aggregate.Iop.Fidelity.Ran.Any (sizes Forces)
open Aggregate.Iop.InnerGame (Labels proofTree)
open Aggregate.Iop.InnerGame.Any (Head Reader IsC0 trees reading wordOfCell boundaryAt firstBoundary)
open Aggregate.Iop.FoldGame.Any (caps foldGame foldFrame muWords Tested)
open Aggregate.Iop.Events (Hashed digOf)
open Aggregate.Circuit.Unregistered.Gm (claimK)
open Aggregate.Iop.Fields (K E4)

variable {β : Type} {ys : List (System β)} {d : Doms} {D : Compressed.DB (Cell sorts) sorts.Val}

theorem claim_same {p : Play β} {L L' : ℕ → Gm.InnerK E4} (hP : (foldOf p L').P = (foldOf p L).P)
    (hv : (foldOf p L').v = (foldOf p L).v) {c i : ℕ} (hc : c < p.y.pinned.k) (hi : i < 6) :
    claimK p.y.pinned.MU p.y.pinned.M p.y.pinned.Cz p.y.pinned.ln c (L' c) i =
      claimK p.y.pinned.MU p.y.pinned.M p.y.pinned.Cz p.y.pinned.ln c (L c) i := by
  have a := congrFun hP ⟨6 * c + i, show _ < 6 * p.y.pinned.k by omega⟩
  have b := congrFun hv ⟨6 * c + i, show _ < 6 * p.y.pinned.k by omega⟩
  simp only [FoldGame.Any.Fold.P, FoldGame.Any.Fold.v, show (6 * c + i) / 6 = c by omega,
    show (6 * c + i) % 6 = i by omega] at a b
  exact Prod.ext a b

theorem pt_congr {E : Type} [Field E] (x : E) {n : ℕ} (L : List Row) {cs cs' cw cw' : ℕ → E}
    (h : ∀ i < n, cs i = cs' i) (h' : ∀ i < 13, cw i = cw' i) : pt x n L cs cw = pt x n L cs' cw' := by
  have e : ∀ {m : ℕ} {a b : ℕ → E}, (∀ i < m, a i = b i) → ∀ j,
      Each.eqN m a j = Each.eqN m b j := fun g j =>
    Finset.prod_congr rfl fun i hi => by rw [g i (Finset.mem_range.1 hi)]
  unfold pt
  simp only [e h, e h']

theorem three_of (hO : Any.Outer9Stmt) (hcells : Fold.Any.CellsStmt) : ThreeStmt := by
  intro β ys d D p ok hR hM hC s
  obtain ⟨hy, hc, -⟩ := hR.system
  obtain ⟨hS, -, hln, hko, -⟩ := ok.systems _ hy
  obtain ⟨L, L', hL, hF, hP, hv⟩ := fold_shown hO hcells ok hR hM hC
  by_cases hst : (game ys d).system.ST D
  · exact .inl hst
  by_cases hall : ∀ j, ClaimFold.Holds (entrySum s.MU s.M s.key) ((foldOf p L').P j, (foldOf p L').v j)
  swap
  · exact .inr (.inl ⟨L', hF, not_forall.1 hall⟩)
  refine .inr (.inr ?_)
  obtain ⟨l, hl, h1, ⟨h3, h5, h4⟩, -⟩ := hC
  obtain ⟨l', hl', g⟩ := hL p.c hc
  obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
  obtain ⟨n1, n2, hdg⟩ := hR.entries
  obtain ⟨q1, q2, q3, q4⟩ := hM.payload
  have h10 : 2 ^ p.y.pinned.ln ≤ 2 ^ 10 := Nat.pow_le_pow_right two_pos (hln ▸ hko.n_le)
  have cnt : num (Fields.word (16 + (p.list p.c).length)) = 16 + (p.list p.c).length := num_word (by omega)
  have plen : ((foldReader ys).pairs (p.list p.c)).length = (p.list p.c).length := List.length_map _
  have hsalt : ∀ i < 7, vk p.σ (l.own.getD i []) = wide (p.salt p.c) i := fun i hi => by
    have e := g.own.trans q3
    have ll : l.own.length = 7 := by simpa using congrArg List.length e
    have := congrArg (fun x => x[i]?) e
    simp only [List.getElem?_map, List.getElem?_eq_getElem (ll ▸ hi : i < l.own.length), Option.map_some,
      List.getElem?_ofFn, dif_pos hi, Option.some.injEq] at this
    rw [List.getD_eq_getElem _ _ (ll ▸ hi), this, wide, dif_pos hi]
  have tw : ∀ i < 7, Fields.word (p.ts.getD i 0) = wide (saltOf p.ts) i := fun i hi => by rw [wide, dif_pos hi]; rfl
  have htab : ∀ i < 7, vk p.σ (Any.tableSalt ops p.ts i) = wide (saltOf p.ts) i := fun i hi =>
    (vk_eq (ev_const (X := unit p.u) hM.good.one _)).trans (tw i hi)
  have hf := g.forces
  rw [q1, q2] at hf
  have hm : pt (algebraMap K E4 Circuit.xK) p.y.kind.cls.pins.n
      (FoldGame.Any.rowsOf ((foldReader ys).pairs (p.list p.c))) (L p.c).cs (L p.c).cw = (L p.c).Pv := by
    obtain ⟨-, -, -, -, -, -, -, -, w1, w2, -⟩ := hf
    rw [g.point.2, q4, hln, ← g.point.1]
    exact pt_congr _ _ w2 w1
  obtain ⟨rows, t⟩ := (inner_shown ok hy hsalt htab hf h3 h5 h4 ((foldReader ys).pairs (p.list p.c)) (plen ▸ n1)
    (by rw [plen, ← hln]; exact n2) (by rw [plen, cnt]) hm).resolve_left hst
  have f2 := dig_called (d := d) tw h1
  have hroot : (fun i : Fin 7 => hashK (unit p.u) (fun i => Fields.word (p.ts.getD i 0)) 0x1d (l.hashed.map (vk p.σ)) i) =
      p.root := funext fun i => by
    have := congrArg (fun l => l[i.1]?) hM.root
    rw [g.root i i.2]
    simpa only [said, List.getElem?_map, List.getElem?_range i.2, Option.map_some, List.getElem?_ofFn,
      dif_pos i.2, Option.some.injEq] using this
  rw [hroot] at f2
  have under : p.y.kind.Under p.inner.start p.com := by
    rw [Kind.Under, t.com, ← g.hashed]
    exact salted_inj hR.root.1 h1.1 (Events.digOf_unique (G := (game ys d).frame) hst hR.root.2 f2)
  obtain ⟨u, hu, -⟩ := h5 _ (self_mem_prefixes _)
  obtain ⟨r1, r2⟩ := hR.reg t.admits under
  refine ⟨t.accepted hst n1 (hln ▸ n2) cnt hdg (derived_of t.kind r2) r1 hu fun opened ho =>
    t.accepts u hu _ cnt hm (fun i hi => ?_) _ opened ho, t.admits, t.salt, under, t.cuts, fun l' hl' => ?_⟩
  · rw [← hln, claim_six _ _ _ _ 0 p.c _ hi, ← claim_same hP hv hc hi]
    simpa only [FoldGame.Any.Fold.P, FoldGame.Any.Fold.v, show (6 * p.c + i) / 6 = p.c by omega,
      show (6 * p.c + i) % 6 = i by omega] using hall ⟨6 * p.c + i, show _ < 6 * p.y.pinned.k by omega⟩
  · obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
    rw [t.head, cnt]

theorem three : ThreeStmt := three_of Any.outer9_sound Fold.Any.fold_cells

end Aggregate.Iop.Fidelity.Shown.Any
