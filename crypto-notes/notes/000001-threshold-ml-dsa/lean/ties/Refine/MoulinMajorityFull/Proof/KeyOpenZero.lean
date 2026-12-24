import Refine.MoulinMajorityFull.Proof.CheckFit
import Refine.MoulinMajorityFull.Proof.KeyOpenAt
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
open MoulinMajority
open moulin_majority_full.link.received.Received.impl moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem flatMap_range_getElem? {α β : Type} (ls : List α) (g : α → List β) :
    (List.range ls.length).flatMap (fun k => (ls[k]?).elim [] g) = ls.flatMap g := by
  induction ls with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
    simp only [List.getElem?_cons_zero, Option.elim_some, List.getElem?_cons_succ]
    rw [ih]

omit X in
theorem sideParties_length (t : MoulinMajority.Task G) (s : Side) :
    (sideParties t s).length = (placesOf t s).2 - (placesOf t s).1 := by
  have h1 := placesOf_le t s
  have h2 := placesOf_le_length t s
  rw [← placesOf_parties t s, List.length_take, List.length_drop]
  simp only [allParties] at h2
  omega

theorem at_zero_spec {t : MoulinMajority.Task G} {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m)
    (ok : G.Ok) (hn : NewPoints t) {c : Quorum} (hc : QuorumIs c t) (hs : Small t)
    (landed : link.received.Received) (hl : landed.quorum.val = c) (i vector : Usize) (side : Side) (n : ℕ)
    (col : Party G → ℕ → ZMod m)
    (hE : ∀ p : Usize, (placesOf t side).1 ≤ p.val → p.val < (placesOf t side).2 →
      ∀ out : alloc.vec.Vec F, Goods L out.val → out.val.length + n ≤ Usize.max →
      open.append_entry I out landed c i vector p ⦃ r => ∃ l, r.val = out.val ++ l ∧ Goods L l ∧
        l.map L.val = (((sideParties t side)[p.val - (placesOf t side).1]?).elim [] fun j => (List.range n).map (col j)) ⦄)
    (hf : degreeOf t side + 1 ≤ (sideParties t side).length) (hsz : (sideParties t side).length ≤ 128) (hnb : n ≤ 256)
    (hnd : (numL ((sideParties t side).map G.point) : List (ZMod m)).Nodup) :
    AtZero I (fun a v => L.good a ∧ L.val a = v) landed i side vector n
      (fun k => Check.zeroOf G.point (sideParties t side) (degreeOf t side) (col · k))
      (Check.Cols G.point (sideParties t side) (degreeOf t side) n col) := by
  set ls := sideParties t side with hls
  have hlen : ls.length = (placesOf t side).2 - (placesOf t side).1 := sideParties_length t side
  have hpos : 0 < ls.length := by omega
  unfold AtZero key.at_zero
  have ea : quorum landed = Result.ok c := by
    unfold quorum; rw [← hl]; rfl
  simp only [ea, bind_tc_ok]
  step with quorum_places_spec hc hs side as ⟨r, h1, h2⟩
  have hw : r.end.val - r.start.val = ls.length := by rw [h1, h2]; omega
  have hR : ∀ k : ℕ, ((ls[k]?).elim [] fun j => (List.range n).map (col j)).length ≤ n := fun k => by
    cases ls[k]? <;> simp
  have hR' : ∀ k : ℕ, k < ls.length → ((ls[k]?).elim [] fun j => (List.range n).map (col j)).length = n := fun k hk => by
    rw [List.getElem?_eq_getElem hk]; simp
  step with open_rows_at_spec L landed c i vector r (fun (k : ℕ) => (ls[k]?).elim [] fun j => (List.range n).map (col j))
    (fun p q1 q2 out go room => by
      have hk : p.val - r.start.val < ls.length := by rw [← hw]; omega
      rw [hR' _ hk] at room
      have := hE p (by rw [← h1]; exact q1) (by rw [← h2]; exact q2) out go room
      rwa [← h1] at this)
    (by
      have : ((List.range (r.end.val - r.start.val)).map fun (k : ℕ) =>
          ((ls[k]?).elim [] fun j => (List.range n).map (col j)).length).sum ≤ (r.end.val - r.start.val) * n := by
        refine (List.sum_le_card_nsmul _ n ?_).trans (by simp)
        intro a ha; obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha; exact hR k
      have : (r.end.val - r.start.val) * n ≤ 128 * 256 := by rw [hw]; exact Nat.mul_le_mul hsz hnb
      scalar_tac) as ⟨rows, g1, g2⟩
  have hrows : rows.val.map L.val = Check.rowsOf ls n col := by
    rw [g2, hw, Check.rowsOf]
    exact flatMap_range_getElem? ls _
  have hrl : rows.val.length = n * ls.length := by
    rw [← List.length_map (f := L.val), hrows, Check.rowsOf_length]
  step with quorum_points_spec ok hn hc hs side as ⟨v, hv⟩
  step with quorum_degree_spec hc side as ⟨d, hd⟩
  have hvl : (alloc.vec.Vec.deref v).val.map (·.val) = ls.map G.point := by
    simpa [alloc.vec.Vec.deref, Rust.nats] using hv
  have hvlen : (alloc.vec.Vec.deref v).val.length = ls.length := by
    rw [← List.length_map (f := fun x : U8 => x.val), hvl, List.length_map]
  step with points_Fit_at_zero_spec L (alloc.vec.Vec.deref v) d (by rw [hvlen, hd]; exact hf) as ⟨F', hF⟩
  rw [hvl, hd] at hF
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hF
  have fs : (FitL.atZero (ls.map G.point) (degreeOf t side) : FitL (ZMod m)).parties = ls.length := by
    simp [FitL.atZero, FitL.new, numL]
  have fw : (FitL.atZero (ls.map G.point) (degreeOf t side) : FitL (ZMod m)).weights.length ≤ ls.length := by
    simp [FitL.atZero, FitL.new, numL]; omega
  have fo : (FitL.atZero (ls.map G.point) (degreeOf t side) : FitL (ZMod m)).opens = 1 := by
    simp [FitL.atZero, FitL.new]
  have hwl : F'.weights.val.length ≤ ls.length := by rw [← List.length_map (f := fun w => w.val.map L.val), e3]; exact fw
  have hrd : (alloc.vec.Vec.deref rows).val = rows.val := by simp [alloc.vec.Vec.deref]
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with points_Fit_read_spec L F' _ ⟨e1, e2, e3, e4, e5, e6⟩ (alloc.vec.Vec.deref rows) (by rw [hrd]; exact g1)
    (by rw [e1, fs]; exact hpos) (by rw [e1, e2, fs, fo]; scalar_tac) (by rw [e1, fs]; scalar_tac)
    (by rw [hrd, e1, fs, hrl, Nat.mul_div_cancel _ hpos])
    (by rw [hrd, hrl]; have := Nat.mul_le_mul hnb hsz; omega)
    (by rw [hrd, hrl]; have := Nat.mul_le_mul (Nat.mul_le_mul hnb hsz) (hwl.trans hsz); scalar_tac)
    as ⟨vals, mis, p1, p2, p3⟩
  rw [hrd, hrows] at p2 p3
  have ev := Check.read_values G.point ls (degreeOf t side) n col hf
  have ef := Check.read_fits G.point ls (degreeOf t side) n col hf hnd
  refine ⟨⟨?_, fun k hk => ⟨p1 _ (List.getElem_mem _), ?_⟩⟩, ?_⟩
  · rw [← List.length_map (f := L.val), p2, ev, List.length_map, List.length_range]
  · have := congrArg (fun l => l[k]?) (p2.trans ev)
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some] at this
    simpa [List.getElem?_range (show k < n by
      have e := congrArg List.length (p2.trans ev); simp at e; omega)] using this
  · rw [← ef, ← p3]
    cases mis <;> simp

end Refine.MoulinMajorityFull
