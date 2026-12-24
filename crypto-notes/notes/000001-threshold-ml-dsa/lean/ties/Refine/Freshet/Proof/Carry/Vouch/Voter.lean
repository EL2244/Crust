import Refine.Freshet.Proof.Carry.Vouch.Keys
/-! # The holding that a vouch writes, beside the model -/
noncomputable section
namespace Refine.Freshet.Whole.Vouch
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label byteList)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals SeedsFit)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
variable [Lock] {Y : Setting}
open Oracle Refine.Freshet.Prepare.Laying
variable {T : Y.Table} {a : Rho × Mat} {g : Group} {κ : Fin Y.U} {l : Party Y} {π : Dealing.Plan Y.G} {x z : Prepare.Opened} {req : Bytes}
  {t t' : Kept Y} {m m' : Dealing.State Y.G}

theorem partyAt_succ (b : Party Y) : partyAt Y (b.val + 1) = some b := by simp [partyAt]
theorem mem_base {B : Finset (Party Y)} : l.val + 1 ∈ (B.sort (· ≤ ·)).map (·.val + 1) ↔ l ∈ B := by
  simp [Fin.val_inj]
/-- The sizes of both states, and what the true state holds of the plan. -/
theorem opened_sizes (ok : Y.Ok) (hg : g.s = Y.s) (rel : OpenedRel T g κ l t m z x) (good : x.Ok g) (hπ : π ∈ (t.notes κ l).plan) :
    Vouch.Sizes g x ∧ Vouch.Sizes g z ∧ Knows π x := by
  obtain ⟨π', h', -, -, -, dk, -, -, ld, each, -⟩ := rel.plan
  cases Option.mem_unique hπ h'
  obtain ⟨e1, -, -, -, e2, e3, e4, e5, e6⟩ := rel.same
  obtain ⟨⟨me, fits⟩, -, ⟨mk, -, -, -, -, sums⟩, -, -, -, rise, lb, lk, ln, -⟩ := good
  have hs : g.s.Ok := hg ▸ ok.size
  have sx : Vouch.Sizes g x := ⟨hs, me, fits, ld, sums, lb, fun b hb => by have := (rise.2 b hb).2; have := hs.2; omega, lk, ln⟩
  refine ⟨sx, ⟨hs, e1 ▸ me, e1 ▸ fits, e4 ▸ ld, by rw [e3, e1]; exact sums, e2 ▸ lb, e2 ▸ sx.small, by rw [e5, e1]; exact lk, fun y hy => ?_⟩,
    dk, by rw [sums, rel.session]; exact (sizes ok hg κ).keys, hg ▸ mk, each⟩
  obtain ⟨u, hu, e⟩ := List.mem_map.1 (e6 ▸ List.mem_map_of_mem (f := List.length) hy)
  exact e ▸ ln u hu

theorem voter (ok : Y.Ok) (hg : g.s = Y.s) (rel : OpenedRel T g κ l t m z x) (hπ : π ∈ (t.notes κ l).plan) {τ : Table} {own : Bytes}
    {X Z : List Vals} {hx hz : Holding} (tb : Tabled T a κ π x req τ) (wx : Wrote g x τ own X hx) (wz : Wrote g z τ own Z hz)
    (len : X.length = Y.s.f + 1) {r : Fin Y.G.V → Fin 4 → Dealing.Row Y.G} {rows} (deal : m'.HoldsDeal κ l π.deal)
    (proc : m'.proc κ l = { m.proc κ l with
      keys := fun c => some (keyFrom T κ π (opsOf Y req) c), table := some (fix 64 τ.tab, entriesOf τ), rows := rows })
    (hr : if l ∈ π.deal.base then r = (coinsOf T κ l).rows else rows = some r)
    (sum : ∀ (v : Fin Y.G.V) (c : Fin 4) (y : F), Locks.evalRow (fun e : Fin (Y.s.f + 1) => ofVals X[e.val]! (36 * v.val + 9 * c.val)) y =
      Locks.evalRow (r v c) y + t'.rows κ l v c y)
    (keys : t'.keys κ l = keyFrom T κ π (opsOf Y req)) (vouched : (κ, l, τ.tab ++ τ.terms.bytes) ∈ t'.vouched)
    (sent : t'.sent κ l = fun _ _ => none) (v1 : (m.proc κ l).v1 = fun _ => none) (v3 : (m.proc κ l).v3 = fun _ => none) :
    VoterRel T a κ l t' m' τ hz hx := by
  obtain ⟨π', h', hold, -, -, -, base, size, -, -, ks, ns, cols, -⟩ := rel.plan
  cases Option.mem_unique hπ h'
  obtain ⟨e1, -⟩ := rel.same
  have sh := sizes ok hg κ
  have es : x.session = ⟨g.mark, l + 1, shapeOf (Y.sh κ), (t.notes κ l).sid⟩ := rel.session
  have views : τ.terms.views = Y.G.V := by rw [tb.tab.2.2, es]; exact sh.views
  have span : τ.terms.span = Y.row.L := by rw [tb.tab.2.2, es]; exact sh.span
  have xv : x.session.shape.views = Y.G.V := by rw [es]; exact sh.views
  have xs : x.session.shape.span = Y.row.L := by rw [es]; exact sh.span
  refine ⟨⟨by rw [wz.me, e1, es], by rw [wx.me, es], wz.tab, wx.tab, wz.first.trans wx.first.symm, wz.second.trans wx.second.symm,
      wz.own.trans wx.own.symm, by simp [wx.first, views], by simp [wx.second, views]⟩,
    ⟨tb.ok.1, tb.ok.2.1, tb.ok.2.2.2, by rw [tb.tab.2.2, keys, es], vouched⟩, ⟨π, r, deal, ?_⟩,
    fun v => by simp only [sent, proc, v1], fun v => by simp only [sent, proc, v3]⟩
  simp only [proc]
  refine ⟨hold.1, trivial, fun c => by rw [keys], tb.ok.2.2.1.trans base, hr, fun v => ?_⟩
  obtain ⟨px, kx, nx⟩ := wx.reads v (v.is_lt.trans_eq xv.symm)
  obtain ⟨-, kz, nz⟩ := wz.reads v (by rw [e1, xv]; exact v.is_lt)
  refine ⟨fun c => ⟨_, funext (sum v c), ?_⟩, ?_, fun e he => ?_⟩
  · rw [px c 1 (by omega), List.range'_one, List.flatMap_singleton, List.flatMap_singleton, tb.ok.2.2.1, base]
    congr 2
    · exact List.ext_getElem (by simp [len]) fun i h1 h2 => by
        rw [List.getElem_map, List.getElem_ofFn, getElem!_pos]
    · simp only [rowsAt, List.map_map]
      refine List.map_congr_left fun b hb => ?_
      simp only [Function.comp, Nat.add_sub_cancel, partyAt_succ, (cols b).1, if_pos ((Finset.mem_sort _).1 hb), ofVals_rowVals ok]
      rfl
  · rw [kx, kz, e1, xs, hg]; exact ks (Dealing.keyOf v)
  · obtain ⟨c, en⟩ := (entries_fit tb.ok.1 views span (size ▸ tb.few)).2 v e he
    rw [nx c, nz c, ← en]
    exact ns e.1 (en ▸ size ▸ tb.few v v.is_lt c)

end Refine.Freshet.Whole.Vouch
