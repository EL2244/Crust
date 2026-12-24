import RobustTables.Proof.Ends.Plan

/-! # Open keys prove their verdict -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
namespace Ends
open MoulinTables.Wire.Ends (State Kept Inv Picked listJob position_at position_list)
open MoulinTables.Wire.Ends.Relay (job_number job_passes)
open MoulinTables.Wire.Locks (Ext Complete shows firsts kitOf exists_released mem_firsts kit_inj done_le_total done_before keepers_sub steps_of_total)
open Firm Boards
namespace OpenKeys
variable {p : Profile} {R : Rings p} {C : Finset p.Party} {g : Bytes → Out} {key : Key} {s : State R} {B : Board R} {j : p.Party} {v w : View p}

/-- Two later views of a party on one coin lie on one chain. -/
theorem linear (k : Kept C g key s) (hv : v ∈ s.desk.book.called j) (hw : w ∈ s.desk.book.called j) (sv : v.steps ≠ []) (sw : w.steps ≠ [])
    (e : v.list.coin = w.list.coin) : Ext v w ∨ Ext w v := by
  rcases le_total v.steps.length w.steps.length with l | l
  · obtain ⟨a, b⟩ := k.chain j v w hv hw e; exact .inl ⟨a, (b l).2 sv, (b l).1, sv⟩
  · obtain ⟨a, b⟩ := k.chain j w v hw hv e.symm; exact .inr ⟨a, (b l).2 sw, (b l).1, sw⟩
/-- A view that releases the kit of an earlier position lies on the way, and releases this position. -/
theorem earlier (k : Kept C g key s) (hv : v ∈ s.desk.book.called j) (hw : w ∈ s.desk.book.called j) {n n' : ℕ} (hn : n < done v) (r : Released w n')
    (e : (position w n').kit = (position v n).kit) : Ext w v ∧ n' = n := by
  have tv : n < v.total := hn.trans_le (done_le_total v)
  have tw : n' < w.total := r.2.trans_le (done_le_total w)
  have sv : v.steps ≠ [] := steps_of_total (Nat.zero_lt_of_lt tv)
  have sw : w.steps ≠ [] := steps_of_total (Nat.zero_lt_of_lt tw)
  obtain ⟨-, -, -, -, nd, -, -, -, -, fv, -⟩ := k.called j v hv
  obtain ⟨-, -, -, -, -, -, -, -, -, fw, -⟩ := k.called j w hw
  have l : w.list = v.list := k.loc.single j w hw v hv n' tw n tv _ (Listing.at_kit (position_at (tw.trans_le fw)))
    (e ▸ Listing.at_kit (position_at (tv.trans_le fv)))
  obtain rfl : n' = n := kit_inj nd (l ▸ tw.trans_le fw) (tv.trans_le fv) (by rw [← e, position_list l])
  refine ⟨(linear k hw hv sw sv (by rw [l])).elim id fun a => a.cases.elim (fun z => z ▸ .refl sv) fun b => ?_, rfl⟩
  have := b.done_le; rw [done_before] at this
  exact absurd r.1 (by omega)
/-- A complete view is a view of each honest signer, and its job is that of its list. -/
theorem complete (h : Inv C g key s B) {J : Job R} (c : Complete C B w J) (hj : j ∈ w.list.signers) (hC : j ∉ C) :
    w ∈ s.desk.book.called j ∧ w.steps ≠ [] ∧ s.desk.book.Agreed C w ∧
      ∃ cs, J = listJob key s.desk s.vault w.list cs ∧ Picked g key s.vault w cs := by
  have a := (h.2.steps j w).1 (c.2 (mem_sdiff.2 ⟨hj, hC⟩))
  obtain ⟨b, d⟩ := (h.2.jobs (.step w)).2 J c.1
  exact ⟨a.2, a.1, fun l hl => ((h.2.steps l w).1 (c.2 hl)).2, _, b, d⟩
/-- The job of a view on the way reads the values that the last view reads. -/
theorem reads (k : Kept C g key s) {o : Open p} (po : Picked g key s.vault o.view o.chals) (x : Ext v o.view) (hw : w ∈ s.desk.book.called j)
    (e : Ext w v) {cs} (pk : Picked g key s.vault w cs) {n : ℕ} (hn : n < done w) :
    (reported w n = (listJob key s.desk s.vault w.list cs).number w n ↔ TrueAt key s.vault v o.chals n) ∧
      ((listJob key s.desk s.vault w.list cs).Passes w n ↔ PassesAt s.vault v n) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, fw, fl, -⟩ := k.called j w hw
  have tw : n < w.total := hn.trans_le (done_le_total w)
  have hx := position_at (tw.trans_le fw)
  have ch : cs.getD n 0 = o.chals.getD n 0 := by
    have y := e.trans x
    have lt : n < cs.length := pk.1 ▸ tw
    rw [po.take pk y.list (fun _ => y.toss) (by rw [pk.1, po.1]; exact y.total_le)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt lt]
  rw [job_number hx, job_passes hx, e.reported (fl ▸ hn), ch, e.position]
  exact ⟨Iff.rfl, Iff.rfl⟩
end OpenKeys
open OpenKeys

theorem partShows : PartShows := by
  rintro p X C key g U S s B ⟨v, i, j, κ⟩ h side op ⟨-, hv, sv, rv, hn⟩
  refine hn ?_
  dsimp only at hv sv rv op ⊢
  have k := h.1
  have hC : j ∉ C := (k.loc.called j v hv).2.1
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 (side.all j v hv)
  obtain ⟨o₁, o₂, o₃, po, -⟩ := side.seen j _ o ho
  have x : Ext v o.view := by
    obtain ⟨a, b⟩ := k.chain j v _ hv o₂ o₁.symm
    have := b (o₃ v hv rfl)
    exact ⟨a, this.2 sv, this.1, sv⟩
  obtain ⟨-, -, -, short, -, -, -, -, -, fv, -⟩ := k.called j v hv
  have kit {n} (hn : n < done v) : kitOf v n = (position v n).kit := by
    have : n < 16 := hn.trans_le ((done_le_total v).trans (fv.trans short))
    simp [kitOf, Fin.ofNat, Nat.mod_eq_of_lt this]
  rw [ho, Option.map_some, Option.getD_some]
  -- A seed that is open shows its view, its position and its bit.
  have seed {n w J} (hn : n < done v) (c : Complete C B w J) (hj : j ∈ w.list.signers) {n'} (r : Released w n')
      (e : (position w n').kit = (position v n).kit) (l : J.Live w n') :
      Ext w v ∧ Released w n ∧ s.desk.book.Agreed C w ∧ w.toss = s.vault.coins w.list.coin ∧ (∀ m < done w, TrueAt key s.vault v o.chals m) ∧
        (∀ m < n, ¬ PassesAt s.vault v m) ∧ (J.Passes w n' ↔ PassesAt s.vault v n) := by
    obtain ⟨hw, -, ag, cs, rfl, pk⟩ := complete h c hj hC
    obtain ⟨ex, rfl⟩ := earlier k hv hw hn r e
    exact ⟨ex, r, ag, l.1, fun m hm => (reads k po x hw ex pk hm).1.1 (l.2.1 m hm),
      fun m hm => (reads k po x hw ex pk (hm.trans r.2)).2.not.1 (l.2.2 m hm), (reads k po x hw ex pk r.2).2⟩
  rcases κ with κ | ⟨_ | _, κ⟩
  · refine ⟨?_, fun n hn => ?_, fun kp n hn => ?_⟩
    · obtain ⟨w, J, c, e, hj, -, -, t⟩ := op _ (.inl rfl)
      obtain ⟨hw, sw, -, cs, rfl, -⟩ := complete h c hj hC
      have : v.toss = w.toss := (linear k hv hw sv sw e).elim (·.toss) (·.toss.symm)
      rw [this, e]; exact t
    · have lt := hn.trans rv.2
      obtain ⟨w, J, c, hj, n', r, e, l, np⟩ := op _ (.inr (.inr ⟨n, hn, rfl⟩))
      obtain ⟨-, r', -, -, a, -, b⟩ := seed lt c hj r (e.trans (kit lt)) l
      exact ⟨a n r'.2, b.not.1 np⟩
    · obtain ⟨u, eu, ru⟩ := exists_released hn
      have su : sent u < done u := ru.1.trans_lt ru.2
      have lt : sent u < done v := ru.1.trans_lt hn
      obtain ⟨w, J, c, e, hj, sw, t⟩ := op _ (.inr (.inl ⟨kp, sent u, mem_firsts.2 ⟨u, eu, su, rfl⟩, rfl⟩))
      obtain ⟨hw, -, -, cs, rfl, pk⟩ := complete h c (keepers_sub hj) hC
      obtain ⟨ex, z⟩ := earlier k hv hw lt ⟨le_rfl, sw⟩ (e.symm.trans (kit lt))
      obtain rfl : w = u := ex.same eu ⟨z.le, z ▸ sw⟩ ⟨le_rfl, su⟩
      exact (reads k po x hw ex pk ru.2).1.1 (t n ru)
  · obtain ⟨w, J, c, hj, n', r, e, l, np⟩ := op _ rfl
    obtain ⟨ex, r', ag, t, a, b, d⟩ := seed rv.2 c hj r e l
    obtain rfl : w = v := ex.same (.refl sv) r' rv
    exact ⟨ag, t, a, b, iff_of_false (d.not.1 np) nofun⟩
  · obtain ⟨w, J, c, hj, n', r, e, l, ps⟩ := op _ rfl
    obtain ⟨ex, r', ag, t, a, b, d⟩ := seed rv.2 c hj r e l
    obtain rfl : w = v := ex.same (.refl sv) r' rv
    exact ⟨ag, t, a, b, iff_of_true (d.1 ps) rfl⟩

end Ends
end RobustTables
