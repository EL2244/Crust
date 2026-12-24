import MoulinHelped.Adaptive.Proof.MoreMendStep
/-! # The patch of the rounds at the fall gives the left state -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {m : ℕ} {π : Table G}
namespace Mend
section
variable (fit : G.Fit) (out : j ∉ P) (bears : G.Bears (insert j P)) (h : Lane g Sx Sp ω (insert j P) zf nf who lf) (said : Said g (insert j P) zf nf lf)
  (scope : Scope Sx Sp (insert j P) zf)
include fit out bears h said scope
omit out in
/-- The round closes at the fall with the sum that it has on the left side. -/
theorem whole_eq (st : Stage g P j Sx Sp zf nf lf m n l) (e : zf.links[m]? = some (d, π)) (hC : C ∈ crowds zf.w) (r : Round C d)
    (hy : nf.moved[C.no]? = some y) (shut : Shut (insert j P) zf d) :
    whole g (insert j P) zf.s n l C y d = ∑ i ∈ d.task.signers \ insert j P, nf.sent d i := by
  have ch := chain_shut fit bears subset_rfl h.neat scope
  rw [said.total C hC y hy d shut r.under, whole, whole, gains_congr r (fun k _ => congrFun (base_bare st.lag.bare C) k) fun _ _ => rfl,
    mask_eq h.boxed st.boxed h.neat.roster ch (chain_mixed fit bears h.neat scope m) h.recs.1 st.fixed.2 st.lag.bare hC r fun lt =>
      ⟨ch.pred d shut C hC r.under lt, .inr ⟨h.neat.links.2.2 m d (key_get e) C hC r.under lt, ch.pred d shut C hC r.under lt⟩⟩]
theorem stage_step (st : Stage g P j Sx Sp zf nf lf m n l) (e : zf.links[m]? = some (d, π)) :
    ∃ τ n₁ l₁, Goes (box G g) (Stand.patchRound P j (standAt (bend P j zf nf ω) zf m) m n) l τ (standAt (bend P j zf nf ω) zf (m + 1), n₁) l₁ ∧
      seen τ = [] ∧ Stage g P j Sx Sp zf nf lf (m + 1) n₁ l₁ := by
  obtain ⟨C, hC, i₀, step⟩ := (h.neat.links.2.1 d).1 (List.mem_of_getElem? (key_get e))
  have r := (step.round h.neat hC).1
  have get := stand_get (bd := bend P j zf nf ω) e
  have link := linkAt_eq h.neat (List.mem_of_getElem? e)
  have sent := st.sent d
  rw [if_neg (not_yet e h.neat)] at sent
  have keep (c : Shut (insert j P) zf d → Shut P zf d) : Stage g P j Sx Sp zf nf lf (m + 1) { n with sent := update n.sent d (nf.sent d) } l :=
    st.next e ⟨rfl, rfl, rfl, rfl⟩ (st.boxed.notes rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) fun _ => mixed_same e c) st.lag
  by_cases hj : j ∈ d.task.signers
  swap
  · have zero : bend P j zf nf ω d = 0 := by rw [bend_eq, if_neg fun c => hj c.1]
    have same : n.sent d = nf.sent d := by
      rw [sent]; funext i
      split_ifs with c
      · rw [want, if_neg fun q : i = j => hj (q ▸ (mem_sdiff.1 c.1).1), if_neg hj, add_zero]
      · exact (said.zero d i (by rwa [sdiff_out hj])).symm
    refine ⟨[], n, l, ?_, rfl, ?_⟩
    · rw [round_skip get hj, ← stand_set e]
      rw [zero, table_add_zero] at get
      obtain ⟨lt, q⟩ := List.getElem?_eq_some_iff.1 get
      rw [← q, List.set_getElem_self]
      exact .ret _ _
    · have := keep fun c => ⟨c.1, sdiff_out hj ▸ c.2⟩
      rwa [← same, update_eq_self] at this
  obtain ⟨x, hx⟩ := min_of_nonempty (round_left r fit bears h.neat.roster hC)
  have nj : j ∉ d.task.signers \ insert j P := fun q => (mem_sdiff.1 q).2 (mem_insert_self _ _)
  have back (c : zf.s.Marked j d ∨ Shut (insert j P) zf d) : π + bend P j zf nf ω d + tug P j x (padAmong π (insert j (d.task.signers \ insert j P)) j -
      padAmong (π + bend P j zf nf ω d) (insert j (d.task.signers \ insert j P)) j) = π := by
    rw [bend_eq, if_pos ⟨hj, c⟩, hx]
    exact tug_back out (mem_of_min hx) nj
  by_cases mj : zf.s.Marked j d
  · obtain ⟨a, ea, -, own⟩ := h.neat.sender hC r.under mj
    refine ⟨[], _, l, ?_, rfl, keep fun c => ⟨c.1, fun i hi => (mem_split (j := j) hi).elim (· ▸ mj) (c.2 i)⟩⟩
    rw [round_sent get hj hx ea, landed_eq e h.neat hC r said hj sent]
    · exact .ret _ _
    have : n.sent d j - ((More.said g C j d).body (additiveShares d.task j a.own.2)).sum = padAmong π (insert j (d.task.signers \ insert j P)) j := by
      rw [sent, said_sum, own]
      simp only [if_pos (And.intro (mem_sdiff.2 ⟨hj, out⟩) mj), want, if_true, find_crowd h.neat.roster hC r.under, Option.elim, link, add_sub_cancel_left]
    rw [this]; exact back (.inl mj)
  by_cases shut : Shut (insert j P) zf d
  swap
  · refine ⟨[], _, l, ?_, rfl, keep fun c => absurd c shut⟩
    rw [round_keep get hj hx (sender_none mj) fun all => shut ⟨⟨C, hC, r⟩, fun i hi => (sender_iff (zf := zf) h.neat hC r).1 (all i hi)⟩,
      landed_eq e h.neat hC r said hj sent]
    · exact .ret _ _
    rw [sub_self, tug_short (by rw [← cutL_apply, map_zero]), bend_eq, if_neg fun c => c.2.elim mj shut, table_add_zero, table_add_zero]
  obtain ⟨a, ea, ta, own⟩ := h.neat.sender hC r.under (shut.2 x (mem_of_min hx))
  obtain ⟨y, hy⟩ := record_of h hC
  have next (d') : mixed P j zf (m + 1) d' ↔ mixed P j zf m d' ∨ d' = d := (mixed_next e).trans (or_congr_right (and_iff_left shut))
  have ch' := chain_mixed fit bears h.neat scope (m + 1)
  rw [show mixed P j zf (m + 1) = _ from funext fun d' => propext (next d')] at ch'
  obtain ⟨τ, X, v, l₁, go, quiet, boxed, hb, same, -, -, mus⟩ := st.boxed.close (a := a) (f := More.said g C x d) h.neat.roster
    (chain_mixed fit bears h.neat scope m) ch' scope.few (fun c => c.elim (fun c => mj (c.2 j (mem_sdiff.2 ⟨hj, out⟩))) fun c => not_yet e h.neat c.1)
    hC r (st.fixed.2.1 ▸ hy) ⟨ta, by rw [own]⟩ ⟨said_step .., fun o => said_sum ..⟩ (insert j P) zf.s
  refine ⟨τ, _, l₁, ?_, quiet, st.next e (n := { n with extra := X, sums := v }) ⟨rfl, rfl, rfl, rfl⟩
    (boxed.notes rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) next) ⟨hb.trans st.lag.bare, fun key b i c => (same key b i c).trans (st.lag.same key b i c), fun key mu c => ?_⟩⟩
  · rw [round_close get hj hx (sender_none mj) ea mj fun i hi => (sender_iff (zf := zf) h.neat hC r).2 (shut.2 i hi), goes_map]
    refine ⟨_, go, (landed_eq (n := { n with extra := X, sums := v }) e h.neat hC r said hj sent ?_).symm⟩
    have : whole g (insert j P) zf.s n l C y d - ∑ i ∈ d.task.signers \ insert j P, n.sent d i = padAmong π (insert j (d.task.signers \ insert j P)) j := by
      rw [whole_eq fit bears h said scope st e hC r hy shut, pad_anti nj, ← sum_sub_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun i hi => ?_
      have ne : i ≠ j := fun q => nj (q ▸ hi)
      rw [sent]
      simp only [if_pos (And.intro (sdiff_subset_sdiff subset_rfl (subset_insert j P) hi) (shut.2 i hi)), want, if_neg ne, if_pos hj, link,
        sub_add_cancel_left]
    dsimp only
    rw [this]; exact back (.inr shut)
  · rcases mus key mu c with q | ⟨rfl, k, hk, b, hb', rfl⟩
    · exact st.lag.mus key q
    · exact h.boxed.mus C hC d shut r.under k hk b (base_bare st.lag.bare C ▸ hb')
theorem stages (st : Stage g P j Sx Sp zf nf lf 0 n l) (m : ℕ) (le : m ≤ zf.links.length) :
    ∃ τ n₁ l₁, Goes (box G g) (((List.range m).foldlM (Stand.patchRound P j) (standAt (bend P j zf nf ω) zf 0)).run n) l τ
      (standAt (bend P j zf nf ω) zf m, n₁) l₁ ∧ seen τ = [] ∧ Stage g P j Sx Sp zf nf lf m n₁ l₁ := by
  induction m with
  | zero => exact ⟨[], n, l, .ret _ _, rfl, st⟩
  | succ m ih =>
    obtain ⟨τ, n₁, l₁, go, quiet, st₁⟩ := ih (by omega)
    obtain ⟨τ', n₂, l₂, go', quiet', st₂⟩ := stage_step fit out bears h said scope st₁ (List.getElem?_eq_getElem (i := m) le)
    refine ⟨τ ++ τ', n₂, l₂, ?_, by rw [seen, Talk.seen_append]; exact List.append_eq_nil_iff.2 ⟨quiet, quiet'⟩, st₂⟩
    rw [List.range_succ, List.foldlM_append, StateT.run_bind]
    refine go.bind ?_
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
    exact go'
end
end Mend
open Mend

theorem mend_eq (fit : G.Fit) (out : j ∉ P) (bears : G.Bears (insert j P)) (h : Lane g Sx Sp ω (insert j P) zf nf who lf) (said : Said g (insert j P) zf nf lf)
    (scope : Scope Sx Sp (insert j P) zf) (moved : n'.moved = nf.moved)
    (patched : patch P j (z', n') = ({ zf with links := z'.links }, { n' with coins := nf.coins }))
    (side : Abreast g P j (bend P j zf nf ω) zf nf zf nf z' n') (boxed : Boxed g Sx Sp (Shut P zf) zf.w n' l') (lag : Lag (onBlocks Sx) lf l') :
    ∃ τ l₁, Goes (box G g) (mend P j (z', n')) l' τ (zf, nf) l₁ ∧ seen τ = [] ∧ Alike lf l₁ := by
  have first : ({ zf with links := z'.links } : Stand G) = standAt (bend P j zf nf ω) zf 0 := by
    simp only [standAt, side.links, Nat.not_lt_zero, if_false, Stand.mk.injEq, true_and]
    exact List.ext_getElem? fun k => by rw [List.getElem?_map, List.getElem?_mapIdx]
  have last : standAt (bend P j zf nf ω) zf zf.links.length = zf := by
    have : (zf.links.mapIdx fun k y => if k < zf.links.length then y else (y.1, y.2 + bend P j zf nf ω y.1)) = zf.links :=
      List.ext_getElem (by simp) fun k h₁ h₂ => by rw [List.getElem_mapIdx, if_pos h₂]
    rw [standAt, this]
  have st : Mend.Stage g P j Sx Sp zf nf lf 0 { n' with coins := nf.coins } l' :=
    ⟨⟨rfl, moved, side.masks⟩, fun d => by rw [List.take_zero, if_neg List.not_mem_nil]; exact funext (side.sent d),
      boxed.notes rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) fun d => or_iff_left fun c => List.not_mem_nil c.1, lag⟩
  obtain ⟨τ, n₁, l₁, go, quiet, st₁⟩ := stages fit out bears h said scope st _ le_rfl
  have all : (zf.links.map (·.1)).take zf.links.length = zf.links.map (·.1) := List.take_of_length_le (by simp)
  have key {i d} (m : zf.s.Marked i d) : d ∈ zf.links.map (·.1) := Trod.link h.neat (h.neat.marks i d m)
  have closed (d) : Shut (insert j P) zf d ↔ mixed P j zf zf.links.length d := by
    refine ⟨fun c => .inr ⟨?_, c⟩, mixed_shut⟩
    obtain ⟨C, hC, r⟩ := c.1
    obtain ⟨i, hi⟩ := round_left r fit bears h.neat.roster hC
    rw [all]; exact key (c.2 i hi)
  obtain ⟨extra, sums, alike⟩ := h.boxed.same (st₁.boxed.notes rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) closed) h.neat.roster
    (chain_shut fit bears subset_rfl h.neat scope) h.recs.1 st₁.fixed.2 st₁.lag
  have sent : n₁.sent = nf.sent := funext fun d => by
    rw [st₁.sent, all]
    split_ifs with c
    · rfl
    · funext i
      rw [if_neg fun q => c (key q.2), said.zero d i fun q => c (key q.2)]
  have same : n₁ = nf := by
    obtain ⟨a, b, c⟩ := st₁.fixed
    show Notes.mk n₁.coins n₁.moved n₁.masks n₁.sent n₁.sums n₁.extra = _
    rw [a, b, c, sent, sums, extra]
  refine ⟨τ, l₁, ?_, quiet, alike⟩
  rw [last, same] at go
  simp only [mend, patched, side.links, List.length_map]
  rw [← side.links, first]
  exact go
end MoulinHelped.Adaptive.More
