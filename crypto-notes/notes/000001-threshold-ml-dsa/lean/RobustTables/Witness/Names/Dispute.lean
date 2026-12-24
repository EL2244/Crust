import RobustTables.Witness.Names.Plan

/-! # A dispute names the cheater

One cheater signs among honest signers. With true sketches and a false open element its row fails in the account. With false sketches (D3) names it. -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Sound Sound.Dispute
open MoulinCores (Chal)
variable {p : Profile} {X : Firm p} {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {t : Twist X} {ε : ℝ} {j : p.Party}
namespace Disputes
section
variable {C : Finset p.Party} {Z : X.Cheats} {u u' : Both' Z}
/-- A round in which all parties answer goes on. -/
theorem round_all {S : Finset p.Party} {r : X.Round} {x} (h : Runs C C' Q key g Z (round S r).run u x u') :
    ∃ a, Runs C C' Q key g Z (order (.round S r)) u a u' ∧ ((∀ j ∈ S, a j ≠ none) → ∃ m, x = .ok m ∧ ∀ j ∈ S, a j = some (m j)) := by
  obtain ⟨a, w, h1, h2⟩ := path_run_lift_bind.1 h
  rcases path_run_bind.1 h2 with ⟨e, h3, rfl⟩ | ⟨_, w', h3, h4⟩
  · obtain ⟨rfl, ⟨e', i, hi⟩ | ⟨e', -⟩⟩ := runs_raise h3
    · simp only [Event.all, empty_union, mem_filter] at hi
      exact ⟨a, h1, fun ok => (ok i hi.1 hi.2).elim⟩
    · cases e'
  · obtain ⟨rfl, -⟩ := runs_raise h3
    obtain ⟨rfl, rfl⟩ := h4
    refine ⟨a, h1, fun ok => ⟨_, rfl, fun i hi => ?_⟩⟩
    obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (ok i hi)
    rw [e]; rfl
/-- The row of a signer with true open elements and true sketches is zero. -/
theorem row_true {w : X.Walk} {v : Both' Z} (bs : Beside Z w.view.list u v) {i : p.Party}
    (o : w.opens i = below w.height (padded C C' key g u.2.2.1.desk u.2.2.2 w.view w.chals i)) :
    True' C' key g v.2 i (.inr (.row (label w) ((label w).dl i) (sketches C g (label w) i))) := by
  have := (rowsZero p X (label w) (g.late (.weights (label w))) (g.masks (label w))).2 i
    (terms C' u.2.2.1.desk (values key u.2.2.2) (g.secrets w.view.list) w.view w.chals i) (g.pairPads C i w.view)
  show rowSum _ _ i (terms C' v.2.2.1.desk (values key v.2.2.2) _ w.view w.chals i) (below w.height (w.opens i)) _ _ = 0
  rw [terms_beside bs, o, After.below_below]
  exact this
/-- True sketches agree. -/
theorem sketches_swap {d : X.Dispute} {i l : p.Party} (hi : i ∈ d.view.list.signers) (hl : l ∈ d.view.list.signers) (ne : i ≠ l) : sketches C g d i l = sketches C g d l i := by
  rw [sketches, sketches, if_pos (mem_erase.2 ⟨ne.symm, hl⟩), if_pos (mem_erase.2 ⟨ne, hi⟩), pairPads_swap d.view i l, Sym2.eq_swap]
end
variable {u u' : Here {j} key t} {w : X.Walk}
/-- The signers other than the cheater. -/
theorem mem_others {S : Finset p.Party} {i : p.Party} : i ∈ S \ {j} ↔ i ∈ S.erase j := by rw [sdiff_singleton_eq_erase]
/-- Answered disputes and opened pairs stay along a run. -/
theorem runs_held (sh : StaysHeld) (fine : X.Fine {j} C' ε) {α : Type} {A : X.Office α} {a} (h : Runs {j} C' Q key g _ A u a u') :
    u.2.2.1.opened ⊆ u'.2.2.1.opened ∧ ∀ i n, u.2.2.1.answered i n ≠ none → u'.2.2.1.answered i n ≠ none :=
  (Path.keeps (I := fun _ => True) (L := fun u u' : Here {j} key t => u.2.2.1.opened ⊆ u'.2.2.1.opened ∧ ∀ i n, u.2.2.1.answered i n ≠ none → u'.2.2.1.answered i n ≠ none)
    (fun _ => ⟨subset_rfl, fun _ _ h => h⟩) (fun _ _ _ a b => ⟨a.1.trans b.1, fun i n h => b.2 i n (a.2 i n h)⟩)
    (fun _ u r u' d _ => ⟨trivial, (sh p X _ C' Q ε key g t fine _ u r u' d.1).1, (sh p X _ C' Q ε key g t fine _ u r u' d.1).2.1⟩) h trivial).2
variable (C' g w u) in
/-- The premises of a dispute beside the cheater `j`. -/
structure Starts : Prop where
  ready : Ready {j} C' key g w u.2
  fixed : ∀ y ∈ .coin w.view.list.coin :: w.view.list.items, y ∈ u.1.fixed
  recalls : Recalls {j} g w.view w.chals u.1.own
  signer : j ∈ w.view.list.signers
/-- (D1) and (D2): all signers answer, the honest ones with true sketches, and the cheater with the twist. -/
theorem answers (sh : StaysHeld) (sd : SaysDispute) (fine : X.Fine {j} C' ε) (s : Starts C' g u w) {x v}
    (h : Runs {j} C' Q key g _ (round w.view.list.signers (.dispute w.view.list.coin w.height (label w).dl w.last)).run u x v) :
    ∃ ψ, x = .ok ψ ∧ Beside _ w.view.list u v ∧ Answered {j} g (label w) (w.view.list.signers \ {j}) v.2.2.1 ∧ v.2.2.1.opened = u.2.2.1.opened ∧
      (∀ i ∈ w.view.list.signers \ {j}, ψ i = sketches {j} g (label w) i) ∧
      ψ j = fun l => if l ∈ w.view.list.signers.erase j then sketches {j} g (label w) j l + t.sketch else 0 := by
  obtain ⟨a, h1, all⟩ := round_all h
  obtain ⟨bs, ans, ha⟩ := first s.ready h1
  have hj := (sd p X _ C' Q ε key g t fine u v w.view.list.signers (label w)).1 w.last a s.fixed s.recalls h1 j (mem_singleton_self j)
  obtain ⟨ψ, rfl, hm⟩ := all fun i hi => by
    by_cases c : i = j
    · rw [c, hj]; nofun
    · rw [ha i (mem_sdiff.2 ⟨hi, notMem_singleton.2 c⟩)]; nofun
  exact ⟨ψ, rfl, bs, ans, (sh p X _ C' Q ε key g t fine (.inl (.inr (.round _ _))) u a v (runs_order.1 h1).1).2.2 (by simp),
    fun i hi => Option.some.inj ((hm i (mem_sdiff.1 hi).1).symm.trans (ha i hi)), Option.some.inj ((hm j s.signer).symm.trans hj)⟩
end Disputes
open Disputes
variable {u u' : Here {j} key t} {w : X.Walk}

/-- **A false open element fails in the account.** Take a run under fixed functions that meets no luck. Let the cheater `j` sign among honest signers and send true sketches, and
let the errors of the dispute be other than zero. Then no pair opens, the row of `j` is not zero on its true terms, and the dispute ends with the event that names `j` alone. -/
theorem dispute_row_of (sh : StaysHeld) (sd : SaysDispute) (sj : SaysJudged) (fine : X.Fine {j} C' ε) (ht : t.sketch = 0) (s : Starts C' g u w)
    (err : below w.height (∑ i ∈ w.view.list.signers,
      (terms C' u.2.2.1.desk (values key u.2.2.2) (g.secrets w.view.list) w.view w.chals i - below w.height (w.opens i))) ≠ 0) {r}
    (h : Runs {j} C' Q key g _ (dispute w).run u r u') : r = .error ⟨{j}, ∅⟩ ∧ u'.2.2.1.opened = u.2.2.1.opened ∧
      ¬ True' C' key g u'.2 j (.inr (.row (label w) ((label w).dl j) (sketches {j} g (label w) j))) ∧
      ∀ i ∈ w.view.list.signers.erase j, u'.2.2.1.answered i w.view.list.coin ≠ none := by
  rcases path_run_bind.1 h with ⟨e, h1, rfl⟩ | ⟨ψ, u₁, h1, h2⟩
  · obtain ⟨_, e', -⟩ := answers sh sd fine s h1; cases e'
  obtain ⟨_, e', bs, ans, op, hon, own⟩ := answers sh sd fine s h1
  cases e'
  have true (i) (hi : i ∈ w.view.list.signers) : ψ i = sketches {j} g (label w) i := by
    by_cases c : i = j
    · subst c
      rw [own, ht]
      funext l
      simp only [add_zero, sketches]
      split <;> rfl
    · exact hon i (mem_sdiff.2 ⟨hi, notMem_singleton.2 c⟩)
  have agree : ∀ i ∈ w.view.list.signers, ∀ l ∈ w.view.list.signers, i ≠ l → ψ i l = ψ l i := fun i hi l hl ne => by
    rw [true i hi, true l hl]; exact sketches_swap hi hl ne
  rw [dif_neg fun ⟨e, m, d⟩ => d (agree _ (mem_offDiag.1 m).1 _ (mem_offDiag.1 m).2.1 (mem_offDiag.1 m).2.2)] at h2
  obtain ⟨e, u₂, h3, h4⟩ := path_run_lift_bind.1 h2
  obtain ⟨v, h5, rfl⟩ := path_map.1 h3
  obtain ⟨q, good, f⟩ := runs_account h5
  obtain ⟨τ, hτ, eτ⟩ := sj p X _ C' Q ε key g t fine u₁ u₂ _ _ v h5 j (mem_inter.2 ⟨s.signer, mem_singleton_self j⟩)
  have zero (i) (hi : i ∈ w.view.list.signers \ {j}) : True' C' key g u₁.2 i (.inr (.row (label w) ((label w).dl i) (ψ i))) := by
    rw [hon i hi]; exact row_true bs (s.ready.opens i hi)
  have clear (i) (hi : i ∈ w.view.list.signers \ {j}) : v i = some True :=
    (f i (mem_sdiff.1 hi).1).1 (mem_sdiff.1 hi).2 (zero i hi) (hon i hi ▸ (ans i hi).2.2)
  have fails : ¬ τ := fun y => by
    obtain ⟨i, hi⟩ : (w.view.list.signers \ {j}).Nonempty := card_pos.1 (Nat.zero_lt_of_lt (fine.outside s.ready.form.card.ge).2)
    have z := good i hi (label w) _ _ rfl (by rw [Firm.Laid, bs.named]; exact s.ready.laid) s.ready.within
      ((rowsZero p X (label w) _ (g.masks (label w))).1 _ _ ψ agree fun l hl => by
        by_cases c : l = j
        · subst c; exact eτ.1 y
        · exact zero l (mem_sdiff.2 ⟨hl, notMem_singleton.2 c⟩))
    exact err (by simpa only [errorsAt, terms_beside bs] using z)
  have ev : (⟨{i ∈ w.view.list.signers | ∃ x ∈ v i, ¬ x}, {i ∈ w.view.list.signers | v i = none}⟩ : Event p) = ⟨{j}, ∅⟩ := by
    congr 1
    · ext i
      simp only [mem_filter, mem_singleton]
      refine ⟨fun ⟨hi, x, hx, n⟩ => by_contra fun c => n ?_, fun c => c ▸ ⟨s.signer, τ, hτ, fails⟩⟩
      rw [clear i (mem_sdiff.2 ⟨hi, notMem_singleton.2 c⟩)] at hx; cases hx; trivial
    · refine filter_eq_empty_iff.2 fun i hi n => ?_
      by_cases c : i = j
      · rw [c, hτ] at n; cases n
      · rw [clear i (mem_sdiff.2 ⟨hi, notMem_singleton.2 c⟩)] at n; cases n
  obtain ⟨rfl, ⟨rfl, -⟩ | ⟨-, none⟩⟩ := runs_raise h4
  · refine ⟨congrArg _ ev, by rw [q.held, op], fun y => fails (eτ.2 ?_), fun i hi => ?_⟩
    · rw [true j s.signer, True', ← terms_beside (q.beside w.view.list)]; exact y
    · rw [q.held, (ans i (mem_others.2 hi)).1]; nofun
  · rw [ev] at none; simp [Event.all] at none

/-- **A false sketch is named after (D3).** Take a run under fixed functions that meets no luck. Let the cheater `j` sign among honest signers and add a value other than zero to
its sketches. Then both ends of a pair of `j` sign, the pair opens, and the dispute ends with the event that names `j` alone. -/
theorem dispute_pair_of (sh : StaysHeld) (sd : SaysDispute) (fine : X.Fine {j} C' ε) (ht : t.sketch ≠ 0) (s : Starts C' g u w) {r}
    (h : Runs {j} C' Q key g _ (dispute w).run u r u') : r = .error ⟨{j}, ∅⟩ ∧ (∃ i ∈ w.view.list.signers.erase j, s(j, i) ∈ u'.2.2.1.opened) ∧
      ∀ i ∈ w.view.list.signers.erase j, u'.2.2.1.answered i w.view.list.coin ≠ none := by
  rcases path_run_bind.1 h with ⟨e, h1, rfl⟩ | ⟨ψ, u₁, h1, h2⟩
  · obtain ⟨_, e', -⟩ := answers sh sd fine s h1; cases e'
  obtain ⟨_, e', bs, ans, -, hon, own⟩ := answers sh sd fine s h1
  cases e'
  have kept (i) (hi : i ∈ w.view.list.signers.erase j) : u'.2.2.1.answered i w.view.list.coin ≠ none :=
    (runs_held sh fine h2).2 i _ (by rw [(ans i (mem_others.2 hi)).1]; nofun)
  have off {i} (hi : i ∈ w.view.list.signers.erase j) : ψ j i = sketches {j} g (label w) j i + t.sketch := by rw [own]; exact if_pos hi
  have back {i} (hi : i ∈ w.view.list.signers.erase j) : ψ i j = sketches {j} g (label w) j i := by
    rw [hon i (mem_others.2 hi)]; exact sketches_swap (mem_of_mem_erase hi) s.signer (ne_of_mem_erase hi)
  have c : ∃ e ∈ w.view.list.signers.offDiag, ψ e.1 e.2 ≠ ψ e.2 e.1 := by
    obtain ⟨i, hi⟩ : (w.view.list.signers \ {j}).Nonempty := card_pos.1 (Nat.zero_lt_of_lt (fine.outside s.ready.form.card.ge).2)
    replace hi := mem_others.1 hi
    exact ⟨(j, i), mem_offDiag.2 ⟨s.signer, mem_of_mem_erase hi, (ne_of_mem_erase hi).symm⟩, by rw [off hi, back hi]; simpa using ht⟩
  rw [dif_pos c] at h2
  obtain ⟨m, differ⟩ := c.choose_spec
  generalize c.choose = e at h2 m differ
  obtain ⟨a, b⟩ := e
  obtain ⟨ha, hb, ne⟩ := mem_offDiag.1 m
  dsimp only at ha hb ne differ
  replace h2 : Runs {j} C' Q key g _ (apart (label w) ψ a b (accounts w.view.list.signers fun i => .inr (.row (label w) ((label w).dl i) (ψ i)))).run u₁ r u' := h2
  have zero (i) (hi : i ∈ w.view.list.signers \ {j}) : True' C' key g u₁.2 i (.inr (.row (label w) ((label w).dl i) (ψ i))) := by
    rw [hon i hi]; exact row_true bs (s.ready.opens i hi)
  have pair : ({a, b} : Finset p.Party) ⊆ w.view.list.signers := by simp [insert_subset_iff, ha, hb]
  have sub : ∀ i ∈ ({a, b} : Finset p.Party) \ {j}, i ∈ w.view.list.signers \ {j} ∧ (if i = a then b else a) ∈ w.view.list.signers.erase i := fun i hi => by
    refine ⟨sdiff_subset_sdiff pair subset_rfl hi, ?_⟩
    split
    · next e => subst e; exact mem_erase.2 ⟨ne.symm, hb⟩
    · next e => exact mem_erase.2 ⟨Ne.symm e, ha⟩
  have both {x v} (h1 : Runs {j} C' Q key g _ (round {a, b} (.sign (label w) ψ fun i => if i = a then b else a)).run u₁ x v) : (∃ y, x = .ok y) ∧
      ∀ i ∈ ({a, b} : Finset p.Party) \ {j}, (i, (if i = a then b else a), label w, sketches {j} g (label w) i (if i = a then b else a)) ∈ v.2.2.1.signed := by
    obtain ⟨y, h2, all⟩ := round_all h1
    obtain ⟨-, some, sg⟩ := signs ans hon zero sub h2
    refine ⟨(all fun i hi => ?_).imp fun _ h => h.1, sg⟩
    by_cases c : i = j
    · rw [c, (sd p X _ C' Q ε key g t fine u₁ v _ (label w)).2 ψ _ y h2 j (mem_singleton_self j)]; nofun
    · exact some i (mem_sdiff.2 ⟨hi, notMem_singleton.2 c⟩)
  rcases path_run_bind.1 h2 with ⟨e, h3, rfl⟩ | ⟨_, u₂, h3, h4⟩
  · obtain ⟨_, e'⟩ := (both h3).1; cases e'
  have sg := (both h3).2
  obtain ⟨r₂, u₃, h5, h6⟩ := path_run_lift_bind.1 h4
  have end₁ : a ∈ ({j} : Finset p.Party) ∨ (a, b, label w, ψ a b) ∈ u₂.2.2.1.signed := or_iff_not_imp_left.2 fun c => by
    have := sg a (mem_sdiff.2 ⟨mem_insert_self .., c⟩)
    rwa [if_pos rfl, ← hon a (mem_sdiff.2 ⟨ha, c⟩)] at this
  have end₂ : b ∈ ({j} : Finset p.Party) ∨ (b, a, label w, ψ b a) ∈ u₂.2.2.1.signed := or_iff_not_imp_left.2 fun c => by
    have := sg b (mem_sdiff.2 ⟨by simp, c⟩)
    rwa [if_neg ne.symm, ← hon b (mem_sdiff.2 ⟨hb, c⟩)] at this
  obtain ⟨rfl, q⟩ := runs_pair ⟨ne, differ, end₁, end₂⟩ h5
  have op : s(a, b) ∈ u₃.2.2.1.opened := by rw [q.held]; exact Set.mem_insert _ _
  obtain ⟨π, u₄, h7, h8⟩ := path_run_lift_bind.1 h6
  obtain ⟨rfl, rfl⟩ := runs_pairPads op h7
  obtain ⟨ω, u₅, h9, h10⟩ := path_run_lift_bind.1 h8
  obtain ⟨rfl, rfl, -⟩ := runs_late h9
  have et : sketch (label w) (g.late (.weights (label w))) (g.pairPads {j} a (label w).view b) ((some (g.masks (label w) s(a, b))).getD 0) = sketches {j} g (label w) a b := by
    rw [sketches, if_pos (mem_erase.2 ⟨ne.symm, hb⟩)]; rfl
  rw [et] at h10
  have ends : (∃ i ∈ w.view.list.signers.erase j, s(j, i) = s(a, b)) ∧
      (if ψ a b = sketches {j} g (label w) a b then ∅ else {a}) ∪ (if ψ b a = sketches {j} g (label w) a b then ∅ else {b}) = ({j} : Finset p.Party) := by
    by_cases c : a = j
    · subst c
      have m := mem_erase.2 ⟨ne.symm, hb⟩
      exact ⟨⟨b, m, rfl⟩, by rw [if_neg (by rw [off m]; simpa using ht), if_pos (back m), union_empty]⟩
    by_cases c' : b = j
    · subst c'
      have m := mem_erase.2 ⟨ne, ha⟩
      have sw := sketches_swap (C := {b}) (g := g) (d := label w) ha hb ne
      exact ⟨⟨a, m, Sym2.eq_swap⟩, by rw [if_pos ((back m).trans sw.symm), if_neg (by rw [off m, sw]; simpa using ht), empty_union]⟩
    · refine (differ ?_).elim
      rw [hon a (mem_sdiff.2 ⟨ha, notMem_singleton.2 c⟩), hon b (mem_sdiff.2 ⟨hb, notMem_singleton.2 c'⟩)]
      exact sketches_swap ha hb ne
  dsimp only at h10
  rw [ends.2] at h10
  rcases path_run_bind.1 h10 with ⟨e, h11, rfl⟩ | ⟨_, u₆, h11, -⟩
  · obtain ⟨rfl, ⟨e', -⟩ | ⟨e', -⟩⟩ := runs_raise h11 <;> cases e'
    obtain ⟨i, hi, e⟩ := ends.1
    exact ⟨rfl, ⟨i, hi, e ▸ op⟩, kept⟩
  · obtain ⟨-, ⟨e', -⟩ | ⟨-, e'⟩⟩ := runs_raise h11
    · cases e'
    · simp [Event.all] at e'

end RobustTables.Witness.Names
