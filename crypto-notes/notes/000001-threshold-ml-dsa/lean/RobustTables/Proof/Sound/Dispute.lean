import RobustTables.Proof.Sound.DisputeMoves

/-! # Progress: a dispute names cheaters alone, or the open elements sum to the true terms -/
noncomputable section
namespace RobustTables.Sound
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal bits Valid)
namespace Dispute
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {u u' : Both' Z}

variable (C g) in
/-- The parties of `D` have answered the dispute with their sketches, and still hold the list. -/
def Answered (d : X.Dispute) (D : Finset p.Party) (W : X.Held) : Prop := ∀ j ∈ D, W.answered j d.view.list.coin = some (d, sketches C g d j) ∧
  (j, d.view.list.coin) ∈ W.holds ∧ .row d (d.dl j) (sketches C g d j) ∈ W.told j
/-- The label of the dispute on a record. -/
abbrev label (w : X.Walk) : X.Dispute := ⟨w.view, w.chals, w.height, fun j => below w.height (w.opens j)⟩

theorem terms_beside {l : Listing p} (h : Beside Z l u u') (s v chals j) :
    terms C' u'.2.2.1.desk (values key u'.2.2.2) s v chals j = terms C' u.2.2.1.desk (values key u.2.2.2) s v chals j := by
  rw [terms, terms, h.setting, h.values]

/-- (D1) and (D2): all honest signers answer. -/
theorem first {w : X.Walk} (ready : Ready C C' key g w u.2) {a}
    (h : Runs C C' Q key g Z (order (.round w.view.list.signers (.dispute w.view.list.coin w.height (label w).dl w.last))) u a u') :
    Beside Z w.view.list u u' ∧ Answered C g (label w) (w.view.list.signers \ C) u'.2.2.1 ∧
      ∀ j ∈ w.view.list.signers \ C, a j = some (sketches C g (label w) j) := by
  obtain ⟨b, s, h1, e, q⟩ := runs_round (by simp) h
  have := plays_round (S := w.view.list.signers \ C) (P := fun j a => a = some (sketches C g (label w) j))
    (I := fun D s => Beside Z w.view.list u (u.1, s) ∧ s.2.1.seen = u.2.2.1.seen ∧ s.2.1.holds = u.2.2.1.holds ∧ Answered C g (label w) D s.2.1 ∧
      ∀ j ∉ D, s.2.1.answered j = u.2.2.1.answered j) (fun D j s a t _ hj hD ⟨bs, seen, holds, ans, rest⟩ hp => by
      obtain ⟨F, W, V⟩ := s
      obtain ⟨h1, h2, h3⟩ := ready.holding j hj
      obtain ⟨rfl, rfl⟩ := plays_dispute (d := label w) (n := done w.view) (by rw [← h1]; exact congrFun₂ seen _ _) (by rw [← holds] at h2; exact h2)
        (by rw [← h3]; exact congrFun (rest j hD) _) ready.height (ready.last.imp id fun l => by
          have := bs.setting []
          dsimp only at this
          rw [this]; exact l j hj) hp
      have mine : below w.height (padded C C' key g W.desk V w.view w.chals j) = (label w).dl j := by
        have := terms_beside (C' := C') (key := key) bs (g.secrets w.view.list) w.view w.chals j
        dsimp only at this
        rw [padded, this]
        show _ = below w.height (w.opens j)
        rw [ready.opens j hj, After.below_below]; rfl
      refine ⟨⟨bs.trans (beside_answer u.1 F W V j (label w) _ _), seen, holds, fun i hi => ?_, fun i hi => ?_⟩, rfl⟩
      · by_cases e : i = j
        · subst e
          refine ⟨?_, by rw [← holds] at h2; exact h2, ?_⟩
          · show update W.answered i _ i _ = _
            rw [update_self, update_self]
          · show _ ∈ update W.told i _ i
            rw [update_self, mine]; exact Set.mem_insert _ _
        · obtain ⟨a1, a2, a3⟩ := ans i ((mem_insert.1 hi).resolve_left e)
          refine ⟨?_, a2, ?_⟩
          · show update W.answered j _ i _ = _
            rw [update_of_ne e]; exact a1
          · show _ ∈ update W.told j _ i
            rw [update_of_ne e]; exact a3
      · show update W.answered j _ i = _
        rw [update_of_ne fun e : i = j => hi (e ▸ mem_insert_self _ _)]
        exact rest i fun m => hi (mem_insert_of_mem m)) h1 ⟨Beside.refl _ _, rfl, rfl, fun _ h => (notMem_empty _ h).elim, fun _ _ => rfl⟩
  refine ⟨this.1.1.trans (q.beside _), ?_, fun j hj => (e j (mem_sdiff.1 hj).2).trans (this.2 j hj)⟩
  rw [q.held]; exact this.1.2.2.2.1

/-- (D3): both honest ends sign. -/
theorem signs {d : X.Dispute} {D : Finset p.Party} (ans : Answered C g d D u.2.2.1) {S : Finset p.Party} {other : p.Party → p.Party}
    {ψ : p.Party → p.Party → X.Both} (true : ∀ j ∈ D, ψ j = sketches C g d j) (zero : ∀ j ∈ D, True' C' key g u.2 j (.inr (.row d (d.dl j) (ψ j))))
    (sub : ∀ j ∈ S \ C, j ∈ D ∧ other j ∈ d.view.list.signers.erase j) {a}
    (h : Runs C C' Q key g Z (order (.round S (.sign d ψ other))) u a u') :
    Beside Z d.view.list u u' ∧ (∀ j ∈ S \ C, a j ≠ none) ∧ ∀ j ∈ S \ C, (j, other j, d, sketches C g d j (other j)) ∈ u'.2.2.1.signed := by
  obtain ⟨b, s, h1, e, q⟩ := runs_round (by simp) h
  have := plays_round (S := S \ C) (P := fun _ a => a ≠ none)
    (I := fun E s => Beside Z d.view.list u (u.1, s) ∧ Answered C g d D s.2.1 ∧ ∀ j ∈ E, (j, other j, d, sketches C g d j (other j)) ∈ s.2.1.signed)
    (fun E j s a t _ hj _ ⟨bs, ans, sg⟩ hp => by
      obtain ⟨F, W, V⟩ := s
      obtain ⟨a1, a2, a3⟩ := ans j (sub j hj).1
      rw [← true j (sub j hj).1] at a1 a3
      have z := zero j (sub j hj).1
      rw [True', ← terms_beside bs] at z
      obtain ⟨ha, rfl⟩ := plays_sign a1 a2 (sub j hj).2 z a3 hp
      refine ⟨⟨bs.trans (beside_signed _ u.1 F W V _ W.opened), ans, fun i hi => ?_⟩, ha⟩
      rcases mem_insert.1 hi with rfl | hi
      exacts [true i (sub i hj).1 ▸ Set.mem_insert _ _, Set.mem_insert_of_mem _ (sg i hi)]) h1 ⟨Beside.refl _ _, ans, fun _ h => (notMem_empty _ h).elim⟩
  refine ⟨this.1.1.trans (q.beside _), fun j hj => (e j (mem_sdiff.1 hj).2).trans_ne (this.2 j hj), ?_⟩
  rw [q.held]; exact this.1.2.2

/-- The part of a dispute after two ends have differed. -/
def apart (d : X.Dispute) (ψ : p.Party → p.Party → X.Both) (j l : p.Party) (rest : X.Work Unit) : X.Work Unit := do
  let _ ← round {j, l} (.sign d ψ fun i => if i = j then l else j)
  let r : Option X.Both ← orders (.pair j l d (ψ j l) (ψ l j))
  let π : X.Opens ← does (List.sum <$> (trail d.view).mapM fun y => (fun m : Option (y.Msg X.R) => spread y (y.gather j fun _ => m.getD 0)) <$>
    order (.pads y s(j, l)))
  let t := sketch d (← orders (.late (.weights d))) π (r.getD 0)
  raise { named := (if ψ j l = t then ∅ else {j}) ∪ if ψ l j = t then ∅ else {l} }
  rest
/-- If two ends differ, the true sketch names a cheater. -/
theorem runs_apart {d : X.Dispute} {ψ : p.Party → p.Party → X.Both} {j l : p.Party} {rest : X.Work Unit} {r}
    (ans : Answered C g d (d.view.list.signers \ C) u.2.2.1) (true : ∀ i ∈ d.view.list.signers \ C, ψ i = sketches C g d i)
    (zero : ∀ i ∈ d.view.list.signers \ C, True' C' key g u.2 i (.inr (.row d (d.dl i) (ψ i)))) (hj : j ∈ d.view.list.signers) (hl : l ∈ d.view.list.signers) (ne : j ≠ l) (differ : ψ j l ≠ ψ l j)
    (h : Runs C C' Q key g Z (apart d ψ j l rest).run u r u') : Beside Z d.view.list u u' ∧ ∃ e, r = .error e ∧ e.On C d.view.list.signers := by
  have pair : ({j, l} : Finset p.Party) ⊆ d.view.list.signers := by simp [insert_subset_iff, hj, hl]
  have sub : ∀ i ∈ ({j, l} : Finset p.Party) \ C, i ∈ d.view.list.signers \ C ∧ (if i = j then l else j) ∈ d.view.list.signers.erase i := fun i hi => by
    refine ⟨sdiff_subset_sdiff pair subset_rfl hi, ?_⟩
    split
    · next e => subst e; exact mem_erase.2 ⟨ne.symm, hl⟩
    · next e => exact mem_erase.2 ⟨Ne.symm e, hj⟩
  rcases path_run_bind.1 h with ⟨e, h1, rfl⟩ | ⟨_, u₁, h1, h2⟩
  · obtain ⟨a, h2, h3⟩ := runs_roundWork h1
    obtain ⟨bs, some, -⟩ := signs ans true zero sub h2
    obtain ⟨e', he, ev⟩ | ⟨_, he, -⟩ := h3 some
    · cases he; exact ⟨bs, e, rfl, ev.1, ev.2.trans (inter_subset_inter pair subset_rfl)⟩
    · cases he
  obtain ⟨a, h1', -⟩ := runs_roundWork h1
  obtain ⟨bs, -, sg⟩ := signs ans true zero sub h1'
  obtain ⟨r₂, u₂, h3, h4⟩ := path_run_lift_bind.1 h2
  have end₁ : j ∈ C ∨ (j, l, d, ψ j l) ∈ u₁.2.2.1.signed := or_iff_not_imp_left.2 fun c => by
    have := sg j (by simp [c])
    rwa [if_pos rfl, ← true j (mem_sdiff.2 ⟨hj, c⟩)] at this
  have end₂ : l ∈ C ∨ (l, j, d, ψ l j) ∈ u₁.2.2.1.signed := or_iff_not_imp_left.2 fun c => by
    have := sg l (by simp [c])
    rwa [if_neg ne.symm, ← true l (mem_sdiff.2 ⟨hl, c⟩)] at this
  obtain ⟨rfl, q⟩ := runs_pair ⟨ne, differ, end₁, end₂⟩ h3
  obtain ⟨π, u₃, h5, h6⟩ := path_run_lift_bind.1 h4
  obtain ⟨rfl, rfl⟩ := runs_pairPads (by rw [q.held]; exact Set.mem_insert _ _) h5
  obtain ⟨ω, u₄, h7, h8⟩ := path_run_lift_bind.1 h6
  obtain ⟨rfl, rfl, -⟩ := runs_late h7
  have bs' := (bs.trans (beside_signed d.view.list u₁.1 u₁.2.1 u₁.2.2.1 u₁.2.2.2 u₁.2.2.1.signed (insert s(j, l) u₁.2.2.1.opened))).trans (q.beside _)
  set t := sketch d (g.late (.weights d)) (g.pairPads C j d.view l) (g.masks d s(j, l)) with ht
  have one : j ∉ C → ψ j l = t := fun c => by rw [true j (mem_sdiff.2 ⟨hj, c⟩), sketches, if_pos (mem_erase.2 ⟨ne.symm, hl⟩)]
  have two : l ∉ C → ψ l j = t := fun c => by
    rw [true l (mem_sdiff.2 ⟨hl, c⟩), sketches, if_pos (mem_erase.2 ⟨ne, hj⟩), pairPads_swap, Sym2.eq_swap]
  have ev : Event.On C { named := (if ψ j l = t then ∅ else {j}) ∪ if ψ l j = t then ∅ else {l} } d.view.list.signers := by
    refine ⟨?_, fun i hi => ?_⟩
    · by_cases e : ψ j l = t
      · exact ⟨l, by simp [Event.all, show ψ l j ≠ t from fun e' => differ (e.trans e'.symm)]⟩
      · exact ⟨j, by simp [Event.all, e]⟩
    · simp only [Event.all, union_empty, mem_union] at hi
      rcases hi with hi | hi <;> split at hi <;> first | exact (notMem_empty _ hi).elim | skip
      · next e => rw [mem_singleton.1 hi]; exact mem_inter.2 ⟨hj, by_contra fun c => e (one c)⟩
      · next e => rw [mem_singleton.1 hi]; exact mem_inter.2 ⟨hl, by_contra fun c => e (two c)⟩
  rcases path_run_bind.1 h8 with ⟨e, h9, rfl⟩ | ⟨_, u₅, h9, -⟩
  · obtain ⟨rfl, ⟨e', -⟩ | ⟨e', -⟩⟩ := runs_raise h9
    · cases e'; exact ⟨bs', _, rfl, ev⟩
    · cases e'
  · obtain ⟨-, ⟨e', -⟩ | ⟨-, e'⟩⟩ := runs_raise h9
    · cases e'
    · exact (ev.1.ne_empty e').elim
end Dispute
open Dispute

theorem disputes_of (_ : Keeps) (_ : KeepsNet) (rows : RowsZero) : Disputes := by
  intro p X C C' Q ε key g Z fine w u r u' _ ready h
  rcases path_run_bind.1 h with ⟨e, h1, rfl⟩ | ⟨ψ, u₁, h1, h2⟩
  · obtain ⟨a, h2, h3⟩ := runs_roundWork h1
    obtain ⟨bs, -, ha⟩ := first ready h2
    obtain ⟨e', he, ev⟩ | ⟨_, he, -⟩ := h3 fun j hj => by rw [ha j hj]; simp
    · cases he; exact ⟨bs, ev⟩
    · cases he
  obtain ⟨a, h1', h3⟩ := runs_roundWork h1
  obtain ⟨bs, ans, ha⟩ := first ready h1'
  obtain ⟨_, he, -⟩ | ⟨_, he, hm⟩ := h3 fun j hj => by rw [ha j hj]; simp
  · cases he
  cases he
  have true : ∀ j ∈ w.view.list.signers \ C, ψ j = sketches C g (label w) j := fun j hj =>
    Option.some.inj ((hm j (mem_sdiff.1 hj).1).symm.trans (ha j hj))
  have zero : ∀ j ∈ w.view.list.signers \ C, True' C' key g u₁.2 j (.inr (.row (label w) ((label w).dl j) (ψ j))) := fun j hj => by
    have := (rows p X (label w) (g.late (.weights (label w))) (g.masks (label w))).2 j
      (terms C' u.2.2.1.desk (values key u.2.2.2) (g.secrets w.view.list) w.view w.chals j) (g.pairPads C j w.view)
    show rowSum _ _ j (terms C' u₁.2.2.1.desk (values key u₁.2.2.2) _ w.view w.chals j) (below w.height (w.opens j)) (ψ j) _ = 0
    rw [terms_beside bs, true j hj, ready.opens j hj, After.below_below]
    exact this
  by_cases c : ∃ e ∈ w.view.list.signers.offDiag, ψ e.1 e.2 ≠ ψ e.2 e.1
  · rw [dif_pos c] at h2
    obtain ⟨m, ne⟩ := c.choose_spec
    obtain ⟨hj, hl, ne'⟩ := mem_offDiag.1 m
    obtain ⟨bs', e, rfl, ev⟩ := runs_apart (d := label w) ans true zero hj hl ne' ne h2
    exact ⟨bs.trans bs', ev⟩
  rw [dif_neg c] at h2
  obtain ⟨q, ⟨_, good⟩, out⟩ := runs_accounts h2 fun j hj => ⟨zero j hj, true j hj ▸ (ans j hj).2.2⟩
  refine ⟨bs.trans (q.beside _), ?_⟩
  rcases out with ⟨e, rfl, ev⟩ | ⟨rfl, all⟩
  · exact ev
  obtain ⟨j, hj⟩ : (w.view.list.signers \ C).Nonempty := card_pos.1 (Nat.zero_lt_of_lt (fine.outside ready.form.card.ge).2)
  have zero := good j hj (label w) _ _ rfl (by rw [Laid, bs.named]; exact ready.laid) ready.within
    ((rows p X (label w) _ (g.masks (label w))).1 _ _ ψ (fun i hi l hl ne => by_contra fun d => c ⟨(i, l), mem_offDiag.2 ⟨hi, hl, ne⟩, d⟩) all)
  simpa only [errorsAt, terms_beside bs] using zero

end RobustTables.Sound
