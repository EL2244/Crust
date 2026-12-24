import Graupel.Moves.Witness.Claims
import Graupel.Witness.IdealKeygen.Resharing.Move
/-! # Limits of the game: the abort on the picked handle, and the committees that must stay fit -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_all sure_leaves)
open Graupel.Adaptive.After.Control (passes Keyed)
open Graupel.Luck.Tie (Only)
open Graupel.Reshare.Control (Matched sure_rings seat_old old_iff)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {α : Type} {g : (z : Query kem.CT) → z.Ans} {test : Test E} {κ : Keys}
attribute [local irreducible] rings Tamper.Short Verdict varied ends passes

/-- Once a party has noted a key, the record of handles is not empty. -/
def Filled (w : Books F) : Prop := ∀ i run pk, w.1.log.Noted i run (.key pk) → w.2.2 ≠ []
theorem sure_filled (p : Player F α) {w : Books F} (h : Filled w) : Sure g (p.serve (noting test κ) w) fun r => Filled r.2 := by
  induction p generalizing w with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b h
  | ask x k ih =>
    refine sure_bind.2 (sure_map.2 (Sure.mono (P := fun r => Filled (r.2, [], handles F (fun i => (w.1.state i).1.1) x r.1 ++ w.2.2)) ?_ fun r u => ih _ u))
    have keep {w' : Conf F} {f} (e : ∀ i run x o n, .step i run x o n ∈ w'.log.events → .step i run x o n ∈ w.1.log.events) :
        Filled (w', [], f ++ w.2.2) := fun i r pk ⟨_, _, _, m, n⟩ u => h i r pk ⟨_, _, _, e _ _ _ _ _ m, n⟩ (List.append_eq_nil_iff.1 u).2
    rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
    · exact keep fun _ _ _ _ _ => id
    · by_cases ok : Steps F w.1.log i run x
      swap; · erw [Model.answer.eq_2, if_neg ok]; exact keep fun _ _ _ _ _ => id
      refine (answer_step (Q := fun y => ∀ t, y.1 = .inr (.stored t) → ∃ l o d v z u, x = .inr (.inr (.lists l)) ∧
        (w.1.state i).1.1.runs run = .listed o d v z u) ok (sure_leaves (Proof.Text.leaves_serve
          (AfterKeygen.Control.stored_listed (knowing F _ (w.1.state i).1.1) run x) ..))).mono ?_
      rintro _ ⟨o, m, stored, rfl⟩ j r pk ⟨_, _, _, ev, note⟩ e
      rcases List.mem_cons.1 ev with same | ev
      swap; · exact h j r pk ⟨_, _, _, ev, note⟩ (List.append_eq_nil_iff.1 e).2
      cases same
      obtain ⟨t, rfl⟩ := Mirror.key_stored note
      obtain ⟨l, _, _, _, _, _, rfl, listed⟩ := stored t rfl
      simp [handles, listed] at e
    · rw [answer_fall]
      split_ifs
      exacts [keep fun _ _ _ _ _ => id, keep fun _ _ _ _ _ m => (List.mem_cons.1 m).resolve_left nofun]
    · erw [Model.answer.eq_4]
      split_ifs <;> exact keep fun _ _ _ _ _ => id
attribute [local irreducible] chance in
theorem always_of {S A p} (h : ∀ test new, chance F S test new A = p) : Always F S A p :=
  ⟨fun moment => by cases moment <;> exact h _ _, fun _ => h _ _⟩
theorem aborts : Aborts := fun _ L kem F S C c d _ l sized opened aligned path len few some ⟨y, picked, hit⟩ msg => by
  let p (y : Given L kem) : Player F (Bytes × Sig) := do let _ ← toured F d l y; forger F y msg
  have one (test new) : chance F S test new (around F S C c d p) = 0 := by
    refine Eq.trans (around_books test C c d p (fun pk a s => (fun valid => s.changed ∧ Short s.κ ∧ (∀ h ∈ s.handle, h ∉ s.formed) ∧
      Fit s.g.log ∧ valid ∧ new s.record s.g.log a.1) <$> (scheme F).verify s.g.log.pub pk a.1 a.2) False (fun _ => sure_rings opened)
      (fun _ _ _ _ n => sure_map.2 (sure_all _ fun _ u => n u.2.1)) fun g k κ a w m key short at' => ?_) (if_neg id)
    refine Sure.mono (Sure.and (sure_noting test (P := fun u => ∃ i run pk, u.2.log.Noted i run (.key pk))
      ((plays_toured at' sized m aligned short path len few).bind fun _ ⟨_, u⟩ => Sure.mono (plays_forger rfl ⟨_, key.opens⟩) fun _ ⟨_, e, _⟩ => e ▸ ?_)
      fun _ m => absurd m List.not_mem_nil) (sure_filled _ fun i run _ ⟨_, _, _, m, _⟩ => ?_)) ?_
    · have later : stop l ≠ 0 := by
        have all (c) (l : List (Leg L)) (h : Path C c l) : ∀ x ∈ l, c < x.new := by
          induction l generalizing c with
          | nil => nofun
          | cons x l ih => exact fun z m => (List.mem_cons.1 m).elim (· ▸ h.1.2.2) fun m => h.1.2.2.trans (ih _ h.2.2.2.2 z m)
        rw [stop, List.getLast?_eq_some_getLast some]
        exact (all 0 l path _ (List.getLast_mem some)).ne'
      obtain ⟨i, v, good⟩ : ∃ i : Party, i.val < L.n (stop l) ∧ (stop l, i) ∉ fallen C l := by
        by_contra! all
        exact (few _ (visits_stop l)).not_ge ((sized _).2.1.trans ((card_first (sized _).2.2).ge.trans
          (card_le_card fun j m => mem_filter.2 ⟨mem_univ _, all j (mem_filter.1 m).2⟩)))
      have held := u.holds i v good
      generalize e : (stop l, i) = s at held
      cases held with
      | dealt => exact (later (congrArg (·.1) e)).elim
      | moved _ _ _ _ _ _ noted => exact ⟨_, _, _, noted⟩
    · exact absurd rfl (List.countP_eq_zero.1 (Nat.le_zero.1 at'.stand.short) _ m)
    rintro _ ⟨⟨⟨_, _, _, noted⟩, formed⟩, filled⟩
    obtain ⟨z, n⟩ := List.exists_mem_of_ne_nil _ (filled _ _ _ noted)
    obtain ⟨_, _, e⟩ := formed z n
    exact sure_map.2 (sure_all _ fun _ => iff_false_intro fun u => u.2.2.1 y picked ((e.trans (hit ..)) ▸ n))
  exact always_of one
attribute [local irreducible] chance
theorem needs : Needs := fun E _ _ _ _ c d _ x _ sized opened aligned miss path few many =>
  always_lost (fun _ => sure_rings opened) miss fun _ _ _ _ _ m key short at' => by
    have fell : ∅ ∪ univ.sup x.falls = fallen ∅ [x] := by simp [fallen]
    refine Plays.bind (Plays.bind (plays_leg (A := fallen ∅ [x]) (at'.between sized m aligned) sized (opening_key E short :) path (by omega)
      fell.le few) (P' := fun r => ¬ Fit r.2.log) fun r ⟨u, _⟩ fit => (fit _ (u.covered _ (.inr rfl))).not_ge ?_) fun _ u =>
        Sure.mono (plays_forger rfl ⟨_, key.opens⟩) fun _ ⟨_, e, _⟩ => e ▸ u
    simpa only [u.stand.corrupt, fell] using many
theorem undealt : Undealt := fun E L kem F _ c d _ r P msg sized opened aligned miss path => by
  intro p
  have run {g k κ a w} (m : Matched k) (short : Short (d.moved κ)) (at' : Changed ∅ d k κ a w) : Plays g (p ((d.moved κ).table, k.1)) w fun u =>
      Inputs (fun x => ∀ t, x ≠ .inr (.inr (.tags t))) u.2 ∧ (∀ s, u.2.log.Corrupt s ↔ s.1 = r) ∧ (∀ s n q, ¬ u.2.log.Started s n (.sign q)) ∧
      (model F).Agreed u.2.log true (holding u.2.log 0) (committee r) ∧
      ∀ j ∈ P, ∃ run v caps t, .step (0, j) run (.inr (.inr (.greetings v caps))) (.inr (.tags t)) [] ∈ u.2.log.events := by
    refine Sure.and (plays_fed (Only.bind ?_ fun _ => fed_takes ..) at'.inputs) ?_
    · unfold begun
      iterate 2 refine Only.bind (fed_go fun _ => nofun) fun _ => ?_
      trivial
    have h := at'.between (A := ∅) sized m aligned
    have ready := h.holder.ready (F := under F g) (u := 0) (run := L.last + 4) sized (opening_key E short :) path.1 path.2.1 path.2.2.1 path.2.2.2.1
    refine Plays.bind (P := fun u => ∃ n cmd, Stand ((d.moved κ).table, k.1) ∅ ∅ n cmd u.2 u.1 ∧ (∀ i n q, ¬ cmd i n (.sign q)) ∧ ∀ j ∈ P, (∃ n, u.2.log.Started (0, j) n
      (asked (d.moved κ).table.pk ⟨0, F.hash (AfterKeygen.title d.handle (d.moved κ).table), P, r⟩)) ∧ ∃ run v caps t,
        .step (0, j) run (.inr (.inr (.greetings v caps))) (.inr (.tags t)) [] ∈ u.2.log.events) (plays_linking (l := ⟨P, r, fun _ => ∅⟩)
      (k := fun _ r => pure r.2) at'.stand (by omega) ready.1 ready.2 (fun _ _ => id) ?_) fun x ⟨_, _, st, free, all⟩ => ?_
    · intro _ _ _ _ s st _ _ e
      simp only [union_empty] at st e
      refine ⟨_, _, st, by rintro _ _ _ (v | ⟨-, -, v⟩); exacts [v, nomatch v], fun j v => ?_⟩
      obtain ⟨a, ⟨_, _, b⟩, -⟩ := e.began _ (.inl (old_iff.2 v)) (notMem_empty _)
      rw [seat_old] at a b
      exact ⟨⟨_, a⟩, _, _, _, _, b⟩
    refine Sure.mono (plays_takes _ st) fun u ⟨st, _, grow⟩ => ⟨fun s => (st.corrupt s).trans (by simp [Prod.ext_iff, eq_comm]),
      fun _ _ _ s => free _ _ _ (st.started _ _ _ s), ⟨.inr (P, F.hash (AfterKeygen.title d.handle (d.moved κ).table)), path.1.2.1.trans (card_le_card_of_injOn (Prod.mk 0) (fun i v => mem_coe.2 (mem_filter.2
        ⟨mem_filter.2 ⟨mem_univ _, rfl, path.1.1 i v⟩, .inl ⟨_, rfl, ?_⟩⟩)) fun _ _ _ _ e => congrArg (·.2) e)⟩,
      fun j v => let ⟨_, _, _, _, e⟩ := (all j v).2; ⟨_, _, _, _, grow.1 e⟩⟩
    obtain ⟨n, _, _, e⟩ := (all i v).1
    rw [holding, st.pub]
    exact ⟨n, _, _, grow.1 e⟩
  refine ⟨ends_sure ∅ c d _ (fun _ => sure_rings opened) _ fun _ _ _ _ _ m _ short at' => Sure.mono (run m short at') fun _ u _ _ =>
    ⟨u.2.2.2.1, u.2.2.2.2, fun _ => (u.2.1 _).2 rfl⟩, always_won (fun _ => sure_rings opened) miss fun _ _ _ _ _ m key short at' =>
      (run m short at').bind fun x u => Sure.mono (plays_forger rfl ⟨_, key.opens⟩) fun _ ⟨_, e, v⟩ => ?_⟩
  have fit : Fit x.2.log := fun c covered => (card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ v => path.1.2.2.ne ((covered.resolve_right
    fun ⟨_, _, _, _, _, _, _, _, _, _, m⟩ => u.1 _ _ _ _ _ m _ rfl).symm.trans ((u.2.1 _).1 v)))).trans_lt (sized c).1
  exact ⟨e ▸ fit, e ▸ fresh_of fit fun _ _ _ _ _ _ s => (u.2.2.1 _ _ _ s).elim, v⟩
end Graupel.Reshare.Moves.Control
