import Sylvanite.Proof.Math.Passwords.RaidLogCountD
/-! Within the budget of the raid, the record is not spent. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model Sylvanite.Comp
open Harden (Par corAfter CountedS)
variable [Channel]

namespace Count
variable {pre : Bytes → Bytes} {π : Par} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {hard : Stretch → Bytes → Bytes → Bytes}

theorem CoreL.bad {l bad bad' Off f a} (h : CoreL pre π l bad Off f a) (e : bad → bad') : CoreL pre π l bad' Off f a :=
  ⟨fun s => (h.why s).imp_left e, h.paid⟩

theorem Bad.grow {s s'} {v t : St₃} (h : Bad π s v.1) (a : Grows s s') (b : Gen pre v t) : Bad π s' t.1 :=
  h.imp (fun ⟨d, m, z⟩ => ⟨d, by rw [a.pw (by rw [Option.mem_def.1 m]; rfl)]; exact m, z⟩) (.imp a.lost
    fun ⟨e, m, x, y⟩ => ⟨e, a.exposed m, b.held.subset x, fun z => y (b.fresh _ x z)⟩)

/-- The invariant for a record `a` with the guesses of `u`. -/
def Ok (pre : Bytes → Bytes) (π : Par) (l Off : List Triple) (s : Site ℕ St' ℕ) (g : Uc.Fn) (u : Aux) (P : Prop) (a : Aux) : Prop :=
  J pre s (g, a, P) ∧ CoreL pre π l (Bad π s g) Off g a ∧ a.tried = u.tried

theorem J.aux {s g a a' P} (j : J pre s (g, a, P)) (h : ∀ u ∈ a'.used, u ∈ a.used ∨ ∃ r, Has g u.1 r ∧ (r, u.2) ∈ s.exposed) :
    J pre s (g, a', P) := ⟨j.1, j.2, j.3, j.4, fun u m => (h u m).elim (j.5 u) id, j.6, j.7, j.8, j.9⟩

theorem Ok.second {l Off s g u P a} (h : Ok pre π l Off s g u P a) (b) : Ok pre π l Off s g u P { a with second := b } :=
  ⟨h.1.aux fun _ => .inl, ⟨h.2.1.why, h.2.1.paid⟩, h.2.2⟩
theorem Ok.spend {l Off s g u P a} (h : Ok pre π l Off s g u P a) (b : Bad π s g) :
    Ok pre π l Off s g u P { a with spent := true } := ⟨h.1.aux fun _ => .inl, ⟨fun _ => .inl b, h.2.1.paid⟩, h.2.2⟩
theorem Ok.expose {l Off s g u P a} (h : Ok pre π l Off s g u P a) {kref tag} (e : (kref, tag) ∈ s.exposed)
    (hh : some kref ∈ g.held) : Ok pre π l Off s g u P (exposeAt π false g kref tag a) := by
  unfold exposeAt
  split
  · rename_i i o
    exact ⟨h.1.aux fun u m => (List.mem_cons.1 m).symm.imp id fun (x : u = (i, tag)) => (by
        subst x; exact ⟨kref, has_of_owner o, e⟩),
      ⟨(h.2.1.why.grow (b := a.use (i, tag)) (List.Subset.refl _) (List.Subset.refl _) (List.subset_cons_self ..) rfl).recount,
        h.2.1.paid⟩, h.2.2⟩
  · rename_i o
    exact h.spend (.inr (.inr ⟨_, e, hh, by simpa [Uc.Fn.owner] using o⟩))

theorem before_ok {l Off s g u P} (h : Ok pre π l Off s g u P u) (q) :
    Ok pre π l Off (ahead shape q s) g u P (before shape π false q s g u) := by
  have up : ∀ {ex lo}, s.exposed ⊆ ex → (s.lost → lo = true) → Ok pre π l Off { s with exposed := ex, lost := lo } g u P u :=
    fun a b => ⟨h.1.upd (a₅ := a), h.2.1.bad fun x => x.grow (pre := pre) (v := (g, u, P)) (t := (g, u, P))
      ⟨List.Subset.refl _, fun _ => rfl, a, b, le_rfl⟩ (.rfl' _), rfl⟩
  cases q
  case deliver j _ =>
    refine Ok.second ?_ _
    dsimp only
    split
    · rename_i e
      have ok := h.1.jobs _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
      exact h.expose (ok.named _ _ rfl) ok.held
    · exact h
  case reply j _ =>
    refine Ok.second ?_ _
    simp only [ahead]
    rcases e : s.jobs[j]?.join with _ | ⟨_, _, p, _ | ⟨_ | _, _⟩ | _⟩ <;> try exact h
    have ok := h.1.jobs _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
    have := up (lo := s.lost || s.bends shape p.record.kref) (List.Subset.refl _) fun e => by simp [e]
    simp only [true_and]
    split_ifs with c
    exacts [this.spend (.inr (.inl (by simp [c]))), this.expose (ok.named _ _ rfl) ok.held]
  case steal i =>
    refine Ok.second ?_ _
    simp only [ahead]
    cases e : s.made[i]? with
    | none => exact h
    | some m =>
      have := up (ex := (m.kref, m.tag) :: s.exposed) (lo := s.lost || m.rogue) (List.subset_cons_self ..) fun e => by simp [e]
      simp only [Option.elim]
      split_ifs with c
      exacts [this.spend (.inr (.inl (by simp [c]))), this.expose (.head _) (h.1.made m (List.mem_of_getElem? e))]
  all_goals exact h.second _

theorem ahead_same (q s) : (ahead shape q s).corrupt = s.corrupt ∧ (ahead shape q s).tried = s.tried := by
  cases q <;> simp only [ahead, and_self]
  · split <;> exact ⟨rfl, rfl⟩
  · rename_i i; cases s.made[i]? <;> exact ⟨rfl, rfl⟩

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {Leak α : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {b : Bool} {I : X.σ → List ℕ → Prop}

theorem after_inv {q old new} {s : TS ef ob blank X} (h : Inv pre π { new with tried := old.tried } (view π I s.2))
    (le : old.tried ≤ new.tried) : Inv pre π new (view π I (after ef ob blank X π false q old new s).2) := by
  obtain ⟨j, tr, Off, co, bd⟩ := h
  have a : Inv pre π new (view π I s.2) := ⟨j.upd, tr.trans le, Off, co, bd⟩
  have c : ∀ x, old.tried < new.tried → Inv pre π new (view π I (s.2.1, s.2.2.1, guessAt π false s.2.2.1 x s.2.2.2)) :=
    fun x lt => ⟨J.aux a.1 fun _ => .inl, Nat.succ_le_of_lt (tr.trans_lt lt), Off, ⟨co.1,
      (co.2.why.grow (b := { s.2.2.2 with tried := x :: s.2.2.2.tried }) (List.Subset.refl _) (List.Subset.refl _)
        (List.Subset.refl _) rfl (List.subset_cons_self ..)).recount, co.2.paid⟩, bd⟩
  unfold after
  split
  iterate 2
    split
    · split_ifs with lt; exacts [c _ lt, a]
    · exact a
  exact a

theorem tstep_inv (hI : Knows π X I) (h1 : S.nOut = 1) (x) (s : GS ef ob blank X)
    (h : Inv S.reqId π s.1 (view π I s.2.2)) :
    S0 (fun o => Inv S.reqId π o.2.1 (view π I o.2.2.2)) (tstep ef ob blank hard S X ver shape rates π false b x s) := by
  obtain ⟨s, l, t, g, u⟩ := s
  obtain ⟨j, tr, Off, co, bd⟩ := h
  rcases x with x | x | x
  · refine (sim_core hI (.inl x) t (c := g.corrupt) rfl co.1 co.2).map
      (fun ⟨_, t', g', u'⟩ ⟨i, e, new, ln, cn, c'⟩ => ?_) le_rfl
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := e
    dsimp only [view] at *
    have hs : ∀ {i r}, Has g' i r ↔ Has g i r := by simp [Has, e₁]
    refine ⟨⟨fun k m => hs.2 (j.1 k m), fun k m => e₂ ▸ j.2 k m, fun a m => by simp only [hs]; exact j.3 a (e₄ ▸ m),
      fun a m => by simpa [Uc.Fn.started, e₃] using j.4 a m, fun a m => by simp only [hs]; exact j.5 a (e₆ ▸ m),
      fun a m => ?_, j.7, fun a m => let y := j.8 a m; ⟨e₂ ▸ y.1, y.2, y.3⟩, fun a m => e₂ ▸ j.9 a m⟩, e₇ ▸ tr,
      new ++ Off, ⟨okI e₅ i, e₄ ▸ (c'.bad fun b => by simpa only [Bad, e₁, e₂] using b)⟩, fun o P m hm => ?_⟩
    · obtain ⟨c, mc, hc⟩ := j.6 a (e₅ ▸ m)
      exact ⟨_, List.mem_map_of_mem mc, hs.2 hc⟩
    · have ln := ln o
      simp only [Sum.elim_inl] at ln
      have hm' : ∀ c ∈ s.corrupt, ∀ i, P i → Has g i c.1 → c.2 + Sum.elim M.cost (fun _ => 1) x ≤ m :=
        fun c mc i a d => hm _ (List.mem_map_of_mem mc) i a (hs.2 d)
      rw [List.countP_append]
      by_cases z : ∃ p ∈ new, P p.1
      · obtain ⟨p, mp, hp⟩ := z
        obtain ⟨c, mc, hc⟩ := j.6 _ (cn p mp)
        have a₁ := hm' c mc _ hp hc
        have a₂ := bd o P (m - Sum.elim M.cost (fun _ => 1) x) fun c mc i a d => by have := hm' c mc i a d; omega
        have a₃ := List.countP_le_length (p := fun p : Triple => P p.1) (l := new)
        omega
      · rw [List.countP_eq_zero.2 fun p mp hp => z ⟨p, mp, hp⟩, zero_add]
        exact bd o P m fun c mc i a d => by have := hm' c mc i a d; omega
  · have bo := before_ok (shape := shape) (P := π.offline → I t g.corrupt) ⟨j, co.2, rfl⟩ x
    have p := (step_j (π := π) (shape := shape) (rates := rates) b x bo.1).and
      (Along.inv (Core S.reqId π (Bad π (ahead shape x s) g) Off) (fun _ _ _ _ e => e.core _ _) _ ⟨co.1, bo.2.1⟩)
    refine (Along.sp (fun s : TS ef ob blank X => view π I s.2) (tcall_step hI h1)
      (t := (l, t, g, before shape π false x s g u)) p).bind ?_
    rintro ⟨⟨r, s'⟩, z⟩ ⟨⟨⟨j₁, gn⟩, gr⟩, c'⟩
    have sm := ahead_same (shape := shape) x s
    have i₁ := after_inv (pre := S.reqId) (I := I) (q := x) (old := s) (new := s') (s := z)
      ⟨j₁.upd, (congrArg List.length (gn.tried.trans bo.2.2)).trans_le tr, Off, ⟨c'.1, c'.2.bad fun e => (e.grow gr gn :)⟩,
        fun o P m hm => bd o P m fun c mc i a d => hm c (gr.corrupt (sm.1 ▸ mc)) i a (gn.has d)⟩ (sm.2 ▸ gr.tried)
    dsimp only
    generalize after ef ob blank X π false x s s' z = z' at i₁
    refine SP.map (m := 0) (P := fun z => Inv S.reqId π z.1 (view π I z.2.2)) ?_ (fun _ e => e) le_rfl
    unfold drawn
    split
    · rename_i d _ hd
      obtain ⟨j₂, tr', Off', c₂, bd'⟩ := i₁
      refine (any0 _).map (fun _ _ => ⟨J.aux j₂ fun _ => .inl, tr', Off', ⟨c₂.1, fun e => ?_, c₂.2.paid⟩, bd'⟩) le_rfl
      simp only [view, Bool.or_eq_true, decide_eq_true_eq] at e
      exact e.elim c₂.2.why fun e => .inl (.inl ⟨d, hd, e⟩)
    · exact i₁
  · exact ⟨j, tr, Off, co, bd⟩
end Count
open Raid.Count

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par} {A : Adv M Leak Op Op.Ans α} {b : Bool}

/-- On every path, whatever the oracle and the cells answer. -/
theorem not_spent_all (h1 : S.nOut = 1) (ho : π.offline → CountedS ef ob blank X) :
    S0 (fun o => o.2.1.Within π → ¬ o.2.aux.spent) (top ef ob blank hard S X ver shape rates π false b A) := by
  obtain ⟨I, i₀, hI⟩ : ∃ I, (π.offline → I X.init []) ∧ Knows π X I := by
    cases e : π.offline
    · exact ⟨fun _ _ => True, by simp, fun x => by rw [e] at x; cases x⟩
    · obtain ⟨I, a, c⟩ := (ho e).2; exact ⟨I, fun _ => a, fun _ => c⟩
  refine (SP.sim (fit := fun _ _ => True) (fun s : GS ef ob blank X => Count.Inv S.reqId π s.1 (view π I s.2.2))
    (fun x s h => (tstep_inv hI h1 x s h).mono fun _ e => ⟨trivial, e⟩) (.of_cost (Cost.zero A)) ?_).mono
    fun _ e => e.2.fine
  exact ⟨⟨by simp, by simp, by simp [view], by simp, by simp [view], by simp [view], by simp, by simp, by simp⟩,
    le_rfl, [], ⟨i₀, fun e => Bool.noConfusion e, [], Uc.Fn.Paid.init, by simp [view]⟩, fun _ _ _ _ => Nat.zero_le _⟩

/-- Within the budget the record is not spent. -/
theorem not_spent (h1 : S.nOut = 1) (ho : π.offline → CountedS ef ob blank X) :
    ∀ o ∈ (runReal ef ob blank hard (top ef ob blank hard S X ver shape rates π false b A)).support,
      o.2.1.Within π → ¬ o.2.aux.spent := fun o m w sp => by
  have : Pr (runReal ef ob blank hard (top ef ob blank hard S X ver shape rates π false b A))
      (fun o => o.2.1.Within π ∧ o.2.aux.spent) = 0 := by
    refine le_antisymm (transfer₀ fun ω => (pr_eq_zero fun o m e => ?_).le) zero_le
    simp only [Effect.ev, via, run_subst, PMF.mem_support_map_iff] at m
    obtain ⟨o, m, rfl⟩ := m
    exact (not_spent_all h1 ho).run_fit _ (fun _ _ _ _ => trivial) _ o m e.1 e.2
  rw [Pr, PMF.toOuterMeasure_apply_eq_zero_iff] at this
  exact Set.disjoint_left.1 this m ⟨w, sp⟩

end Sylvanite.Pw.Raid
