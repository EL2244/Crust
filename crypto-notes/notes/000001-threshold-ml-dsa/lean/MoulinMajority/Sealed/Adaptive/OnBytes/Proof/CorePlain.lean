import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreGive
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ}

namespace Both
theorem Inv.admits_iff (h : w.Inv m) (t : Task G) : Admits i w.shares t ↔ Admits i (mine w.S.recs i) t := by
  have : (share w.shares t i).isSome = (share (mine w.S.recs i) t i).isSome := by
    rw [shares, h.static.kept]
    cases t with
    | keygen => rfl
    | batch S key K | reshare S key K =>
      simp only [share, State.share]; split_ifs
      swap; · rfl
      simp only [mine, List.map_map, List.find?_map, Option.isSome_map]
      congr 2; funext y; simp only [comp]; split_ifs <;> rfl
  simp only [Admits, this]
/-- A live process that waits for a reply of its batch holds the true state. -/
theorem ProcOk.waiting {a a'} (ok : w.ProcOk i a a') (lv : a.live) (wt : a.waits) : ∃ H, w.At i a.t (a.sown i) a.th H ∧ w.Passed i a.t (a.sown i) a.th H ∧
    w.Known a.t (a.sown i) ∧ a.past = H.map (·.1) ∧ w.Aged i a.rid a.age ∧ a.memory = (w.A a.t (a.sown i) H).2 ∧ w.Sent a.t (a.sown i) H ∧
    a.age = H.length + 1 ∧ a.depth = H.length + 1 ∧ (H = [] → w.Spoke a.th i (w.msg a.t (a.sown i) H)) ∧ (H ≠ [] → w.B.Gave .view a.th i) ∧
    i ∈ taggers a.t (H.length + 1) ∧ (i ∉ a.t.signers → ¬ commits a.memory) := by
  rcases ok.2.2.2 (.inl lv) with e | ⟨H, p₁, p₂, p₃, p₄, p₅, ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇⟩ | ⟨-, rd, -, b, spent, q₁, q₂, -⟩⟩
  · rw [e] at wt; cases wt
  · refine ⟨H, p₁, p₂, p₃, p₄, p₅, q₁, q₂, q₃, ?_, q₄, q₅, q₆, q₇ lv⟩
    have := (Core.Sent.stage (x := a.sown i) ok.2.1 q₂).2.2.2.2.1
    rw [Proc.depth, q₁, if_pos this, p₄, List.length_map]
  · rcases H with _ | ⟨e, H⟩
    · exact ((Core.Sent.stage (x := a.sown i) ok.2.1 (sent_nil ok.2.1)).2.2.2.1 rd).elim
    obtain ⟨-, -, -, -, -, c, _, _, _, _, u, -, u', -⟩ := ready_stage (x := a.sown i) ok.2.1 (p₂ e H rfl).2.2.1 rd
    cases u.symm.trans q₁
    simp [Proc.waits, q₂, spend, u'] at wt
/-- The books take the new desk of i and say the word of the shadow. -/
theorem acts_desk {x y d} (r : rights w.g (((w.mendedDesk i).step i D w.shares x).via (w.B.mock i)) (w.z, w.u) = .pure ((y, d), w.z, w.u))
    (n : ∀ p z, x ≠ .inr (.give p z)) : acts w.g (giving i x) w.B (w.z, w.u) = .pure ((y, { w.B with desk := update w.B.desk i d, vault.sources := drew i x y.1 ++ w.B.vault.sources }), w.z, w.u) := by
  unfold giving
  refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ r)).trans ((acts_then _ (acts_set ..)).trans ?_))
  rcases x with _ | _ | _ | _ | _
  exacts [acts_pure .., acts_pure .., acts_pure .., (n _ _ rfl).elim, acts_pure ..]
/-- Both sides note the same draws. -/
theorem Inv.noted (h : w.Inv m) (l : List (Party G × Source)) :
    Inv { w with s := { w.s with vault.sources := l ++ w.s.vault.sources }, B := { w.B with vault.sources := l ++ w.B.vault.sources } } m := by
  obtain ⟨st, sl, rc, tg, ph, rn, pr⟩ := h
  exact ⟨{ st with vault := congrArg (fun k : Vault G => { k with sources := l ++ k.sources }) st.vault }, { sl with }, { rc with }, { tg with }, { ph with }, { rn with }, pr⟩
/-- Both desks of i change alike. -/
theorem Inv.desks (h : w.Inv m) (A : Apart w.s.seen) {x y} {d d' : Desk G V} (arm : d'.armed = d.armed ∧ ∀ r ∈ d.armed, r ∈ (w.S.desk i).armed ∨ x = .inl (.sign r))
    (old : ∀ q, ∃ q', d.procs q = (w.S.desk i).procs q' ∧ d'.procs q = (w.mendedDesk i).procs q') :
    (w.ext [] (.step i run x y []) (update w.S.desk i d) (update w.B.desk i d')).Inv m := by
  refine h.ext (new := []) A nofun (fun j => ?_) (fun j hj q => ?_) fun j q a u => ?_
  · by_cases c : j = i
    · subst c; simp only [update_self]
      exact ⟨arm.1, fun r u => (arm.2 r u).elim (fun u => ((h.static.armed j).2 r u).ext) fun e => ⟨run, y, [], e ▸ .head _⟩⟩
    · simp only [update_of_ne c]; exact ⟨(h.static.armed j).1, fun r u => ((h.static.armed j).2 r u).ext⟩
  · by_cases c : j = i
    swap; · simp only [update_of_ne c]; exact h.procs j hj q
    subst c; simp only [update_self]
    obtain ⟨q', e, e'⟩ := old q
    rw [e, e']
    exact (h.procs j hj q').imp (fun u => by simp [u.1, u.2]) fun ⟨a, a', p₁, p₂, p₃⟩ => ⟨a, _, p₁, by simp only [p₂]; rfl, p₃.mended _⟩
  · by_cases c : j = i
    swap; · exact ⟨q, by simpa only [update_of_ne c] using u⟩
    subst c; rw [update_self] at u
    obtain ⟨q', e, -⟩ := old q
    exact ⟨q', e ▸ u⟩
end Both
open Both

/-- Commands, starts, copies and handed tags. -/
theorem step_command (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (c) : w.Steps i run (.inl c) m := by
  intro A _
  have h' := h.mono (Nat.le_succ m)
  cases c with
  | sign r =>
    exact ⟨_, _, _, w.fedX, w.opened, acts_desk (d := { w.mendedDesk i with armed := r :: (w.mendedDesk i).armed }) (rights_pure ..) nofun,
      h'.desks (d := { w.S.desk i with armed := r :: (w.S.desk i).armed }) A ⟨congrArg (r :: ·) (h.static.armed i).1, fun r' u => (List.mem_cons.1 u).symm.imp_right fun e => by rw [e]⟩
        fun q => ⟨q, rfl, rfl⟩⟩
  | _ => exact ⟨_, _, _, w.fedX, w.opened, acts_desk (d := w.mendedDesk i) (rights_pure ..) nofun,
      h'.desks (d := w.S.desk i) A ⟨(h.static.armed i).1, fun _ => .inl⟩ fun q => ⟨q, rfl, rfl⟩⟩
theorem procs_none (h : w.Inv m) (hi : i ∉ G.corrupt) : (w.mendedDesk i).procs p = none ↔ (w.S.desk i).procs p = none := by
  rcases h.procs i hi p with ⟨u, v⟩ | ⟨_, _, u, v, -⟩ <;> simp [u, v]
theorem step_start (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (t s pt) : w.Steps i run (.inr (.start p t s pt)) m := by
  have h' := h.mono (Nat.le_succ m)
  have pub : w.shares.map (·.2.1) = (mine w.S.recs i).map (·.2.1) := by
    simp only [Both.shares, h.static.kept, mine, List.map_map]
    exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs <;> rfl
  by_cases c : (w.S.desk i).procs p = none ∧ Admits i (mine w.S.recs i) t ∧ D.wire.task ((mine w.S.recs i).map (·.2.1)) pt = some t
  · let a : Proc G := { t := t, source := s, nonce := w.g (.inl (.nonce i s)), parts := pt }
    have l : w.left i (.inr (.start p t s pt)) = (((.nonce a.nonce, none), Both.placed (w.S.desk i) p a),
        { w.s with seen := [(.inr (i, s), a.nonce)] ++ w.s.seen, vault.sources := [(i, s)] ++ w.s.vault.sources }) := by
      simp only [left, Desk.step, if_pos c, lefts, runs_map]; rfl
    intro A _
    simp only [seats, l] at A ⊢
    refine ⟨_, _, _, w.fedX, w.opened, acts_desk (d := Both.placed (w.mendedDesk i) p a) ?_ nofun, ?_⟩
    · simp only [Desk.step, if_pos (And.intro ((procs_none h hi).2 c.1) (And.intro ((h.admits_iff t).2 c.2.1) (pub ▸ c.2.2)))]
      exact rights_then (fun u => pure _) (rights_cell ..)
    · have := (h'.grow (i := i) (p := p) (run := run) (x := .inr (.start p t s pt)) (y := (.nonce a.nonce, none))
        (fun _ u => by cases List.mem_singleton.1 u; rfl) A).seat (p := p) hi (a := a) (a' := a)
        ⟨⟨rfl, .inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩, c.2.1, .head _, fun _ => .inl rfl⟩ fun _ _ _ _ _ _ _ _ _ _ _ _ u => (u rfl).elim
      rw [seated_grown] at this
      exact this.noted [(i, s)]
  · have l : w.left i (.inr (.start p t s pt)) = (((.nothing, none), w.S.desk i), w.s) := by simp only [left, Desk.step, if_neg c]; rfl
    intro A _
    simp only [seats, l] at A ⊢
    refine ⟨_, _, _, w.fedX, w.opened, acts_desk (d := w.mendedDesk i) ?_ nofun, h'.desks A ⟨(h.static.armed i).1, fun _ => .inl⟩ fun q => ⟨q, rfl, rfl⟩⟩
    simp only [Desk.step, if_neg fun u : _ ∧ _ ∧ _ => c ⟨(procs_none h hi).1 u.1, (h.admits_iff t).1 u.2.1, pub ▸ u.2.2⟩]
    exact rights_pure ..
theorem step_copy (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (p') : w.Steps i run (.inr (.copy p p')) m := by
  intro A _
  refine ⟨_, _, _, w.fedX, w.opened, acts_desk (rights_pure ..) nofun, (h.mono (Nat.le_succ m)).desks
    (d := if (w.S.desk i).procs p' = none then { w.S.desk i with procs := update (w.S.desk i).procs p' ((w.S.desk i).procs p) } else w.S.desk i) A ?_ fun q => ?_⟩
  all_goals simp only [procs_none h hi]; split_ifs
  · exact ⟨(h.static.armed i).1, fun _ => .inl⟩
  · exact ⟨(h.static.armed i).1, fun _ => .inl⟩
  · by_cases c : q = p'
    · subst c; exact ⟨p, by simp, by simp⟩
    · exact ⟨q, by simp [c], by simp [c]⟩
  · exact ⟨q, rfl, rfl⟩
theorem step_handed (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (marks) : w.Steps i run (.inr (.give p (.handed marks))) m := by
  by_cases go : ∃ a, (w.S.desk i).procs p = some a ∧ a.live ∧ a.waits ∧ 2 ≤ a.depth
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl hr ok => ?_
    obtain ⟨e, -⟩ := ok.1.mended (i := i) w.B
    obtain ⟨e₁, e₂, -⟩ := (ok.1.mended (i := i) w.B).public
    have lv : (w.B.mended i a').live = a.live := by rw [e]
    refine ⟨[], ?_, nofun, fun _ => ?_⟩ <;> simp only [Proc.take, lv, e₁, e₂] <;> split_ifs with u v
    all_goals first | rfl | exact rights_pure .. | exact (go ⟨a, hl, by simpa using u, v⟩).elim
  obtain ⟨a, hl, lv, wt, dp⟩ := go
  obtain ⟨u, -⟩ | ⟨_, a', u, hr, ok⟩ := h.procs i hi p
  · cases hl.symm.trans u
  cases hl.symm.trans u
  have sh := ok.1.mended (i := i) w.B
  obtain ⟨e₁, e₂, -⟩ := sh.public
  obtain ⟨μ, e⟩ : ∃ μ, w.B.mended i a' = { a with memory := μ } := ⟨_, sh.1⟩
  let l := others (taggers a.t a.depth) i
  let f (j : Party G) : Bool := (does w.g true true i (.expects a.th j (marks j)) w.s).1
  let wd : Word G := ((l.zip (l.map f)).find? (!·.2)).elim .nothing (.complaint ·.1)
  refine steps_some (wd := wd) (b := { a with live := false }) (s' := w.s) h hl hr ?_ fun A _ => ⟨wd, { w.B.mended i a' with live := false },
    w.booked i p (aged (w.B.mended i a') { w.B.mended i a' with live := false }), w.z, w.u, w.fedX, w.opened, ?_, ?_, ?_, ?_⟩
  · simp only [Proc.take, lv, wt, dp, not_true, if_false, and_self, if_true, Proc.handed, lefts, runs_bind]
    rw [runs_mapM (v := f) _ fun j _ => (runs_want w.g true true i w.s (.expects a.th j (marks j))).trans (Prod.ext rfl (by rw [does_expects]))]; rfl
  · obtain ⟨H, at', -, -, -, -, -, -, -, dH, -, gave, -⟩ := ok.waiting lv wt
    obtain ⟨-, -, -, -, -, fm⟩ := h.gave_at A at' hi (gave fun c => by rw [dH, c] at dp; cases dp with | step u => cases u)
    have lv' : (w.B.mended i a').live = true := by rw [e]; exact lv
    simp only [Proc.take, lv', e₁, e₂, wt, dp, not_true, if_false, and_self, if_true, Proc.handed, Common.via_bind]
    have r : rights w.g ((l.mapM fun j => want (.expects a.th j (marks j))).via (w.B.mock i)) (w.z, w.u) = .pure (l.map f, w.z, w.u) := by
      rw [show (l.mapM fun j => want (.expects a.th j (marks j))).via (w.B.mock i) = l.mapM fun j => w.B.mock i (.expects a.th j (marks j)) by
        generalize l = o; induction o with
        | nil => rfl
        | cons j o ih =>
          simp only [List.mapM_cons, Common.via_bind, ih]
          exact congrArg₂ (· >>= ·) (bind_pure (w.B.mock i (.expects a.th j (marks j)))) rfl]
      refine rights_mapM _ fun j mj => ?_
      have mj' : j ∈ (taggers a.t a.depth).erase i := (mem_sort _).1 mj
      have mk : w.s.markAt w.g .view j i a.th = mark w.g w.K .view j i a.th := rfl
      simp only [f, does_expects, Books.mock, mk, fm, ← dH, h.seals.gave]
      split_ifs with c
      · refine (rights_map _ (h.mark ..)).trans (congrArg (fun b => PMF.pure (b, _)) (decide_eq_decide.2 ?_))
        have := c.imp_left (not_not_intro); simp only [Option.mem_def, Option.some.injEq, exists_eq_left', mj']; tauto
      · refine (rights_pure ..).trans (congrArg (fun b => PMF.pure (b, _)) (decide_eq_false fun u => u.1 (.inr ⟨trivial, by tauto⟩)).symm)
    rw [e]; exact rights_then _ r
  · have : ({ w.B.mended i a' with live := false } : Proc G).depth = ({ a with live := false } : Proc G).depth := e₁
    simp only [stamp, this]; rw [e]
  · cases wd <;> exact acts_pure ..
  · have dd : ({ w.B.mended i a' with live := false } : Proc G).depth = ({ a with live := false } : Proc G).depth := e₁
    have := ((h.mono (Nat.le_succ m)).grow (i := i) (p := p) (run := run) (new := []) (x := .inr (.give p (.handed marks)))
      (y := (wd, stamp a { a with live := false })) nofun A).seat (p := p) hi (a := aged a { a with live := false })
      (a' := aged (w.B.mended i a') { w.B.mended i a' with live := false })
      ⟨⟨by simp only [aged, dd]; rw [e], sh.2⟩, ok.2.1, ok.2.2.1, fun u => by
        obtain ⟨_, -, -, -, -, -, -, -, -, -, -, -, -, nc⟩ := ok.waiting lv wt
        exact (u.elim nofun fun u => nc u.1 u.2).elim⟩ fun _ _ _ _ _ _ _ _ _ _ _ u => by cases u
    rwa [seated_grown] at this
theorem step_pass (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) : w.Steps i run (.inr (.give p .pass)) m :=
  Both.steps_none h (Nat.le_succ m) hi fun a a' _ _ _ => ⟨[], by unfold Proc.take; split_ifs <;> rfl, nofun, fun _ => by
    unfold Proc.take; split_ifs <;> exact rights_pure ..⟩
theorem step_drop (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) : w.Steps i run (.inr (.give p .drop)) m := by
  by_cases go : ∃ a, (w.S.desk i).procs p = some a ∧ a.live ∧ (a.depth = 0 ∨ a.waits)
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl hr ok => ?_
    obtain ⟨e, -⟩ := ok.1.mended (i := i) w.B
    obtain ⟨e₁, e₂, -⟩ := (ok.1.mended (i := i) w.B).public
    have lv : (w.B.mended i a').live = a.live := by rw [e]
    refine ⟨[], ?_, nofun, fun _ => ?_⟩ <;> simp only [Proc.take, lv, e₁, e₂] <;> split_ifs with u v
    all_goals first | rfl | exact rights_pure .. | exact (go ⟨a, hl, by simpa using u, v⟩).elim
  obtain ⟨a, hl, lv, wt⟩ := go
  obtain ⟨u, -⟩ | ⟨_, a', u, hr, ok⟩ := h.procs i hi p
  · cases hl.symm.trans u
  cases hl.symm.trans u
  have sh := ok.1.mended (i := i) w.B
  obtain ⟨e₁, e₂, -⟩ := sh.public
  obtain ⟨μ, e⟩ : ∃ μ, w.B.mended i a' = { a with memory := μ } := ⟨_, sh.1⟩
  have dd : ({ w.B.mended i a' with live := false } : Proc G).depth = ({ a with live := false } : Proc G).depth := e₁
  refine steps_some (wd := .nothing) (b := { a with live := false }) (s' := w.s) h hl hr ?_ fun A _ => ⟨.nothing, { w.B.mended i a' with live := false },
    w.booked i p (aged (w.B.mended i a') { w.B.mended i a' with live := false }), w.z, w.u, w.fedX, w.opened, ?_, ?_, acts_pure .., ?_⟩
  · simp only [Proc.take, lv, wt, not_true, if_false, if_true]; rfl
  · have lv' : (w.B.mended i a').live = true := by rw [e]; exact lv
    simp only [Proc.take, lv', e₁, e₂, wt, not_true, if_false, if_true]; exact rights_pure ..
  · simp only [stamp, dd]; rw [e]
  · have := ((h.mono (Nat.le_succ m)).grow (i := i) (p := p) (run := run) (new := []) (x := .inr (.give p .drop))
      (y := (.nothing, stamp a { a with live := false })) nofun A).seat (p := p) hi (a := aged a { a with live := false })
      (a' := aged (w.B.mended i a') { w.B.mended i a' with live := false })
      ⟨⟨by simp only [aged, dd]; rw [e], sh.2⟩, ok.2.1, ok.2.2.1, fun u => by
        refine False.elim (u.elim nofun fun u => ?_)
        rcases wt with d0 | wt
        · have c : commits a.memory := u.2
          have : a.memory.batch = none := by
            by_contra n; rw [Proc.depth, if_pos (Option.isSome_iff_ne_none.2 n)] at d0; cases d0
          simp [commits, this] at c
        · obtain ⟨_, -, -, -, -, -, -, -, -, -, -, -, -, nc⟩ := ok.waiting lv wt
          exact nc u.1 u.2⟩ fun _ _ _ _ _ _ _ _ _ _ _ u => by cases u
    rwa [seated_grown] at this
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
