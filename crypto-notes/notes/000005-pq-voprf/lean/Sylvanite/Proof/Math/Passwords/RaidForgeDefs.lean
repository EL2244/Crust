import Sylvanite.Proof.Math.Passwords.RaidDefs
/-! The raid on cells, with the check of an envelope's tag as a test of its cell. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model
open Sylvanite.Comp hiding pure
open Harden (Par Nm U₂ Z Waiting Opened Bounded)
variable [Channel]
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par} {b : Bool}

abbrev PC := ((ℕ × Nm) × Z) ⊕ ℕ
abbrev RC : PC → Type := SumR (fun q : (ℕ × Nm) × Z => (fun _ : Z => Block) q.2) fun _ => Block
variable (ef blank) in
abbrev TA := (ef.model blank).Adv (Test RC ⊕ PC) (SumR (fun _ => Bool) RC)

noncomputable def up : ∀ q : EnvQ, TA ef blank (EnvR q)
  | .inl q => Model.call (RG := SumR (fun _ : Test RC => Bool) RC) (.inr (.inl q.2))
  | .inr k => Model.call (RG := SumR (fun _ : Test RC => Bool) RC) (.inr (.inr k))

noncomputable abbrev down {β} (c : MA ef blank β) : (ef.model blank).Adv PC RC β :=
  via (bySnd (RZ := fun _ : Z => Block) (RP := fun _ : ℕ => Block)) c

theorem real_up {β} (c : MA ef blank β) : via testReal (via up c) = down c := by
  simp only [down, via, subst_subst]
  congr 1; funext q
  rcases q with q | q | q <;> rfl

section
variable {K SK : Type}
def preS (given : Bool) (p : Waiting St') (resp : Bytes) : Party K St' SK Nm := do
  discard (agree p.states resp)
  check .denied given
  let nm ← nameOf p.record p.tag
  check .denied (p.record.envelope.length = num(64 + digestBytes))
  pure nm
def restS (p : Waiting St') (stale : Bool) (nm : Nm) : Party K St' SK Opened := do
  pure (opens p stale (xor ((p.record.envelope.drop 32).take 32) (← cell nm (false, [p.record.envelope.take 32, le64 0]))))
def fieldsOf (p : Waiting St') : List Bytes := [p.record.envelope.take 64, str "harden", p.account]

theorem namedS_eq (g p stale resp) : (namedS g p stale resp : Party K St' SK _) = preS g p resp >>= fun nm =>
    cell nm (true, fieldsOf p) >>= fun t => check .denied (t.take num(digestBytes) = p.record.envelope.drop 64) >>= fun _ =>
      restS p stale nm := by
  simp only [namedS, preS, restS, fieldsOf, bind_assoc, pure_bind]

def postS (s : Site K St' SK) (j : Job St') (record : Option Bytes) (rogue : Bool) (r : Except Err Opened) :
    Except Err Unit × Site K St' SK :=
  (r.map fun _ => (), { s with
    opened := s.opened ++ r.toOption.toList
    lost := s.lost || (rogue && record.isSome)
    forged := s.forged || (r.isOk && !record.any fun x => (j.tenant, j.p.account, x) ∈ s.stolen) })
end

variable (hard S ver π)
noncomputable def hrun {β} (c : Hon ℕ St' ℕ β) (t : TS ef ob blank X) : TA ef blank (β × TS ef ob blank X) :=
  via up (c.sim (tcall ef ob blank hard S X ver π true) t)

noncomputable def tagTest (nm : Nm) (fs : List Bytes) (e : Bytes) (t : TS ef ob blank X) : TA ef blank (Option Bool) :=
  match t.2.2.1.owner nm.1 with
  | some i => if t.2.2.2.spent ∨ (i, nm.2.1) ∉ t.2.2.2.used then pure none else
    some <$> Model.call (RG := SumR (fun _ : Test RC => Bool) RC)
      (.inl ⟨.inl ((i, nm), true, fs), fun b => decide (first num(digestBytes) b = e)⟩)
  | none => pure none

noncomputable def finT (s : Site ℕ St' ℕ) (j : Job St') (resp : Bytes) (rogue : Bool) (t : TS ef ob blank X) :
    TA ef blank ((Except Err Unit × Site ℕ St' ℕ) × TS ef ob blank X) :=
  match j.kind with
  | .named record stale => hrun hard S ver π (preS record.isSome j.p resp).run t >>= fun o =>
    match o.1 with
    | .error e => pure (postS s j record rogue (.error e), o.2)
    | .ok nm => tagTest nm (fieldsOf j.p) (j.p.record.envelope.drop 64) o.2 >>= fun r =>
      match r with
      | none => pure (postS s j record rogue (.error .malformed), o.2)
      | some false => pure (postS s j record rogue (.error .denied), o.2)
      | some true => (fun o => (postS s j record rogue o.1, o.2)) <$> hrun hard S ver π (restS j.p stale nm).run o.2
  | _ => hrun hard S ver π (finishS s j resp rogue) t

variable (shape rates b)
noncomputable def stepT : ∀ q : Op, Site ℕ St' ℕ → TS ef ob blank X →
    TA ef blank ((q.Ans × Site ℕ St' ℕ) × TS ef ob blank X)
  | .deliver j n, s, t => s.jobs[j]?.join.elim (pure ((.error .malformed, s), t)) fun job =>
    hrun hard S ver π (s.send shape rates job.tenant job.msg n) t >>= fun o =>
      match o.1.1 with
      | .error e => pure ((.error e, o.1.2), o.2)
      | .ok resp => (fun u => ((Except.ok (resp, u.1.1), u.1.2), u.2)) <$> finT hard S ver π (o.1.2.close j) job resp false o.2
  | .reply j resp, s, t => s.jobs[j]?.join.elim (pure ((.error .malformed, s), t)) fun job =>
    if s.holds job.p.record.kref ∨ (shape job.p.record.kref).any Channel.lets then
      finT hard S ver π (s.close j) job resp (s.bends shape job.p.record.kref) t
    else pure ((.error .malformed, s), t)
  | q, s, t => hrun hard S ver π (stepS shape rates b q s) t

noncomputable def tstepT : ∀ q : (M.E ⊕ Bytes) ⊕ (Op ⊕ Unit), GS ef ob blank X →
    TA ef blank (SumR (SumR M.RE H) (SumR Op.Ans fun _ => List Leak) q × GS ef ob blank X)
  | .inr (.inl q), s => stepT hard S ver shape rates π b q s.1
      (s.2.1, s.2.2.1, s.2.2.2.1, before shape π true q s.1 s.2.2.2.1 s.2.2.2.2) >>= fun o =>
    (o.1.1, ·) <$> via up (drawn ef ob blank X π s.1 (o.1.2, after ef ob blank X π true q s.1 o.1.2 o.2))
  | q, s => via up (tstep ef ob blank hard S X ver shape rates π true b q s)
variable {hard S ver π shape rates b}

theorem via_bind {Q R} {M : Model Q R} {G G' β γ} {RG : G → Type} {RG' : G' → Type} (g : ∀ q, M.Adv G' RG' (RG q))
    (c : M.Adv G RG β) (f : β → M.Adv G RG γ) : via g (c >>= f) = via g c >>= fun x => via g (f x) := subst_bind ..
theorem via_map {Q R} {M : Model Q R} {G G' β γ} {RG : G → Type} {RG' : G' → Type} (g : ∀ q, M.Adv G' RG' (RG q))
    (c : M.Adv G RG β) (f : β → γ) : via g (f <$> c) = f <$> via g c := subst_map ..

theorem first_take (x : Block) : (first 136 x).take num(digestBytes) = first num(digestBytes) x := by simp [first, List.take_take]

theorem finT_eq (s j resp rogue) (t : TS ef ob blank X) : via testReal (finT hard S ver π s j resp rogue t) =
    down ((finishS s j resp rogue).sim (tcall ef ob blank hard S X ver π true) t) := by
  unfold finT finishS
  cases j.kind with
  | set => exact real_up _
  | own => exact real_up _
  | named record stale =>
    dsimp only
    rw [namedS_eq, ExceptT.run_bind, sim_map, sim_bind, via_bind, hrun, real_up, down, down, via_map, via_bind, map_bind]
    congr 1; funext ⟨r, l, u, f, a⟩
    rcases r with e | nm
    · rfl
    · dsimp only
      rw [via_bind, ExceptT.run_bind, sim_bind, via_bind, map_bind]
      simp only [tagTest, cell, sym, call, ExceptT.run_bind, ExceptT.run_lift, sim_bind, sim_map, sim_ask, tcall]
      cases f.owner nm.1 with
      | none => rfl
      | some i =>
        dsimp only
        split_ifs
        · rfl
        · refine congrArg (Comp.query _) (funext fun x => ?_)
          change via testReal (match some (decide (first num(digestBytes) x = j.p.record.envelope.drop 64)) with
            | none => _ | some false => _ | some true => _) = (fun o : Except Err Opened × _ => (postS s j record rogue o.1, o.2)) <$>
              via _ (Comp.sim _ (ExceptT.run (check .denied ((first 136 x).take num(digestBytes) = j.p.record.envelope.drop 64) >>= fun _ =>
                restS j.p stale nm)) (l, u, f, a))
          rw [first_take]
          by_cases h : first num(digestBytes) x = j.p.record.envelope.drop 64
          · rw [decide_eq_true h]
            exact (via_map ..).trans (congrArg _ (real_up _))
          · rw [decide_eq_false h]; rfl

theorem stepT_eq (q s) (t : TS ef ob blank X) : via testReal (stepT hard S ver shape rates π b q s t) =
    down ((stepS shape rates b q s).sim (tcall ef ob blank hard S X ver π true) t) := by
  cases q <;> try exact real_up _
  case deliver j n =>
    simp only [stepT, stepS]
    cases s.jobs[j]?.join with
    | none => rfl
    | some job =>
      simp only [Option.elim]
      rw [via_bind, sim_bind, down, via_bind, hrun, real_up]
      congr 1; funext ⟨⟨r, s'⟩, t'⟩
      rcases r with e | resp
      · rfl
      · dsimp only
        rw [via_map, finT_eq, sim_map, via_map]; rfl
  case reply j r =>
    simp only [stepT, stepS]
    cases s.jobs[j]?.join with
    | none => rfl
    | some job =>
      simp only [Option.elim]
      split_ifs
      · exact finT_eq ..
      · rfl

theorem tstepT_eq (q) (s : GS ef ob blank X) : via testReal (tstepT hard S ver shape rates π b q s) =
    down (tstep ef ob blank hard S X ver shape rates π true b q s) := by
  obtain ⟨s, l, t, f, a⟩ := s
  rcases q with q | q | q
  · exact real_up _
  · simp only [tstepT, tstep, if_true]
    rw [via_bind, stepT_eq, down, down, via_bind]
    congr 1; funext o
    rw [via_map, via_map, real_up]
  · exact real_up _

variable (hard S ver shape rates π b) in
noncomputable def topT (A : Adv M Leak Op Op.Ans α) : TA ef blank (α × GS ef ob blank X) :=
  A.sim (tstepT hard S ver shape rates π b) ({}, [], X.init, {}, {})

theorem topT_eq (A : Adv M Leak Op Op.Ans α) : via testReal (topT (X := X) hard S ver shape rates π b A) =
    down (top ef ob blank hard S X ver shape rates π true b A) := by
  simp only [topT, top, down, via, subst_sim]
  exact congrArg (A.sim · _) (funext fun q => funext fun s => tstepT_eq q s)

/-! ### The cost of tests -/
section
variable {w : ((ef.model blank).E ⊕ Pw.X) ⊕ (Test RC ⊕ PC) → ℕ} (h0 : ∀ q, w (.inl q) = 0) (h1 : ∀ p, w (.inr (.inr p)) = 0)
  {k : ℕ} (hk : ∀ p e, w (.inr (.inl ⟨.inl p, fun b => decide (first num(digestBytes) b = e)⟩)) ≤ k)
include h0 h1

theorem up_cost {β} (c : MA ef blank β) : (via up c).Cost w 0 :=
  Cost.subst (by
    rintro (q | q | q)
    · exact Cost.query' (n := 0) (fun _ => .pure _ _) (by simp [h0])
    · exact Cost.query' (n := 0) (fun _ => .pure _ _) (by simp [h1])
    · exact Cost.query' (n := 0) (fun _ => .pure _ _) (by simp [h1])) (Cost.zero c)

include hk
theorem finT_cost (s j resp rogue) (t : TS ef ob blank X) : (finT hard S ver π s j resp rogue t).Cost w k := by
  unfold finT
  split
  · refine Cost.bind' (up_cost h0 h1 _) (fun o => ?_) (zero_add k).le
    split
    · exact .pure _ _
    · refine Cost.bind' (n := k) (m := 0) ?_ (fun r => ?_) le_rfl
      · unfold tagTest
        split
        · split_ifs
          · exact .pure _ _
          · exact Cost.map (Cost.query' (n := 0) (fun _ => .pure _ _) (hk _ _)) _
        · exact .pure _ _
      · split
        exacts [.pure _ _, .pure _ _, (up_cost h0 h1 _).map _]
  · exact (up_cost h0 h1 _).mono (Nat.zero_le _)

theorem tstepT_cost (q) (s : GS ef ob blank X) : (tstepT hard S ver shape rates π b q s).Cost w
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => k) fun _ => 0) q) := by
  rcases q with q | q | q
  · exact up_cost h0 h1 _
  · refine Cost.bind' (n := k) (m := 0) ?_ (fun _ => (up_cost h0 h1 _).map _) le_rfl
    cases q <;> try exact (up_cost h0 h1 _).mono (Nat.zero_le _)
    case deliver j n =>
      simp only [stepT]
      cases s.1.jobs[j]?.join
      · exact .pure _ _
      · refine Cost.bind' (up_cost h0 h1 _) (fun o => ?_) (zero_add k).le
        split
        exacts [.pure _ _, (finT_cost h0 h1 hk ..).map _]
    case reply j r =>
      simp only [stepT]
      cases s.1.jobs[j]?.join
      · exact .pure _ _
      · simp only [Option.elim]
        split_ifs
        exacts [finT_cost h0 h1 hk .., .pure _ _]
  · exact up_cost h0 h1 _
end

end Sylvanite.Pw.Raid
