import Sylvanite.Proof.Math.Passwords.RaidForgeParty
import Sylvanite.Proof.Math.Passwords.RaidIdealC
/-! On private cells a record opens only if it was stolen, or its tag was guessed. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model Privacy
open Sylvanite.Comp hiding pure
open Harden (Par Nm Z Cfg Web Waiting Opened Record Bounded serve_cost)
open Harden.Stray
variable [Channel]
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par} {b : Bool}
variable {F : ∀ p, RC p}

def Job.Ok (j : Job St') : Prop :=
  Begun j.tenant j.p ∧ ∀ x st, j.kind = .named (some x) st → Record.read.all x = .ok j.p.record

variable (F) in
structure Inv (s : Site ℕ St' ℕ) (T : Tags) : Prop where
  forged : s.forged = false
  jobs : ∀ j, some j ∈ s.jobs → j.Ok
  opened : ∀ o ∈ s.opened, o.handle.length = 32
  made : ∀ m ∈ s.made, m.Ok
  tags : ∀ x, T x → ∃ e ∈ s.stolen, Shows F x e.1 e.2.1 e.2.2

variable {s : Site ℕ St' ℕ} {T : Tags}

theorem Inv.job (h : Inv F s T) {j : ℕ} {job} (e : s.jobs[j]?.join = some job) : job.Ok :=
  h.jobs _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))

theorem Inv.close (h : Inv F s T) (j) : Inv F (s.close j) T :=
  ⟨h.forged, fun x hx => h.jobs x ((List.mem_or_eq_of_mem_set hx).resolve_right (by simp)), h.opened, h.made, h.tags⟩

theorem Inv.opens (h : Inv F s T) {r : Except Err Opened} (hr : ∀ o, r = .ok o → o.handle.length = 32) :
    ∀ o ∈ s.opened ++ r.toOption.toList, o.handle.length = 32 := fun o ho =>
  (List.mem_append.1 ho).elim (h.opened o) fun e => hr o (by cases r <;> simp_all [Except.toOption])

theorem send_along (h : Inv F s T) (tenant msg n) :
    Along (Tr F) (fun o t => Inv F o.2 t) (s.send shape rates tenant msg n) T :=
  (along_of_sp (P := fun _ => True) ((logged_cost (serve_cost shape ..).run _).mono (fun _ _ => trivial) le_rfl) T).bind
    fun ⟨r, _⟩ _ e => by
      rw [e.2]
      rcases r with _ | ⟨_, _, _⟩ <;> exact ⟨h.forged, h.jobs, h.opened, h.made, h.tags⟩

theorem begin_along (h : Inv F s T) (c : Cfg) {first : Web ℕ → Party ℕ St' ℕ (Bytes × Waiting St' × Kind)}
    (hf : ∀ w, Qt F T (first w) fun o => Begun w.tenant o.2.1 ∧
      ∀ x st, o.2.2 = .named (some x) st → Record.read.all x = .ok o.2.1.record) :
    Along (Tr F) (fun o t => Inv F o.2 t) (s.begin c first) T := by
  refine ((qt_web c _).step (T := fun o t => (Job.Ok ⟨c.tenant, o.1, o.2.1, o.2.2⟩) ∧ t = T)
    fun w e => (hf w).mono fun _ _ x => ⟨⟨e ▸ x.1.1, x.1.2⟩, x.2⟩).run.bind fun r t e => ?_
  rcases r with _ | ⟨m, p, k⟩
  · cases e
    exact ⟨h.forged, fun j hj => h.jobs j (by simpa using hj), h.opened, h.made, h.tags⟩
  · obtain ⟨e, rfl⟩ := e
    refine ⟨h.forged, fun j hj => (List.mem_append.1 hj).elim (h.jobs j) fun x => ?_, h.opened, h.made, h.tags⟩
    simp only [List.mem_singleton, Option.some.injEq] at x
    exact x ▸ e

theorem post_error (h : Inv F s T) (j r g e) : Inv F (postS s j r g (.error e)).2 T :=
  ⟨by simp [postS, h.forged, Except.isOk, Except.toBool], h.jobs, h.opens (by simp), h.made, h.tags⟩

theorem finT_along {l} (h : Inv F s (tags l)) {j : Job St'} (hj : j.Ok) (resp rogue) (t : TS ef ob blank X) :
    Along (TrT F) (fun o l' => Inv F o.1.2 (tags l')) (finT hard S ver π s j resp rogue t) l := by
  unfold finT finishS
  cases hk : j.kind with
  | set secret =>
    refine hrun_along (Φ := fun (o : _ × Site ℕ St' ℕ) t => Inv F o.2 t) ((qt_enrolled hj.1.1 resp).run.map fun r t e => ?_) t
    rcases r with _ | r
    · cases e; exact ⟨h.forged, h.jobs, h.opened, by simpa [Except.toOption] using h.made, h.tags⟩
    · obtain ⟨e, rfl⟩ := e
      refine ⟨h.forged, h.jobs, h.opened, fun m hm => (List.mem_append.1 hm).elim (h.made m) fun x => ?_, h.tags⟩
      simp only [Except.toOption, Option.toList, List.map, List.mem_singleton] at x
      exact x ▸ made_ok hj.1 e _ _
  | own i hid st =>
    refine hrun_along (Φ := fun (o : _ × Site ℕ St' ℕ) t => Inv F o.2 t) ((qt_own _ _ _ hj.1.1 _ resp).run.map fun r t e => ?_) t
    have : t = tags l ∧ ∀ o, r = .ok o → o.handle.length = 32 := by
      rcases r with _ | r
      · exact ⟨e, by simp⟩
      · exact ⟨e.2, by rintro _ ⟨⟩; exact e.1 ▸ hj.1.2.2⟩
    exact this.1 ▸ ⟨h.forged, h.jobs, h.opens this.2, h.made, h.tags⟩
  | named record st =>
    refine (hrun_along (qt_pre _ hj.1.1 resp).run t).bind fun ⟨r, t⟩ l' e => ?_
    rcases r with _ | nm
    · exact post_error ((show tags l' = tags l from e) ▸ h) ..
    obtain ⟨⟨hg, e₁, e₂, e₃⟩, e⟩ := e
    rw [← e] at h
    refine Along.bind (Φ := fun r l'' => l'' = l' ∧ (r = some true → ∃ i, tags l' ((i, nm), fieldsOf j.p) ∧
      first num(digestBytes) (F (.inl ((i, nm), true, fieldsOf j.p))) = j.p.record.envelope.drop 64)) ?_ ?_
    · unfold tagTest
      split
      · rename_i i _
        split_ifs
        · exact ⟨rfl, by simp⟩
        · exact fun r _ e => ⟨e.1, fun x => ⟨i, (e.2 (Option.some.inj x)).1, of_decide_eq_true (e.2 (Option.some.inj x)).2⟩⟩
      · exact ⟨rfl, by simp⟩
    rintro (_ | _ | _) l₂ ⟨rfl, hr⟩
    · exact post_error h ..
    · exact post_error h ..
    obtain ⟨i, hi, ht⟩ := hr rfl
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 hg
    obtain ⟨⟨tn, ac, rec⟩, hs, head, handle, f₁, f₂, f₃⟩ := h.tags _ hi
    simp only [fieldsOf, List.cons.injEq, and_true, true_and] at f₁
    obtain ⟨rfl, rfl⟩ := f₁
    obtain ⟨-, rfl, rfl⟩ := tag_inj (e₂ ▸ f₂) hj.1.2.1
    have : rec = x := by
      have := (Record.read_eq_ok.1 (hj.2 x st hk)).2.2.2
      dsimp only at f₃
      rw [ht, List.take_append_drop, e₁, e₃] at f₃
      exact Except.ok.inj (f₃.symm.trans this)
    subst this
    refine (hrun_along (qt_rest j.p st nm).run t).map fun ⟨r, _⟩ l'' e => ?_
    have : tags l'' = tags l₂ ∧ ∀ o, r = .ok o → o.handle.length = 32 := by
      rcases r with _ | r
      · exact ⟨e, by simp⟩
      · exact ⟨e.2, by rintro _ ⟨⟩; exact e.1 ▸ hj.1.2.2⟩
    exact this.1 ▸ ⟨by simp [postS, h.forged, hs], h.jobs, h.opens this.2, h.made, h.tags⟩

theorem stepT_along {l} (h : Inv F s (tags l)) (q) (t : TS ef ob blank X) :
    Along (TrT F) (fun o l' => Inv F o.1.2 (tags l')) (stepT hard S ver shape rates π b q s t) l := by
  have k : Inv F s (tags l) := h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  cases q
  case deliver j n =>
    simp only [stepT]
    cases e : s.jobs[j]?.join with
    | none => exact k
    | some job =>
      refine (hrun_along (send_along k ..) t).bind fun ⟨⟨r, s'⟩, t'⟩ l' e' => ?_
      cases r
      · exact e'
      · exact (finT_along (Inv.close e' j) (k.job e) ..).map fun _ _ x => x
  case reply j r =>
    simp only [stepT]
    cases e : s.jobs[j]?.join with
    | none => exact k
    | some job =>
      simp only [Option.elim]
      split_ifs
      exacts [finT_along (k.close j) (k.job e) .., k]
  all_goals refine hrun_along (Φ := fun (o : _ × Site ℕ St' ℕ) t => Inv F o.2 t) ?_ t; simp only [stepS, Site.step]
  case key =>
    rintro (_ | ⟨_, _, _⟩) _ ⟨⟩
    · exact k
    · rintro _ _ ⟨⟩; exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  case load => rintro _ _ ⟨⟩; exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  case corrupt i =>
    cases s.secrets[i]?
    · exact k
    · rintro _ _ ⟨⟩; exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  case draw =>
    split_ifs
    · exact k
    · exact fun _ _ => ⟨h₁, h₂, h₃, h₄, h₅⟩
  case send => exact send_along k ..
  case enrol =>
    exact begin_along k _ fun w => (qt_check _).step fun _ _ => (qt_need _).step fun _ _ =>
      (qt_enrol w ..).map fun _ _ e => ⟨⟨e.1, by simp⟩, e.2⟩
  case verify =>
    exact begin_along k _ fun w => (qt_need _).step fun _ _ =>
      (qt_verify w ..).map fun _ _ e => ⟨⟨e.1.1, fun x st c => e.1.2 x (by simp at c; simp [c.1])⟩, e.2⟩
  case rekey =>
    exact begin_along k _ fun w => (qt_need _).step fun _ e =>
      (qt_rekey w (h₃ _ (List.mem_of_getElem? e))).map fun _ _ e => ⟨⟨e.1, by simp⟩, e.2⟩
  case again c i g =>
    cases s.made[i]?
    · exact k
    · exact begin_along k _ fun w => (qt_need _).step fun _ _ =>
        (qt_verify w ..).map fun _ _ e => ⟨⟨e.1.1, by simp⟩, e.2⟩
  case steal i =>
    cases e : s.made[i]? with
    | none => exact k
    | some m =>
      refine (stolen_tri i (h₄ m (List.mem_of_getElem? e))).run.map fun r t e => ⟨h₁, h₂, h₃, h₄, fun x hx => ?_⟩
      rcases r with _ | r
      · cases e; simpa [Except.toOption] using h₅ x hx
      · rcases e x hx with e | e
        · exact ⟨_, .head _, e⟩
        · obtain ⟨y, hy, e⟩ := h₅ x e
          exact ⟨y, .tail _ hy, e⟩

theorem tstepT_along (q) (s : GS ef ob blank X) {l} (h : Inv F s.1 (tags l)) :
    Along (TrT F) (fun o l' => Inv F o.2.1 (tags l')) (tstepT hard S ver shape rates π b q s) l := by
  rcases q with q | q | q
  · exact along_up ((simA_along ..).map fun _ _ e => e ▸ ⟨h.forged, h.jobs, h.opened, h.made, h.tags⟩)
  · refine (stepT_along h q _).bind fun o l' e => Along.map (Φ := fun u l => Inv F u.1 (tags l)) (along_up ?_) fun _ _ => id
    unfold drawn
    split
    · rintro _ _ ⟨⟩; exact e
    · exact e
  · exact h

theorem forged_le {q qH : ℕ} {A : Adv M Leak Op Op.Ans α} {u} (hA : Bounded A qH q u) :
    Pr (runIdeal ef blank (top ef ob blank hard S X ver shape rates π true b A))
      (fun o => o.2.1.forged ∧ ¬ o.2.aux.spent) ≤ q / 2 ^ num(digestBits) := by
  have c := guess (lam := 1 / 2 ^ num(digestBits)) (c := topT (X := X) hard S ver shape rates π b A) (n := q)
    (Cost.sim (tstepT_cost (k := 1) (fun _ => rfl) (fun _ => rfl) fun _ _ => le_rfl) hA.2 _)
    (Cost.sim (fun q s => (tstepT_cost (k := 0) (fun _ => rfl) (fun _ => rfl) (fun p e => by
      refine le_of_eq (if_pos ?_)
      simpa using pr_first (n := num(digestBytes)) (by decide) e) q s).mono (by rcases q with _ | _ | _ <;> exact le_rfl))
      (Cost.zero _) _)
  rw [topT_eq] at c
  refine (c _).1.trans ((add_le_add (transfer₀ (ε := 0) fun ω => ?_) le_rfl).trans (by rw [zero_add, mul_one_div]))
  let F : ∀ p, RC p := fun p => ω (.inr p)
  have a : Along (TrT F) (fun o l' => Inv F o.2.1 (tags l')) (topT (X := X) hard S ver shape rates π b A) [] :=
    Along.sim (Tr := fun _ (s : GS ef ob blank X × List PC) _ t => Inv F s.1.1 (tags s.2) → Inv F t.1.1 (tags t.2))
      (Φ := fun _ (s : GS ef ob blank X × List PC) => Inv F s.1.1 (tags s.2)) (fun q t l => by
        by_cases h : Inv F t.1 (tags l)
        · exact (tstepT_along q t h).mono fun _ _ e _ => e
        · exact (Along.inv (fun _ => True) (fun _ _ _ _ _ _ => trivial) _ trivial).mono fun _ _ _ e => (h e).elim)
      (Along.inv (fun s : GS ef ob blank X × List PC => Inv F s.1.1 (tags s.2)) (fun _ _ _ _ e => e) _
        ⟨rfl, by simp, by simp, by simp, by simp [tags]⟩)
  have sp : SP (fun _ => 0) (fun q r => match q with | .inl _ => True | .inr p => r = F p)
      (fun o => Inv F o.1.2.1 (tags o.2)) (wrap testIdeal (topT (X := X) hard S ver shape rates π b A) []) 0 := Along.sp id (by
    rintro (q | q | p) l
    · exact ⟨le_rfl, fun _ _ => rfl⟩
    · unfold testIdeal
      dsimp only
      split_ifs with c
      · exact ⟨le_rfl, fun _ e => ⟨rfl, fun x => ⟨c, e ▸ x⟩⟩⟩
      · exact ⟨rfl, by simp⟩
    · exact ⟨le_rfl, fun _ e => ⟨rfl, e⟩⟩) a
  refine (pr_eq_zero fun o ho e => ?_).le
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
  have := (sp.map (T := fun o => o.2.1.forged = false) (n := 0) fun _ e => e.forged).run_fit (ef.stepAt blank ω) (by
    rintro (q | p) s o ho
    · trivial
    · simp [Effect.stepAt, Effect.lower] at ho
      rw [ho]) _ y hy
  simp [this] at e

end Sylvanite.Pw.Raid
