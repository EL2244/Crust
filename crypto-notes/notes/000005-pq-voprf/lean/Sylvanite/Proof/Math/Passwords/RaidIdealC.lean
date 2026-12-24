import Sylvanite.Proof.Math.Passwords.RaidIdealB
/-! The record of the whole raid on cells. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model Sylvanite.Comp
open Harden (Par Nm Z Rec pt Setting Cfg Web Waiting)
variable [Channel]
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par} {b : Bool}

section
variable {K' SK St : Type} {s : Site K' St SK}

/-- Sending keeps the password, the jobs, and the records made, opened, stolen and forged. -/
theorem send_all (tenant msg n) : (s.send shape rates tenant msg n).All fun o =>
    o.2.pw = s.pw ∧ o.2.jobs = s.jobs ∧ o.2.made = s.made ∧ o.2.opened = s.opened ∧ o.2.stolen = s.stolen ∧
      o.2.forged = s.forged :=
  (All.triv _).bind fun ⟨r, _⟩ _ => .pure _ (by rcases r with _ | ⟨_, _, _⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem begin_all (c first) : (s.begin c first).All fun o => o.2.pw = s.pw :=
  (All.triv _).bind fun r _ => by rcases r with _ | ⟨_, _, _⟩ <;> exact .pure _ rfl

/-- Nothing has started. -/
def Pre (s : Site K' St SK) : Prop := (∀ j ∈ s.jobs, j = none) ∧ s.made = [] ∧ s.opened = []

theorem begin_fail (hs : Pre s) (c) {first : Web K' → Party K' St SK (Bytes × Waiting St × Kind)}
    (h : ∀ w, ∃ e, first w = throw e) : (s.begin c first).All fun o => Pre o.2 := by
  have : ∃ e', (c.web s.keys >>= first).run = Comp.pure (.error e') := by
    unfold Cfg.web check
    split_ifs
    · cases s.keys[c.key]? with
      | none => exact ⟨_, rfl⟩
      | some k => obtain ⟨e, he⟩ := h ⟨c.tenant, k, _, c.stretch, c.decoy⟩; exact ⟨e, congrArg ExceptT.run he⟩
    · exact ⟨_, rfl⟩
  obtain ⟨e', h⟩ := this
  unfold Site.begin
  rw [h]
  exact .pure _ ⟨fun j hj => (List.mem_append.1 hj).elim (hs.1 j) (by simp), hs.2⟩

theorem Pre.job (hs : Pre s) (j : ℕ) : s.jobs[j]?.join = none := by
  cases e : s.jobs[j]? with
  | none => rfl
  | some x => rw [hs.1 x (List.mem_of_getElem? e)]; rfl
end

variable {K' SK : Type} {s : Site K' St' SK}

theorem finishS_pw (j r g) : (finishS s j r g).All fun o => o.2.pw = s.pw := by
  unfold finishS
  split <;> exact All.map (All.of_forall _ fun _ => rfl)

theorem step_some (q) (h : s.pw.isSome) : (stepS shape rates b q s).All fun o => o.2.pw.isSome := by
  cases q <;> simp only [stepS, Site.step]
  case key =>
    refine (All.triv _).bind fun r _ => ?_
    rcases r with _ | ⟨_, _, _⟩
    · exact .pure _ h
    · exact (All.triv _).bind fun r _ => .pure _ h
  case load => exact All.map (All.of_forall _ fun _ => h)
  case corrupt i =>
    cases s.secrets[i]?
    · exact .pure _ h
    · exact All.map (All.of_forall _ fun _ => h)
  case draw => rw [if_pos h]; exact .pure _ h
  case send => exact (send_all _ _ _).mono fun _ e => e.1 ▸ h
  case enrol => exact (begin_all ..).mono fun _ e => e ▸ h
  case verify => exact (begin_all ..).mono fun _ e => e ▸ h
  case rekey => exact (begin_all ..).mono fun _ e => e ▸ h
  case again c i g =>
    cases s.made[i]?
    · exact .pure _ h
    · exact (begin_all ..).mono fun _ e => e ▸ h
  case deliver j n =>
    cases s.jobs[j]?.join
    · exact .pure _ h
    · refine (send_all _ _ _).bind fun ⟨r, t⟩ e => ?_
      cases r
      · exact .pure _ (e.1 ▸ h)
      · exact All.map ((finishS_pw ..).mono fun _ e' => e' ▸ e.1 ▸ h)
  case reply j r =>
    cases s.jobs[j]?.join
    · exact .pure _ h
    · simp only [Option.elim]
      split_ifs
      · exact (finishS_pw ..).mono fun _ e' => e' ▸ h
      · exact .pure _ h
  case steal i =>
    cases s.made[i]?
    · exact .pure _ h
    · exact All.map (All.of_forall _ fun _ => h)

theorem step_none (q) (h : s.pw = none) (hs : Pre s) : (stepS shape rates b q s).All fun o => Pre o.2 := by
  cases q <;> simp only [stepS, Site.step]
  case key =>
    refine (All.triv _).bind fun r _ => ?_
    rcases r with _ | ⟨_, _, _⟩
    · exact .pure _ hs
    · exact (All.triv _).bind fun r _ => .pure _ hs
  case load => exact All.map (All.of_forall _ fun _ => hs)
  case corrupt i =>
    cases s.secrets[i]?
    · exact .pure _ hs
    · exact All.map (All.of_forall _ fun _ => hs)
  case draw =>
    split_ifs
    · exact .pure _ hs
    · exact All.map (All.of_forall _ fun _ => hs)
  case send => exact (send_all _ _ _).mono fun _ e => ⟨e.2.1 ▸ hs.1, e.2.2.1 ▸ hs.2.1, e.2.2.2.1 ▸ hs.2.2⟩
  case enrol => exact begin_fail hs _ fun w => ⟨.malformed, by rw [h]; unfold check; split_ifs <;> rfl⟩
  case verify => exact begin_fail hs _ fun w => ⟨.malformed, by rw [h]; rfl⟩
  case rekey => exact begin_fail hs _ fun w => ⟨.malformed, by rw [hs.2.2]; rfl⟩
  case again => rw [hs.2.1]; exact .pure _ hs
  case deliver => rw [hs.job]; exact .pure _ hs
  case reply => rw [hs.job]; exact .pure _ hs
  case steal => rw [hs.2.1]; exact .pure _ hs

theorem before_pre {s : Site ℕ St' ℕ} (hs : Pre s) (sy q f a) : (before shape π sy q s f a).used = a.used := by
  cases q <;> simp only [before, hs.job, hs.2.1] <;> rfl

variable (π) in
def Bd (s : GS ef ob blank X) (r : Rec) : Prop :=
  Hid π s.2.2.2.1.corrupt s.2.2.2.2 r ∧ (s.1.pw = none → s.2.2.2.2.used = [] ∧ Pre s.1)

theorem tstep_tk (ho : π.offline → IsEmpty ef.E) (q) (s : GS ef ob blank X) (r) (h : Bd π s r) :
    Tk (markPt ef blank) (fun o r => Bd π o.2 r) (tstep ef ob blank hard S X ver shape rates π true b q s) r := by
  obtain ⟨s, l, t, f, a⟩ := s
  rcases q with q | q | _
  · exact Tk.map (simA_tk (a₀ := a) (C := f.corrupt) ho _ _ _ _ ⟨rfl, h.1, rfl, rfl⟩)
      fun o r e => ⟨e.1 ▸ e.2.1, fun n => ⟨e.2.2.2.trans (h.2 n).1, (h.2 n).2⟩⟩
  · have h0 : K π (before shape π true q s f a) ((l, t, f, before shape π true q s f a) : TS ef ob blank X) r :=
      ⟨rfl, h.1.before q s, rfl, rfl⟩
    cases hp : s.pw with
    | some d =>
      refine Tk.bind (Tk.sim _ (tcall_tk ho) (step_some q (by simp [hp])) h0) fun o r e =>
        Tk.map (Φ := fun o r => Bd π o r) ?_ fun _ _ => id
      unfold drawn
      rw [hp]
      exact ⟨(after_hid e.2.2.1 ..).1, fun n => by have := e.1; simp only at n; simp [n] at this⟩
    | none =>
      refine Tk.bind (Tk.sim _ (tcall_tk ho) (step_none q hp (h.2 hp).2) h0) fun o r e =>
        Tk.map (Φ := fun o r => Bd π o r) ?_ fun _ _ => id
      have ah := after_hid e.2.2.1 q s o.1.2
      have u := ah.2.trans <| e.2.2.2.2.trans ((before_pre (h.2 hp).2 ..).trans (h.2 hp).1)
      unfold drawn
      rw [hp]
      dsimp only
      cases hq : o.1.2.pw with
      | none => exact ⟨ah.1, fun _ => ⟨u, e.1⟩⟩
      | some d =>
        intro y
        refine ⟨⟨fun j hj => ?_, ah.1.opn, fun _ _ v hv => ?_⟩, fun n => ?_⟩
        · have := (ah.1.names j hj).2; rw [u] at this; cases this
        · dsimp only at hv; rw [u] at hv; cases hv
        · dsimp only at n; rw [hq] at n; cases n
  · exact h

theorem top_tk (ho : π.offline → IsEmpty ef.E) (A : Adv M Leak Op Op.Ans α) :
    Tk (markPt ef blank) (fun o s => Matched s.1 ∧ (o.2.aux.Good → ∀ j ∈ s.1, ¬ s.2 (pt j.1.1)))
      (top ef ob blank hard S X ver shape rates π true b A) ([], fun _ => False) := by
  refine (Tk.sim (Bd π) (tstep_tk ho) (All.triv _) ⟨⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => False.elim h, fun _ _ _ h => (List.not_mem_nil h).elim⟩, fun _ => ⟨rfl, by simp, rfl, rfl⟩⟩).mono ?_
  rintro o r ⟨-, h, -⟩
  refine ⟨fun x hx y hy => ?_, fun g j hj hp => ?_⟩
  · rw [(h.names x hx).1, (h.names y hy).1]
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext e.1.1 (by ext <;> simp [e.2.1])
    · intro e; rw [e]
  · obtain ⟨e, u⟩ := h.names j hj
    rcases h.opn _ hp with t | t
    · refine g ?_
      refine Finset.mem_union_left _ ?_
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨j.1.1, ⟨t, by rw [e]; exact u⟩, by rw [e]; rfl⟩
    · exact t.2.2 _ u (by rw [e])

theorem ideal_close_of {L : Loss} {a c T N : ℕ} {A : Adv M Leak Op Op.Ans α}
    {w : M.E ⊕ Bytes → ℕ} (h : Setting ef ob blank S X L a c w) (ho : π.offline → IsEmpty ef.E)
    (hT : SCost wH (top ef ob blank hard S X ver shape rates π true b A) T)
    (hN : SCost wN (top ef ob blank hard S X ver shape rates π true b A) N) (E : α × GS ef ob blank X → Prop) :
    let t := top ef ob blank hard S X ver shape rates π true b A
    let ε := 2 * L.keys T N (1 / 2 ^ num(digestBits))
    Pr (runReal ef ob blank hard t) (fun o => E o ∧ o.2.aux.Good) ≤
      Pr (runIdeal ef blank t) (fun o => E o ∧ o.2.aux.Good) + ε ∧
    Pr (runIdeal ef blank t) (fun o => E o ∧ o.2.aux.Good) ≤
      Pr (runReal ef ob blank hard t) (fun o => E o ∧ o.2.aux.Good) + ε ∧
    Pr (runReal ef ob blank hard t) E ≤ Pr (runIdeal ef blank t) (fun o => E o ∨ ¬ o.2.aux.Good) + ε :=
  ideal_of h.laws h.reg hT hN (top_tk ho A) E

end Sylvanite.Pw.Raid
