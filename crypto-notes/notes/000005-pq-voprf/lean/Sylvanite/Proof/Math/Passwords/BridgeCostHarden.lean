import Sylvanite.Proof.Math.Passwords.BridgeCostParty
import Sylvanite.Proof.Math.Passwords.Thief
/-! Costs of the hardening games. -/
namespace Sylvanite.Pw.Harden
open Final Sylvanite.Comp
variable {K St SK β γ : Type} {a : Price} (shape : Bytes → Option Shape)

theorem serve_cost (keys seen rates tenant msg now full q) : SpP a (fun _ => True)
    (serve shape keys seen rates tenant msg now full q : Party K St SK _) (a.block * 4 + a.eval * 2) :=
  (SpP.lift _).zb fun ⟨_, _, reqs⟩ e => (SpP.lift _).zb fun _ _ =>
    have : reqs.length ≤ 2 := Parser.Post.all (P := fun o => o.2.2.length ≤ 2)
      (.skip fun _ => .skip fun _ => Parser.Post.requests.bind fun _ h => .pure' h) e
    (SpP.evaluate 2 (B := fun _ => True) (by simpa) trivial fun _ _ => .spend ..).mono fun _ _ => trivial

theorem start_cost (k) (w : Web K) (account x r) {n} (h : n ≤ k) : SpP a (·.2.states.length ≤ k)
    (start shape w account x r n : Party K St SK _) (a.start * k) :=
  (SpP.need ..).zb fun _ _ => (SpP.lift _).zb fun _ _ => (SpP.lift _).zb fun _ _ =>
    (SpP.mapM_le _ k (by simpa) fun _ _ => .ask ..).bind fun _ e => .pure' (by simpa [e.1])

theorem enrol_cost (w : Web K) (account pw) {s : Bytes} : SpP a (fun o => o.2.1.states.length ≤ 2 ∧ o.2.2 = s)
    (enrol shape w account pw (some s) : Party K St SK _) (a.rand + a.block + a.start * 2) :=
  (SpP.pure' (P := (· = s)) rfl).zb fun _ e => (SpP.rand _).bind fun _ _ => (SpP.enrolment ..).zb fun _ h =>
    (SpP.input _).bind fun _ _ => (start_cost shape 2 _ _ _ _ h).bind fun _ h => .pure' ⟨h, e⟩

theorem rekey_cost (w : Web K) (o) : SpP a (fun r => r.2.1.states.length ≤ 2 ∧ r.2.2 = o.secret)
    (rekey shape w o : Party K St SK _) (a.start * 2) :=
  (SpP.enrolment ..).zb fun _ h => (SpP.need ..).zb fun _ _ =>
    (start_cost shape 2 _ _ _ _ h).bind fun _ h => .pure' ⟨h, rfl⟩

theorem verify_cost (w : Web K) (account pw r) : SpP a (·.2.1.states.length ≤ 1)
    (verify shape w account pw r : Party K St SK _) (a.block * 2 + a.start) :=
  (SpP.hash ..).bind fun _ _ => (SpP.elim (P := fun _ => True) _ (.pure' trivial) fun _ _ =>
    (SpP.lift _).mono fun _ _ => trivial).zb fun _ _ => (SpP.input _).bind fun _ _ =>
    (start_cost shape 1 _ _ _ _ le_rfl).bind fun _ h => .pure' h

theorem enrolled_cost (k) {p : Waiting St} {s} (resp) (h : p.states.length ≤ k) (hs : s.length ≤ 32) :
    SpP a (fun _ => True) (enrolled p s resp : Party K St SK _) (a.fin * k + a.block * 4 + a.hard + a.rand) :=
  SpP.bind (P := fun _ => True) (m := a.fin * k + a.block * 2 + a.hard)
    ((SpP.agree k h).bind fun _ _ => (SpP.rw ..).mono fun _ _ => trivial) fun _ _ =>
    (SpP.enclose 1 (by omega)).bind fun _ _ => (SpP.lift _).mono fun _ _ => trivial

theorem verified_cost (k) {p : Waiting St} (st resp) (h : p.states.length ≤ k) :
    SpP a (·.secret.length ≤ 32) (verified p st resp : Party K St SK _) (a.fin * k + a.block * 4 + a.hard) :=
  SpP.bind (P := fun _ => True) (m := a.fin * k + a.block * 2 + a.hard)
    ((SpP.agree k h).bind fun _ _ => (SpP.rw ..).mono fun _ _ => trivial) fun _ _ =>
    (SpP.disclose ..).bind fun _ e => .pure' e

theorem web_cost (c : Cfg) (keys : List (Key K)) : SpP a (fun _ => True) (c.web keys : Party K St SK _) 0 :=
  (SpP.check ..).zb fun _ _ => (SpP.need ..).zb fun _ _ => .pure' trivial

/-! ### The service is malicious -/

def Shop.Small (s : Shop K St) : Prop :=
  (∀ j, some j ∈ s.jobs → j.p.states.length ≤ 2 ∧ ∀ x, j.kind = .inl x → x.length ≤ 32) ∧
    ∀ o ∈ s.opened, o.1.secret.length ≤ 32

def Rogue.cost (a : Price) : Rogue → ℕ
  | .load .. => a.load
  | .enrol .. => a.rand + a.block + a.start * 2
  | .verify .. => a.block * 2 + a.start
  | .rekey .. => a.start * 2
  | .finish .. => a.fin * 2 + a.block * 4 + a.hard + a.rand

theorem Shop.begin_cost {s : Shop K St} (h : s.Small) {c first n}
    (hf : ∀ w, SpP a (fun o => o.2.p.states.length ≤ 2 ∧ ∀ x, o.2.kind = .inl x → x.length ≤ 32) (first w) n) :
    Sp a (·.2.Small) (s.begin (SK := SK) c first) n := by
  refine ((web_cost c _).zb fun w _ => hf w).run.map fun r e => ⟨fun j m => ?_, h.2⟩
  rcases List.mem_append.1 m with m | m
  · exact h.1 j m
  · cases r <;> simp [Except.toOption] at m
    exact m ▸ e

theorem Shop.step_cost (q) {s : Shop K St} (h : s.Small) :
    Sp a (·.2.Small) (Shop.step (SK := SK) shape q s) (q.cost a) := by
  cases q <;> simp only [Shop.step, Rogue.cost]
  · exact (SP.ask _).map (fun _ _ => h) le_rfl
  · exact begin_cost h fun _ => (SpP.check ..).zb fun _ e => (enrol_cost shape ..).bind fun _ e' =>
      .pure' ⟨e'.1, fun _ x => by cases x; simp_all⟩
  · exact begin_cost h fun _ => (verify_cost shape ..).bind fun _ e => .pure' ⟨e.trans one_le_two, fun _ x => by cases x⟩
  · exact begin_cost h fun _ => (SpP.need ..).zb fun _ e => (rekey_cost shape ..).bind fun _ e' =>
      .pure' ⟨e'.1, fun _ x => by cases x; exact e'.2 ▸ h.2 _ (List.mem_of_getElem? e)⟩
  · rename_i j r
    have k : ∀ x, some x ∈ s.jobs.set j none → some x ∈ s.jobs := fun x m =>
      (List.mem_or_eq_of_mem_set m).resolve_right (by simp)
    split
    · exact h
    · rename_i e
      have := h.1 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
      exact (enrolled_cost 2 _ this.1 (this.2 _ rfl)).run.map fun _ _ => ⟨fun x m => h.1 x (k x m), h.2⟩
    · rename_i e
      have := h.1 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
      refine (verified_cost 2 _ _ this.1).run.map fun x e => ?_
      cases x
      · exact ⟨fun x m => h.1 x (k x m), h.2⟩
      · exact ⟨fun x m => h.1 x (k x m), fun o m => (List.mem_append.1 m).elim (h.2 o) fun m => by
          cases List.mem_singleton.1 m; exact e⟩

/-- Covers `binding` and `denying`. -/
def rogue_costed (win : ∀ {K St}, Shop K St → Bool) (a : Price) :
    (rogue shape win).Costed a 0 (Rogue.cost a) (fun _ => 0) 0 where
  I _ s := s.Small
  init := ⟨by simp, by simp⟩
  step q _ _ h := Shop.step_cost shape q h
  tick _ _ _ h := h

def Blind.cost (a : Price) : Blind → ℕ
  | .load .. => a.load
  | .enrol .. => a.rand + a.block + a.start * 2
  | .verify .. => a.block * 2 + a.start
  | .rekey .. => a.start * 2
  | .finish .. => a.fin * 2 + a.block * 4 + a.hard + a.rand

theorem Back.step_cost (b q) {s : Back K St} (h : s.shop.Small) :
    Sp a (·.2.shop.Small) (Back.step (SK := SK) shape b q s) (q.cost a) := by
  rcases q with _ | _ | ⟨_, _ | _, _⟩ | _ | _ <;> simp only [Back.step, Blind.cost, Back.begin]
  · exact (Shop.step_cost shape _ h).map (fun _ e => e) le_rfl
  · exact .ite (fun _ => h) fun _ => (Shop.step_cost shape _ h).map (fun _ e => e) le_rfl
  · split
    · exact .ite (fun _ => h) fun _ => (Shop.step_cost shape _ h).map (fun _ e => e) le_rfl
    · exact h
  · exact .ite (fun _ => h) fun _ => (Shop.step_cost shape _ h).map (fun _ e => e) le_rfl
  · rename_i i
    cases s.opened[i]?
    · exact h
    · exact (Shop.step_cost shape _ h).map (fun _ e => e) le_rfl
  · exact (Shop.step_cost shape _ h).map (fun _ e => by dsimp only; split <;> exact e) le_rfl

def oblivious_costed (b) (a : Price) : (oblivious shape b).Costed a a.rand (Blind.cost a) (fun _ => 0) 0 where
  I _ s := s.shop.Small
  init := (SP.ask _).map (fun _ _ => ⟨by simp, by simp⟩) le_rfl
  step q _ _ h := Back.step_cost shape b q h
  tick _ _ _ h := h

end Sylvanite.Pw.Harden
