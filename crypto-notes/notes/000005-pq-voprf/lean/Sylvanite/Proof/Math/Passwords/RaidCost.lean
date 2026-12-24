import Sylvanite.Proof.Math.Passwords.RaidDefs
import Sylvanite.Proof.Math.Passwords.HardenCost
/-! Costs of the raid in the ideal world. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model Sylvanite.Comp
open Harden (Par Cfg Net Waiting Opened Web XCost Bounded serve_cost enrol_cost rekey_cost verify_cost enrolled_cost
  verified_cost web_cost)
variable [Channel]

section
variable {K SK : Type} {a : Price} (shape : Bytes → Option Shape) (rates : Rate × Rate)

theorem sym_cost (q) : SpP a (fun _ => True) (sym q : Party K St' SK _) a.fin :=
  (SpP.call (.oprf (.finalize ..))).mono (fun _ _ => trivial) le_rfl
theorem cell_cost (nm z) : SpP a (fun _ => True) (cell nm z : Party K St' SK _) a.fin :=
  (sym_cost _).bind (fun _ _ => (SpP.need ..).mono fun _ _ => trivial) le_rfl
theorem nameOf_cost (r t) : SpP a (fun _ => True) (nameOf r t : Party K St' SK _) a.block :=
  (SpP.hash ..).bind fun _ _ => by split; exacts [.pure' trivial, .throw' _]

def Job.Short {St} (j : Job St) : Prop :=
  match j.kind with
  | .set s => j.p.states.length ≤ 2 ∧ s.length ≤ 32
  | _ => j.p.states.length ≤ 1

/-- Data keys are short and calls hold few sessions. -/
def Site.Short {St} (s : Site K St SK) : Prop :=
  (∀ o ∈ s.opened, o.secret.length ≤ 32) ∧ (∀ m ∈ s.made, m.secret.length ≤ 32) ∧ ∀ j, some j ∈ s.jobs → j.Short

def stepCost (a : Price) : ℕ :=
  a.block * 10 + a.rand + a.hard + a.gen + a.corrupt + a.load + a.start * 2 + a.eval * 2 + a.fin * 3

variable {St : Type}
theorem send_keeps (s : Site K St SK) (tenant msg n) :
    Sp a (fun o => o.2.opened = s.opened ∧ o.2.made = s.made ∧ o.2.jobs = s.jobs) (s.send shape rates tenant msg n)
      (a.block * 4 + a.eval * 2) :=
  (logged_cost (serve_cost shape ..).run _).bind fun ⟨r, _⟩ _ => SP.pure' (by cases r <;> exact ⟨rfl, rfl, rfl⟩)

theorem begin_cost {s : Site K St SK} (h : s.Short) {c first n}
    (h₁ : ∀ w, SpP a (fun o => Job.Short ⟨[], [], o.2.1, o.2.2⟩) (first w) n) : Sp a (·.2.Short) (s.begin c first) n := by
  refine ((web_cost c _).zb fun w _ => h₁ w).run.bind fun r e => ?_
  rcases r with _ | ⟨m, p, k⟩
  · exact SP.pure' ⟨h.1, h.2.1, fun j m => h.2.2 j (by simpa using m)⟩
  · refine SP.pure' ⟨h.1, h.2.1, fun j m => (List.mem_append.1 m).elim (h.2.2 j) fun m => ?_⟩
    cases List.mem_singleton.1 m; exact e

theorem Site.Short.close {s : Site K St SK} (h : s.Short) (j) : (s.close j).Short :=
  ⟨h.1, h.2.1, fun x m => (List.mem_or_eq_of_mem_set m).elim (h.2.2 x) (by simp)⟩

theorem mem_ok {β} {r : Except Err β} {x} (h : x ∈ r.toOption.toList) : r = .ok x := by
  cases r <;> simp_all [Except.toOption]

theorem finish_cost {s : Site K St SK} (h : s.Short) {j : Job St} (hj : j.Short) (resp rogue) :
    Sp a (·.2.Short) (s.finish j resp rogue) (a.fin * 3 + a.block * 4 + a.hard + a.rand) := by
  obtain ⟨t, m, p, _ | _ | _⟩ := j
  · refine (enrolled_cost 2 _ hj.1 hj.2).run.map fun r _ => ⟨h.1, fun x m => ?_, h.2.2⟩
    refine (List.mem_append.1 m).elim (h.2.1 x) fun m => ?_
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact hj.2
  all_goals
    refine (verified_cost 1 _ _ hj).run.map fun r e => ⟨fun x m => ?_, h.2.1, h.2.2⟩
    refine (List.mem_append.1 m).elim (h.1 x) fun m => ?_
    rw [mem_ok m] at e; exact e

theorem finishS_cost {s : Site K St' SK} (h : s.Short) {j : Job St'} (hj : j.Short) (resp rogue) :
    Sp a (·.2.Short) (finishS s j resp rogue) (a.fin * 3 + a.block * 4 + a.hard + a.rand) := by
  obtain ⟨t, m, p, _ | _ | ⟨i, _, _⟩⟩ := j
  · refine SP.map (m := a.fin * 3) (SpP.run (P := fun _ => True) ((SpP.agree 2 hj.1).bind fun _ _ =>
      (SpP.lift _).zb fun _ _ => (sym_cost _).discard'.bind fun _ _ => .pure' trivial))
      fun r _ => ⟨h.1, fun x m => ?_, h.2.2⟩
    refine (List.mem_append.1 m).elim (h.2.1 x) fun m => ?_
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact hj.2
  · refine SP.map (m := a.fin * 3 + a.block) (SpP.run (P := (·.secret.length ≤ 32))
      ((SpP.agree 1 hj).discard'.bind fun _ _ => (SpP.check ..).zb fun _ _ => (nameOf_cost ..).bind fun _ _ => (SpP.check ..).zb fun _ _ =>
        (cell_cost ..).bind fun _ _ => (SpP.check ..).zb fun _ _ => (cell_cost ..).bind fun _ _ =>
          .pure' (by simp [opens, xor]))) fun r e => ⟨fun x m => ?_, h.2.1, h.2.2⟩
    refine (List.mem_append.1 m).elim (h.1 x) fun m => ?_
    rw [mem_ok m] at e; exact e
  · refine SP.map (m := a.fin * 2) (SpP.run (P := (·.secret.length ≤ 32))
      ((SpP.agree 1 hj).bind fun _ _ => (sym_cost _).bind fun _ _ => (SpP.need ..).discard'.zb fun _ _ =>
          .pure' ?_)) fun r e => ⟨fun x m => ?_, h.2.1, h.2.2⟩
    · cases e : s.made[i]? with
      | none => simp [opens]
      | some m => exact h.2.1 m (List.mem_of_getElem? e)
    refine (List.mem_append.1 m).elim (h.1 x) fun m => ?_
    rw [mem_ok m] at e; exact e

theorem stolenS_cost (i m) : SpP a (fun _ => True) (stolenS i m : Party K St' SK _) (a.fin * 3 + a.block) :=
  (SpP.lift _).zb fun _ _ => (nameOf_cost ..).bind fun _ _ => (sym_cost _).bind fun _ _ => (SpP.need ..).zb fun _ _ =>
    (cell_cost ..).bind fun _ _ => (cell_cost ..).bind fun _ _ => (SpP.lift _).mono fun _ _ => trivial

theorem step_cost (b : Bool) (q) (s : Site K St SK) (h : s.Short) :
    Sp a (·.2.Short) (Site.step shape rates b q s) (stepCost a) := by
  have jb : ∀ {j x}, s.jobs[j]?.join = some x → Job.Short x := fun e =>
    h.2.2 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
  cases q <;> simp only [Site.step, stepCost]
  · refine SP.bind (m := a.gen) (SP.ask _) (fun r _ => ?_) (by omega)
    split
    · exact SP.bind (m := a.load) (SP.ask _) (fun r _ => h) (by omega)
    · exact h
  · exact SP.map (m := a.load) (SP.ask _) (fun _ _ => h) (by omega)
  · rename_i i
    cases s.secrets[i]?
    · exact h
    · exact SP.map (m := a.corrupt) (SP.ask _) (fun _ _ => h) (by omega)
  · exact .ite (fun _ => h) fun _ => (SP.coin _).map fun _ _ => h
  · exact (send_keeps shape rates ..).mono fun _ e => ⟨e.1 ▸ h.1, e.2.1 ▸ h.2.1, e.2.2 ▸ h.2.2⟩
  · refine (begin_cost h (n := a.rand + a.block + a.start * 2) fun w => (SpP.check ..).zb fun _ e =>
      (SpP.need ..).zb fun _ _ => (enrol_cost shape ..).map (fun _ e' => ?_) le_rfl).mono fun _ e => e
    refine ⟨e'.1, ?_⟩
    rw [e'.2]; simp only [decide_eq_true_eq] at e; split_ifs <;> omega
  · exact (begin_cost h (n := a.block * 2 + a.start) fun w => (SpP.need ..).zb fun _ _ =>
      (verify_cost shape ..).map (fun _ e => by exact e) le_rfl).mono fun _ e => e
  · exact (begin_cost h (n := a.start * 2) fun w => (SpP.need ..).zb fun _ e => (rekey_cost shape ..).map
      (fun _ e' => by exact ⟨e'.1, e'.2 ▸ h.1 _ (List.mem_of_getElem? e)⟩) le_rfl).mono fun _ e => e
  · rename_i i _
    cases s.made[i]?
    · exact h
    · simp only [Option.elim]
      exact (begin_cost h (n := a.block * 2 + a.start) fun w => (SpP.need ..).zb fun _ _ =>
        (verify_cost shape ..).map (fun _ e => by exact e) le_rfl).mono fun _ e => e
  · rename_i j _
    cases e : s.jobs[j]?.join
    · exact h
    refine (send_keeps shape rates ..).bind fun ⟨r, s'⟩ e' => ?_
    have h' : s'.Short := ⟨e'.1 ▸ h.1, e'.2.1 ▸ h.2.1, e'.2.2 ▸ h.2.2⟩
    cases r
    exacts [h', (finish_cost (h'.close _) (jb e) ..).map fun _ e => e]
  · rename_i j _
    cases e : s.jobs[j]?.join
    · exact h
    exact .ite (fun _ => (finish_cost (h.close _) (jb e) ..).map fun _ e => e) fun _ => h
  · rename_i i
    cases s.made[i]? <;> exact h

theorem stepS_cost (sy b : Bool) (q) (s : Site K St' SK) (h : s.Short) :
    Sp a (·.2.Short) (if sy then stepS shape rates b q s else Site.step shape rates b q s) (stepCost a) := by
  have jb : ∀ {j x}, s.jobs[j]?.join = some x → Job.Short x := fun e =>
    h.2.2 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
  refine .ite (fun _ => ?_) fun _ => step_cost shape rates b q s h
  cases q
  case deliver j _ =>
    simp only [stepS, stepCost]
    cases e : s.jobs[j]?.join
    · exact h
    refine (send_keeps shape rates ..).bind fun ⟨r, s'⟩ e' => ?_
    have h' : s'.Short := ⟨e'.1 ▸ h.1, e'.2.1 ▸ h.2.1, e'.2.2 ▸ h.2.2⟩
    cases r
    exacts [h', (finishS_cost (h'.close _) (jb e) ..).map fun _ e => e]
  case reply j _ =>
    simp only [stepS, stepCost]
    cases e : s.jobs[j]?.join
    · exact h
    exact .ite (fun _ => (finishS_cost (h.close _) (jb e) ..).mono fun _ e => e) fun _ => h
  case steal i =>
    simp only [stepS, stepCost]
    cases s.made[i]?
    exacts [h, (stolenS_cost ..).run.map fun _ _ => h]
  all_goals exact step_cost shape rates b _ s h
end

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  (hard : Stretch → Bytes → Bytes → Bytes) {Leak α : Type} {M : Model Bytes H} (S : Scheme Bytes H Leak)
  {X : Uc.Simulator M (ef.world ob blank) Leak} (ver : Bool) (shape : Bytes → Option Shape) (rates : Rate × Rate)
  (π : Par) {a c qH q : ℕ} {w : M.E ⊕ Bytes → ℕ}

variable (ef blank) in
/-- An operation on the oracle weighs `h` times its cost, which is 1 for a classical query; a cell of either
kind weighs `n`. -/
noncomputable def wt (h n : ℕ) : ((ef.model blank).E ⊕ Pw.X) ⊕ EnvQ → ℕ :=
  Sum.elim (fun q => h * Sum.elim (ef.model blank).cost (fun _ => 1) q) fun _ => n

theorem ask_cost (h n) (x) : SP (wt ef blank h n) (fun _ _ => True) (fun _ => True)
    (alone (hon (Comp.ask (R := RX O) x)) : MA ef blank _) h := ⟨by simp [wt], fun _ _ => trivial⟩

theorem readOwn_cost (h n stop t f u) : SP (wt ef blank h n) (fun _ _ => True) (·.2.1 = f)
    (readOwn ef blank π stop t f u) h :=
  .ite (fun _ => rfl) fun _ => (ask_cost h n _).map (fun _ _ => rfl) le_rfl

theorem simA_cost (hx : XCost X a c w) (h n stop q t s) : SP (wt ef blank h n) (fun _ _ => True)
    (·.2.2.1.sessions = s.1.sessions) (simA ef ob blank X π stop q t s)
    (h * Sum.elim (fun q => a * w q) (fun _ => c) q) := by
  refine (SP.sim (fun u : Uc.Fn × Aux => u.1.sessions = s.1.sessions) ?_
    (.of_cost (fit := fun _ _ => True) ((hx q t).smul h)) rfl).map (fun _ e => e.2) le_rfl
  rintro ((e | x | p) | t) u hu
  · exact SP.map (P := fun _ => True) (m := h * ef.cost e.1) ⟨le_rfl, fun _ _ => trivial⟩ (fun _ _ => ⟨trivial, hu⟩) le_rfl
  · exact (ask_cost h n _).map (fun _ _ => ⟨trivial, hu⟩) (by simp)
  · refine .ite (fun _ => ⟨trivial, hu⟩) fun _ => ?_
    rcases p with ⟨_ | _, _⟩
    · exact (readOwn_cost π h n ..).mono (fun _ e => ⟨trivial, e ▸ hu⟩) (by simp)
    · exact (ask_cost h n _).map (fun _ _ => ⟨trivial, hu⟩) (by simp)
  · simp only [acc]
    split
    · rename_i g e
      refine (readOwn_cost π h n ..).map (fun _ e' => ⟨trivial, ?_⟩) (by simp)
      change _ = g at e'
      simp only [Prod.map, id, e']
      unfold Uc.Fn.spend at e
      split_ifs at e <;> cases e <;> exact hu
    · exact ⟨trivial, hu⟩

def price (h n c : ℕ) : Price :=
  { block := h, rand := n, gen := h * c, corrupt := h * c, eval := h * c * 2, load := h * c, start := h * c, fin := h * c + h + n }

theorem tcall_cost (hx : XCost X a c w) (h n sym) (q : Pw.Call ℕ St' ℕ) (s : TS ef ob blank X) (hs : Single s.2.2.1) :
    SP (wt ef blank h n) (fun _ _ => True) (fun o => q.fit o.1 ∧ Single o.2.2.2.1)
      (tcall ef ob blank hard S X ver π sym q s) ((price h n c).of q) := by
  obtain ⟨l, t, f, u⟩ := s
  have sm := fun q t s => simA_cost π hx h n sym (.inr q) t s
  simp only [Sum.elim_inr] at sm
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | ⟨j | (⟨nm, z⟩ | y | ⟨i, x, y⟩ | ⟨i, k⟩), r⟩ <;> simp only [tcall, Price.of, price]
  · exact (ask_cost h n _).map (fun _ _ => ⟨trivial, hs⟩) le_rfl
  · exact .ite (fun e => SP.map (P := fun _ => True) (m := n) ⟨le_rfl, fun _ _ => trivial⟩
      (fun _ _ => ⟨first_length e.2 _, hs⟩) le_rfl) fun _ => (SP.coin _).map fun _ e => ⟨length_bytes e, hs⟩
  · exact ⟨trivial, hs⟩
  · exact (sm ..).bind fun _ e => SP.pure' ⟨trivial, by simpa [Single, e] using hs⟩
  · exact .ite (fun _ => ⟨trivial, hs⟩) fun _ => (sm ..).map fun _ e => ⟨trivial, by simpa [Single, e] using hs⟩
  · refine .ite (fun _ => ⟨trivial, hs⟩) fun _ => (sm ..).bind fun _ e =>
      .ite (fun _ => SP.pure' ⟨trivial, by simpa [Single, e] using hs⟩) fun _ => (sm ..).bind fun _ e' =>
        SP.pure' ⟨trivial, ?_⟩
    simp only [Uc.Fn.grant] at e'
    split_ifs at e' <;> simpa [Single, e, e'] using hs
  · exact (sm ..).bind fun _ e => SP.pure' ⟨trivial, by simpa [Single, e] using hs⟩
  · split
    · exact SP.pure' ⟨trivial, by simpa [Single] using hs⟩
    · refine (sm ..).bind fun _ e => SP.pure' ⟨trivial, fun s m => ?_⟩
      simp only [e, List.mem_append, List.mem_singleton] at m
      rcases m with m | m
      · exact hs s m
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m.symm; rfl
  · split
    · exact ⟨trivial, hs⟩
    · rename_i s₀ e₀
      have m₀ : s₀.inputs.length = 1 := hs _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e₀))
      refine (sm ..).bind fun o e => ?_
      have k : ∀ s, some s ∈ o.2.2.1.sessions.set j (some { s₀ with isOpen := false }) → s.inputs.length = 1 :=
        fun s m => by
          rcases List.mem_or_eq_of_mem_set m with m | m
          · exact hs s (e ▸ m)
          · cases m; exact m₀
      split
      · exact SP.pure' ⟨trivial, k⟩
      · rename_i is g e'
        split_ifs at e'
        have k' : Single g := by simpa [Single, (settle_lists e').2.2.1] using k
        refine .ite (fun _ => ⟨trivial, k'⟩) fun _ =>
          (SP.mapM (P := fun _ => True) (m := h) _ fun p _ => (ask_cost h n _).map (fun _ _ => trivial) le_rfl).map
            (fun _ _ => ⟨trivial, k'⟩) ?_
        have : (is.zip s₀.inputs).length ≤ 1 := by simp [m₀]
        exact (Nat.mul_le_mul_left _ this).trans (by omega)
  · split
    · exact .ite (fun _ => ⟨trivial, hs⟩) fun _ =>
        SP.map (P := fun _ => True) (m := n) ⟨le_rfl, fun _ _ => trivial⟩ (fun _ _ => ⟨trivial, hs⟩) (by omega)
    · exact ⟨trivial, hs⟩
  · exact ⟨trivial, hs⟩
  · exact ⟨trivial, hs⟩
  · split
    · exact .ite (fun _ => SP.map (P := fun _ => True) (m := n) ⟨le_rfl, fun _ _ => trivial⟩
        (fun _ _ => ⟨trivial, hs⟩) (by omega)) fun _ => ⟨trivial, hs⟩
    · exact ⟨trivial, hs⟩

theorem after_fn (sy q old new) (s : TS ef ob blank X) : (after ef ob blank X π sy q old new s).2.2.1 = s.2.2.1 := by
  unfold after
  split
  any_goals split
  any_goals split_ifs
  all_goals rfl

theorem tstep_cost (hx : XCost X a c w) (sym b h n) : ∀ x (s : GS ef ob blank X), s.1.Short ∧ Single s.2.2.2.1 →
    SP (wt ef blank h n) (fun _ _ => True) (fun o => True ∧ o.2.1.Short ∧ Single o.2.2.2.2.1)
      (tstep ef ob blank hard S X ver shape rates π sym b x s)
      (h * a * Sum.elim w (fun _ => 0) x + (h * (12 * c + 14) + n * 4) *
        Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0) x) := by
  rintro (x | x | x) ⟨s, l, t, f, u⟩ hs
  · refine (simA_cost π hx h n sym (.inl x) t (f, u)).map (fun _ e => ⟨trivial, hs.1, ?_⟩) (by simp [mul_assoc])
    simpa [Single, e] using hs.2
  · refine (SP.sim (fun s : TS ef ob blank X => Single s.2.2.1) (tcall_cost hard S ver π hx h n sym)
      (stepS_cost (a := price h n c) shape rates sym b x s hs.1) (s := (l, t, f, before shape π sym x s f u)) hs.2).bind (fun o e => ?_) ?_
    swap
    · simp only [stepCost, price, Sum.elim_inr, Sum.elim_inl]; nlinarith
    refine SP.map (m := h) (P := fun s => s.1.Short ∧ Single s.2.2.2.1) ?_ (fun _ e => ⟨trivial, e⟩)
      (by simp only [stepCost, price, Sum.elim_inr, Sum.elim_inl]; apply Nat.le_sub_of_add_le; nlinarith)
    unfold drawn
    split
    · exact (ask_cost h n _).map (fun _ _ => ⟨e.1, by rw [after_fn]; exact e.2⟩) le_rfl
    · exact ⟨e.1, by rw [after_fn]; exact e.2⟩
  · exact ⟨trivial, hs⟩

theorem top_cost (hx : XCost X a c w) {A : Adv M Leak Op Op.Ans α} (hA : Bounded A qH q w) (sym b h n) :
    SCost (wt ef blank h n) (top ef ob blank hard S X ver shape rates π sym b A)
      (h * (a * qH + (12 * c + 14) * q) + n * (4 * q)) :=
  (SP.sim (fit := fun _ _ => True) (fun s : GS ef ob blank X => s.1.Short ∧ Single s.2.2.2.1)
    (tstep_cost hard S ver shape rates π hx sym b h n)
    (.of_cost ((hA.1.smul (h * a)).add (Comp.Cost.smul (h * (12 * c + 14) + n * 4) hA.2)))
    ⟨⟨by simp, by simp, by simp⟩, by simp [Single]⟩).mono (fun _ _ => trivial) (le_of_eq (by ring))

end Sylvanite.Pw.Raid
