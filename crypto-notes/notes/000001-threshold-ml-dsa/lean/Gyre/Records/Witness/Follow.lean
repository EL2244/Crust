import Gyre.Records.Witness.Steps
import Gyre.Reshare.Proof.KeyIs
/-! # The dealers follow a true path of the program -/
noncomputable section
namespace Gyre.Records.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Members View Event Plan Suite Ext bySums check folds)
open Gyre.Engine.Witness (Fit Path Leads)
open Gyre.Reshare (Committee program size)
variable {p : Setup} {π : Primitives} {w : Scene p π} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {B : Bat p π} {α : Type}
  {c : Cfg w Γ H E} {U : View p} {sd : Party p → List (Claim p π)}

section
variable (G : Γ.Good) (ok : B.Ok w c.b) (k : B.Keyed c.s) (a : B.At (B.proc w U sd) c.s)
include G k
theorem place_is {n T} {c' : Cfg w Γ H E} (x : After n T c c') {j} (hj : j ∈ B.D) {d} (hd : (B.plan w Γ H E U).1 = d) (sd) :
    place Γ H E c'.s (B.proc w U sd j) = (d.map (eval (B.job.com.point j)), (B.plan w Γ H E U).2) := hd ▸ place_eq G (k.mono x) hj U sd
include ok a
theorem all_echo {d} (hd : (B.plan w Γ H E U).1 = .echo d) :
    ∃ c' sd', Went B (2 * #B.D) c c' (B.proc w (U ++ [.echoed]) sd') ∧ c'.s.disk = c.s.disk := by
  obtain ⟨c₁, h₁, d₁⟩ := group' (fun _ => rfl) (fun j => .vouch (B.num j)) nofun a fun j hj _ _ x e => step_vouch e (place_is G k x hj hd _)
  obtain ⟨c₂, h₂, d₂⟩ := group' (fun _ => rfl) (fun j => .pass (B.num j) _) nofun h₁.here fun j hj _ _ x e =>
    step_pass e (ok.mono (h₁.after.trans x).book) hj (place_is G k (h₁.after.trans x) hj hd _) List.mem_cons_self
  exact ⟨c₂, _, two_mul #B.D ▸ h₁.trans h₂, d₂.trans d₁⟩
theorem all_show {v note d} (hd : (B.plan w Γ H E U).1 = .show v note d) :
    ∃ c' sd', Went B (2 * #B.D) c c' (B.proc w (U ++ [.shown (v.map (eval 0))]) sd') ∧ c'.s.disk = c.s.disk ++ B.D.toList.flatMap fun j =>
      B.stores w (U ++ [.shown (v.map (eval 0))]) j ((d (v.map (eval 0))).map (eval (B.job.com.point j))) := by
  have com := ok.listed.ok
  have low : ∀ x ∈ v, x.natDegree ≤ B.job.com.f := (hd ▸ plan_low G k U : (Plan.show v note d).Low _).1
  let P : List (Poly p) := v.map fun x i => x.coeff i
  have hP (j) : P.map (B.job.com.at · j) = v.map (eval (B.job.com.point j)) := by
    rw [List.map_map]; exact List.map_congr_left fun x hx => (Reshare.coeff_spec com (low x hx)).2 j
  have h0 : P.map (· 0) = v.map (eval 0) := by
    rw [List.map_map]; exact List.map_congr_left fun x _ => coeff_zero_eq_eval_zero x
  obtain ⟨c₁, h₁, d₁⟩ := group' (fun _ => rfl) (fun j => .release (B.num j)) nofun a fun j hj _ _ x e =>
    (step_show e (place_is G k x hj hd _) (fun i => P.map (B.job.com.at · i)) (hP j)).imp fun _ _ _ y => y.1
  obtain ⟨c₂, h₂, d₂, -⟩ := group (fun _ => rfl) (fun j => .take (B.num j) P _) nofun _ (fun _ _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial)
    h₁.here fun j hj _ _ x _ e => (step_take e (ok.mono (h₁.after.trans x).book) hj (place_is G k (h₁.after.trans x) hj hd _) P (by simp [P])
      (fun y hy => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact (Reshare.coeff_spec com (low x hx)).1) List.mem_cons_self).imp
      fun _ _ _ y => ⟨y, trivial⟩
  rw [h0] at h₂ d₂
  exact ⟨c₂, _, two_mul #B.D ▸ h₁.trans h₂, by rw [d₂, d₁]⟩
end

theorem stores_nil {j x} {d : Plan Fq[X]} (h : ∀ rho t s1, d.map (eval 0) ≠ .store rho t s1) : B.stores w U j (d.map (eval x)) = [] := by
  cases d <;> first | rfl | exact (h _ _ _ rfl).elim
/-- On a table whose challenges are 1, the dealers follow any true path that sends nothing to the coordinator alone and stores nothing. -/
theorem follow (G : Γ.Good) (hg : ∀ V, w.g (.coin B.sid V) = .of 1) (V : View p) {c : Cfg w Γ H E} {U sd} (ok : B.Ok w c.b) (k : B.Keyed c.s)
    (a : B.At (B.proc w U sd) c.s) (h : Path False ((B.plan w Γ H E U).1.map (eval 0)) (B.plan w Γ H E U).2 V)
    (h1 : ∀ r, .coin r ∈ V → r = .of 1) (h2 : .told ∉ V) :
    ∃ c' sd', Went B (2 * #B.D * V.length) c c' (B.proc w (U ++ V) sd') ∧ c'.s.disk = c.s.disk := by
  induction V generalizing c U sd with
  | nil => exact ⟨c, sd, ⟨.refl _, rfl, rfl, by simpa using a⟩, rfl⟩
  | cons e V ih =>
    have one : ∃ c' sd', Went B (2 * #B.D) c c' (B.proc w (U ++ [e]) sd') ∧ c'.s.disk = c.s.disk := by
      have f := h.1
      have up {c' : Cfg w Γ H E} {x} (y : Went B #B.D c c' x) : Went B (2 * #B.D) c c' x := { y with after := y.after.mono (by omega) }
      generalize hd : (B.plan w Γ H E U).1 = d at f
      cases e <;> simp only [Fit] at f
      case sums o =>
        obtain ⟨x, f⟩ := f
        cases d <;> cases f
        obtain ⟨c', y, z⟩ := group' (fun _ => rfl) (fun j => .sums (B.num j) _) nofun a fun j hj _ _ x e =>
          step_sums e (place_is G k x hj hd _) _ (List.length_map _ |>.trans (List.length_map _).symm)
        exact ⟨c', _, up y, z⟩
      case coin r =>
        obtain ⟨x, f⟩ := f
        cases d <;> cases f
        obtain ⟨c', y, z⟩ := group' (fun _ => rfl) (fun j => .coin (B.num j)) nofun a fun j hj _ _ x e => step_coin e (place_is G k x hj hd _)
        rw [hg, ← h1 r List.mem_cons_self] at y
        exact ⟨c', _, up y, z⟩
      case echoed =>
        obtain ⟨x, f⟩ := f
        cases d <;> cases f
        exact all_echo G ok k a hd
      case shown o =>
        obtain ⟨n, x, f, f'⟩ := f
        cases d <;> cases f
        obtain ⟨c', sd', y, z⟩ := all_show G ok k a hd
        refine ⟨c', sd', y, z.trans (List.append_right_eq_self.2 (List.flatMap_eq_nil_iff.2 fun j _ => ?_))⟩
        exact stores_nil (f'.resolve_left id)
      case told => exact (h2 List.mem_cons_self).elim
      case message m =>
        obtain ⟨x, f⟩ := f
        cases d <;> cases f
        obtain ⟨c', y, z⟩ := group' (fun _ => rfl) (fun j => .message (B.num j) m) nofun a fun j hj _ _ x e =>
          step_message e (place_is G k x hj hd _) m
        exact ⟨c', _, up y, z⟩
    obtain ⟨c₁, sd₁, y, z⟩ := one
    obtain ⟨c₂, sd₂, y', z'⟩ := ih (ok.mono y.after.book) (k.mono y.after) y.here (by simpa only [plan_snoc, Plan.after_map] using h.2)
      (fun r hr => h1 r (List.mem_cons_of_mem _ hr)) fun x => h2 (List.mem_cons_of_mem _ x)
    exact ⟨c₂, sd₂, by simpa [Nat.mul_succ, add_comm (2 * #B.D)] using y.trans y', z'.trans z⟩

/-! ## The path to the lock, and its length -/
/-- The number of events to the lock on true values, with every challenge 1. -/
def depth : Plan Fq → ℕ
  | .sum v k => depth (k v) + 1 | .coin k => depth (k (.of 1)) + 1 | .echo k => depth k + 1 | .show v _ k => depth (k v) + 1
  | _ => 0
theorem lead_path {c : Plan Fq} {P} (h : Leads c P) (hc : ∀ k, c ≠ .lock k) : ∃ V : View p, V.length = depth c ∧
    (∀ r, .coin r ∈ V → r = .of 1) ∧ .told ∉ V ∧ Path False c false V ∧ (c.run V).2 = true ∧ P (c.run V).1 := by
  have go {c k : Plan Fq} {e : Event p} (f : Fit False c false e) (hk : c.pre e = k) (he : ∀ r, .coin r = e → r = .of 1) (ht : .told ≠ e)
      (hd : depth c = depth k + 1) (h : Leads k P) (ih : (∀ x, k ≠ .lock x) → ∃ V : View p, V.length = depth k ∧
        (∀ r, .coin r ∈ V → r = .of 1) ∧ .told ∉ V ∧ Path False k false V ∧ (k.run V).2 = true ∧ P (k.run V).1) :
      ∃ V : View p, V.length = depth c ∧ (∀ r, .coin r ∈ V → r = .of 1) ∧ .told ∉ V ∧ Path False c false V ∧ (c.run V).2 = true ∧
        P (c.run V).1 := by
    by_cases hl : ∃ x, k = .lock x
    · obtain ⟨x, rfl⟩ := hl
      refine ⟨[e], hd.symm, fun r x => he r (List.mem_singleton.1 x), fun x => ht (List.mem_singleton.1 x), ⟨f, trivial⟩, ?_⟩
      simpa [Plan.run_cons, Plan.run_nil, Plan.after_eq, hk, Plan.settle] using (show P x from h)
    · obtain ⟨V, h0, h1, h2, h3, h4⟩ := ih fun x e => hl ⟨x, e⟩
      have e' : c.after e = (k, false) := by rw [Plan.after_eq, hk]; cases k <;> first | rfl | exact (hl ⟨_, rfl⟩).elim
      exact ⟨e :: V, by rw [hd, ← h0]; rfl, fun r x => (List.mem_cons.1 x).elim (he r) (h1 r), fun x => (List.mem_cons.1 x).elim ht h2,
        ⟨f, by simpa [e'] using h3⟩, by simpa [Plan.run_cons, e'] using h4⟩
  have one : Ext.of (1 : Fq) ≠ 0 := fun x => by simpa [Ext.of] using congrFun x 0
  induction c with
  | sum v k ih => exact go (e := .sums v) ⟨_, rfl⟩ rfl nofun nofun rfl h (ih v h)
  | coin k ih => exact go (e := .coin (.of 1)) ⟨_, rfl⟩ rfl (fun _ x => by cases x; rfl) nofun rfl (h _ one) (ih _ (h _ one))
  | echo k ih => exact go (e := .echoed) ⟨_, rfl⟩ rfl nofun nofun rfl h (ih h)
  | «show» v n k ih =>
    refine go (e := .shown v) ⟨_, _, rfl, .inr fun rho t s1 e => ?_⟩ rfl nofun nofun rfl h (ih v h)
    have : Leads (k v) P := h
    rw [e] at this; exact this
  | lock k => exact (hc k rfl).elim
  | _ => exact h.elim
theorem depth_folds (τ : ℕ → Fq) (k : Plan Fq) (i m u X Y Z) : depth (folds τ k i m u X Y Z) ≤ 2 * i + 4 := by
  have last (X Y Z) : depth (Engine.lastFold τ k X Y Z) ≤ 4 := by
    show depth (Engine.ends ..) + 1 + 1 ≤ 4
    unfold Engine.ends
    split
    · exact (by decide : 0 + 1 + 1 ≤ 4)
    · show depth (Engine.lockIf ..) + 1 + 1 + 1 + 1 ≤ 4
      unfold Engine.lockIf; split <;> rfl
  induction i generalizing m u X Y Z with
  | zero => rw [Engine.folds_last _ _ _ _ (.inl rfl)]; exact last ..
  | succ i ih =>
    rcases m with _ | _ | m
    · rw [Engine.folds_last _ _ _ _ (.inr (by omega))]; exact (last ..).trans (by omega)
    · rw [Engine.folds_last _ _ _ _ (.inr (by omega))]; exact (last ..).trans (by omega)
    rw [Engine.folds_succ]
    exact Nat.succ_le_succ (Nat.succ_le_succ (ih ..))
theorem depth_batch (τ : ℕ → Fq) (c : Circ Fq α) (k : α → Plan Fq) : depth (Engine.batch τ c k) ≤ c.run.1.length + 17 := by
  unfold Engine.batch
  generalize ([] : List (Engine.Claim Fq)) = cs
  induction c generalizing cs with
  | ret a =>
    show depth (check ..) ≤ 0 + 17
    unfold check; split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (depth_folds ..)
  | ask r c ih =>
    show depth (bySums _ (c _) _) + 1 ≤ _
    rw [Engine.Witness.value_eq]
    have := ih r.value
    simp only [Circ.run, List.length_cons]
    exact (Nat.succ_le_succ (this _)).trans (by omega)
/-- All dealers go from the test to the lock. -/
theorem to_lock (G : Γ.Good) (hg : ∀ V, w.g (.coin B.sid V) = .of 1) (ok : B.Ok w c.b) (k : B.Keyed c.s) (a : B.At (B.proc w [] sd) c.s)
    {d : Circ Fq α} {rest} (e : program Γ H E (size (B.job.task, B.M) B.D) (fun i => (B.key i).eval 0) (fun x => (B.tape w x).eval 0)
      B.job.task.kind = Engine.batch (fun x => (B.tape w x).eval 0) d rest) (hd : (d.run.1.map List.length).sum ≤ 16 ^ 6) (hl : d.run.1.length ≤ 10) :
    ∃ c' U sd', Went B (2 * #B.D * 27) c c' (B.proc w U sd') ∧ c'.s.disk = c.s.disk ∧
      (B.plan w Γ H E U).1.map (eval 0) = rest d.run.2 ∧ (B.plan w Γ H E U).2 = true := by
  obtain ⟨U, h0, h1, h2, h3, h4, h5⟩ := lead_path (p := p) (Engine.Witness.complete _ d rest hd) (Engine.Witness.batch_ne_lock _ _ _)
  have clear (U : View p) := (Reshare.run_eval G H E (size (B.job.task, B.M) B.D) B.key (B.tape w) B.job.task.kind 0 U).symm
  rw [e] at clear
  obtain ⟨e1, e2⟩ := Prod.mk.inj (clear [])
  obtain ⟨c', sd', y, z⟩ := follow G hg U ok k a (by unfold Bat.plan; rw [e1, e2]; exact h3) h1 h2
  have := depth_batch (fun x => (B.tape w x).eval 0) d rest
  exact ⟨c', U, sd', { y with after := y.after.mono (Nat.mul_le_mul_left _ (by omega)) }, z,
    (congrArg Prod.fst (clear U)).trans h5, (congrArg Prod.snd (clear U)).trans h4⟩
end Gyre.Records.Witness
