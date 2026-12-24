import Gyre.Records.Witness.TypedParts
import Gyre.Records.Witness.Follow
/-! # The dealers follow a true path of the program -/
noncomputable section
namespace Gyre.Records.Typed.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Members View Event Plan Suite Ext)
open Gyre.Engine.Witness (Fit Path Leads)
open Gyre.Reshare (Committee program)
open Gyre.Keyed (Digest)
open Gyre.Keyed.Witness (Simple)
open Gyre.Records.Witness (depth depth_batch)
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] {w : Scene p π} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {B : Bat p π} {α : Type}
  {c : Cfg w Γ H E} {U : View p} {sd : Party p → List Digest}

section
variable (G : Γ.Good) (ok : B.Ok w c.b) (a : B.At (B.proc w U sd) c.s)
include G ok a
theorem all_echo {d} (hd : (B.plan w Γ H E U).1 = .echo d) :
    ∃ c' sd', Went B (2 * #B.D) c c' (B.proc w (U ++ [.echoed]) sd') ∧ c'.s.disk = c.s.disk := by
  obtain ⟨c₁, h₁, d₁⟩ := group' (fun _ => rfl) (fun j => .vouch (B.num j)) a fun j hj _ _ x e =>
    (step_vouch e (place_is G j hd _)).imp fun _ _ _ y => y.1
  obtain ⟨c₂, h₂, d₂⟩ := group' (fun _ => rfl) (fun j => .pass (B.num j) _) h₁.here fun j hj _ _ x e =>
    step_pass e (ok.mono (h₁.after.trans x).book) hj (place_is G j hd _) List.mem_cons_self
  exact ⟨c₂, _, two_mul #B.D ▸ h₁.trans h₂, d₂.trans d₁⟩
theorem all_show {v note d} (hd : (B.plan w Γ H E U).1 = .show v note d) (hq : (B.plan w Γ H E U).2 → note = [] ∨ B.Signing) :
    ∃ c' sd', Went B (2 * #B.D) c c' (B.proc w (U ++ [.shown (v.map (eval 0))]) sd') ∧ c'.s.disk = c.s.disk ++ B.D.toList.flatMap fun j =>
      B.stores w (U ++ [.shown (v.map (eval 0))]) j ((d (v.map (eval 0))).map (eval (B.com.point j))) := by
  have com := ok.listed.ok
  have low : ∀ x ∈ v, x.natDegree ≤ B.com.f := (hd ▸ plan_low G ok U : (Plan.show v note d).Low _).1
  let P : List (Poly p) := v.map fun x i => x.coeff i
  have hP (j) : P.map (B.com.at · j) = v.map (eval (B.com.point j)) := by
    rw [List.map_map]; exact List.map_congr_left fun x hx => (Reshare.coeff_spec com (low x hx)).2 j
  have h0 : P.map (· 0) = v.map (eval 0) := by
    rw [List.map_map]; exact List.map_congr_left fun x _ => coeff_zero_eq_eval_zero x
  obtain ⟨c₁, h₁, d₁⟩ := group' (fun _ => rfl) (fun j => .release (B.num j)) a fun j hj _ _ x e =>
    (step_show G e (place_is G j hd _) hq (fun i => P.map (B.com.at · i)) (hP j)).imp fun _ _ _ y => y.1
  obtain ⟨c₂, h₂, d₂, -⟩ := group (fun _ => rfl) (fun j => .take (B.num j) P _) _ (fun _ _ _ _ => True) (fun _ _ _ _ _ _ _ => trivial)
    h₁.here fun j hj _ _ x _ e => (step_take G e (ok.mono (h₁.after.trans x).book) hj (place_is G j hd _) P (by simp [P])
      (fun y hy => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact (Reshare.coeff_spec com (low x hx)).1) List.mem_cons_self).imp
      fun _ _ _ y => ⟨y, trivial⟩
  rw [h0] at h₂ d₂
  exact ⟨c₂, _, two_mul #B.D ▸ h₁.trans h₂, by rw [d₂, d₁]⟩
omit ok in
/-- Each caller approves the message, and each member takes it. -/
theorem all_message (hs : B.Signing) {d} (hd : (B.plan w Γ H E U).1 = .ask d) (m : Bytes) :
    ∃ c', Went B (2 * #B.D) c c' (B.proc w (U ++ [.message m]) sd) ∧ c'.s.disk = c.s.disk ∧ ∀ j ∈ B.D,
      (∃ y, (.approve (B.num j) m, y) ∈ c'.log) ∧ (j, B.duty.committee, (B.duty.key.1, B.duty.key.2.1), m) ∈ c'.s.approved := by
  obtain ⟨c₁, h₁, d₁, q⟩ := group (fun _ => rfl) (fun j => .approve (B.num j) m) (fun _ => [])
    (fun j _ s _ => (j, B.duty.committee, (B.duty.key.1, B.duty.key.2.1), m) ∈ s.approved) (fun _ _ _ _ _ x y => x.kept y) a
    fun j hj _ _ x _ e => step_approve e hs m
  obtain ⟨c₂, h₂, d₂⟩ := group' (fun _ => rfl) (fun j => .message (B.num j) m none) h₁.here fun j hj _ _ x e =>
    step_message e (place_is G j hd _)
  exact ⟨c₂, two_mul #B.D ▸ h₁.trans h₂, by rw [d₂, d₁, Keyed.Witness.flat_nil, List.append_nil], fun j hj =>
    let ⟨y, u, v⟩ := q j hj; ⟨⟨y, h₂.after.logged u⟩, h₂.after.kept v⟩⟩
end

theorem stores_nil {j x} {d : Plan Fq[X]} (h : ∀ rho t s1, d.map (eval 0) ≠ .store rho t s1) : B.stores w U j (d.map (eval x)) = [] := by
  cases d <;> first | rfl | exact (h _ _ _ rfl).elim
/-- No opening after the lock begins an attempt to sign. -/
def Quiet : Plan Fq → Bool → View p → Prop
  | _, _, [] => True
  | c, l, e :: V => (l → ∀ v n k, c = .show v n k → n = []) ∧ Quiet (c.after e).1 (l || (c.after e).2) V
/-- On a table whose challenges are 1, the dealers follow any true path of sums, challenges, echoes and openings that stores nothing.
Each sum is that of the parts of a group. -/
theorem follow (G : Γ.Good) (hg : ∀ U, w.g (.coin (B.view w U)) = .of 1) (V : View p) {c : Cfg w Γ H E} {U sd} (ok : B.Ok w c.b)
    (a : B.At (B.proc w U sd) c.s) (h : Path False ((B.plan w Γ H E U).1.map (eval 0)) (B.plan w Γ H E U).2 V)
    (h1 : ∀ e ∈ V, Simple (.of 1) e) (h2 : Quiet ((B.plan w Γ H E U).1.map (eval 0)) (B.plan w Γ H E U).2 V ∨ B.Signing)
    (h3 : ∀ o, .sums o ∈ V → o.length ≤ 2 ^ 24) : ∃ c' sd', Went B (2 * #B.D * V.length) c c' (B.proc w (U ++ V) sd') ∧ c'.s.disk = c.s.disk ∧
      ∀ o, .sums o ∈ V → Parted B.num B.D B.com.f c'.log o := by
  induction V generalizing c U sd with
  | nil => exact ⟨c, sd, ⟨.refl _, rfl, rfl, by simpa using a⟩, rfl, nofun⟩
  | cons e V ih =>
    have one : ∃ c' sd', Went B (2 * #B.D) c c' (B.proc w (U ++ [e]) sd') ∧ c'.s.disk = c.s.disk ∧
        ∀ o, .sums o = e → Parted B.num B.D B.com.f c'.log o := by
      have f := h.1
      have se := h1 e List.mem_cons_self
      have up {c' : Cfg w Γ H E} {x} (y : Went B #B.D c c' x) : Went B (2 * #B.D) c c' x := { y with after := y.after.mono (by omega) }
      have qt := h2.imp_left (·.1)
      generalize hd : (B.plan w Γ H E U).1 = d at f qt
      cases e <;> simp only [Fit] at f
      case sums o =>
        obtain ⟨x, f⟩ := f
        cases d <;> cases f
        obtain ⟨c₁, y₁, z₁, pt⟩ := all_parts G ok a hd (by simpa using h3 _ List.mem_cons_self)
        obtain ⟨c', y, z⟩ := group' (fun _ => rfl) (fun j => .sums (B.num j) _) y₁.here fun j hj _ _ x e =>
          step_sums e (place_is G j hd _) _ (List.length_map _ |>.trans (List.length_map _).symm)
        exact ⟨c', _, two_mul #B.D ▸ y₁.trans y, z.trans z₁, fun _ e => by cases e; exact pt.mono y.after⟩
      case coin r =>
        obtain ⟨x, f⟩ := f
        cases d <;> cases f
        obtain ⟨c', y, z⟩ := group' (fun _ => rfl) (fun j => .coin (B.num j)) a fun j hj _ _ x e => step_coin e (place_is G j hd _)
        rw [hg, ← show r = _ from se] at y
        exact ⟨c', _, up y, z, nofun⟩
      case echoed =>
        obtain ⟨x, f⟩ := f
        cases d <;> cases f
        exact (all_echo G ok a hd).imp fun _ x => x.imp fun _ y => ⟨y.1, y.2, nofun⟩
      case shown o =>
        obtain ⟨n, x, f, f'⟩ := f
        cases d <;> cases f
        obtain ⟨c', sd', y, z⟩ := all_show G ok a hd fun l => qt.imp_left fun y => y l _ _ _ rfl
        refine ⟨c', sd', y, z.trans (List.append_right_eq_self.2 (List.flatMap_eq_nil_iff.2 fun j _ => ?_)), nofun⟩
        exact stores_nil (f'.resolve_left id)
      all_goals exact se.elim
    obtain ⟨c₁, sd₁, y, z, pt⟩ := one
    obtain ⟨c₂, sd₂, y', z', pt'⟩ := ih (ok.mono y.after.book) y.here (by simpa only [plan_snoc, Plan.after_map] using h.2)
      (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (h2.imp_left fun y => by simpa only [plan_snoc, Plan.after_map] using y.2)
      fun o ho => h3 o (List.mem_cons_of_mem _ ho)
    exact ⟨c₂, sd₂, by simpa [Nat.mul_succ, add_comm (2 * #B.D)] using y.trans y', z'.trans z, fun o ho =>
      (List.mem_cons.1 ho).elim (fun e => (pt o e).mono y'.after) (pt' o)⟩

/-- The longest round of sums before the lock, on true values and with every challenge 1. -/
def widest : Plan Fq → ℕ
  | .sum v k => max v.length (widest (k v)) | .coin k => widest (k (.of 1)) | .echo k => widest k | .show v _ k => widest (k v)
  | _ => 0
theorem widest_folds (τ : ℕ → Fq) (k : Plan Fq) (i m u X Y Z) : widest (Engine.folds τ k i m u X Y Z) ≤ 480 := by
  have len (n : ℕ) (f : ℕ → Ext Fq) : ((List.range n).flatMap fun u => List.ofFn (f u)).length = n * 16 := by
    simp [List.length_flatMap, -List.ofFn_succ]
  have last (X Y Z) : widest (Engine.lastFold τ k X Y Z) ≤ 480 := by
    refine max_le ((len ..).trans_le (by norm_num)) ?_
    show widest (Engine.ends ..) ≤ _
    unfold Engine.ends
    split
    · exact Nat.zero_le _
    · show widest (Engine.lockIf ..) ≤ _
      unfold Engine.lockIf; split <;> exact Nat.zero_le _
  induction i generalizing m u X Y Z with
  | zero => rw [Engine.folds_last _ _ _ _ (.inl rfl)]; exact last ..
  | succ i ih =>
    rcases m with _ | _ | m
    · rw [Engine.folds_last _ _ _ _ (.inr (by omega))]; exact last ..
    · rw [Engine.folds_last _ _ _ _ (.inr (by omega))]; exact last ..
    rw [Engine.folds_succ]
    exact max_le (len ..).le (ih ..)
theorem widest_batch (τ : ℕ → Fq) (c : Circ Fq α) (k : α → Plan Fq) : widest (Engine.batch τ c k) ≤ max (c.run.1.map List.length).sum 480 := by
  unfold Engine.batch
  generalize ([] : List (Engine.Claim Fq)) = cs
  induction c generalizing cs with
  | ret a =>
    show widest (Engine.check ..) ≤ _
    unfold Engine.check; split
    exacts [Nat.zero_le _, (widest_folds ..).trans (le_max_right ..)]
  | ask r c ih =>
    show max (List.length _) (widest (Engine.bySums _ (c _) _)) ≤ _
    rw [Engine.Witness.value_eq]
    simp only [Circ.run, List.map_cons, List.sum_cons]
    exact max_le (by omega) ((ih ..).trans (by omega))
/-- The rounds of sums on a path are no longer than that, and a first round of sums lies on it. -/
def Rounds (c : Plan Fq) (V : View p) : Prop := (∀ o, .sums o ∈ V → o.length ≤ widest c) ∧ ∀ v k, c = .sum v k → .sums v ∈ V
/-- A program that leads to its lock has a true path there of known length, with every challenge 1. -/
theorem lead_path {c : Plan Fq} {P} (h : Leads c P) (hc : ∀ k, c ≠ .lock k) : ∃ V : View p, V.length = depth c ∧ Rounds c V ∧
    (∀ e ∈ V, Simple (.of 1) e) ∧ Quiet c false V ∧ Path False c false V ∧ (c.run V).2 = true ∧ P (c.run V).1 := by
  have go {c k : Plan Fq} {e : Event p} (f : Fit False c false e) (hk : c.pre e = k) (he : Simple (.of 1) e)
      (hd : depth c = depth k + 1) (hw : widest k ≤ widest c) (hr : Rounds c [e]) (h : Leads k P)
      (ih : (∀ x, k ≠ .lock x) → ∃ V : View p, V.length = depth k ∧ Rounds k V ∧
        (∀ e ∈ V, Simple (.of 1) e) ∧ Quiet k false V ∧ Path False k false V ∧ (k.run V).2 = true ∧ P (k.run V).1) :
      ∃ V : View p, V.length = depth c ∧ Rounds c V ∧ (∀ e ∈ V, Simple (.of 1) e) ∧ Quiet c false V ∧ Path False c false V ∧
        (c.run V).2 = true ∧ P (c.run V).1 := by
    by_cases hl : ∃ x, k = .lock x
    · obtain ⟨x, rfl⟩ := hl
      refine ⟨[e], hd.symm, hr, fun x hx => List.mem_singleton.1 hx ▸ he, ⟨nofun, trivial⟩, ⟨f, trivial⟩, ?_⟩
      simpa [Plan.run_cons, Plan.run_nil, Plan.after_eq, hk, Plan.settle] using (show P x from h)
    · obtain ⟨V, h0, r, h1, h2, h3, h4⟩ := ih fun x e => hl ⟨x, e⟩
      have e' : c.after e = (k, false) := by rw [Plan.after_eq, hk]; cases k <;> first | rfl | exact (hl ⟨_, rfl⟩).elim
      exact ⟨e :: V, by rw [hd, ← h0]; rfl, ⟨fun o ho => (List.mem_cons.1 ho).elim (fun x => hr.1 o (List.mem_singleton.2 x))
        fun x => (r.1 o x).trans hw, fun v y x => List.mem_cons.2 (.inl (List.mem_singleton.1 (hr.2 v y x)))⟩, fun x hx => (List.mem_cons.1 hx).elim (· ▸ he) (h1 x),
        ⟨nofun, by simpa [e'] using h2⟩, ⟨f, by simpa [e'] using h3⟩, by simpa [Plan.run_cons, e'] using h4⟩
  have one : Ext.of (1 : Fq) ≠ 0 := fun x => by simpa [Ext.of] using congrFun x 0
  induction c with
  | sum v k ih => exact go (e := .sums v) ⟨_, rfl⟩ rfl trivial rfl (le_max_right ..) ⟨fun _ x => by
      cases List.mem_singleton.1 x; exact le_max_left .., fun _ _ x => by cases x; exact List.mem_cons_self⟩ h (ih v h)
  | coin k ih => exact go (e := .coin (.of 1)) ⟨_, rfl⟩ rfl rfl rfl le_rfl ⟨by simp, nofun⟩ (h _ one) (ih _ (h _ one))
  | echo k ih => exact go (e := .echoed) ⟨_, rfl⟩ rfl trivial rfl le_rfl ⟨by simp, nofun⟩ h (ih h)
  | «show» v n k ih =>
    refine go (e := .shown v) ⟨_, _, rfl, .inr fun rho t s1 e => ?_⟩ rfl trivial rfl le_rfl ⟨by simp, nofun⟩ h (ih v h)
    have : Leads (k v) P := h
    rw [e] at this; exact this
  | lock k => exact (hc k rfl).elim
  | _ => exact h.elim
/-- All dealers go from the test to the lock. -/
theorem to_lock (G : Γ.Good) (hg : ∀ U, w.g (.coin (B.view w U)) = .of 1) (ok : B.Ok w c.b) (a : B.At (B.proc w [] sd) c.s)
    {d : Circ Fq α} {rest} (e : program Γ H E B.size (fun i => (B.key i).eval 0) (fun x => (B.tape w x).eval 0) B.duty.kind =
      Engine.batch (fun x => (B.tape w x).eval 0) d rest) (hd : (d.run.1.map List.length).sum ≤ 16 ^ 6) (hl : d.run.1.length ≤ 10) :
    ∃ c' U sd', Went B (2 * #B.D * 27) c c' (B.proc w U sd') ∧ c'.s.disk = c.s.disk ∧
      (B.plan w Γ H E U).1.map (eval 0) = rest d.run.2 ∧ (B.plan w Γ H E U).2 = true ∧
      (∀ o, .sums o ∈ U → Parted B.num B.D B.com.f c'.log o) ∧ ∀ o ∈ d.run.1.head?, .sums o ∈ U := by
  obtain ⟨U, h0, r, h1, h2, h3, h4, h5⟩ := lead_path (p := p) (Engine.Witness.complete _ d rest hd) (Engine.Witness.batch_ne_lock _ _ _)
  have clear (U : View p) := (Reshare.run_eval G H E B.size B.key (B.tape w) B.duty.kind 0 U).symm
  rw [e] at clear
  obtain ⟨e1, e2⟩ := Prod.mk.inj (clear [])
  obtain ⟨c', sd', y, z, pt⟩ := follow G hg U ok a (by unfold Bat.plan; rw [e1, e2]; exact h3) h1 (.inl (by unfold Bat.plan; rw [e1, e2]; exact h2))
    fun o ho => (r.1 o ho).trans ((widest_batch ..).trans (max_le (hd.trans (by norm_num)) (by norm_num)))
  have := depth_batch (fun x => (B.tape w x).eval 0) d rest
  exact ⟨c', U, sd', { y with after := y.after.mono (Nat.mul_le_mul_left _ (by omega)) }, z,
    (congrArg Prod.fst (clear U)).trans h5, (congrArg Prod.snd (clear U)).trans h4, pt, fun o ho => by
      cases d <;> cases ho
      exact Engine.Witness.value_eq _ ▸ r.2 _ _ rfl⟩
end Gyre.Records.Typed.Witness
