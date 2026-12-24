import Sylvanite.Proof.Impl.ReduceTableCode
import Sylvanite.Proof.Math.Cost.Rate
/-! One step of a machine over the tables: its cost, and its law when the tables are lazy. -/
open Aeneas Aeneas.Std sylvanite_reduce
namespace Sylvanite.Cost
open Final Impl _root_.Sylvanite.Comp
variable {X X' α β : Type} {RX : X → Type} {RX' : X' → Type}

/-- Under every hash function: at most `N` steps, `h` short strings, `b` bytes. -/
def Code.Fits (f : Code α) (N h b : ℕ) : Prop :=
  ∀ O, (f O).steps ≤ N ∧ (f O).asked.length ≤ h ∧ ((f O).asked.map List.length).sum ≤ b ∧
    ∀ x ∈ (f O).asked, x.length < 2 ^ 31

theorem Code.Fits.mono {f : Code α} {N h b N' h' b'} (x : f.Fits N h b) (e1 : N ≤ N') (e2 : h ≤ h')
    (e3 : b ≤ b') : f.Fits N' h' b' := fun O =>
  ⟨(x O).1.trans e1, (x O).2.1.trans e2, (x O).2.2.1.trans e3, (x O).2.2.2⟩

theorem sum_affine (l : List Bytes) (a c : ℕ) :
    (l.map fun b => a * b.length + c).sum = a * (l.map List.length).sum + c * l.length := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

variable {P : Program} {dec : List Bytes → Option X} {enc : ∀ x, RX x → List Bytes}

/-- How `tableEnv` answers a hash call. -/
def hashVia (P : Program) (routed : Bool) (b : Bytes) : Upper X RX Block :=
  match routed, toSlice b with
  | true, some s => do
    Upper.op (.tick (P.routeTr s).length)
    if Option.ofResult (P.route s) = some true then Upper.op (.hash b) else Upper.op (.priv b)
  | _, _ => Upper.op (.hash b)

theorem tableEnv_run (r) (f : Code α) :
    (tableEnv P dec enc).run r f = Upper.lift (hashVia P r) (f.tree Env.fuel []) := rfl

theorem hashVia_cost {w : TOp ⊕ X → ℕ} {u d c} (hd : ∀ s, (P.routeTr s).length ≤ d)
    (hu : ∀ n, w (.inl (.tick n)) ≤ u * n) {b} (h1 : w (.inl (.hash b)) ≤ c) (h2 : w (.inl (.priv b)) ≤ c) (r) :
    (hashVia P r b : Upper X RX _).Cost w (u * d + c) := by
  unfold hashVia; split
  · refine ((Upper.op_cost _ _).mono ((hu _).trans (Nat.mul_le_mul_left _ (hd _)))).bind fun _ => ?_
    split
    exacts [(Upper.op_cost _ _).mono h1, (Upper.op_cost _ _).mono h2]
  · exact (Upper.op_cost _ _).mono (by omega)

variable {f : Code α} (hs : f.Seq) (ht : f.Total) {N h b d : ℕ} (hf : f.Fits N h b) (hh : h ≤ Env.fuel)
  (hd : ∀ s, (P.routeTr s).length ≤ d) {p : Option α → Prop} (hp : ∀ O, p (f O).val) (r : Bool)
include hs ht hf hh hd hp

theorem run_time : ((tableEnv P dec enc).run r f).Bound (wU opCost) (N + 697 * b + (8267 + d) * h) p :=
  Upper.lift_tree hs ht (u := 1) (c := fun x => 697 * x.length + (8267 + d)) (fun _ => (one_mul _).ge)
    (fun x => (hashVia_cost hd (u := 1) (c := 697 * x.length + 8267) (fun _ => (one_mul _).ge)
      (by simp [opCost]) le_rfl r).mono (by omega))
    (fun O => (hf O).2.1.trans hh) (fun O => by
      obtain ⟨h1, h2, h3, -⟩ := hf O
      rw [sum_affine]; have := Nat.mul_le_mul_left (8267 + d) h2; omega) hp

theorem run_fit : ((tableEnv P dec enc).run r f).Bound (Sum.elim opUse fun _ => 0) 0 p :=
  Upper.lift_tree hs ht (u := 0) (c := fun x => if x.length < 2 ^ 31 then 0 else 2 ^ 64)
    (fun _ => Nat.zero_le _)
    (fun x => (hashVia_cost hd (u := 0) (c := if x.length < 2 ^ 31 then 0 else 2 ^ 64)
      (fun _ => Nat.zero_le _) le_rfl le_rfl r).mono (by omega))
    (fun O => (hf O).2.1.trans hh) (fun O => by
      rw [List.sum_eq_zero (by simpa using (hf O).2.2.2)]; simp) hp

/-- Weights that count neither steps nor hashes. -/
theorem run_free {w : TOp ⊕ X → ℕ} (h0 : ∀ n, w (.inl (.tick n)) = 0) (h1 : ∀ b, w (.inl (.hash b)) = 0)
    (h2 : ∀ b, w (.inl (.priv b)) = 0) : ((tableEnv P dec enc).run r f).Bound w 0 p :=
  Upper.lift_tree hs ht (u := 0) (c := fun _ => 0) (fun n => (h0 n).le.trans (Nat.zero_le _))
    (fun x => (hashVia_cost hd (u := 0) (fun n => (h0 n).le.trans (Nat.zero_le _)) (h1 x).le (h2 x).le
      r).mono (by omega))
    (fun O => (hf O).2.1.trans hh) (fun O => by simp) hp

omit hs ht hf hh hd hp

/-! ### Under lazy tables -/

/-- Without the ticks. -/
def bare (c : Ticking α) : Comp Bytes (fun _ => Block) α :=
  c.subst fun | .inl _ => .pure () | .inr b => Comp.ask b

theorem eval_bare (c : Ticking α) (H) : (bare c).eval H = c.eval (untick H) :=
  eval_subst_of _ _ _ (by rintro (_ | _) <;> rfl) c

theorem bare_tree_map {g : Code β} (φ : α → β) (ha : ∀ H, (g H).asked = (f H).asked)
    (hv : ∀ H, (g H).val = (f H).val.map φ) (n L) :
    bare (g.tree n L) = Option.map φ <$> bare (f.tree n L) := by
  induction n generalizing L with
  | zero =>
    unfold Code.tree; simp only [ha, hv, Option.isNone_map]
    split
    · rfl
    · split <;> first | rfl | simp_all
  | succ n ih =>
    unfold Code.tree; simp only [ha, hv, Option.isNone_map]
    split
    · rfl
    · split
      · rfl
      · rename_i e; cases e; exact congrArg _ (funext fun a => ih _)
      · rename_i e; cases e

theorem run_lift_route (G : ∀ x, RX x) (G' : ∀ x, RX' x) {g : Bytes → Upper X RX Block}
    {g' : Bytes → Upper X' RX' Block}
    (hg : ∀ b, b.length < 2 ^ 31 → ∀ t, (g b).run (semG G) t = (g' b).run (semG G') t)
    {c : Ticking α} (hc : c.Cost (Sum.elim (0 * ·) fun b => if b.length < 2 ^ 31 then 0 else 1) 0) (t) :
    (Upper.lift g c).run (semG G) t = ((bare c).subst g').run (semG G') t := by
  induction c generalizing t with
  | pure a => rfl
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hc.of_query
    rcases q with n | b
    · exact (PMF.pure_bind ..).trans (ih () (by simpa using h2 ()) t)
    · have hb : b.length < 2 ^ 31 := by by_contra e; rw [Sum.elim_inr, if_neg e] at h1; omega
      simp only [Upper.lift, bare, subst_query, subst_bind, subst_ask, run_bind, hg b hb] at ih ⊢
      congr 1; funext o; exact ih _ (by simpa using h2 _) _
  | sample p k ih =>
    simp only [Upper.lift, bare, subst_sample, run_sample] at ih ⊢
    congr 1; funext a; exact ih a (hc.of_sample a) _

/-- A step that does not hash. -/
theorem runG_go (G : ∀ x, RX x) {n s b} {m : Msg} {ws m' w} (hm : toMsg m.2 = some m')
    (hw : toVec (u64s ws) = some w) (hq : (P.code s m.1 m' w (fill [])).asked = []) {r}
    (e : P.step (fill []) s m.1 m' w = .ok r) (t) :
    ((tableEnv P dec enc).go P (n + 1) s b m ws).run (semG G) t =
      ((tableEnv P dec enc).next P n r).run (semG G) t := by
  have : (P.code s m.1 m' w).tree Env.fuel [] =
      .query (.inl (P.code s m.1 m' w (fill [])).steps) fun _ => .pure (some r) := by
    unfold Code.tree
    have := code_val (t := (P.stepTr · s m.1 m' w)) (m := (P.step · s m.1 m' w)) e
    simp only [Program.code] at hq ⊢
    simp only [this, hq]; rfl
  rw [Env.go_succ _ _ hm hw, run_bind, runG_tick, PMF.pure_bind, run_andThen, tableEnv_run, this]
  exact (congrArg (PMF.bind · _) (PMF.pure_bind ..)).trans (PMF.pure_bind ..)

theorem words_eq (n) : (tableEnv P dec enc).words n = draw n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Env.words, ih]; rfl

/-- Plain programs over different oracles. -/
theorem Upper.out_congr' (G : ∀ x, RX x) (G' : ∀ x, RX' x) {U : Upper X RX α} {U' : Upper X' RX' α}
    (hU : U.Plain) (hU' : U'.Plain) (h : ∀ H, U.outF G H = U'.outF G' H) (t : Tabs) :
    U.out G t = U'.out G' t := by
  rw [Upper.out_eq_flat G hU, Upper.out_eq_flat G' hU']
  exact out_congr_eval _ (fun F => by rw [Upper.eval_flat, Upper.eval_flat, h]) _

end Sylvanite.Cost
