import Graupel.Proof.OneMore.Solvers
import Graupel.Proof.Tamper.Strong.Plan
open Common.Hop Graupel.Proof
/-! # Graupel after a steered key generation: the counts of the first layers, for each interface -/
noncomputable section
namespace Graupel.Tamper.Strong.Front
open Classical Function Common Common.Threshold
open Common (Layer Sends onBelow Nothing)
open Graupel.Proof.Whole (Pays byMark costs_add costs_call costs_map costs_via)
variable {E : Evaluator} {Q α β : Type} {R : Q → Type} {o : Q → Bool} {hash : Bytes → Prog Q R Out} (n : ℕ) {d k e M : ℕ}

/-! ## A layer that passes all calls on -/
section
variable {last : α → PK → Prog Q R β}
theorem run_passOn (A : Given E → Prog Q R α) (i) : (passOn E last).run A i = A i >>= fun a => last a i.1.pk := by
  have down (U) (p : Prog Q R β) : Prod.fst <$> (p.via fun x => call (R := Two R Nothing) (Sum.inl x)).serve
      (keeps (passOn E last).ν) U = p := by
    induction p with
    | ret a => rfl
    | draw q f ih => exact congrArg _ (funext ih)
    | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
  have pass (U) (p : Prog Q R α) : Prod.fst <$> (p.serve (passOn E last).host i.1.pk >>= fun r =>
      (passOn E last).last r.1 r.2).serve (keeps (passOn E last).ν) U = p >>= fun a => last a i.1.pk := by
    induction p with
    | ret a => exact down U _
    | draw q f ih => exact congrArg _ (funext ih)
    | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
  exact pass _ (A i)
theorem profile_passOn : (passOn E last).Profile o o id := fun _ _ h => ⟨_, rfl, fun _ => weigh_below h le_rfl⟩
theorem pays_passOn {w : Q → ℕ} {b : ℕ} (h : ∀ a pk, Whole.Costs w (last a pk) b) : Pays (passOn E last) w e w 0 b :=
  ⟨fun _ => trivial, fun _ _ => costs_map (costs_call _ le_rfl), fun a pk => costs_via (fun _ => costs_call _ le_rfl) (h a pk)⟩
/-- The layer sends no further message, and it makes b further calls of oracles. -/
theorem counts_passOn {b : ℕ} (h : ∀ d k, Pays (passOn E last) (byMark o d k) 0 (byMark o d k) 0 (d * b)) {A : Given E → Prog Q R α}
    (sends : Sends o A M) : Sends o ((passOn E last).run A) M ∧ (passOn E last).Own o (onBelow o) A b :=
  ⟨Pass.sends_layer profile_passOn ((h 0 1).own sends (k := 1) (fun x hx => (if_neg hx).le)
      (by rintro (y | y); exacts [by cases u : o y <;> simp [byMark, u], le_rfl]) (by omega)),
    (h 1 0).own sends (k := 0) (fun x hx => (if_neg hx).le)
      (by rintro (y | y); exacts [by cases u : o y <;> simp [byMark, u], le_rfl]) (by omega)⟩
end

/-! ## The layers sifting and packing -/
variable (o hash) in
/-- Each call of the hash is one marked call. -/
def Single : Prop := ∀ y, ∃ (x : Q) (f : R x → Out), o x ∧ hash y = .ask x fun r => .ret (f r)
theorem Single.costs (h : Single o hash) (y) : Whole.Costs (byMark o d k) (hash y) d :=
  let ⟨_, _, u, eq⟩ := h y
  eq ▸ ⟨(if_pos u).le, fun _ => trivial⟩
theorem profile_sifting : (sifting E hash n).Profile o o id := profile_passOn
theorem profile_packing : (packing E hash n).Profile o o id := profile_passOn
theorem pays_sifting (h : Single o hash) : Pays (sifting E hash n) (byMark o d k) e (byMark o d k) 0 (d * (4 * n)) := by
  have all (pk m) (l : List Sig) : Whole.Costs (byMark o d k) (l.mapM fun s => (·, s) <$> accepts hash 55 pk m s) (d * (4 * l.length)) := by
    have one (s) : Whole.Costs (byMark o d k) (accepts hash 55 pk m s) (d + d + d + d) := costs_map (costs_add (costs_add
      (costs_add (h.costs _) fun _ => costs_map (h.costs _)) fun _ => costs_map (h.costs _)) fun ⟨_, _, _⟩ => costs_map (h.costs _))
    induction l with
    | nil => trivial
    | cons s l ih =>
      rw [List.mapM_cons]
      exact (costs_add (costs_map (one s)) fun _ => costs_map ih).mono (by rw [List.length_cons]; ring_nf; omega)
  exact pays_passOn fun a pk => costs_map ((all ..).mono
    (Nat.mul_le_mul_left d (Nat.mul_le_mul_left 4 (List.length_take_le n a.2.2))))
theorem pays_packing (h : Single o hash) : Pays (packing E hash n) (byMark o d k) e (byMark o d k) 0 (d * (7 * 1 * n)) :=
  pays_passOn fun _ _ => costs_map (OneMore.Solver.costs_marked n h.costs ..)
variable {A : Given E → Prog Q R Many}
theorem sifts (h : Single o hash) (sends : Sends o A M) :
    Sends o ((sifting E hash n).run A) M ∧ (sifting E hash n).Own o (onBelow o) A (4 * n) :=
  counts_passOn (fun _ _ => pays_sifting n h) sends
theorem sends_sifted (h : Single o hash) (sends : Sends o A M) : Sends o ((sifting E hash n).run A) M := (sifts n h sends).1
theorem packs (h : Single o hash) (sends : Sends o A M) : Sends o ((packing E hash n).run A) M ∧
    (packing E hash n).Profile o o id ∧ (packing E hash n).Own o (onBelow o) A (7 * n) :=
  have c := counts_passOn (fun _ _ => pays_packing n h) sends
  ⟨c.1, profile_passOn, c.2⟩
variable (A)
theorem short_sifted (x) : Leaves (·.2.2.length ≤ n) ((sifting E hash n).run A x) := by
  have all {α β : Type} (f : α → Prog Q R β) (l : List α) : Leaves (·.length = l.length) (l.mapM f) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.mapM_cons]; exact leaves_bind (leaves_true _) fun _ _ => leaves_bind ih fun _ e => congrArg (· + 1) e
  rw [sifting, run_passOn]
  exact leaves_bind (leaves_true _) fun a _ => Text.leaves_then (all ..) fun m e =>
    (List.dedup_sublist _).length_le.trans ((List.length_map _).trans_le ((List.length_filter_le ..).trans
      (e.trans_le (List.length_take_le ..))))
/-- The packed record holds no hint, so its weight is within the limit of 55. -/
theorem packed_light (x) : Leaves (fun f : Forgery types => weight f.sig.h ≤ 55) ((packing E hash n).run A x) := by
  rw [packing, run_passOn]
  exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => by simp [weight]
theorem single (F : Primitives E) (T N : ℕ) : Single (isOracle F T N) (Strong.hash F T N) :=
  fun y => ⟨.inl (.oracle (.H y)), id, rfl, rfl⟩
end Graupel.Tamper.Strong.Front
