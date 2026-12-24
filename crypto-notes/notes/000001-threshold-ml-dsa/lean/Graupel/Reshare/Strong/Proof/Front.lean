import Graupel.Proof.Tamper.Strong.FrontJoin
import Graupel.Reshare.Strong.Proof.Plan
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel across resharing: the first layers, their counts and the gains below them -/
noncomputable section
namespace Graupel.Reshare.Strong.Front
open Classical Function Common Common.Threshold
open Common (Gains Layer Sends onBelow Nothing)
open Graupel.Proof.Whole (Pays byMark costs_add costs_call costs_map costs_via)
open Graupel.OneMore (counted_under mixed_under)
open Graupel.Tamper.Strong.Front (Single)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {Q α β : Type} {R : Q → Type} {o : Q → Bool}
  {hash : Bytes → Prog Q R Out} (n : ℕ) {d k e M : ℕ}

/-! ## A layer that passes all calls on -/
section
variable {last : α → PK → Prog Q R β}
theorem run_passOn (A : Given F → Prog Q R α) (i) : (passOn F last).run A i = A i >>= fun a => last a i.1.1.pk := by
  have down (U) (p : Prog Q R β) : Prod.fst <$> (p.via fun x => call (R := Two R Nothing) (Sum.inl x)).serve
      (keeps (passOn F last).ν) U = p := by
    induction p with
    | ret a => rfl
    | draw q f ih => exact congrArg _ (funext ih)
    | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
  have pass (U) (p : Prog Q R α) : Prod.fst <$> (p.serve (passOn F last).host i.1.1.pk >>= fun r =>
      (passOn F last).last r.1 r.2).serve (keeps (passOn F last).ν) U = p >>= fun a => last a i.1.1.pk := by
    induction p with
    | ret a => exact down U _
    | draw q f ih => exact congrArg _ (funext ih)
    | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
  exact pass _ (A i)
theorem profile_passOn : (passOn F last).Profile o o id := fun _ _ h => ⟨_, rfl, fun _ => weigh_below h le_rfl⟩
theorem pays_passOn {w : Q → ℕ} {b : ℕ} (h : ∀ a pk, Whole.Costs w (last a pk) b) : Pays (passOn F last) w e w 0 b :=
  ⟨fun _ => trivial, fun _ _ => costs_map (costs_call _ le_rfl), fun a pk => costs_via (fun _ => costs_call _ le_rfl) (h a pk)⟩
/-- The layer sends no further message, and it makes b further calls of oracles. -/
theorem counts_passOn {b : ℕ} (h : ∀ d k, Pays (passOn F last) (byMark o d k) 0 (byMark o d k) 0 (d * b)) {A : Given F → Prog Q R α}
    (sends : Sends o A M) : Sends o ((passOn F last).run A) M ∧ (passOn F last).Own o (onBelow o) A b :=
  ⟨Pass.sends_layer profile_passOn ((h 0 1).own sends (k := 1) (fun x hx => (if_neg hx).le)
      (by rintro (y | y); exacts [by cases u : o y <;> simp [byMark, u], le_rfl]) (by omega)),
    (h 1 0).own sends (k := 0) (fun x hx => (if_neg hx).le)
      (by rintro (y | y); exacts [by cases u : o y <;> simp [byMark, u], le_rfl]) (by omega)⟩
end

/-! ## The layers sifting and packing -/
/-- The marks are those of OneMore.Pack, which read no holding. -/
theorem marked_eq (h pk msg S) : marked n hash pk msg S = OneMore.marked n hash pk (h, msg, S) := rfl
theorem profile_sifting : (sifting F n hash).Profile o o id := profile_passOn
theorem profile_packing : (packing F n hash).Profile o o id := profile_passOn
theorem pays_sifting (h : Single o hash) : Pays (sifting F n hash) (byMark o d k) e (byMark o d k) 0 (d * (4 * n)) := by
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
theorem pays_packing (h : Single o hash) : Pays (packing F n hash) (byMark o d k) e (byMark o d k) 0 (d * (7 * 1 * n)) :=
  pays_passOn fun a pk => costs_map (OneMore.Solver.costs_marked n h.costs pk (⟨pk, Graupel.committee 0 0⟩, a.2))
variable {A : Lister F R}
theorem sifts (h : Single o hash) (sends : Sends o A M) :
    Sends o ((sifting F n hash).run A) M ∧ (sifting F n hash).Own o (onBelow o) A (4 * n) :=
  counts_passOn (fun _ _ => pays_sifting n h) sends
theorem packs (h : Single o hash) (sends : Sends o A M) :
    Sends o ((packing F n hash).run A) M ∧ (packing F n hash).Own o (onBelow o) A (7 * n) :=
  counts_passOn (fun _ _ => pays_packing n h) sends
theorem run_front : ((sifting F n hash).comp (packing F n hash)).run A = (packing F n hash).run ((sifting F n hash).run A) := composes ..
theorem profile_front : ((sifting F n hash).comp (packing F n hash)).Profile o o id :=
  Pass.profile_comp (profile_sifting n) (profile_packing n)
section
variable (h : Single o hash) (sends : Sends o A M)
include h sends
theorem sends_front : Sends o (((sifting F n hash).comp (packing F n hash)).run A) M :=
  run_front n ▸ (packs n h (sifts n h sends).1).1
theorem bounds_front {v : Gains} (b : v.Bounds o A) :
    ((v.under id (4 * n)).under id (7 * n)).Bounds o (((sifting F n hash).comp (packing F n hash)).run A) :=
  have some : Nonempty PK := ⟨⟨0, 0, 0⟩⟩
  run_front n ▸ (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_packing n)).1 some _ _ _ (packs n h (sifts n h sends).1).2
    ((tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (profile_sifting n)).1 some A v _ (sifts n h sends).2 b)
theorem counted_front {qH : ℕ} (b : ∀ x, Law.Calls o (A x) qH) :
    (Gains.counted (qH + 11 * n)).Bounds o (((sifting F n hash).comp (packing F n hash)).run A) := by
  have := bounds_front n h sends ((Pass.meets _ _ _ _ _).1 A qH b)
  rwa [counted_under, counted_under, show qH + 4 * n + 7 * n = qH + 11 * n by omega] at this
theorem mixed_front {q d k : ℕ} (b : (Mixed.mixed q d k).Bounds o A) (parts : Commit.Parts o A (Mixed.part q d k) fun _ _ => 0) :
    (Mixed.mixed q d (k + 11 * n)).Bounds o (((sifting F n hash).comp (packing F n hash)).run A) ∧
      Commit.Parts o (((sifting F n hash).comp (packing F n hash)).run A) (Mixed.part q d (k + 11 * n)) fun _ _ => 0 := by
  have a := bounds_front n h sends b
  have e (k m : ℕ) : (fun j u => Mixed.part q d k (id j) (u + j * m)) = Mixed.part q d (k + m) := by
    funext j u; unfold Mixed.part; congr 1; push_cast; simp only [id]; ring
  have c := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ (sifting F n hash) _ _ A _ _ _ ⟨⟨0, 0, 0⟩⟩ (profile_sifting n) (sifts n h sends).2 parts
  rw [e] at c
  have c' := (Commit.parted _ _ _ _ _).2.2 _ _ _ _ (packing F n hash) _ _ _ _ _ _ ⟨⟨0, 0, 0⟩⟩ (profile_packing n)
    (packs n h (sifts n h sends).1).2 c
  rw [e] at c'
  rw [mixed_under, mixed_under] at a
  rw [show k + 4 * n + 7 * n = k + 11 * n by omega] at a c'
  exact ⟨a, run_front n ▸ c'⟩
end
theorem single_dealt (F : Prims E L kem.CT) : Single Move.isOracle (Dealt.hash F) := fun y => ⟨.oracle (.inl (.H y)), id, rfl, rfl⟩
theorem single_generated (F : Prims E L kem.CT) : Single (AfterKeygen.isOracle F) (Generated.hash F) :=
  fun y => ⟨.inl (.inl (.oracle (.inl (.H y)))), id, rfl, rfl⟩
end Graupel.Reshare.Strong.Front
