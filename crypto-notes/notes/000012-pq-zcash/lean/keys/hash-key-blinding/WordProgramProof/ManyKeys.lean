import WordProgramProof.LongKeySigner
/-! Many keys, adaptive leaks: for each shut key the other devices are callers. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
set_option linter.unusedSectionVars false
namespace TowerProofs.SlotPrograms
open FamilyFormats CosetLeafHiding
/-- the attacker: calls, requests to device i, and leaks of X = key and all secrets of device i -/
inductive GmN (π : Par) (ι X Rq Rl α : Type) : Type
  | ret (a : α)
  | ask (z : FamilyFormats.St) (k : Ent π → GmN π ι X Rq Rl α)
  | sign (i : ι) (r : Rq) (k : Rl → GmN π ι X Rq Rl α)
  | leak (i : ι) (k : X → GmN π ι X Rq Rl α)
variable {π : Par} {Key Tk Rq Rl Sd α β ι : Type} {IM J : Rq → Type}
def Gm.of (k : β → Gm π Rq Rl α) : OP FamilyFormats.St (Ent π) β → Gm π Rq Rl α
  | .ret b => k b
  | .ask z f => .ask z fun e => Gm.of k (f e)
theorem pr_any {X : Type} [Fintype X] [Fintype ι] {E : ι → X → Prop} {b : ℝ} (h : ∀ i, pr (E i) ≤ b) : pr (fun x => ∃ i, E i x) ≤ Fintype.card ι * b := by
  refine le_trans ?_ ((sum_le_card_nsmul univ _ b fun i _ => h i).trans_eq (nsmul_eq_mul ..))
  simp only [pr, ← sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 ((card_le_card fun x => by simp).trans card_biUnion_le)) (by positivity)
theorem pr_upd {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Fintype ι] (i : ι) {E : (ι → X) × Y → Prop} {b : ℝ} (h : ∀ z, pr (fun w : X × Y => E (update z i w.1, w.2)) ≤ b) : pr E ≤ b :=
  (pr_avg _).trans_le ((av_upd i fun z => pr fun y => E (z, y)).trans_le ((av_le fun z => (pr_avg fun w : X × Y => E (update z i w.1, w.2)).ge.trans (h z)).trans (av_const _).le))
variable [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Nonempty Sd] [Fintype Key] [Nonempty Key] [Fintype Tk] [Fintype ι]
namespace Sgn
variable (S : Sgn π Key Rq Rl IM J Sd) (x : ι → Key × List Sd)
/-- THE GAME; x = keys and secrets, t = unused secrets. Result: output, requests, leaked devices, the attacker's own calls -/
noncomputable def game : GmN π ι (Key × List Sd) Rq Rl α → (ι → List Sd) → List (ι × Rq) → List ι → Finset (Ent π) → OP FamilyFormats.St (Ent π) (Option (α × List (ι × Rq) × List ι × Finset (Ent π)))
  | .ret a, _, R, L, D => .ret (some (a, R, L, D))
  | .ask z k, t, R, L, D => .ask z fun e => game (k e) t R L (insert e D)
  | .sign i r k, t, R, L, D => (t i).head?.elim (.ret none) fun s => (S.run (x i).1 r s).bind fun l => game (k l) (update t i (t i).tail) ((i, r) :: R) L D
  | .leak i k, t, R, L, D => game (k (x i)) t R (i :: L) D
/-- the same, seen from device i -/
noncomputable def only (i : ι) : GmN π ι (Key × List Sd) Rq Rl α → (ι → List Sd) → Finset (Ent π) → Gm π Rq Rl (Finset (Ent π))
  | .ret _, _, D => .ret D
  | .ask z k, t, D => .ask z fun e => only i (k e) t (insert e D)
  | .sign j r k, t, D => if j = i then .sign r fun l => only i (k l) t D else (t j).head?.elim (.ret ∅) fun s => Gm.of (fun l => only i (k l) (update t j (t j).tail) D) (S.run (x j).1 r s)
  | .leak j k, t, D => if j = i then .ret ∅ else only i (k (x j)) t D
variable {S x}
theorem only_eq {i x'} (h : ∀ j ≠ i, x j = x' j) (A : GmN π ι _ Rq Rl α) : ∀ t t' D, (∀ j ≠ i, t j = t' j) → S.only x i A t D = S.only x' i A t' D := by
  induction A with
  | ret => exact fun _ _ _ _ => rfl
  | ask _ _ ih => exact fun _ _ _ u => congrArg _ (funext fun _ => ih _ _ _ _ u)
  | sign j r k ih =>
    refine fun t t' D u => if_ctx_congr Iff.rfl (fun _ => congrArg _ (funext fun _ => ih _ _ _ _ u)) fun n => ?_
    rw [h j n, u j n, funext fun l => ih l _ (update t' j (t' j).tail) D fun m v => by rw [update_apply, update_apply, u m v]]
  | leak j k ih => exact fun _ _ _ u => if_ctx_congr Iff.rfl (fun _ => rfl) fun n => h j n ▸ ih _ _ _ _ u
theorem res_of {ω a t R} {k : β → Gm π Rq Rl α} (p) : ∀ D, S.res ω a (Gm.of k p) t R D = S.res ω a (k (p.run ((ro π).ans ω))) t R ((ro π).log ω p D) := by
  induction p with
  | ret => exact fun _ => rfl
  | ask _ _ ih => exact fun _ => ih _ _
theorem game_sub {ω y} (A : GmN π ι _ Rq Rl α) : ∀ t R L D0 D, (S.game x A t R L D0).run ((ro π).ans ω) = some y → L ⊆ y.2.2.1 ∧ (D0 ⊆ D → y.2.2.2 ⊆ (ro π).log ω (S.game x A t R L D0) D) := by
  induction A with
  | ret => rintro _ _ _ _ _ ⟨⟩; exact ⟨fun _ => id, id⟩
  | ask _ _ ih => exact fun _ _ _ _ _ e => (ih _ _ _ _ _ _ e).imp_right fun h u => h (insert_subset_insert _ u)
  | sign j r k ih =>
    intro t R L D0 D; rw [game]; cases (t j).head?; exact nofun
    rw [Option.elim, run_bnd, Ideal.log_bnd]; exact fun e => (ih _ _ _ _ _ _ e).imp_right fun h u => h (u.trans (Ideal.sub_log ..))
  | leak _ _ ih => exact fun _ _ _ _ _ e => (ih _ _ _ _ _ _ e).imp_left fun h _ m => h (.tail _ m)
variable {F : Key → Tk} (lab : Rq → Rows.D) {nm opn pt} {p : ℝ} {l : ℕ}
/-- D' is the log D less entries that are neither nodes nor columns, and less columns under labels that device i signed -/
def Rec (i : ι) (R : List (ι × Rq)) (D D' : Finset (Ent π)) : Prop := D' ⊆ D ∧ ∀ e ∈ D, e ∈ D' ∨ kind π e.1 ≠ 2 ∧ kind π e.1 ≠ 3 ∨ kind π e.1 = 2 ∧ ∃ r, (i, r) ∈ R ∧ lab r = d4 e.1 0
variable {lab} (o : S.OK F lab nm opn pt p l)
include o
theorem link {ω y i} (n : i ∉ y.2.2.1) (A : GmN π ι _ Rq Rl α) : ∀ t R L D0 U D D', (S.game x A t R L D0).run ((ro π).ans ω) = some y → Rec lab i R D D' →
    ∃ z, S.res ω (x i).1 (S.only x i A t D0) (t i) U D' = some z ∧ z.1 = y.2.2.2 ∧ Rec lab i y.2.1 ((ro π).log ω (S.game x A t R L D0) D) z.2.2 := by
  induction A with
  | ret => rintro _ _ _ _ _ _ _ ⟨⟩ u; exact ⟨_, rfl, rfl, u⟩
  | ask _ _ ih => exact fun _ _ _ _ _ _ _ e u => ih _ _ _ _ _ _ _ _ e ⟨insert_subset_insert _ u.1, (forall_mem_insert ..).2 ⟨.inl (mem_insert_self ..), fun e m => (u.2 e m).imp_left mem_insert_of_mem⟩⟩
  | leak j k ih => intro t R L D0 U D D' e u; rw [only, if_neg fun v : j = i => n ((game_sub (k _) _ _ _ _ D e).1 (v ▸ .head _))]; exact ih _ _ _ _ _ _ _ _ e u
  | sign j r k ih =>
    intro t R L D0 U D D' e u; rw [game] at e ⊢; rw [only]
    have w := fun e m => (u.2 e m).imp_right (Or.imp_right (And.imp_right (Exists.imp fun _ => And.imp_left (List.mem_cons_of_mem (j, r)))))
    obtain h | ⟨s, tl, h⟩ : t j = [] ∨ ∃ s tl, t j = s :: tl := by cases t j <;> simp
    · rw [h] at e; cases e
    rw [h] at e ⊢
    simp only [List.head?_cons, Option.elim, List.tail_cons] at e ⊢
    rw [run_bnd] at e; rw [Ideal.log_bnd]; split
    · subst j
      have v := run_ok o ω (x i).1 r s
      rw [h, res, ← v.1, only_eq (fun _ _ => rfl) _ t (update t i tl) _ fun _ m => (update_of_ne m ..).symm]
      have := fun D D' => ih _ _ _ _ _ (r :: U) D D' e
      rw [update_self] at this
      refine this _ _ ⟨union_subset (u.1.trans (Ideal.sub_log ..)) (v.2 D).1, fun e m => ((v.2 D).2 e m).elim (fun m => ?_) fun m => .inr ?_⟩
      exacts [(mem_union.1 m).elim (fun m => (w e m).imp_left (mem_union_left _)) fun m => .inl (mem_union_right _ m), m.imp_right (.imp_right fun z => ⟨r, .head _, (List.mem_singleton.1 z).symm⟩)]
    · rw [res_of, show t i = update t j tl i from (update_of_ne (Ne.symm ‹¬ j = i›) ..).symm]
      refine ih _ _ _ _ _ _ _ _ e ?_
      rw [Ideal.log_cup, Ideal.log_cup _ _ _ D']
      exact ⟨union_subset_union_left u.1, fun e m => (mem_union.1 m).elim (fun m => (w e m).imp_left (mem_union_left _)) fun m => .inl (mem_union_right _ m)⟩
/-- NO SHUT KEY IS FOUND, for any function f0 off columns and masks: gs = G guesses from the attacker's calls and a record; q bounds the calls of all but one device, n the requests to one device -/
theorem many (p0 : 0 ≤ p) {G q n : ℕ} {gs : Finset (Ent π) → Finset (Ent π) → List Key} (g : ∀ a b, (gs a b).length ≤ G) {A : (ι → Tk) → GmN π ι _ Rq Rl α}
    (h : ∀ i e (z : ι → Key × (Fin n → Sd)), (S.only (fun j => ((z j).1, List.ofFn (z j).2)) i (A e) (fun j => List.ofFn (z j).2) ∅).Bd q n) (f0) :
    pr (fun z : (ι → Key × (Fin n → Sd)) × (ro π).Ω => let P := S.game (fun j => ((z.1 j).1, List.ofFn (z.1 j).2)) (A fun j => F (z.1 j).1) (fun j => List.ofFn (z.1 j).2) [] [] ∅
      ∃ i y, P.run ((ro π).ans (mix f0 z.2)) = some y ∧ i ∉ y.2.2.1 ∧ ∀ D', Rec lab i y.2.1 ((ro π).log (mix f0 z.2) P ∅) D' → (z.1 i).1 ∈ gs y.2.2.2 D') ≤
    Fintype.card ι * (n * (2 * q + n * l) * p + Fintype.card Tk * G / Fintype.card Key) := by
  refine pr_any fun i => pr_upd i fun z => (pr_mono ?_).trans (same (gs := fun y => gs y.1 y.2.2) o p0 (fun _ => g ..) (fun e => h i (update (fun j => F (z j).1) i e) z) f0)
  rintro ⟨a, f⟩ ⟨y, e, m, u⟩
  obtain ⟨w, b, c, d⟩ := link o m _ _ _ _ _ [] ∅ ∅ e ⟨Subset.rfl, fun _ => .inl⟩
  have := u _ d
  simp only [update_self] at b this
  refine ⟨w, Eq.trans ?_ b, c ▸ this⟩
  rw [show (fun j => F (update z i a j).1) = update (fun j => F (z j).1) i (F a.1) from funext fun j => by simp only [update_apply]; split <;> rfl]
  exact congrArg (S.res _ _ · _ _ _) (only_eq (fun j n => by rw [update_of_ne n]) _ _ _ _ fun j n => by rw [update_of_ne n])
#print axioms many
end Sgn
end TowerProofs.SlotPrograms
