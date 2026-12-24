import Potluck.Single.Count
import Faest.Proof.Resources
/-! Oracle calls of the reductions, and the number of keys that the inverter tests. -/
namespace Faest.Single
open Prog hiding pure bind
open Ctx (tg hasTag)
open Count Defer
variable {C : Ctx} {τ α σ : Type} {A : C.PreForger} {q : Tag → Nat} {qs qp : Nat} {S S' : Sig}

theorem treeAdv_calls (hA : C.PreBounded A q qs qp) (strong) {p' : C.TreeQ → Bool} (hro : ∀ x, p' (.ro x) = false) {c}
    (hs : ∀ l ans, (if p' (.tree l (openingOf C ans)) then 1 else 0) = c) :
    AtMost (S := C.TreeSig) p' (treeAdv C strong A) (c * (qs + qp)) := by
  simp only [treeAdv, bind_eq, pure_eq]
  refine bind0 (Ctx.atMost_keyGen _ _) fun kp => AtMost.map ?_ _
  refine (simulated (S := C.TreeSig) (P := fun _ => false) (p₁ := fun _ => false) (cs := c)
    (fun x => hro x ▸ atMost_ask (S := C.TreeSig) (p := p') (.ro x)) (never _)
    (fun l ans => hs l ans ▸ atMost_ask (S := C.TreeSig) (p := p') (.tree l _)) (fun _ _ _ => never _) (fun _ => rfl)
    (never _) (play_pre hA strong _) _).mono (by simp)

theorem treeAdv_trees (hA : C.PreBounded A q qs qp) (strong) : (treeAdv C strong A).AtMost C.isTree (qs + qp) :=
  (treeAdv_calls hA strong (p' := C.isTree) (c := 1) (fun _ => rfl) fun _ _ => rfl).mono (by omega)

theorem treeAdv_narrow (hP : Ctx.ParamsOK C.P) (h0 : C.admissible 0 = true) (hA : C.PreBounded A q qs qp) (strong) :
    (treeAdv C strong A).AtMost C.isWideTree 0 := by
  refine (treeAdv_calls hA strong (p' := C.isWideTree) (c := 0) (fun _ => rfl) fun l ans => ite_eq_right ?_).mono (by omega)
  simp only [Ctx.isWideTree, decide_eq_true_eq, Nat.not_lt]
  unfold openingOf
  split
  · next h => exact ((Ctx.admissible_iff hP _).1 h).2
  · simpa using ((Ctx.admissible_iff hP _).1 h0).2

theorem treeAdv_ro (hA : C.PreBounded A q qs qp) (strong t) :
    AtMost (S := C.TreeSig) (Ctx.isTreeRO t) (treeAdv C strong A) (counts C q (qs + qp) t) := by
  simp only [treeAdv, bind_eq, pure_eq]
  refine bind0 (Ctx.atMost_keyGen _ _) fun kp => AtMost.map ?_ _
  refine (simulated (S := C.TreeSig) (P := hasTag t) (cs := 0) (p₁ := SignerQ.isRO t)
    (fun x => atMost_ask (S := C.TreeSig) (p := Ctx.isTreeRO t) (.ro x)) (Ctx.atMost_hash ..)
    (fun l ans => atMost_ask (S := C.TreeSig) (p := Ctx.isTreeRO t) (.tree l _)) (treeDrafted _ _) (fun _ => rfl)
    (play_ro hA strong _ t) (play_pre hA strong _) _).mono ?_
  have := cost_le C q (qs + qp) t
  simp only [costSim, Nat.one_mul, Nat.zero_add] at this ⊢; omega

theorem tested_QB (hA : C.PreBounded A q qs qp) (strong pk) : C.QB (tested C strong A pk) (counts C q (qs + qp)) := by
  intro t
  simp only [tested, bind_eq, pure_eq]
  exact (simRun_QB hA strong pk t).map _

theorem injAdv_QB (hA : C.PreBounded A q qs qp) (strong) : C.QB (injAdv C strong A) (counts C q (qs + qp)) := by
  intro t
  simp only [injAdv, bind_eq, pure_eq]
  exact bind0 (Ctx.atMost_keyGen _ _) fun kp => (simRun_QB hA strong _ t).map _

theorem sprAdv_ro (hA : C.PreBounded A q qs qp) (t) :
    AtMost (S := C.SprSig) (Ctx.sprTag t) (sprAdv C A) (counts C q (qs + qp) t) := by
  simp only [sprAdv, bind_eq, pure_eq]
  exact bind0 (Ctx.atMost_keyGen _ _) fun kp => (simRun_ro hA true _ t).map _

theorem sprAdv_new (hA : C.PreBounded A q qs qp) : (sprAdv C A).AtMost C.isSprNew (qs + qp) := by
  have hro (x) : AtMost (S := C.SprSig) C.isSprNew (C.sprRO x) 0 := atMost_ask (S := C.SprSig) (p := C.isSprNew) (.ro x)
  simp only [sprAdv, bind_eq, pure_eq]
  refine bind0 (Ctx.atMost_keyGen _ _) fun kp => AtMost.map ?_ _
  simp only [simRun, bind_eq, pure_eq]
  refine AtMost.bind (n := qs + qp) (m := 0) ?_ fun _ => (atMost_lift_zero (S := C.O) hro _).map _
  exact (simulated (S := C.SprSig) (P := fun _ => false) (p₁ := fun _ => false) (cs := 1) hro (never _)
    (fun l ans => atMost_ask (S := C.SprSig) (p := C.isSprNew) (.new l _)) (fun _ _ _ => never _) (fun _ => rfl)
    (never _) (play_pre hA true _) _).mono (by omega)

theorem Count.measure {h : Handler S S' σ} (m : σ → Nat) {p₁ p₂ : S.Q → Bool} (c : Nat)
    (hh : ∀ x s, All (fun r => m r.2 ≤ m s + (if p₁ x then 1 else 0) + (if p₂ x then c else 0)) (h x s))
    {X : Prog S α} {n₁ n₂} (h₁ : AtMost p₁ X n₁) (h₂ : AtMost p₂ X n₂) (s) :
    All (fun r => m r.2 ≤ m s + n₁ + c * n₂) (X.simulate h s) := by
  induction X generalizing n₁ n₂ s with
  | pure a => show m s ≤ _; omega
  | unif n k ih => exact fun i => ih i (h₁ i) (h₂ i) s
  | query x k ih =>
    obtain ⟨a₁, b₁⟩ := atMost_query.1 h₁
    obtain ⟨a₂, b₂⟩ := atMost_query.1 h₂
    refine (hh x s).bind fun r hr => (ih r.1 (b₁ _) (b₂ _) r.2).mono fun y hy => ?_
    have e₁ : (if p₁ x then 1 else 0) + (if p₁ x then n₁ - 1 else n₁) = n₁ := by
      split
      · next e => have := a₁ e; omega
      · omega
    have e₂ : (if p₂ x then c else 0) + c * (if p₂ x then n₂ - 1 else n₂) = c * n₂ := by
      split
      · next e => have := a₂ e; rw [Nat.add_comm, ← Nat.mul_succ]; congr 1; omega
      · omega
    omega

theorem play_guesses (hA : C.PreBounded A q qs qp) (strong pk) :
    All (fun o => o.guesses.length ≤ q .H3) (play C τ strong A pk) := by
  simp only [play, bind_eq, pure_eq]
  refine (Count.measure (S := C.PreSig) (h := serve C pk) (fun b : Book C τ => b.guesses.length) 0 (fun x b => ?_)
    ((hA pk).1 .H3) (never _) {}).bind fun r hr => all_bind.2 (all_of_forall (fun _ => by simpa using hr) _)
  cases x with
  | ro x =>
    intro a
    show (guessOf C x ++ b.guesses).length ≤ _
    by_cases e : x.tag = .H3 <;> simp [guessOf, Ctx.PreQ.isRO, e]
  | pre => exact fun _ => Nat.le_refl _
  | sign msg rho =>
    rw [serve_sign]
    refine all_bind.2 (all_of_forall (fun mu => ?_) _)
    cases b.memo.lookup (mu, rho) with
    | some _ => exact Nat.le_refl _
    | none => exact fun _ _ => Nat.le_refl _
  | fin j msg =>
    rw [serve_fin]; unfold finAll
    cases b.presigs.getD j none with
    | none => exact Nat.le_refl _
    | some _ => exact fun _ _ => Nat.le_refl _

theorem simPlay_log (hA : C.PreBounded A q qs qp) (strong pk t) :
    All (fun r => r.2.1.log.countP (hasTag t) ≤ counts C q (qs + qp) t) (simPlay C strong A pk) := by
  unfold simPlay
  refine (Count.measure (S := SignerSig C (Token C)) (fun s : SimSt C => s.1.log.countP (hasTag t))
    (tg .Hlbl t + costDraft C t) (fun x s => ?_) (play_ro hA strong pk t) (play_pre hA strong pk) _).mono fun r hr => ?_
  · cases x with
    | ro x =>
      have hq := Ctx.all_run_log (ro := ask (S := C.O)) (atMost_ask (S := C.O) (p := hasTag t) x) s.1
      rw [Ctx.run, simulate_ask (S := C.O) (C.logged _) x s.1] at hq
      exact hq.bind fun r hr => hr.1
    | pre =>
      rw [simSigner_pre]
      generalize 2 ^ 32 = n
      refine all_bind.2 (all_of_forall (fun ans => ?_) _)
      refine (Ctx.all_run_log (Ctx.atMost_hash (t := t) ..) _).bind fun l hl => all_bind.2 (all_of_forall (fun o => ?_) _)
      refine (Ctx.all_run_log (simDrafted (t := t) ..) _).bind fun r hr => ?_
      show r.2.log.countP _ ≤ s.1.log.countP _ + 0 + (tg .Hlbl t + costDraft C t)
      have := hl.1; have := hr.1; omega
    | fin _ _ => exact Nat.le_refl _
  · have := cost_le C q (qs + qp) t
    simp only [costSim, List.countP_nil] at this hr; omega

theorem tested_length (hA : C.PreBounded A q qs qp) (strong pk) :
    All (fun l => l.length ≤ 1 + counts C q (qs + qp) .H3 + 7 * counts C q (qs + qp) .H5) (tested C strong A pk) := by
  simp only [tested, bind_eq, pure_eq, simRun_lift, bind_assoc', pure_bind']
  have hg : All (fun r => r.1.guesses.length ≤ counts C q (qs + qp) .H3) (simPlay C strong A pk) :=
    (play_guesses hA strong pk).simulate _ _
  refine (hg.and (simPlay_log hA strong pk .H5)).bind fun r ⟨h3, h5⟩ => all_bind.2 (all_of_forall (fun o => ?_) _)
  have e3 : (gateQueries C r.2).countP (hasTag .H3) = 0 := List.countP_eq_zero.2 fun x hx => by
    have := (List.mem_filter.1 hx).2
    simp only [decide_eq_true_eq] at this
    simp [hasTag, this]
  have e5 : (gateQueries C r.2).countP (hasTag .H5) ≤ r.2.1.log.countP (hasTag .H5) := List.filter_sublist.countP_le
  simp only [all_pure, List.length_append, List.length_cons]
  refine Nat.le_trans (Nat.add_le_add_left (Ctx.candidatesCapped_length _ _) _) ?_
  omega

end Faest.Single
