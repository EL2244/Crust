import Sylvanite.Proof.Math.Quantum.G9Defs
import Sylvanite.Proof.Math.Quantum.HideLink
import Sylvanite.Proof.Math.Protocol.Omu.Hybrid
import Sylvanite.Proof.Math.Sample.Small
/-! The game on one table, with the hashes of the key read first. -/
open ENNReal
namespace Sylvanite.Suite.G9
open Quantum Params
open Sylvanite.Comp hiding pure
open Hidden (fill show_ Cons)
variable {S : Suite} {M : Reg S.Q} {A : S.WAdv M} {qH qE qV : ℕ}

/-- No entry for the tag, input, check and final hashes. -/
def Fresh₀ (L : Log S.Q S.R) : Prop :=
  ∀ e ∈ L, ∀ q, e.1 = .inl q → (∃ s, q = .expA s) ∨ ∃ pk π, q = .kid pk π

section Den
variable {Q Y Y' Y'' σ α β : Type} {R : Q → Type} {RY : Y → Type} {RY' : Y' → Type}
  {RY'' : Y'' → Type} {M : Reg Q} [DecidableEq Q] [∀ q, Nonempty (R q)]

theorem inProg_sim (hash : ∀ q, Comp Y RY (R q)) (p : Comp Y RY α) (ψ : Ket M.W) :
    (inProg (M := M) p).sim (step hash) ψ = (·, ψ) <$> p := by
  induction p with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem readAll_subst (hash : ∀ q, Comp Y RY (R q)) (g : ∀ y, Comp Y' RY' (RY y)) (l : List Q) :
    (readAll hash l).subst g = readAll (fun q => (hash q).subst g) l := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [readAll, ih]

theorem den_subst (hash : ∀ q, Comp Y' RY' (R q)) (g : ∀ y, Comp Y'' RY'' (RY' y))
    (k : ∀ y, σ → Comp Y' RY' (RY y × σ)) (fin : α × σ → Comp Y' RY' β) (c : Prog R M Y RY α)
    (s : σ) (ψ : Ket M.W) :
    (Prod.fst <$> (c.sim (under k) s >>= fun o => inProg (fin o)).sim (step hash) ψ).subst g =
      (Prod.fst <$> (c.sim (under fun y s => (k y s).subst g) s).sim
        (step fun q => (hash q).subst g) ψ) >>= fun o => (fin o).subst g := by
  induction c generalizing s ψ with
  | pure a => simp [inProg_sim]
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s ψ)
  | query x f ih =>
    simp only [Comp.sim_query, map_bind, Comp.sim_bind, bind_assoc, subst_bind,
      bind_map_left, inProg_sim, Functor.map_map, id_map'] at ih ⊢
    rcases x with (I | q) | y
    · simp [step, under, ih]
    · simp [step, under, readAll_subst, ih]
    · simp [under, inProg_sim, ih]
end Den

theorem eval_keepR {α : Type} (G : S.SymQ → S.P.Mu) (c : S.SymM α) (L : S.Logs) :
    ((Prod.fst <$> c.sim (keepR S.rom) L : S.Sym α).eval fun q => (G q : S.P.F)) =
      ((c.subst (fixG G)).run S.rom L).map Prod.fst := by
  rw [eval_map, eval_sim, run_subst]
  congr 2
  funext q t
  rcases q with q | q <;> simp [keepR, fixG, PMF.pure_map]

/-- The three tables as one. -/
def join (L : S.Logs) : Log S.Q S.R :=
  L.1.map (fun e => ⟨.inl e.1, e.2⟩) ++ (L.2.1.map (fun e => ⟨.inr (.inl e.1), e.2⟩) ++
    L.2.2.map fun e => ⟨.inr (.inr e.1), e.2⟩)

theorem join_split (L : S.Logs) :
    ((join L).left, (join L).right.left, (join L).right.right) = L := by
  obtain ⟨a, b, c⟩ := L
  induction a with
  | cons e a ih => simpa [join, Log.left, Log.right] using ih
  | nil =>
    induction b with
    | cons e b ih => simpa [join, Log.left, Log.right] using ih
    | nil =>
      induction c with
      | cons e c ih => simpa [join, Log.left, Log.right] using ih
      | nil => rfl

theorem run_rom {α : Type} (c : S.M α) (L : S.Logs) :
    (c.run S.rom L).map Prod.fst = Sylvanite.out (unif S.R) c (join L) := by
  have h := run_ro_split₃ (unif S.R) c (join L)
  rw [join_split] at h
  have e : S.rom = prodH (ro fun q => unif S.R (.inl q))
      (prodH (ro fun q => unif S.R (.inr (.inl q))) (ro fun q => unif S.R (.inr (.inr q)))) := by
    funext q t
    rcases q with q | q | q <;> rfl
  rw [e, ← h, PMF.map_comp]
  rfl

theorem sym_eq (A : S.WAdv M) (k : S.Pub) {L : S.Logs} (hL : FreshH L) :
    ∃ L₀, Fresh₀ L₀ ∧ ∀ G : S.SymQ → S.P.Mu, ((A.play.sym k L).eval fun q => (G q : S.P.F)) =
      Sylvanite.out (unif S.R) (den ask (runG G A k) >>= final G k.kid) L₀ := by
  classical
  refine ⟨join L, fun e he q hq => ?_, fun G => ?_⟩
  · simp only [join, List.mem_append, List.mem_map] at he
    rcases he with ⟨x, hx, rfl⟩ | ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩
    · cases hq; exact hL x hx
    · cases hq
    · cases hq
  · rw [After.sym, eval_keepR, run_rom]
    congr 1
    have e : A.play k = (A k).sim (under (witServer k)) ⟨fun _ => 0, fun _ _ => none⟩ >>= fun o =>
        inProg (match o.1 with
          | none => pure false
          | some fg => if S.OneMore o.2.cnt fg then
            allC (fg.2.map fun io => checkMS k.kid fg.1 io.1 io.2) else pure false) := by
      refine congrArg _ (funext ?_)
      rintro ⟨_ | fg, s⟩
      · rfl
      · dsimp only; split_ifs <;> rfl
    rw [e, den, den_subst]
    refine congrArg _ (funext ?_)
    rintro ⟨_ | fg, s⟩
    · rfl
    · simp only [final]; split_ifs <;> rfl

/-- A finite family of fresh answers may be entered in the table first. -/
theorem out_prefill {Q I α : Type} {R : Q → Type} [DecidableEq Q] [Fintype I] [DecidableEq I]
    [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (e : I → Q) (he : Function.Injective e)
    (T : (∀ i, R (e i)) → Log Q R) (h₁ : ∀ v i, (T v).get (e i) = some (v i))
    (h₂ : ∀ v q, (∀ i, e i ≠ q) → (T v).get q = none) (c : Comp Q R α) (L : Log Q R)
    (hL : ∀ i, L.get (e i) = none) :
    Sylvanite.out (unif R) c L = (PMF.uniformOfFintype (∀ i, R (e i))).bind fun v =>
      Sylvanite.out (unif R) c (T v ++ L) := by
  rw [Sylvanite.out, run_tape e he (fun v => (T v).get) h₁ h₂ c L hL]
  refine congrArg _ (funext fun v => ?_)
  refine run_fst_eq (fun L L' => Log.Same L' (T v ++ L)) (fun q L L' h => ?_) c fun _ => rfl
  have hq := (h q).trans (Hide.get_append _ _ q)
  unfold roTape
  cases ht : (T v).get q with
  | some r =>
    rw [ht] at hq
    rw [ro_of_some _ hq]
    exact .pure ⟨rfl, h⟩
  | none =>
    rw [ht, Option.none_or] at hq
    cases hl : L.get q with
    | some r => rw [ro_of_some _ hl, ro_of_some _ (hq.trans hl)]; exact .pure ⟨rfl, h⟩
    | none =>
      rw [ro_of_none _ hl, ro_of_none _ (hq.trans hl)]
      refine .of_map _ _ _ fun r _ => ⟨rfl, fun x => ?_⟩
      rw [Hide.get_append]
      by_cases ex : x = q
      · subst ex; simp [ht]
      · rw [Log.get_cons_ne ex, Log.get_cons_ne ex, h x, Hide.get_append]

theorem Fresh₀.get {L : Log S.Q S.R} (hL : Fresh₀ L) {q : S.HQ} (h₁ : ∀ s, q ≠ .expA s)
    (h₂ : ∀ pk π, q ≠ .kid pk π) : L.get (.inl q) = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e =>
    (hL _ (Log.mem_of_get e) q rfl).elim (fun ⟨s, h⟩ => h₁ s h) fun ⟨a, b, h⟩ => h₂ a b h

theorem baseQ_inj (kid : S.H.Kid) : Function.Injective (baseQ kid) := by
  rintro (t | ⟨t, i⟩) (t' | ⟨t', i'⟩) h <;> simp_all

theorem Base.mem_tab {kid : S.H.Kid} (b : Base kid) {x} :
    x ∈ b.tab ↔ ∃ i, x = ⟨baseQ kid i, b i⟩ := by
  simp [Base.tab, eq_comm]

theorem Base.get_tab {kid : S.H.Kid} (b : Base kid) (i) : b.tab.get (baseQ kid i) = some (b i) := by
  refine Log.get_of_mem ?_ (b.mem_tab.2 ⟨i, rfl⟩)
  rw [List.NodupKeys, List.keys, Base.tab, List.map_map]
  exact (Finset.nodup_toList _).map (baseQ_inj kid)

theorem Base.get_tab_none {kid : S.H.Kid} (b : Base kid) {q} (h : ∀ i, baseQ kid i ≠ q) :
    b.tab.get q = none := Option.eq_none_iff_forall_ne_some.2 fun _ e => by
  obtain ⟨i, hi⟩ := b.mem_tab.1 (Log.mem_of_get e)
  exact h i (congrArg Sigma.fst hi).symm

/-- The table of symbols and outputs. -/
def mkΩ (G : S.SymQ → S.P.Mu) (z : S.H.Tag × S.H.Input → S.H.Out) : Ω S
  | .inl q => G q
  | .inr p => z p

theorem ex_Ω (f : Ω S → ℝ≥0∞) : Ex (PMF.uniformOfFintype (Ω S)) f =
    Ex (PMF.uniformOfFintype _) fun G => Ex (PMF.uniformOfFintype _) fun z => f (mkΩ G z) := by
  let e : (S.SymQ → S.P.Mu) × (S.H.Tag × S.H.Input → S.H.Out) ≃ Ω S :=
    { toFun := fun x => mkΩ x.1 x.2, invFun := fun ω => (syms ω, fun p => ω (.inr p))
      left_inv := fun _ => rfl, right_inv := fun ω => by funext j; cases j <;> rfl }
  rw [← Sample.uniform_map_equiv e, ex_map]
  simp only [Ex, PMF.uniformOfFintype_apply, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left,
    Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
  rw [ENNReal.mul_inv (by simp) (by simp)]
  rfl

theorem prefill {α : Type} (kid : S.H.Kid) (c : (S.SymQ → S.P.Mu) → S.M α) {L : Log S.Q S.R}
    (hL : Fresh₀ L) (E : α → Prop) :
    (Ex (PMF.uniformOfFintype _) fun G => Pr (Sylvanite.out (unif S.R) (c G) L) E) =
      Ex (PMF.uniformOfFintype (Base kid)) fun b => Ex (PMF.uniformOfFintype (Ω S)) fun ω =>
        Pr (Sylvanite.out (unif S.R) (c (syms ω)) ((st₀ b).all ω ++ (b.tab ++ L))) E := by
  simp only [ex_Ω]
  rw [Hidden.ex_comm]
  refine congrArg _ (funext fun G => ?_)
  rw [out_prefill (baseQ kid) (baseQ_inj kid) Base.tab Base.get_tab (fun b _ => Base.get_tab_none b) _ L
    (by rintro (t | p) <;> exact hL.get (by simp) (by simp)), pr_bind_ex]
  refine congrArg _ (funext fun (b : Base kid) => ?_)
  rw [out_prefill (R := S.R)
    (fun p : S.H.Tag × S.H.Input => .inl (.h2 kid p.1 p.2 (G (b.pt p) : S.P.Mu)))
    (fun p p' h => by simp only [Sum.inl.injEq, HQ.h2.injEq] at h; exact Prod.ext h.2.1 h.2.2.1)
    (fun z => (st₀ b).all (mkΩ G z)) (fun z p => Hide.get_all.2 ⟨.inl p, _, rfl, rfl⟩)
    (fun z q h => Option.eq_none_iff_forall_ne_some.2 fun r e => ?_) _ _ fun p => ?_, pr_bind_ex]
  · rfl
  · obtain ⟨p | p, a, ha, e⟩ := Hide.get_all.1 e
    · cases ha; exact h p (congrArg Sigma.fst e)
    · cases ha
  · rw [Hide.get_append, b.get_tab_none (by rintro (t | p) <;> simp), hL.get (by simp) (by simp)]
    rfl

theorem cost_playH (hl : Folds S) (k : S.Pub) (b : Base k.kid) {a n m : ℕ} {w : (hide b).X → ℕ}
    {v : S.Q ⊕ S.WitQ → ℕ} (hA : (A k).Cost (weight a v) n)
    (h : ∀ q s, (srvH hl k b q s).Cost w (v q)) (h' : ∀ fg, (lastBet b fg).Cost w m) :
    (playH hl A k b).Cost (weight a w) (n + m) := by
  have lift : ∀ {α n} {p : HM b α}, p.Cost w n → (inProg (R := S.R) (M := M) p).Cost (weight a w) n :=
    fun hp => hp.liftR
  refine (hA.sim (fun x s => ?_) _).bind fun o => lift (h' _)
  rcases x with (I | q) | y
  exacts [(Cost.ask _).map _, (Cost.ask _).map _, lift (h y s)]

theorem cost_srvH (hl : Folds S) (k : S.Pub) (b : Base k.kid) {w : (hide b).X → ℕ}
    {v : S.Q ⊕ S.WitQ → ℕ} (h₀ : ∀ A h, w (.reveal A h) = 0) (h₁ : ∀ q, w (.ask q) ≤ v (.inl q))
    (h₂ : S.P.nChk ≠ 0 → ∀ k x t c u, w (.hide k x) ≤ v (.inr (.eval t c u)))
    (h₃ : ∀ φ t i o, w (.bet φ) ≤ v (.inr (.check t i o))) (q s) :
    (srvH hl k b q s).Cost w (v q) := by
  have rev : ∀ h A, (reveal b h A).Cost w 0 := fun _ _ => (Cost.ask _).mono (h₀ _ _).le
  rcases q with q | ⟨t, c, u⟩ | ⟨t, i, o⟩
  · exact ((Cost.ask _).mono (h₁ q)).map _
  · simp only [srvH]
    split
    · exact .pure _ _
    split_ifs with h hc
    · exact (rev _ _).bind' (m := 0) (fun _ => .pure _ _) (by simp)
    · refine (rev _ _).bind' (fun _ => Cost.map ?_ _) (zero_add _).le
      cases s.2 t c
      exacts [(Cost.ask _).mono (h₂ hc _ _ _ _ _), .pure _ _]
    · exact .pure _ _
  · simp only [srvH]
    split_ifs
    · exact .pure _ _
    refine (rev _ _).bind' (fun ρ => ?_) (zero_add _).le
    split
    exacts [.pure _ _, ((Cost.ask _).mono (h₃ _ _ _ _)).map _]

theorem cost_lastBet {kid : S.H.Kid} (b : Base kid) {w : (hide b).X → ℕ} {m : ℕ}
    (h₀ : ∀ A h, w (.reveal A h) = 0) (h₃ : ∀ φ, w (.bet φ) ≤ m) (fg) :
    (lastBet b fg).Cost w m := by
  refine ((Cost.ask _).mono (h₀ _ _).le).bind' (fun ρ => ?_) (zero_add _).le
  split
  exacts [(Cost.ask _).mono (h₃ _), .pure _ _]

variable (hl : Folds S) (hA : A.Bounded qH qE qV) (k : S.Pub) (b : Base k.kid)
include hA
theorem cost_hide : (playH hl A k b).Cost (weight 0 (hide b).wHide)
    (if S.P.nChk = 0 then 0 else qE) := by
  split_ifs with h
  · exact cost_playH (m := 0) (v := fun _ => 0) hl k b
      ((Cost.zero _).mono_weight (by rintro ((_ | _) | _) <;> rfl)) (cost_srvH hl k b
      (fun _ _ => rfl) (fun _ => le_rfl) (fun e => absurd h e) fun _ _ _ _ => le_rfl)
      (cost_lastBet b (fun _ _ => rfl) fun _ => le_rfl)
  · exact cost_playH (m := 0) hl k b (hA k).2.1 (cost_srvH hl k b (fun _ _ => rfl)
      (fun _ => le_rfl) (fun _ _ _ _ _ _ => le_rfl) fun _ _ _ _ => le_rfl)
      (cost_lastBet b (fun _ _ => rfl) fun _ => le_rfl)

theorem cost_bet : (playH hl A k b).Cost (weight 0 (hide b).wBet) (qV + 1) :=
  cost_playH hl k b (hA k).2.2 (cost_srvH hl k b (fun _ _ => rfl) (fun _ => le_rfl)
    (fun _ _ _ _ _ _ => le_rfl) fun _ _ _ _ => le_rfl)
    (cost_lastBet b (fun _ _ => rfl) fun _ => le_rfl)

end Sylvanite.Suite.G9
