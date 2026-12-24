import Sylvanite.Proof.Math.Uc.QFTrans
import Sylvanite.Proof.Math.Quantum.AlgCost
/-! The translated context: its prefix and its costs. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure

/-- A program of instruments and coins leaves the oracle's state alone. -/
theorem always_state {Q Y σ α : Type} {R : Q → Type} {RY : Y → Type} [DecidableEq Q]
    [∀ q, Nonempty (R q)] {M : Reg Q} (hash : ∀ q, Comp Y RY (R q)) (g : ∀ y, σ → PMF (RY y × σ))
    {c : Prog R M Y RY α} (h : c.Cost (weight 1 fun _ => 1) 0) (s ψ) :
    Always (c.sim (kstep hash g) s) (fun o _ => o.2 = s) ψ := by
  induction c generalizing ψ with
  | pure a => rfl
  | sample p k ih => exact fun b _ => ih b (h.of_sample b) ψ
  | query x k ih =>
    obtain ⟨h0, hk⟩ := h.of_query
    rcases x with (I | q) | y
    · rw [sim_query, always_bind, kstep, always_map]
      exact .of_forall _ (fun j φ => ih j (by simpa using hk j) φ) _
    all_goals simp [weight] at h0

namespace Foreign
variable {K T Z : Type} {RK : K → Type} {RZ : Z → Type} {A N Ref Key Ld CK : Type}
  {F : Foreign RK T RZ N Ref Key Ld CK} [DecidableEq Ref] [DecidableEq K] [DecidableEq T]
  [DecidableEq Z] [DecidableEq N] [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] [Fintype A]
  [DecidableEq A] [Nonempty A] [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)] [Fintype T] [Fintype N]
  {M : Reg (Q3 K T Z)} {α β ρ : Type} {d : ℕ}

def wPinP : PQ RK A N Ref Key M → ℕ := Sum.elim (fun _ => 0) fun _ => 1

/-- The program without its pins. -/
def unpin (c : PProg RK A N Ref Key M β) :
    Comp (RenQ (Option Key) RK (base A M) A Ref (Finset.univ : Finset (T ⊕ N))) (RenR Key) β :=
  c.subst fun
    | .inl x => ask x
    | .inr _ => pure ()

theorem simE_unpin (X : Ren RK (T ⊕ N) Ref Key) (b) {c : PProg RK A N Ref Key M β}
    (h : c.Cost wPinP 0) (s) : c.simE (stepP X b) s = (unpin c).simE (X.step (closed X) b) s := by
  induction c generalizing s with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun a => ih a (h.of_sample a) s)
  | query x k ih =>
    obtain ⟨h0, hk⟩ := h.of_query
    rcases x with x | l
    · refine congrArg (Comp.bind _) (funext ?_)
      rintro (_ | o)
      · rfl
      · exact ih o.1 (by simpa using hk o.1) o.2
    · simp [wPinP] at h0

theorem cost_unpin {w} {c : PProg RK A N Ref Key M β} {n} (h : c.Cost (Sum.elim w fun _ => 0) n) :
    (unpin c).Cost w n :=
  Cost.subst (by rintro (x | l); exacts [Cost.ask _, .pure _ _]) h

/-- The value from a state and a vector. -/
noncomputable def V (X : Ren RK (T ⊕ N) Ref Key) (b : Bool) (c : PProg RK A N Ref Key M β)
    (f : β → ℝ≥0∞) (s : Log K RK × Ren.Fixed Ref Key) (φ : Vec (Bas RK (base A M))) : ℝ≥0∞ :=
  wp ((c.simE (stepP X b) s).sim (kstep ask (ro (unif fun _ : T ⊕ N => A))) [])
    (out fun o => o.1.elim 0 fun a => f a.1) φ

theorem Laws.val_eq (h : F.Laws d) (b) (c : F.Ctx A M α) (g H₀) : h.val b c g H₀ =
    V (h.ren H₀) b (F.tr H₀ c) (·.elim 0 g) ([], []) (start RK (base A M)) := by
  refine (congrArg (Ex · _) (qrom_run _)).trans ?_
  rw [Sylvanite.out, ex_map]
  exact ex_den ..

theorem V_pre (X : Ren RK (T ⊕ N) Ref Key) (H₀ : ∀ z, RZ z) {k : ρ → PProg RK A N Ref Key M β} {f S}
    {δ : ℝ≥0∞} (hk : ∀ r L φ, rt (V X false (k r) f (L, S) φ) ≤ rt (V X true (k r) f (L, S) φ) + δ * rt (nsq φ))
    (p : Comp (K ⊕ Z) (SumR RK RZ) ρ) (L φ) :
    rt (V X false (readKZ H₀ p >>= k) f (L, S) φ) ≤
      rt (V X true (readKZ H₀ p >>= k) f (L, S) φ) + δ * rt (nsq φ) := by
  induction p generalizing L φ with
  | pure a => exact hk a L φ
  | sample p c ih => exact rt_Ex_le_add p fun a _ => ih a L φ
  | query x c ih =>
    rcases x with x | z
    · have e : ∀ b, V X b (readKZ H₀ (.query (.inl x) c) >>= k) f (L, S) φ =
          wp (((AP.compile (β := Option Key) (M := base A M) (D₂ := Finset.univ) (.ask x) L).run).sim
            (kstep ask (ro (unif fun _ : T ⊕ N => A))) []) (fun o φ => o.1.elim 0 fun a =>
              wp (((readKZ H₀ (c a.1) >>= k).simE (stepP X b) (a.2, S)).sim
                (kstep ask (ro (unif fun _ : T ⊕ N => A))) o.2) (out fun o => o.1.elim 0 fun a => f a.1) φ) φ := by
        intro b
        refine (wp_sim_bind _ (stepP X b (.inl (.inner x)) (L, S)) _ _ _ _).trans ?_
        refine (wp_sim_map ..).trans (congrArg (wp _ · φ) ?_)
        funext o φ
        rcases o with ⟨_ | a, t⟩
        · simp [out]
        · rfl
      rw [e, e]
      refine rt_wp_le_mul (Sub.sim (kstep_sub _ _) _ _) ((always_state _ _ ?_ _ _).mono ?_)
      · simp only [AP.compile]
        split
        · exact .pure _ _
        · rw [CProg.run, subst_map]
          refine Cost.map ?_ _
          split_ifs
          · rw [cop, subst_ask]; exact Cost.query' (n := 0) (fun _ => .pure _ _) le_rfl
          · rw [subst_map]; exact (Cost.coin ..).map _
      · rintro ⟨_ | a, t⟩ φ rfl
        · simp [rt_zero]
        · exact ih a.1 a.2 φ
    · exact ih _ L φ

theorem tr_ctx (H₀ : ∀ z, RZ z) (pre : Comp (K ⊕ Z) (SumR RK RZ) ρ) (hon) (G : ρ → F.Ctx A M α) :
    F.tr H₀ (F.ctx pre hon G) = readKZ H₀ pre >>= fun r =>
      .query (.inr (hon r)) fun _ => F.tr H₀ (G r) ((hon r).map (·, none) ++ []) := by
  induction pre with
  | pure a => rfl
  | sample p c ih => exact congrArg (Comp.sample p) (funext ih)
  | query x c ih =>
    rcases x with x | z
    · exact congrArg (Comp.query _) (funext ih)
    · exact ih _

theorem cost_readKZ {w : PQ RK A N Ref Key M → ℕ} {a} (hw : ∀ c, w (.inl (.inner c)) ≤ a)
    (H₀ : ∀ z, RZ z) {p : Comp (K ⊕ Z) (SumR RK RZ) β} {n} (h : p.QBound n) :
    (readKZ H₀ p).Cost w (a * n) :=
  Cost.subst (by
    rintro (c | z)
    · exact (Cost.ask _).mono (by simpa using hw c)
    · exact .pure _ _) (h.smul a)

/-- The cost of one translated call, for a weight that counts queries `a`, reads of `K` `i`,
reads of `T` `o` and pins `p`. -/
theorem cost_trStep {cl} (hl : ∀ l, (F.load l).QBound cl) {w : PQ RK A N Ref Key M → ℕ} {a i o p}
    (h₁ : ∀ I, w (.inl (.act I)) = 0) (h₂ : ∀ m, w (.inl (.query m)) ≤ a)
    (h₃ : ∀ c, w (.inl (.inner c)) ≤ i) (hi : i ≤ a) (h₄ : ∀ e, w (.inl (.meas e)) = 0)
    (h₅ : ∀ r, w (.inl (.fix r)) = 0) (h₆ : ∀ q, w (.inl (.outer q)) ≤ o) (h₇ : ∀ l, w (.inr l) ≤ p)
    (H₀) (x) (s) : (F.trStep (M := M) H₀ x s).Cost w
      (a * wHash x + i * cl * wLoad x + o * wOut x + p * wPin x) := by
  have ask' : ∀ x n, w (.inl x) ≤ n → (ren x).Cost w n := fun x n h => (Cost.ask _).mono h
  rcases x with (I | q) | ((c | t | z) | (l | l)) | n <;>
    simp only [trStep, wHash, wLoad, wOut, wPin, mul_zero, mul_one, add_zero, zero_add]
  · exact (ask' _ _ (h₁ _).le).map _
  · exact (ask' _ _ (h₂ _)).map _
  · exact (ask' _ _ ((h₃ _).trans hi)).map _
  · exact (ask' _ _ (h₂ _)).bind (m := 0) fun _ => (ask' _ _ (h₁ _).le).map _
  · exact .pure _ _
  · exact ((Cost.ask _).mono (h₇ _)).map _
  · refine (cost_readKZ h₃ H₀ (hl l)).bind (m := 0) ?_
    rintro (_ | ⟨ck, e⟩)
    · exact .pure _ _
    · dsimp only
      split_ifs
      · exact .pure _ _
      · refine (ask' _ _ (h₄ _).le).bind (m := 0) fun k => ?_
        split_ifs
        exacts [(ask' _ _ (h₅ _).le).map _, .pure _ _]
  · split
    · exact .pure _ _
    · split
      exacts [.pure _ _, (ask' _ _ (h₆ _)).map _]

theorem cost_tr {w : PQ RK A N Ref Key M → ℕ} {a i o p : ℕ} {H₀}
    (hs : ∀ x s, (F.trStep (M := M) H₀ x s).Cost w (a * wHash x + i * wLoad x + o * wOut x + p * wPin x))
    {c : F.Ctx A M α} {q n nO} (hp : c.Cost wPin 0) (hq : c.Cost wHash q) (hn : c.Cost wLoad n)
    (ho : c.Cost wOut nO) (s) : (F.tr H₀ c s).Cost w (a * q + i * n + o * nO) := by
  simpa [tr] using (Cost.simE hs ((((hq.smul a).add (hn.smul i)).add (ho.smul o)).add (hp.smul p)) s).map
    (Option.map Prod.fst)

/-- The form of the renaming theorem that is used. -/
def ConjFrom (X : Ren RK (T ⊕ N) Ref Key) (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (M : Reg (Q3 K T Z)) (rel : K → Prop) (e : ℝ≥0∞) : Prop :=
  ∀ (β : Type) (c : Comp (RenQ (Option Key) RK (base A M) A Ref (Finset.univ : Finset (T ⊕ N))) (RenR Key) β)
    (TK TQ : ℕ), c.Cost (RenQ.wK rel) TK → c.Cost RenQ.wQ TQ → ∀ g : β → ℝ≥0∞, (∀ a, g a ≤ 1) →
    ∀ s φ, rt (wp ((c.simE (X.step (closed X) false) s).sim (kstep ask (ro (unif fun _ : T ⊕ N => A))) [])
        (out fun o => o.1.elim 0 fun a => g a.1) φ) ≤
      rt (wp ((c.simE (X.step (closed X) true) s).sim (kstep ask (ro (unif fun _ : T ⊕ N => A))) [])
        (out fun o => o.1.elim 0 fun a => g a.1) φ) + TK * (8 * rt (2 * (TQ * e))) * rt (nsq φ)

/-- The cost of renaming, in amplitude. -/
noncomputable def dRen (cl : ℕ) (e : ℝ≥0∞) (q n nO : ℕ) : ℝ≥0∞ :=
  (q + cl * n : ℕ) * (8 * rt (2 * ((q + nO : ℕ) * e)))

theorem Laws.mid (h : F.Laws d) {cl} (hl : ∀ l, (F.load l).QBound cl) {rel e H₀}
    (hc : ConjFrom (h.ren H₀) A M rel e) (pre : Comp (K ⊕ Z) (SumR RK RZ) ρ) (hon)
    {G : ρ → F.Ctx A M α} {q n nO} (hp : ∀ r, (G r).Cost wPin 0) (hq : ∀ r, (G r).Cost wHash q)
    (hn : ∀ r, (G r).Cost wLoad n) (ho : ∀ r, (G r).Cost wOut nO) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    rt (h.val false (F.ctx pre hon G) g H₀) ≤ rt (h.val true (F.ctx pre hon G) g H₀) + dRen cl e q n nO := by
  classical
  rw [h.val_eq, h.val_eq, tr_ctx]
  refine (V_pre (δ := dRen cl e q n nO) _ H₀ (fun r L φ => ?_) pre [] _).trans
    (by rw [nsq_start, rt_one, mul_one])
  have c0 := fun s => cost_tr (cost_trStep (w := wPinP) (a := 0) (i := 0) (o := 0) (p := 1) hl
    (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) le_rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => le_rfl) (fun _ => le_rfl) H₀) (hp r) (hq r) (hn r) (ho r) s
  have c1 := fun s => cost_tr (cost_trStep (w := Sum.elim (RenQ.wK rel) fun _ => 0) (a := 1) (i := 1)
    (o := 0) (p := 0) hl (fun _ => rfl) (fun _ => by simp only [Sum.elim_inl, RenQ.wK]; split_ifs <;> simp)
    (fun _ => by simp only [Sum.elim_inl, RenQ.wK]; split_ifs <;> simp) le_rfl (fun _ => rfl)
    (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) H₀) (hp r) (hq r) (hn r) (ho r) s
  have c2 := fun s => cost_tr (cost_trStep (w := Sum.elim RenQ.wQ fun _ => 0) (a := 1) (i := 0)
    (o := 1) (p := 0) hl (fun _ => rfl) (fun _ => by simp only [Sum.elim_inl, RenQ.wQ]; split_ifs <;> simp)
    (fun _ => le_rfl) zero_le_one (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) H₀)
    (hp r) (hq r) (hn r) (ho r) s
  simp only [zero_mul, one_mul, add_zero] at c0 c1 c2
  have e : ∀ b, V (h.ren H₀) b (.query (.inr (hon r)) fun _ => F.tr H₀ (G r) ((hon r).map (·, none) ++ []))
      (·.elim 0 g) (L, []) φ = V (h.ren H₀) b (F.tr H₀ (G r) ((hon r).map (·, none) ++ []))
      (·.elim 0 g) (L, (hon r).map (·, none) ++ []) φ := fun _ => rfl
  rw [e, e, V, V, simE_unpin _ _ (c0 _), simE_unpin _ _ (c0 _)]
  exact hc _ _ _ _ (cost_unpin (c1 _)) (cost_unpin (c2 _)) (·.elim 0 g) (by rintro (_ | a) <;> simp [hg]) _ _

end Foreign
end Sylvanite.Quantum
