import Frm.GameSecEx
namespace Frm.Sec
open Skel Skel.Prog Skel.Dist Comp Classical Arith
variable {In HX HY X : Type}

section
/-- A table of independent values from U, one for each input in u. -/
noncomputable def table (U : Dist X) (x0 : X) (u : List In) (HX HY : Type) : Alg (In → X) Unit In X HX HY :=
  ⟨prodF (fun _ => U) (fun _ => x0) u, fun _ => (), fun k m => .ret (k m)⟩

variable (U : Dist X) (x0 : X) (u : List In) (uY : List HY)
noncomputable def val (T : Prog (HX ⊕ In ⊕ In) (HY ⊕ X ⊕ X) Bool) (k : In → X) (b : Bool) (l : List In) (c : Option (In × X))
    (τ : Table HX HY) : Rat :=
  (T.run (lo (prf (table U x0 u HX HY) U) k b (table U x0 u HX HY) uY) ((l, c), τ)).E fun r =>
    ind (r.1 && !decide ((prf (table U x0 u HX HY) U).Void r.2.1.2 (· ∈ r.2.1.1)))
variable {U x0 u uY} {k k' : In → X} {b b' : Bool} {l : List In} {c : Option (In × X)} {τ : Table HX HY}
  {n : HY ⊕ X ⊕ X → Prog (HX ⊕ In ⊕ In) (HY ⊕ X ⊕ X) Bool}
theorem val_coin {β : Type} (d : Dist β) (n) : val U x0 u uY (.coin d n) k b l c τ = d.E fun x => val U x0 u uY (n x) k b l c τ :=
  E_coin _ _ _ _ _
theorem val_hash (x) : val U x0 u uY (.ask (.inl x) n) k b l c τ = (lazy uY τ x).E fun r => val U x0 u uY (n (.inl r.1)) k b l c r.2 := by
  simp only [val, E_ask, lo, E_wrap, oracles, E_run_map, E_call]
theorem val_eval (m) : val U x0 u uY (.ask (.inr (.inl m)) n) k b l c τ = val U x0 u uY (n (.inr (.inl (k m)))) k b (m :: l) c τ := by
  simp only [val, E_ask, lo, E_wrap, oracles, E_run_map, table, E_ret]
theorem val_late (q z) : val U x0 u uY (.ask (.inr (.inr q)) n) k b l (some z) τ = val U x0 u uY (n (.inr (.inr z.2))) k b l (some z) τ := by
  simp only [val, E_ask, lo, E_wrap, oracles, E_run_map, Sec.once, E_ret]
theorem val_true (q) : val U x0 u uY (.ask (.inr (.inr q)) n) k true l none τ =
    val U x0 u uY (n (.inr (.inr (k q)))) k true l (some (q, k q)) τ := by
  simp only [val, E_ask, lo, E_wrap, oracles, E_run_map, Sec.once, prf, table, if_true, E_ret]
theorem val_false (q) : val U x0 u uY (.ask (.inr (.inr q)) n) k false l none τ =
    U.E fun y => val U x0 u uY (n (.inr (.inr y))) k false l (some (q, y)) τ := by
  simp only [val, E_ask, lo, E_wrap, oracles, E_run_map, Sec.once, prf, Bool.false_eq_true, if_false, E_coin, E_ret]

theorem val_dead {q y} (T : Prog (HX ⊕ In ⊕ In) (HY ⊕ X ⊕ X) Bool) : ∀ l τ, q ∈ l → val U x0 u uY T k b l (some (q, y)) τ = 0 := by
  induction T with
  | ret x => intro l τ h; rw [val, E_ret, decide_eq_true ⟨q, y, q, rfl, rfl, h⟩]; simp
  | coin d n ih => intro l τ h; rw [val_coin, E_congr _ fun x => ih x l τ h, E_zero]
  | ask a n ih =>
    intro l τ h
    rcases a with x | m | a
    · simp only [val_hash, ih _ l _ h, E_zero]
    · rw [val_eval, ih _ _ _ (List.mem_cons_of_mem _ h)]
    · rw [val_late, ih _ _ _ h]
theorem val_after {q y} (h : ∀ m, m ≠ q → k m = k' m) (T : Prog (HX ⊕ In ⊕ In) (HY ⊕ X ⊕ X) Bool) :
    ∀ l τ, val U x0 u uY T k b l (some (q, y)) τ = val U x0 u uY T k' b' l (some (q, y)) τ := by
  induction T with
  | ret x => exact fun _ _ => rfl
  | coin d n ih => intro l τ; simp only [val_coin, ih]
  | ask a n ih =>
    intro l τ
    rcases a with x | m | a
    · simp only [val_hash, ih]
    · rw [val_eval, val_eval]
      by_cases e : m = q
      · rw [val_dead _ _ _ (e ▸ List.mem_cons_self), val_dead _ _ _ (e ▸ List.mem_cons_self)]
      · rw [h m e, ih]
    · simp only [val_late, ih]
theorem resample (hU : U.mass = 1) (hn : u.Nodup) {q : In} (hq : q ∈ u) (G : (In → X) → Rat) :
    (prodF (fun _ => U) (fun _ => x0) u).E G = (prodF (fun _ => U) (fun _ => x0) u).E fun k => U.E fun y => G (setAt k q y) := by
  rw [prodF_extract _ _ hn hq x0, prodF_extract _ _ hn hq x0 fun k => U.E fun y => G (setAt k q y)]
  simp only [setAt_setAt, E_const, hU, Rat.one_mul]
  exact E_comm _ _ _

/-- **The game of pseudorandomness is met with a useful oracle**: for a table of independent values every adversary has the
advantage 0, though it may read each other entry. -/
theorem table_hides [FinT X] (hU : U.mass = 1) (hn : u.Nodup) (hm : ∀ m, m ∈ u) (B) :
    (prf (table U x0 u HX HY) U).single (table U x0 u HX HY) uY B true =
      (prf (table U x0 u HX HY) U).single (table U x0 u HX HY) uY B false := by
  let D := prodF (fun _ => U) (fun _ => x0) u
  have before : ∀ (T : Prog (HX ⊕ In ⊕ In) (HY ⊕ X ⊕ X) Bool) l τ (w : (In → X) → Rat),
      (∀ k k', (∀ m ∈ l, k m = k' m) → w k = w k') →
      D.E (fun k => w k * val U x0 u uY T k true l none τ) = D.E fun k => w k * val U x0 u uY T k false l none τ := fun T => by
    induction T with
    | ret x => exact fun _ _ _ _ => rfl
    | coin d n ih =>
      intro l τ w h
      simp only [val_coin, ← E_mul_left]; rw [E_comm, E_comm D]; exact E_congr _ fun x => ih x l τ w h
    | ask a n ih =>
      intro l τ w h
      rcases a with x | m | q
      · simp only [val_hash, ← E_mul_left]; rw [E_comm, E_comm D]; exact E_congr _ fun r => ih _ l r.2 w h
      · have s : ∀ b k, w k * val U x0 u uY (.ask (.inr (.inl m)) n) k b l none τ = Skel.lsum (univ X) fun o =>
            (if k m = o then w k else 0) * val U x0 u uY (n (.inr (.inl o))) k b (m :: l) none τ := fun b k => by
          rw [val_eval, ← lsum_ite_eq nodup_univ (mem_univ (k m)) fun o => w k * val U x0 u uY (n (.inr (.inl o))) k b (m :: l) none τ]
          exact Skel.lsum_congr fun o _ => by split <;> simp
        simp only [s, E_lsum]
        exact Skel.lsum_congr fun o _ => ih _ _ τ _ fun k k' e => by
          rw [e m List.mem_cons_self, h k k' fun x hx => e x (List.mem_cons_of_mem _ hx)]
      · simp only [val_true, val_false]
        by_cases e : q ∈ l
        · simp only [val_dead _ l τ e, E_zero]
        · rw [resample hU hn (hm q)]
          refine E_congr _ fun k => ?_
          rw [← E_mul_left]
          refine E_congr _ fun y => ?_
          rw [setAt_self, h _ k fun m a => setAt_ne _ _ fun x : m = q => e (x ▸ a), val_after (k' := k) (b' := false) fun m a => setAt_ne _ _ a]
  have e : ∀ b, (prf (table U x0 u HX HY) U).single (table U x0 u HX HY) uY B b = D.E fun k => 1 * val U x0 u uY (B ()) k b [] none [] :=
    fun b => E_congr _ fun k => (Comp.E_out _ ⟨Table HX HY, .pure [], lazy uY⟩ _).trans ((E_pure _ _).trans ((E_run_map _ _ _ _ _).trans
      ((E_run_via ((prf (table U x0 u HX HY) U).oracles (table U x0 u HX HY) k b) (lazy uY) (B ()) ([], none) []
        fun r => ind (r.1 && !decide ((prf (table U x0 u HX HY) U).Void r.2.1.2 (· ∈ r.2.1.1)))).trans (Rat.one_mul _).symm)))
  rw [e, e]; exact before _ _ _ _ fun _ _ _ => rfl

end

variable {Pt Pb K Out Q Y M : Type} (G : Sec K In Q Y HX HY) (F : Alg K Pb In Out HX HY) (uY : List HY)
/-- **The single-party game, from both sides.** The adversary that evaluates m, before or after the challenge, and outputs true counts
exactly if m is not bad for the challenge. -/
theorem single_pin {f : K → In → Out} (hF : ∀ k m, F.eval k m = .ret (f k m)) (q : Q) (m : In) (b : Bool) :
    let v := F.gen.E fun k => ((G.chal k b q).run (lazy uY) []).Pr fun r => decide (¬ G.bad q r.1 m)
    G.single F uY (fun _ => .ask (.inr (.inr q)) fun _ => .ask (.inr (.inl m)) fun _ => .ret true) b = v ∧
    G.single F uY (fun _ => .ask (.inr (.inl m)) fun _ => .ask (.inr (.inr q)) fun _ => .ret true) b = v := by
  refine ⟨E_congr _ fun k => ?_, E_congr _ fun k => ?_⟩ <;>
  · refine (Comp.E_out _ ⟨Table HX HY, .pure [], lazy uY⟩ _).trans ((E_pure _ _).trans ?_)
    simp only [E_run_map, via, oracles, hF, Sec.once, E_run_bind, E_ret, Pr]
    exact E_congr _ fun r => by simp [Void, and_assoc]
/-- **The game against a system, from both sides.** On the oracle, the adversary that has an approval a given, before or after the
challenge, and outputs true counts exactly if no bad input is accepted. -/
theorem real_pin (P : Pol Pt) (once : Bool) (q : Q) (a : Appr Pt In) (b : Bool) :
    let v := F.gen.E fun k => ((G.chal k b q).run (lazy uY) []).Pr fun r => decide (¬ ∃ m, G.bad q r.1 m ∧ P.Signed once [a] m)
    let R := fun k => (F.at k).res P once uY
    G.real P once F.gen R (.ask (.inr (.inl (.chal q))) fun _ => .ask (.inl (.approve a)) fun _ => .ret true) b = v ∧
    G.real P once F.gen R (.ask (.inl (.approve a)) fun _ => .ask (.inr (.inl (.chal q))) fun _ => .ret true) b = v := by
  intro v R
  rw [real_res, real_res]
  refine ⟨E_congr _ fun k => ?_, E_congr _ fun k => ?_⟩ <;>
  · refine (Comp.E_out _ ⟨Table HX HY, .pure [], lazy uY⟩ _).trans ((E_pure _ _).trans ?_)
    simp only [toSingle, answer, inR, call, Prog.map, Prog.bind, via, oracles, Sec.once, E_run_bind, E_ret, Pr]
    exact E_congr _ fun r => by
      by_cases e : ∃ m, G.bad q r.1 m ∧ P.Signed once [a] m <;> simp only [e] <;> simp [Void, and_assoc, e]
/-- **The three games**: IND-CCA is voided by the challenge ciphertext alone, IND-CPA by each ciphertext, and pseudorandomness by the
challenge input alone. The bit selects the message, or the value against a draw from U. -/
theorem games_pin (pub : K → Pb) (enc : Pb → M → Prog HX HY In) (U : Dist Out) :
    (∀ q y m, (cca pub enc).bad q y m ↔ m = y) ∧ (∀ q y m, (cpa pub enc).bad q y m) ∧ (∀ q y m, (prf F U).bad q y m ↔ m = q) ∧
    (∀ k q, (cca pub enc).chal k false q = enc (pub k) q.1 ∧ (cca pub enc).chal k true q = enc (pub k) q.2) ∧
    (cpa pub enc).chal = (cca pub enc).chal ∧ ∀ k q, (prf F U).chal k false q = .coin U .ret ∧ (prf F U).chal k true q = F.eval k q :=
  ⟨fun _ _ _ => .rfl, fun _ _ _ => trivial, fun _ _ _ => .rfl, fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

end Frm.Sec
