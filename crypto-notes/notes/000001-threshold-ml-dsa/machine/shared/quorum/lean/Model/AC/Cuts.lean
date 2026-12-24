import Model.AC.Game
import Model.AX.Cuts
/-! Budgets and cuts behind the clock. -/
namespace E2E.AC
open MM Fields Classical Skel Skel.Prog E2E E2E.RO E2E.AK E2E.AX E2E.SK E2E.SK.T
variable {K : Kem1} {α β : Type} (C : Clock)

theorem budget_upC {f : RCmd K → Nat} {m n : Nat} {T : Prog (RCmd K) (RAns K) α} (h : Budget f T n) : Budget (RCmdA.cost f m) (upC T) n := by
  induction T generalizing n with
  | ret x => trivial
  | ask q k ih => rw [upC]; exact ⟨h.1, fun y => by cases y; exact ih _ (h.2 _); exact budget_fail _ _⟩
  | coin d k ih => rw [upC]; exact fun b hb => ih b (h b hb)
theorem bind_ret' {Q A : Type} (T : Prog Q A α) : T.bind .ret = T := by
  induction T with
  | ret x => rfl
  | ask q k ih => exact congrArg _ (funext ih)
  | coin d k ih => exact congrArg _ (funext ih)
theorem budget_clkA (f : RCmd K → Nat) (m : Nat) (ht : ∀ p hd nm a b sd, f (.task p hd nm a sd) = f (.task p hd nm b sd))
    (hd : ∀ (q : RCmd K) h, q.target = some h → f (.drop h) ≤ f q) {T : Prog (CCmdA K) (RAnsA K) α} {n : Nat}
    (h : Budget (CCmdA.cost f m) T n) (c : CS) : Budget (RCmdA.cost f m) (T.via (clkA C) c) n := by
  refine Budget.via (fun c q => ?_) h c
  cases q with
  | corrupt p => exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | c x =>
    rw [clkA]; split
    · trivial
    · have := budget_timed C f ht hd (.ask x .ret) (x.cost f) c.1 ⟨Nat.le_refl _, fun _ => trivial⟩
      rw [show (Prog.ask x Prog.ret).via (clk C) c.1 = clk C c.1 x from bind_ret' _] at this
      exact (budget_upC this).bind (m := 0) fun _ => trivial
theorem hopTimed (K : Kem1) : StmtTimed K := fun C _ A qH qR qM qA h =>
  have a : WithinA (timedA C A) qH qR qM qA := fun E =>
    ⟨budget_clkA C _ _ (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => Nat.zero_le _) (h E).1 _,
     budget_clkA C _ _ (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => Nat.zero_le _) (h E).2.1 _,
     budget_clkA C _ _ (fun _ _ _ _ _ _ => rfl) (fun q _ e => by cases q <;> first | exact Nat.le_refl _ | cases e) (h E).2.2.1 _,
     budget_clkA C _ _ (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => Nat.zero_le _) (h E).2.2.2 _⟩
  ⟨a, fun E => ⟨(a E).1.bind (m := 0) fun _ => trivial, (a E).2.1.bind (m := 0) fun _ => trivial, (a E).2.2.1.bind (m := 0) fun _ => trivial,
    (a E).2.2.2.bind (m := 0) fun _ => trivial⟩⟩

def isCutC : CCmdA K → RAnsA K → Bool | .c q, .a a => q.isHear && a.isCut | _, _ => false
def haltC : Prog (CCmdA K) (RAnsA K) α → Prog (CCmdA K) (RAnsA K) (Option α)
  | .ret x => .ret (some x)
  | .ask q k => .ask q fun a => if isCutC q a then .ret none else haltC (k a)
  | .coin d k => .coin d fun b => haltC (k b)
theorem haltC_bud {c : CCmdA K → Nat} {A : Prog (CCmdA K) (RAnsA K) α} {n : Nat} (h : Budget c A n) : Budget c (haltC A) n := by
  induction A generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => by dsimp only; split; trivial; exact ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
/-- What follows an answer: a result, or failure. -/
def opt {Q A : Type} : Option α → Prog Q A α | some x => .ret x | none => Prog.fail
/-- A step of the clock makes one call at most, a cut leaves the clock as it is, and acts only grow. -/
theorem clkA_shape (c : CS) (q : CCmdA K) : (∃ r, clkA C c q = .ret r ∧ isCutC q r.1 = false ∧ c.1.acts ⊆ r.2.1.acts) ∨
    ∃ (q' : RCmdA K) (φ : RAnsA K → Option (RAnsA K × CS)), clkA C c q = .ask q' (fun a => opt (φ a)) ∧
      (∀ a, isCutA q' a = true → φ a = some (a, c) ∧ isCutC q a = true) ∧
      ∀ a r, φ a = some r → c.1.acts ⊆ r.2.1.acts ∧ (isCutA q' a = false → isCutC q r.1 = false) := by
  have rf := List.Subset.refl c.1.acts
  cases q with
  | corrupt p => exact .inr ⟨_, fun a => some _, rfl, fun _ e => (nomatch e), fun _ _ e => by cases e; exact ⟨rf, fun _ => rfl⟩⟩
  | c x =>
    rw [clkA]; split
    · exact .inl ⟨_, rfl, Bool.and_false _, rf⟩
    have one : ∀ (q' : RCmd K) (ψ : RAns K → RAns K × CSt), ((upC (.ask q' fun a => .ret (ψ a))).map fun r => (RAnsA.a r.1, r.2, c.2)) =
        .ask (.c q') fun a => opt (match a with | .a y => some (.a (ψ y).1, (ψ y).2, c.2) | _ => none) := fun q' ψ => by
      rw [upC, Prog.map, Prog.bind]
      refine congrArg _ (funext fun a => ?_)
      cases a
      · rfl
      · exact congrArg (Prog.coin _) (funext fun b => nomatch b)
    rcases clk_shape C c.1 x with ⟨p, n, y, rfl⟩ | ⟨o, ⟨r, e, h⟩ | ⟨q', ψ, o', e, h⟩⟩
    · refine .inr ⟨_, _, (congrArg (fun T => (upC T).map _) (clk_hear C c.1 p n y)).trans (one _ _), fun a e => ?_, fun a r e => ?_⟩
      · cases a; exact ⟨rfl, e⟩; cases e
      · cases a <;> cases e; exact ⟨rf, id⟩
    · exact .inl ⟨_, by rw [e]; rfl, by simp only [isCutC, o, Bool.false_and], h⟩
    · refine .inr ⟨_, _, by rw [e]; exact one _ _, fun a e => ?_, fun a r e => ?_⟩
      · cases a <;> simp [isCutA, o'] at e
      · cases a <;> cases e; exact ⟨h _, fun _ => by simp only [isCutC, o, Bool.false_and]⟩
theorem clkA_acts (c : CS) (q : CCmdA K) : All (fun r => c.1.acts ⊆ r.2.1.acts) (clkA C c q) := by
  rcases clkA_shape C c q with ⟨r, e, -, h⟩ | ⟨q', φ, e, -, h⟩ <;> rw [e]
  · exact h
  · intro a; dsimp only
    cases z : φ a with
    | none => exact All.fail _
    | some r => exact (h a r z).1
theorem calm_backA {U U' : Setup} {c c' : CSt} (m : More U U') (h : c.acts ⊆ c'.acts) (w : CalmA C U' c') : CalmA C U c := fun d t => by
  obtain ⟨g, hg, rfl, m⟩ := m
  refine Nat.lt_of_le_of_lt ?_ (w d t)
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left fun i _ x => decide_eq_true ((of_decide_eq_true x).imp (m d i) fun ⟨u, a, b, e⟩ => ⟨u, a, b, h e⟩)
theorem onlyH_calm {fin : EndA K α} (hf : OnlyHA fin) : OnlyHA (calmOrA C fin) := fun E o U s => by
  unfold calmOrA
  split
  · exact hf ..
  · trivial
theorem halts_timedA {fin : EndA K α} (hf : OnlyHA fin) (E : Env) (T : Prog (CCmdA K) (RAnsA K) α) (c : CS) :
    HaltsA (fun x z => up (calmOrA C fin E x z.U z.s)) (fun x z => up (calmOrA C (orCutA fin) E x z.U z.s))
      (T.via (clkA C) c) ((haltC T).via (clkA C) c) := by
  induction T generalizing c with
  | ret x => exact .ret _ _ fun z => cuts_up (onlyH_calm C hf E (x, c) z.U z.s)
  | coin d k ih => exact .coin d fun b => ih b c
  | ask q k ih =>
    rw [haltC, Prog.via, Prog.via]
    rcases clkA_shape C c q with ⟨r, e, o, -⟩ | ⟨q', φ, e, h1, h2⟩ <;> rw [e]
    · simp only [Prog.bind, o]; exact ih _ _
    refine .ask q' (fun a y => ?_) fun y => ⟨(none, c), by simp only [h1 _ y, opt, Prog.bind]; rfl, fun z => ?_⟩
    · dsimp only
      cases v : φ a with
      | none => exact .coin _ fun b => nomatch b
      | some r => simp only [opt, Prog.bind, (h2 a r v).2 y]; exact ih _ _
    · by_cases b : CalmA C z.U c.1 ∨ BorneA z.U z.s
      · exact .inl (by rw [calmOrA, if_pos b, orCutA, up])
      · refine .inr fun a => ?_
        dsimp only
        cases v : φ a with
        | none => exact fun b => nomatch b
        | some r =>
          show All _ ((k r.1).via (clkA C) r.2)
          refine (All.via (I := fun c' : CS => c.1.acts ⊆ c'.1.acts)
            (fun t q h => (clkA_acts C t q).mono fun _ y => List.Subset.trans h y) (k r.1) r.2 (h2 a r v).1).mono fun y w t h => ?_
          rw [calmOrA, if_neg fun v => b (v.imp (calm_backA C h.1 w) h.borne), up]; rfl
theorem cuts_timedA (U : Setup) (cap : Caps) (np : Nat) (named : Bool) (A : CAdvA K α) {fin : EndA K α} (hf : OnlyHA fin) (E : Env) :
    CutsA (rprogA U cap np named (fun _ _ => True) (timedA C A) (calmOrA C fin) E)
      (rprogA U cap np named (fun _ _ => True) (timedA C fun E => haltC (A E)) (calmOrA C (orCutA fin)) E) := by
  unfold rprogA
  simp only [if_true]
  exact (halts_timedA C hf E (A E) ({}, [])).cuts cap E np named { U := U }
theorem halt_eq (T : Prog (CCmdA K) (RAnsA K) α) (c : CS) : stopA ((T.via (clkA C) c).map (·.1)) = ((haltC T).via (clkA C) c).map (·.1) := by
  unfold Prog.map
  induction T generalizing c with
  | ret x => rfl
  | coin d k ih => exact congrArg _ (funext fun b => ih b c)
  | ask q k ih =>
    rw [haltC, Prog.via, Prog.via]
    rcases clkA_shape C c q with ⟨r, e, o, -⟩ | ⟨q', φ, e, h1, h2⟩ <;> rw [e]
    · simp only [Prog.bind, o]; exact ih _ _
    simp only [Prog.bind, stopA]
    refine congrArg _ (funext fun a => ?_)
    cases y : isCutA q' a
    · cases v : φ a with
      | none => exact congrArg (Prog.coin _) (funext fun b => nomatch b)
      | some r => simp only [opt, Prog.bind, (h2 a r v).2 y]; exact ih _ _
    · simp only [h1 a y, opt, Prog.bind]; rfl

end E2E.AC
