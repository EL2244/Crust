import Model.PM.Bud
/-! The list of used strings follows the list of messages. -/
namespace E2E.PM.Bl
open MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PF2.Bk
open Lighter (CallS AnsS StS Ext)

def Along {α β : Type} (P : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: l, b :: u => P a b ∧ Along P l u
  | _, _ => False
section
variable {α β : Type} {P P' : α → β → Prop}
theorem Along.mono (h : ∀ a b, P a b → P' a b) : ∀ {l u}, Along P l u → Along P' l u
  | [], [], _ => trivial
  | _ :: _, _ :: _, g => ⟨h _ _ g.1, Along.mono h g.2⟩
  | [], _ :: _, g => g.elim
  | _ :: _, [], g => g.elim
theorem Along.len : ∀ {l u}, Along P l u → u.length = l.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, g => congrArg (· + 1) (Along.len g.2)
  | [], _ :: _, g => g.elim
  | _ :: _, [], g => g.elim
theorem Along.count [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {x : α} {y : β} (h : ∀ a, P a y → a = x) :
    ∀ {l u}, Along P l u → u.count y ≤ l.count x
  | [], [], _ => Nat.le_refl _
  | a :: l, b :: u, g => by
    have := Along.count h g.2
    by_cases c : b = y
    · subst c; rw [h a g.1, List.count_cons_self, List.count_cons_self]; omega
    · rw [List.count_cons_of_ne c]; exact Nat.le_trans this List.count_le_count_cons
  | [], _ :: _, g => g.elim
  | _ :: _, [], g => g.elim
end
theorem bind_supp {Q A α β σ : Type} {st : Step σ Q A} {T : Prog Q A α} {f : α → Prog Q A β} {s : σ} {r}
    (h : ((T.bind f).run st s).Supp r) (P : α × σ → Prop) (hP : ∀ u, (T.run st s).Supp u → P u) : ∃ u, P u ∧ ((f u.1).run st u.2).Supp r := by
  apply Classical.byContradiction
  intro n
  obtain ⟨p, m, pos⟩ := h
  have a : ((T.bind f).run st s).E (fun x => ind (decide (x = r))) ≤ 0 := by
    rw [E_run_bind]
    exact E_le_const _ Rat.le_refl fun u hu => E_le_const _ Rat.le_refl fun x hx => by
      rw [decide_eq_false fun e : x = r => n ⟨u, hP u hu, e ▸ hx⟩]; exact Rat.le_refl
  have b := Skel.le_lsum_of_mem (f := fun x : (β × σ) × Rat => x.2 * ind (decide (x.1 = r)))
    (fun x hx => Rat.mul_nonneg (((T.bind f).run st s).nn x hx) (ind_nonneg _)) m
  simp only [decide_true, ind_true, Rat.mul_one] at b
  exact absurd (Rat.le_trans b a) (Rat.not_le.2 pos)

def isPh : CallS → Nat | .phase .. => 1 | _ => 0
def noted (u : List Y) (q : CallS) (a : AnsS) : List Y := match q, a with | .phase μ _, .offsets _ => μ :: u | _, _ => u
variable {E : Env} {k : FKey} {w : Nat → Int} {n : Nat} {α : Type}
theorem step_used {σ : StS} (hb : σ.low.blocks = []) (q : CallS) {r} (h : (stF E k w σ q).Supp r) :
    r.2.low.blocks = [] ∧ Ext σ.low.tbl r.2.low.tbl ∧ r.2.low.used = noted σ.low.used q r.1 := by
  obtain ⟨a, b, c⟩ := Lighter.Layer.Sc.step_ext hb q h
  refine ⟨a, b, ?_⟩
  cases q with
  | phase μ l =>
    simp only [stF, Lighter.Layer.stepS] at h
    split at h
    · split at h
      · obtain ⟨u, -, rfl⟩ := supp_map h; rfl
      · rw [supp_pure h]; rfl
    · rw [supp_pure h]; rfl
  | _ => exact c.elim id fun ⟨_, _, _, e, _⟩ => nomatch e
theorem note_run (T : FS α) (G : (α × List Y) × StS → Rat) : ∀ σ : StS, σ.low.blocks = [] →
    ((T.via noteS σ.low.used).run (stF E k w) σ).E G = (T.run (stF E k w) σ).E fun r => G ((r.1, r.2.low.used), r.2) := by
  induction T with
  | ret x => intro σ _; simp only [via, run, E_pure]
  | coin d c ih => intro σ h; simp only [via, run, E_bind]; exact E_congr _ fun b => ih b σ h
  | ask q c ih =>
    intro σ h
    simp only [via, noteS, Prog.bind, run, E_bind]
    refine E_congr_supp fun r hr => ?_
    obtain ⟨a, -, b⟩ := step_used h q hr
    rw [← ih r.1 r.2 a, b]; rfl
def Still (σ σ' : StS) : Prop := σ'.low.blocks = [] ∧ Ext σ.low.tbl σ'.low.tbl ∧ σ'.low.used = σ.low.used
theorem still_run {T : FS α} (h : Budget isPh T 0) : ∀ {σ : StS}, σ.low.blocks = [] → ∀ {r}, (T.run (stF E k w) σ).Supp r → Still σ r.2 := by
  induction T with
  | ret x => intro σ b r hr; rw [supp_pure hr]; exact ⟨b, fun _ _ e => e, rfl⟩
  | coin d c ih => intro σ b r hr; obtain ⟨x, a, hx⟩ := supp_bind hr; exact ih x (h x a) b hx
  | ask q c ih =>
    intro σ b r hr
    obtain ⟨u, hu, hx⟩ := supp_bind hr
    obtain ⟨a1, a2, a3⟩ := step_used b q hu
    obtain ⟨c1, c2, c3⟩ := ih u.1 ((h.2 u.1).mono (by omega)) a1 hx
    refine ⟨c1, fun _ _ e => c2 _ _ (a2 _ _ e), c3.trans (a3.trans ?_)⟩
    have := h.1
    cases q <;> first | rfl | cases this
theorem upH_ph (T : Prog Bytes Y α) : Budget isPh (upH T) 0 := by
  induction T with
  | ret x => trivial
  | ask x g ih =>
    simp only [upH]
    refine ⟨Nat.le_refl 0, fun a => ?_⟩
    dsimp only
    split
    · exact ih _
    · exact budget_fail _ _
  | coin d g ih => exact fun x _ => ih x
theorem ends_supp {Q A σ : Type} {p : α → Prop} {st : Step σ Q A} {T : Prog Q A α} (h : Lw.Ends p T) {s r} (hr : (T.run st s).Supp r) : p r.1 := by
  induction T generalizing s with
  | ret x => rw [supp_pure hr]; exact h
  | ask q c ih => obtain ⟨u, _, hu⟩ := supp_bind hr; exact ih _ (h _) hu
  | coin d c ih => obtain ⟨u, _, hu⟩ := supp_bind hr; exact ih _ (h _) hu
theorem fail_supp {Q A σ : Type} {st : Step σ Q A} {s r} (h : ((Prog.fail : Prog Q A α).run st s).Supp r) : False :=
  ends_supp (Lw.ends_fail fun _ => False) h
theorem mu_supp {key : Key} {M : Bytes} {σ : StS} {r} (h : ((upH (muProg key M)).run (stF E k w) σ).Supp r) :
    ∃ tr, look r.2.low.tbl key.pk = some tr ∧ look r.2.low.tbl (bytesOf tr ++ M) = some r.1 := by
  simp only [muProg, askH, Prog.bind, upH, run] at h
  obtain ⟨u, hu, h⟩ := supp_bind h
  obtain ⟨_, u1, rfl⟩ := supp_map hu
  obtain ⟨x, hx, rfl⟩ := supp_map u1
  obtain ⟨v, hv, g⟩ := supp_bind h
  obtain ⟨_, v1, rfl⟩ := supp_map hv
  obtain ⟨y, hy, rfl⟩ := supp_map v1
  rw [supp_pure g]
  exact ⟨x.1, (lazy_facts hy).2 _ _ (lazy_facts hx).1, (lazy_facts hy).1⟩

def nxt (q : Q2) (l : List Bytes) : List Bytes := match q with | .psi _ _ M _ _ => M :: l | _ => l
def Tied (E : Env) (k : FKey) (l : List Bytes) (s : SW × StS) : Prop := Along (fun M μ => ∃ e tr, s.1.2.2.2.e = some e ∧
  look s.2.low.tbl (k.key E e).pk = some tr ∧ look s.2.low.tbl (bytesOf tr ++ M) = some μ) l s.2.low.used
theorem left_step (s : S3 × (PSt × Tb)) (q : Q2) {r} (h : (wrap (fun3W E k w n) (stI n) s q).Supp r) : r.2.1.2.2 = nxt q s.1.2.2 := by
  obtain ⟨u, hu, rfl⟩ := supp_map h
  refine AllRes.run (P := fun r : A2 × S3 => r.2.2.2 = nxt q s.1.2.2) ?_ _ hu
  unfold fun3W; split
  · next c => rw [c.1]; rfl
  · cases q <;> simp only [fun3, openP] <;> ends rfl
theorem right_step {l : List Bytes} {s : SW × StS} (hb : s.2.low.blocks = []) (j : Tied E k l s) (q : Q2) {r}
    (h : (wrap (funK E k n) (stF E k w) s q).Supp r) : Tied E k (nxt q l) r.2 := by
  obtain ⟨u, hu, rfl⟩ := supp_map h
  have ke : ∀ e, s.1.2.2.2.e = some e → u.1.2.2.2.2.e = some e := fun e he => by
    by_cases c : Lw.IsShift q
    · obtain ⟨x, rfl⟩ : ∃ x, q = .kg (.shift x) := by
        cases q with
        | kg z => cases z with | shift x => exact ⟨x, rfl⟩ | _ => exact c.elim
        | _ => exact c.elim
      simp only [funW, he, Option.isNone_some, Bool.false_eq_true, and_false, if_false] at hu
      exact (fail_supp hu).elim
    · exact (ends_supp (Lw.keeps _ _ _ _ _ q c) hu).trans he
  have old : Ext s.2.low.tbl u.2.low.tbl → Along (fun M μ => ∃ e tr, u.1.2.2.2.2.e = some e ∧ look u.2.low.tbl (k.key E e).pk = some tr ∧
      look u.2.low.tbl (bytesOf tr ++ M) = some μ) l s.2.low.used := fun x =>
    Along.mono (fun _ _ ⟨e, tr, a, b, c⟩ => ⟨e, tr, ke e a, x _ _ b, x _ _ c⟩) j
  have easy : Budget isPh (funK E k n s.1 q) 0 → Tied E k l (u.1.2, u.2) := fun b => by
    obtain ⟨-, x, y⟩ := still_run b hb hu
    unfold Tied; rw [y]; exact old x
  cases q with
  | psi b I M kn ts =>
    simp only [funW] at hu
    split at hu
    · next B e _ he =>
      split at hu
      · exact (fail_supp hu).elim
      · obtain ⟨v, ⟨⟨v1, v2, v3⟩, tr, t1, t2⟩, hv⟩ := bind_supp hu _ fun v hv => And.intro (still_run (upH_ph _) hb hv) (mu_supp hv)
        obtain ⟨x, hx, hv⟩ := supp_bind hv
        obtain ⟨x1, x2, x3⟩ := step_used v1 _ hx
        dsimp only at hv
        split at hv
        · next ds ea =>
          obtain ⟨-, y2, y3⟩ := still_run (Budget.bind (n := 0) (m := 0) (by unfold tryPhase; bud) fun _ => by exact fun _ _ _ _ => trivial) x1 hv
          unfold Tied
          rw [y3, x3, ea, v3]
          exact ⟨⟨e, tr, ke e he, y2 _ _ (x2 _ _ t1), y2 _ _ (x2 _ _ t2)⟩, old fun _ _ z => y2 _ _ (x2 _ _ (v2 _ _ z))⟩
        · exact (fail_supp hv).elim
    · exact (fail_supp hu).elim
  | hash x =>
    refine easy ?_
    simp only [funW]; split
    · trivial
    · exact bud_map (upH_ph _) _
  | kg z => refine easy ?_; cases z <;> simp only [funW] <;> bud
  | sample f K H xk => refine easy ?_; simp only [funW]; bud
  | chalIx b I => refine easy ?_; simp only [funW]; bud
  | key b I g => refine easy ?_; simp only [funW]; bud

end E2E.PM.Bl
