import Sylvanite.Proof.Math.Quantum.PrfInv
import Sylvanite.Proof.Math.Quantum.PrfFirst
import Sylvanite.Proof.Math.Quantum.AlgCost
import Sylvanite.Proof.Math.Protocol.Omu.Queries
/-! The experiments as quantum programs: their success probability and their calls. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
variable {Q Q₂ : Type} {R : Q → Type} {R₂ : Q₂ → Type} {M : Reg Q} {D₂ : Finset Q₂}

theorem Mixed.q_same (m : Mixed R M R₂ D₂) {H H' : ∀ c, R₂ c}
    (h : ∀ w c, m.rgt w = some c → H c = H' c) : m.q H = m.q H' := by
  have e₁ := m.same H H'
  have e₂ : (m.q H).σ = (m.q H').σ := funext fun G => Equiv.ext fun w => m.reads G H H' w (h w)
  generalize m.q H = a at *
  generalize m.q H' = b at *
  cases a; cases b; cases e₁; cases e₂; rfl

end Sylvanite.Quantum

namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α : Type}
  (K : Keys S u) [DecidableEq QR] [∀ q, Nonempty (RR q)]

theorem EProg.evalAt_alg (c : EProg K RR M Bool) (H g) :
    Pr (evalAt (Exp.with (c.alg K) g) H) (· = true) = c.winAt K H g := by
  let F : ∀ y, SumR (R S RR) (fun _ : S.SymQ => S.P.F) y
    | .inl q => H q
    | .inr y => g y
  let hash : ∀ q, Comp (Q S QR ⊕ S.SymQ) (SumR (R S RR) fun _ => S.P.F) (R S RR q) :=
    fun q => ask (R := SumR (R S RR) fun _ => S.P.F) (.inl q)
  let gg : ∀ y, Unit → PMF (SumR (R S RR) (fun _ : S.SymQ => S.P.F) y × Unit) :=
    fun y u => PMF.pure (F y, u)
  have e₁ : evalAt (Exp.with (c.alg K) g) H = ((den hash (c.alg K)).run gg ()).map Prod.fst := by
    rw [← eval_den, eval_eq_run, PMF.map_comp]
    refine Eq.trans ?_ (PMF.map_id _).symm
    rw [← eval_subst_of (H := F) H (ansY g) (by rintro (_ | _) <;> rfl)]
    erw [den_subst]
    rfl
  have step : ∀ (x : EQ K RR M) L f ψ, wp (coY₁ hash gg x (L, ())) f ψ =
      wp (eK K H g x L) (fun o => f (o.1, o.2, ())) ψ := by
    rintro ((((I | q) | x) | e) | q | q) L f ψ
    · exact wp_map ..
    · refine Eq.trans ?_ (wp_co_query (M := (reg K M).left) (q.left H) _).symm
      simp only [coY₁, wp_map, Mixed.co]
      split_ifs with h
      · rw [wp_map, wp_apply, Mixed.any, (Mixed.ofSum q).q_same (H' := H) (by simp [h])]; rfl
      · obtain ⟨H', e, hH⟩ := run_readAll (hash := hash) (h := gg) (s := ()) (H := H)
          (fun _ => by simp [hash, gg, F]) (reg K M).D.toRight.toList
        rw [wp_sample, e, ex_pure, wp_map, wp_apply, (Mixed.ofSum q).q_same (H' := H)
          fun w c hc => hH c (Finset.mem_toList.2 ((Mixed.ofSum q).dom w c hc))]
        rfl
    · exact wp_map ..
    · simp only [coY₁, eK, coX, wp_map]
    · simp only [coY₁, wp_map, wp_coin, gg, ex_pure]; rfl
    · simp only [coY₁, wp_map, wp_coin, gg, ex_pure]; rfl
  have all : ∀ (c : EProg K RR M Bool) L f ψ, wp (c.sim (coY₁ hash gg) (L, ())) f ψ =
      wp (c.sim (eK K H g) L) (fun o => f (o.1, o.2, ())) ψ := fun c => by
    induction c with
    | pure a => exact fun _ _ _ => rfl
    | sample p k ih => exact fun L f ψ => tsum_congr fun b => congrArg _ (ih b L f ψ)
    | query x k ih => 
      intro L f ψ
      erw [Comp.sim_query, Comp.sim_query, wp_bind, wp_bind, step]
      simp only [ih]
  have e₂ := ex_alg₁ hash gg c [] () fun o => if o.1 then 1 else 0
  rw [all] at e₂
  refine Eq.trans ?_ e₂
  have dm : ∀ {β γ : Type} (f : β → γ) c, den (M := (reg K M).left.withDb (RC S u) (reg K M).D.toRight)
      hash (f <$> c) = f <$> den hash c := fun f c => by
    unfold den; erw [sim_map]; simp only [Functor.map_map]
  rw [e₁, EProg.alg, dm, run_map, PMF.map_comp, pr_eq_ex, ex_map]
  congr 1; funext o
  rcases o with ⟨_ | ⟨_ | _, L⟩, _⟩ <;> simp

theorem EProg.mean_winAt [∀ q, Fintype (RR q)] (c : EProg K RR M Bool) (g L) :
    Mean (fun H => c.winAt K (L.overlay H) g) (Exp.pr (c.alg K) g L) := by
  classical
  simp only [← EProg.evalAt_alg, Exp.pr, pr_eq_ex, ← eval_den]
  exact mean_out _ (fun _ => by split_ifs <;> simp) L

/-! ### Calls -/

/-- Weight `a` on hash queries and `b` on symbol calls. -/
abbrev wAB (a b : ℕ) : Q S QR ⊕ S.SymQ → ℕ := Sum.elim (fun _ => a) fun _ => b

def wEQ (a b : ℕ) : EQ K RR M → ℕ
  | .inl (.inl (.inl (.query _))) => a
  | .inr y => wAB a b y
  | _ => 0

theorem EProg.alg_cost {c : EProg K RR M Bool} {a b n} (h : c.Cost (wEQ K a b) n) :
    (c.alg K).Cost (weight a (wAB a b)) n := by
  refine (cost_run _ (cost_alg₁ _ _ (h.mono_weight ?_) [])).map _
  rintro ((((I | q) | (_ | _)) | e) | y) <;> simp [Price.call, wEQ, Price.queries, Price.mixed, Price.ap]
  split_ifs <;> simp

variable (i : Fin u)

def wX (a b : ℕ) : WX S u RR M → ℕ
  | .qry .. | .ask .. => a
  | .srv (.sym j _) => if j = i then b else 0
  | _ => 0

theorem exec_cost (Z η G a b) (x : WX S u RR M) (T) :
    (exec K Z η G i x T).Cost (wEQ K a b) (wX i a b x) := by
  rcases x with I | _ | ⟨s, q⟩ | (_ | ⟨j, q⟩ | _ | _ | _ | _ | _)
  · exact (Cost.ask _).map _
  · exact (Cost.ask _).map _
  · refine Cost.map ?_ _
    rcases q with (_ | _ | _ | _ | ⟨kid, _⟩ | _) | _
    case inl.hc =>
      simp only [eask]
      cases K.idx kid
      exacts [Cost.ask _, (Cost.ask _).mono (Nat.zero_le _)]
    case inl.h2 => exact (Cost.ask _).bind (m := 0) fun _ => (Cost.ask _).bind (m := 0) fun _ => .pure _ _
    all_goals
      simp only [eask]
      generalize fixd _ _ _ _ _ = o
      cases o
      exacts [Cost.ask _, .pure _ _]
  · exact .pure _ _
  · simp only [exec, wX]
    split_ifs
    exacts [(Cost.ask _).map _, .pure _ _]
  · exact .pure _ _
  · exact .pure _ _
  · exact (Cost.ask _).map _
  · exact (Cost.coin _ _).map _
  · simp only [exec]
    split
    exacts [(Cost.ask _).map _, .pure _ _]

omit [DecidableEq QR] [∀ q, Nonempty (RR q)] in
theorem stopAt_cost {X β : Type} {RX : X → Type} (v : X → ℕ) {w : X → ℕ} {c : Comp X RX β} {n}
    (h : c.Cost w n) (k) : (stopAt v c k).Cost w n := by
  induction h generalizing k with
  | pure a n => exact .pure _ _
  | sample p f n _ ih => exact .sample _ _ _ fun b => ih b k
  | query x f n _ ih =>
    unfold stopAt
    split_ifs
    · exact .query _ _ _ fun r => ih r k
    · cases k
      exacts [.pure _ _, .query _ _ _ fun r => ih r _]

/-- Symbol calls for key `i`. -/
def wOwn : IQ S u → ℕ
  | .sym j _ => if j = i then 1 else 0
  | _ => 0

section Server
omit [DecidableEq QR] [∀ q, Nonempty (RR q)]
variable {i} {s : St S u}

theorem sym_chunks (h : i ∉ s.cor) (x) : (chunks s x).Cost (wOwn i) 0 := by
  unfold chunks
  split
  · refine ((cost_forFin (m := 0) fun j => ?_).mono (by simp)).map _
    unfold symM
    split
    · exact .pure _ _
    · have : x.i ≠ i := by rintro rfl; contradiction
      exact ((Cost.ask _).mono (by simp [wOwn, this])).map _
  · exact .pure _ _

theorem sym_settle (h : i ∉ s.cor) :
    (settle s).Cost (wOwn i) 0 ∧ (settle s).Ends fun s' => s'.cor = s.cor := by
  refine ⟨Cost.bind (n := 0) (m := 0) ?_ fun _ => .pure _ _, Ends.bind' _ fun _ => .pure _ rfl⟩
  generalize List.filter _ s.hid = xs
  induction xs with
  | nil => exact .pure _ _
  | cons x xs ih =>
    rw [List.forM_eq_forM, List.forM_cons, ← List.forM_eq_forM]
    exact Cost.bind (n := 0) (m := 0)
      ((sym_chunks h x).bind (m := 0) fun _ => Cost.ask _) fun _ => ih

theorem sym_reveals (g h μ γ js) (s : St S u) : (reveals g h μ γ js s).Cost (wOwn i) js.length ∧
    (reveals g h μ γ js s).Ends fun s' => s'.cor = s.cor := by
  induction js generalizing s with
  | nil => exact ⟨.pure _ _, .pure _ rfl⟩
  | cons j js ih =>
    rw [reveals]
    split
    · exact ⟨(ih s).1.mono (by simp), (ih s).2⟩
    refine ⟨Cost.bind' (n := 1) (m := js.length) ((Cost.ask _).mono ?_) (fun v => ?_) (by simp; omega),
      Ends.bind' _ fun v => ?_⟩
    · simp only [wOwn]; split_ifs <;> simp
    · dsimp only
      split
      exacts [(Cost.ask _).bind' (fun _ => (ih _).1) (by simp [wOwn]), (ih _).1]
    · dsimp only
      split
      exacts [Ends.bind' _ fun _ => (ih _).2.mono fun _ e => e, (ih _).2.mono fun _ e => e]

theorem sym_server (h : i ∉ s.cor) (q : PQ S u) (hq : q ≠ .corrupt i) :
    (server K q s).Cost (wOwn i) (match q with | .eval .. => S.P.nMain | _ => 0) ∧
      (server K q s).Ends fun o => i ∉ o.2.cor := by
  rcases q with ⟨j, t, ct, v⟩ | ⟨j, t, x⟩ | j
  · constructor
    · refine (Cost.ask _).bind' (m := S.P.nMain) (fun _ => ?_) (by simp [wOwn])
      dsimp only
      split
      swap; · exact .pure _ _
      split
      · exact .pure _ _
      split
      · exact .pure _ _
      refine (Cost.bind_ends (m := 0) (sym_reveals ..).1 (sym_reveals (i := i) ..).2 fun s₁ e₁ =>
        Cost.bind_ends (n := 0) (m := 0) (sym_settle (e₁ ▸ h)).1 (sym_settle (e₁ ▸ h)).2
          fun s₂ e₂ => ?_).mono (by simp)
      split
      · exact .pure _ _
      split
      · exact Cost.query' (n := 0) (fun _ => .pure _ _) le_rfl
      · exact (sym_chunks (e₂ ▸ e₁ ▸ h) _).bind (m := 0) fun _ =>
          Cost.query' (n := 0) (fun _ => .pure _ _) le_rfl
    · refine Ends.bind' _ fun _ => ?_
      dsimp only
      split
      swap; · exact .pure _ h
      split
      · exact .pure _ h
      split
      · exact .pure _ h
      refine (sym_reveals (i := i) ..).2.bind fun s₁ e₁ => (sym_settle (e₁ ▸ h)).2.bind fun s₂ e₂ => ?_
      have h₂ : i ∉ s₂.cor := e₂ ▸ e₁ ▸ h
      split
      · exact .pure _ h₂
      split
      · exact .query _ _ fun _ => .pure _ h₂
      · exact Ends.bind' _ fun _ => .query _ _ fun _ => .pure _ h₂
  · refine ⟨(Cost.ask _).bind (m := 0) fun _ => ?_, Ends.bind' _ fun _ => ?_⟩ <;> split
    exacts [(Cost.ask _).map _, .pure _ _, .query _ _ fun _ => .pure _ h, .pure _ h]
  · have h' : i ∉ ({ s with cor := j :: s.cor } : St S u).cor := by
      simp only [List.mem_cons, not_or]; exact ⟨fun e => hq (e ▸ rfl), h⟩
    exact ⟨(sym_settle h').1.map _, (sym_settle h').2.bind fun _ e => .pure _ (e ▸ h')⟩

theorem ends_subst {X X' β : Type} {RX : X → Type} {RX' : X' → Type} {P : β → Prop}
    {c : Comp X RX β} (h : c.Ends P) (f : ∀ x, Comp X' RX' (RX x)) : (c.subst f).Ends P := by
  induction h with
  | pure a ha => exact .pure _ ha
  | query q k _ ih => exact Ends.bind' _ ih
  | sample p k _ ih => exact .sample _ _ ih

theorem wired_sym {B : Adv S u RR M α} {n} (hB : B.Cost wE n) (h : i ∉ s.cor) :
    ((cut i B).sim (wire K) s).Cost (wX i 0 1) (n * S.P.nMain) := by
  induction hB generalizing s with
  | pure a n => exact .pure _ _
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b h
  | query x k n _ ih =>
    have srv : ∀ q : PQ S u, q ≠ .corrupt i → ∀ (f : _ → Comp (WX S u RR M) WXR (Unit × St S u)),
        (∀ o, i ∉ o.2.cor → (f o).Cost (wX i 0 1) (n * S.P.nMain)) →
        (wire K (.inr (.inr q)) s >>= f).Cost (wX i 0 1)
          ((wE (RR := RR) (M := M) (.inr (.inr q)) + n) * S.P.nMain) := fun q hq f hf =>
      (Cost.bind_ends (Cost.subst (fun y => (Cost.ask (w := wX i 0 1) _).mono (by cases y <;> exact le_rfl))
        (sym_server K h q hq).1) (ends_subst (sym_server K h q hq).2 _) hf).mono
        (by cases q <;> simp [wE, weight, add_mul])
    rcases x with (I | q) | q | (_ | _ | j)
    iterate 3 exact Cost.query' (fun r => ih r h) (by simp [wX, wE, weight])
    · exact srv _ (by simp) _ fun o ho => ih o.1 ho
    · exact srv _ (by simp) _ fun o ho => ih o.1 ho
    · unfold cut
      split_ifs with e
      · exact .pure _ _
      · exact srv _ (by simpa using e) _ fun o ho => ih o.1 ho

theorem wired_hash {B : Adv S u RR M α} {n} (hB : B.Cost wH n) :
    (wired K (cut i B)).Cost (wX i 1 0) n := by
  refine Cost.sim ?_ (cost_cut hB i) _
  rintro ((I | q) | q | q) s
  iterate 3 exact (Cost.ask _).map _
  exact Cost.subst (w := fun _ => 0) (fun y => (Cost.ask (w := wX i 1 0) _).mono
    (by cases y <;> simp [wX])) (Cost.zero _)
end Server

omit [DecidableEq QR] [∀ q, Nonempty (RR q)] in
theorem syms_cost {β a b n} {c : S.Sym β} (h : c.QBound n) :
    (syms (RR := RR) (M := M) K c).Cost (wEQ K a b) (b * n) :=
  Cost.subst (fun _ => (Cost.ask _).mono (by simp [wEQ])) (h.smul b)

omit [DecidableEq QR] [∀ q, Nonempty (RR q)] in
theorem qb_chunksS (x : Sess S u) : (chunksS x).QBound S.P.nChk := by
  refine ((cost_forFin (m := 1) fun j => ?_).mono (by simp)).map _
  unfold Suite.symbol
  split
  exacts [.pure _ _, (Cost.ask _).map _]

omit [DecidableEq QR] [∀ q, Nonempty (RR q)] in
theorem qb_test1 (η x) (w : M.W) : (test1 (RR := RR) K η i x w).QBound (S.P.nChk + 1) := by
  unfold test1
  rcases Option.bind x _ with _ | ⟨s, (_ | _ | _ | _ | ⟨kid, t, ct, y, c⟩ | ⟨kid, t, x, v⟩) | _⟩
  case some.inl.hc =>
    simp only [Option.elim, testHit]
    split
    · dsimp only
      split_ifs
      exacts [((qb_chunksS _).map _).mono (by omega), .pure _ _]
    · exact .pure _ _
  case some.inl.h2 =>
    simp only [Option.elim, testHit]
    split_ifs
    · split
      exacts [((Cost.ask _).map _).mono (by omega), .pure _ _]
    · exact .pure _ _
  all_goals exact .pure _ _

omit [DecidableEq QR] [∀ q, Nonempty (RR q)] in
theorem qb_test2 (x : Option (WX S u RR M)) (l) : (test2 i x l).QBound (S.P.nChk + 1) := by
  unfold test2
  split
  · split_ifs
    exacts [((qb_chunksS _).map _).mono (by omega), .pure _ _]
  · exact .pure _ _

variable (G : Syms S u) {B : Adv S u RR M α} {a b n : ℕ} (N : ℕ) [NeZero N]

theorem exp1_cost (h : (wired K (cut i B)).Cost (wX i a b) n) :
    ((exp1 K G i B N).alg K).Cost (weight a (wAB a b)) (n + b * (S.P.nChk + 1)) :=
  EProg.alg_cost K (.sample _ _ _ fun _ => .sample _ _ _ fun _ => .sample _ _ _ fun _ =>
    (((Cost.sim (exec_cost K i _ _ _ a b) (stopAt_cost _ h _) _).map _).bind (m := 0) fun _ =>
      (Cost.ask _).bind (m := 0) fun _ => .pure _ _).bind fun _ => syms_cost K (qb_test1 ..))

theorem exp2_cost (h : (wired K (cut i B)).Cost (wX i a b) n) :
    ((exp2 K G i B N).alg K).Cost (weight a (wAB a b)) (n + b * (S.P.nChk + 1)) :=
  EProg.alg_cost K (.sample _ _ _ fun _ => .sample _ _ _ fun _ => .sample _ _ _ fun _ =>
    (((Cost.sim (exec_cost K i _ _ _ a b) (stopAt_cost _ h _) _).map _).bind (m := 0) fun _ =>
      (Cost.ask _).map _).bind fun _ => syms_cost K (qb_test2 ..))

end Sylvanite.Suite.QPrf
