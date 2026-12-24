import Sylvanite.Proof.Math.Quantum.PrfGuessRun
import Sylvanite.Proof.Math.Quantum.LazySym
import Sylvanite.Proof.Math.Quantum.SearchLaw
/-! The experiments with the symbols of the key drawn as they are asked. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α β : Type}
  [DecidableEq QR] [∀ q, Nonempty (RR q)] (K : Keys S u) (H : ∀ q, R S RR q)

abbrev LC (S : Suite) (u : ℕ) := Log (HC S u) (RC S u)
abbrev VC := Vec (Bas (RC S u) (reg K M).left)
abbrev coe' (F : S.SymQ → S.P.Mu) : S.SymQ → S.P.F := fun q => F q
noncomputable abbrev UF (S : Suite) := PMF.uniformOfFintype (S.SymQ → S.P.Mu)

noncomputable def eL : ∀ x : EQ K RR M, LC S u × Asked S →
    KProg (Bas (RC S u) (reg K M).left) (ER K x × (LC S u × Asked S))
  | .inr (.inr q), s => (fun o => (o.1.1, s.1, o.2)) <$> coin (ro (unif fun _ => S.P.Mu) q s.2)
  | x, s => (fun o => (o.1, o.2, s.2)) <$> eK K H 0 x s.1

theorem eK_sub (g) (x : EQ K RR M) (L) : Sub (eK K H g x L) := by
  rcases x with (((I | q) | x) | f) | q | q
  iterate 3 (rw [eK]; exact co_sub _ _)
  · rw [eK]; exact coX_sub _ _
  all_goals exact .pure _

theorem eL_sub (x : EQ K RR M) (s) : Sub (eL K H x s) := by
  rcases x with x | q | q
  iterate 2 exact (eK_sub K H _ _ _).map _
  exact (Sub.coin _).map _

theorem meanOn_eK (c : EProg K RR M α) (L ρ) (f : (S.SymQ → S.P.Mu) → α × LC S u → VC K → ℝ≥0∞) (ψ) :
    meanOn ρ (fun F => wp (c.sim (eK K H (coe' F)) L) (f F) ψ) =
      wp (c.sim (eL K H) (L, ρ)) (fun o φ => meanOn o.2.2 fun F => f F (o.1, o.2.1) φ) ψ := by
  refine meanOn_sim (k := fun F => eK K H (coe' F)) ?_ c L ρ f ψ
  rintro (x | q | q) L ρ f ψ
  · have : ∀ g, eK K H g (.inl x) L = eK K H 0 (.inl x) L := fun g => by
      rcases x with ((I | q) | x) | f <;> rfl
    simp only [this, eL, wp_map, meanOn, wp_ex']
  · simp only [eL, wp_map, meanOn]; rfl
  · simp only [eL, wp_map, wp_coin]
    exact meanOn_ro q ρ fun m F => f F (m.1, L) ψ

theorem wp_syms_eval (g) (c : S.Sym α) (L) (f : α → ℝ≥0∞) (ψ : VC K (M := M)) :
    wp ((syms K c : EProg K RR M α).sim (eK K H g) L) (Quantum.out fun o => f o.1) ψ =
      Ex (c.eval g) f * nsq ψ := by
  induction c with
  | pure a => simp [syms, Quantum.out, ex_pure]
  | query q k ih => exact ih _
  | sample p k ih =>
    rw [eval_sample, ex_bind, ← ex_mul_const]
    exact ex_congr _ fun b _ => ih b

open Classical in
/-- A first part, then a test that is passed with probability `a` unless `bad`. -/
theorem win_le {pre : EProg K RR M β} {test : β → S.Sym Bool} {Win : (S.SymQ → S.P.F) → β → Prop}
    (ht : ∀ b g, (test b).eval g = PMF.pure (decide (Win g b))) {bad : β → Prop} {a : ℝ≥0∞}
    (h : Always (pre.sim (eL K H) ([], [])) (fun o φ => bad o.1 ∨ φ = 0 ∨
      Pr (UF S) (fun F => Win (coe' (o.2.2.overlay F)) o.1) ≤ a) (start _ _)) :
    Ex (UF S) (fun F => EProg.winAt K (pre >>= fun b => syms K (test b)) H (coe' F)) ≤
      a + Ex (UF S) fun F => wp (pre.sim (eK K H (coe' F)) [])
        (Quantum.out fun o => if bad o.1 then 1 else 0) (start _ _) := by
  have e1 := meanOn_eK K H pre [] [] (fun F o φ => (if Win (coe' F) o.1 then 1 else 0) * nsq φ)
    (start _ _)
  have e2 := meanOn_eK K H pre [] [] (fun _ => Quantum.out fun o => if bad o.1 then 1 else 0)
    (start _ _)
  simp only [meanOn, Log.overlay_nil] at e1 e2
  rw [e2]
  refine le_trans (le_of_eq (Eq.trans (ex_congr _ fun F _ => ?_) e1)) ?_
  · rw [EProg.winAt, wp_sim_bind]
    congr 1; funext o φ
    refine (wp_syms_eval K H _ _ _ (fun b : Bool => if b then 1 else 0) φ).trans ?_
    rw [ht, ex_pure]
    by_cases e : Win (coe' F) o.1 <;> simp [e]
  have := wp_mul_nsq_le (Sub.sim (eL_sub K H) pre ([], [])) a (start _ _)
  rw [nsq_start, mul_one] at this
  refine le_trans ?_ (add_le_add this le_rfl)
  rw [← wp_add]
  refine wp_mono_always (h.mono fun o φ ho => ?_)
  rw [ex_mul_const, ← pr_eq_ex, ex_const]
  rcases ho with ho | rfl | ho
  · refine le_add_left ?_
    simp only [Quantum.out, if_pos ho]
    gcongr; exact Privacy.Pr_le_one _ _
  · simp [nsq]
  · exact le_add_right (by gcongr)

open Classical in
/-- A first part, then a test that is passed with probability `a` of its result unless `bad`. -/
theorem win_le' {pre : EProg K RR M β} {test : β → S.Sym Bool} {Win : (S.SymQ → S.P.F) → β → Prop}
    (ht : ∀ b g, (test b).eval g = PMF.pure (decide (Win g b))) {bad : β → Prop} {a : β → ℝ≥0∞}
    (h : Always (pre.sim (eL K H) ([], [])) (fun o _ => bad o.1 ∨
      Pr (UF S) (fun F => Win (coe' (o.2.2.overlay F)) o.1) ≤ a o.1) (start _ _)) :
    Ex (UF S) (fun F => EProg.winAt K (pre >>= fun b => syms K (test b)) H (coe' F)) ≤
      wp (pre.sim (eL K H) ([], [])) (fun o φ => a o.1 * nsq φ) (start _ _) + Ex (UF S) fun F => wp (pre.sim (eK K H (coe' F)) [])
        (Quantum.out fun o => if bad o.1 then 1 else 0) (start _ _) := by
  have e1 := meanOn_eK K H pre [] [] (fun F o φ => (if Win (coe' F) o.1 then 1 else 0) * nsq φ)
    (start _ _)
  have e2 := meanOn_eK K H pre [] [] (fun _ => Quantum.out fun o => if bad o.1 then 1 else 0)
    (start _ _)
  simp only [meanOn, Log.overlay_nil] at e1 e2
  rw [e2]
  refine le_trans (le_of_eq (Eq.trans (ex_congr _ fun F _ => ?_) e1)) ?_
  · rw [EProg.winAt, wp_sim_bind]
    congr 1; funext o φ
    refine (wp_syms_eval K H _ _ _ (fun b : Bool => if b then 1 else 0) φ).trans ?_
    rw [ht, ex_pure]
    by_cases e : Win (coe' F) o.1 <;> simp [e]
  rw [← wp_add]
  refine wp_mono_always (h.mono fun o φ ho => ?_)
  rw [ex_mul_const, ← pr_eq_ex, ex_const]
  rcases ho with ho | ho
  · refine le_add_left ?_
    simp only [Quantum.out, if_pos ho]
    gcongr; exact Privacy.Pr_le_one _ _
  · exact le_add_right (by gcongr)

variable (Z : Outs S u) (η : Eta S u) (G : Syms S u) (i : Fin u)

/-- One call of the joined game. -/
noncomputable def stepL (x : WX S u RR M) (s : List (Sess S u × S.H.Dig) × LC S u × Asked S) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (exec K Z η G i x s.1).sim (eL K H) s.2

def wSym : EQ K RR M → ℕ
  | .inr (.inr _) => 1
  | _ => 0

/-- Calls that can add an entry of the check hash. -/
def wHc : EQ K RR M → ℕ
  | .inl (.inl (.inl (.query _))) | .inl (.inl (.inr _)) => 1
  | _ => 0

theorem keep_asked {c : EProg K RR M α} (h : c.Cost (wSym K) 0) (s : LC S u × Asked S) (ψ) :
    Always (c.sim (eL K H) s) (fun o _ => o.2.2 = s.2) ψ := by
  have := Always.sim_cost (h := eL K H) (w := wSym K) (Inv := fun t s' _ => t = 0 → s'.2 = s.2)
    (fun _ _ _ _ a b c => b (by omega)) ?_ h (t := 0) (s := s) (ψ := ψ) fun _ => rfl
  · exact this.mono fun _ _ h => h rfl
  rintro t (x | q | q) s' ψ h
  iterate 2 exact (always_map ..).2 (.of_forall _ (fun _ _ e => h (by omega)) _)
  exact .of_forall _ (fun _ _ e => by simp [wSym] at e) _

theorem supp_add {c : EProg K RR M α} {m} (h : c.Cost (wHc K) m) {n} {s : LC S u × Asked S} {ψ}
    (hs : Supp (fun _ => True) n s.1 ψ) :
    Always (c.sim (eL K H) s) (fun o => Supp (fun _ => True) (n + m) o.2.1) ψ := by
  refine Always.sim_cost (h := eL K H) (w := wHc K) (Inv := fun t s' => Supp (fun _ => True) t s'.1)
    (fun _ _ _ _ a b c d => (b c d).trans a) ?_ h hs
  rintro t ((((I | q) | x) | f) | q | q) s' ψ h
  · exact (always_map ..).2 (co_supp (R := RC S u) _ (.inl (.act _)) h)
  · exact (always_map ..).2 (co_supp (R := RC S u) _ (.inl (.query _)) h)
  · refine (always_map ..).2 ((co_supp (R := RC S u) _ (.inr x) h).mono fun o φ h b hb => ?_)
    exact (h b hb).trans (by cases x <;> simp [wq, weight, wHc])
  · refine (always_map ..).2 ((always_cmeas_part f s'.1 ψ).mono fun o φ e b hb => ?_)
    rw [e.1]; exact h b (e.2 b hb).1
  · exact h
  · exact (always_map ..).2 fun _ _ => h

theorem cost_eask {w : EQ K RR M → ℕ} {m} (h0 : ∀ q, w (.inr (.inl q)) = 0)
    (h1 : ∀ p, w (.inl (.inl (.inr (.ask p)))) ≤ m) (fx) (q : Q S QR) :
    (eask K fx q).Cost w m := by
  have z : ∀ q, (ecall K (.inr (.inl q))).Cost w 0 := fun q => (Cost.ask _).mono (h0 q).le
  have base : ∀ q : Q S QR, ((fx q).elim (ecall K (.inr (.inl q))) pure : EProg K RR M _).Cost w m :=
    fun q => by
      cases fx q
      · exact (z q).mono (Nat.zero_le _)
      · exact .pure _ _
  rcases q with (_ | _ | _ | _ | ⟨kid, _⟩ | _) | _
  iterate 4 exact base _
  · simp only [eask]
    cases K.idx kid
    · exact (z _).mono (Nat.zero_le _)
    · exact (Cost.ask _).mono (h1 _)
  · exact ((z _).bind (m := m) fun _ =>
      ((Cost.ask _).mono (h1 _)).bind (m := 0) fun _ => .pure _ _).mono (by simp)
  · exact base _

theorem stepL_next (x : WX S u RR M) (s ψ) : Always (stepL K H Z η G i x s)
    (fun o _ => NextW i η.1 x s.2.2 o.1 o.2.2.2) ψ := by
  obtain ⟨T, L, ρ⟩ := s
  rw [stepL, always_map]
  rcases x with I | ⟨s, q⟩ | ⟨s, q⟩ | (g | ⟨j, q⟩ | _ | _ | _ | _ | ⟨x, c⟩)
  iterate 2 exact keep_asked K H ((Cost.ask _).map _) _ _
  · exact keep_asked K H ((cost_eask K (fun _ => rfl) (fun _ => le_rfl) _ _).map _) _ _
  · exact ⟨rfl, rfl⟩
  · simp only [exec, NextW, Next]
    split_ifs
    · simp only [ecall, sim_map, sim_ask, always_map, eL]
      exact fun o ho => ⟨o.1, rfl, ho⟩
    · rfl
  · rfl
  · rfl
  · exact keep_asked K H ((Cost.ask _).map _) _ _
  · exact fun _ _ => rfl
  · simp only [exec]
    split
    · exact keep_asked K H ((Cost.ask _).map _) _ _
    · rfl

/-- The entries of the check hash and the veiled values number at most `t`. -/
def Few (t : ℕ) (s : List (Sess S u × S.H.Dig) × LC S u × Asked S) (ψ : VC K (M := M)) : Prop :=
  ∃ n, n + s.1.length ≤ t ∧ Supp (fun _ => True) n s.2.1 ψ

theorem stepL_few (t) (x : WX S u RR M) (s ψ) (h : Few K t s ψ) :
    Always (stepL K H Z η G i x s) (fun o => Few K (t + wS x) o.2) ψ := by
  obtain ⟨T, L, ρ⟩ := s
  obtain ⟨n, hn, hs⟩ := h
  have key : ∀ {γ} (c : EProg K RR M γ) (T' : List (Sess S u × S.H.Dig)) m t', c.Cost (wHc K) m →
      n + m + T'.length ≤ t' → Always (((·, T') <$> c).sim (eL K H) (L, ρ))
        (fun o => Few K t' (o.1.2, o.2)) ψ := fun c T' m t' hc ht => by
    rw [sim_map, always_map]
    exact (supp_add K H hc (s := (L, ρ)) hs).mono fun o φ h => ⟨_, ht, h⟩
  rw [stepL, always_map]
  dsimp only at hn
  rcases x with I | ⟨s, q⟩ | ⟨s, q⟩ | (g | ⟨j, q⟩ | _ | _ | _ | _ | ⟨x, c⟩)
  · exact key _ _ 0 _ (Cost.ask _) hn
  · exact key _ _ 1 _ (Cost.ask _) (by simp only [wS]; omega)
  · exact key _ _ 1 _ (cost_eask K (fun _ => rfl) (fun _ => le_rfl) _ _) (by simp only [wS]; omega)
  · exact ⟨n, hn, hs⟩
  · simp only [exec]
    split_ifs
    · exact key _ _ 0 _ (Cost.ask _) hn
    · exact ⟨n, hn, hs⟩
  · exact ⟨n, hn, hs⟩
  · exact ⟨n, hn, hs⟩
  · exact key _ _ 1 _ (Cost.ask _) (by simp only [wS]; omega)
  · exact fun _ _ => ⟨n, by simp [wS]; omega, hs⟩
  · simp only [exec]
    split
    · rename_i d e
      refine key _ _ 1 _ (Cost.ask _) ?_
      have : (T.filter (·.1 ≠ x)).length < T.length := List.length_filter_lt_length_iff_exists.2
        (by
          obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 e
          exact ⟨(x, d), by simp, by simp⟩)
      simp only [wS]; omega
    · exact ⟨n, hn, hs⟩

variable {B : Adv S u RR M α} {T qE qV : ℕ}

/-- What holds where the experiment stops. -/
theorem upTo_always (hB : Bounded B T qE qV) (w k) :
    Always ((upTo K Z η G i w B k).sim (eL K H) ([], [])) (fun o φ =>
      (∀ x, o.1 = some x → AtW i η.1 (qE * S.P.nMain) x o.2.2) ∧
        Supp (fun _ => True) (T + qE) o.2.1 φ) (start _ _) := by
  rw [upTo, sim_map, always_map, sim_sim, always_map]
  refine Always.mono (Always.and
    (hoare_always (h := stepL K H Z η _ i) (·.2.2) (stepL_next K H Z η _ i)
      (hoare_stopAt w (hoare_wired K hB.eval held_init (by simp)) k) _)
    (Always.sim_cost (Inv := Few K) (fun _ _ _ _ a ⟨n, b, c⟩ => ⟨n, b.trans a, c⟩)
      (stepL_few K H Z η _ i) (cost_stopAt' w (cost_S K hB) k) (t := 0)
      ⟨0, le_rfl, supp_start_of_le (by simp)⟩)) fun o φ h => ⟨h.1, ?_⟩
  obtain ⟨n, a, b⟩ := h.2
  exact fun c d => (b c d).trans (by omega)

end Sylvanite.Suite.QPrf
