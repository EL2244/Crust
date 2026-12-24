import Sylvanite.Witness.Live
import Sylvanite.Witness.Password
/-!
The POPRIV1 game can be won. The attacker asks for one pair of sessions and tests the first request.
It wins if requests carry their inputs, or if Blind tosses no coins and requests differ.
-/
open ENNReal
set_option linter.unusedSimpArgs false
namespace Sylvanite.Witness.Pop1
open Final Final.Model Final.Scheme Privacy Witness.Live
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}
  (t : Bytes) (x₀ x₁ : List Bytes) (test : (pk ref : Bytes) → Option Bytes → Comp Q R Bool)

/-- One key, one pair of sessions, and a test of the first request. -/
def looker : M.Adv Pop1 (Pop1.Ans Leak) Bool := do
  let some (pk, ref) := (← call (RG := Pop1.Ans Leak) (.srv (.key none))).2 | pure false
  let some r ← call (RG := Pop1.Ans Leak) (.trans 0 t x₀ x₁) | pure false
  alone (hon (test pk ref r.1.2.1))

/-- The game with bit b against that attacker. -/
noncomputable def world (b : Bool) : Comp Q R Bool := keyed S fun sk pk => do
  let r ← S.session sk pk t (if b then x₁ else x₀)
  let _ ← S.session sk pk t (if b then x₀ else x₁)
  test pk (S.ref sk) r.2.1

variable {t x₀ x₁ test}

theorem real_looker (h : SameLengths x₀ x₁) (b) :
    S.real (M := M) (Prod.fst <$> wrap (trans b) (looker t x₀ x₁ test) ()) =
      M.run (hon (world S t x₀ x₁ test b)) := by
  rw [real]
  congr 1
  simp only [world, keyed, looker, wrap_bind, wrap_call, Scheme.trans, serve_bind, serve_map, serve_call,
    servers, newSeed, Omu.hon_bind, Omu.hon_map, map_bind, bind_map_left, bind_assoc, pure_def,
    Omu.hon_pure, pure_bind']
  congr 1; funext seed; congr 1; funext ⟨_, o⟩; rcases o with _ | ⟨sk, pk⟩
  · rfl
  simp only [Option.map_some, wrap_bind, wrap_call, Scheme.trans, h, not_true, if_false, serve_bind,
    serve_map, serve_call, servers, Scheme.onKey, List.nil_append, List.getElem?_cons_zero,
    Omu.hon_bind, Omu.hon_map, map_bind, bind_map_left, bind_assoc, pure_def, Omu.hon_pure,
    pure_bind', serve_pure, wrap_alone, serve_alone, Functor.map_map, id_map']

theorem looker_wins (h : SameLengths x₀ x₁) {ε δ : ℝ≥0∞}
    (h0 : Pr (M.run (hon (world S t x₀ x₁ test false))) (· = false) ≤ ε)
    (h1 : Pr (M.run (hon (world S t x₀ x₁ test true))) (· = true) ≤ δ) :
    1 - (ε + δ) ≤ S.popriv1Adv (M := M) (looker t x₀ x₁ test) := by
  rw [popriv1Adv, real_looker S h, real_looker S h, tsub_add_eq_tsub_tsub]
  exact le_sup_of_le_left (tsub_le_tsub (true_ge h0) (pr_true_eq _ ▸ h1))

/-- The attacker calls for one key and one pair. -/
theorem looker_calls (w : Pop1 → ℕ) : Calls (looker (M := M) (Leak := Leak) t x₀ x₁ test) w
    (w (.srv (.key none)) + w (.trans 0 t x₀ x₁)) := by
  refine (Cost.ask _).bind fun ⟨_, o⟩ => ?_
  rcases o with _ | ⟨pk, ref⟩; · exact .pure _ _
  refine (Cost.ask _).bind' (m := 0) (fun o => ?_) le_rfl
  cases o; exacts [.pure _ _, calls_alone ..]

theorem looker_hashes {n} (h : ∀ pk ref r, (test pk ref r).QBound n) :
    Model.Hashes (looker (M := M) (Leak := Leak) t x₀ x₁ test) n := by
  refine (Cost.ask _).bind' (m := n) (fun ⟨_, o⟩ => ?_) (by simp)
  rcases o with _ | ⟨pk, ref⟩; · exact .pure _ _
  refine (Cost.ask _).bind' (m := n) (fun o => ?_) (by simp)
  cases o; exacts [.pure _ _, Omu.cost_alone (h ..)]

/-! ### Requests that carry their inputs -/

/-- A string in front of another, so that both can be read back. -/
def glue : Bytes → Bytes → Bytes
  | [], c => 0 :: c
  | b :: a, c => 1 :: b :: glue a c

def unglue : Bytes → Bytes × Bytes
  | f :: b :: r => if f = 0 then ([], b :: r) else Prod.map (b :: ·) id (unglue r)
  | _ => ([], [])

theorem unglue_glue (a c : Bytes) : unglue (glue a c) = (a, c) := by
  induction a with
  | nil => cases c <;> simp [glue, unglue]
  | cons b a ih => simp [glue, unglue, ih]

/-- The client sends its inputs in front of the request, and the server drops them. -/
def carry : Scheme Q R Leak :=
  { S with
    blind := fun ck t xs => Prod.map id (Option.map (Prod.map (glue xs.flatten) id)) <$> S.blind ck t xs
    blindEval := fun sk t r => S.blindEval sk t (unglue r).2
    reqId := fun r => S.reqId (unglue r).2 }

/-- Nothing else changes: the same responses and outputs. -/
theorem session_carry (sk pk t xs) : (carry S).session sk pk t xs =
    (fun r => (r.1, r.2.1.map (glue xs.flatten), r.2.2)) <$> S.session sk pk t xs := by
  simp only [session, request, carry, bind_assoc, map_bind]
  congr 1; funext ⟨_, o⟩; rcases o with _ | ck; · rfl
  simp only [bind_map_left, map_bind, Functor.map_map]
  congr 1; funext ⟨_, o⟩; rcases o with _ | ⟨req, st⟩; · rfl
  simp only [Prod.map, Option.map, unglue_glue, map_bind, id]
  congr 1; funext ⟨_, o⟩; rcases o with _ | resp; · rfl
  simp only [map_bind]; rfl

/-- Does the request carry the inputs xs? -/
def carries (xs : List Bytes) (_pk _ref : Bytes) (r : Option Bytes) : Comp Q R Bool :=
  pure (decide (r.map (unglue · |>.1) = some xs.flatten))

theorem flatten_ne {x₀ x₁ : List Bytes} (h : SameLengths x₀ x₁) (ne : x₀ ≠ x₁) :
    x₁.flatten ≠ x₀.flatten := fun e => ne (List.eq_iff_flatten_eq.2 ⟨e.symm, h⟩)

theorem session_some {H : ∀ q, R q} {sk pk t xs} : ∀ r ∈ ((S.session sk pk t xs).eval H).support,
    r.2.1 = none → r.2.2.2 = none := by
  refine fun r hr => ?_
  simp only [session, eval_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨⟨_, _ | ⟨req, st⟩⟩, -, hr⟩ := hr
  · simp at hr; simp [hr]
  simp only [eval_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨⟨_, _ | resp⟩, -, hr⟩ := hr
  · simp at hr; simp [hr]
  simp only [eval_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨⟨⟨_, _⟩, _⟩, -, hr⟩ := hr
  simp at hr; simp [hr]

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- **POPRIV1 is lost if requests carry the inputs**, whenever an honest run succeeds. -/
theorem carry_broken (h : SameLengths x₀ x₁) (ne : x₀ ≠ x₁) {ε : ℝ≥0∞}
    (he : Pr (out (unif R) (once S t x₀) []) (· = false) ≤ ε) :
    1 - ε ≤ (carry S).popriv1Adv (M := rom Q R) (looker t x₀ x₁ (carries x₀)) := by
  refine le_trans (by rw [add_zero]) (looker_wins (carry S) h (δ := 0) (ε := ε) ?_ ?_)
  · rw [rom_hon]
    refine le_trans (ro_le_of_eval _ fun H _ => ?_) he
    simp only [once_keyed, world, keyed, eval_bind, eval_coin, pr_bind_ex]
    refine ex_mono _ fun s _ => ex_mono _ ?_
    rintro ⟨_, _ | ⟨sk, pk⟩⟩ -
    · exact le_rfl
    simp only [session_carry, Scheme.checked, carries, bind_map_left, eval_bind, pr_bind_ex,
      Bool.false_eq_true, if_false]
    refine ex_mono _ fun r hr => ex_le_of_le _ fun _ _ => ?_
    rcases e : r.2.1 with _ | q
    · simp [session_some S r hr e]
    · simp [unglue_glue]
  · rw [rom_hon]
    refine le_trans (ro_le_of_eval (c' := pure false) (E' := (· = true)) _ fun H _ => ?_) (by simp [out])
    refine (pr_eq_zero fun b hb => ?_).le.trans zero_le
    simp only [world, keyed, eval_bind, PMF.mem_support_bind_iff] at hb
    obtain ⟨_, -, ⟨_, _ | ⟨sk, pk⟩⟩, -, hb⟩ := hb
    · simp at hb; simp [hb]
    simp only [session_carry, carries, bind_map_left, eval_bind, PMF.mem_support_bind_iff] at hb
    obtain ⟨r, -, _, -, hb⟩ := hb
    cases e : r.2.1 <;> simp [e, unglue_glue, flatten_ne h ne] at hb <;> simp [hb]

/-! ### Blind without coins -/

/-- The request that a client makes for the inputs xs. -/
def reqOf (pk ref t : Bytes) (xs : List Bytes) : Comp Q R (Option Bytes) := do
  let some ck := (← S.validate pk (some ref)).2 | pure none
  (·.2.map Prod.fst) <$> S.blind ck t xs

/-- KeyGen succeeds and the requests for the two lists differ. -/
noncomputable def differ (t : Bytes) (x₀ x₁ : List Bytes) : Comp Q R Bool := keyed S fun sk pk => do
  let a ← reqOf S pk (S.ref sk) t x₀
  (fun b => decide (a ≠ b)) <$> reqOf S pk (S.ref sk) t x₁

/-- Is it the request for xs? -/
def replays (t : Bytes) (xs : List Bytes) (pk ref : Bytes) (r : Option Bytes) : Comp Q R Bool :=
  (fun a => decide (r = a)) <$> reqOf S pk ref t xs

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem session_reqOf {H : ∀ q, R q} {sk pk t xs} :
    ∀ r ∈ ((S.session sk pk t xs).eval H).support,
      r.2.1 ∈ ((reqOf S pk (S.ref sk) t xs).eval H).support := by
  intro r hr
  simp only [session, request, reqOf, bind_assoc, eval_bind, PMF.mem_support_bind_iff] at hr ⊢
  obtain ⟨⟨_, _ | ck⟩, h1, hr⟩ := hr
  · exact ⟨_, h1, by simp at hr; simp [hr]⟩
  refine ⟨_, h1, ?_⟩
  simp only [eval_bind, eval_map, PMF.mem_support_bind_iff, PMF.support_map] at hr ⊢
  obtain ⟨_, ⟨⟨_, _ | ⟨req, st⟩⟩, h2, rfl⟩, hr⟩ := hr
  · exact ⟨_, h2, by simp at hr; simp [hr]⟩
  refine ⟨_, h2, ?_⟩
  simp only [eval_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨⟨_, _ | resp⟩, -, hr⟩ := hr
  · simp at hr; simp [hr]
  simp only [eval_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨⟨⟨_, _⟩, _⟩, -, hr⟩ := hr
  simp at hr; simp [hr]

/-- **POPRIV1 is lost if requests are a function of the inputs** and differ. -/
theorem replay_wins (h : SameLengths x₀ x₁)
    (hd : ∀ H pk ref xs, ∃ o, Gives H (reqOf S pk ref t xs) o) {ε : ℝ≥0∞}
    (he : Pr (out (unif R) (differ S t x₀ x₁) []) (· = false) ≤ ε) :
    1 - 2 * ε ≤ S.popriv1Adv (M := rom Q R) (looker t x₀ x₁ (replays S t x₀)) := by
  rw [two_mul]
  refine looker_wins S h ?_ ?_ <;> rw [rom_hon] <;>
    refine le_trans (ro_le_of_eval _ fun H _ => ?_) he
  all_goals
    simp only [world, differ, keyed, eval_bind, eval_coin, pr_bind_ex]
    refine ex_mono _ fun s _ => ex_mono _ ?_
    rintro ⟨_, _ | ⟨sk, pk⟩⟩ -
    · simp
    obtain ⟨a, ha⟩ := hd H pk (S.ref sk) x₀
    obtain ⟨b, hb⟩ := hd H pk (S.ref sk) x₁
    simp only [replays, eval_bind, eval_map, ha, hb, PMF.pure_bind, PMF.pure_map, pr_bind_ex,
      Bool.false_eq_true, if_false, if_true]
    refine ex_le_of_le _ fun r hr => ex_le_of_le _ fun _ _ => ?_
    have := session_reqOf S r hr
    simp only [ha, hb, PMF.mem_support_pure_iff] at this
    by_cases e : a = b <;> simp [this, e, Ne.symm]

theorem stuck_reqOf (hv : ∀ H pk ref, ∃ o, Gives H (S.validate pk ref) o) (H pk ref t xs) :
    ∃ o, Gives H (reqOf (stuckRnd S) pk ref t xs) o := by
  obtain ⟨o, ho⟩ := hv H pk (some ref)
  simp only [Gives, reqOf, eval_bind]
  erw [ho, PMF.pure_bind]
  split
  exacts [((stuck_det _).map _).eval_pure H, ⟨_, rfl⟩]

/-- **A client with a stuck generator loses POPRIV1** with advantage at least `1 - 2 ε`, if Validate tosses no coins, the
lists have the same lengths, and, except with probability `ε`, KeyGen succeeds and the requests for the lists differ. -/
theorem stuck_broken (h : SameLengths x₀ x₁) (hv : ∀ H pk ref, ∃ o, Gives H (S.validate pk ref) o)
    {ε : ℝ≥0∞} (he : Pr (out (unif R) (differ (stuckRnd S) t x₀ x₁) []) (· = false) ≤ ε) :
    1 - 2 * ε ≤ (stuckRnd S).popriv1Adv (M := rom Q R)
      (looker t x₀ x₁ (replays (stuckRnd S) t x₀)) :=
  replay_wins _ h (fun H pk ref => stuck_reqOf S hv H pk ref t) he

end Sylvanite.Witness.Pop1
