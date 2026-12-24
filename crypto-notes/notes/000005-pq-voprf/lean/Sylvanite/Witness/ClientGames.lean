import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Final.AverageRom
/-!
Attacks on the client games with one session, or one pair of sessions for POPRIV2, for any scheme: each
game played by the attacker is a short explicit experiment.
-/
set_option linter.unusedSimpArgs false
open ENNReal
namespace Sylvanite.Final
open Model
open _root_.Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α β σ G G' : Type}
  {RG : G → Type} {RG' : G' → Type}

namespace Model
/-- An inequality between two hashing programs that holds under every function in `ok` holds in `M`. -/
def Lifts (M : Model Q R) (ok : (∀ q, R q) → Prop) : Prop :=
  ∀ (c : ℝ≥0∞) (a b : Comp Q R Bool) x y, c ≠ ⊤ → (∀ H, ok H → c * a.eval H x ≤ b.eval H y) →
    c * M.run (hon a) x ≤ M.run (hon b) y

theorem Pointwise.lifts {ok} (h : M.Pointwise ok) : M.Lifts ok := fun c a b x y hc hab => by
  obtain ⟨A⟩ := h
  have e : ∀ (p : PMF Bool) z, p z = Pr p (· = z) := fun p z => by
    simp [Pr, PMF.toOuterMeasure_apply_singleton]
  rw [e, e, A.avg, A.avg, ← MeasureTheory.lintegral_const_mul' _ _ hc]
  refine MeasureTheory.lintegral_mono fun ω => ?_
  simp only [at_run_hon, ← e]
  exact hab _ (A.hok ω)

theorem lifts_rom [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] :
    (rom Q R).Lifts fun _ => True := Pointwise.rom.lifts

theorem lifts_fixed (H : ∀ q, R q) : (fixed H).Lifts (· = H) := (Pointwise.fixed H).lifts

theorem Lifts.zero {ok} (h : M.Lifts ok) {a : Comp Q R Bool}
    (ha : ∀ H, ok H → true ∉ (a.eval H).support) : true ∉ (M.run (hon a)).support := by
  have := h 1 a (pure false) true true one_ne_top fun H hH => by
    rw [(PMF.apply_eq_zero_iff ..).2 (ha H hH)]; simp
  rw [← PMF.apply_eq_zero_iff]
  have e : M.run (hon (pure false : Comp Q R Bool)) = PMF.pure false :=
    (congrArg _ (funext fun _ => PMF.pure_map ..)).trans (PMF.bind_const _ (PMF.pure false))
  rw [e, one_mul] at this
  simpa using this
end Model

namespace Scheme
variable (S : Scheme Q R Leak) {K : Type}

/-- The attacker makes a key with secret `k`; the client validates it. -/
def loaded (mk : Comp Q R (Option (K × Bytes))) : Comp Q R (Option (K × Bytes × S.CK)) := do
  let some (k, pk) ← mk | pure none
  (fun o => o.2.map (k, pk, ·)) <$> S.validate pk none

/-! ### Verifiability -/

/-- Makes a key, starts one session and answers it with `reply`. -/
def answer (mk : Comp Q R (Option (K × Bytes))) (t : Bytes) (xs : List Bytes)
    (reply : K → Bytes → Comp Q R Bytes) : Env M Leak Unit := do
  let some (k, pk) ← alone (hon mk) | pure ()
  let _ ← call (RG := Cli.Ans Leak) (.load (.full pk none))
  let (_, some req) ← call (RG := Cli.Ans Leak) (.start 0 t xs) | pure ()
  let r ← alone (hon (reply k req))
  let _ ← call (RG := Cli.Ans Leak) (.finish 0 r)
  pure ()

/-- Returns `false` if the client accepts the reply and an output is wrong. -/
def answerExp (mk : Comp Q R (Option (K × Bytes))) (t : Bytes) (xs : List Bytes)
    (reply : K → Bytes → Comp Q R Bytes) : Comp Q R Bool := do
  let some (k, pk, ck) ← S.loaded mk | pure true
  let (_, some (req, st)) ← S.blind ck t xs | pure true
  let r ← reply k req
  let ((_, some out), _) ← S.finalize st r | pure true
  (· && true) <$> agrees S [(S.cref ck, pk)] ⟨S.cref ck, t, xs, out⟩

theorem verifAdv_answer {lim : ℕ∞} (hl : lim ≠ 0) (mk : Comp Q R (Option (K × Bytes))) (t xs reply) :
    S.verifAdv lim (answer (M := M) mk t xs reply) = M.run (hon (S.answerExp mk t xs reply)) false := by
  rw [verifAdv]; congr 2
  simp only [answer, answerExp, loaded, serve_bind, serve_alone, hon_bind, bind_map_left, bind_assoc]
  congr 1; funext o
  rcases o with _ | ⟨k, pk⟩
  · rfl
  simp only [serve_bind, serve_call, clients, hon_bind, hon_map, bind_map_left, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext o
  rcases o with ⟨l, _ | ck⟩
  · rfl
  simp only [List.nil_append, List.getElem?_cons_zero, Option.map_some, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext o
  rcases o with ⟨l', _ | ⟨req, st⟩⟩
  · rfl
  simp only [Option.map_some, serve_bind, serve_alone, serve_call, bind_map_left, bind_assoc, hon_bind]
  congr 1; funext r
  simp only [clients, List.getElem?_cons_zero, Nat.cast_zero, nonpos_iff_eq_zero, hl, if_false, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind', serve_pure]
  congr 1; funext o
  rcases o with ⟨⟨l'', _ | out⟩, st'⟩
  · rfl
  · simp [every]

/-! ### POPRIV2 -/

/-- Starts one pair, answers with `reply` and `reply'`, and judges the outputs. -/
def answerPair (mk : Comp Q R (Option (K × Bytes))) (t : Bytes) (x₀ x₁ : List Bytes)
    (reply reply' : K → Bytes → Comp Q R Bytes) (judge : K → List Bytes × List Bytes → Comp Q R Bool) :
    M.Adv Pop2 (Pop2.Ans Leak) Bool := do
  let some (k, pk) ← alone (hon mk) | pure false
  let _ ← call (RG := Pop2.Ans Leak) (.load (.full pk none))
  let ((_, some req), (_, some req')) ← call (RG := Pop2.Ans Leak) (.req 0 0 t x₀ x₁) | pure false
  let r ← alone (hon (reply k req))
  let r' ← alone (hon (reply' k req'))
  let _ ← call (RG := Pop2.Ans Leak) (.fin 0 false r)
  let (_, _, some y) ← call (RG := Pop2.Ans Leak) (.fin 0 true r') | pure false
  alone (hon (judge k y))

def pairExp (mk : Comp Q R (Option (K × Bytes))) (t : Bytes) (x₀ x₁ : List Bytes)
    (reply reply' : K → Bytes → Comp Q R Bytes) (judge : K → List Bytes × List Bytes → Comp Q R Bool)
    (b : Bool) : Comp Q R Bool := do
  let some (k, _, ck) ← S.loaded mk | pure false
  let o ← S.blind ck t (if b then x₁ else x₀)
  let o' ← S.blind ck t (if b then x₀ else x₁)
  let (some (req, st), some (req', st')) := (o.2, o'.2) | pure false
  let r ← reply k req
  let r' ← reply' k req'
  let y ← S.finalize st r
  let y' ← S.finalize st' r'
  (inOrder b y.1.2 y'.1.2).elim (pure false) (judge k)

theorem pairs_answerPair {lim : ℕ∞} (hl : 2 ≤ lim) (mk : Comp Q R (Option (K × Bytes))) {t x₀ x₁}
    (hx : SameLengths x₀ x₁) (reply reply' judge) (b : Bool) :
    S.withClients lim (Prod.fst <$> wrap (pairs b) (answerPair (M := M) mk t x₀ x₁ reply reply' judge)
      ([], fun _ => none))
      = M.run (hon (S.pairExp mk t x₀ x₁ reply reply' judge b)) := by
  have h0 : ¬ lim ≤ (0 : ℕ) := fun h => absurd (hl.trans h) (by simp)
  have h1 : ¬ lim ≤ (0 + 1 : ℕ) := fun h => absurd (hl.trans h) (by simp)
  rw [withClients]; congr 1
  simp only [answerPair, pairExp, loaded, wrap_bind, wrap_alone, serve_bind, serve_alone, serve_map, hon_bind,
    bind_map_left, bind_assoc, _root_.map_bind]
  congr 1; funext o
  rcases o with _ | ⟨k, pk⟩
  · rfl
  simp only [wrap_bind, wrap_call, pairs, loadRef, Functor.map_map, serve_bind, serve_map, serve_call, clients, hon_bind, hon_map, bind_map_left, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind', _root_.map_bind]
  congr 1; funext o
  rcases o with ⟨l, _ | ck⟩
  · rfl
  have hf : Fair [some (S.cref ck)] 0 0 x₀ x₁ := ⟨rfl, rfl, hx⟩
  simp only [hf, not_true, if_false, ite_self, serve_bind, serve_call, serve_pure, clients, List.nil_append, List.getElem?_cons_zero, Option.map_some, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext o
  congr 1; funext o'
  rcases o with ⟨l, _ | ⟨req, st⟩⟩
  · rfl
  rcases o' with ⟨l', _ | ⟨req', st'⟩⟩
  · rfl
  simp only [Option.map_some, wrap_bind, wrap_alone, wrap_call, pairs, serve_bind, serve_map, serve_alone, serve_call, bind_map_left, bind_assoc, hon_bind, _root_.map_bind, serve_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext r
  congr 1; funext r'
  simp only [clients, List.cons_append, List.nil_append, Nat.mul_zero, Bool.toNat_false, Bool.toNat_true, Nat.add_zero, List.getElem?_cons_zero, h0, if_false, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext y
  rcases y with ⟨⟨l₁, y⟩, s₁⟩
  have h2 : ¬ lim ≤ (if y.isSome then 0 else 1 : ℕ) := by split_ifs; exacts [h0, h1]
  simp only [List.set_cons_zero, Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, h2, if_false, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext y'
  rcases y' with ⟨⟨l₂, y'⟩, s₂⟩
  rcases y with _ | y <;> rcases y' with _ | y' <;> simp [inOrder, Functor.map_map] <;> rfl

/-! ### Request privacy -/

/-- Starts one session and judges the request. -/
def atkLook (mk : Comp Q R (Option (K × Bytes))) (t : Bytes) (x₀ x₁ : List Bytes)
    (judge : K → Bytes → Comp Q R Bool) : M.Adv (Cli Sides) (Cli.Ans Leak) Bool := do
  let some (k, pk) ← alone (hon mk) | pure false
  let _ ← call (RG := Cli.Ans Leak) (.load (.full pk none))
  let (_, some req) ← call (RG := Cli.Ans Leak) (.start 0 t (x₀, 0, x₁)) | pure false
  alone (hon (judge k req))

def lookExp (mk : Comp Q R (Option (K × Bytes))) (t : Bytes) (xs : List Bytes)
    (judge : K → Bytes → Comp Q R Bool) : Comp Q R Bool := do
  let some (k, _, ck) ← S.loaded mk | pure false
  let (_, some (req, _)) ← S.blind ck t xs | pure false
  judge k req

theorem leftRight_look (mk : Comp Q R (Option (K × Bytes))) {t x₀ x₁} (hx : SameLengths x₀ x₁) (judge)
    (b : Bool) :
    S.withClients ⊤ (Prod.fst <$> wrap (leftRight b) (atkLook (M := M) mk t x₀ x₁ judge) [])
      = M.run (hon (S.lookExp mk t (if b then x₁ else x₀) judge)) := by
  rw [withClients]; congr 1
  simp only [atkLook, lookExp, loaded, wrap_bind, wrap_alone, serve_bind, serve_alone, serve_map, hon_bind,
    bind_map_left, bind_assoc, _root_.map_bind]
  congr 1; funext o
  rcases o with _ | ⟨k, pk⟩
  · rfl
  simp only [wrap_bind, wrap_call, leftRight, loadRef, serve_bind, serve_map, serve_call, clients, hon_bind, hon_map, bind_map_left, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind', _root_.map_bind]
  congr 1; funext o
  rcases o with ⟨l, _ | ck⟩
  · rfl
  have hf : Fair [some (S.cref ck)] 0 0 x₀ x₁ := ⟨rfl, rfl, hx⟩
  simp only [hf, not_true, if_false, ite_self, serve_map, serve_call, bind_map_left, clients, List.nil_append, List.getElem?_cons_zero, Option.map_some, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext o
  rcases o with ⟨l, _ | ⟨req, st⟩⟩
  · rfl
  simp [Functor.map_map]

/-! ### Lower bounds for a fixed hash function -/

theorem bind_le {α β γ} {p : PMF α} {f : α → PMF β} {g : α → PMF γ} {x y} {c : ℝ≥0∞}
    (h : ∀ a ∈ p.support, c * f a x ≤ g a y) : c * p.bind f x ≤ p.bind g y := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [mul_left_comm]; gcongr; exact h a ha
  · rw [(PMF.apply_eq_zero_iff ..).2 ha]; simp

theorem le_bind_of {α β} {p : PMF α} {f : α → PMF β} {y} (h : ∀ a ∈ p.support, f a = PMF.pure y) :
    1 ≤ p.bind f y := by
  rw [bind_congr_support p h, PMF.bind_const]; simp

theorem guess_le {Γ β} [Fintype Γ] [Nonempty Γ] {f : Γ → PMF β} {y} (g : Γ) (h : 1 ≤ f g y) :
    (Fintype.card Γ : ℝ≥0∞)⁻¹ ≤ (PMF.uniformOfFintype Γ).bind f y := by
  rw [PMF.bind_apply]
  refine le_trans ?_ (ENNReal.le_tsum g)
  rw [PMF.uniformOfFintype_apply]
  exact le_mul_of_one_le_right' h

theorem le_of_true {p : PMF Bool} {c d : ℝ≥0∞} (h : true ∈ p.support → c ≤ d) : c * p true ≤ d := by
  by_cases e : true ∈ p.support
  · exact (mul_le_of_le_one_right' (p.coe_le_one _)).trans (h e)
  · rw [(PMF.apply_eq_zero_iff ..).2 e]; simp

theorem le_adv {p p' : PMF Bool} (h : true ∉ p.support) : p' true ≤ adv p p' := by
  rw [adv, (PMF.apply_eq_zero_iff ..).2 h, tsub_zero]; exact le_sup_right

/-- The key is made and accepted, Blind returns on each list of inputs, and `ok` holds. -/
def completes (mk : Comp Q R (Option (K × Bytes))) (t : Bytes) (xs : List (List Bytes))
    (ok : K → Comp Q R Bool) : Comp Q R Bool := do
  let some (k, _, ck) ← S.loaded mk | pure false
  let b ← every (xs.map fun x => (·.2.isSome) <$> S.blind ck t x)
  if b then ok k else pure false

variable {S} {H : ∀ q, R q} {mk : Comp Q R (Option (K × Bytes))} {t : Bytes} {ok : K → Comp Q R Bool}
  {Γ : Type} [Fintype Γ] [Nonempty Γ]

/-- A reply on a uniform guess. -/
noncomputable def guessing (rep : K → Bytes → Γ → Comp Q R Bytes) (k : K) (req : Bytes) :
    Comp Q R Bytes := Comp.coin (PMF.uniformOfFintype Γ) >>= rep k req

theorem answerExp_ge {xs} {rep : K → Bytes → Γ → Comp Q R Bytes}
    (h : ∀ k pk ck l req st, some (k, pk, ck) ∈ ((S.loaded mk).eval H).support →
      (l, some (req, st)) ∈ ((S.blind ck t xs).eval H).support → true ∈ ((ok k).eval H).support →
      ∃ g, ∀ r ∈ ((rep k req g).eval H).support, ∀ o ∈ ((S.finalize st r).eval H).support,
        ∃ out, o.1.2 = some out ∧
          (agrees S [(S.cref ck, pk)] ⟨S.cref ck, t, xs, out⟩).eval H = PMF.pure false) :
    (Fintype.card Γ : ℝ≥0∞)⁻¹ * (S.completes mk t [xs] ok).eval H true
      ≤ (S.answerExp mk t xs (guessing rep)).eval H false := by
  simp only [completes, answerExp, eval_bind]
  refine bind_le ?_
  rintro (_ | ⟨k, pk, ck⟩) hk
  · simp
  simp only [List.map, every, eval_bind, eval_map, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  refine bind_le ?_
  rintro ⟨l, _ | ⟨req, st⟩⟩ hb
  · simp
  simp only [pure_def, eval_pure, PMF.pure_bind, Option.isSome_some, Bool.and_self, if_true, guessing, eval_bind, eval_coin, PMF.bind_bind]
  refine le_of_true fun ho => ?_
  obtain ⟨g, hg⟩ := h _ _ _ _ _ _ hk hb ho
  refine guess_le g (le_bind_of fun r hr => ?_)
  rw [← PMF.bind_const ((S.finalize st r).eval H) (PMF.pure false)]
  refine bind_congr_support _ ?_
  rintro ⟨⟨l', o⟩, s'⟩ ho
  obtain ⟨out, rfl, e⟩ := hg r hr _ ho
  simp [e, PMF.pure_map]

theorem pairExp_ge {x₀ x₁} {rep : K → Bytes → Γ → Comp Q R Bytes} {rep' judge}
    (h : ∀ k pk ck l req st l' req' st', some (k, pk, ck) ∈ ((S.loaded mk).eval H).support →
      (l, some (req, st)) ∈ ((S.blind ck t x₁).eval H).support →
      (l', some (req', st')) ∈ ((S.blind ck t x₀).eval H).support → true ∈ ((ok k).eval H).support →
      ∃ g, ∀ r ∈ ((rep k req g).eval H).support, ∀ r' ∈ ((rep' k req').eval H).support,
        ∀ o ∈ ((S.finalize st r).eval H).support, ∀ o' ∈ ((S.finalize st' r').eval H).support,
        ∃ y y', o.1.2 = some y ∧ o'.1.2 = some y' ∧ (judge k (y', y)).eval H = PMF.pure true) :
    (Fintype.card Γ : ℝ≥0∞)⁻¹ * (S.completes mk t [x₁, x₀] ok).eval H true
      ≤ (S.pairExp mk t x₀ x₁ (guessing rep) rep' judge true).eval H true := by
  simp only [completes, pairExp, eval_bind]
  refine bind_le ?_
  rintro (_ | ⟨k, pk, ck⟩) hk
  · simp
  simp only [List.map, every, eval_bind, eval_map, PMF.bind_map, PMF.bind_bind, Function.comp_def, if_true]
  refine bind_le ?_
  rintro ⟨l, o⟩ hb
  refine bind_le ?_
  rintro ⟨l', o'⟩ hb'
  rcases o with _ | ⟨req, st⟩
  · simp
  rcases o' with _ | ⟨req', st'⟩
  · simp
  simp only [pure_def, eval_pure, PMF.pure_bind, Option.isSome_some, Bool.and_self, if_true, guessing, eval_bind, eval_coin, PMF.bind_bind]
  refine le_of_true fun ho => ?_
  obtain ⟨g, hg⟩ := h _ _ _ _ _ _ _ _ _ hk hb hb' ho
  refine guess_le g (le_bind_of fun r hr => ?_)
  refine (bind_congr_support _ fun r' hr' => ?_).trans (PMF.bind_const ..)
  refine (bind_congr_support _ fun o ho => ?_).trans (PMF.bind_const ..)
  refine (bind_congr_support _ fun o' ho' => ?_).trans (PMF.bind_const ..)
  obtain ⟨y, y', e, e', j⟩ := hg r hr r' hr' o ho o' ho'
  simp [e, e', inOrder, j]

theorem pairExp_false {x₀ x₁} {rep rep' : K → Bytes → Comp Q R Bytes} {judge}
    (h : ∀ k pk ck l req st y y', some (k, pk, ck) ∈ ((S.loaded mk).eval H).support →
      (l, some (req, st)) ∈ ((S.blind ck t x₀).eval H).support →
      ∀ r ∈ ((rep k req).eval H).support, ∀ o ∈ ((S.finalize st r).eval H).support,
        o.1.2 = some y → true ∉ ((judge k (y, y')).eval H).support) :
    true ∉ ((S.pairExp mk t x₀ x₁ rep rep' judge false).eval H).support := by
  simp only [pairExp, eval_bind, PMF.mem_support_bind_iff, not_exists, not_and]
  rintro (_ | ⟨k, pk, ck⟩) hk
  · simp
  simp only [eval_bind, PMF.mem_support_bind_iff, not_exists, not_and]
  rintro ⟨l, o⟩ hb ⟨l', o'⟩ -
  rcases o with _ | ⟨req, st⟩
  · simp
  rcases o' with _ | ⟨req', st'⟩
  · simp
  simp only [eval_bind, PMF.mem_support_bind_iff, not_exists, not_and]
  rintro r hr r' - ⟨⟨a, _ | y⟩, s⟩ ho ⟨⟨a', _ | y'⟩, s'⟩ -
  · simp [inOrder]
  · simp [inOrder]
  · simp [inOrder]
  · exact h _ _ _ _ _ _ y y' hk hb r hr _ ho rfl

theorem lookExp_ge {xs judge}
    (h : ∀ k pk ck l req st, some (k, pk, ck) ∈ ((S.loaded mk).eval H).support →
      (l, some (req, st)) ∈ ((S.blind ck t xs).eval H).support → true ∈ ((ok k).eval H).support →
      (judge k req).eval H = PMF.pure true) :
    (S.completes mk t [xs] ok).eval H true ≤ (S.lookExp mk t xs judge).eval H true := by
  rw [← one_mul ((S.completes mk t [xs] ok).eval H true)]
  simp only [completes, lookExp, eval_bind]
  refine bind_le ?_
  rintro (_ | ⟨k, pk, ck⟩) hk
  · simp
  simp only [List.map, every, eval_bind, eval_map, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  refine bind_le ?_
  rintro ⟨l, _ | ⟨req, st⟩⟩ hb
  · simp
  simp only [pure_def, eval_pure, PMF.pure_bind, Option.isSome_some, Bool.and_self, if_true]
  exact le_of_true fun ho => by simp [h _ _ _ _ _ _ hk hb ho]

theorem lookExp_false {xs judge}
    (h : ∀ k pk ck l req st, some (k, pk, ck) ∈ ((S.loaded mk).eval H).support →
      (l, some (req, st)) ∈ ((S.blind ck t xs).eval H).support →
      true ∉ ((judge k req).eval H).support) :
    true ∉ ((S.lookExp mk t xs judge).eval H).support := by
  simp only [lookExp, eval_bind, PMF.mem_support_bind_iff, not_exists, not_and]
  rintro (_ | ⟨k, pk, ck⟩) hk
  · simp
  simp only [eval_bind, PMF.mem_support_bind_iff, not_exists, not_and]
  rintro ⟨l, _ | ⟨req, st⟩⟩ hb
  · simp
  exact h _ _ _ _ _ _ hk hb

theorem mem_loaded {k pk ck} (h : some (k, pk, ck) ∈ ((S.loaded mk).eval H).support) :
    some (k, pk) ∈ (mk.eval H).support ∧ ∃ l, (l, some ck) ∈ ((S.validate pk none).eval H).support := by
  simp only [loaded, eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨_ | ⟨k', pk'⟩, h1, h⟩ := h
  · simp at h
  simp only [eval_map, PMF.mem_support_map_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨l, _⟩, h2, c, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨h1, l, h2⟩

/-! ### The advantages -/
variable {good : (∀ q, R q) → Prop} (hM : M.Lifts good) {c : ℝ≥0∞} (hc : c ≠ ⊤) {done : Comp Q R Bool}
include hM

include hc in
theorem le_verifAdv {lim : ℕ∞} (hl : lim ≠ 0) {xs reply}
    (h : ∀ H, good H → c * done.eval H true ≤ (S.answerExp mk t xs reply).eval H false) :
    c * M.run (hon done) true ≤ S.verifAdv lim (answer (M := M) mk t xs reply) := by
  rw [verifAdv_answer _ hl]; exact hM _ _ _ _ _ hc h

include hc in
theorem le_popriv2Adv {lim : ℕ∞} (hl : 2 ≤ lim) {x₀ x₁} (hx : SameLengths x₀ x₁) {reply reply' judge}
    (h : ∀ H, good H → c * done.eval H true ≤ (S.pairExp mk t x₀ x₁ reply reply' judge true).eval H true ∧
      true ∉ ((S.pairExp mk t x₀ x₁ reply reply' judge false).eval H).support) :
    c * M.run (hon done) true ≤ S.popriv2Adv lim (answerPair (M := M) mk t x₀ x₁ reply reply' judge) := by
  rw [popriv2Adv, pairs_answerPair _ hl _ hx, pairs_answerPair _ hl _ hx]
  exact (hM _ _ _ _ _ hc fun H g => (h H g).1).trans (le_adv (hM.zero fun H g => (h H g).2))

theorem le_privAdv {x₀ x₁} (hx : SameLengths x₀ x₁) {judge}
    (h : ∀ H, good H → done.eval H true ≤ (S.lookExp mk t x₁ judge).eval H true ∧
      true ∉ ((S.lookExp mk t x₀ judge).eval H).support) :
    M.run (hon done) true ≤ S.privAdv (atkLook (M := M) mk t x₀ x₁ judge) := by
  rw [privAdv, leftRight_look _ _ hx, leftRight_look _ _ hx, ← one_mul (M.run _ true)]
  exact (hM _ _ _ _ _ one_ne_top fun H g => (one_mul _).trans_le (h H g).1).trans
    (le_adv (hM.zero fun H g => (h H g).2))

end Scheme
end Sylvanite.Final

/-! ### The attackers make few queries -/
namespace Sylvanite.Final
open Model
open _root_.Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak K G α : Type} {M : Model Q R} {RG : G → Type}

theorem hashes_alone {c : Comp Q R α} {n} (h : c.QBound n) : Model.Hashes (alone (hon c) : M.Adv G RG α) n :=
  have : (hon c : M.Prog α).Cost (Sum.elim M.cost fun _ => 1) n :=
    Cost.subst (fun q => Cost.ask (w := Sum.elim M.cost fun _ => 1) (Sum.inr q)) h
  Cost.subst (fun q => Cost.ask (w := Sum.elim (Sum.elim M.cost fun _ => 1) fun _ => 0) (Sum.inl q)) this

theorem hashes_call (q : G) : Model.Hashes (call q : M.Adv G RG _) 0 := Cost.ask _

/-- At most `2 ^ 76` hash queries and eight calls of the game's oracles. -/
structure Few (A : M.Adv G RG α) : Prop where
  hashes : Model.Hashes A (2 ^ 76)
  calls : Calls A (fun _ => 1) 8

theorem calls_alone (c : M.Prog α) (n) : Calls (alone c : M.Adv G RG α) (fun _ => 1) n :=
  (Calls.alone _ _).mono n.zero_le

theorem calls_alone_bind {β} {c : M.Prog α} {k : α → M.Adv G RG β} {n} (h : ∀ a, Calls (k a) (fun _ => 1) n) :
    Calls (alone c >>= k) (fun _ => 1) n := .bind' (Calls.alone _ _) h (by simp)

theorem calls_call_bind {β} {q : G} {k : RG q → M.Adv G RG β} {n} (h : ∀ a, Calls (k a) (fun _ => 1) n) :
    Calls (call q >>= k) (fun _ => 1) (n + 1) := .bind' (Calls.call _ _) h (by omega)

theorem calls_answer (mk : Comp Q R (Option (K × Bytes))) (t xs reply) :
    Calls (Scheme.answer (M := M) (Leak := Leak) mk t xs reply) (fun _ => 1) 8 := by
  unfold Scheme.answer
  repeat' first
    | exact Calls.pure _ _ _
    | with_reducible exact calls_alone _ _
    | with_reducible exact (calls_alone _ _).map _
    | with_reducible refine calls_alone_bind fun _ => ?_
    | refine calls_call_bind fun _ => ?_
    | split

theorem calls_answerPair (mk : Comp Q R (Option (K × Bytes))) (t x₀ x₁ r r' j) :
    Calls (Scheme.answerPair (M := M) (Leak := Leak) mk t x₀ x₁ r r' j) (fun _ => 1) 8 := by
  unfold Scheme.answerPair
  repeat' first
    | exact Calls.pure _ _ _
    | with_reducible exact calls_alone _ _
    | with_reducible exact (calls_alone _ _).map _
    | with_reducible refine calls_alone_bind fun _ => ?_
    | refine calls_call_bind fun _ => ?_
    | split

theorem calls_look (mk : Comp Q R (Option (K × Bytes))) (t x₀ x₁ j) :
    Calls (Scheme.atkLook (M := M) (Leak := Leak) mk t x₀ x₁ j) (fun _ => 1) 8 := by
  unfold Scheme.atkLook
  repeat' first
    | exact Calls.pure _ _ _
    | with_reducible exact calls_alone _ _
    | with_reducible exact (calls_alone _ _).map _
    | with_reducible refine calls_alone_bind fun _ => ?_
    | refine calls_call_bind fun _ => ?_
    | split

variable {mk : Comp Q R (Option (K × Bytes))} {a b c d : ℕ} (hm : mk.QBound a) {t : Bytes}
include hm

theorem hashes_answer {xs} {reply : K → Bytes → Comp Q R Bytes} (hr : ∀ k r, (reply k r).QBound b) :
    Model.Hashes (Scheme.answer (M := M) (Leak := Leak) mk t xs reply) (a + b) := by
  refine .bind (hashes_alone hm) fun o => ?_
  split
  · refine .bind' (m := b) (hashes_call _) (fun _ => .bind' (m := b) (hashes_call _) (fun o => ?_) (by simp)) (by simp)
    split
    · exact .bind' (hashes_alone (hr ..)) (fun _ => .bind' (hashes_call _) (fun _ => .pure _ 0) le_rfl) le_rfl
    · exact .pure _ _
  · exact .pure _ _

theorem hashes_answerPair {x₀ x₁} {reply reply' : K → Bytes → Comp Q R Bytes} {judge}
    (hr : ∀ k r, (reply k r).QBound b) (hr' : ∀ k r, (reply' k r).QBound c) (hj : ∀ k y, (judge k y).QBound d) :
    Model.Hashes (Scheme.answerPair (M := M) (Leak := Leak) mk t x₀ x₁ reply reply' judge) (a + (b + (c + d))) := by
  refine .bind (hashes_alone hm) fun o => ?_
  split
  · refine .bind' (m := b + (c + d)) (hashes_call _)
      (fun _ => .bind' (m := b + (c + d)) (hashes_call _) (fun o => ?_) (by simp)) (by simp)
    split
    · refine .bind (hashes_alone (hr ..)) fun _ => .bind (hashes_alone (hr' ..)) fun _ =>
        .bind' (m := d) (hashes_call _) (fun _ => .bind' (m := d) (hashes_call _) (fun o => ?_) (by simp)) (by simp)
      split
      · exact hashes_alone (hj ..)
      · exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _

theorem hashes_look {x₀ x₁} {judge : K → Bytes → Comp Q R Bool} (hj : ∀ k r, (judge k r).QBound b) :
    Model.Hashes (Scheme.atkLook (M := M) (Leak := Leak) mk t x₀ x₁ judge) (a + b) := by
  refine .bind (hashes_alone hm) fun o => ?_
  split
  · refine .bind' (m := b) (hashes_call _) (fun _ => .bind' (m := b) (hashes_call _) (fun o => ?_) (by simp)) (by simp)
    split
    · exact hashes_alone (hj ..)
    · exact .pure _ _
  · exact .pure _ _

end Sylvanite.Final

