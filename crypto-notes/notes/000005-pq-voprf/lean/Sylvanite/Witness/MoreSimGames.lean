import Sylvanite.Witness.ClientGames
/-! One-session attacks on the simulation game, for any scheme and any simulator. -/
set_option linter.unusedSimpArgs false
open ENNReal
namespace Sylvanite.Final
open Model
open _root_.Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak K : Type} {M : Model Q R}

theorem adv_add_ge (p q r : PMF Bool) : p true ≤ q true + (adv p r + adv q r) := by
  have h1 : p true ≤ r true + adv p r := le_add_tsub.trans' (by rfl) |>.trans
    (add_le_add le_rfl le_sup_left) |>.trans_eq' rfl
  have h2 : r true ≤ q true + adv q r := le_add_tsub.trans (add_le_add le_rfl le_sup_right)
  calc p true ≤ (q true + adv q r) + adv p r := h1.trans (add_le_add h2 le_rfl)
    _ = _ := by ring

namespace Scheme
variable (S : Scheme Q R Leak)

/-! ### Outputs -/

/-- Makes a key, starts one session, answers it with `reply` and judges the outputs. -/
def simAnswer (mk : Comp Q R (Option (K × Bytes))) (t : Bytes) (xs : List Bytes)
    (reply : K → Bytes → Comp Q R Bytes) (judge : K → List Bytes → Comp Q R Bool) :
    Env M Leak Bool := do
  let some (k, pk) ← alone (hon mk) | pure false
  let _ ← call (RG := Cli.Ans Leak) (.load (.full pk none))
  let (_, some req) ← call (RG := Cli.Ans Leak) (.start 0 t xs) | pure false
  let r ← alone (hon (reply k req))
  let (_, some y) ← call (RG := Cli.Ans Leak) (.finish 0 r) | pure false
  alone (hon (judge k y))

def simExp (mk : Comp Q R (Option (K × Bytes))) (t : Bytes) (xs : List Bytes)
    (reply : K → Bytes → Comp Q R Bytes) (judge : K → List Bytes → Comp Q R Bool) :
    Comp Q R Bool := do
  let some (k, _, ck) ← S.loaded mk | pure false
  let (_, some (req, st)) ← S.blind ck t xs | pure false
  let r ← reply k req
  let ((_, some y), _) ← S.finalize st r | pure false
  judge k y

theorem withClients_simAnswer {lim : ℕ∞} (hl : lim ≠ 0) (mk : Comp Q R (Option (K × Bytes)))
    (t xs reply judge) : S.withClients lim (simAnswer (M := M) mk t xs reply judge) =
      M.run (hon (S.simExp mk t xs reply judge)) := by
  rw [withClients]; congr 1
  simp only [simAnswer, simExp, loaded, serve_bind, serve_alone, hon_bind, bind_map_left, bind_assoc,
    _root_.map_bind]
  congr 1; funext o
  rcases o with _ | ⟨k, pk⟩
  · rfl
  simp only [serve_bind, serve_call, clients, hon_bind, hon_map, bind_map_left, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind', _root_.map_bind]
  congr 1; funext o
  rcases o with ⟨l, _ | ck⟩
  · rfl
  simp only [List.nil_append, List.getElem?_cons_zero, Option.map_some, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext o
  rcases o with ⟨l', _ | ⟨req, st⟩⟩
  · rfl
  simp only [Option.map_some, serve_bind, serve_alone, serve_call, bind_map_left, bind_assoc, hon_bind, _root_.map_bind]
  congr 1; funext r
  simp only [clients, List.getElem?_cons_zero, Nat.cast_zero, nonpos_iff_eq_zero, hl, if_false, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind', serve_pure]
  congr 1; funext o
  rcases o with ⟨⟨l'', _ | out⟩, st'⟩
  · rfl
  · simp [Functor.map_map]

/-! ### Requests; bounds on the output experiment, and the calls and hashes of both attacks -/

/-- Makes a key, starts one session and judges the request. -/
def simLook (mk : Comp Q R (Option (K × Bytes))) (t : Bytes) (xs : List Bytes)
    (judge : K → Bytes → Comp Q R Bool) : Env M Leak Bool := do
  let some (k, pk) ← alone (hon mk) | pure false
  let _ ← call (RG := Cli.Ans Leak) (.load (.full pk none))
  let (_, some req) ← call (RG := Cli.Ans Leak) (.start 0 t xs) | pure false
  alone (hon (judge k req))

theorem withClients_simLook (lim : ℕ∞) (mk : Comp Q R (Option (K × Bytes))) (t xs judge) :
    S.withClients lim (simLook (M := M) mk t xs judge) = M.run (hon (S.lookExp mk t xs judge)) := by
  rw [withClients]; congr 1
  simp only [simLook, lookExp, loaded, serve_bind, serve_alone, hon_bind, bind_map_left, bind_assoc,
    _root_.map_bind]
  congr 1; funext o
  rcases o with _ | ⟨k, pk⟩
  · rfl
  simp only [serve_bind, serve_call, clients, hon_bind, hon_map, bind_map_left, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind', _root_.map_bind]
  congr 1; funext o
  rcases o with ⟨l, _ | ck⟩
  · rfl
  simp only [List.nil_append, List.getElem?_cons_zero, Option.map_some, hon_bind, bind_assoc, hon_pure, pure_bind, pure_def, pure_bind']
  congr 1; funext o
  rcases o with ⟨l', _ | ⟨req, st⟩⟩
  · rfl
  simp [Functor.map_map]

/-- A simulated request depends on the inputs only through their lengths. -/
theorem lookExp_simulated (X : S.ClientSim) (exact : Bool) (mk : Comp Q R (Option (K × Bytes))) (t)
    {x₀ x₁} (hx : SameLengths x₀ x₁) (judge) :
    (S.simulated X exact).lookExp mk t x₀ judge = (S.simulated X exact).lookExp mk t x₁ judge := by
  simp only [lookExp]
  congr 1; funext o
  rcases o with _ | ⟨k, pk, ck⟩
  · rfl
  simp only [simulated, bind_map_left, show x₀.map List.length = _ from hx]
  congr 1; funext o
  rcases o with ⟨l, _ | _⟩ <;> rfl

theorem adv_tri (p q r : PMF Bool) : adv p q ≤ adv p r + adv q r :=
  sup_le (tsub_le_iff_left.2 (adv_add_ge ..)) (tsub_le_iff_left.2 (add_comm (adv q r) _ ▸ adv_add_ge ..))

/-- **An attack on request privacy that looks at one request breaks simulation**, whatever the
simulator. -/
theorem privAdv_le_simAdv (X : S.ClientSim) (exact : Bool) (lim : ℕ∞)
    (mk : Comp Q R (Option (K × Bytes))) (t) {x₀ x₁} (hx : SameLengths x₀ x₁) (judge) :
    S.privAdv (atkLook (M := M) mk t x₀ x₁ judge) ≤
      S.simAdv X exact lim (simLook (M := M) mk t x₀ judge) +
        S.simAdv X exact lim (simLook (M := M) mk t x₁ judge) := by
  simp only [privAdv, simAdv, leftRight_look _ _ hx, withClients_simLook, lookExp_simulated S X exact mk t hx]
  exact adv_tri ..

variable {S} {H : ∀ q, R q} {mk : Comp Q R (Option (K × Bytes))} {t : Bytes} {ok : K → Comp Q R Bool}
  {Γ : Type} [Fintype Γ] [Nonempty Γ]

theorem simExp_ge {xs judge} {rep : K → Bytes → Γ → Comp Q R Bytes}
    (h : ∀ k pk ck l req st, some (k, pk, ck) ∈ ((S.loaded mk).eval H).support →
      (l, some (req, st)) ∈ ((S.blind ck t xs).eval H).support → true ∈ ((ok k).eval H).support →
      ∃ g, ∀ r ∈ ((rep k req g).eval H).support, ∀ o ∈ ((S.finalize st r).eval H).support,
        ∃ out, o.1.2 = some out ∧ (judge k out).eval H = PMF.pure true) :
    (Fintype.card Γ : ℝ≥0∞)⁻¹ * (S.completes mk t [xs] ok).eval H true
      ≤ (S.simExp mk t xs (guessing rep) judge).eval H true := by
  simp only [completes, simExp, eval_bind]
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
  rw [← PMF.bind_const ((S.finalize st r).eval H) (PMF.pure true)]
  refine bind_congr_support _ ?_
  rintro ⟨⟨l', o⟩, s'⟩ ho
  obtain ⟨out, rfl, e⟩ := hg r hr _ ho
  exact e

theorem mem_mapM_get {ι α : Type} {c : ι → Comp Q R α} {l : List ι} {y : List α}
    (h : y ∈ ((l.mapM c).eval H).support) (i : ℕ) {a} (e : y[i]? = some a) :
    ∃ x, l[i]? = some x ∧ a ∈ ((c x).eval H).support := by
  induction l generalizing y i with
  | nil => simp at h; simp [h] at e
  | cons x l ih =>
    simp only [List.mapM_cons, eval_bind, PMF.mem_support_bind_iff, pure_def, eval_pure,
      PMF.mem_support_pure_iff] at h
    obtain ⟨b, hb, y', hy, rfl⟩ := h
    cases i with
    | zero => exact ⟨x, rfl, by simpa [← Option.some.inj e] using hb⟩
    | succ i => exact ih hy i e

/-- Exact simulation outputs only values of the function of the key. -/
theorem simExp_exact {X : S.ClientSim} (hX : X.Names H) {xs reply} {judge : K → List Bytes → Comp Q R Bool}
    (i : ℕ) (h : ∀ k pk ck y, some (k, pk, ck) ∈ ((S.loaded mk).eval H).support →
      true ∈ ((judge k y).eval H).support → ∃ a, y[i]? = some a ∧ ∀ x, xs[i]? = some x →
        ∀ v ∈ ((S.fn pk (S.cref ck) t x).eval H).support, v.getD [] ≠ a) :
    true ∉ (((S.simulated X true).simExp mk t xs reply judge).eval H).support := by
  simp only [simExp, eval_bind, PMF.mem_support_bind_iff, not_exists, not_and]
  rintro (_ | ⟨k, pk, ck⟩) hk
  · simp
  simp only [simulated, eval_bind, eval_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, not_exists, not_and]
  rintro _ ⟨⟨l, _ | ⟨req, st⟩⟩, -, rfl⟩
  · simp
  simp only [Prod.map, Option.map_some, eval_bind, PMF.mem_support_bind_iff, not_exists, not_and]
  rintro r - o ⟨⟨⟨l', _ | d⟩, st'⟩, -, ho⟩
  · obtain rfl : o = _ := by simpa using ho
    simp
  simp only [eval_bind, PMF.mem_support_bind_iff, pure_def, eval_pure, PMF.mem_support_pure_iff] at ho
  obtain ⟨y, hy, rfl⟩ := ho
  intro hj
  obtain ⟨a, ha, hn⟩ := h k pk ck y hk hj
  obtain ⟨⟨x, δ⟩, hx, hv⟩ := mem_mapM_get hy i ha
  obtain ⟨-, l₀, hl⟩ := mem_loaded (S := S) hk
  simp only [eval_map, PMF.mem_support_map_iff, if_true, hX.full _ _ _ _ hl] at hv
  obtain ⟨v, hv, rfl⟩ := hv
  exact hn x (List.getElem?_zip_eq_some.1 hx).1 v hv rfl

theorem le_adv' {p p' : PMF Bool} (h : true ∉ p'.support) : p true ≤ adv p p' := by
  rw [adv, (PMF.apply_eq_zero_iff ..).2 h, tsub_zero]; exact le_sup_left

theorem le_simAdv {good : (∀ q, R q) → Prop} (hM : M.Lifts good) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {done : Comp Q R Bool} {X : S.ClientSim} {exact} {lim : ℕ∞} (hl : lim ≠ 0) {xs reply judge}
    (h : ∀ H, good H → c * done.eval H true ≤ (S.simExp mk t xs reply judge).eval H true ∧
      true ∉ (((S.simulated X exact).simExp mk t xs reply judge).eval H).support) :
    c * M.run (hon done) true ≤ S.simAdv X exact lim (simAnswer (M := M) mk t xs reply judge) := by
  rw [simAdv, withClients_simAnswer _ hl, withClients_simAnswer _ hl]
  exact (hM _ _ _ _ _ hc fun H g => (h H g).1).trans (le_adv' (hM.zero fun H g => (h H g).2))

end Scheme

theorem calls_simAnswer (mk : Comp Q R (Option (K × Bytes))) (t xs r j) :
    Calls (Scheme.simAnswer (M := M) (Leak := Leak) mk t xs r j) (fun _ => 1) 8 := by
  unfold Scheme.simAnswer
  repeat' first
    | exact Calls.pure _ _ _
    | with_reducible exact calls_alone _ _
    | with_reducible exact (calls_alone _ _).map _
    | with_reducible refine calls_alone_bind fun _ => ?_
    | refine calls_call_bind fun _ => ?_
    | split

theorem calls_simLook (mk : Comp Q R (Option (K × Bytes))) (t xs j) :
    Calls (Scheme.simLook (M := M) (Leak := Leak) mk t xs j) (fun _ => 1) 8 := by
  unfold Scheme.simLook
  repeat' first
    | exact Calls.pure _ _ _
    | with_reducible exact calls_alone _ _
    | with_reducible exact (calls_alone _ _).map _
    | with_reducible refine calls_alone_bind fun _ => ?_
    | refine calls_call_bind fun _ => ?_
    | split

variable {mk : Comp Q R (Option (K × Bytes))} {a b c : ℕ} (hm : mk.QBound a) {t : Bytes} {xs : List Bytes}
include hm

theorem hashes_simAnswer {reply : K → Bytes → Comp Q R Bytes} {judge : K → List Bytes → Comp Q R Bool}
    (hr : ∀ k r, (reply k r).QBound b) (hj : ∀ k y, (judge k y).QBound c) :
    Model.Hashes (Scheme.simAnswer (M := M) (Leak := Leak) mk t xs reply judge) (a + (b + c)) := by
  refine .bind (hashes_alone hm) fun o => ?_
  split
  · refine .bind' (m := b + c) (hashes_call _) (fun _ => .bind' (m := b + c) (hashes_call _) (fun o => ?_) (by simp)) (by simp)
    split
    · refine .bind (hashes_alone (hr ..)) fun _ => .bind' (m := c) (hashes_call _) (fun _ => ?_) (by simp)
      split
      · exact hashes_alone (hj ..)
      · exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _

theorem hashes_simLook {judge : K → Bytes → Comp Q R Bool} (hj : ∀ k r, (judge k r).QBound b) :
    Model.Hashes (Scheme.simLook (M := M) (Leak := Leak) mk t xs judge) (a + b) := by
  refine .bind (hashes_alone hm) fun o => ?_
  split
  · refine .bind' (m := b) (hashes_call _) (fun _ => .bind' (m := b) (hashes_call _) (fun o => ?_) (by simp)) (by simp)
    split
    · exact hashes_alone (hj ..)
    · exact .pure _ _
  · exact .pure _ _

end Sylvanite.Final
