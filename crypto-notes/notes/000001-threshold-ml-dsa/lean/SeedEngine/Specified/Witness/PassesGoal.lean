import SeedEngine.Specified.Witness.PassesAbove
import SeedEngine.Specified.Proof.JoinWhole
import SeedEngine.Specified.Proof.RealClosed
/-! # An honest batch passes in the ideal world of the whole engine

The bound holds for each function under seeds and keys for covers, and it has no term of a solver. -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Common Finset Function Classical Streaming
open SeedEngine.Setting (Has hiddenKeys)
open Setup.Setting (Serves Look idealWith hiddenSets setName)
open Setup.Proof.Feed (value ByName mix bothNamed peer_mk)
open Setup.Proof (Stored.Draws Stored.seen)
open Setup.Proof.Stored (low low_look empty mean_ideal)
open Proof.Join
open scoped ENNReal
variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P) {X : E.Profile}
  {I : Intake E} (F : P.Dg → S.short.Fn) {p : E.Plan} {wrap : E.H → ℕ → E.Msg → E.Str} {B α β : Type} {RB : B → Type}
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) {C : Finset E.Sets}

omit [E.Chosen] in
variable (C) in
/-- The function with the answers `G` in place under hidden seeds and hidden keys for covers. -/
def replaced (G : ByName S.short P) : P.Dg → S.short.Fn := fun n κ l => if S.short.keyOf l ∈ hiddenSets C then G (n, l) else F n κ l

/-- Random functions under the hidden keys are a mean over such functions on the ideal step. -/
theorem keyed_beneath (hC : ∀ U ∈ C, E.corrupt ⊆ U.1) (F₀ : S.short.Fn) (A : Joint S P B RB α) (φ : α → ℝ≥0∞) :
    mean (keyed X I C F₀ (hiddenKeys C) (beneath T F opens Z A)) φ =
      mean (bothNamed S.short P) fun a => mean ((idealWith opens Z).law (above T X I (replaced F C a.2) A)) φ := by
  rw [← mixed_keyed T X I F F₀, mixed_drawn]
  refine mean_congr _ fun a _ => ?_
  rw [above_mixed T X I _ opens Z hC, mixed_drawn]
  refine Eq.trans (mean_const (bothNamed S.short P) _).symm (mean_congr _ fun b _ => ?_)
  rw [mean_revealed, mean_revealed]
  refine mean_congr _ fun s _ => mean_congr _ fun u _ => ?_
  rw [readM_congr T (C := C) (F := F) (F' := replaced F C a.2) (G := mix F (hiddenSets C) a) (G' := mix (replaced F C a.2) ∅ b)
    (fun _ _ _ h => (if_neg h).symm) fun z h => (if_pos h).trans ((if_neg (notMem_empty _)).trans (if_pos h)).symm]

variable (known : β → S.short.Streams) (run : E.H → P.Id)

/-- All honest holders have stored in the ideal step, under one name and on terms that fit. What a corrupt holder reads is what each honest
holder of the same key reads. -/
def Kept (b : β) (f : P.Func) : Prop := ∃ n τ v, T.fits τ ∧ (∀ j ∉ E.corrupt, f.kept (run j) = some (⟨T.same j, τ, n⟩, v)) ∧
  ∀ u, ∀ i ∈ E.corrupt, ∀ j ∉ E.corrupt, ∀ w : E.Use, Has i w.key → Has j w.key →
    known b (.inl w) = value T F (Stored.seen u f) j (run j) (.inl w)

variable {known run}

theorem seen_agree {f : P.Func} {n τ v} (fit : T.fits τ) (st : ∀ j ∉ E.corrupt, f.kept (run j) = some (⟨T.same j, τ, n⟩, v)) (u : Stored.Draws P)
    (l : S.short.Label) {j j'} (hj : j ∉ E.corrupt) (hj' : j' ∉ E.corrupt) (a : Has j (S.short.keyOf l)) (a' : Has j' (S.short.keyOf l)) :
    value T F (Stored.seen u f) j (run j) l = value T F (Stored.seen u f) j' (run j') l := by
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  have set (j U) (hj : Has j (setName U)) : T.same j ∈ P.members τ (T.set U) := by
    rw [T.has τ fit]; exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hj⟩)
  unfold value
  generalize S.short.keyOf l = b at a a'
  rcases b with U | b | U
  · simp only [Stored.seen, st j hj, st j' hj', Option.map_some, Option.elim, if_pos (set j (.inl U) a), if_pos (set j' (.inl U) a')]
  · by_cases c : j = j'
    · rw [c]
    obtain rfl : b = s(j, j') := (Sym2.mem_and_mem_iff c).1 ⟨a.1, a'.1⟩
    have ne : T.same j ≠ T.same j' := T.same.injective.ne c
    have o : Setup.Setting.peer j' s(j, j') = j := by rw [Sym2.eq_swap, peer_mk]
    dsimp only
    rw [peer_mk, o]
    simp only [Stored.seen, st j hj, st j' hj', Option.bind_some, if_pos (mem_erase.2 ⟨ne.symm, mem j'⟩), if_pos (mem_erase.2 ⟨ne, mem j⟩),
      if_neg fun c => hj ((T.corrupt j).1 c), if_neg fun c => hj' ((T.corrupt j').1 c)]
    have e (a a' : Sym2 P.H) (h : a = a') : @Eq (P.Out (T.label l)) (u (.inr (n, a, T.label l))) (u (.inr (n, a', T.label l))) := by
      subst h; rfl
    exact congrArg (fun v : P.Out (T.label l) => ((some v).map (T.answer l)).getD (Classical.arbitrary _)) (e _ _ Sym2.eq_swap)
  · simp only [dif_pos a.2, Stored.seen, st j hj, st j' hj', Option.map_some, Option.elim, if_pos (set j (.inr ⟨U, a.2⟩) a),
      if_pos (set j' (.inr ⟨U, a.2⟩) a')]

theorem Kept.stored {F' : P.Dg → S.short.Fn} (hF : ∀ n κ l, ∀ i ∈ E.corrupt, Has i (S.short.keyOf l) → F n κ l = F' n κ l) (u : Stored.Draws P)
    {b x} (h : Kept T F known run b x.2) : Stored T F' known run (low opens Z u) b x := by
  obtain ⟨n, τ, v, fit, st, hk⟩ := h
  refine ⟨Stored.seen u x.2, n, fun l => if c : ∃ j ∉ E.corrupt, Has j (S.short.keyOf l) then
      value T F' (Stored.seen u x.2) c.choose (run c.choose) l else known b l, fun c => low_look .., fun j hj => ⟨_, by
        simp only [Stored.seen, st j hj]; rfl, rfl, fit, rfl⟩, fun j hj w has => ?_, fun i hi w has => ?_⟩
  · have c : ∃ j ∉ E.corrupt, Has j (S.short.keyOf (.inl w)) := ⟨j, hj, has⟩
    simp only [dif_pos c]
    exact seen_agree T F' fit st u (.inl w) hj c.choose_spec.1 has c.choose_spec.2
  · by_cases c : ∃ j ∉ E.corrupt, Has j (S.short.keyOf (.inl w))
    · simp only [dif_pos c]
      refine (hk u i hi _ c.choose_spec.1 w has c.choose_spec.2).trans ?_
      simp only [value, hF _ _ (.inl w) i hi has]
    · simp only [dif_neg c]

variable (known run) in
/-- After the messages the ideal step is in such a state, whatever the simulator and the step draw. -/
def Settles (pre : Prog B RB β) : Prop := ∀ s ∈ Z.first.support, ∀ u,
  ∀ r ∈ (lawWith (low opens Z u) (pre.via fun c => .ask (.inl c) .ret) (s, empty P)).support, Kept T F known run r.1 r.2.2

variable {T F opens Z} {pre : Prog B RB β} {z : E.H → P.Dg → Y.Beside}

theorem step_fails {N : E.Matching} (ok : E.Ok) (good : p.prog.Good N X) (fits : p.Fits X) (no : ∀ t a, ¬ p.Refused t a)
    (hw : Wraps p wrap I) {η : ℝ} (hη : Suffices X η) (st : Settles T F opens Z known run pre) {F' : P.Dg → S.short.Fn}
    (hF : ∀ n κ l, ∀ i ∈ E.corrupt, Has i (S.short.keyOf l) → F n κ l = F' n κ l) :
    mean ((idealWith opens Z).law (above T X I F' (jointRun X p wrap pre known run z))) (fun r => ind (¬ Done p r)) ≤
      p.calls * (p.prog.nodeChance + .ofReal η) := by
  rw [mean_ideal]
  exact mean_le _ fun s hs => mean_le _ fun u _ => above_passes T F' ok good fits no hw hη fun r hr =>
    (st s hs u r hr).stored T F opens Z hF u

theorem one_sub_le {l : PMF α} {A : α → Prop} {δ : ℝ} (pos : 0 ≤ δ) (h : mean l (fun a => ind (¬ A a)) ≤ .ofReal δ) :
    1 - δ ≤ (l.map A True).toReal := by
  rw [← mean_ind_true, mean_map, sub_le_iff_le_add, ← ENNReal.toReal_one]
  exact toReal_le_add_ofReal (mean_ne_top _ fun _ => ind_le_one _) pos ((mean_ind_add_not l A).ge.trans (add_le_add le_rfl h))

/-- **An honest batch passes on the ideal step of the set-up,** under any simulator whose runs store, but for the chance of a node or of a short
stream at each call. -/
theorem step_passes {N : E.Matching} (ok : E.Ok) (good : p.prog.Good N X) (fits : p.Fits X) (no : ∀ t a, ¬ p.Refused t a)
    (hw : Wraps p wrap I) {η : ℝ} (hη : Suffices X η) (st : Settles T F opens Z known run pre) {δ : ℝ} (pos : 0 ≤ δ)
    (small : p.calls * (p.prog.nodeChance + .ofReal η) ≤ .ofReal δ) :
    1 - δ ≤ (idealWith opens Z).Pr (above T X I F (Done p <$> jointRun X p wrap pre known run z)) := by
  rw [above_map, Env.Pr, Env.law_map]
  exact one_sub_le pos ((step_fails ok good fits no hw hη st fun _ _ _ _ _ _ => rfl).trans small)

theorem keyed_beneath_map {γ : Type} (f : α → γ) (F₀ D) (A : Joint S P B RB α) :
    keyed X I C F₀ D (beneath T F opens Z (f <$> A)) = (keyed X I C F₀ D (beneath T F opens Z A)).map f := by
  have e : beneath T F opens Z (f <$> A) = f <$> beneath T F opens Z A := by
    simp only [beneath_eq, gated, aside, serve_map, Functor.map_map, _root_.map_bind]
  simp only [e, keyed, exposed, serve_map, Functor.map_map, via_map, Env.law_map, PMF.map_bind, PMF.map_comp]
  rfl

/-- **An honest batch passes in the ideal world of the whole engine.** Take the premises of the claims, any function under seeds and keys for
covers, and any simulator of the set-up whose runs store. Then the chance of a pass falls short of one by at most the chance of a node or of a short stream
at each call, and the price. -/
theorem goal_ge {M : E.Program → E.Matching} {s : Sizes} (h : Premises S X M C s) (hC : ∀ U ∈ C, E.corrupt ⊆ U.1) (fits : p.Fits X)
    (no : ∀ t a, ¬ p.Refused t a) (hw : Wraps p wrap I) (st : Settles T F opens Z known run pre) {δ : ℝ} (pos : 0 ≤ δ)
    (small : p.calls * (p.prog.nodeChance + .ofReal s.η) ≤ .ofReal δ) {N n m}
    (hN : Counted (Done p <$> jointRun X p wrap pre known run z) N n m) :
    1 - δ - price Y X s N n m ≤ goal T X I F opens Z C M (Done p <$> jointRun X p wrap pre known run z) := by
  have good := (h.profile.good _ _ (fits.parse p.salt fun _ _ => rfl)).1
  have a := (abs_le.1 ((abs_apply_sub_le _ _ True).trans (Proof.realizesUnkeyed E Y S X M C s h I (Classical.arbitrary _) _ _ N n m
    (keeps_beneath T F opens Z hN)))).2
  have b : 1 - δ ≤ (keyed X I C (Classical.arbitrary _) (hiddenKeys C)
      (beneath T F opens Z (Done p <$> jointRun X p wrap pre known run z)) True).toReal := by
    rw [keyed_beneath_map]
    refine one_sub_le pos ((keyed_beneath T F opens Z hC ..).trans_le (mean_le _ fun a _ => le_trans ?_ small))
    exact step_fails h.setting good fits no hw h.suffices' st fun _ _ l i hi has =>
      (if_neg fun c => not_hidden hC hi has (mem_sdiff.1 c).1).symm
  unfold goal
  linarith

end SeedEngine.Specified.Witness
