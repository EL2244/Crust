import Graupel.Adaptive.Keygen.Proof.RoundsBack.Parts.Mild
import Graupel.Adaptive.Keygen.Proof.Rounds.Costs
/-! # A last echo passes only on a common digest, but for a guessed tag -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Part.Agree
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Echo)
open Net (Seat Base Far World string)
open Rounds (Joint Move Tag Calm tracked moves fell tracked_eq)
open Hidden
open scoped ENNReal
set_option exponentiation.threshold 600
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {h : Seat N} {α : Type}
  {shown : J.KeyName → Prop}

/-! ## Guesses -/
/-- The chance that the guess g meets its cell. -/
def hit (Y : Sheet J) (g : Tag J × Key) : ℝ≥0∞ := (Y (.inr g.1)).elim (1 / 2 ^ 256) fun v : Key => ind (v = g.2)
def hits (L : List (Tag J × Key)) (Y : Sheet J) : ℝ≥0∞ := (L.map (hit Y)).sum
theorem hits_even (L : List (Tag J × Key)) (z) (Y : Sheet J) (e : Y z = none) :
    mean (laws (Wire.Cell.law J.late) (fun _ : Tag J => unif Key) z) (fun v => hits L (update Y z (some v))) = hits L Y := by
  induction L with
  | nil => exact mean_const ..
  | cons g L ih =>
    simp only [hits, List.map_cons, List.sum_cons] at ih ⊢
    rw [mean_add, ih]
    congr 1
    by_cases q : Sum.inr g.1 = z
    · subst q
      simp only [hit, update_self, e, Option.elim_some, Option.elim_none]
      exact (mean_ind_eq (unif Key) g.2).trans ((unif_apply _).trans (by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div]; norm_num))
    · simp only [hit, update_of_ne q, mean_const]
theorem floor_risk (L) (x) (u : Rounds.Left T J F h) : mean (floor loads c h x u) (fun r => hits L r.2.2.1) ≤ hits L u.2.1 :=
  under_risk (w := fun s : Sheet J × Rounds.Pot J h => hits L s.1) (both_risk _ _ _ fun z Y e => (hits_even L z Y e).le) _ x u
theorem floor_keeps {z v} (x) (u : Rounds.Left T J F h) (e : u.2.1 z = some v) : ∀ r ∈ (floor loads c h x u).support, r.2.2.1 z = some v :=
  under_inv (I := fun s : Sheet J × Rounds.Pot J h => s.1 z = some v) (fun x s e r m =>
    (both_step _ _ x s r m z).elim (·.trans e) fun f => nomatch f.2.symm.trans e) _ x u e
/-- An honest party that has not ended on the digest of the run that is to pass. -/
def Missing (j : Seat N) (i : ℕ) (u : Rounds.Front J × Finset Party) (y : Net.Run N × Seat N) : Prop :=
  (u.1.world.runs j)[i]? = some y.1 ∧ j.party ∉ u.2 ∧ y.2 ≠ j ∧ y.2.party ∉ u.2 ∧ ¬ Kept u.1.world y.2 y.1.dg
def cell (j : Seat N) (i : ℕ) (u : Rounds.Front J) (y : Net.Run N × Seat N) : Tag J :=
  (((u.lines j i).names y.2.party, min j y.2, max j y.2), .final, y.2, j, y.1.dg, [])
def guess : Move T J F → Rounds.Front J × Finset Party → List (Tag J × Key)
  | .pass j i t, u => if e : ∃ y, Missing j i u y then [(cell j i u.1 e.choose, t e.choose.2)] else []
  | _, _ => []
def isPass : Move T J F → Bool | .pass .. => true | _ => false
variable (s : Crs (Far N h))
/-- The game with the test, which records the guesses. -/
def noting (x : Move T J F) (u : List (Tag J × Key) × Rounds.Front J × Finset Party) :=
  (fun r => (r.1, guess x u.2 ++ u.1, r.2)) <$> agreeing (Rounds.own T J F (string s)) x u.2
variable (loads c) (φ : α → Rounds.Front J × Finset Party → Wire.Stage J.late T N F → Rounds.Table' J → ℝ≥0∞)
def worth (X : Prog (Move T J F) (Move.Ans T J F) α) (L : List (Tag J × Key)) (u : Rounds.Front J × Finset Party)
    (y : Rounds.Left T J F h) : ℝ≥0∞ :=
  mean (lawWith (under (floor loads c h) (noting s)) X ((L, u), y)) fun r =>
    φ r.1 r.2.1.2 r.2.2.1 (fun z => r.2.2.2.1 (.inl z)) + hits r.2.1.1 r.2.2.2.1
def value (H : (x : Move T J F) → State T J F h → PMF (x.Ans T J F × State T J F h)) (X : Prog (Move T J F) (Move.Ans T J F) α)
    (u : State T J F h) : ℝ≥0∞ := mean (lawWith H X u) fun r => φ r.1 r.2.1 r.2.2.1 fun z => r.2.2.2.1 (.inl z)
variable {loads c s φ}
theorem worth_ask (x k L u y) : worth loads c s φ (.ask x k) L u y = mean (strict T J loads F c h (string s) x (u, y)) fun r =>
    worth loads c s φ (k r.1) (guess x u ++ L) r.2.1 r.2.2 := by
  refine (mean_bind ..).trans ?_
  simp only [under, noting, lawWith_map, mean_map]
  rfl
/-- A tag may be drawn early. -/
theorem worth_early (X L u v) (Y : Sheet J) (z) (t : Tag J) (e : Y (.inr t) = none) : worth loads c s φ X L u (v, Y, z) =
    mean (unif Key) fun x => worth loads c s φ X L u (v, update Y (.inr t) (some x), z) :=
  (((early_both (laws (Wire.Cell.law J.late) fun _ : Tag J => unif Key) (Rounds.tossed J h false) (.inr t)).under
    (Rounds.within T J loads F c h)).under (noting s)).law X
    (fun r => φ r.1 r.2.1.2 r.2.2.1 (fun z => r.2.2.2.1 (.inl z)) + hits r.2.1.1 r.2.2.2.1) (fun a y b => by
    dsimp only
    rw [mean_add, hits_even _ _ _ b]
    refine congrArg (· + _) ((mean_const ..).symm.trans (congrArg _ (funext fun x => congrArg _ (funext fun z => ?_))))
    exact (update_of_ne Sum.inl_ne_inr ..).symm) ((L, u), v, Y, z) e
def IsTag : Asked T J F → Prop | .inr (.inl (.inr _)) => True | _ => False
theorem floor_tag (t : Tag J) (v : Wire.Stage J.late T N F) (Y : Sheet J) (z) : floor loads c h (.inr (.inl (.inr t))) (v, Y, z) =
    (Rounds.ground J (.inr t) Y).map fun r => (r.1, v, r.2, z) := by
  simp only [under, Rounds.within, lawWith_map, lawWith_call, Keygen.Links.both, PMF.map_comp]; rfl
/-- Reads of tags that nobody sees change nothing. -/
theorem worth_touch {β : Type} {p : Prog _ _ β} (e : Calm (IsTag (T := T) (J := J) (F := F)) (fun _ => True) p) (X L u y) :
    mean (lawWith (floor loads c h) p y) (fun r => worth loads c s φ X L u r.2) = worth loads c s φ X L u y := by
  induction p generalizing y with
  | ret a => exact mean_pure ..
  | draw l k ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b (e b) y)).trans (mean_const ..))
  | ask x k ih =>
    refine (mean_bind ..).trans ((mean_congr _ fun r _ => ih r.1 (e.2 _) r.2).trans ?_)
    obtain ⟨v, Y, z⟩ := y
    rcases x with _ | (_ | t) | _ <;> try exact e.1.elim
    rw [floor_tag, mean_map]
    rcases q : Y (.inr t) with _ | x
    · rw [Rounds.ground, ro_none _ q, mean_map]; exact (worth_early _ _ _ _ _ _ t q).symm
    · rw [Rounds.ground, ro_some _ q, mean_pure]
/-- A guess that has met its cell counts in full. -/
theorem one_le_worth (X : Prog (Move T J F) (Move.Ans T J F) α) {L u} {y : Rounds.Left T J F h} {g} (m : g ∈ L) (e : y.2.1 (.inr g.1) = some g.2) :
    1 ≤ worth loads c s φ X L u y := by
  refine (mean_const _ 1).ge.trans (mean_mono _ fun r q => ?_)
  obtain ⟨a, b⟩ := lawWith_inv (Inv := fun r : (List (Tag J × Key) × Rounds.Front J × Finset Party) × Rounds.Left T J F h =>
    g ∈ r.1.1 ∧ r.2.2.1 (.inr g.1) = some g.2) (fun x u i r q => ⟨by
      obtain ⟨_, q', rfl⟩ := (PMF.mem_support_map_iff ..).1 q
      obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 q'
      exact List.mem_append_right _ i.1,
    under_inv (I := fun y : Rounds.Left T J F h => y.2.1 (.inr g.1) = some g.2) floor_keeps _ x u i.2 r q⟩) X ⟨m, e⟩ r q
  refine le_add_left (le_trans ?_ (List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map_of_mem a)))
  rw [hit, b]; exact (ind_pos rfl).ge
theorem each_post {Q σ β : Type} {R : Q → Type} {g : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} {f : Fin n → Prog Q R β} {P : Fin n → β → σ → Prop}
    (post : ∀ i u, ∀ r ∈ (lawWith g (f i) u).support, P i r.1 r.2) (keep : ∀ i a x u, P i a u → ∀ r ∈ (g x u).support, P i a r.2) (u) :
    ∀ r ∈ (lawWith g (each n f) u).support, ∀ i, P i (r.1 i) r.2 := by
  induction n generalizing u with
  | zero => exact fun _ _ i => i.elim0
  | succ n ih =>
    intro r m i
    obtain ⟨a, m₁, m₂⟩ := mem_lawWith_seq.1 m
    obtain ⟨b, m₃, m₄⟩ := mem_lawWith_seq.1 m₂
    rw [mem_lawWith_pure.1 m₄]
    refine Fin.cases ?_ (fun i => ?_) i
    · exact lawWith_inv (keep 0 a.1) _ (post 0 u a m₁) b m₃
    · exact ih (fun i => post i.succ) (fun i => keep i.succ) _ b m₃ i
theorem tested_post {C l j e d x t} {k : Seat N} (ne : k ≠ j) (live : k.party ∉ C) (u : Rounds.Left T J F h) :
    ∀ r ∈ (lawWith (floor loads c h) (Rounds.tested (Rounds.own T J F (string s)).tag C l j e d x t) u).support, r.1 →
      r.2.2.1 (.inr ((l.names k.party, min j k, max j k), e, k, j, d, x k)) = some (t k) := fun r m ok => by
  obtain ⟨y, m', rfl⟩ := mem_lawWith_map.1 m
  refine each_post (P := fun (i : Seat N) (a : Prop) (y : Rounds.Left T J F h) => i ≠ j ∧ i.party ∉ C → a →
    y.2.1 (.inr ((l.names i.party, min j i, max j i), e, i, j, d, x i)) = some (t i)) (fun i ⟨v, Y, z⟩ r m q a => ?_)
    (fun i a x u p r m q b => floor_keeps x u (p q b) r m) u y m' k ⟨ne, live⟩ (ok k)
  rw [if_pos q] at m
  obtain ⟨w, m₂, rfl⟩ := mem_lawWith_map.1 m
  erw [lawWith_call, floor_tag] at m₂
  obtain ⟨w, m₃, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₂
  dsimp only at a ⊢
  rw [(mem_ro _ m₃).1, update_self, a]

/-! ## The game with no test lies under the recorded guesses -/
theorem loose_le (one : ∀ f u v t, φ f u v t ≤ 1) (X : Prog (Move T J F) (Move.Ans T J F) α) (L u y) :
    value φ (loose T J loads F c h (string s)) X (u, y) ≤ worth loads c s φ X L u y := by
  induction X generalizing L u y with
  | ret a => exact ((mean_pure ..).trans_le le_self_add).trans_eq (Eq.symm (mean_pure ..))
  | draw l k ih => exact (mean_bind ..).trans_le ((mean_mono _ fun b _ => ih b L u y).trans_eq (mean_bind ..).symm)
  | ask x k ih =>
    rw [worth_ask]
    refine (mean_bind ..).trans_le ?_
    by_cases same : agreeing (Rounds.own T J F (string s)) x u = tracked 1 (Rounds.own T J F (string s)) x u
    · simp only [strict, loose, under, same]
      exact mean_mono _ fun r _ => ih r.1 _ r.2.1 r.2.2
    rcases x with _ | _ | _ | _ | ⟨j, i, t⟩ | _ | _ | _ | _ <;> try exact (same rfl).elim
    have no : ¬ Agreed u.1.world u.2 j i := fun q => same (if_pos q)
    have right : agreeing (Rounds.own T J F (string s)) (.pass j i t) u = pure (false, u) := if_neg no
    rw [right, tracked_eq] at same
    simp only [strict, loose, under, right, tracked_eq, lawWith_map, mean_map, lawWith_pure, mean_pure, fell]
    simp only [moves] at same ⊢
    rcases run : (u.1.world.runs j)[i]? with _ | a
    · rw [run] at same; exact (same rfl).elim
    rcases kept : a.kept with _ | e
    · simp only [run, kept, Option.bind_some, Option.map_none, Option.elim_none] at same; exact (same rfl).elim
    simp only [run, kept, Option.bind_some, Option.map_some, Option.elim_some] at same ⊢
    split_ifs at same ⊢ with l
    · exact (same rfl).elim
    have some : ∃ y, Missing j i u y := by
      by_contra n
      refine no ⟨a, run, fun k live => by_contra fun q => n ⟨(a, k), run, fun f => l (.inl f), ?_, live, q⟩⟩
      rintro rfl
      exact q ⟨a, List.mem_of_getElem? run, rfl, by rw [kept]; rfl⟩
    obtain ⟨p₁, -, p₂, p₃, -⟩ := some.choose_spec
    rw [mean_lawWith_seq, ← worth_touch (p := Rounds.tested (Rounds.own T J F (string s)).tag u.2 (u.1.lines j i) j .final a.dg (fun _ => []) t)
      (.map (.each fun _ => .ite ⟨trivial, fun _ => trivial⟩ trivial) fun _ => trivial)]
    refine mean_mono _ fun r m => ?_
    split_ifs with ok
    · refine (mean_le_one _ fun _ => mean_le_one _ fun _ => one ..).trans (one_le_worth _ (g := (cell j i u.1 some.choose, t some.choose.2))
        (List.mem_append_left _ (by rw [guess, dif_pos some]; exact List.mem_singleton_self _)) ?_)
      rw [cell, ← Option.some.inj (run.symm.trans p₁)]
      exact tested_post p₂ p₃ _ r m ok
    · exact (mean_pure ..).trans_le (ih false _ u r.2)

/-! ## The recorded guesses seldom meet their cells -/
theorem downed_eq (x : Move T J F) (r C) : downed T F J x r C = fell x r C := by
  rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | (cases r <;> rfl)
variable (shown h) in
def Well (u : Rounds.Front J × Finset Party) (Y : Sheet J) : Prop := Sane h shown u Y ∧ Plain shown u.1 u.2
theorem strict_step (x : Move T J F) {u} {y : Rounds.Left T J F h} (ok : Well h shown u y.2.1) (fit : Fitting T F J shown u.2 x) :
    ∀ r ∈ (strict T J loads F c h (string s) x (u, y)).support, Well h shown r.2.1 r.2.2.2.1 ∧ r.2.1.2 = fell x r.1 u.2 := fun r m => by
  obtain ⟨w, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  have go (pass : ∀ j i t, x = .pass j i t → Agreed u.1.world u.2 j i)
      (m : w ∈ (lawWith (floor loads c h) (tracked 1 (Rounds.own T J F (string s)) x u) y).support) :
      Well h shown w.1.2 w.2.2.1 ∧ w.1.2.2 = fell x w.1.1 u.2 := by
    rw [tracked_eq] at m
    obtain ⟨a, m₂, rfl⟩ := mem_lawWith_map.1 m
    obtain ⟨b, b'⟩ := moves_sane s x u.1 y ok.1 (by rintro z rfl; exact fit) pass a m₂
    exact ⟨⟨⟨b, b'.mono (Free.mono (fun _ _ => id) (sub_fell ..))⟩, fun j i k ne live =>
      lawWith_leaves (moves_plain _ x ok.2 fit) _ a m₂ j i k ne fun q => live (sub_fell _ _ _ q)⟩, rfl⟩
  rcases x with _ | _ | _ | _ | ⟨j, i, t⟩ | _ | _ | _ | _ <;> try exact go nofun m'
  by_cases q : Agreed u.1.world u.2 j i
  · exact go (by rintro _ _ _ ⟨⟩; exact q) (by rwa [agreeing, if_pos q] at m')
  · rw [agreeing, if_neg q] at m'
    rw [mem_lawWith_pure.1 m']; exact ⟨ok, rfl⟩
theorem guess_le (x : Move T J F) {u} {Y : Sheet J} (ok : Well h shown u Y) : hits (guess x u) Y ≤ (isPass x).toNat / 2 ^ 256 := by
  rcases x with _ | _ | _ | _ | ⟨j, i, t⟩ | _ | _ | _ | _ <;> try exact zero_le
  rw [guess]
  split_ifs with e
  swap
  · exact zero_le
  obtain ⟨-, a, ne, b, d⟩ := e.choose_spec
  have blank : Y (.inr (cell j i u.1 e.choose)) = none := by_contra fun q =>
    (ok.1.2 _ q rfl).elim b (·.elim a (·.elim d (ok.2 j i _ ne b)))
  simp [hits, hit, blank, isPass]
theorem worth_le (X : Prog (Move T J F) (Move.Ans T J F) α) {M L u} {y : Rounds.Left T J F h} (fair : Discreet T F J shown u.2 X) (few : Law.Calls isPass X M)
    (ok : Well h shown u y.2.1) : worth loads c s φ X L u y ≤ value φ (strict T J loads F c h (string s)) X (u, y) + (hits L y.2.1 + M / 2 ^ 256) := by
  induction X generalizing M L u y with
  | ret a => exact (mean_pure ..).trans_le (add_le_add (Eq.ge (mean_pure ..)) le_self_add)
  | draw l k ih =>
    refine (mean_bind ..).trans_le ((mean_mono _ fun b m => ih b (fair b) (few b m) ok).trans_eq ?_)
    rw [mean_add_const]; exact congrArg (· + _) (mean_bind ..).symm
  | ask x k ih =>
    rw [worth_ask]
    refine (mean_mono _ fun r m => ih r.1 ((strict_step x ok fair.1 r m).2 ▸ downed_eq x r.1 u.2 ▸ fair.2 _) (few.2 _) (strict_step x ok fair.1 r m).1).trans ?_
    rw [mean_add, mean_add_const]
    refine add_le_add (le_of_eq (mean_bind ..).symm) ?_
    refine (add_le_add_left (under_risk (w := fun y : Rounds.Left T J F h => hits (guess x u ++ L) y.2.1) (floor_risk _) _ x (u, y)) _).trans ?_
    rw [hits, List.map_append, List.sum_append, add_comm (List.sum _), add_assoc]
    refine add_le_add_right ((add_le_add_left (guess_le x ok) _).trans_eq ?_) _
    rw [← ENNReal.add_div, ← Nat.cast_add, Nat.add_sub_cancel' few.1]

/-! ## The caller -/
theorem fair_map {β : Type} {C} {X : Prog (Move T J F) (Move.Ans T J F) α} (f : α → β) (e : Discreet T F J shown C X) :
    Discreet T F J shown C (f <$> X) := by
  induction X generalizing C with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (e b)
  | ask x k ih => exact ⟨e.1, fun r => ih r (e.2 r)⟩
theorem fair_watching {C} {X : Prog (Move T J F) (Move.Ans T J F) α} (e : Discreet T F J shown C X) (u) :
    Discreet T F J shown C (X.serve (watching T J F h) u) := by
  induction X generalizing C u with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (e b) u
  | ask x k ih => exact ⟨e.1, fun r => ih r (e.2 r) _⟩
theorem _root_.Graupel.Adaptive.Keygen.RoundsBack.filters : Filters := fun T N J E F shown A z => by
  refine fair_map _ ?_
  generalize (∅ : Finset Party) = C
  generalize A z = X
  induction X generalizing C with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b C
  | ask x k ih =>
    rcases x with _ | _ | _ | ⟨j, i, r, x, t, n⟩ | _ | _ | t | _ | _ <;> try exact ⟨trivial, fun r => ih r _⟩
    · by_cases q : Fitting T F J shown C (.reply j i r x t n)
      · simp only [Prog.serve, if_pos q]; exact ⟨q, fun r => ih r C⟩
      · simp only [Prog.serve, if_neg q]; exact ih none C
    by_cases q : Fitting T F J shown C (.look t)
    · simp only [Prog.serve, if_pos q]; exact ⟨q, fun r => ih r C⟩
    · simp only [Prog.serve, if_neg q]; exact ih none C
end Graupel.Adaptive.Keygen.RoundsBack.Part.Agree
namespace Graupel.Adaptive.Keygen.RoundsBack.Part
open Common Agree
open scoped ENNReal
theorem agrees : Agrees := fun T N J loads E F c h shown A qH q M m s φ => by
  intro _ plain fair count one
  have few : Law.Calls isPass (wary T J F h A (Net.string s)) M := Law.calls_map.2 (Keygen.Whole.Counting.serve_one (o := isPass)
    (h := watching T J F h) (fun x _ => ⟨le_rfl, fun _ => trivial⟩) (Rounds.fewer (o := isPass) (fun x => by cases x <;> first | exact Nat.zero_le _ | exact le_rfl) (count.later _)) _)
  refine (loose_le one _ [] _ _).trans ((worth_le _ (fair_map _ (fair_watching (fair _) _)) few
    ⟨⟨fun _ _ m => absurd m List.not_mem_nil, fun _ q => absurd rfl q⟩, fun _ _ _ _ _ => plain⟩).trans
    (add_le_add_right ?_ _))
  rw [hits, List.map_nil, List.sum_nil, zero_add]
  exact ENNReal.div_le_div_right (le_mul_of_one_le_left' (by norm_num)) _
end Graupel.Adaptive.Keygen.RoundsBack.Part
