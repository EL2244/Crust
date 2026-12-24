import Aggregate.Flat.Proof.Hashed.PlayAll
import Aggregate.High.Proof.CompleteLive
import Aggregate.High.Proof.Outer
import Aggregate.High.Statement.Complete
import Aggregate.Honest.Proof.Complete
open Aggregate.Flat3 Aggregate.Iop.ClaimFold Aggregate.Iop.KeyLists Aggregate.Iop.WordReading Aggregate.Reader

/-! # Near category 3: witnesses give accepted proofs -/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Circuit.Rounds Aggregate.Outer Aggregate.Hashed
open Aggregate.Flat3 hiding shapes mem_of_lookup systems known run verify core parts run_eq tallies known_length level
open Aggregate.Flat (shape single single_of)
open Aggregate.Iop.Fields (K E4)
open Aggregate.Reader (Nw cut cut_at NoSend single_tail wordsOf)

variable {A B : Type} {y : More.Pinned}

/-- The check reads of a grinding value only whether it is zero. -/
theorem on_flags {p : Flat3.Plan} {next : A → (ℕ → Flat3.Dig) → Flat3.Act B} (q : Iop Frame.Row A) (ss gs roots) :
    playOn p next q ss (gs.map (min · 1)) roots = playOn p next q ss gs roots := by
  fun_induction playOn p next q ss gs roots
  case case1 => rw [playOn]
  case case2 ih => simp only [playOn, ih]
  case case3 ih => simp only [playOn, dite_true, ih]
  case case5 ih => simp only [playOn, dite_true, ih]
  case case7 ih => simp only [List.map_cons, playOn, dite_true, ih, Flat3.draws, min_assoc, min_self]
  case case4 h => rw [playOn, dif_neg h]
  case case6 h => rw [playOn, dif_neg h]
  case case8 h => rw [List.map_cons, playOn, dif_neg h]
  case case9 h1 h2 h3 h4 h5 =>
    rw [playOn] <;> try assumption
    intro C μ k C' d ss g gs e1 e2 e3
    obtain ⟨g', gs', rfl, -⟩ := List.map_eq_cons_iff.1 e3
    exact h5 _ _ _ _ _ _ _ _ e1 e2 rfl

/-- Rounds with no tree read no root. -/
theorem on_roots {p : Flat3.Plan} {f : Flat3.Act B} (roots : ℕ → Flat3.Dig) : ∀ (P : Prot A) (ss gs), playOn p (fun _ _ => f)
    (.after P fun a => .done (some a)) ss gs roots = playOn p (fun _ _ => f) (.after P fun a => .done (some a)) ss gs 0
  | .done none, _, _ => by simp only [Iop.after, playOn]
  | .done (some _), _, _ => by simp only [Iop.after, playOn]
  | .send _ c, [], _ => by simp only [Iop.after, playOn]
  | .send _ c, .draw _ :: _, _ => by simp only [Iop.after, playOn]
  | .send _ c, .msg _ :: _, _ => by simp only [Iop.after, playOn, on_roots roots (c _)]
  | .chal _ _ c, [], _ => by simp only [Iop.after, playOn]
  | .chal _ _ c, .msg _ :: _, _ => by simp only [Iop.after, playOn]
  | .chal _ _ c, .draw _ :: _, [] => by simp only [Iop.after, playOn]
  | .chal _ _ c, .draw _ :: _, _ :: _ => by simp only [Iop.after, playOn, on_roots roots (c _)]

theorem finish_roots {f : Flat3.Act B} (a : Last y) (ss gs) (roots : ℕ → Flat3.Dig) : playOn (trees y) (fun _ _ => f) (finish y a) ss gs
    (fun _ => roots 1) = playOn (trees y) (fun _ _ => f) (finish y a) ss gs roots := by
  simp only [finish, playOn, on_roots roots, on_roots fun _ => roots 1]

/-! ## The transcript holds the second root -/

/-- After r rounds and c trees, the message of its round opens with the second root. -/
def Told (y : More.Pinned) (st : Hst) (r c : ℕ) : Prop := (said st.link.next).length = r + 1 ∧ 1 ≤ c ∧ (1 < c →
  (trees y).round 1 ≤ r ∧ (∀ j : Fin 6, ((said st.link.next).getD ((trees y).round 1) (cut [])).at j = st.roots 1 j) ∧
    ((trees y).round 1 = r → 6 ≤ st.link.msg.length))

theorem said_next (l : Flat3.Link) : said l.next = l.past.elim [] said ++ [cut l.msg] := by
  rcases l with ⟨_, _ | _, _, _⟩ <;> rfl
theorem Told.say {st : Hst} {r c} (h : Told y st r c) (w : List Word) : Told y (st.say w) r c := by
  simp only [Told, said_next, Hst.say, Link.say, List.length_append, List.length_singleton] at h ⊢
  refine ⟨h.1, h.2.1, fun hc => ?_⟩
  obtain ⟨a, b, d⟩ := h.2.2 hc
  refine ⟨a, fun j => (Eq.trans ?_ (b j)), fun e => by have := d e; omega⟩
  rcases a.eq_or_lt with e | e
  · have := d e
    have := j.2
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
      show (trees y).round 1 - _ = 0 by omega, List.getD_cons_zero, List.getD_cons_zero, cut_at _ (by unfold Nw; omega),
      cut_at _ (by unfold Nw; omega), List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
theorem Told.close {st : Hst} {r c} (h : Told y st r c) (v : Flat3.Val) : Told y { st with link := st.link.closed v } (r + 1) c := by
  have e : said (st.link.closed v).next = said st.link.next ++ [cut []] := said_next _
  refine ⟨by rw [e, List.length_append, h.1]; rfl, h.2.1, fun hc => ?_⟩
  obtain ⟨a, b, -⟩ := h.2.2 hc
  exact ⟨by omega, fun j => by rw [e, List.getD_append _ _ _ _ (by rw [h.1]; omega)]; exact b j, by omega⟩

theorem hplay_congr {odds : ℕ → ℚ} {k : A → Iop Frame.Row Unit} {gs' : List ℕ} {R : ℕ}
    {cont cont' : A → Hst → HPlan (Cell Flat3.Srt) Flat3.Val (List Word)}
    (hc : ∀ a st c o, Told y st R c → st.link.msg = [] → (trees y).Keeps (k a) R c o → cont a st = cont' a st) :
    ∀ {q : Iop Frame.Row A} {ss : List Step} {gs : List ℕ} {st : Hst} {r c o : ℕ} {b : Bool}, FollowsQ q ss → Single ss →
      (trees y).Keeps (andThen q k) r c o → r + WordReading.rounds ss = R → Told y st r c → (NoSend ss ∨ st.link.msg = []) →
      endsDrawn (ss.map shape) b = true → (b = true → st.link.msg = []) →
      hplay (trees y) odds k gs' cont q ss gs st = hplay (trees y) odds k gs' cont' q ss gs st
  | .done none, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp only [hplay, Option.elim]
  | .done (some a), ss, _, st, r, c, o, _, hf, _, hK, hr, hI, _, he, hb => by
    obtain rfl : ss = [] := by cases ss <;> exact hf
    obtain rfl : r = R := hr
    simp only [hplay, Option.elim]
    exact hc a st c o hI (hb he) hK
  | .read i t xs f, ss, gs, st, r, c, o, _, hf, hs, hK, hr, hI, hn, he, hb => by
    simp only [hplay, hplay_congr hc (fq_read hf _) hs (hK.2.2.2.2 _) hr hI hn he hb]
  | .send M f, ss, gs, st, r, c, o, _, hf, hs, hK, hr, hI, _, he, _ => by
    obtain ⟨d, ss, rfl, -, hf⟩ := fq_send hf
    rw [hplay, hplay]
    split
    · exact congrArg _ (hplay_congr (b := false) hc (hf _) (single_tail hs).1 (hK _) hr (hI.say _) (.inl (single_tail hs).2)
        he nofun)
    · rfl
  | .commit i M f, ss, gs, st, r, c, o, _, hf, hs, hK, hr, hI, hn, he, _ => by
    obtain ⟨d, ss, rfl, -, hw, hf'⟩ := fq_commit hf
    obtain ⟨rfl, k1, k2, hK⟩ := hK
    obtain rfl : i = 1 := le_antisymm (Nat.lt_succ_iff.1 k1) hI.2.1
    rw [hplay, hplay]
    split
    swap
    · rfl
    refine congrArg _ (funext fun dg => congrArg _ (hplay_congr (b := false) hc (hf' _) (single_tail hs).1 (hK _) hr ?_
      (.inl (single_tail hs).2) he nofun))
    have l := hI.1
    simp only [Told, said_next, Link.say, List.length_append, List.length_singleton, hn.resolve_left id, List.nil_append,
      Function.update_self, List.length_ofFn] at l ⊢
    refine ⟨l, by omega, fun _ => ⟨k2.le, fun j => ?_, fun _ => Nat.le_add_right _ _⟩⟩
    have := j.2
    rw [List.getD_append_right _ _ _ _ (by omega), show (trees y).round 1 - _ = 0 by omega, List.getD_cons_zero,
      cut_at _ (by unfold Nw; omega)]
  | .chal C μ f, ss, gs, st, r, c, o, _, hf, hs, hK, hr, hI, _, he, _ => by
    obtain ⟨d, ss, rfl, -, hf⟩ := fq_chal hf
    rcases gs with _ | ⟨g, gs⟩
    · simp only [hplay]
    rw [hplay, hplay]
    split
    swap
    · rfl
    refine congrArg _ (funext₂ fun i v => congrArg _ (hplay_congr (b := true) (r := r + 1) hc (hf _) hs (hK _) ?_
      ((hI.say _).close v) (.inr rfl) he fun _ => rfl))
    rw [← hr, WordReading.rounds]; omega

/-! ## Rows without their first element -/

/-- The proof words with four words dropped from each of the first rows. -/
def strip (n : ℕ) : List ℕ → List Word → List Word
  | [], π => π
  | _ :: xs, π => (π.drop 4).take n ++ strip n xs (π.drop (n + 4))

theorem first_eq {a : Last y} (h0 : eqv y.plan.k₁ a.coins 0 ≠ 0) {x : ℕ} {w : List Word} (hw : 4 ≤ w.length)
    (h : Open.ext y.plan.k₁ (Frame.row 1 w) a.coins = a.code y x) : firstOf y a x (w.drop 4) = w.take 4 := by
  rcases w with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, w⟩⟩⟩⟩
  iterate 4 simp at hw
  have e : a.code y x + Open.ext y.plan.k₁ (Frame.row 1 (List.replicate 4 0 ++ w)) a.coins =
      eqv y.plan.k₁ a.coins 0 * e4 ![a0, a1, a2, a3] := by
    rw [← h, Open.ext, Open.ext, ← sum_add_distrib, sum_eq_single 0 (fun j _ hj => ?_) fun h => (h (by simp)).elim]
    · have z : Frame.row 1 (List.replicate 4 (0 : Word) ++ w) 0 = 0 :=
        (congrArg e4 (funext fun k => by fin_cases k <;> rfl)).trans Wit.e4_zero
      rw [z, mul_zero, add_zero]
      exact congrArg (_ * e4 ·) (funext fun k => by fin_cases k <;> rfl)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      refine CharTwo.add_eq_zero.2 (congrArg (_ * e4 ·) (funext fun k => ?_))
      rw [show 4 * j.succ + k.val = 4 * j + k + 1 + 1 + 1 + 1 by omega]
      rfl
  show List.ofFn (e4.symm ((_ + Open.ext _ (Frame.row 1 (List.replicate 4 0 ++ w)) _) / _)) = _
  rw [e, mul_div_cancel_left₀ _ h0, Equiv.symm_apply_apply]
  rfl

theorem whole_strip {a : Last y} (h0 : eqv y.plan.k₁ a.coins 0 ≠ 0) {rw : ℕ → List Word}
    (hw : ∀ x, (rw x).length = 4 * 2 ^ y.plan.k₁) (r : List Word) : ∀ xs : List ℕ,
    (∀ x ∈ xs, Open.ext y.plan.k₁ (Frame.row 1 (rw x)) a.coins = a.code y x) →
    whole' y a xs (strip (4 * 2 ^ y.plan.k₁ - 4) xs (xs.flatMap rw ++ r)) = xs.flatMap rw ++ r
  | [], _ => rfl
  | x :: xs, h => by
    have := hw x
    have := Nat.two_pow_pos y.plan.k₁
    have l : ((rw x).drop 4).length = 4 * 2 ^ y.plan.k₁ - 4 := by rw [List.length_drop, hw]
    rw [List.flatMap_cons, List.append_assoc, strip, List.drop_append_of_le_length (by omega), List.take_left' l,
      List.drop_left' (by omega), whole', List.take_left' l, List.drop_left' l,
      whole_strip h0 hw r xs fun z hz => h z (.tail _ hz), first_eq h0 (by omega) (h x (.head _)), List.take_append_drop]

/-! ## The prover -/

/-- The rows of the second tree can be sent short. -/
def Short (y : More.Pinned) (a : Last y) (st : Hst) : Prop := eqv y.plan.k₁ a.coins 0 ≠ 0 ∧
  ∀ i, Open.ext y.plan.k₁ (Frame.row 1 (st.rows 1 (a.rows i))) a.coins = a.code y (a.rows i)
/-- The prover after the last rows are drawn, if g holds. -/
def lastPlan (y : More.Pinned) (g : Hst → Prop) (a : Last y) (st : Hst) : HPlan (Cell Flat3.Srt) Flat3.Val (List Word) :=
  if Short y a st ∧ g st then (hplay (trees y) oddsQ (fun u => .done (some u)) [] (fun _ _ => .done (some [])) (finish y a)
    (endSteps y) (List.replicate y.plan.c₁.n 0) st).mapOut
      (strip (4 * 2 ^ y.plan.k₁ - 4) ((univ.image fun i => (a.rows i).val).sort (· ≤ ·)))
  else .done none
/-- The state that the transcript has there. -/
def Ready (y : More.Pinned) (st : Hst) : Prop := st.link.msg = [] ∧
  (fun j : Fin 6 => ((st.link.past.elim [] said).getD ((trees y).round 1) (cut [])).at j) = st.roots 1
/-- The whole prover after the known words. -/
def prover (X : More.System K E4) (y : More.Pinned) (g : Hst → Prop) (l : Flat3.Link) (rw : ℕ → ℕ → List Word) :
    HPlan (Cell Flat3.Srt) Flat3.Val (List Word) :=
  treePlan id (Frame.tree 0) ((trees y).depth 0) (rw 0) fun dg =>
    let w := 0 :: List.ofFn (dg ((trees y).depth 0) 0)
    (hplay (trees y) oddsQ (ending y) (List.replicate y.plan.c₁.n 0) (lastPlan y g) (.after (front X) (upTo y))
      (frontSteps y.ly ++ upSteps y) (grinds y) ⟨l.say w, Function.update rw 0 (rw 0), fun _ j => w.getD (1 + j) 0,
        Function.update 0 0 dg⟩).mapOut (w ++ ·)

theorem tallies : ∀ s ∈ systems, let y := s.2.2; let gs := grinds y ++ List.replicate y.plan.c₁.n 0
    nonces y = (grinds y).map (min · 1) ∧ (grinds y).length = WordReading.rounds (frontSteps y.ly ++ upSteps y) ∧
    y.plan.c₁.n = WordReading.rounds (endSteps y) ∧ (∀ g ∈ gs, g < 512 ∧ g % 64 ≤ 57) ∧
    treesFrom (trees y) 0 + (gs.map triesOf).sum + 2 ≤ 2 ^ 32 ∧ (gs.map miss).sum ≤ 1 / 2 ^ 38 ∧
    single ((frontSteps y.ly ++ upSteps y).map shape) = true := by
  unfold treesFrom
  decide +kernel

theorem keeps_ending (a : Last y) (r) : (trees y).Keeps (ending y a) r 2 1 := by
  unfold ending; split; exacts [keeps_finish a r, trivial]

variable {n : ℕ} {s : ℕ × More.Pinned} (hm : (n, s) ∈ systems) {X : More.System K E4} (e : X.ly = s.2.ly) {l : Flat3.Link}
  (h0 : l.past = none) {rw : ℕ → ℕ → List Word}
include hm e
theorem risk (hs : SurvQ (trees s.2) (fun _ => True) (andThen (.after (front X) (upTo s.2)) (ending s.2)) rw
    ((grinds s.2 ++ List.replicate s.2.plan.c₁.n 0).map oddsQ)) : (prover X s.2 (fun _ => True) l rw).Risk
      (((grinds s.2 ++ List.replicate s.2.plan.c₁.n 0).map miss).sum : ℚ) := by
  obtain ⟨-, c1, c2, c3, -⟩ := tallies _ hm
  have fit := allFit_append.1 (fit_of _ (shapes _ hm).2.1)
  have pos (g) : (0 : ℝ) ≤ miss g := by unfold miss; split <;> norm_num
  rw [Rat.cast_list_sum, List.map_map, List.map_append, List.sum_append]
  refine treePlan_risk fun dg => risk_mapOut _ (hplay_risk (List.sum_nonneg fun x hx => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx; exact pos g) pos (fun a st hs => ?_) (follows_first hm e) fit.1 c1
    (fun g hg => odds_ok (c3 g (List.mem_append_left _ hg)).1) (by rwa [Function.update_eq_self]))
  unfold ending at hs
  split at hs
  swap
  · obtain ⟨-, _, h, -⟩ := hs; cases h
  rename_i hz
  have sh : Short s.2 a st := ⟨hz, by
    by_contra hn
    have := hs.2
    unfold Prot.check at this
    beta_reduce at this
    rw [if_neg hn] at this
    obtain ⟨-, _, h, -⟩ := this; cases h⟩
  rw [lastPlan, if_pos ⟨sh, trivial⟩, ← add_zero (List.sum _)]
  exact risk_mapOut _ (hplay_risk (cont := fun _ _ => .done (some [])) le_rfl pos (fun _ _ _ => ⟨rfl, le_rfl⟩) (follows_finish a)
    fit.2 (by rwa [List.length_replicate]) (fun g hg => odds_ok (c3 g (List.mem_append_right _ hg)).1)
    (by rwa [Lives, andThen_done, List.append_nil]))

include h0
theorem guarded : prover X s.2 (fun _ => True) l rw = prover X s.2 (Ready s.2) l rw := by
  obtain ⟨q0, -, -, -, -, ⟨-, q5⟩, -, q7, -⟩ := shapes _ hm
  refine congrArg _ (funext fun dg => congrArg _ (hplay_congr (b := false) (fun a st c o hI hn hK => ?_) (follows_first hm e)
    (single_of _ (tallies _ hm).2.2.2.2.2.2) (keeps_first e keeps_ending) (Nat.zero_add _)
    ⟨by rw [said_next]; simp [Link.say, h0], le_rfl, nofun⟩ (.inl trivial) q7 nofun))
  unfold lastPlan
  by_cases sh : Short s.2 a st
  · rw [ending, if_pos sh.1] at hK
    have := hI.1
    rw [said_next, List.length_append, List.length_singleton] at this
    have t := (hI.2.2 hK.2.1).2.1
    rw [said_next, List.getD_append _ _ _ _ (by simp only at q5; omega)] at t
    rw [if_pos ⟨sh, trivial⟩, if_pos ⟨sh, hn, funext t⟩]
  · rw [if_neg fun h => sh h.1, if_neg fun h => sh h.1]

theorem rises (keys) (hl : l.msg.length ≤ 2 ^ 13) : Rises (crank (trees s.2) keys) (prover X s.2 (Ready s.2) l rw) (2 + base 0 0)
    (treesFrom (trees s.2) 0 + ((grinds s.2 ++ List.replicate s.2.plan.c₁.n 0).map triesOf).sum) := by
  obtain ⟨-, -, -, c3, -⟩ := tallies _ hm
  obtain ⟨q0, q1, q2, -⟩ := shapes _ hm
  have fit := allFit_append.1 (fit_of _ q1)
  rw [rounds_append] at q2
  rw [List.map_append, List.sum_append]
  refine tree_rises (i := 0) (plan_small hm) rfl two_pos _ fun dg => ((hplay_rises (L := 2 ^ 14) (ss' := endSteps s.2)
    (plan_small hm) (by norm_num) (by norm_num [Nw]) (fun a st r c o hK hc hr hn _ => ?_) (follows_first hm e) fit.1
    (single_of _ (tallies _ hm).2.2.2.2.2.2) (keeps_first e keeps_ending) one_le_two (by rw [say_num, Flat3.Link.next, h0]; rfl)
    (by simp only at q2; omega) (fun g hg => (c3 g (List.mem_append_left _ hg)).2) (by simp [Link.say]; omega)
    (.inl trivial)).mono (by unfold base; show _ + (0 * _ + _) + _ ≤ _; omega) le_rfl).mapOut _
  unfold lastPlan
  split
  swap
  · trivial
  rename_i h
  rw [ending, if_pos h.1.1] at hK
  exact (hplay_rises (cont := fun _ _ => .done (some [])) (L := 2 ^ 14) (ss' := []) (n := 0) (plan_small hm) (by norm_num)
    (by norm_num [Nw]) (fun _ _ _ _ _ _ _ _ _ _ => trivial) (follows_finish a) fit.2 (single_right (single_of _ q0))
    (by rwa [andThen_done]) hc hr hn (fun g hg => (c3 g (List.mem_append_right _ hg)).2) (by simp [h.2.1])
    (.inr h.2.1)).mapOut _

omit h0 in
theorem parses {D : Flat3.Log} {π} (hw : ∀ x, (rw 0 x).length = s.2.cols) (hπ : (prover X s.2 (Ready s.2) l rw).Reaches D π) :
    Parses D (run s.2 X) l π := by
  obtain ⟨dg, full, h1⟩ := treePlan_reaches hπ
  obtain ⟨π', h2, rfl⟩ := reaches_mapOut h1
  rw [run]
  refine parses_recv (by simp) ?_
  rw [play, Flat3.on_bind, (tallies _ hm).1, on_flags]
  refine hplay_parses (st := ⟨_, _, _, _⟩) (fun a st π r c o hI hK hπ t hl hr => ?_) (follows_first hm e)
    (keeps_first e keeps_ending) (Held.commit (st := ⟨l, rw, 0, 0⟩) (fun _ h => by omega) _ full hw (fun _ h => by omega)
      (funext fun j => by simp [add_comm 1, -List.ofFn_succ])) h2
  unfold lastPlan at hπ
  split at hπ
  swap
  · cases hπ
  rename_i h
  rw [ending, if_pos h.1.1] at hK
  obtain ⟨π₁, h3, rfl⟩ := reaches_mapOut hπ
  have h4 := hplay_parses (cont := fun _ _ => .done (some [])) (next := fun _ _ t => Flat3.need (t.rest = []) t) (fun _ _ _ _ _ _ _ _ e t _ ht =>
    ⟨(), t, Flat3.yields_need.2 ⟨ht.trans (Option.some.inj e).symm, rfl⟩⟩) (follows_finish a) (by rwa [andThen_done]) hI h3
  have form : ∃ r, π₁ = ((univ.image fun i => (a.rows i).val).sort (· ≤ ·)).flatMap (st.rows 1) ++ r := by
    simp only [finish, hplay] at h3
    split at h3
    · cases h3
    obtain ⟨π₂, -, rfl⟩ := reaches_mapOut h3
    exact ⟨_, List.append_assoc _ _ _⟩
  obtain ⟨u, t', ht⟩ := h4 ⟨t.link, π₁, t.rows, t.nodes⟩ hl rfl
  obtain ⟨r, rfl⟩ := form
  obtain ⟨I1, -, I3⟩ := hI 1 hK.2.1
  have e1 := (congrArg (whole' s.2 a _) hr).trans (whole_strip h.1.1 I3 r _ fun x hx => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 ((mem_sort _).1 hx)
    exact h.1.2 i)
  have e2 : secondRoot s.2 t = st.roots 1 := by unfold secondRoot; rw [hl]; exact h.2.2
  refine ⟨u, t', ?_⟩
  show Flat3.Yields D (play (trees s.2) (finish s.2 a) (endSteps s.2) (List.replicate s.2.plan.c₁.n 0) (fun _ => secondRoot s.2 t)
    >>= fun _ t => Flat3.need (t.rest = []) t)
    { t with rest := whole' s.2 a ((univ.image fun i => (a.rows i).val).sort (· ≤ ·)) t.rest } u t'
  rw [e1, e2, play]
  erw [Flat3.on_bind]
  exact cast (congrArg (Flat3.Yields D · _ u t') (finish_roots (f := fun t => Flat3.need (t.rest = []) t) a _ _ _).symm) ht

omit hm e h0 in
theorem Proof.complete : Complete := by
  rintro F ⟨com, shown, msg, bytes⟩ w hl ⟨e, s, hs, fits, hW, acc⟩
  obtain rfl : shown = com := e
  let x : Claim := ⟨shown, shown, msg, bytes⟩
  let x' (π : List Word) : Claim := { x with bytes := bytes ++ bytesOf π }
  have hm := mem_of_lookup hs
  replace hs : systems.lookup x.cls.val = some s := hs
  change bytes.length = 1 + (listSize shown + 7) / 8 + 8 * 2236 at hl
  have len : x.words.length = 2236 := by
    rw [Claim.words, wordsOf, List.length_map, MessageClaim.chunks8_length _ _ rfl, List.length_drop]
    show (bytes.length - (1 + (listSize shown + 7) / 8) + 7) / 8 = _
    omega
  have cls (π) : (x' π).cls = x.cls := by
    cases bytes
    · simp at hl
    · rfl
  have words (π) : (x' π).words = x.words ++ π := by
    show wordsOf ((bytes ++ _).drop (1 + (listSize shown + 7) / 8)) = wordsOf (bytes.drop (1 + (listSize shown + 7) / 8)) ++ _
    rw [List.drop_append_of_le_length (by omega), Outer.words_append 2236 _ _ (by rw [List.length_drop]; omega),
      Outer.bytes_eq, Built.Toy.words_enc]
  have signers (π) : (x' π).signers = x.signers := filter_congr fun j hj => by
    have : j < 8 * ((listSize shown + 7) / 8) := mem_range.1 hj
    exact Iff.of_eq (congrArg (fun b : Fin 256 => b.val.testBit (j % 8) = true) (List.getD_append _ _ _ _ (by omega)))
  have hz : #{k | zOf s.2.MU s.2.M 19 k = none} = 42 :=
    (by decide +kernel : ∀ s ∈ systems, #{k | zOf s.2.2.MU s.2.2.M 19 k = none} = 42) _ hm
  have accs (π) : (x' π).acc s.2 = x.acc s.2 := by
    have g : ∀ i < 172, (x' π).words.getD (2064 + i) 0 = x.words.getD (2064 + i) 0 := fun i hi => by
      rw [words, List.getD_append _ _ _ _ (by omega)]
    refine congrArg₂ (· ++ ·) (List.flatMap_congr fun k _ => ?_) (List.map_congr_left fun l hl => g _ ?_)
    · split
      · rfl
      · rename_i hk
        refine List.map_congr_left fun l hl => g _ ?_
        have : #{k' | k < k' ∧ zOf s.2.MU s.2.M 19 k' = none} < 42 := by
          rw [← hz]
          exact card_lt_card ⟨fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩,
            fun h => lt_irrefl k (mem_filter.1 (h (mem_filter.2 ⟨mem_univ _, hk⟩))).2.1⟩
        have := List.mem_range.1 hl
        omega
    · have := List.mem_range.1 hl
      omega
  have stmt (π) : (x' π).statement F s.2 = x.statement F s.2 := by
    simp only [Claim.statement, cls, accs, signers, Claim.digestWords, words,
      List.take_append_of_le_length (show 2064 ≤ x.words.length by omega)]
    rfl
  have sys (π) : (x' π).system F s.2 = x.system F s.2 := by rw [Claim.system, stmt, cls]; rfl
  have kn (π u) : known F s.2 (x' π) u = known F s.2 x u := by rw [known, stmt]; rfl
  obtain ⟨rw, hw, live⟩ := runs (high_mem _ hm) (by
    rw [List.length_map, statement_length fits]; exact (shapes _ hm).2.2.2.2.2.2.2.2.2.2.1) hW
  let l (u : Flat3.Val) : Flat3.Link := ⟨x.cls, none, 0, known F s.2 x u⟩
  let rank : Option (Fin 8 → Word) × Cell Flat3.Srt → ℕ := fun
    | (none, .keys _) => 0
    | (none, _) => 1
    | (some _, c) => crank (trees s.2) (fun _ => 0) c
  let P : HPlan (Option (Fin 8 → Word) × Cell Flat3.Srt) Flat3.Val (List Word) := .ask (none, .keys shown) fun u =>
    .ask (none, .round x.cls 0 0 (cut (known F s.2 x u))) fun v =>
      (prover (x.system F s.2) s.2 (Ready s.2) (l u) rw).mapCell (keyCell (Flat3.cv v))
  obtain ⟨-, -, -, -, c4, c5, -⟩ := tallies _ hm
  have rise : Rises rank P 0 (treesFrom (trees s.2) 0 + ((grinds s.2 ++ List.replicate s.2.plan.c₁.n 0).map triesOf).sum + 2) :=
    ⟨le_rfl, by omega, fun u => ⟨le_rfl, by omega, fun v => Rises.mapCell _ (by
      rw [show rank ∘ keyCell (Flat3.cv v) = crank (trees s.2) fun _ => 0 from funext fun c => by cases c <;> rfl]
      exact (rises hm rfl rfl _ ((known_le hm fits u).trans (by norm_num))).mono (by simp [rank, base]) le_rfl)⟩⟩
  have : Nonempty (opened F).Pf := ⟨[]⟩
  have ask (π u) : verify F (x' π) u = .ask (.keys shown) fun u' => if Flat3.cv u' = Flat3.cv u then
      (· ≠ none) <$> run s.2 (x.system F s.2) ⟨l u, π, fun _ _ => none, fun _ => none⟩ else .ret False := by
    have f : (x' π).Fits s.1 := by
      simp only [Claim.Fits, signers, words, List.length_append] at fits ⊢
      exact ⟨fits.1, fits.2.1, fits.2.2.1, fits.2.2.2.1, fits.2.2.2.2.1, fits.2.2.2.2.2.1, by omega⟩
    have t : (x' π).AccTrue F s.2 := by rw [Claim.AccTrue, accs, sys]; exact acc
    simp only [verify, cls, hs, Option.elim_some, f, t, and_true, sys, kn, Claim.proof, words,
      List.drop_left' len]
    rfl
  refine (completes_of_plan (opened F) x P _ _ (rise.fresh fun _ h => h.elim) (fun u v => risk_mapCell _
    (guarded (l := l u) (X := x.system F s.2) hm rfl rfl ▸ risk hm rfl live)) rise.cost (fun (π : List Word) u v => noDraw_via (h := fun c => Common.call _)
      (fun _ _ => (trivial : True)) ?_) fun D (π : List Word) ⟨u, h1, v, h2, h3⟩ => ⟨u, h1, v, ?_, via_ends _ ?_⟩).mono c4
    ((Rat.cast_le.2 c5).trans_eq (by norm_num))
  · refine cast (congrArg Common.NoDraw (ask π u).symm) fun u' => ?_
    dsimp only
    split
    · exact noDraw_map _ (((dry_recv _).bind fun _ => (dry_on (fun _ _ => dry_pure _) _ _ _ _).bind fun _ =>
        Dry.bind (fun t => dry_on (fun _ _ => dry_pure _) _ _ _ _ _) fun _ t => dry_need _ t) _)
    · trivial
  · refine Eq.trans (congrArg (fun c => D (none, c)) ?_) h2
    have : (systems.lookup (x' π).cls.val).elim [] (fun s => known F s.2 (x' π) u) = known F s.2 x u := by
      rw [cls, hs, Option.elim_some]; exact kn π u
    exact congrArg₂ (fun b m => (Cell.round b 0 0 (cut m) : Cell Flat3.Srt)) (cls π) this
  · exact cast (congrArg (Ends _ · True) (ask π u).symm)
      ⟨u, h1, by dsimp only; rw [if_pos rfl]; exact (parses hm rfl hw (reaches_mapCell h3)).ends⟩

end Aggregate.High
