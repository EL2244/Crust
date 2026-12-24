import Aggregate.Flat3.Proof.OpenSound
import Aggregate.Flat3.Statement.Levels
import Aggregate.Inner.Statement.Parameters
open Aggregate.Iop.Fields

/-! # The opening at category 3: steps, trees, lines and the size of the list -/

noncomputable section
namespace Aggregate.Flat3
section
open Aggregate.Iop.Inner
instance (c : Open.Code) : Decidable c.Ok := by unfold Open.Code.Ok; infer_instance
instance decBoundaries (Q : ℕ) (κ : ℚ) : ∀ gs lvs c, Decidable (BoundariesOk Q κ gs lvs c)
  | [_], [], _ => by unfold BoundariesOk; infer_instance
  | _ :: gs, lv :: rest, c =>
    have := decBoundaries Q κ gs rest (lv.code c.n)
    @decidable_of_iff _ _ (BoundariesOk.eq_2 ..).symm.to_iff inferInstance
  | [], [], _ | [], _ :: _, _ | _ :: _ :: _, [], _ => isFalse id

/-- Each line of the opening meets 2^-203, and the list of tables has 964 members at most. -/
theorem lines : ∀ x ∈ systems, 1 ≤ x.2.group.kappa ∧ Open.Code.Ok { x.2.code with queries := 0 } ∧
    ((2 ^ 32 + 2 ^ 31) * x.2.code.L : ℕ) / ((2 ^ 256 : ℕ) : ℚ) ≤ 1 / 2 ^ 203 ∧ x.2.code.fold (2 ^ 256) ≤ 1 / 2 ^ 203 ∧
    BoundariesOk (2 ^ 256) (1 / 2 ^ 203) x.2.pow x.2.levels x.2.code ∧ x.2.code.L ≤ 964 ∧ x.2.lo ≤ x.2.n := by
  decide +kernel

end

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Open Aggregate.Iop.StreamProof
open Aggregate.Iop.Fields (K E4)

/-! ## Steps -/

theorem followsQ_after [Frame] {Row S T : Type} {g : T → Iop Row S} {rest : List Step} (hg : ∀ t, FollowsQ (g t) rest) :
    ∀ {p : Prot T} {ss : List Step}, Follows p ss → FollowsQ (Iop.after p g) (ss ++ rest)
  | .done none, _, _ => by rw [Iop.after, FollowsQ]; trivial
  | .done (some s), _, h => by obtain rfl : _ = [] := h; exact hg s
  | .send _ _, _, h => by
    obtain ⟨d, ss, rfl, h1, h2⟩ := follows_send_inv h
    exact ⟨rfl, h1, fun m => followsQ_after hg (h2 m)⟩
  | .chal _ _ _, _, h => by
    obtain ⟨d, ss, rfl, h1, h2⟩ := follows_chal_inv h
    exact ⟨⟨rfl, h1⟩, fun c => followsQ_after hg (h2 c)⟩
theorem followsQ_read [Frame] {Row S : Type} {i t xs} {k : (Fin t → Row) → Iop Row S} {ss : List Step}
    (h : ∀ rows, FollowsQ (k rows) ss) : FollowsQ (.read i t xs k) ss := by
  rw [FollowsQ]; exact h

section
variable {E : Type} [Field E] [Fintype E] {el : Decode E} (hel : el.Uniform) {lst : ∀ n, Decode (Fin n → E)}
  (hl : ∀ n, Function.Surjective (lst n).run)
include hel
theorem follows_bindE (low : ℕ) : ∀ m (h : E) pt, Follows (bind low m h pt) (bindSteps el m)
  | 0, _, _ => rfl
  | m + 1, _, _ => by
    rw [bindSteps, flatMap_const_succ]
    exact follows_send (pair_onto (Keeps.surjective hel) (Keeps.surjective hel)) fun _ =>
      follows_draw hel fun _ => follows_bindE low m _ _
variable [Frame] {root : Decode Unit} (hr : ∀ {Row S : Type} i (k : Unit → Iop Row S) ss, (∀ m, FollowsQ (k m) ss) →
  FollowsQ (.commit i Unit k) (.msg root :: ss))
include hl hr
theorem follows_later [Algebra K E] {κ : ℚ} {Q : ℕ} : ∀ (pows : List ℕ) (lvs : List Open.Level) (i : ℕ) (R : Word' E),
    BoundariesOk Q κ pows lvs R.code →
      FollowsQ (boundaries cm i pows lvs R) (boundarySteps el lst root lvs R.code)
  | [g], [], i, R, hok => by
    refine ⟨rfl, hl _, fun _ => followsQ_after (ss := [_]) (fun _ => followsQ_read fun _ => ?_)
      (follows_ground (pair_uniform word_uniform (pair_uniform (rows_uniform _ hok.2.2.2) hel)) fun _ => follows_ret _)⟩
    change FollowsQ _ (bindSteps el R.code.n)
    rw [← List.append_nil (bindSteps _ _)]
    refine followsQ_after (fun _ => ?_) (follows_bindE hel 0 _ _ _)
    exact followsQ_after (ss := []) (rest := []) (g := fun u => .done (some u)) (fun _ => rfl)
      (follows_check (follows_ret _))
  | g :: gs, lv :: rest, i, R, hok => by
    rw [BoundariesOk] at hok
    refine hr _ _ _ fun _ => followsQ_after (ss := [_]) (fun _ => ?_) (follows_draw hel fun _ => follows_ret _)
    refine ⟨rfl, Keeps.surjective hel, fun _ => followsQ_after (ss := [_]) (fun _ => followsQ_read fun _ => ?_)
      (follows_ground (pair_uniform word_uniform (pair_uniform (rows_uniform _ hok.2.2.2.1) hel))
        fun _ => follows_ret _)⟩
    refine followsQ_after (fun _ => ?_) (follows_bindE hel _ _ _ _)
    refine followsQ_after (ss := []) (fun _ => ?_) (follows_check (follows_ret _))
    exact follows_later gs rest _ _ hok.2.2.2.2.2.2.2.2
  | [], [], _, _, hok | [], _ :: _, _, _, hok | _ :: _ :: _, [], _, _, hok => hok.elim
end
theorem follows_bind' (low : ℕ) : ∀ m (h : E4) pt, Follows (bind low m h pt) (bindSteps el m) := follows_bindE el_uniform low

theorem follows_boundaries {κ : ℚ} {Q : ℕ} : ∀ (pows : List ℕ) (lvs : List Open.Level) (i : ℕ) (R : Word' E4),
    BoundariesOk Q κ pows lvs R.code → FollowsQ (boundaries cm i pows lvs R)
      (boundarySteps el list4 (WordReading.map (Decode.pi 6 Decode.word) fun _ => ()) lvs R.code) :=
  follows_later el_uniform list4_onto fun _ _ _ h => ⟨rfl, fun _ => ⟨0, rfl⟩, le_rfl, h⟩

/-! ## Trees -/

theorem keeps_after {Row S T : Type} {P : Plan} {g : T → Iop Row S} {c o : ℕ} :
    ∀ {p : Prot T} {a r : ℕ}, Rounds p a → (∀ t, P.Keeps (g t) (r + a) c o) → P.Keeps (Iop.after p g) r c o
  | .done none, _, _, _, _ => trivial
  | .done (some s), _, _, h, hg => by obtain rfl : _ = 0 := h; exact hg s
  | .send _ _, _, _, h, hg => fun m => keeps_after (h m) hg
  | .chal _ _ _, a, r, h, hg => fun x => keeps_after (h.2 x) fun t => by
      rw [show r + 1 + (a - 1) = r + a by have := h.1; omega]; exact hg t
theorem rounds_bindE {E : Type} [Field E] [Fintype E] (low : ℕ) : ∀ m (h : E) pt, Rounds (bind low m h pt) m
  | 0, _, _ => rfl
  | m + 1, _, _ => fun _ => ⟨Nat.succ_pos _, fun _ => rounds_bindE low m _ _⟩
theorem rounds_bind (low m : ℕ) (h : E4) (pt) : Rounds (bind low m h pt) m := rounds_bindE low m h pt
theorem rounds_check {T : Type} {b : Prop} [Decidable b] {p : Prot T} {a : ℕ} (h : Rounds p a) : Rounds (check b p) a := by
  unfold check; split
  · exact h
  · trivial

theorem rounds_ground {g : ℕ} {C : Type} [Fintype C] [Nonempty C] : Rounds (ground g C ret) 1 :=
  ⟨one_pos, fun _ => rounds_check rfl⟩
theorem rounds_draw {C : Type} [Fintype C] [Nonempty C] : Rounds (draw C ret) 1 := ⟨one_pos, fun _ => rfl⟩

theorem keeps_later {E : Type} [Field E] [Algebra K E] [Fintype E] {P : Plan} : ∀ (pows : List ℕ) (lvs : List Open.Level) (i r : ℕ) (R : Word' E),
    i + lvs.length < P.trees → (∀ j c, (codes R.code lvs)[j]? = some c →
      P.depth (i + j) = c.n + c.rate ∧ P.queries (i + j) = c.queries) →
    (∀ j a, (starts r lvs)[j]? = some a → P.round (i + j + 1) = a) →
    P.Keeps (boundaries cm i pows lvs R) r (i + 1) i
  | [], [], _, _, _, _, _, _ | [], _ :: _, _, _, _, _, _, _ => trivial
  | g :: _, [], i, r, R, _, hc, _ => fun _ => keeps_after rounds_ground fun d =>
      ⟨rfl, Nat.lt_succ_self _, (hc 0 _ rfl).2.ge, fun h => (d.1 h).2.trans_eq (congrArg _ (hc 0 _ rfl).1.symm), fun _ =>
        keeps_after (rounds_bindE _ _ _ _) fun _ => keeps_after (a := 0) (rounds_check rfl) fun _ => trivial⟩
  | g :: gs, lv :: rest, i, r, R, ht, hc, hr =>
    ⟨rfl, by simp at ht; omega, hr 0 _ rfl, fun _ => keeps_after rounds_draw fun _ _ =>
      keeps_after rounds_ground fun d =>
      ⟨rfl, by omega, (hc 0 _ rfl).2.ge, fun h => (d.1 h).2.trans_eq (congrArg _ (hc 0 _ rfl).1.symm), fun _ =>
        keeps_after (rounds_bindE _ _ _ _) fun _ => keeps_after (a := 0) (rounds_check rfl) fun _ =>
          keeps_later gs rest (i + 1) _ _ (by simp at ht; omega)
            (fun j c e => by rw [Nat.add_right_comm]; exact hc (j + 1) c e)
            fun j a e => by rw [Nat.add_right_comm i 1 j]; exact hr (j + 1) a e⟩⟩
alias keeps_boundaries := keeps_later

/-! ## The four systems -/

variable {x : ℕ × Sys} (hx : x ∈ systems)
include hx

theorem cols_sub {s : ℕ} (hs : s + x.2.spare ≤ 2 ^ x.2.n) : range (x.2.cols s) ⊆ range (2 ^ x.2.group.kappa) := by
  refine range_subset_range.2 (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_))
  have e : 2 ^ x.2.group.kappa * 2 ^ x.2.lo = 2 ^ x.2.n := by
    rw [← pow_add]; exact congrArg _ (Nat.sub_add_cancel (lines x hx).2.2.2.2.2.2)
  have : 0 < 2 ^ x.2.lo := by positivity
  rw [Nat.succ_mul, e]
  omega

theorem opening_ok {s : ℕ} (hs : s + x.2.spare ≤ 2 ^ x.2.n) : OpeningOk (Fintype.card E4) (1 / 2 ^ 203) x.2.group
    x.2.queries x.2.mp (range (x.2.cols s)) x.2.levels x.2.pow := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := lines x hx
  rw [← Nat.card_eq_fintype_card, card_E4]
  exact ⟨cols_sub hx hs, h1, h2, h3, h4, h5⟩

/-- The list of tables near a word has 964 members at most. -/
theorem near_encard (s : ℕ) (f : Tab K) : (x.2.near s f).encard ≤ (964 : ℕ) :=
  (listAt_encard cantor_ok x.2.group 0 x.2.mp (lines x hx).2.1 _ f).trans (Nat.cast_le.2 (lines x hx).2.2.2.2.2.1)

theorem follows_opening (s : ℕ) (c : PointClaim E4) : FollowsQ (opening x.2 s c) (openSteps x.2) :=
  ⟨rfl, list4_onto _, fun _ => by
    refine followsQ_after (ss := [_]) (fun _ => ?_)
      (follows_check (follows_draw (pair_uniform el_uniform el_uniform) fun _ => follows_ret _))
    refine followsQ_after (fun _ => ?_) (follows_bind' _ _ _ _)
    exact follows_boundaries _ _ _ _ (lines x hx).2.2.2.2.1⟩

omit hx in
theorem keeps_opening (y : Sys) (s r₀ : ℕ) (c : PointClaim E4) : (plan y s r₀).Keeps (opening y s c) r₀ 1 0 :=
  fun _ => keeps_after (rounds_check rounds_draw) fun _ => keeps_after (rounds_bind _ _ _ _) fun _ =>
    keeps_boundaries (P := plan y s r₀) _ y.levels 0 _ _ (Nat.lt_succ_of_le (Nat.zero_add _).le) (fun j c e => by
      have e : (codes y.code y.levels)[j]? = some c := e
      simp [plan, e]) fun j a e => by
      have e : (starts (r₀ + 1 + y.group.kappa) y.levels)[j]? = some a := e
      simp [plan, e]

/-- **The opening of each system is sound.** -/
theorem opening_doomed {s : ℕ} (hs : s + x.2.spare ≤ 2 ^ x.2.n) {c : PointClaim E4} {f : Tab K} {ws : ℕ → ℕ → ℕ → E4}
    (hw : ∀ r t, ws 0 r t = algebraMap K E4 (f r t)) (h : ∀ a ∈ x.2.near s f, ¬ c.Holds β x.2.group a) :
    Doomed κ (fun _ => True) ((opening x.2 s c).tree ws) :=
  open_sound K E4 _ _ _ _ _ _ _ _ _ f c ws cantor_ok (opening_ok hx hs) (fun r t _ => hw r t) h

end Aggregate.Flat3
