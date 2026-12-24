import ExactSeeds.Robust.Witness.PointsWeights
import ExactSeeds.Robust.Witness.PointsOpenMet
/-! # Controls: the name of a joined audit

Among `3f + 1` online parties an audit does not fold. Its first view holds the commit of its tally, under the weights that the answer to its name
gives. The name holds the last digests of the runs, so these weights come after all replies. This file shows what passes if the replies come
after the weights, or if all attempts take the weights of the first. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open Shares (Rg Seat Place Product Wire)
open scoped ENNReal
variable {Γ : Profile} {G : Engine Γ} {c : Rg}

variable (G) in
/-- A refused attempt with its last digest and what a party holds on it. -/
abbrev Closed := Refusal Γ × G.Dg × G.Seen
section First
variable (A : Mat) (t₀ : Vec 6 Fq) (d : Dealt G) (t : G.Streams) (y : Closed G) (ys : List (Closed G)) (g : G.Dg × G.Coins)
/-- The rows that an audit on the list covers have the values `e`, which are zero at all other places. -/
structure Erred (l : List (Closed G)) (e : (c : Rg) → Errors Γ c) : Prop where
  under : ∀ (i : Fin 5) c x, ∀ z ∈ l[i.val]?, z.1.Left c x → rowAt A d t z.2.2 c x = G.up c (e c i x)
  off : ∀ (i : Fin 5) c x, (∀ z ∈ l[i.val]?, ¬ z.1.Left c x) → e c i x = 0
/-- The test of the audit on its first view. -/
def firstTest : G.Test := (auditing t₀ y ys g).test .first 0
/-- The first view of the audit holds the commit of its tally, and in each ring the tested wires are zero and the entries add up to zero. -/
def AuditPasses : Prop := (auditing t₀ y ys g).check t₀ = some (firstTest t₀ y ys g) ∧
  ∀ c, Passes A d t (auditing t₀ y ys g) (firstTest t₀ y ys g) c
theorem row_weights (s : G.Seen) (w h c x n) : Seen.row A { s with wt := w } h c x n = s.row A h c x n := by
  cases c <;> cases x <;> rfl
theorem auditing_seen (a : ℕ) : (auditing t₀ y ys g).seen a = { ((y :: ys).getD a y).2.2 with wt := ((auditing t₀ y ys g).seen a).wt } := by
  have s (u : G.Sight) {l} (h : u.task = .audit l) {a g D} : u.step t₀ ≠ .band a g D := by
    unfold Sight.step
    split <;> simp_all
  simp only [auditing, Sight.arm]
  congr 1 <;> split
  · rename_i k; cases k
  · rfl
  · rename_i k; exact (s _ rfl k).elim
  · rfl
variable {A t₀ d t y ys}
theorem Erred.rows {e} (h : Erred A d t (y :: ys) e) (c : Rg) : Rows A d t (firstTest t₀ y ys g) c (e c) := by
  have cov {i : Fin 5} {x} : (firstTest t₀ y ys g).covers i c x ↔ ∃ z ∈ (y :: ys)[i.val]?, z.1.Left c x := by
    show (∃ z ∈ ((y :: ys).map (·.1))[i.val]?, _) ↔ _
    rw [List.getElem?_map]
    cases (y :: ys)[i.val]? <;> simp
  refine ⟨fun i x k => ?_, fun i x k => h.off i c x fun z hz l => k (cov.2 ⟨z, hz, l⟩)⟩
  obtain ⟨z, hz, l⟩ := cov.1 k
  rw [← h.under i c x z hz l]
  show rowAt A d t ((auditing t₀ y ys g).seen i) c x = _
  rw [auditing_seen, List.getD_eq_getElem?_getD, Option.mem_def.1 hz]
  exact sum_congr rfl fun n _ => row_weights ..
variable (full : 3 * Γ.f < #y.1.req.O)
include full
theorem first_plain (c : Rg) : ¬ (firstTest t₀ y ys g).Folds c := fun h =>
  Bool.false_ne_true ((congrArg not (decide_eq_true (Nat.succ_le_of_lt full))).symm.trans h.1)
theorem first_check : (auditing t₀ y ys g).check t₀ = some (firstTest t₀ y ys g) := by
  have s : (auditing t₀ y ys g).view = [.tick] := if_pos ⟨⟨0, 0, rfl⟩, fun c h => first_plain (t₀ := t₀) (ys := ys) g full c ⟨h.1, h.2⟩⟩
  have e : (auditing t₀ y ys g).step t₀ = .commit .first 0 0 := by rw [Sight.step, s]; rfl
  simp only [Sight.check, e, firstTest]
theorem audit_passes {e} (h : Erred A d t (y :: ys) e) (z : ∀ c, weighed c (g.2 c).1 (e c) = 0) : AuditPasses A t₀ d t y ys g :=
  ⟨first_check g full, fun c => cancel_passes (first_plain g full c) full (h.rows g c) (z c)⟩
/-- **Contrast.** Let the rule on weights hold, and let the rows of a list among more than `3f` online parties be fixed before the answer to its
name, with a false row in the ring `c`. Over uniform coins in this answer the tested wires are zero with chance at most `2/k`. -/
theorem named_audit_sound (V : G.Valid) {e} (h : Erred A d t (y :: ys) e) (ne : e c ≠ 0) (g : G.Dg) :
    mean (unif G.Coins) (fun w => ind (AuditPasses A t₀ d t y ys (g, w))) ≤ 2 / Fintype.card (G.K c) := by
  refine le_trans (b := mean (unif G.Coins) fun w => ind (weighed c (w c).1 (e c) = 0)) (mean_mono _ fun w _ => ind_mono fun p => ?_)
    (le_of_eq_of_le ?_ (V.weights c (e c) ne))
  · exact ((h.rows (g, w) c).tested (first_plain _ full c) _).symm.trans ((p.2 c).1 none)
  · rw [← mean_unif_congr (Equiv.piSplitAt c fun c => G.Wt c × G.K c).symm, mean_unif_prod]
    simp [Equiv.piSplitAt, mean_unif_prod, weighed]
end First

/-- Errors in one ring only. -/
def inRing (e : Errors Γ c) : (c' : Rg) → Errors Γ c' := Pi.single c e
theorem inRing_cancels {w : (c : Rg) → G.Wt c} {e : Errors Γ c} (z : weighed c (w c) e = 0) (c' : Rg) : weighed c' (w c') (inRing e c') = 0 := by
  by_cases k : c' = c
  · subst k; rwa [inRing, Pi.single_eq_same]
  · rw [inRing, Pi.single_eq_of_ne k, weighed_zero]
/-- The list with the replies `got` on its attempts. The views on which they closed stay, so they are not shown refused under these replies. -/
def replied (got : Fin 5 → G.One) (z : Fin 5 → Closed G) (i : Fin 5) : Closed G := ((z i).1, (z i).2.1, { (z i).2.2 with got := got i })
variable (A : Mat) (t₀ : Vec 6 Fq) (d : Dealt G) (t : G.Streams) (z : Fin 5 → Closed G)
theorem erred_exist (e : (c : Rg) → Errors Γ c) : ∃ got, ∀ i c x, rowAt A d t (replied got z i).2.2 c x = G.up c (e c i x) := by
  choose got h using fun i => rows_exist A d t (fun c => e c i) (z i).2.2
  exact ⟨got, h⟩
/-- For known weights there are errors on marks that cancel, and replies with these errors on five attempts. -/
theorem erred_marks (marks : ∀ i x, (z i).1.Left .two (.mark x)) (many : Fintype.card (G.K .two) < 2 ^ (5 * Fintype.card (Seat Γ.σ)))
    (w : G.Wt .two) : ∃ e : Errors Γ .two, e ≠ 0 ∧ (∀ i k b, e i (.top k b) = 0) ∧ weighed .two w e = 0 ∧ ∀ A (d : Dealt G) t, ∃ got,
      let l := replied got z; Erred A d t [l 0, l 1, l 2, l 3, l 4] (inRing e) := by
  let f : Fin 5 × Seat Γ.σ ↪ Fin 5 × Place Γ.σ .two := ⟨fun p => (p.1, .mark p.2), fun p p' k => by
    obtain ⟨a, b⟩ := Prod.mk.inj k
    exact Prod.ext a (by injection b)⟩
  obtain ⟨e, ne, off, zero⟩ := cancels_exist w (univ.map f) (by simpa using many)
  have top (i k b) : e i (.top k b) = 0 := off _ _ fun k => by
    obtain ⟨_, -, k⟩ := mem_map.1 k
    cases (Prod.mk.inj k).2
  refine ⟨e, ne, top, zero, fun A d t => ?_⟩
  obtain ⟨got, h⟩ := erred_exist A d t z (inRing e)
  have at' (i : Fin 5) : [replied got z 0, replied got z 1, replied got z 2, replied got z 3, replied got z 4][i.val]? =
      some (replied got z i) := by fin_cases i <;> rfl
  refine ⟨got, fun i c x w hw _ => ?_, fun i c x n => ?_⟩
  · obtain rfl := Option.some.inj ((at' i).symm.trans hw)
    exact h i c x
  · by_cases k : c = .two
    · subst k
      rw [inRing, Pi.single_eq_same]
      cases x
      exacts [top .., (n _ (at' i) (marks i _)).elim]
    · rw [inRing, Pi.single_eq_of_ne k]; rfl
/-- There are replies on two attempts with one false mark on each. -/
theorem erred_twin {x : Seat Γ.σ} (h : (z 0).1.Left .two (.mark x)) (h' : (z 1).1.Left .two (.mark x)) : ∃ got, let l := replied got z
    Erred A d t [l 0, l 1] (inRing (twin (c := .two) 0 1 (.mark x) 1)) ∧ rowAt A d t (l 0).2.2 .two (.mark x) = 1 ∧
      rowAt A d t (l 1).2.2 .two (.mark x) = 1 := by
  obtain ⟨got, k⟩ := erred_exist A d t z (inRing (twin (c := .two) 0 1 (.mark x) 1))
  have tw := twin_at (Γ := Γ) (c := .two) (i := 0) (i' := 1) (by decide) (.mark x) 1
  refine ⟨got, ⟨fun i c y w hw _ => ?_, fun i c y n => ?_⟩, ?_, ?_⟩
  · obtain rfl : replied got z i = w := by fin_cases i <;> simp_all
    exact k i c y
  · by_cases e : c = .two
    · subst e
      have off (j : Fin 5) (q : i = j → y ≠ .mark x) : (Pi.single j (Pi.single (.mark x) 1) : Errors Γ .two) i y = 0 := by
        by_cases a : i = j
        · rw [a, Pi.single_eq_same, Pi.single_eq_of_ne (q a)]
        · rw [Pi.single_eq_of_ne a]; rfl
      rw [inRing, Pi.single_eq_same, twin, Pi.sub_apply, Pi.sub_apply, off 0, off 1, sub_zero] <;> rintro rfl rfl
      exacts [n _ rfl h', n _ rfl h]
    · rw [inRing, Pi.single_eq_of_ne e]; rfl
  · rw [k, inRing, Pi.single_eq_same, tw.1, map_one]
  · rw [k, inRing, Pi.single_eq_same, tw.2, show (-1 : Rg.V .two) = 1 by decide, map_one]
/-- **Control: weights known before the last replies.** Take five attempts among more than `3f` online parties whose audit covers all their marks,
and let these marks take more values than the check field of bits has elements. For each answer `g` to the name of the audit there are errors
on marks, not all zero, and for all values and streams there are replies with just these errors in the covered rows, on which the audit passes. -/
theorem known_name_passes (full : 3 * Γ.f < #(z 0).1.req.O) (marks : ∀ i x, (z i).1.Left .two (.mark x))
    (many : Fintype.card (G.K .two) < 2 ^ (5 * Fintype.card (Seat Γ.σ))) (g : G.Dg × G.Coins) :
    ∃ e : Errors Γ .two, e ≠ 0 ∧ (∀ i k b, e i (.top k b) = 0) ∧ ∀ A t₀ (d : Dealt G) t, ∃ got,
      let l := replied got z
      Erred A d t [l 0, l 1, l 2, l 3, l 4] (inRing e) ∧ AuditPasses A t₀ d t (l 0) [l 1, l 2, l 3, l 4] g :=
  let ⟨e, ne, top, zero, h⟩ := erred_marks z marks many (g.2 .two).1
  ⟨e, ne, top, fun A _ d t => let ⟨got, er⟩ := h A d t; ⟨got, er, audit_passes g full er (inRing_cancels (w := fun c => (g.2 c).1) zero)⟩⟩
/-- **Control: one weight for two attempts of an audit.** Take two attempts among more than `3f` online parties whose audit covers the mark `x` on
both, and let the answer `g` to its name give this mark one weight on both. For all values and streams there are replies whose covered rows are
true but for this mark, which is false on both attempts, and on which the audit passes. -/
theorem one_weight_audit (full : 3 * Γ.f < #(z 0).1.req.O) {x : Seat Γ.σ} (h : (z 0).1.Left .two (.mark x)) (h' : (z 1).1.Left .two (.mark x))
    (g : G.Dg × G.Coins) (same : G.weight .two (g.2 .two).1 0 (.mark x) = G.weight .two (g.2 .two).1 1 (.mark x)) : ∃ got,
      let l := replied got z
      Erred A d t [l 0, l 1] (inRing (twin (c := .two) 0 1 (.mark x) 1)) ∧ rowAt A d t (l 0).2.2 .two (.mark x) = 1 ∧
        rowAt A d t (l 1).2.2 .two (.mark x) = 1 ∧ AuditPasses A t₀ d t (l 0) [l 1] g :=
  let ⟨got, er, a, b⟩ := erred_twin A d t z h h'
  ⟨got, er, a, b, audit_passes g full er (inRing_cancels (w := fun c => (g.2 c).1) (twin_cancels same 1))⟩

/-! ## At the sizes of the design -/

/-- The engine in which all attempts of an audit take the weights of the first. All else stays. -/
@[reducible] def oneWeight (G : Engine Γ) : Engine Γ :=
  { G with weight := fun c w _ => G.weight c w 0, left := fun w _ => G.left w 0, right := fun w _ => G.right w 0 }
/-- On rows of one attempt alone these weights keep the bound of the rule. -/
theorem oneWeight_alone (V : G.Valid) (i : Fin 5) {e : Place Γ.σ c → c.V} (ne : e ≠ 0) :
    mean (unif (G.Wt c)) (fun w => ind (weighed (G := oneWeight G) c w (Pi.single i e) = 0)) ≤ 2 / Fintype.card (G.K c) := by
  have one (φ : Fin 5 → Place Γ.σ c → G.K c) (j : Fin 5) :
      ∑ k, ∑ x, φ k x * G.emb c (G.up c ((Pi.single j e : Errors Γ c) k x)) = ∑ x, φ j x * G.emb c (G.up c (e x)) := by
    rw [sum_eq_single_of_mem j (mem_univ _) fun k _ n => by simp [Pi.single_eq_of_ne n], Pi.single_eq_same]
  have := V.weights c (Pi.single 0 e) fun k => ne (by simpa using congrFun k 0)
  refine le_of_eq_of_le (congrArg _ (funext fun w => congrArg (fun v => ind (v = 0)) ?_)) this
  rw [one]
  refine Eq.trans ?_ (one (fun _ => G.weight c w 0) i)
  cases c <;> rfl
/-- The attempts of one run, each closed at a mark of its nonce. -/
def atNonce (all : ∀ L, G.admits L) (O : Finset G.H) (i : Fin 5) : Closed G :=
  (⟨onBatch O 5, [.tops 0, .shifts 0, .marks 0, .shifts 0, .marks 1], i⟩, Classical.arbitrary _, seenOn all (Classical.arbitrary _) 0 i)
theorem atNonce_refused (all : ∀ L, G.admits L) (O) (i : Fin 5) : Refused (atNonce all O i).1 := by
  refine ⟨[.tops 0, .shifts 0, .marks 0, .shifts 0], .marks 1, rfl, fun e' => ?_⟩
  have s : (atNonce all O i).1.req.step e' [.tops 0, .shifts 0, .marks 0, .shifts 0] = .mark true :=
    if_neg (by simp [atNonce, onBatch, Request.unmarked, List.range_succ])
  simp only [Request.Refuses, s]
  exact ⟨fun k => by simpa using congrFun₂ k .low 0, fun φ k => by obtain rfl : 0 = φ := by simpa using k
                                                                   rfl⟩
theorem atNonce_list (all : ∀ L, G.admits L) (O) : let l := [0, 1, 2, 3, 4].map fun i => (atNonce all O i).1
    (waiting l).MayAudit l ∧ (waiting l).MayAudit (l.take 2) := by
  simp [Local.MayAudit, waiting, atNonce, Refusal.name, Request.name, onBatch, List.range_succ]
/-- Five attempts at the design's test slots have 290 marks. -/
theorem AtSize.many {f : ℕ} {G : Engine (holders f)} (e : AtSize G) : Fintype.card (G.K .two) < 2 ^ (5 * Fintype.card (Seat design)) := by
  have seats : Fintype.card (Seat design) = 58 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    decide
  rw [e.bits, seats]; exact Nat.pow_lt_pow_right (by decide) (by decide)
theorem AtSize.oneWeight_invalid (e : AtSize G) : ¬ (oneWeight G).Valid :=
  one_weight_invalid (G := oneWeight G) (c := .two) (i := 0) (i' := 1) (x := .top 0 0) (by decide) (fun _ => rfl)
    (lt_of_lt_of_eq (by norm_num) e.bits.symm)
variable {f : ℕ} (few : f ≤ 12)
include few
/-- **False marks pass under known weights at the sizes of the design.** Among `3f + 1` holders with `f ≤ 12` there are an engine that meets all
premises and five attempts of one run among all holders that closed at marks, whose list a party may accept. For each answer to the name of the
audit there are errors on marks, not all zero, and for all values and streams there are replies with these errors on which the audit passes. -/
theorem known_name_met : ∃ (G : Engine (holders f)) (z : Fin 5 → Closed G), AtSize G ∧ (∀ i, Refused (z i).1 ∧ (z i).2.2.name = (z i).1.name) ∧
    (let l := [0, 1, 2, 3, 4].map fun i => (z i).1; (waiting l).MayAudit l) ∧ ∀ g, ∃ e : Errors (holders f) .two, e ≠ 0 ∧
      (∀ i k b, e i (.top k b) = 0) ∧ ∀ A t₀ (d : Dealt G) t, ∃ got, let l := replied got z
        Erred A d t [l 0, l 1, l 2, l 3, l 4] (inRing e) ∧ AuditPasses A t₀ d t (l 0) [l 1, l 2, l 3, l 4] g := by
  obtain ⟨G, e⟩ := atSize few
  exact ⟨G, atNonce e.admits univ, e, fun i => ⟨atNonce_refused _ _ i, by fin_cases i <;> rfl⟩, (atNonce_list _ _).1,
    known_name_passes _ (by simp [atNonce, onBatch]) (fun _ _ => trivial) e.many⟩
/-- **False marks pass under one weight at the sizes of the design.** Take an engine that meets all premises, and let all attempts take the weights
of the first. The engine then breaks the rule on weights. There are two attempts of one run among all holders that closed at marks, whose list a
party may accept. For each answer to the name of the audit, each test slot and all values and streams there are replies with a false mark at this
test slot on both attempts, on which the audit passes. -/
theorem one_weight_met : ∃ (G : Engine (holders f)) (z : Fin 5 → Closed (oneWeight G)), AtSize G ∧ ¬ (oneWeight G).Valid ∧
    3 * f < #(z 0).1.req.O ∧ (∀ i, Refused (z i).1 ∧ (z i).2.2.name = (z i).1.name) ∧
    (let l := [0, 1, 2, 3, 4].map fun i => (z i).1; (waiting l).MayAudit [(z 0).1, (z 1).1]) ∧
    ∀ g x A t₀ (d : Dealt (oneWeight G)) t, ∃ got, let l := replied got z
      Erred A d t [l 0, l 1] (inRing (twin (c := .two) 0 1 (.mark x) 1)) ∧ rowAt A d t (l 0).2.2 .two (.mark x) = 1 ∧
        rowAt A d t (l 1).2.2 .two (.mark x) = 1 ∧ AuditPasses A t₀ d t (l 0) [l 1] g := by
  obtain ⟨G, e⟩ := atSize few
  refine ⟨G, atNonce (G := oneWeight G) e.admits univ, e, e.oneWeight_invalid, by simp [atNonce, onBatch],
    fun i => ⟨atNonce_refused _ _ i, by fin_cases i <;> rfl⟩,
    (atNonce_list _ _).2, fun g x A t₀ d t => ?_⟩
  obtain ⟨got, h⟩ := one_weight_audit A t₀ d t (atNonce (G := oneWeight G) e.admits univ) (by simp [atNonce, onBatch]) (x := x) trivial trivial g rfl
  exact ⟨got, h⟩
end ExactSeeds.Robust.Witness.Controls
