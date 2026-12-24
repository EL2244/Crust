import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Inner.Proof.BoolHalf.Wit
import Aggregate.Inner.Proof.GameBase.Shape
open Aggregate.Iop.Inner


open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.InnerGame

open Aggregate.Iop.Oracle Aggregate.Iop.WalkGame Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Iop.Fields (K E4)

attribute [local irreducible] positions

variable {Row S A : Type} {T : Sorts}

theorem located_down {ts : List (Shape T)} {j : ℕ} : ∀ (l : List ℕ) (c : ℕ),
    (∀ i < 2 ^ c, ∃ p, locate ts p = some (j, l, i)) →
    ∀ x < 2 ^ (c + l.sum), ∃ p, locate ts p = some (j, [], x)
  | [], _, h => h
  | a :: l, c, h => by
      rw [List.sum_cons, ← add_assoc]
      refine located_down l (c + a) fun i hi => ?_
      have ha : 0 < 2 ^ a := by positivity
      obtain ⟨p, hp⟩ := h (i / 2 ^ a) (by rw [Nat.div_lt_iff_lt_mul ha, ← pow_add]; exact hi)
      exact ⟨.kid p (i % 2 ^ a), by simp [locate, hp, Nat.mod_lt _ ha, Nat.div_add_mod]⟩

def CapsApart (o : List (ℕ × ℕ × ℕ)) : Prop :=
  o.Pairwise fun a b => a.1 ≠ b.1 ∨ a.2.1 + 2 ^ a.2.2 ≤ b.2.1

theorem located_of_apart {ts : List (Shape T)}
    (h : CapsApart (ts.map fun t => (t.round, t.first, t.capLog))) {j : ℕ} {t : Shape T}
    (ht : ts[j]? = some t) : ∀ x < 2 ^ (t.capLog + t.steps.sum),
    ∃ p, locate ts p = some (j, [], x) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 ht
  refine located_down _ _ fun e he => ⟨.cap ts[j].round (ts[j].first + e), ?_⟩
  have hf : ts.zipIdx.find? (fun x => x.1.round = ts[j].round ∧ x.1.first ≤ ts[j].first + e ∧
      ts[j].first + e < x.1.first + 2 ^ x.1.capLog) = some (ts[j], j) := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simpa using he, j, by simpa using hj, by simp, fun i hi => ?_⟩
    have := List.pairwise_iff_getElem.1 (List.pairwise_map.1 h) i j (by omega) hj hi
    simp only [List.getElem_zipIdx, Bool.not_eq_true', decide_eq_false_iff_not]
    simp only at this
    omega
  simp only [locate, hf, Option.map_some, Nat.add_sub_cancel_left]

def Within (ds : List ℕ) : Iop Row S → Prop
  | .done _ => True
  | .send _ k => ∀ m, Within ds (k m)
  | .commit _ _ k => ∀ m, Within ds (k m)
  | .chal _ _ k => ∀ x, Within ds (k x)
  | .read i _ xs k => (∀ h, xs h < 2 ^ ds.getD i 0) ∧ ∀ rows, Within ds (k rows)

variable {ds : List ℕ}

theorem within_after {k : A → Iop Row S} (hk : ∀ s, Within ds (k s)) :
    ∀ p : Prot A, Within ds (.after p k)
  | .done none => trivial
  | .done (some s) => hk s
  | .send _ f => fun x => within_after hk (f x)
  | .chal _ _ f => fun x => within_after hk (f x)

theorem within_check {k : A → Iop Row S} {b : Prop} {_ : Decidable b} {p : Prot A}
    (h : Within ds (.after p k)) : Within ds (.after (check b p) k) := by
  unfold check; split
  · exact h
  · trivial

theorem within_rounds {k : A → Iop Row S} (low : ℕ) {f : E4 → (ℕ → E4) → E4 → Prot A}
    (hk : ∀ h pt x, Within ds (.after (f h pt x) k)) : ∀ (a : ℕ) (h : E4) (pt : ℕ → E4) (x : E4),
    Within ds (.after (Open.rounds low a h pt x f) k)
  | 0, _, _, _ => hk _ _ _
  | a + 1, _, _, _ => fun _ _ => within_rounds low hk a _ _ _

theorem rev_lt (j : ℕ) : ∀ f, rev f j < 2 ^ f := fun f => by
  refine lt_of_le_of_lt (sum_le_sum (g := fun b => 2 ^ (f - 1 - b)) fun b _ => ?_) ?_
  · split <;> simp
  · rw [sum_range_reflect (fun b => 2 ^ b) f, Nat.geomSum_eq le_rfl]
    have : 0 < 2 ^ f := by positivity
    omega

def Deep (c : Open.Code) : Prop := ∀ s ∈ strata c.queries, s.1 ≤ c.n + c.rate

instance (c : Open.Code) : Decidable (Deep c) := by unfold Deep; infer_instance

theorem pos_lt {c : Open.Code} (h : Deep c) (i fld : ℕ) : c.pos i fld < 2 ^ (c.n + c.rate) := by
  have hs : ((strata c.queries).getD i (0, 0)).1 ≤ c.n + c.rate := by
    rw [List.getD_eq_getElem?_getD]
    cases e : (strata c.queries)[i]? with
    | none => exact Nat.zero_le _
    | some s => exact h s (List.mem_of_getElem? e)
  unfold Open.Code.pos
  generalize (strata c.queries).getD i (0, 0) = s at hs
  have h1 := rev_lt s.2 s.1
  have h2 : fld % 2 ^ (c.n + c.rate - s.1) < 2 ^ (c.n + c.rate - s.1) := Nat.mod_lt _ (by positivity)
  have h3 : 2 ^ (c.n + c.rate) = 2 ^ (c.n + c.rate - s.1) * 2 ^ s.1 := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  have h4 := Nat.mul_le_mul_left (2 ^ (c.n + c.rate - s.1)) (Nat.succ_le_of_lt h1)
  rw [Nat.mul_succ] at h4
  dsimp only
  omega

def Fitted (ds : List ℕ) (R : RunQ Row) : Prop :=
  Deep R.code ∧ ds.getD R.a 0 = R.code.n + R.code.rate ∧ ds.getD R.b 0 = R.code.n + R.code.rate

def fittedFrom (ds : List ℕ) : ℕ → List Open.Level → Open.Code → Option Open.Code → Bool
  | _, [], _, _ => true
  | i, lv :: rest, R, G =>
      let c := lv.code (R.n + if (joins R G).isSome then 1 else 0)
      decide (Deep c) && ds.getD i 0 == c.n + c.rate &&
        fittedFrom ds (i + 1) rest c (if (joins R G).isSome then none else G)

variable [Inhabited Row] (wd : Row → ℕ → K) (e4 : (Fin 4 → K) → E4)

theorem within_opened {R : RunQ Row} (h : Fitted ds R) (q₀ : ℕ) (fld : ℕ → ℕ)
    {k : Open.Run E4 → Iop Row S} (hk : ∀ r, Within ds (k r)) : Within ds (R.opened q₀ fld k) :=
  ⟨fun _ => h.2.1 ▸ pos_lt h.1 _ _, fun _ => ⟨fun _ => h.2.2 ▸ pos_lt h.1 _ _, fun _ => hk _⟩⟩

theorem within_queried {g : ℕ} {R : RunQ Row} {G : Option (RunQ Row)} {zj : E4}
    {k : E4 × ((ℕ → E4) → E4) → E4 → Iop Row S} (hR : Fitted ds R) (hG : ∀ g ∈ G, Fitted ds g)
    (hk : ∀ s gq, Within ds (k s gq)) : Within ds (queried g R G zj k) := by
  refine within_after (fun d => within_opened hR _ _ fun _ => ?_) _
  split
  · exact hk _ _
  · rename_i g' hg'
    exact within_opened (hG g' (Option.filter_eq_some_iff.1 hg').1) _ _ fun _ => hk _ _

theorem within_boundaries (pow : ℕ → ℕ) (out : S) : ∀ (lvs : List Open.Level) (l : ℕ)
    (R : RunQ Row) (G : Option (RunQ Row)) (zj : E4), Fitted ds R → (∀ g ∈ G, Fitted ds g) →
    fittedFrom ds (4 + l) lvs R.code (G.map RunQ.code) = true →
    Within ds (boundariesQ wd e4 pow out l lvs R G zj)
  | [], l, R, G, zj, hR, hG, _ => by
      rw [boundariesQ]
      refine fun _ => within_queried hR hG fun _ _ => within_after (fun _ => ?_) _
      trivial
  | lv :: rest, l, R, G, zj, hR, hG, hf => by
      simp only [fittedFrom, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
      have hm : (if (joining R.bare (G.map RunQ.bare)).isSome then none else G).map RunQ.code =
          if (joins R.code (G.map RunQ.code)).isSome then none else G.map RunQ.code := by
        rw [joining_some]; split <;> rfl
      rw [← hm, ← total_eq] at hf
      rw [boundariesQ]
      refine fun _ => within_after (fun z => within_queried hR hG fun s gq =>
        within_after (fun o => within_boundaries pow out rest (l + 1) _ _ _
          ⟨hf.1.1, hf.1.2, hf.1.2⟩ (fun g hg => hG g ?_) hf.2) _) _
      split at hg
      · cases hg
      · exact hg

theorem within_opening (P : Open.Pins) (ids₂ ids₃ : Finset ℕ) (c : PointClaim E4)
    (cs : Fin 9 → Claim E4) (out : S) (h₀ : Deep P.c₀ ∧ ds.getD 1 0 = P.c₀.n + P.c₀.rate)
    (h₁ : Deep P.c₁ ∧ ds.getD 2 0 = P.c₁.n + P.c₁.rate ∧ ds.getD 3 0 = P.c₁.n + P.c₁.rate)
    (hf : fittedFrom ds 4 P.levels P.c₀ (some P.c₁) = true) :
    Within ds (openingQ wd e4 P ids₂ ids₃ c cs out) := by
  unfold openingQ
  refine fun _ => ?_
  refine within_check ?_
  refine fun _ => ?_
  refine within_rounds _ (fun _ _ _ => ?_) _ _ _ _
  refine within_rounds _ (fun _ _ _ => ?_) _ _ _ _
  refine fun _ => ?_
  refine within_check ?_
  refine fun _ => ?_
  refine within_rounds _ (fun _ _ _ => ?_) _ _ _ _
  refine within_boundaries wd e4 _ _ _ 0 _ _ _ ⟨h₀.1, h₀.2, h₀.2⟩ (fun g hg => ?_) hf
  cases hg
  exact h₁

theorem index_lt {c : ℕ} (hc : c ≤ 13) {x : ℕ × ℕ} (h1 : x.1 < 512) (h2 : x.2 < 8192) :
    index c x < 2 ^ 22 := by
  unfold index
  generalize hr : 13 - c = r
  have hr' : r ≤ 13 := by omega
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) ?_
  · rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have : x.2 / 2 ^ r < 2 ^ (13 - r) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hr']; exact h2
    calc _ < 2 ^ (13 - r) * 2 ^ (9 + r) := Nat.mul_lt_mul_of_pos_right this (by positivity)
      _ = 2 ^ 22 := by rw [← pow_add]; congr 1; omega
  · rw [Nat.shiftLeft_eq]
    calc _ < 2 ^ 9 * 2 ^ r := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ ≤ 2 ^ 22 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

def Guards (P : Inner.Pins) (fb : ℕ) : Prop :=
  let o := outline P fb
  let ds := o.map fun t => t.2.1 + t.2.2.sum
  let O := P.toOpen ∅ ∅
  (o.map Prod.fst).tail.Nodup ∧ (o.map Prod.fst).take 2 = [0, 0] ∧ P.capLog ≤ 13 ∧
  ds.getD 0 0 = 22 ∧ Deep O.c₀ ∧ Deep O.c₁ ∧ ds.getD 1 0 = O.c₀.n + O.c₀.rate ∧
  ds.getD 2 0 = O.c₁.n + O.c₁.rate ∧ ds.getD 3 0 = O.c₁.n + O.c₁.rate ∧
  fittedFrom ds 4 O.levels O.c₀ (some O.c₁) = true

instance (P : Inner.Pins) (fb : ℕ) : Decidable (Guards P fb) := by unfold Guards; infer_instance

end Aggregate.Iop.InnerGame
