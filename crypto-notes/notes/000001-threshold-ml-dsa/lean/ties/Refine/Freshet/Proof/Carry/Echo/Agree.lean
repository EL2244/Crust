import Refine.Freshet.Proof.Carry.Rel
/-! # Equal strings give equal decisions, and echoes give a quorum -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat} {g : Group} {κ : Fin Y.U} {l : Party Y}

namespace Echo
omit [Lock] in
theorem flatMap_same {α : Type} {S : List ℕ} {f f' : ℕ → List α} {n : ℕ} (h : ∀ i ∈ S, (f i).length = n ∧ (f' i).length = n)
    (e : S.flatMap f = S.flatMap f') : ∀ i ∈ S, f i = f' i := by
  induction S with
  | nil => nofun
  | cons a S ih =>
    have k := h a List.mem_cons_self
    obtain ⟨e1, e2⟩ := List.append_inj (by simpa only [List.flatMap_cons] using e) (k.1.trans k.2.symm)
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact e1
    · exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) e2 i hi
omit [Lock] in
theorem flatMap_len {α β : Type} {S : List β} {f : β → List α} {n : ℕ} (h : ∀ i ∈ S, (f i).length = n) : (S.flatMap f).length = n * S.length := by
  induction S with
  | nil => rfl
  | cons a S ih => rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem _ hj),
      List.length_cons, Nat.mul_succ, add_comm]
omit [Lock] in
theorem dig_length (O : Oracles) (s : String) (x : Bytes) (n : ℕ) : (bytesG O s x n).length = n := List.length_ofFn
/-- A rising list names parties. -/
theorem party_of (hg : g.s = Y.s) {S : List ℕ} (h : g.s.Rising S) {i : ℕ} (hi : i ∈ S) : ∃ j : Party Y, j.val + 1 = i :=
  have := h.2 i hi
  ⟨⟨i - 1, by rw [← hg]; omega⟩, by show i - 1 + 1 = i; omega⟩

theorem dealIs_unique {x x' : DealEchoed} {got got' : Party Y → Option (Got Y)} {d d' : Dealing.Deal Y.G} (h : DealIs g x got d)
    (h' : DealIs g x' got' d') (e1 : x.counted = x'.counted) (e2 : x.deal = x'.deal) (e3 : ∀ i : Party Y, i.val + 1 ∈ x.counted → got i = got' i) :
    d = d' := by
  have c : d.counted = d'.counted := Finset.ext fun i => (h i).1.trans (e1 ▸ (h' i).1.symm)
  have v (i) : (d.hd i, d.cm i) = (d'.hd i, d'.cm i) := by
    rw [(h i).2.1, (h' i).2.1, ← c]
    split
    · rw [e3 i ((h i).1.1 ‹_›)]
    · rfl
  have k : d.key = d'.key := funext₂ fun i k => Fin.ext (((h i).2.2.1 k).trans (e2 ▸ ((h' i).2.2.1 k).symm))
  have n : d.keeps = d'.keeps := funext₂ fun i k => Fin.ext (((h i).2.2.2 k).trans (e2 ▸ ((h' i).2.2.2 k).symm))
  have v1 : d.hd = d'.hd := funext fun i => congrArg Prod.fst (v i)
  have v2 : d.cm = d'.cm := funext fun i => congrArg Prod.snd (v i)
  cases d; cases d'; simp only at c k n v1 v2; subst c k n v1 v2; rfl
theorem planIs_unique {x x' : PlanEchoed} {d : Dealing.Deal Y.G} {π π' : Dealing.Plan Y.G} (h : PlanIs x d π) (h' : PlanIs x' d π')
    (e1 : x.plan = x'.plan) (e2 : x.digest = x'.digest) : π = π' := by
  obtain ⟨d1, r, P, K, s, ρ⟩ := π
  obtain ⟨d2, r', P', K', s', ρ'⟩ := π'
  obtain ⟨rfl, a2, a3, a4, a5⟩ := h
  obtain ⟨rfl, b2, b3, b4, b5⟩ := h'
  simp only [← e1, ← e2] at a2 a3 a4 a5 b2 b3 b4 b5
  have e := a2.symm.trans b2
  obtain rfl : r = r' := by simpa using congrArg List.length e
  obtain rfl : P = P' := Function.Embedding.ext fun i => Fin.ext (Nat.succ_injective (congrFun (List.ofFn_injective e) i))
  obtain rfl : K = K' := funext fun c => Function.Embedding.ext fun i =>
    Fin.ext (Nat.succ_injective (congrFun (List.ofFn_injective ((a3 c).symm.trans (b3 c))) i))
  obtain rfl : s = s' := funext fun c => (a4 c).trans (b4 c).symm
  obtain rfl : ρ = ρ' := funext₂ fun v j => (a5 v j).trans (b5 v j).symm
  rfl
omit [Lock] in
theorem readPlan_same {sh : Shape} {S S' : List ℕ} {r : Bytes} {y y' : Plan} (h : readPlan g sh S r = .ok y)
    (h' : readPlan g sh S' r = .ok y') : y = y' := by
  unfold readPlan at h h'
  dsimp only at h h'
  split_ifs at h h'
  cases h; cases h'; rfl

/-- No string of n has the digest of another string of n'. -/
def Far (n n' : Notes Y) : Prop := ∀ e ∈ n.hashed, ∀ e' ∈ n'.hashed, bytesG Y.O e.1 e.2 64 = bytesG Y.O e'.1 e'.2 64 → e = e'
variable {n n' : Notes Y}
/-- Two fronts with one header and one list of digests give one value. -/
theorem front_same (hg : g.s = Y.s) (i : Party Y) {x x' : Bytes} (e1 : x.take g.headerLen = x'.take g.headerLen)
    (e2 : x.drop (g.headerLen + 7219) = x'.drop (g.headerLen + 7219)) :
    @Eq Dig (T (headerPoint g κ i x)) (T (headerPoint g κ i x')) ∧ scoresIn (Y := Y) g (i + 1) x = scoresIn g (i + 1) x' := by
  have le : g.scoresAt ≤ g.headerLen := Nat.le_add_right _ _
  have t : x.take g.scoresAt = x'.take g.scoresAt := by
    rw [← min_eq_left le, ← List.take_take, e1, List.take_take]
  have r : rootsIn (Y := Y) x = rootsIn x' := funext₂ fun j c => by
    have : 128 + 64 * j.val + c.val < g.headerLen := by
      have := j.isLt; have := c.isLt
      refine lt_of_lt_of_le ?_ le
      simp only [Group.scoresAt, Group.rootsAt, hg]; omega
    have e := congrArg (·[128 + 64 * j.val + c.val]?) e1
    simp only [List.getElem?_take, this, if_true] at e
    simp only [rootsIn, fix, List.getD_eq_getElem?_getD, List.getElem?_drop, e]
  have (u v w : Bytes) (e : rootsIn (Y := Y) u = rootsIn w) :
      @Eq Dig (T (.header κ i (digestsIn v) 0 (0, u.take g.scoresAt) (rootsIn u))) (T (.header κ i (digestsIn v) 0 (0, u.take g.scoresAt) (rootsIn w))) :=
    congrArg (fun z => (T (.header κ i (digestsIn v) 0 (0, u.take g.scoresAt) z) : Dig)) e
  refine ⟨(this x _ x' r).trans ?_, by unfold scoresIn; rw [e1]⟩
  rw [e2, t]; rfl
theorem took_same (hg : g.s = Y.s) (far : Far n n') (es : n.sid = n'.sid) {i : Party Y} {hd : Bytes} (h : Took T a g κ n i hd)
    (h' : Took T a g κ n' i hd) : n.got i = n'.got i := by
  obtain ⟨x, a1, a2, a3, -, a5⟩ := h
  obtain ⟨x', b1, b2, b3, -, b5⟩ := h'
  have e1 : x.take g.headerLen = x'.take g.headerLen := by
    have e := congrArg Prod.snd (far _ (a1 List.mem_cons_self) _ (b1 List.mem_cons_self) (a2.symm.trans b2))
    rw [es] at e
    exact List.append_cancel_left e
  have le : 64 ≤ g.headerLen := by simp only [Group.headerLen, Group.scoresAt, Group.rootsAt]; omega
  have t : x.take 64 = x'.take 64 := by rw [← min_eq_left le, ← List.take_take, e1, List.take_take]
  have e2 := congrArg Prod.snd (far _ (a1 (List.mem_cons_of_mem _ List.mem_cons_self)) _ (b1 (List.mem_cons_of_mem _ List.mem_cons_self))
    (a3.symm.trans (t.trans b3)))
  dsimp only at e2
  obtain ⟨e3, e4⟩ := front_same (T := T) (κ := κ) hg i e1 e2
  exact a5.trans ((congrArg (fun v : Got Y => some (if i ∈ Y.C then v else DealOut.got (outOf T a.2 κ i)))
    (Prod.ext (Prod.ext e3 e4) (congrArg digestsIn e2))).trans b5.symm)
variable {d d' : Option (Dealing.Deal Y.G)} {π π' : Option (Dealing.Plan Y.G)}
theorem deal_same (hg : g.s = Y.s) (far : Far n n') (h : Decided T a g κ n d π) (h' : Decided T a g κ n' d' π') {x : Bytes}
    (hx : ("freshet/deal", x) ∈ n.hashed) (hx' : ("freshet/deal", x) ∈ n'.hashed) : n.deal = n'.deal := by
  obtain ⟨u, a0, -, a1, r, hd, y, a2, a3, a4, a5, a6, a7, a8⟩ := h.1 x hx
  obtain ⟨u', b0, -, b1, r', hd', y', b2, b3, b4, b5, b6, b7, b8⟩ := h'.1 x hx'
  have len : ∀ i ∈ y.counted, (hd i).length = 64 := fun i hi => by
    obtain ⟨j, rfl⟩ := party_of hg a4 hi
    obtain ⟨_, -, e, -⟩ := a8 j hi; rw [e]; exact dig_length ..
  have len' : ∀ i ∈ y'.counted, (hd' i).length = 64 := fun i hi => by
    obtain ⟨j, rfl⟩ := party_of hg b4 hi
    obtain ⟨_, -, e, -⟩ := b8 j hi; rw [e]; exact dig_length ..
  have e := a5.symm.trans b5
  have c := congrArg List.length e
  rw [List.length_append, List.length_append, List.length_append, List.length_append, flatMap_len len, flatMap_len len', a3, b3] at c
  simp only [numbers, List.length_map, List.length_drop] at c
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp only [List.length_append]; omega)
  obtain ⟨e0, rfl⟩ := List.append_inj e1 (a1.trans b1.symm)
  have ec : y.counted = y'.counted := a3.trans b3.symm
  rw [← ec] at e2 len' b8
  have eh := flatMap_same (fun i hi => ⟨len i hi, len' i hi⟩) e2
  rw [Option.mem_def.1 a0, Option.mem_def.1 b0,
    dealIs_unique a7 b7 ec (a6.trans b6.symm) fun i hi => took_same hg far e0 (a8 i hi) (eh _ hi ▸ b8 i hi)]
theorem plan_same (hg : g.s = Y.s) (far : Far n n') (h : Decided T a g κ n d π) (h' : Decided T a g κ n' d' π') {x : Bytes}
    (hx : ("freshet/plan", x) ∈ n.hashed) (hx' : ("freshet/plan", x) ∈ n'.hashed) : n.plan = n'.plan := by
  obtain ⟨u, a0, -, a1, w, r, S, y, a2, a3, a4, a5, a6⟩ := h.2 x hx
  obtain ⟨u', b0, -, b1, w', r', S', y', b2, b3, b4, b5, b6⟩ := h'.2 x hx'
  obtain ⟨e1, rfl⟩ := List.append_inj (a3.symm.trans b3) ((dig_length ..).trans (dig_length ..).symm)
  obtain rfl : w = w' := congrArg Prod.snd (far _ a2 _ b2 e1)
  have e : u.deal = u'.deal := Option.some.inj (a1.symm.trans ((deal_same hg far h h' a2 b2).trans b1))
  rw [Option.mem_def.1 a0, Option.mem_def.1 b0, planIs_unique a6 (e ▸ b6) (readPlan_same a4 b4) (a5.trans b5.symm)]
/-- The test of echoes gives the model's quorum. -/
theorem quorum_of_hold (hg : g.s = Y.s) (hl : l ∉ Y.C) {O : Oracles} {k : Links} (hk : k.me = l + 1) {d tags : Bytes}
    (h : k.hold O g d tags = .ok ()) {p : Party Y → Prop} (own : p l)
    (hp : ∀ j ∉ Y.C, j ≠ l → k.heard[j.val]! = true → cut tags (32 * j.val) 32 = echoTag O k.back[j.val]! d → p j) :
    Dealing.Quorum (G := Y.G) p := by
  unfold Links.hold at h
  split_ifs at h with _ c
  generalize hL : (List.range g.s.n).filter _ = L at c
  have nd : L.Nodup := hL ▸ List.nodup_range.filter _
  have hin : ∀ j ∈ L, j < Y.s.n ∧ j + 1 ≠ k.me ∧ k.heard[j]! = true ∧ cut tags (32 * j) 32 = echoTag O k.back[j]! d := fun j hj => by
    rw [← hL, List.mem_filter, List.mem_range, decide_eq_true_eq, hg] at hj
    exact hj
  have c1 : (insert l.val L.toFinset).card = L.length + 1 := by
    rw [Finset.card_insert_of_notMem fun c => (hin _ (List.mem_toFinset.1 c)).2.1 hk.symm, List.toFinset_card_of_nodup nd]
  have c2 : (insert l.val L.toFinset) ⊆ ((Finset.univ.filter fun j : Party Y => j ∉ Y.C ∧ p j) ∪ Y.C).image Fin.val := fun j hj => by
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, own⟩))
    · obtain ⟨j1, j2, j3, j4⟩ := hin j (List.mem_toFinset.1 hj)
      refine Finset.mem_image.2 ⟨⟨j, j1⟩, ?_, rfl⟩
      by_cases c : (⟨j, j1⟩ : Party Y) ∈ Y.C
      · exact Finset.mem_union_right _ c
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hp _ c (fun e => j2 (by rw [hk, ← e])) j3 j4⟩)
  have c3 := ((Finset.card_le_card c2).trans Finset.card_image_le).trans (Finset.card_union_le _ _)
  rw [hg] at c
  unfold Dealing.Quorum
  refine le_trans (show Y.s.t ≤ _ by omega) (c3.trans (le_of_eq ?_))
  congr
end Echo
open Echo

variable {s : State Y} {t : Kept Y} {m : Dealing.State Y.G}
/-- Equal strings give equal values. -/
theorem SessionFacts.agree (h : SessionFacts T a g κ s t m) (hg : g.s = Y.s) (j j' x) :
    (("freshet/deal", x) ∈ (t.notes κ j).hashed → ("freshet/deal", x) ∈ (t.notes κ j').hashed → (t.notes κ j).deal = (t.notes κ j').deal) ∧
    (("freshet/plan", x) ∈ (t.notes κ j).hashed → ("freshet/plan", x) ∈ (t.notes κ j').hashed → (t.notes κ j).plan = (t.notes κ j').plan) :=
  ⟨deal_same hg (h.apart j j') (h.decided j) (h.decided j'), plan_same hg (h.apart j j') (h.decided j) (h.decided j')⟩
/-- A party that passes the test of echoes on the digest of its deal holds the deal in the model. -/
theorem holds_of_echoes (h : SessionFacts T a g κ s t m) (hg : g.s = Y.s) (hl : l ∉ Y.C) {O : Oracles} (hO : ∀ k d, echoTag O k d = echoTag Y.O k d)
    {k : Links} (hk : k.me = l + 1) {x dig tags : Bytes} (hx : ("freshet/deal", x) ∈ (t.notes κ l).hashed) (hd : dig = bytesG Y.O "freshet/deal" x 64)
    (hold : k.hold O g dig tags = .ok ()) (sound : ∀ j ∉ Y.C, j ≠ l → k.heard[j.val]! = true →
      cut tags (32 * j.val) 32 = echoTag Y.O k.back[j.val]! dig → dig ∈ (t.notes κ j).echoed) :
    ∀ d ∈ (t.notes κ l).deal, m.HoldsDeal κ l d := fun d e => by
  have own : (m.proc κ l).deal = some d := by
    obtain ⟨u, a0, a1, -⟩ := (h.decided l).1 x hx
    rw [a1, ← Option.mem_def.1 a0, e]
  refine ⟨own, quorum_of_hold hg hl hk hold own fun j c ne hj v => ?_⟩
  obtain ⟨y, hy, e1, -⟩ := h.echoed j _ (sound j c ne hj (hO _ _ ▸ v))
  obtain rfl := h.apart l j _ hx _ hy (hd.symm.trans e1)
  obtain ⟨u, a0, a1, -⟩ := (h.decided j).1 x hy
  rw [a1, ← Option.mem_def.1 a0, ← (h.agree hg l j x).1 hx hy, e]
theorem holdsPlan_of_echoes (h : SessionFacts T a g κ s t m) (hg : g.s = Y.s) (hl : l ∉ Y.C) {O : Oracles}
    (hO : ∀ k d, echoTag O k d = echoTag Y.O k d) {k : Links} (hk : k.me = l + 1) {x dig tags : Bytes}
    (hx : ("freshet/plan", x) ∈ (t.notes κ l).hashed) (hd : dig = bytesG Y.O "freshet/plan" x 64)
    (hold : k.hold O g dig tags = .ok ()) (sound : ∀ j ∉ Y.C, j ≠ l → k.heard[j.val]! = true →
      cut tags (32 * j.val) 32 = echoTag Y.O k.back[j.val]! dig → dig ∈ (t.notes κ j).echoed) :
    ∀ π ∈ (t.notes κ l).plan, m.HoldsPlan κ l π := fun π e => by
  have own : (m.proc κ l).plan = some π := by
    obtain ⟨u, a0, a1, -⟩ := (h.decided l).2 x hx
    rw [a1, ← Option.mem_def.1 a0, e]
  refine ⟨own, quorum_of_hold hg hl hk hold own fun j c ne hj v => ?_⟩
  obtain ⟨y, hy, e1, -⟩ := h.echoed j _ (sound j c ne hj (hO _ _ ▸ v))
  obtain rfl := h.apart l j _ hx _ hy (hd.symm.trans e1)
  obtain ⟨u, a0, a1, -⟩ := (h.decided j).2 x hy
  rw [a1, ← Option.mem_def.1 a0, ← (h.agree hg l j x).2 hx hy, e]

end Refine.Freshet.Whole
