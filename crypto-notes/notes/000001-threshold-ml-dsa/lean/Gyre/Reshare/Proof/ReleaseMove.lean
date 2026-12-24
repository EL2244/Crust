import Gyre.Reshare.Proof.ReleaseCalls
import Gyre.Reshare.Proof.Apart
import Gyre.Reshare.Proof.Padded
/-! # Released shares under two sets of coins -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows Header Event View Members Plan Statement Coins Suite Note Ext opensOf Twin opensFrom keyVec
  serve_notes chain consumed addCalls nodup_eraseDups)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω₁ ω₂ : Coins p} {s s' s₁ : State p} {g N : ℕ} {π : Record p}

/-- The polynomials of the values at the node after V. -/
abbrev polys (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (sid : Sid p) (V : View p) : List Fq[X] :=
  (sharing Γ H E ω sid V).1.front.2.1
theorem polys_length (G : Γ.Good) (ω₁ ω₂ : Coins p) (sid : Sid p) (V : View p) :
    (polys Γ H E ω₁ sid V).length = (polys Γ H E ω₂ sid V).length := by
  have h1 := congrArg (fun c : Plan PUnit × Bool => c.1.front.2.1.length) (skeleton_bare (H := H) (E := E) G ω₁ sid V)
  have h2 := congrArg (fun c : Plan PUnit × Bool => c.1.front.2.1.length) (skeleton_bare (H := H) (E := E) G ω₂ sid V)
  simp only [Plan.front_map, List.length_map] at h1 h2
  exact h1.symm.trans h2
section Lists
variable {c : Committee p} (ok : c.Ok) (fit : c.Fit) {P P' : List Fq[X]} (h : ∀ y ∈ P, y.natDegree ≤ c.f)
  (h' : ∀ y ∈ P', y.natDegree ≤ c.f) (hc : ∀ a ∈ c.padded, P.map (eval (c.point a)) = P'.map (eval (c.point a)))
include ok fit h h' hc
theorem evals_move (hl : P.length = P'.length) (j : Party p) (i : ℕ) (hi : i < P.length) :
    P[i].eval (c.point j) = (P'[i]'(hl ▸ hi)).eval (c.point j) +
      (∏ a ∈ c.padded, (1 - c.point j * (c.point a)⁻¹)) * (P[i].eval 0 - (P'[i]'(hl ▸ hi)).eval 0) := by
  refine Committee.eval_of_padded ok fit (h _ (List.getElem_mem _)) (h' _ (List.getElem_mem _)) (fun a ha => ?_) j
  have := congrArg (·[i]?) (hc a ha)
  simpa [hi, hl ▸ hi] using this
theorem evals_eq (h0 : P.map (eval 0) = P'.map (eval 0)) (j : Party p) :
    P.map (eval (c.point j)) = P'.map (eval (c.point j)) := by
  have hl : P.length = P'.length := by simpa using congrArg List.length h0
  apply List.ext_getElem (by simpa using hl)
  intro i h1 h2
  have hi : i < P.length := by simpa using h1
  have := congrArg (·[i]?) h0
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi), Option.map_some,
    Option.some.injEq] at this
  simp only [List.getElem_map]
  rw [evals_move ok fit h h' hc hl j i hi, this]; simp
theorem move_core (hl : P.length = P'.length) (j : Party p) (J : Finset (Party p)) (hJm : J ⊆ c.members) (card : c.f < #J)
    (sh : Party p → List Fq) (hj : sh j = P'.map (eval (c.point j))) (hJ : ∀ a ∈ J, sh a = P'.map (eval (c.point a))) :
    ((sh j).mapIdx fun i x => x + (∏ a ∈ c.padded, (1 - c.point j * (c.point a)⁻¹)) *
      ((P.map (eval 0)).getD i 0 - ∑ a ∈ J, c.weight J a * (sh a).getD i 0)) = P.map (eval (c.point j)) := by
  rw [hj]
  apply List.ext_getElem (by simpa using hl.symm)
  intro i h1 h2
  have hi : i < P.length := by simpa using h2
  have hi2 : i < P'.length := hl ▸ hi
  have hsum : ∑ a ∈ J, c.weight J a * (sh a).getD i 0 = P'[i].eval 0 := by
    rw [← Committee.sum_weight_eval ok hJm ((h' _ (List.getElem_mem hi2)).trans_lt card)]
    exact sum_congr rfl fun a ha => by rw [hJ a ha]; simp [hi2]
  simp only [List.getElem_mapIdx, List.getElem_map, hsum]
  rw [evals_move ok fit h h' hc hl j i hi]
  simp [hi]
end Lists
theorem sharesAt_eq (ω : Coins p) (s : State p) (sid V j)
    (hk : (node Γ H E ω s sid j V).1.front.1 = 3 ∨ (node Γ H E ω s sid j V).1.front.1 = 4) :
    sharesAt Γ H E ω s sid V j = (node Γ H E ω s sid j V).1.front.2.1 := by
  unfold sharesAt
  generalize (node Γ H E ω s sid j V).1 = c at hk
  cases c <;> simp [Plan.front, Plan.sent] at hk ⊢

/-- In a batch of the record, both sharings agree on the padded set. -/
theorem polys_padded (G : Γ.Good) (F : Final Γ H E g N π ω₁ s s₁) {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E π ω₁ ω₂ k δ)
    {b : Used p} (hb : b ∈ π.batches) {j x} (hx : s₁.member b.sid j = some x) {V : View p} (h₀ : V ≠ [])
    (hV : V.head? = x.view.head?) : ∀ a ∈ b.sid.1.com.padded,
      (polys Γ H E ω₁ b.sid V).map (eval (b.sid.1.com.point a)) = (polys Γ H E ω₂ b.sid V).map (eval (b.sid.1.com.point a)) := by
  intro a ha
  obtain ⟨D, h, W, e, -, -, ht⟩ := F.basic.tested b.sid j x hx (by intro h; rw [h] at hV; cases V <;> simp_all)
  obtain ⟨U, rfl⟩ := head_eq e h₀ hV
  have := congrArg (fun c : Plan Fq => c.front.2.1) (sharing_at_eq (H := H) (E := E) G (ω₁ := ω₁) (ω₂ := ω₂) (sid := b.sid) (D := D)
    (h := h) (x := b.sid.1.com.point a) (tapePoly_at_eq fun i hi hp t => ?_) (fun n hn i => ?_) U)
  · simpa only [Plan.front_map] using this
  · have := ht i
    rw [if_pos hi] at this
    obtain ⟨-, k, hk, hc⟩ := this
    have hk : h i = some k := hk
    split at hc
    · obtain ⟨-, v, hv, -⟩ := hc
      have hv : k.points = some v := hv
      simp [hk, hv] at hp
    · obtain ⟨⟨z, hz, -⟩, -⟩ := hc
      obtain ⟨m, hm, -⟩ := member_spec (Option.mem_def.1 hz)
      rw [hm, Option.getD_some]
      by_cases d : b.Deals i m
      · exact L.padded b hb i m d t a ha
      · have := L.same m fun b' hb' i' d' => by
          obtain ⟨e₁, rfl⟩ := F.deals_sid G hb' d' (Option.mem_def.1 hz) hm
          obtain rfl : b = b' := by rw [(F.batch G hb).1, (F.batch G hb').1, e₁]
          exact d d'
        simp only [dealt, this]
  · have fit := (F.formed.fit b hb).2.1
    obtain ⟨v, hv⟩ := F.basic.holds' hx hn
    have on : Descends g s₁ n := by
      rcases F.batch_cases hb with h1 | ⟨n', h1, h2⟩
      · obtain ⟨⟨c, hc⟩, -⟩ := mem_born.1 (List.mem_of_getElem? h1)
        simp [Task.name, hc] at hn
      · obtain rfl : n' = n := Option.some.inj ((Option.mem_def.1 h1).symm.trans hn)
        exact h2
    obtain ⟨b', hb', e₁, e₂⟩ := F.name_in_record G (stored_mem hv) on
    rw [← (fit.name hn).2] at ha ⊢
    exact L.keys b' hb' n e₁.symm (head_of_prefix e₂ (F.batch G hb').2.2.2.1.ne_nil).symm i a ha

variable (G : Γ.Good) (B : Basic Γ H E ω₁ s) (hL : ¬ Lucky Γ H E ω₁ s)
  (hs' : s' = { s with disk := s.disk.map (midDisk Γ H E g ω₂ s) })
include hs' in
theorem stored_mid (j : Party p) (n : Name p) : s'.stored j n = (s.stored j n).map fun v =>
    if Descends g s n then fun i => (keyPoly Γ H E ω₂ n i).eval (n.com.point j) else v := by
  rw [hs']
  exact stored_map s (fun a b v => if Descends g s b then fun i => (keyPoly Γ H E ω₂ b i).eval (b.com.point a) else v) j n
include G B hL hs' in
/-- The shares of a member in the middle game, and the degrees. -/
theorem mid_front {sid : Sid p} (fit : sid.1.Fit) (on : ∀ n ∈ sid.1.name, Descends g s n) {j x} (hx : s.member sid j = some x)
    {V : View p} (hV : V.head? = x.view.head?)
    (hk : (skeleton Γ H E sid V).1.front.1 = 3 ∨ (skeleton Γ H E sid V).1.front.1 = 4) :
    (node Γ H E ω₂ s' sid j V).1.front.2.1 = (polys Γ H E ω₂ sid V).map (eval (sid.1.com.point j)) ∧
      ∀ y ∈ polys Γ H E ω₂ sid V, y.natDegree ≤ sid.1.com.f := by
  obtain ⟨D, h, W, e⟩ := ne_nil_of_kind (Γ := Γ) (H := H) (E := E) (sid := sid) (V := V) (by omega)
  obtain ⟨h1, h2⟩ := B.onPoly' G hL ω₂ s' fit hx (fun n hn => by
    obtain ⟨v, hv⟩ := B.holds' hx hn
    rw [stored_mid hs', hv, Option.map_some, if_pos (on n hn)]) (V := V) (by simp [e]) hV
  rw [kind_eq G ω₂] at hk
  exact ⟨by rw [h1, Plan.front_map], h2.front hk⟩
include G B hL in
theorem real_front {sid : Sid p} (fit : sid.1.Fit) {j x} (hx : s.member sid j = some x)
    (hk : (skeleton Γ H E sid x.view).1.front.1 = 3 ∨ (skeleton Γ H E sid x.view).1.front.1 = 4) :
    (node Γ H E ω₁ s sid j x.view).1.front.2.1 = (polys Γ H E ω₁ sid x.view).map (eval (sid.1.com.point j)) ∧
      ∀ y ∈ polys Γ H E ω₁ sid x.view, y.natDegree ≤ sid.1.com.f := by
  obtain ⟨D, h, W, e⟩ := ne_nil_of_kind (Γ := Γ) (H := H) (E := E) (sid := sid) (V := x.view) (by omega)
  obtain ⟨h1, h2⟩ := B.onPoly G hL fit hx (V := x.view) (by simp [e]) rfl
  rw [kind_eq G ω₁] at hk
  exact ⟨by rw [h1, Plan.front_map], h2.front hk⟩
/-- The honest members that accepted the same dealings. -/
def fellows (s : State p) (sid : Sid p) (V : View p) : Finset (Party p) :=
  {a | a ∉ p.C ∧ ∃ n ∈ sid.2 a, ∃ y ∈ s.procs[n]?, y.members = some sid.2 ∧ y.view.head? = V.head?}
include B in
theorem fellows_member {sid j x} (hx : s.member sid j = some x) (V : View p) :
    ∀ a ∈ fellows s sid V, ∃ y, s.member sid a = some y ∧ V.head? = y.view.head? := by
  intro a ha
  obtain ⟨haC, n, hn, y, hy, hm, hh⟩ := (mem_filter.1 ha).2
  obtain ⟨n₀, -, hx₀, -, ht, hM⟩ := member_spec hx
  obtain ⟨y', hy', e1, e2⟩ := ((B.honest n₀ x hx₀).2.2.2.2.2 _ hM).2.2.2.2.2 a haC n hn
  have : y' = y := Option.some.inj ((Option.mem_def.1 hy').symm.trans hy)
  subst this
  exact ⟨y', member_iff.2 ⟨n, hn, hy, e1, e2.trans ht, hm⟩, hh.symm⟩
include B in
theorem fellows_card {sid : Sid p} (fit : sid.1.Fit) {j x} (hx : s.member sid j = some x)
    (hl : (skeleton Γ H E sid x.view).2 = true) : sid.1.com.f < #(fellows s sid x.view) := by
  obtain ⟨L, hLV, a⟩ := exists_lockedAt hl
  obtain ⟨ok, lst, -⟩ := B.listed hx
  have key : ∀ (J : Finset (Party p)) (W : View p), W ≠ [] → W <+: x.view → 2 * sid.1.com.f + 1 ≤ #J →
      (∀ i ∈ J, (sid.2 i).isSome ∧ (i ∉ p.C → ∃ y, s.member sid i = some y ∧ W <+: y.view)) →
      sid.1.com.f < #(fellows s sid x.view) := fun J W h₀ hW hJ hh => by
    refine lt_of_lt_of_le (honest_many fit.com (fun i hi _ => lst i (hh i hi).1) hJ) (card_le_card fun i hi => ?_)
    obtain ⟨hi, hC⟩ := mem_sdiff.1 hi
    obtain ⟨y, hy, hyV⟩ := (hh i hi).2 hC
    obtain ⟨n, hn, hy', -, -, hm⟩ := member_spec hy
    refine mem_filter.2 ⟨mem_univ _, hC, n, hn, y, hy', hm, ?_⟩
    rw [← head_of_prefix hyV h₀, ← head_of_prefix hW h₀]
  obtain ⟨D, h, U, e, rfl, -, -, ⟨-, o, rfl⟩ | ⟨rfl, rfl, -⟩⟩ := a.shape
  · obtain ⟨P, -, -, hP⟩ := B.shown sid j x (.dealt D h :: U) o hx (by simpa using hLV)
    refine key _ (.dealt D h :: U) (by simp) ((List.prefix_append _ [.shown o]).trans (by simpa using hLV)) hP fun i hi => ?_
    obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
    refine ⟨h1, fun hC => ?_⟩
    obtain ⟨y, hy, hyV, -⟩ := B.said _ _ _ (h2.resolve_left hC)
    exact ⟨y, hy, hyV⟩
  · have hP := B.echoed sid j x [.dealt D h] hx (by simpa using hLV)
    refine key _ [.dealt D h] (by simp) ((List.prefix_append _ [.echoed]).trans (by simpa using hLV)) (ok.1.2.1.trans hP)
      fun i hi => ?_
    obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
    refine ⟨h1, fun hC => ?_⟩
    obtain ⟨y, hy, hyV, -⟩ := B.said _ _ _ (h2.resolve_left hC)
    exact ⟨y, hy, hyV⟩
include G B hL hs' in
/-- The moved shares are the points of the real sharing. -/
theorem moved_eq {sid : Sid p} (fit : sid.1.Fit) (on : ∀ n ∈ sid.1.name, Descends g s n) {j x} (hx : s.member sid j = some x)
    (hc : ∀ a ∈ sid.1.com.padded, (polys Γ H E ω₁ sid x.view).map (eval (sid.1.com.point a)) =
      (polys Γ H E ω₂ sid x.view).map (eval (sid.1.com.point a)))
    (hl : (skeleton Γ H E sid x.view).2 = true)
    (hk : (skeleton Γ H E sid x.view).1.front.1 = 3 ∨ (skeleton Γ H E sid x.view).1.front.1 = 4) :
    moved Γ H E ω₂ s' sid x.view j ((polys Γ H E ω₁ sid x.view).map (eval 0)) =
      (polys Γ H E ω₁ sid x.view).map (eval (sid.1.com.point j)) := by
  have K := skel (p := p) (H := H) (E := E) G
  have at' : ∀ a y, s.member sid a = some y → x.view.head? = y.view.head? →
      sharesAt Γ H E ω₂ s' sid x.view a = (polys Γ H E ω₂ sid x.view).map (eval (sid.1.com.point a)) := fun a y hy hh => by
    rw [sharesAt_eq _ _ _ _ _ (by rw [← K.kind]; exact hk), (mid_front G B hL hs' fit on hy hh hk).1]
  have hf : fellows s' sid x.view = fellows s sid x.view := by rw [hs']; rfl
  refine move_core (B.listed hx).1.1 fit.com (real_front G B hL fit hx hk).2 (mid_front G B hL hs' fit on hx rfl hk).2 hc
    (polys_length G ω₁ ω₂ sid x.view) j (fellows s' sid x.view) (fun a ha => ?_)
    (hf ▸ fellows_card B fit hx hl) (sharesAt Γ H E ω₂ s' sid x.view) (at' j x hx rfl) fun a ha => ?_
  · obtain ⟨y, hy, -⟩ := fellows_member B hx _ a (hf ▸ ha)
    exact (B.listed hy).2.2.2.2
  · obtain ⟨y, hy, hh⟩ := fellows_member B hx _ a (hf ▸ ha)
    exact at' a y hy hh
end Gyre.Reshare
