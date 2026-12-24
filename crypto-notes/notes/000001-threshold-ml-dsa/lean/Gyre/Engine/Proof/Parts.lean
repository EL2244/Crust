import Gyre.Engine.Proof.PartsTwin
import Gyre.Engine.Proof.Padded
import Gyre.Engine.Proof.Locked
import Gyre.Engine.Proof.Extend
import Gyre.Engine.Proof.Natural
/-! # Parts and pads get twin answers -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- Before its lock, a batch outside the record holds the same values on both coins. -/
def Outside : Prop := ∀ (p : Setup) (Γ : Suite) (G : Γ.Good) H E (g N : ℕ) (π : Record p) (ω₁ ω₂ : Coins p) (k : KeyDraw)
  (δ : Fin N → G.Draw), p.Ok → Linked G H E π ω₁ ω₂ k δ → ∀ s, Hopeful (Γ := Γ) H E g N π ω₁ s → ∀ sid j x,
    s.member sid j = some x → (∀ b ∈ π.batches, b.sid ≠ sid) → (skeleton Γ H E sid x.view).2 = false →
    (sharing Γ H E ω₁ sid x.view).1.front = (sharing Γ H E ω₂ sid x.view).1.front

theorem batch_used {g : ℕ} {s : State p} (hg : (s.born[g]?).isSome) {b} (hb : b ∈ (record Γ H E g s).batches) :
    b = used Γ H E s b.sid ∧ ∃ V k, (b.sid, V, k) ∈ s.first := by
  rcases List.mem_cons.1 hb with rfl | hb
  · refine ⟨rfl, ?_⟩
    obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 hg
    have e : s.born.getD g (fun _ => none) = M := by rw [List.getD_eq_getElem?_getD, hM]; rfl
    show ∃ V k, ((Task.keygen, s.born.getD g fun _ => none), V, k) ∈ s.first
    rw [e]; exact mem_born.1 (List.mem_of_getElem? hM)
  · obtain ⟨sid, hs, rfl⟩ := List.mem_map.1 hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hs)
    exact ⟨rfl, y.2.1, y.2.2, List.mem_reverse.1 (List.mem_filter.1 hy).1⟩

theorem found {π : Record p} {sid : Sid p} {b} (h : π.batches.find? (·.sid = sid) = some b) : b ∈ π.batches ∧ b.sid = sid :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

section
variable (hN : Natural) (hR : Reaches) (hI : Invariant) (G : Γ.Good) (hp : p.Ok) {g N : ℕ} {π : Record p} {ω₁ ω₂ : Coins p}
  {k : KeyDraw} {δ : Fin N → G.Draw} (hl : Linked G H E π ω₁ ω₂ k δ) {s : State p} (hs : Hopeful (Γ := Γ) H E g N π ω₁ s)
include hI G hp hs
theorem shift_known (x : PadIn p) (hx : (x.2.2.2.2.1 ∈ p.C ∨ (x.2.2.2.2.1, x.1) ∈ s.disclosed) ∨
    (x.2.2.2.2.2 ∈ p.C ∨ (x.2.2.2.2.2, x.1) ∈ s.disclosed)) : shift (Γ := Γ) H E π ω₁ ω₂ x = 0 := by
  obtain ⟨sid, V, G', v, i, j⟩ := x
  obtain ⟨h0, s', hlater, hluck, hrec, hborn, -⟩ := hs
  obtain ⟨hext, hinv⟩ := hI p Γ G H E ω₁ hp
  simp only [shift]
  split
  · rfl
  · rename_i b hb
    obtain ⟨hb', rfl⟩ := found hb
    rw [← hrec] at hb'
    obtain ⟨-, W, n, hW⟩ := batch_used hborn hb'
    have no := ((hinv s' (h0.trans hlater) hluck).used _ _ _ hW).2.1
    have sub := (hext s s' hlater).1.disclosed.subset
    rw [if_neg]
    rintro ⟨-, -, -, hi, hj, -⟩
    rcases hx with (h | h) | h | h
    exacts [hi h, no _ (sub h), hj h, no _ (sub h)]

include hN hR hl in
/-- On a transcript that a locked member held, both sharings open to the same sums. -/
theorem same_sums {s' : State p} (hlater : Later Γ H E ω₁ s s') (hluck : ¬ Lucky Γ H E ω₁ s') {b} (hb : b ∈ π.batches)
    (hu : b = used Γ H E s' b.sid) (hf : ∃ V n, (b.sid, V, n) ∈ s'.first) {j x} (hx : s.member b.sid j = some x)
    (hj : j ∈ b.lockers) (hk : (skeleton Γ H E b.sid x.view).1.front.1 = 0) (hun : (skeleton Γ H E b.sid x.view).2 = false) :
    (sharing Γ H E ω₁ b.sid x.view).1.front.2.1.map (eval 0) = (sharing Γ H E ω₂ b.sid x.view).1.front.2.1.map (eval 0) := by
  have hr := hs.1.trans hlater
  have B := (hR p Γ G H E ω₁ hp).2 s' hr
  have I := (hI p Γ G H E ω₁ hp).2 s' hr hluck
  obtain ⟨y, hy, grow⟩ := ((hI p Γ G H E ω₁ hp).1 s s' hlater).1.member hx
  have hxy : x.view <+: y.view := grow.2.2.2.1
  have hby : b.view <+: y.view := by
    rw [hu] at hj ⊢
    obtain ⟨y', hy', h⟩ := (mem_filter.1 hj).2
    obtain rfl : y' = y := Option.some.inj ((Option.mem_def.1 hy').symm.trans hy)
    exact h
  have hlock : (skeleton Γ H E b.sid b.view).2 = true := by
    obtain ⟨W, n, hW⟩ := hf
    obtain ⟨hl', -, a, v, hsaid⟩ := B.first.2 _ _ _ hW
    obtain ⟨z, hz, hWz, -⟩ := B.said _ _ _ hsaid
    obtain ⟨L, hLW, hL⟩ := exists_lockedAt hl'
    have e := B.lockView_eq hN G hp hluck hz (hLW.trans hWz) hL
    have : b.view = L := by rw [hu]; exact e
    rw [this]; exact hL.1
  have hpre : x.view <+: b.view := (List.prefix_or_prefix_of_prefix hxy hby).resolve_right fun h => by
    rw [skeleton_mono h hlock] at hun; cases hun
  obtain ⟨D, h, W, hV⟩ := ne_nil_of_kind (sid := b.sid) (V := x.view) (by rw [hk]; omega)
  obtain ⟨U, hU⟩ := hpre
  obtain ⟨e, U, rfl⟩ : ∃ e U', U = e :: U' := by
    cases U with
    | nil => rw [← hU, List.append_nil, hun] at hlock; cases hlock
    | cons e U => exact ⟨e, U, rfl⟩
  have hstep : x.view ++ [e] <+: b.view := ⟨U, by rw [← hU]; simp⟩
  have hfit := B.fits _ _ _ x.view e hy (by simp [hV]) (hstep.trans hby)
  rw [hk] at hfit
  obtain ⟨o, rfl⟩ : ∃ o, e = .sums o := by cases e <;> first | exact ⟨_, rfl⟩ | cases hfit
  obtain ⟨U', hU'⟩ := hby
  have t0 := I.locked _ _ _ hy (skeleton_mono ⟨U', hU'⟩ hlock)
  have hbv : b.view = .dealt D h :: (W ++ .sums o :: U) := by rw [← hU, hV]; rfl
  rw [← hU', hbv] at t0
  have t1 : (clear Γ H E ω₁ b.sid D h fun i => (b.sid.1.keyPoly Γ H E ω₁ i).eval 0).True (W ++ .sums o :: U) := by
    have t := (Plan.true_iff _ _).1 t0
    exact (Plan.true_iff _ _).2 ⟨fun A o' hA => t.1 A o' (hA.trans (List.prefix_append _ _)),
      fun A o' hA => t.2 A o' (hA.trans (List.prefix_append _ _))⟩
  have t2 := hl.true b hb D h _ _ hbv t1 fun i => (b.sid.1.keyPoly Γ H E ω₂ i).eval 0
  have read : ∀ ω : Coins p, (clear Γ H E ω b.sid D h fun i => (b.sid.1.keyPoly Γ H E ω i).eval 0).True (W ++ .sums o :: U) →
      o = (sharing Γ H E ω b.sid x.view).1.front.2.1.map (eval 0) := fun ω t => by
    have := ((Plan.true_iff _ _).1 t).1 W o ⟨U, by simp⟩
    rw [clear_eq hN G ω, Plan.front_map, ← hV, ← kind_eq hN G ω] at this
    exact this hk
  exact (read ω₁ t1).symm.trans (read ω₂ t2)

include hN hR hl in
/-- A member's change of its weighted local value is the signed sum of the shifts of its pads. -/
theorem gap_eq (hO : Outside) {sid : Sid p} {j x D h W} (hx : s.member sid j = some x) (hV : x.view = .dealt D h :: W)
    (hk : (skeleton Γ H E sid x.view).1.front.1 = 0)
    (hlow : ∀ y ∈ (sharing Γ H E ω₂ sid x.view).1.front.2.1, y.natDegree ≤ 2 * p.f)
    {G' : Finset (Party p)} (hG : G' ⊆ D) (hc : #G' = 2 * p.f + 1) (hj : j ∈ G') (v : ℕ) :
    weight G' j * (((sharing Γ H E ω₂ sid x.view).1.front.2.1.getD v 0).eval (point j) -
        ((sharing Γ H E ω₁ sid x.view).1.front.2.1.getD v 0).eval (point j)) =
      ∑ i ∈ G'.erase j, signed j i (shift (Γ := Γ) H E π ω₁ ω₂ (sid, x.view, G', v, min i j, max i j)) := by
  have hs' := hs
  obtain ⟨h0, s', hlater, hluck, hrec, hborn, -⟩ := hs'
  have hluck0 : ¬ Lucky Γ H E ω₁ s := fun a => hluck (((hI p Γ G H E ω₁ hp).1 s s' hlater).2 a)
  have B := (hR p Γ G H E ω₁ hp).2 s h0
  have I := (hI p Γ G H E ω₁ hp).2 s h0 hluck0
  have hun : (skeleton Γ H E sid x.view).2 = false := by
    by_contra a
    rw [hV, skeleton_dealt] at a hk
    exact no_sum_after (pre_bare sid D) (by simpa using a) hk
  have ev : ∀ (l : List Fq[X]) (z : Fq), (l.getD v 0).eval z = (l.map (eval z)).getD v 0 := fun l z => by
    rw [← List.getD_map (f := eval z), eval_zero]
  simp only [shift]
  cases hf : π.batches.find? (·.sid = sid) with
  | none =>
    have := hO p Γ G H E g N π ω₁ ω₂ k δ hp hl s hs sid j x hx (fun b hb => by simpa using List.find?_eq_none.1 hf b hb) hun
    simp [this, signed]
  | some b =>
    obtain ⟨hb, rfl⟩ := found hf
    obtain ⟨hu, hfirst⟩ := batch_used hborn (hrec ▸ hb : b ∈ (record Γ H E g s').batches)
    have B' := (hR p Γ G H E ω₁ hp).2 s' (h0.trans hlater)
    have I' := (hI p Γ G H E ω₁ hp).2 s' (h0.trans hlater) hluck
    have hmem : ∀ a ∈ b.lockers, a ∉ p.C ∧ (b.sid.2 a).isSome := fun a ha => by
      rw [hu] at ha
      obtain ⟨y, hy, -⟩ := (mem_filter.1 ha).2
      obtain ⟨n, hn, -⟩ := member_spec (Option.mem_def.1 hy)
      exact ⟨(B'.listed (Option.mem_def.1 hy)).2, by simp [hn]⟩
    dsimp only
    rw [← eval_sub]
    refine centre_sum G' b.lockers (fun a => weight G' a * (((sharing Γ H E ω₂ b.sid x.view).1.front.2.1.getD v 0 -
      (sharing Γ H E ω₁ b.sid x.view).1.front.2.1.getD v 0).eval (point a))) _ hun hj (B.listed hx).2 (fun a ha => (hmem a ha).1) ?_
      (fun a ha => ?_) fun hjL => ?_
    · obtain ⟨V, n, hW⟩ := hfirst
      have h1 := (I'.used _ _ _ hW).2.2
      rw [← hu] at h1
      obtain ⟨D', h', W', e, -, -, ht⟩ := B.tested _ _ _ hx (by simp [hV])
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D = D' ∧ h = h') ∧ W = W' := by simpa [hV] using e
      by_contra hne
      have hdis : Disjoint G' b.lockers := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
      have hsub : G' ∪ b.lockers ⊆ ({i | (b.sid.2 i).isSome} : Finset (Party p)) := fun a ha => by
        rcases mem_union.1 ha with ha | ha
        · have := ht a; rw [if_pos (hG ha)] at this; simpa using this.1
        · simpa using (hmem a ha).2
      have h2 := (card_le_card hsub).trans (B.listed hx).1
      rw [card_union_of_disjoint hdis] at h2
      have h3 := h1.trans (Nat.add_le_add_right ((card_le_card (filter_subset _ _)).trans hp.2.2.2) _)
      omega
    · have := congrArg (fun c : Plan Fq => c.front.2.1)
        (sharing_padded (H := H) (E := E) hN G (fun m t => hl.padded m t a ((padded_spec hp).1 ha)) b.sid x.view)
      simp only [Plan.front_map] at this
      rw [eval_sub, ev, ev, this, sub_self, mul_zero]
    · have hlow1 : ∀ y ∈ (sharing Γ H E ω₁ b.sid x.view).1.front.2.1, y.natDegree ≤ 2 * p.f := by
        have low := (I.onPoly _ _ _ hx x.view (by simp [hV]) rfl).2
        rw [kind_eq hN G ω₁] at hk
        revert low hk
        cases (sharing Γ H E ω₁ b.sid x.view).1 <;> intro hk low <;> first | exact low.1 | cases hk
      have deg : ∀ l : List Fq[X], (∀ y ∈ l, y.natDegree ≤ 2 * p.f) → (l.getD v 0).natDegree ≤ 2 * p.f := fun l hl => by
        by_cases hv : v < l.length
        · rw [List.getD_eq_getElem _ _ hv]; exact hl _ (List.getElem_mem hv)
        · rw [List.getD_eq_default _ _ (by omega)]; simp
      rw [sum_weight_eval hp.1 G' ((natDegree_sub_le _ _).trans_lt (by have := deg _ hlow; have := deg _ hlow1; omega)), eval_sub, ev, ev,
        same_sums hN hR hI G hp hl hs hlater hluck hb hu hfirst hx hjL hk hun, sub_self]
end

theorem stepParts (hN : Natural) (hR : Reaches) (hI : Invariant) (hO : Outside) : StepParts := by
  intro p Γ G H E g N π ω₁ ω₂ k δ hp hl mv hmv s s' z hs hb
  have hθ : ∀ x (y : Fq), shifted (Γ := Γ) H E π ω₁ ω₂ (.inr x) y = y + shift (Γ := Γ) H E π ω₁ ω₂ x := fun _ _ => rfl
  have idle : Twin (fun y y' => Hopeful (Γ := Γ) H E g N π ω₁ y.2.1 → y.1 = y'.1 ∧ Beside (Γ := Γ) H E g ω₁ ω₂ y.2.1 y'.2.1 y'.2.2)
      ((pure ([], s, ()) : Act p Empty (fun _ => Unit) (List Fq × State p × Unit)).via (moveBy (shifted (Γ := Γ) H E π ω₁ ω₂)))
      (pure ([], s', z) : Act p Empty (fun _ => Unit) _) := .ret fun _ => ⟨rfl, hb⟩
  have hprocs : s'.procs = s.procs := by rw [hb.state]
  have hdis : s'.disclosed = s.disclosed := by rw [hb.state]
  show Twin _ ((answer Γ H E _ ω₁ mv (s, ())).via (moveBy (shifted (Γ := Γ) H E π ω₁ ω₂))) (answer Γ H E _ ω₂ mv (s', z))
  cases mv with
  | pad x =>
    simp only [answer, hdis]
    split_ifs with hx
    · rw [via_map]
      refine (twin_pad _ _ hθ x).map fun y y' h _ => ⟨?_, hb⟩
      rw [h, shift_known hI G hp hs x hx, add_zero]
    · exact idle
  | parts n gr =>
    rw [answer_parts, answer_parts, hprocs]
    cases hx : s.procs[n]? with
    | none => exact idle
    | some x =>
      dsimp only
      cases hM : x.members with
      | none => exact idle
      | some M =>
        simp only [Option.elim]
        obtain ⟨h0, s'', hlater, hluck, -⟩ := id hs
        have hluck0 : ¬ Lucky Γ H E ω₁ s := fun a => hluck (((hI p Γ G H E ω₁ hp).1 s s'' hlater).2 a)
        have hmem := ((((hR p Γ G H E ω₁ hp).2 s h0).honest n x hx).2.2.2 M hM).1
        have k1 := congrArg (fun c => c.1.front.1) (skeleton_node G H E ω₁ s (x.task, M) x.party x.view)
        have k2 := congrArg (fun c => c.1.front.1) (skeleton_node G H E ω₂ s' (x.task, M) x.party x.view)
        simp only [Plan.front_map] at k1 k2
        by_cases hgo : x.halted = false ∧ (skeleton Γ H E (x.task, M) x.view).1.front.1 = 0
        swap
        · have : x.halted = true ∨ (skeleton Γ H E (x.task, M) x.view).1.front.1 ≠ 0 := by
            by_contra a; push Not at a; exact hgo ⟨by simpa using a.1, a.2⟩
          rw [step_parts_idle _ _ _ _ _ _ _ _ _ _ _ _ (k1 ▸ this), step_parts_idle _ _ _ _ _ _ _ _ _ _ _ _ (k2 ▸ this)]
          exact idle
        obtain ⟨hh, hk⟩ := hgo
        obtain ⟨D, h, W, hV⟩ := ne_nil_of_kind (sid := (x.task, M)) (V := x.view) (by rw [hk]; omega)
        have n1 := (((hI p Γ G H E ω₁ hp).2 s h0 hluck0).onPoly _ _ _ hmem x.view (by simp [hV]) rfl).1
        obtain ⟨n2, low2⟩ := midOnPoly hN hR G hp ω₂ h0 hluck0 hb.state hmem (V := x.view) (by simp [hV]) rfl
        have hk1 := (kind_eq hN G ω₁ _ _).symm.trans hk
        have hk2 := (kind_eq hN G ω₂ _ _).symm.trans hk
        have key := fun G' a b c v => gap_eq hN hR hI G hp hl hs hO (G' := G') hmem hV hk (by
          revert low2 hk2
          cases (sharing Γ H E ω₂ (x.task, M) x.view).1 <;> intro low hk <;> first | exact low.1 | cases hk) a b c v
        have len : (sharing Γ H E ω₁ (x.task, M) x.view).1.front.2.1.length = (sharing Γ H E ω₂ (x.task, M) x.view).1.front.2.1.length := by
          have := (congrArg (fun c => c.1.front.2.1.length) (skeleton_bare (H := H) (E := E) hN G ω₁ (x.task, M) x.view)).symm.trans
            (congrArg (fun c => c.1.front.2.1.length) (skeleton_bare (H := H) (E := E) hN G ω₂ (x.task, M) x.view))
          simpa [Plan.front_map] using this
        revert n1 n2 hk1 hk2 key len
        generalize sharing Γ H E ω₁ (x.task, M) x.view = c₁, sharing Γ H E ω₂ (x.task, M) x.view = c₂
        obtain ⟨c₁, l₁⟩ := c₁; obtain ⟨c₂, l₂⟩ := c₂
        intro n1 n2 hk1 hk2 key len
        cases c₁ <;> try cases hk1
        cases c₂ <;> try cases hk2
        rename_i v₁ k₁ v₂ k₂
        rw [step_parts _ _ _ _ _ _ _ _ _ _ _ _ hh (congrArg Prod.fst n1) hV, step_parts _ _ _ _ _ _ _ _ _ _ _ _ hh (congrArg Prod.fst n2) hV]
        have len' : v₁.length = v₂.length := len
        simp only [List.length_map, len']
        split_ifs with hg
        swap
        · exact idle
        rw [via_map]
        refine Twin.map (P := Eq) ?_ fun y y' e _ => ⟨e, hb⟩
        simp only [partsOf, List.length_map, len']
        refine twin_mapM _ _ _ _ fun i hi => ?_
        replace hg := hg i (List.mem_range.1 hi)
        cases hgi : gr i with
        | none => exact .ret rfl
        | some G' =>
          dsimp only
          split_ifs with hj
          · refine twin_part _ _ hθ _ _ _ _ _ _ _ ?_
            have ev : ∀ l : List Fq[X], (l.map (eval (point x.party))).getD i 0 = (l.getD i 0).eval (point x.party) := fun l => by
              rw [← List.getD_map (f := eval (point x.party)), eval_zero]
            rw [ev, ev]
            exact key G' (hg G' hgi).1 (hg G' hgi).2 hj i
          · exact .ret rfl
  | _ => simp at hmv
end Gyre.Engine
