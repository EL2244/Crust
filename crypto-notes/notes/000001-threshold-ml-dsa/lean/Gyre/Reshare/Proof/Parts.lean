import Gyre.Reshare.Proof.OtherFacts
import Gyre.Reshare.Proof.PartsTwin
import Gyre.Engine.Proof.Parts
/-! # Parts and pads get twin answers -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header Twin signed)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- The program on sharings with no key, whose front before the lock is that of every key. -/
def bareSharing (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (sid : Sid p) : View p → Plan Fq[X] × Bool
  | .dealt D h :: V => (program Γ H E (size sid D) 0 (tapePoly ω sid D h) sid.1.kind).run V
  | _ => (.stop, false)
theorem sharing_front (ω : Coins p) (sid : Sid p) (V : View p) (hl : (sharing Γ H E ω sid V).2 = false) :
    (sharing Γ H E ω sid V).1.front = (bareSharing Γ H E ω sid V).1.front := by
  rcases V with _ | ⟨e, V⟩
  · rfl
  cases e <;> try rfl
  exact front_unlocked _ _ _ _ _ _ hl
/-- The lock flag reads opened values alone. -/
theorem flag_eq (G : Γ.Good) {S S' : Type} [CommRing S] [Algebra Fq S] [CommRing S'] [Algebra Fq S'] (n : ℕ) (s1 : Vec 5 S) (τ : ℕ → S)
    (s1' : Vec 5 S') (τ' : ℕ → S') (k : Kind p) (V : View p) :
    ((program Γ H E n s1 τ k).run V).2 = ((program Γ H E n s1' τ' k).run V).2 := by
  have a := program_map (H := H) (E := E) (Engine.forget S) G n s1 τ k
  have b := program_map (H := H) (E := E) (Engine.forget S') G n s1' τ' k
  have ea : (Engine.forget S : S → PUnit) ∘ s1 = (Engine.forget S') ∘ s1' := funext fun _ => rfl
  have eb : (Engine.forget S : S → PUnit) ∘ τ = (Engine.forget S') ∘ τ' := funext fun _ => rfl
  rw [ea, eb, b] at a
  have := congrArg (fun c : Plan PUnit => (c.run V).2) a
  simp only [Engine.Plan.run_map] at this
  exact this.symm
theorem sharing_flag (G : Γ.Good) (ω : Coins p) (sid : Sid p) (V : View p) :
    (bareSharing Γ H E ω sid V).2 = (sharing Γ H E ω sid V).2 := by
  rcases V with _ | ⟨e, V⟩
  · rfl
  cases e <;> try rfl
  exact flag_eq G _ _ _ _ _ _ _
/-- A member's local values before the lock are the points of the bare sharing. -/
theorem front_node_eq (G : Γ.Good) (ω : Coins p) (s : State p) {sid : Sid p} {D h j} (hj : Passed sid D h j) (W : View p)
    (hl : (node Γ H E ω s sid j (.dealt D h :: W)).2 = false) :
    (node Γ H E ω s sid j (.dealt D h :: W)).1.front.2.1 =
      (bareSharing Γ H E ω sid (.dealt D h :: W)).1.front.2.1.map (eval (sid.1.com.point j)) := by
  have e₁ : (tape sid.1.com D fun i => pointsOf ω sid h i j) = fun x => (tapePoly ω sid D h x).eval (sid.1.com.point j) :=
    funext fun x => (tapePoly_at ω hj x).2.symm
  simp only [node, e₁] at hl ⊢
  rw [front_unlocked _ _ (fun _ => (0 : Fq[X]).eval (sid.1.com.point j)) _ _ _ hl]
  have := run_eval (H := H) (E := E) G (size sid D) 0 (tapePoly ω sid D h) sid.1.kind (sid.1.com.point j) W
  simp only [Pi.zero_apply] at this
  rw [this, Engine.Plan.front_map]
  rfl

theorem bare_eval (G : Γ.Good) {ω₁ ω₂ : Coins p} {sid : Sid p} {D h} {x : Fq}
    (hτ : ∀ y, (tapePoly ω₁ sid D h y).eval x = (tapePoly ω₂ sid D h y).eval x) (W : View p) :
    (bareSharing Γ H E ω₁ sid (.dealt D h :: W)).1.map (eval x) = (bareSharing Γ H E ω₂ sid (.dealt D h :: W)).1.map (eval x) := by
  have a := run_eval (H := H) (E := E) G (size sid D) 0 (tapePoly ω₁ sid D h) sid.1.kind x W
  have b := run_eval (H := H) (E := E) G (size sid D) 0 (tapePoly ω₂ sid D h) sid.1.kind x W
  simp only [Pi.zero_apply, hτ] at a
  exact (congrArg Prod.fst a).symm.trans (congrArg Prod.fst b)

/-- As Engine's centre_sum, with the corrupt parties of the group alone. -/
theorem centre_sum' (G L : Finset (Party p)) (gap : Party p → Fq) (u : Prop) [Decidable u] (hu : u) {j : Party p} (hj : j ∈ G)
    (hjC : j ∉ p.C) (hL : ∀ a ∈ L, a ∉ p.C) (hne : (G ∩ L).Nonempty) (hC : ∀ a ∈ G, a ∈ p.C → gap a = 0)
    (hsum : j ∈ L → ∑ a ∈ G, gap a = 0) :
    gap j = ∑ i ∈ G.erase j, signed j i (if min i j < max i j ∧ min i j ∈ G ∧ max i j ∈ G ∧ min i j ∉ p.C ∧ max i j ∉ p.C ∧ u then
      if (G ∩ L).min = (max i j : Party p) then gap (min i j) else if (G ∩ L).min = (min i j : Party p) then -gap (max i j) else 0
      else 0) := by
  obtain ⟨c, hc⟩ := min_of_nonempty hne
  obtain ⟨hcG, hcL⟩ := mem_inter.1 (mem_of_min hc)
  have key : ∀ i ∈ G.erase j, signed j i (if min i j < max i j ∧ min i j ∈ G ∧ max i j ∈ G ∧ min i j ∉ p.C ∧ max i j ∉ p.C ∧ u then
      if (G ∩ L).min = (max i j : Party p) then gap (min i j) else if (G ∩ L).min = (min i j : Party p) then -gap (max i j) else 0
      else 0) = if c = j then -gap i else if c = i then gap j else 0 := by
    intro i hi
    obtain ⟨hij, hiG⟩ := mem_erase.1 hi
    have hci : c = i → i ∉ p.C := fun h => h ▸ hL c hcL
    simp only [hc, WithTop.coe_inj, signed]
    by_cases hiC : i ∈ p.C
    · rcases lt_or_gt_of_ne hij with h | h
      · simp [min_eq_left h.le, max_eq_right h.le, hiC, hC i hiG hiC, show c ≠ i from fun e => hci e hiC]
      · simp [min_eq_right h.le, max_eq_left h.le, hiC, hC i hiG hiC, show c ≠ i from fun e => hci e hiC]
    · rcases lt_or_gt_of_ne hij with h | h
      · simp only [min_eq_left h.le, max_eq_right h.le, h, hiG, hj, hiC, hjC, hu, not_false_eq_true, and_self, if_true,
          if_neg h.not_gt]
        split_ifs <;> simp
      · simp only [min_eq_right h.le, max_eq_left h.le, h, hiG, hj, hiC, hjC, hu, not_false_eq_true, and_self, if_true]
        split_ifs with h1 h2 <;> first | rfl | exact (hij (h1.symm.trans h2)).elim
  rw [sum_congr rfl key]
  by_cases hcj : c = j
  · have := hsum (hcj ▸ hcL)
    rw [← add_sum_erase _ _ hj] at this
    simp only [if_pos hcj, sum_neg_distrib]
    linear_combination this
  · simp only [if_neg hcj, sum_ite_eq, mem_erase]
    rw [if_pos ⟨hcj, hcG⟩]

section
variable (G : Γ.Good) {g N : ℕ} {π : Record p} {ω₁ ω₂ : Coins p} {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E π ω₁ ω₂ k δ)
include G L

/-- Inside a batch of the record the two bare sharings agree at the padded points. -/
theorem bare_padded {s s₁ : State p} (F : Final Γ H E g N π ω₁ s s₁) {b : Used p} (hb : b ∈ π.batches) {j x D h W}
    (hx : s.member b.sid j = some x) (hV : x.view = .dealt D h :: W) {a : Party p} (ha : a ∈ b.sid.1.com.padded) (U : View p) :
    (bareSharing Γ H E ω₁ b.sid (.dealt D h :: U)).1.map (eval (b.sid.1.com.point a)) =
      (bareSharing Γ H E ω₂ b.sid (.dealt D h :: U)).1.map (eval (b.sid.1.com.point a)) := by
  refine bare_eval G (tapePoly_at_eq fun i hi hpt t => ?_) U
  obtain ⟨x₁, hx₁, gr⟩ := F.ext.member hx
  obtain ⟨D', h', V', e, -, -, ht⟩ := F.basic.tested _ _ _ hx₁ (fun h0 => by
    have := gr.2.2.2.1; rw [h0, hV] at this; exact List.cons_ne_nil _ _ (List.prefix_nil.1 this))
  obtain ⟨U', hU'⟩ := gr.2.2.2.1
  rw [hV, e] at hU'
  obtain ⟨⟨rfl, rfl⟩, -⟩ : (D = D' ∧ h = h') ∧ W ++ U' = V' := by simpa using hU'
  have hti := ht i
  rw [if_pos hi] at hti
  obtain ⟨hsome, kk, hk, hkk⟩ := hti
  have hiC : i ∉ p.C := fun hiC => by
    rw [if_pos hiC] at hkk
    obtain ⟨-, v, hv, -⟩ := hkk
    simp [Option.mem_def.1 hk, Option.mem_def.1 hv] at hpt
  rw [if_neg hiC] at hkk
  obtain ⟨⟨y, hy, -⟩, -⟩ := hkk
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hsome
  rw [hm, Option.getD_some]
  by_cases hd : ∀ b' ∈ π.batches, ∀ i', ¬ b'.Deals i' m
  · simp only [dealt, L.same m hd]
  push Not at hd
  obtain ⟨b', hb', i', d'⟩ := hd
  obtain ⟨e1, rfl⟩ := F.deals_sid G hb' d' (Option.mem_def.1 hy) hm
  rw [e1]
  exact L.padded b' hb' _ m d' t a (e1 ▸ ha)

/-- On a transcript that a locked member held, both sharings open to the same sums. -/
theorem same_sums {s s₁ : State p} (F : Final Γ H E g N π ω₁ s s₁) {b : Used p} (hb : b ∈ π.batches) {j x}
    (hx : s.member b.sid j = some x) (hj : j ∈ b.lockers) (hk : (skeleton Γ H E b.sid x.view).1.front.1 = 0)
    (hun : (skeleton Γ H E b.sid x.view).2 = false) :
    (sharing Γ H E ω₁ b.sid x.view).1.front.2.1.map (eval 0) = (sharing Γ H E ω₂ b.sid x.view).1.front.2.1.map (eval 0) := by
  obtain ⟨hu, -, -, hlock, htrue, -, -⟩ := F.batch G hb
  obtain ⟨x₁, hx₁, gr⟩ := F.ext.member hx
  have hby : b.view <+: x₁.view := by
    have hj' := hj
    rw [hu] at hj'
    obtain ⟨y', hy', h⟩ := (mem_filter.1 hj').2
    obtain rfl : y' = x₁ := Option.some.inj ((Option.mem_def.1 hy').symm.trans hx₁)
    have hbv : b.view = lockView Γ H E s₁ b.sid := by rw [hu]; rfl
    rw [hbv]; exact h
  have hpre : x.view <+: b.view := (List.prefix_or_prefix_of_prefix gr.2.2.2.1 hby).resolve_right fun h => by
    rw [skeleton_mono h hlock.1] at hun; cases hun
  obtain ⟨D, h, W, hV⟩ := ne_nil_of_kind (sid := b.sid) (V := x.view) (by rw [hk]; omega)
  obtain ⟨U, hU⟩ := hpre
  obtain ⟨e, U, rfl⟩ : ∃ e U', U = e :: U' := by
    cases U with
    | nil =>
      rw [List.append_nil] at hU
      rw [← hU] at hlock
      have := hlock.1
      rw [hun] at this; cases this
    | cons e U => exact ⟨e, U, rfl⟩
  have hstep : x.view ++ [e] <+: b.view := ⟨U, by rw [← hU]; simp⟩
  have hfit := F.basic.fits _ _ _ x.view e hx₁ (by simp [hV]) (hstep.trans hby)
  rw [hk] at hfit
  obtain ⟨o, rfl⟩ : ∃ o, e = .sums o := by cases e <;> first | exact ⟨_, rfl⟩ | cases hfit
  have hbv : b.view = .dealt D h :: (W ++ .sums o :: U) := by rw [← hU, hV]; rfl
  rw [hbv] at htrue
  have t1 : (clear Γ H E ω₁ b.sid D h fun i => (b.sid.1.name.elim 0 (keyPoly Γ H E ω₁) i).eval 0).True (W ++ .sums o :: U) := htrue
  have t2 := L.true b hb D h _ _ hbv t1 fun i => (b.sid.1.name.elim 0 (keyPoly Γ H E ω₂) i).eval 0
  have read : ∀ ω : Coins p, (clear Γ H E ω b.sid D h fun i => (b.sid.1.name.elim 0 (keyPoly Γ H E ω) i).eval 0).True (W ++ .sums o :: U) →
      o = (sharing Γ H E ω b.sid x.view).1.front.2.1.map (eval 0) := fun ω t => by
    have := ((Engine.Plan.true_iff _ _).1 t).1 W o ⟨U, by simp⟩
    rw [clear_eq G ω, Engine.Plan.front_map, ← hV, ← kind_eq G ω] at this
    exact this hk
  exact (read ω₁ t1).symm.trans (read ω₂ t2)
end

theorem bare_low (G : Γ.Good) (ω : Coins p) {sid : Sid p} {D h j} (hj : Passed sid D h j) (W : View p)
    (hk : (bareSharing Γ H E ω sid (.dealt D h :: W)).1.front.1 = 0) :
    ∀ y ∈ (bareSharing Γ H E ω sid (.dealt D h :: W)).1.front.2.1, y.natDegree ≤ 2 * sid.1.com.f := by
  have low := (program_low (Γ := Γ) (H := H) (E := E) G (f := sid.1.com.f) (size sid D) sid.1.kind 0 (tapePoly ω sid D h)
    (fun _ => by simp) (fun x => (tapePoly_at ω hj x).1)).run W
  simp only [bareSharing] at hk ⊢
  revert low hk
  cases ((program Γ H E (size sid D) 0 (tapePoly ω sid D h) sid.1.kind).run W).1 <;> intro hk' low' <;>
    first | exact low'.1 | simp [Engine.Plan.front] at hk'
theorem getD_eval (l : List Fq[X]) (v : ℕ) (z : Fq) : (l.map (eval z)).getD v 0 = (l.getD v 0).eval z := by
  rw [← List.getD_map (f := eval z), eval_zero]

section
variable (G : Γ.Good) {g N : ℕ} {π : Record p} {ω₁ ω₂ : Coins p} {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E π ω₁ ω₂ k δ)
include G L
/-- A member's change of its weighted local value is the signed sum of the shifts of its pads. -/
theorem gap_eq {s : State p} (hs : Hopeful Γ H E g N π ω₁ s) {sid : Sid p} {j x D h W} (hx : s.member sid j = some x)
    (hV : x.view = .dealt D h :: W) (hk : (skeleton Γ H E sid x.view).1.front.1 = 0)
    {G' : Finset (Party p)} (hG : G' ⊆ D) (hc : #G' = 2 * sid.1.com.f + 1) (hj : j ∈ G') (v : ℕ) :
    sid.1.com.weight G' j * ((node Γ H E ω₂ (mirror Γ H E g ω₂ s) sid j x.view).1.front.2.1.getD v 0 -
        (node Γ H E ω₁ s sid j x.view).1.front.2.1.getD v 0) =
      ∑ i ∈ G'.erase j, signed j i (shift (Γ := Γ) H E π ω₁ ω₂ (sid, x.view, G', v, min i j, max i j)) := by
  obtain ⟨s₁, F⟩ := hs.final G
  have B := hs.basic G
  have hL := hs.not_lucky
  have K : Skel p Γ H E := skel G
  have hun : (skeleton Γ H E sid x.view).2 = false := by
    by_contra a
    rw [hV, skeleton_dealt] at a hk
    exact no_sum_after (guarded_bare sid D) (by simpa using a) hk
  have fl1 : (node Γ H E ω₁ s sid j x.view).2 = false := by rw [← K.locked]; exact hun
  have fl2 : (node Γ H E ω₂ (mirror Γ H E g ω₂ s) sid j x.view).2 = false := by rw [← K.locked]; exact hun
  simp only [shift]
  cases hf : π.batches.find? (·.sid = sid) with
  | none =>
    have hout : ∀ b ∈ π.batches, b.sid ≠ sid := fun b hb => by simpa using List.find?_eq_none.1 hf b hb
    obtain ⟨x₁, hx₁, gr⟩ := F.ext.member hx
    have e := (F.node_apart G L hout hx₁ (V := x.view) (by simp [hV]) (head_of_prefix gr.2.2.2.1 (by simp [hV]))
      s (mirror Γ H E g ω₂ s) j).2 fl1
    rw [← e]; simp [signed]
  | some b =>
    obtain ⟨hb, hbs⟩ : b ∈ π.batches ∧ b.sid = sid := ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
    subst hbs
    dsimp only
    have hpass := B.passed hL (F.formed.fit b hb).2.1.com hx hV
    rw [hV] at fl1 fl2
    rw [hV, front_node_eq G ω₁ s hpass W fl1, front_node_eq G ω₂ _ hpass W fl2, getD_eval, getD_eval, ← eval_sub]
    have hsf : ∀ ω : Coins p, (sharing Γ H E ω b.sid (.dealt D h :: W)).1.front = (bareSharing Γ H E ω b.sid (.dealt D h :: W)).1.front :=
      fun ω => sharing_front ω b.sid _ (by rw [← hV]; have := skeleton_bare (H := H) (E := E) G ω b.sid x.view; rw [this] at hun; exact hun)
    simp only [hsf]
    obtain ⟨hu, -, -, -, -, hcount, -⟩ := F.batch G hb
    obtain ⟨ok, fit, -⟩ := F.formed.fit b hb
    have listed := B.listed hx
    refine centre_sum' G' b.lockers (fun a => b.sid.1.com.weight G' a * (((bareSharing Γ H E ω₂ b.sid (.dealt D h :: W)).1.front.2.1.getD v 0 -
      (bareSharing Γ H E ω₁ b.sid (.dealt D h :: W)).1.front.2.1.getD v 0).eval (b.sid.1.com.point a))) _ (by rw [← hV]; exact hun) hj
      listed.2.2.2.1 (fun a ha => ?_) ?_ (fun a haG haC => ?_) fun hjL => ?_
    · rw [hu] at ha
      obtain ⟨y, hy, -⟩ := (mem_filter.1 ha).2
      exact (F.basic.listed (Option.mem_def.1 hy)).2.2.2.1
    · obtain ⟨D', h', W', e', -, -, ht⟩ := B.tested _ _ _ hx (by simp [hV])
      rw [hV] at e'
      obtain ⟨⟨rfl, rfl⟩, -⟩ : (D = D' ∧ h = h') ∧ W = W' := by simpa using e'
      by_contra hne
      have hdis : Disjoint G' b.lockers := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
      have hsub : G' ∪ b.lockers ⊆ ({i | (b.sid.2 i).isSome} : Finset (Party p)) := fun a ha => by
        rcases mem_union.1 ha with ha | ha
        · have := ht a; rw [if_pos (hG ha)] at this; simpa using this.1
        · rw [hu] at ha
          obtain ⟨y, hy, -⟩ := (mem_filter.1 ha).2
          obtain ⟨n, hn, -⟩ := member_spec (Option.mem_def.1 hy)
          simp [hn]
      have h2 := (card_le_card hsub).trans listed.2.2.1
      rw [card_union_of_disjoint hdis] at h2
      have hC : #{j ∈ p.C | (b.sid.2 j).isSome} ≤ b.sid.1.com.f := by
        refine (card_le_card fun a ha => ?_).trans fit.com
        simp only [mem_filter, mem_univ, true_and] at ha
        exact mem_inter.2 ⟨ha.1, listed.2.1 a ha.2⟩
      omega
    · have hmem : a ∈ b.sid.1.com.members := by
        obtain ⟨D', h', W', e', -, -, ht⟩ := B.tested _ _ _ hx (by simp [hV])
        rw [hV] at e'
        obtain ⟨⟨rfl, rfl⟩, -⟩ : (D = D' ∧ h = h') ∧ W = W' := by simpa using e'
        have := ht a; rw [if_pos (hG haG)] at this
        exact listed.2.1 a this.1
      have hpad : a ∈ b.sid.1.com.padded := (Committee.padded_spec ok.1 fit.com).1 (mem_inter.2 ⟨haC, hmem⟩)
      have e := congrArg (fun c : Plan Fq => (c.front.2.1.getD v 0)) (bare_padded G L F hb hx hV hpad W)
      simp only [Engine.Plan.front_map, getD_eval] at e
      simp only [eval_sub, e, sub_self, mul_zero]
    · have hkb : ∀ ω : Coins p, (bareSharing Γ H E ω b.sid (.dealt D h :: W)).1.front.1 = 0 := fun ω => by
        rw [← hsf ω, ← hV, ← kind_eq G ω]; exact hk
      have deg : ∀ ω : Coins p, ((bareSharing Γ H E ω b.sid (.dealt D h :: W)).1.front.2.1.getD v 0).natDegree ≤ 2 * b.sid.1.com.f :=
        fun ω => by
          by_cases hv : v < (bareSharing Γ H E ω b.sid (.dealt D h :: W)).1.front.2.1.length
          · rw [List.getD_eq_getElem _ _ hv]; exact bare_low G ω hpass W (hkb ω) _ (List.getElem_mem hv)
          · rw [List.getD_eq_default _ _ (by omega)]; simp
      have hG' : G' ⊆ b.sid.1.com.members := fun a ha => by
        obtain ⟨D', h', W', e', -, -, ht⟩ := B.tested _ _ _ hx (by simp [hV])
        rw [hV] at e'
        obtain ⟨⟨rfl, rfl⟩, -⟩ : (D = D' ∧ h = h') ∧ W = W' := by simpa using e'
        have := ht a; rw [if_pos (hG ha)] at this
        exact listed.2.1 a this.1
      rw [Committee.sum_weight_eval ok.1 hG' ((natDegree_sub_le _ _).trans_lt (by have := deg ω₁; have := deg ω₂; omega))]
      have ss := same_sums G L F hb hx hjL hk hun
      rw [hV, hsf, hsf] at ss
      have e := congrArg (fun l : List Fq => l.getD v 0) ss
      simp only [getD_eval] at e
      rw [eval_sub, e, sub_self]

theorem shift_known {s : State p} (hs : Hopeful Γ H E g N π ω₁ s) (x : PadIn p)
    (hx : (x.2.2.2.2.1 ∈ p.C ∨ (x.2.2.2.2.1, x.1) ∈ s.disclosed) ∨ (x.2.2.2.2.2 ∈ p.C ∨ (x.2.2.2.2.2, x.1) ∈ s.disclosed)) :
    shift (Γ := Γ) H E π ω₁ ω₂ x = 0 := by
  obtain ⟨sid, V, G', v, i, j⟩ := x
  obtain ⟨s₁, F⟩ := hs.final G
  simp only [shift]
  split
  · rfl
  · rename_i b hb
    have hb' : b ∈ π.batches ∧ b.sid = sid := ⟨List.mem_of_find?_eq_some hb, by simpa using List.find?_some hb⟩
    obtain ⟨hb', rfl⟩ := hb'
    have no := (F.batch G hb').2.2.2.2.2.2
    rw [if_neg]
    rintro ⟨-, -, -, hi, hj, -⟩
    rcases hx with (h | h) | h | h
    exacts [hi h, no _ (F.ext.disclosed.subset h), hj h, no _ (F.ext.disclosed.subset h)]
end

theorem stepParts : StepParts := by
  intro p Γ G H E g N π ω₁ ω₂ k δ L mv hmv s s' z hs hb
  have hθ : ∀ x (y : Fq), shifted (Γ := Γ) H E π ω₁ ω₂ (.inr x) y = y + shift (Γ := Γ) H E π ω₁ ω₂ x := fun _ _ => rfl
  obtain rfl : s' = mirror Γ H E g ω₂ s := hb.state
  have idle : Twin (fun y y' => Hopeful Γ H E g N π ω₁ y.2.1 → y.1 = y'.1 ∧ Beside (Γ := Γ) H E g ω₁ ω₂ y.2.1 y'.2.1 y'.2.2)
      ((pure ([], s, ()) : Act p Empty (fun _ => Unit) (List Fq × State p × Unit)).via (moveBy (shifted (Γ := Γ) H E π ω₁ ω₂)))
      (pure ([], mirror Γ H E g ω₂ s, z) : Act p Empty (fun _ => Unit) _) := .ret fun _ => ⟨rfl, hb⟩
  show Twin _ ((answer Γ H E _ ω₁ mv (s, ())).via (moveBy (shifted (Γ := Γ) H E π ω₁ ω₂))) (answer Γ H E _ ω₂ mv (mirror Γ H E g ω₂ s, z))
  cases mv with
  | pad x =>
    simp only [answer, show (mirror Γ H E g ω₂ s).disclosed = s.disclosed from rfl]
    split_ifs with hx
    · rw [via_map]
      refine (twin_pad _ _ hθ x).map fun y y' h _ => ⟨?_, hb⟩
      rw [h, shift_known G L hs x hx, add_zero]
    · exact idle
  | parts n gr =>
    rw [answer_parts, answer_parts, show (mirror Γ H E g ω₂ s).procs = s.procs from rfl]
    cases hx : s.procs[n]? with
    | none => exact idle
    | some x =>
      dsimp only
      cases hM : x.members with
      | none => exact idle
      | some M =>
        simp only [Option.elim]
        have K : Skel p Γ H E := skel G
        have hmem := (hs.basic G).acts_member ⟨hx, hM⟩
        have k1 := K.kind ω₁ s (x.task, M) x.party x.view
        have k2 := K.kind ω₂ (mirror Γ H E g ω₂ s) (x.task, M) x.party x.view
        by_cases hgo : x.halted = false ∧ (skeleton Γ H E (x.task, M) x.view).1.front.1 = 0
        swap
        · have : x.halted = true ∨ (skeleton Γ H E (x.task, M) x.view).1.front.1 ≠ 0 := by
            by_contra a; push Not at a; exact hgo ⟨by simpa using a.1, a.2⟩
          rw [step_parts_idle _ _ _ _ _ _ _ _ _ _ _ _ (k1 ▸ this), step_parts_idle _ _ _ _ _ _ _ _ _ _ _ _ (k2 ▸ this)]
          exact idle
        obtain ⟨hh, hk⟩ := hgo
        obtain ⟨D, h, W, hV⟩ := ne_nil_of_kind (sid := (x.task, M)) (V := x.view) (by rw [hk]; omega)
        have key := fun G' a b c v => gap_eq G L hs hmem hV hk (G' := G') a b c v
        have len : (node Γ H E ω₁ s (x.task, M) x.party x.view).1.front.2.1.length =
            (node Γ H E ω₂ (mirror Γ H E g ω₂ s) (x.task, M) x.party x.view).1.front.2.1.length := by
          rw [← K.length, ← K.length]
        have kk1 : (node Γ H E ω₁ s (x.task, M) x.party x.view).1.front.1 = 0 := by rw [← k1]; exact hk
        have kk2 : (node Γ H E ω₂ (mirror Γ H E g ω₂ s) (x.task, M) x.party x.view).1.front.1 = 0 := by rw [← k2]; exact hk
        rcases hn1 : node Γ H E ω₁ s (x.task, M) x.party x.view with ⟨c₁, l₁⟩
        rcases hn2 : node Γ H E ω₂ (mirror Γ H E g ω₂ s) (x.task, M) x.party x.view with ⟨c₂, l₂⟩
        rw [hn1] at kk1 len key; rw [hn2] at kk2 len key
        cases c₁ <;> simp [Engine.Plan.front] at kk1
        cases c₂ <;> simp [Engine.Plan.front] at kk2
        rename_i v₁ k₁ v₂ k₂
        rw [step_parts _ _ _ _ _ _ _ _ _ _ _ _ hh (by rw [hn1]) hV, step_parts _ _ _ _ _ _ _ _ _ _ _ _ hh (by rw [hn2]) hV]
        have len' : v₁.length = v₂.length := len
        simp only [len']
        split_ifs with hg
        swap
        · exact idle
        rw [via_map]
        refine Engine.Twin.map (P := Eq) ?_ fun y y' e _ => ⟨e, hb⟩
        simp only [partsOf, len']
        refine twin_mapM _ _ _ _ fun i hi => ?_
        replace hg := hg i (List.mem_range.1 hi)
        cases hgi : gr i with
        | none => exact .ret rfl
        | some G' =>
          dsimp only
          split_ifs with hj
          · refine twin_part _ _ hθ _ _ _ _ _ _ _ ?_
            exact key G' (hg G' hgi).1 (hg G' hgi).2 hj i
          · exact .ret rfl
  | _ => simp at hmv
end Gyre.Reshare
