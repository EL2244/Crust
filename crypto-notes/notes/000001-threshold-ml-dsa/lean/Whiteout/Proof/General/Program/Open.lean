import Whiteout.Proof.General.Program.Defs
/-! # Programming the challenge hash: openings -/

section
open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General.Program
variable {τ : Ty} (P : Par τ)
section
variable {P} {b : Base τ} {a : Ans τ} {i : τ.Pa} {ct : τ.Ct} {wh : τ.Wh} {r : τ.Z}

lemma s2_fr (hb : BInv P b a) (hf : Fr b i (ct.2.2 i)) {p cm}
    (h : Fr (b.bind2 P i ct wh r) p cm) : Fr b p cm ∧ cm ≠ ct.2.2 i := by
  have h' : upd2 b.fr i (ct.2.2 i) none p cm ≠ none := h
  rw [upd2_apply] at h'
  by_cases hc : p = i ∧ cm = ct.2.2 i
  · rw [if_pos hc] at h'; exact absurd rfl h'
  rw [if_neg hc] at h'
  refine ⟨h', fun e => hc ⟨?_, e⟩⟩
  subst e; exact hb.fr_uniq _ _ _ h' hf
lemma can_fr (hc : b.can2 P i ct) : Fr b i (ct.2.2 i) := by unfold Fr; rw [hc.1]; simp
lemma can_card (hc : b.can2 P i ct) : P.d + 1 ≤ ct.2.1.card := P.allowed_ge _ _ hc.2.2.2.1

lemma s2_tc {key cm} (h : (b.bind2 P i ct wh r).tc key = some cm) :
    (key = (i, wh) ∧ cm = ct.2.2 i) ∨ b.tc key = some cm := by
  have h' : Function.update b.tc (i, wh) (some (ct.2.2 i)) key = some cm := h
  by_cases e : key = (i, wh)
  · subst e; simp at h'; exact Or.inl ⟨rfl, h'.symm⟩
  · rw [Function.update_of_ne e] at h'; exact Or.inr h'

lemma s2_seen {cm} (h : cm ∈ b.seen) : cm ∈ (b.bind2 P i ct wh r).seen :=
  Finset.mem_union_left _ h

lemma s2_seen' {m} (h : m ∈ ct.2.1) : ct.2.2 m ∈ (b.bind2 P i ct wh r).seen :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

lemma s2_opn (j ct') : (b.bind2 P i ct wh r).opn j ct' =
    if j = i ∧ ct' = ct then some r else b.opn j ct' := by
  show upd2 b.opn i ct (some r) j ct' = _
  rw [upd2_apply]
  by_cases h : j = i ∧ ct' = ct
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

lemma s2_opn_ne {ct'} (h : ct' ≠ ct) (j) : (b.bind2 P i ct wh r).opn j ct' = b.opn j ct' := by
  rw [s2_opn]; simp [h]

lemma s2_spent (hb : BInv P b a) (hf : Fr b i (ct.2.2 i)) {ct'} (h : Spent b ct') :
    Spent (b.bind2 P i ct wh r) ct' :=
  fun m hm => ⟨s2_seen (h m hm).1, fun p hp => (h m hm).2 p (s2_fr hb hf hp).1⟩

lemma s2_ans_none (hb : BInv P b a) (hf : Fr b i (ct.2.2 i)) (hS : i ∈ ct.2.1) (j) :
    a.ans ct j = none := by
  by_contra h
  exact (hb.ans_spent ct j (Option.isSome_iff_ne_none.2 h) i hS).2 i hf

lemma s2_binv (hb : BInv P b a) (hc : b.can2 P i ct) : BInv P (b.bind2 P i ct wh r) a := by
  have hf := can_fr hc
  have hT := can_card hc
  obtain ⟨-, hC, hS, -, -⟩ := hc
  refine ⟨fun p cm h => s2_seen (hb.fr_seen _ _ (s2_fr hb hf h).1), fun p cm h key hk => ?_,
    fun p q cm h1 h2 => hb.fr_uniq _ _ _ (s2_fr hb hf h1).1 (s2_fr hb hf h2).1,
    fun p cm h => hb.fr_hon _ _ (s2_fr hb hf h).1, fun key cm h => ?_, fun k1 k2 cm h1 h2 => ?_,
    fun ct' j h => s2_spent hb hf (hb.ans_spent ct' j h), fun j ct' h => ?_, fun j ct' h => ?_⟩
  · rcases s2_tc hk with ⟨-, e⟩ | h2
    · exact (s2_fr hb hf h).2 e
    · exact hb.fr_tc _ _ (s2_fr hb hf h).1 key h2
  · rcases s2_tc h with ⟨-, e⟩ | h2
    · rw [e]; exact s2_seen' hS
    · exact s2_seen (hb.tc_seen _ _ h2)
  · rcases s2_tc h1 with ⟨e1, e1'⟩ | g1 <;> rcases s2_tc h2 with ⟨e2, e2'⟩ | g2
    · rw [e1, e2]
    · exact absurd (e1' ▸ g2) (hb.fr_tc _ _ hf _)
    · exact absurd (e2' ▸ g1) (hb.fr_tc _ _ hf _)
    · exact hb.tc_inj _ _ _ g1 g2
  · rw [s2_opn] at h
    by_cases e : j = i ∧ ct' = ct
    · obtain ⟨rfl, rfl⟩ := e
      exact ⟨fun hh => (s2_fr hb hf hh).2 rfl, Finset.mem_sdiff.2 ⟨hS, hC⟩, hT,
        fun m hm => s2_seen' hm, s2_ans_none hb hf hS _⟩
    · rw [if_neg e] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := hb.opn j ct' h
      exact ⟨fun hh => h1 (s2_fr hb hf hh).1, h2, h3, fun m hm => s2_seen (h4 m hm), h5⟩
  · rw [s2_opn] at h
    show upd2 b.bnd i ct True j ct'
    rw [upd2_apply]
    by_cases e : j = i ∧ ct' = ct
    · rw [if_pos e]; trivial
    · rw [if_neg e] at h ⊢; exact hb.opn_bnd j ct' h

lemma s2_deadB (hb : BInv P b a) (hf : Fr b i (ct.2.2 i)) {ct' : τ.Ct}
    (h : ∃ j ∈ ct'.2.1, ct'.2.2 j ∈ b.seen ∧ ¬ Fr b j (ct'.2.2 j) ∧
      ∀ w, P.cls w = ct'.kc → b.tc (j, w) ≠ some (ct'.2.2 j)) :
    ∃ j ∈ ct'.2.1, ct'.2.2 j ∈ (b.bind2 P i ct wh r).seen ∧ ¬ Fr (b.bind2 P i ct wh r) j (ct'.2.2 j) ∧
      ∀ w, P.cls w = ct'.kc → (b.bind2 P i ct wh r).tc (j, w) ≠ some (ct'.2.2 j) := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  refine ⟨j, h1, s2_seen h2, fun hh => h3 (s2_fr hb hf hh).1, fun w hk hw => ?_⟩
  rcases s2_tc hw with ⟨e1, e2⟩ | g
  · obtain ⟨rfl, -⟩ := Prod.mk.inj e1
    exact h3 (e2 ▸ hf)
  · exact h4 w hk g

lemma s2_uniq (hf : Fr b i (ct.2.2 i)) {ct' : τ.Ct} (hs : Spent b ct') {ops : τ.Pa → τ.Wh}
    (h : ∀ j ∈ ct'.2.1, ∀ w, b.tc (j, w) = some (ct'.2.2 j) → w = ops j) :
    ∀ j ∈ ct'.2.1, ∀ w, (b.bind2 P i ct wh r).tc (j, w) = some (ct'.2.2 j) → w = ops j := by
  intro j hj w hw
  rcases s2_tc hw with ⟨-, e2⟩ | g
  · exact absurd (e2 ▸ hf) ((hs j hj).2 i)
  · exact h j hj w g

end
variable {P}

lemma s2_not_opened {s k g p} (h : Rel P s k g p) {i ct} (hc : g.b.can2 P i ct) : ¬ p.1.1.opened ct :=
  fun ho => ((h.opened ct ho).1 i hc.2.2.1).2 i (can_fr hc)

lemma s2_A3 (g : S3 τ) {i ct ct'} (hne : ct' ≠ ct) (wh r df th c j) :
    A3 P { g with b := g.b.bind2 P i ct wh r, df := df, th := th } ct' c j = A3 P g ct' c j := by
  unfold A3; simp only [s2_opn_ne hne]

lemma s2_rel_plain {s k g p} (h : Rel P s k g p) {i ct} (hc : g.b.can2 P i ct)
    (hl : ¬ g.b.liveLast P i ct) (wh r df) :
    Rel P s (k + 1) { g with b := g.b.bind2 P i ct wh r, df := df, th := g.th }
      (({ p.1.1 with b := p.1.1.b.bind2 P i ct wh r, df := df }, p.1.2), p.2) := by
  have hno := s2_not_opened h hc
  have hb := h.inv
  have hf := can_fr hc
  refine { h with view := ?_, tc := ?_, fr := ?_, seen := ?_, led := ?_, bnd := ?_, df := rfl, opnS := ?_, opnE := ?_, cnt := ?_, inv := s2_binv hb hc, dead := ?_, opened := ?_, gone := ?_, tot := ?_ }
  · simp [Base.bind2, Base.say, h.view]
  · simp [Base.bind2, h.tc]
  · simp [Base.bind2, h.fr]
  · simp [Base.bind2, h.seen]
  · simp [Base.bind2, h.led]
  · simp [Base.bind2, h.bnd]
  · intro j ct'; simp only [s2_opn]; split_ifs
    · rfl
    · exact h.opnS j ct'
  · intro j ct' ho; simp only [s2_opn]; split_ifs
    · rfl
    · exact h.opnE j ct' ho
  · have := h.cnt; show ndef g.th ≤ _; nlinarith
  · intro ct' ho hT
    show (∃ j ∈ P.HS ct', (g.b.bind2 P i ct wh r).opn j ct' = none ∧ g.a.ans ct' j = none) ∨ _
    by_cases e : ct' = ct
    · subst e
      by_cases hA : ∃ j ∈ P.HS ct', j ≠ i ∧ g.b.opn j ct' = none
      · obtain ⟨j, h1, h2, h3⟩ := hA
        exact Or.inl ⟨j, h1, by rw [s2_opn]; simp [h2, h3], s2_ans_none hb hf hc.2.2.1 j⟩
      · right
        have hopen : ∀ j ∈ P.HS ct', j ≠ i → (g.b.opn j ct').isSome := fun j h1 h2 =>
          Option.isSome_iff_ne_none.2 fun h3 => hA ⟨j, h1, h2, h3⟩
        have : ¬ ∀ j ∈ ct'.2.1, j ≠ i → ∃ w, P.cls w = ct'.kc ∧ g.b.tc (j, w) = some (ct'.2.2 j) :=
          fun h2 => hl ⟨hopen, h2⟩
        push Not at this
        obtain ⟨j, h1, h2, h3⟩ := this
        refine ⟨j, h1, s2_seen' h1, fun hh => ?_, fun w hk hw => ?_⟩
        · have h4 := (s2_fr hb hf hh).1
          exact (hb.opn j ct' (hopen j (Finset.mem_sdiff.2 ⟨h1, hb.fr_hon _ _ h4⟩) h2)).1 h4
        · rcases s2_tc hw with ⟨e1, -⟩ | g1
          · exact h2 (Prod.mk.inj e1).1
          · exact h3 w hk g1
    · rcases h.dead ct' ho hT with ⟨j, h1, h2, h3⟩ | hB
      · exact Or.inl ⟨j, h1, by rw [s2_opn_ne e]; exact h2, h3⟩
      · exact Or.inr (s2_deadB hb hf hB)
  · intro ct' ho
    obtain ⟨h1, ops, h2, h3, h4⟩ := h.opened ct' ho
    exact ⟨s2_spent hb hf h1, ops, s2_uniq hf h1 h2, h3, h4⟩
  · intro ct' ho hl'
    have e : ct' ≠ ct := fun e => hno (e ▸ ho)
    show (∃ j ∈ P.HS ct', (g.b.bind2 P i ct wh r).opn j ct' = none ∧ g.a.ans ct' j = none) ∨
      ∀ j ∈ P.HS ct', (g.b.bind2 P i ct wh r).opn j ct' = none
    simp only [s2_opn_ne e]; exact h.gone ct' ho hl'
  · intro ct' c hl' hr hd
    have e : ct' ≠ ct := fun e => hno (e ▸ h.live_opened ct' hl')
    simp only [s2_A3 g e]
    rw [h.tot ct' c hl' hr fun ⟨j, hj, b1, b2⟩ => hd ⟨j, hj, (s2_opn_ne e j).trans b1, b2⟩]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold A4; simp only [s2_opn_ne e]

end Whiteout.General.Program
end

section
open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General.Program
variable {τ : Ty} {P : Par τ}

lemma s2_rot (ct i R) : (P.γ ct i).v (P.pr ((P.γ ct i).z.symm R)) = P.pr R := by
  rw [← P.γ_pr]; simp

lemma chal_TT (y : Y4 τ) (ct J cts) : y.chal P TT ct J cts = J.map fun j => P.SIB (cts j) := by
  cases J <;> simp [Y4.chal]

lemma s2_Wat {s k g p} (h : Rel P s k g p) (i ct wh) : p.1.1.b.Wat P i ct wh = g.b.Wat P i ct wh := by
  unfold Base.Wat Base.opening; rw [h.tc]
lemma s2_t {s k g p} (h : Rel P s k g p) : p.1.1.b.view.1.1 = P.Abar s := by rw [← h.view, h.key]
lemma s2_pr_C (c : τ.Ch) (s) : P.pr (P.CzO (some c) *ᵥ s) = P.cV c (P.pr s) := P.pr_C c s

lemma s2_HS_sum {s k g p} (h : Rel P s k g p) {ct : τ.Ct} (hT : P.d + 1 ≤ ct.2.1.card) :
    ∑ j ∈ P.HS ct, P.lam ct.2.1 j • g.sh j =
      P.pr s + (P.pr (P.δ (P.Abar s)) - ∑ j ∈ ct.2.1 ∩ P.C, P.lam ct.2.1 j • g.sh j) := by
  have h1 := h.lagr _ hT
  rw [← Finset.sum_inter_add_sum_sdiff ct.2.1 P.C, map_add] at h1
  unfold Par.HS
  rw [← add_sub_assoc, ← h1]; abel

lemma s2_rel_open {s k g p} (h : Rel P s k g p) {i ct} (hc : g.b.can2 P i ct)
    (hl : g.b.liveLast P i ct) (R : τ.Z) (γ : τ.Pt → τ.CT) (pts : Fin τ.K2 → τ.Pt)
    (hpts : pts = P.pts (P.Abar s) ct (g.b.Wat P i ct (P.whOf g.df ct i (P.Abar R))))
    (hun : ∀ j, g.th (pts j) = none) (J : Option (Fin τ.K2))
    (hJ : J = p.1.1.pick P i ct (γ ∘ pts) (P.Abar R)) :
    Rel P s (k + 1)
      { g with b := g.b.bind2 P i ct (P.whOf g.df ct i (P.Abar R)) ((P.γ ct i).z.symm R),
               df := g.df, th := fillF g.th (Set.range pts) γ }
      ((p.1.1.afterOpen P i ct (J.map fun j => P.SIB ((γ ∘ pts) j)) (γ ∘ pts) (P.Abar R), p.1.2),
        Function.update p.2 ct (P.CzO (J.map fun j => P.SIB ((γ ∘ pts) j)) *ᵥ s + R)) := by
  have hno := s2_not_opened h hc
  have hb := h.inv
  have hf := can_fr hc
  have hS : i ∈ ct.2.1 := hc.2.2.1
  have hT : P.d + 1 ≤ ct.2.1.card := can_card hc
  have hi : i ∈ P.HS ct := Finset.mem_sdiff.2 ⟨hS, hc.2.1⟩
  set r := (P.γ ct i).z.symm R with hr0
  set wh := P.whOf g.df ct i (P.Abar R) with hwh
  have hy : p.1.1.afterOpen P i ct (J.map fun j => P.SIB ((γ ∘ pts) j)) (γ ∘ pts) (P.Abar R) =
      { p.1.1 with
        b := p.1.1.b.bind2 P i ct wh 0
        tp := fun x => if h : ∃ j, pts j = x then some ((γ ∘ pts) h.choose) else p.1.1.tp x
        opened := Function.update p.1.1.opened ct True
        live := Function.update p.1.1.live ct True
        cnt := Function.update p.1.1.cnt ct True
        rcd := Function.update p.1.1.rcd ct
          (J.map fun j => P.SIB ((γ ∘ pts) j), P.Abar R) } := by
    unfold Y4.afterOpen
    simp only [← h.df, s2_Wat h, s2_t h, ← hwh, ← hpts]
  rw [hy]
  have hup : ∀ {f : τ.Ct → Prop} {ct'}, ct' ≠ ct → (Function.update f ct True ct' ↔ f ct') :=
    fun e => by rw [Function.update_of_ne e]
  have hnone := s2_ans_none hb hf hS
  refine { h with view := ?_, tc := ?_, fr := ?_, seen := ?_, led := ?_, bnd := ?_, opnS := ?_, opnE := ?_, th := ?_, cnt := ?_, inv := s2_binv hb hc, dead := ?_, opened := ?_, live_opened := ?_, gone := ?_, tot := ?_ }
  · simp [Base.bind2, Base.say, h.view]
  · simp [Base.bind2, h.tc]
  · simp [Base.bind2, h.fr]
  · simp [Base.bind2, h.seen]
  · simp [Base.bind2, h.led]
  · simp [Base.bind2, h.bnd]
  · intro j ct'; simp only [s2_opn]; split_ifs
    · rfl
    · exact h.opnS j ct'
  · intro j ct' ho
    have e : ct' ≠ ct := fun e => ho (by subst e; simp)
    simp only [s2_opn_ne e]; exact h.opnE j ct' fun hh => ho ((hup e).2 hh)
  · show fillF g.th (Set.range pts) γ = merge _ p.1.2
    funext x; unfold fillF merge
    by_cases hx : ∃ j, pts j = x
    · have hx' : x ∈ Set.range pts := hx
      have h0 : g.th x = none := by obtain ⟨j, rfl⟩ := hx; exact hun j
      simp only [if_pos hx', dif_pos hx, h0, Option.getD_none, Function.comp, hx.choose_spec]
    · have hx' : x ∉ Set.range pts := hx
      simp only [if_neg hx', dif_neg hx]; rw [h.th]; rfl
  · have h1 := h.cnt; have h2 := ndef_fillF_range g.th pts γ
    show ndef (fillF g.th (Set.range pts) γ) ≤ _; nlinarith
  · intro ct' ho hT'
    have e : ct' ≠ ct := fun e => ho (by subst e; simp)
    show (∃ j ∈ P.HS ct', (g.b.bind2 P i ct wh r).opn j ct' = none ∧ g.a.ans ct' j = none) ∨ _
    rcases h.dead ct' (fun hh => ho ((hup e).2 hh)) hT' with ⟨j, h1, h2, h3⟩ | hB
    · exact Or.inl ⟨j, h1, by rw [s2_opn_ne e]; exact h2, h3⟩
    · exact Or.inr (s2_deadB hb hf hB)
  · intro ct' ho
    by_cases e : ct' = ct
    · subst e
      refine ⟨fun m hm => ⟨s2_seen' hm, fun q hq => ?_⟩, Function.update (g.b.opening ct') i wh,
        fun j hj w hw => ?_, fun j => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := s2_fr hb hf hq
        obtain ⟨w, -, hw⟩ := hl.2 m hm fun e => h2 (by rw [e])
        exact hb.fr_tc _ _ h1 _ hw
      · rcases s2_tc hw with ⟨e1, -⟩ | g1
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1; simp
        · have hji : j ≠ i := fun e => by subst e; exact hb.fr_tc _ _ hf _ g1
          rw [Function.update_of_ne hji]
          have := Classical.epsilon_spec (p := fun w => g.b.tc (j, w) = some (ct'.2.2 j)) ⟨w, g1⟩
          exact (Prod.mk.inj (hb.tc_inj _ _ _ g1 this)).2
      · have : P.pts (P.Abar s) ct' (P.W ct' (Function.update (g.b.opening ct') i wh)) j = pts j := by
          rw [hpts]; rfl
        rw [this]; show (fillF g.th (Set.range pts) γ (pts j)).isSome
        simp [fillF]
      · have e1 : P.pts (P.Abar s) ct' (P.W ct' (Function.update (g.b.opening ct') i wh)) = pts := by
          rw [hpts]; rfl
        have e2 : (fun j => Tab.get (fillF g.th (Set.range pts) γ) (pts j)) = γ ∘ pts := by
          funext j; simp [Tab.get, fillF, hun j]
        rw [e1]
        show P.chosen _ _ _ (fun j => Tab.get (fillF g.th (Set.range pts) γ) (pts j)) =
          (Function.update p.1.1.rcd ct' _ ct').1
        rw [e2, Function.update_self, hJ]
        unfold Par.chosen Y4.pick
        rw [← h.df, s2_Wat h, s2_t h]; rfl
    · obtain ⟨h1, ops, h2, h3, h4⟩ := h.opened ct' ((hup e).1 ho)
      refine ⟨s2_spent hb hf h1, ops, s2_uniq hf h1 h2, fun j => ?_, ?_⟩
      · show (fillF g.th _ γ _).isSome; rw [fillF_isSome (h3 j)]; exact h3 j
      · show _ = (Function.update p.1.1.rcd ct _ ct').1
        rw [Function.update_of_ne e, ← h4]; congr 1; funext j
        show Tab.get (fillF g.th _ γ) _ = _
        unfold Tab.get; rw [fillF_isSome (h3 j)]
  · intro ct' hl'
    by_cases e : ct' = ct
    · subst e; simp
    · exact (hup e).2 (h.live_opened ct' ((hup e).1 hl'))
  · intro ct' ho hl'
    have e : ct' ≠ ct := fun e => hl' (by subst e; simp)
    show (∃ j ∈ P.HS ct', (g.b.bind2 P i ct wh r).opn j ct' = none ∧ g.a.ans ct' j = none) ∨
      ∀ j ∈ P.HS ct', (g.b.bind2 P i ct wh r).opn j ct' = none
    simp only [s2_opn_ne e]; exact h.gone ct' ((hup e).1 ho) fun hh => hl' ((hup e).2 hh)
  · intro ct' c hl' hr hd
    by_cases e : ct' = ct
    · subst e
      have hr' : (J.map fun j => P.SIB ((γ ∘ pts) j)) = some c := by
        have : (Function.update p.1.1.rcd ct' (J.map fun j => P.SIB ((γ ∘ pts) j),
          P.Abar R) ct').1 = some c := hr
        rwa [Function.update_self] at this
      have key : ∀ j ∈ P.HS ct',
          A3 P { g with b := g.b.bind2 P i ct' wh r, df := g.df, th := fillF g.th (Set.range pts) γ } ct' c j =
          (match (p.1.1.b.bind2 P i ct' wh 0).opn j ct' with | some r => P.con' ct' j r | none => 0)
            + (if j = i then (P.γ ct' i).v (P.pr r) else 0) + P.cV c (P.lam ct'.2.1 j • g.sh j) := by
        intro j hj
        unfold A3
        simp only [hnone j, Option.isSome_none, Bool.false_eq_true, if_false, s2_opn]
        by_cases hji : j = i
        · subst hji; simp [Par.con, Par.con']; abel
        · obtain ⟨rj, hrj⟩ := Option.isSome_iff_exists.1 (hl.1 j hj hji)
          simp only [hji, false_and, if_false, ← h.opnE j ct' hno, hrj]
          simp only [Par.con, Par.con', add_zero]; exact add_right_comm _ _ _
      rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib, ← map_sum,
        s2_HS_sum h hT, Finset.sum_ite_eq' , if_pos hi]
      show _ = _ + P.pr (Function.update p.2 ct' _ ct') + _
      rw [Function.update_self, hr', map_add P.pr, s2_pr_C, hr0, s2_rot, map_add (P.cV c)]
      have : ∑ j ∈ P.HS ct', A4 P
          { p.1.1 with
            b := p.1.1.b.bind2 P i ct' wh 0
            tp := fun x => if h : ∃ j, pts j = x then some ((γ ∘ pts) h.choose) else p.1.1.tp x
            opened := Function.update p.1.1.opened ct' True
            live := Function.update p.1.1.live ct' True
            cnt := Function.update p.1.1.cnt ct' True
            rcd := Function.update p.1.1.rcd ct' (some c, P.Abar R) } ct' j =
          ∑ j ∈ P.HS ct', (match (p.1.1.b.bind2 P i ct' wh 0).opn j ct' with
            | some r => P.con' ct' j r | none => 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold A4
        simp only [← h.ans, hnone j, Option.isSome_none, Bool.false_eq_true, if_false]
        rfl
      rw [this]; abel
    · have hl2 := (hup e).1 hl'
      have hr2 : (p.1.1.rcd ct').1 = some c := by
        have : (Function.update p.1.1.rcd ct _ ct').1 = some c := hr
        rwa [Function.update_of_ne e] at this
      simp only [s2_A3 g e]
      rw [h.tot ct' c hl2 hr2 fun ⟨j, hj, b1, b2⟩ => hd ⟨j, hj, (s2_opn_ne e j).trans b1, b2⟩]
      show _ = _ + P.pr (Function.update p.2 ct _ ct') + _
      rw [Function.update_of_ne e]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold A4; simp only [s2_opn_ne e]

end Whiteout.General.Program
end

section
open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General.Program
variable {τ : Ty} (P : Par τ) (𝒜 : Adv τ)

lemma s2_union {Ω I : Type} (ω : PMF Ω) (S : Finset I) (E : I → Ω → Prop) (e : ℝ≥0∞)
    (h : ∀ x, Pr ω (E x) ≤ e) : Pr ω (fun w => ∃ x ∈ S, E x w) ≤ S.card * e := by
  have : {w | ∃ x ∈ S, E x w} = ⋃ x ∈ S, {w | E x w} := by ext w; simp
  unfold Pr; rw [this]
  refine (MeasureTheory.measure_biUnion_finset_le S _).trans ?_
  refine (Finset.sum_le_card_nsmul S _ e fun x _ => h x).trans ?_
  rw [nsmul_eq_mul]

lemma s2_Wat_split (b : Base τ) {i : τ.Pa} {ct : τ.Ct} (hS : i ∈ ct.2.1) (wh) :
    b.Wat P i ct wh = (∑ j ∈ ct.2.1.erase i, (P.γ ct j).g (P.Lift (b.opening ct j)))
      + (P.γ ct i).g (P.Lift wh) := by
  unfold Base.Wat Par.W
  rw [← Finset.sum_erase_add _ _ hS, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem step_s2 (p1 p2 : ℝ≥0∞) (hE : Entropy P p1 p2) :
    StepOK P 𝒜 p2 (fun q => ∃ i ct, q = .s2 i ct) := by
  rintro s k g p h ⟨i, ct, hq⟩
  have hq4 : 𝒜.next p.1.1.b.view = .s2 i ct := by rw [← h.view, hq]
  have haddr : p.1.1.addr 𝒜 = some (i, ct) := by unfold Y4.addr; rw [hq4]
  have hask : p.1.1.ask P 𝒜 = ∅ := by unfold Y4.ask; rw [hq4]
  have hcan : p.1.1.b.can2 P i ct ↔ g.b.can2 P i ct := by unfold Base.can2; rw [h.fr, h.led]
  have hlive : p.1.1.b.liveLast P i ct ↔ g.b.liveLast P i ct := by
    unfold Base.liveLast; simp only [h.opnS, h.tc]
  have hop : p.1.1.op P 𝒜 = if g.b.can2 P i ct ∧ g.b.liveLast P i ct then 1 else 0 := by
    unfold Y4.op; rw [hq4]; simp only [hcan, hlive]
  by_cases hc : g.b.can2 P i ct
  · by_cases hl : g.b.liveLast P i ct
    · have hop1 : p.1.1.op P 𝒜 = 1 := by rw [hop, if_pos ⟨hc, hl⟩]
      set pts : τ.Z → Fin τ.K2 → τ.Pt :=
        fun r => P.pts (P.Abar s) ct (g.b.Wat P i ct (P.whOf g.df ct i (P.Abar r))) with hpts
      have hinj : ∀ r, Function.Injective (pts r) := fun r a b e =>
        hE.inj _ _ _ (Prod.mk.inj e).2
      set F : (Fin τ.K2 → τ.CT) → τ.Z → X4 τ × (τ.Ct → τ.Z) := fun cts R =>
        ((p.1.1.afterOpen P i ct ((p.1.1.pick P i ct cts (P.Abar R)).map fun j => P.SIB (cts j)) cts
            (P.Abar R), p.1.2),
          Function.update p.2 ct (P.CzO ((p.1.1.pick P i ct cts (P.Abar R)).map
            fun j => P.SIB (cts j)) *ᵥ s + R)) with hF
      have hlast : g.b.lastB P i ct := fun j hj hne => h.inv.opn_bnd j ct (hl.1 j hj hne)
      have hhe : 1 ≤ P.he ct := by
        have h1 := can_card hc; have h2 := P.f_le; unfold Par.he; omega
      have e4 : step4 P 𝒜 TT s p = (P.Dm ct.kc (P.he ct)).bind fun r =>
          (unif (τ.Pt → τ.CT)).map fun γ => F (γ ∘ pts r) r := by
        have e0 : step4 P 𝒜 TT s p =
            (unif (Fin τ.K2 → τ.CT)).bind fun cts => (P.Dm ct.kc (P.he ct)).map (F cts) := by
          unfold step4; simp only [haddr, hop1, if_true, chal_TT]; rfl
        rw [e0]
        have e1 : ∀ cts, (P.Dm ct.kc (P.he ct)).map (F cts) =
            (P.Dm ct.kc (P.he ct)).bind fun r => PMF.pure (F cts r) := fun cts => rfl
        simp only [e1]
        rw [PMF.bind_comm]
        congr 1; funext r
        rw [← unif_comp_inj (pts r) (hinj r), PMF.bind_map]; rfl
      have e3 : step3 P 𝒜 g = (P.Dm ct.kc (P.he ct)).bind fun r => (unif (τ.Pt → τ.CT)).map fun γ =>
          ({ g with b := g.b.bind2 P i ct (P.whOf g.df ct i (P.Abar r)) ((P.γ ct i).z.symm r),
                    df := g.df, th := fillF g.th (Set.range (pts r)) γ } : S3 τ) := by
        unfold step3
        simp only [hq, hc, hl, if_true, h.key, fill_eq, PMF.map_comp, draw2, hlast, PMF.bind_map]; rfl
      rw [e3, e4]
      refine cpl_bind_bad _ _ _ (fun r => ∃ j, g.th (pts r j) ≠ none) (fun r hr => ?_) ?_
      · push Not at hr
        exact cpl_map0 _ _ _ fun γ => s2_rel_open h hc hl r γ (pts r) rfl hr _ rfl
      · refine (Pr_mono _ (E' := fun r => ∃ x ∈ Finset.univ.filter fun x => (g.th x).isSome,
          x.2 ∈ Set.range (P.List ct (P.Abar s)
            (g.b.Wat P i ct (P.whOf g.df ct i (P.Abar r))))) ?_).trans ?_
        · rintro r ⟨j, hj⟩
          exact ⟨pts r j, by simpa [Option.isSome_iff_ne_none] using hj, j, rfl⟩
        · refine (s2_union _ _ _ p2 fun x => ?_).trans ?_
          · simp only [s2_Wat_split P g.b hc.2.2.1]
            exact hE.w1 _ _ _ _ _ _ hhe
          · gcongr
            exact h.cnt
    · have hop0 : p.1.1.op P 𝒜 = 0 := by rw [hop, if_neg fun hh => hl hh.2]
      have e4 : step4 P 𝒜 TT s p = (draw2 P g.b g.df i ct).map fun x =>
          (({ p.1.1 with b := p.1.1.b.bind2 P i ct x.1 x.2.1, df := x.2.2 }, p.1.2), p.2) := by
        have hd : draw2 P p.1.1.b p.1.1.df i ct = draw2 P g.b g.df i ct := by
          unfold draw2 Base.lastB; rw [h.bnd, h.df]
        unfold step4
        simp only [haddr, hop0, plainX_empty P 𝒜 p.1 hask]
        unfold Y4.plain
        simp only [hq4, hcan.2 hc, if_true, PMF.map_comp, hd]
        simp; rfl
      have e3 : step3 P 𝒜 g = (draw2 P g.b g.df i ct).map fun x =>
          ({ g with b := g.b.bind2 P i ct x.1 x.2.1, df := x.2.2, th := g.th } : S3 τ) := by
        unfold step3; simp only [hq, hc, hl, if_true, if_false, PMF.pure_map]; rfl
      rw [e3, e4]
      exact cpl_map0 _ _ _ fun x => s2_rel_plain h hc hl _ _ _
  · have hop0 : p.1.1.op P 𝒜 = 0 := by rw [hop, if_neg fun hh => hc hh.1]
    have e4 : step4 P 𝒜 TT s p =
        PMF.pure (({ p.1.1 with b := p.1.1.b.say (.s2 i ct) .bot }, p.1.2), p.2) := by
      unfold step4
      simp only [haddr, hop0, plainX_empty P 𝒜 p.1 hask]
      unfold Y4.plain
      simp only [hq4, mt hcan.1 hc, if_false, PMF.pure_map]
      simp
    have e3 : step3 P 𝒜 g = PMF.pure { g with b := g.b.say (.s2 i ct) .bot } := by
      unfold step3; simp only [hq, hc, if_false]
    rw [e3, e4]
    exact cpl_pure (h.say0 P _ _)

end Whiteout.General.Program
end
