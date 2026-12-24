import MoulinCores.Proof.Wire.FirstBoard.Locks.Draws

/-! # Equal until a call of the hash holds the keys of the signer apart -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Locks
open Common Common.KeyOnly MoulinCores.Wire.Locks MoulinCores.Wire.Guess Finset Function Classical
open scoped ENNReal
attribute [-instance] instDecidableEqSum
variable {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party}
variable {jobs : Lab R → Option (Job R)} {M M' : Notes R} {S T : Tab (V R)} {L : Log R} {y : Lab R} {J : Job R} {j : p.Party}

variable (C jobs L) in
/-- Equal messages and related notes, or a hit. -/
def Good (s t : (Reply' R × Notes R) × Tab (V R)) : Prop := Hit (ν R) (guess C) L t.2 ∨ s.1.1 = t.1.1 ∧ Core C jobs s.1.2 t.1.2 s.2 t.2 L
theorem tail_other {N N' : Notes R} (h : jobs y = some J) (hj : j ∈ crowd C J) (ne : j ≠ apart C J.crew j) {ξ ξ' : p.Party → Twin R}
    (e : ξ j = ξ' j) {m : Reply' R} {f : Notes R → Notes R} (r : Core C jobs (noted N j (ans y) m) (f (noted N' j (ans y) m)) S T L) :
    Coupled (Good C jobs L) 1 0 (lawWith (ro (ν R)) (covers N j y.1 y.2.1 y.2.2 J ξ m) S)
      (lawWith (ro (ν R)) (sends C N' j y.1 y.2.1 y.2.2 J ξ' (m, f)) T) := by
  simp only [covers, sends, if_neg ne, e, bind_pure_comp, lawWith_map]
  exact Coupled.map ((cover_other r h (fun l => ne ((lone_iff hj).1 l)) _ _ m).mono (fun _ _ c => .inr c) le_rfl le_rfl)
theorem sends_lone (c : j = apart C J.crew j) (a v e ξ x) :
    lawWith (ro (ν R)) (sends C M j a v e J ξ x) T = .pure ((x.1, x.2 (noted M j (.answer a v e) x.1)), T) := by
  simp only [sends, if_pos c, pure_bind, lawWith_pure]

/-- The draws at an early Answer of the signer apart. -/
def mix (S : Finset p.Party) : Hid R × Hid R ≃ Hid R × Hid R where
  toFun x := ((fun i => if i ∈ S then x.1.1 i + x.2.1 i else x.1.1 i, x.1.2 + x.2.2), fun i => if i ∈ S then x.1.1 i else x.2.1 i, x.1.2)
  invFun x := ((fun i => if i ∈ S then x.2.1 i else x.1.1 i, x.2.2), fun i => if i ∈ S then x.1.1 i - x.2.1 i else x.2.1 i, x.1.2 - x.2.2)
  left_inv x := by
    refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) (Prod.ext (funext fun i => ?_) (by simp)) <;> by_cases i ∈ S <;> simp [*]
  right_inv x := by
    refine Prod.ext (Prod.ext (funext fun i => ?_) (by simp)) (Prod.ext (funext fun i => ?_) rfl) <;> by_cases i ∈ S <;> simp [*]
/-- The draws at its last Answer. -/
def turn (c : Prop) (S : Finset p.Party) (h : Hid R) : (p.Party → R.Λ .pass) × Hid R ≃ Hid R × (p.Party → R.Λ .pass) where
  toFun x := ((fun i => if i ∈ S then (if c then h.1 i else x.1 i) + x.2.1 i else x.1 i, h.2 + x.2.2),
    fun i => if c ∧ i ∈ S then x.1 i else x.2.1 i)
  invFun x := (fun i => if i ∈ S then (if c then x.2 i else x.1.1 i - x.2 i) else x.1.1 i,
    fun i => if c ∧ i ∈ S then x.1.1 i - h.1 i else x.2 i, x.1.2 - h.2)
  left_inv x := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (by simp)) <;> by_cases c <;> by_cases i ∈ S <;> simp [*]
  right_inv x := by
    refine Prod.ext (Prod.ext (funext fun i => ?_) (by simp)) (funext fun i => ?_) <;> by_cases c <;> by_cases i ∈ S <;> simp [*]

theorem rest_other (r : Core C jobs M M' S T L) (h : jobs y = some J) {i} (hi : Lone C J i) {X : Finset p.Party} (hX : i ∈ X) (O) :
    rest panel C C' M J (ans y) O X = rest panel C C' M' J (ans y) O X :=
  congrArg _ (sum_congr rfl fun l hl => r.other y l fun J' e k => by
    rw [h] at e; cases e; obtain rfl := k.unique hi; exact (mem_sdiff.1 hl).2 hX)
theorem rest_split (N : Notes R) {i : p.Party} (hi : i ∈ crowd C J) (ne : j ≠ i) (l : Label R) :
    rest panel C C' N J l (p.signers J.crew) {j} = rest panel C C' N J l (p.signers J.crew) {j, i} + N.sent l i := by
  have m : i ∈ (p.signers J.crew \ C) \ {j} := mem_sdiff.2 ⟨hi, by simpa using ne.symm⟩
  have s : ((p.signers J.crew \ C) \ {j}).erase i = (p.signers J.crew \ C) \ {j, i} := by ext; simp; tauto
  simp only [rest]
  rw [← add_sum_erase _ _ m, s, add_comm (N.sent l i), add_assoc]
theorem rest_self (N : Notes R) (l : Label R) (m O) : rest panel C C' (noted N j l m) J l O {j} = rest panel C C' N J l O {j} := by
  simp only [rest, sent_noted]
  exact congrArg _ (sum_congr rfl fun i hi => update_of_ne (by rintro rfl; simp at hi) ..)
theorem bare_fst (x : Products R) (ξ : p.Party → Twin R) (i k l) (k' k'' : R.Λ .pass) :
    (bare C x (update ξ i (k, k')) l).1 = (bare C x (update ξ i (k, k'')) l).1 := by
  simp only [bare, update_apply]; split_ifs <;> rfl
theorem bare_snd (x : Products R) (ξ : p.Party → Twin R) (i k l) (k' k'' : R.Λ .mask) :
    (bare C x (update ξ i (k', k)) l).2 = (bare C x (update ξ i (k'', k)) l).2 := by
  simp only [bare, update_apply]; split_ifs <;> rfl
theorem first_eq {a v e} {x} (op : Opens panel C C' M J x a v e = Opens panel C C' M' J x a v e)
    (rs : (rest panel C C' M J (.answer a v e) (p.signers J.crew) {j}).1 = (rest panel C C' M' J (.answer a v e) (p.signers J.crew) {j}).1)
    (ξ k₁ k₂ k₂' c u u' h) (e₁ : u.1 = u'.1) : (final panel C C' M j a v e J (update ξ (apart C J.crew j) (k₁, k₂)) (x, c) u).1 =
      (pack J (firsts panel C C' M' j a v e J ξ (x, if Opens panel C C' M' J x a v e then k₁ else 0, c, k₂') u') h).1 := by
  funext l
  by_cases o : Opens panel C C' M' J x a v e
  · simp only [final, pack, firsts, aims, op, if_pos o, rs, bare_fst x ξ _ k₁ l k₂ k₂']
  · simp only [final, pack, firsts, op, if_neg o, e₁]

theorem after_keys (r : Core C jobs M M' S T L) (h : jobs y = some J) (hj : j ∈ crowd C J) (hw : j ∉ M'.who (ans y)) {ξ₀ ξ}
    (h₀ : S (keysZ y) = some ξ₀) (h₁ : T (keysZ y) = some ξ) : Coupled (Good C jobs L) 1 0
      (lawWith (ro (ν R)) (source₁ panel C C' M j y.1 y.2.1 y.2.2 J ξ₀) S) (lawWith (ro (ν R)) (target₁ panel C C' M' j y.1 y.2.1 y.2.2 J ξ) T) := by
  obtain ⟨i, ξ', ⟨k₁, k₂⟩, hi, a₂, a₃, a₄, a₅, a₆, a₇⟩ := r.begun y J h
  obtain rfl : ξ' = ξ := Option.some.inj (a₂.symm.trans h₁)
  obtain rfl : update ξ' i (k₁, k₂) = ξ₀ := Option.some.inj (a₅.symm.trans h₀)
  obtain rfl := (lone_iff hj).1 hi
  have dn : Done C M J j (.answer y.1 y.2.1 y.2.2) ↔ Done C M' J j (.answer y.1 y.2.1 y.2.2) := by simp only [Done, r.who]
  have op (x) : Opens panel C C' M J x y.1 y.2.1 y.2.2 = Opens panel C C' M' J x y.1 y.2.1 y.2.2 := by simp only [Opens, opening_congr r]
  by_cases ne : j = apart C J.crew j
  · -- the signer apart sends
    have ap : apart C J.crew j = j := ne.symm
    have lj : Lone C J j := ⟨hj, ap⟩
    rcases fresh_or_hit r h lj hw (k := (k₁, k₂)) a₃ a₄ with b | ⟨f₁, f₂⟩
    · exact Coupled.of_forall _ fun t ht _ => .inl (hit_stays b _ t ht)
    have mine : update ξ' (apart C J.crew j) (k₁, k₂) j = (k₁, k₂) := by rw [ap, update_self]
    simp only [source₁, target₁, dn]
    by_cases c : Done C M' J j (.answer y.1 y.2.1 y.2.2)
    · rw [if_pos c, if_pos c]
      simp only [last, not_not.2 ne, and_false, if_false, pure_bind]
      rw [lawWith_seq, lawWith_seq]
      refine coupled_seq (reads_until r (k := (k₁, k₂)) a₃ a₄) ?_
      rintro ⟨⟨x, c₂⟩, S₁⟩ ⟨_, T₁⟩ ⟨rfl, b₁, b₂⟩
      dsimp only at b₁ b₂ ⊢
      replace r := r.plainly b₁ b₂
      simp only [lawWith_sample_seq, sends_lone ne]
      simp only [covers_fresh (S := S₁) (y := y) mine ((b₂ _ id).1.trans f₁) ((b₂ _ id).1.trans f₂)]
      rw [unif_split, unif_split]
      refine coupled_binds _ fun u₁ _ => ?_
      rw [unif_split, PMF.bind_comm]
      refine coupled_left _ fun u₃ _ => coupled_pairs (turn c₂ (p.signers J.crew) (whole C j y.2.1 J (update ξ' (apart C J.crew j) (k₁, k₂))
        (x, k₁, c₂, k₂) (rest panel C C' M' J (ans y) (p.signers J.crew) {j}))) fun u₂ w => Coupled.pure (.inr ?_)
      have rs := rest_other (panel := panel) (C' := C') r h lj (mem_singleton_self j) (p.signers J.crew)
      have t₁ := (b₂ (oneZ y) id).2.trans a₃
      have t₂ := (b₂ (twoZ y) id).2.trans a₄
      have closed : ¬ ¬ crowd C J ⊆ insert j (M'.who (ans y)) := not_not.2 (subset_insert_iff.2 c)
      have nl (m out) := r.note_lone h lj hw (k := (k₁, k₂)) t₁ t₂ m out w.1 w.2 (fun _ _ => rfl) fun k => absurd k closed
      have here (m) : j ∈ (noted M' j (ans y) m).who (ans y) := by rw [who_ans, if_pos rfl]; exact mem_insert_self _ _
      refine ⟨Prod.ext (first_eq (op x) (congrArg _ rs) _ _ _ _ _ _ _ _ rfl) (Prod.ext (funext fun l => ?_) ?_), ?_⟩
      · by_cases d : c₂ <;> by_cases s : l ∈ p.signers J.crew <;> simp [final, late, pack, turn, whole, aims, d, s, rs]
      · simp [final, late, pack, turn, whole, rs]
      · simp only [late, ap]
        by_cases o : Opens panel C C' M' J x y.1 y.2.1 y.2.2
        swap
        · simp only [if_neg o]; exact nl _ _
        simp only [if_pos o]
        refine (nl _ _).setting h lj (here _) t₁ ?_ fun z hz => ?_
        · rw [update_of_ne (by rintro ⟨⟩), update_self, rest_self, sent_noted, update_self]
          refine congrArg some (funext fun l => ?_)
          by_cases d : c₂ <;> by_cases s : l ∈ p.signers J.crew <;> simp [pack, turn, whole, aims, ap, d, s]
        · by_cases d : c₂
          · simp only [if_pos d] at hz
            cases hz
            refine ⟨t₂, ?_⟩
            rw [update_self, rest_self, sent_noted, update_self]
            simp [pack, turn, whole]
          · simp only [if_neg d] at hz; cases hz
    · rw [if_neg c, if_neg c]
      simp only [if_pos ne, lawWith_sample_seq, lawWith_seq _ (cell _), sends_lone ne]
      simp only [covers_fresh (S := S) (y := y) mine f₁ f₂]
      have rd : lawWith (ro (ν R)) (cell (.inner y.1 y.2.1 y.2.2)) T = (unif (Hid R)).map fun ι => (ι, update T (innZ y) (some ι)) :=
        read_fresh (a₆ (ap.symm ▸ hw))
      simp only [rd, PMF.bind_map, comp_def]
      rw [unif_split, unif_split]
      refine coupled_binds _ fun u₁ _ => coupled_pairs (mix (p.signers J.crew)) fun u w => Coupled.pure (.inr ⟨?_, ?_⟩)
      · refine Prod.ext rfl (Prod.ext (funext fun l => ?_) rfl)
        by_cases s : l ∈ p.signers J.crew <;> simp [pack, mix, s]
      · refine r.note_lone h lj hw (k := (k₁, k₂)) a₃ a₄ _ _ w.1 w.2 (fun z n => update_of_ne n ..) fun _ =>
          ⟨(mix (p.signers J.crew) (u, w)).2, by simp only [update_self], ?_, ?_, ?_⟩
        · refine Prod.ext rfl (Prod.ext (funext fun l => ?_) rfl)
          by_cases s : l ∈ p.signers J.crew <;> simp [pack, mix, s]
        · rw [update_of_ne (by rintro ⟨⟩), update_self]
          refine congrArg some (funext fun l => ?_)
          by_cases s : l ∈ p.signers J.crew <;> simp [pack, mix, s]
        · rw [update_self]; simp [pack, mix]
  · -- another signer sends
    have nl : ¬ Lone C J j := fun l => ne ((lone_iff hj).1 l)
    have mine : update ξ' (apart C J.crew j) (k₁, k₂) j = ξ' j := update_of_ne ne ..
    simp only [source₁, target₁, dn]
    by_cases c : Done C M' J j (.answer y.1 y.2.1 y.2.2)
    swap
    · rw [if_neg c, if_neg c]
      simp only [if_neg ne, lawWith_sample_seq]
      exact coupled_binds _ fun u _ => tail_other h hj ne mine (r.note_other h nl _)
    have sent : apart C J.crew j ∈ M'.who (ans y) := c (mem_erase.2 ⟨Ne.symm ne, hi.1⟩)
    obtain ⟨ι, i₁, i₂, i₃, i₄⟩ := a₇ sent fun k => hw (k hj)
    rw [if_pos c, if_pos c]
    simp only [last, ne, ne_eq, not_false_eq_true, and_true, if_true]
    rw [lawWith_seq, lawWith_seq]
    refine coupled_seq (reads_until r (k := (k₁, k₂)) a₃ a₄) ?_
    rintro ⟨⟨x, c₂⟩, S₁⟩ ⟨_, T₁⟩ ⟨rfl, b₁, b₂⟩
    dsimp only at b₁ b₂ ⊢
    replace r := r.plainly b₁ b₂
    simp only [lawWith_sample_seq, bind_map_left, lawWith_seq _ (cell _)]
    refine coupled_binds _ fun u _ => coupled_right _ fun w _ => ?_
    erw [read_drawn ((b₂ (innZ y) id).2.trans i₁), PMF.pure_bind]
    have rs : rest panel C C' M J (ans y) (p.signers J.crew) {j} = rest panel C C' M' J (ans y) (p.signers J.crew) {j, apart C J.crew j} +
        M.sent (ans y) (apart C J.crew j) := by rw [rest_split M hi.1 ne, rest_other r h hi (by simp)]
    have e : final panel C C' M j y.1 y.2.1 y.2.2 J (update ξ' (apart C J.crew j) (k₁, k₂)) (x, c₂) u = (early panel C C' M' j y.1 y.2.1 y.2.2 J ξ'
        (x, if Opens panel C C' M' J x y.1 y.2.1 y.2.2 then k₁ else 0, c₂, if c₂ then k₂ else 0) u ι).1 := by
      refine Prod.ext (first_eq (op x) (by rw [rs, rest_split M' hi.1 ne, i₂]; rfl) _ _ _ _ _ _ _ _ rfl) (Prod.ext (funext fun l => ?_) ?_)
      · by_cases d : c₂ <;> by_cases s : l ∈ p.signers J.crew <;> simp [final, early, pack, whole, aims, sub_sub, d, s, rs, i₂]
        exact bare_snd ..
      · simp [final, early, pack, whole, rs, i₂, sub_sub]
    rw [e]
    refine tail_other h hj ne mine ?_
    have no (m) := r.note_other h nl m
    have s₀ (m) : (noted M' j (ans y) m).sent (ans y) (apart C J.crew j) = M'.sent (ans y) (apart C J.crew j) := by
      rw [sent_ans, if_neg fun k => ne k.2.symm]
    simp only [early]
    by_cases o : Opens panel C C' M' J x y.1 y.2.1 y.2.2
    swap
    · simp only [if_neg o]; exact no _
    simp only [if_pos o]
    refine (no _).setting h hi (who_grows _ _ _ _ _ sent) ((b₂ (oneZ y) id).2.trans a₃) ?_ fun z hz => ?_
    · rw [s₀]; exact (b₂ _ id).1.trans i₃
    · by_cases d : c₂
      · simp only [if_pos d] at hz
        cases hz
        rw [s₀]; exact ⟨(b₂ (twoZ y) id).2.trans a₄, (b₂ _ id).1.trans i₄⟩
      · simp only [if_neg d] at hz; cases hz

end MoulinCores.Wire.First.Mid.Locks
