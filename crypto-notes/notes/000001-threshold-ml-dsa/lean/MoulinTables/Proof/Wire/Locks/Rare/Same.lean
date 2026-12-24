import MoulinTables.Proof.Wire.Locks.Rare.Core
import SeedEngine.Proof.SharingTools

/-! # What a message reads of the secrets -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ} {s s' : Secrets R} {σ : Setting R} {v : View p} {j : p.Party} {J : Job R} {M : Notes R}

theorem term_same (F : Fine (R := R) C C' ε) {i : p.Party} (hi : i ∈ C') (o y O) :
    term C' σ o y s i (.step v) O = term C' σ o y s' i (.step v) O := by
  have k (x y) : R.ptsK.fill 0 C' x y i = y i := Points.fill_mem F.rings.zero.1 x y hi
  have k' (a x y) : R.ptsK.fill (R.slotK a) C' x y i = y i := Points.fill_mem (F.rings.slots a).1 x y hi
  have l (x y) : R.ptsL.fill 0 C' x y i = y i := Points.fill_mem F.rings.zero.2.1 x y hi
  simp only [term, k, k', l]
theorem theirs_same (F : Fine (R := R) C C' ε) (O O' : Finset p.Party) :
    ∑ i ∈ O ∩ C, term C' σ {} 0 s i (.step v) O' = ∑ i ∈ O ∩ C, term C' σ {} 0 s' i (.step v) O' :=
  sum_congr rfl fun _ hi => term_same F (F.sub (mem_inter.1 hi).2) _ _ _
theorem chain_named (hj : j ∈ C') (i) : σ.chain C' v s i j = σ.chain C' v s' i j := by
  simp only [Setting.chain, Named.gateKey, Named.guardKey, Named.seeds, if_pos hj]
theorem locked_same (hj : j ∈ C') (o) : lockedO C' σ o s j (.step v) = lockedO C' σ o s' j (.step v) := by
  have e (i : Fin 16) : (σ.kit v i).accept C' (s.2 i) j = (σ.kit v i).accept C' (s'.2 i) j := by simp only [Named.accept, Named.seeds, if_pos hj]
  unfold lockedO; dsimp only; congr 1; funext i; rw [e i]
theorem streams_same : streamsO C' σ s j (.step v) = streamsO C' σ s' j (.step v) := by
  refine congrArg (_ <$> each 16 ·) (funext fun i => ?_)
  by_cases hj : j ∈ C'
  · rw [chain_named (s := s) (s' := s') hj]
  · simp only [if_neg hj]

variable (C') in
/-- The sum toward the key `ξ`, and toward the key `ξ'`. -/
def gateSum (σ : Setting R) (M : Notes R) (v : View p) (s : Secrets R) (l : p.Party) : R.K := (M.total C' σ s (.step v)).1 l
variable (C') in
def guardSum (σ : Setting R) (M : Notes R) (v : View p) (s : Secrets R) (g : p.Party) : R.L := (M.total C' σ s (.step v)).2.2.1 g
theorem fake_same (F : Fine (R := R) C C' ε)
    (h₁ : (v.list.signers \ C).erase j ⊆ M.who (.step v) → sent v = 0 ∧ 0 < done v → ∀ l ∈ v.list.signers, gateSum C' σ M v s l = gateSum C' σ M v s' l)
    (h₂ : (v.list.signers \ C).erase j ⊆ M.who (.step v) → sent v < done v → ∀ g ∈ keepers v.list.signers, guardSum C' σ M v s g = guardSum C' σ M v s' g) :
    fakeS C C' s σ M j (.step v) = fakeS C C' s' σ M j (.step v) := by
  have e (u : Terms R) : (Label.step v).gather j (fun O => (Label.step v).hide (if (O \ C).erase j ⊆ M.who (.step v) then
      M.total C' σ s (.step v) - ∑ i ∈ O ∩ C, term C' σ {} 0 s i (.step v) O - ∑ i ∈ (O \ C).erase j, M.sent (.step v) i else u) u) =
      (Label.step v).gather j (fun O => (Label.step v).hide (if (O \ C).erase j ⊆ M.who (.step v) then
      M.total C' σ s' (.step v) - ∑ i ∈ O ∩ C, term C' σ {} 0 s' i (.step v) O - ∑ i ∈ (O \ C).erase j, M.sent (.step v) i else u) u) := by
    by_cases c : (v.list.signers \ C).erase j ⊆ M.who (.step v)
    · simp only [Label.gather, Label.hide, if_pos c, theirs_same (s := s) (s' := s') F]
      refine Prod.ext (funext fun l => ?_) (Prod.ext rfl (Prod.ext (funext fun g => ?_) rfl))
      · dsimp only; split_ifs with a
        · exact congrArg (· - _ - _) (h₁ c ⟨a.1, a.2.1⟩ l a.2.2)
        · rfl
      · dsimp only; split_ifs with a
        · exact congrArg (· - _ - _) (h₂ c a.1 g a.2)
        · rfl
    · simp only [Label.gather, if_neg c]
  unfold fakeS
  refine congrArg _ (funext fun u => congrArg _ (funext fun w => ?_))
  simp only [e u, streams_same (s := s) (s' := s')]
  split_ifs with a b b
  all_goals first | rfl | rw [locked_same (s := s) (s' := s') a]
theorem unlock_same (F : Fine (R := R) C C' ε) {i : Fin 16} {z : Option (Vec 5 Fq)}
    (h₁ : ∀ g ∈ v.list.signers, σ.chain C' v s i g = σ.chain C' v s' i g)
    (h₂ : ∀ g ∈ v.list.signers, if z.isSome then (σ.kit v i).accept C' (s.2 i) g = (σ.kit v i).accept C' (s'.2 i) g
      else ((σ.kit v i).seeds C' (s.2 i) g).1 = ((σ.kit v i).seeds C' (s'.2 i) g).1) :
    unlockS C C' s σ v i z M = unlockS C C' s' σ v i z M := by
  have a (M : Notes R) (g) (hg : g ∈ v.list.signers) : setBody C C' s σ v i z M g = setBody C C' s' σ v i z M g := by
    have t : (fun k => if z.isSome then (σ.kit v i).accept C' (s.2 i) k else ((σ.kit v i).seeds C' (s.2 i) k).1) = fun k =>
        if k ∈ v.list.signers then (if z.isSome then (σ.kit v i).accept C' (s'.2 i) k else ((σ.kit v i).seeds C' (s'.2 i) k).1)
        else if z.isSome then (σ.kit v i).accept C' (s.2 i) k else ((σ.kit v i).seeds C' (s.2 i) k).1 := funext fun k => by
      by_cases c : k ∈ v.list.signers
      · have := h₂ k c
        rw [if_pos c]; split_ifs at this ⊢ <;> exact this
      · rw [if_neg c]
    unfold setBody
    dsimp only
    rw [h₁ g hg, theirs_same (s := s) (s' := s') F]
    refine congrArg _ (funext fun b => ?_)
    congr 5
    funext k
    by_cases c : k ∈ v.list.signers
    · rw [if_pos c, if_pos c, congrFun t k, if_pos c]
    · rw [if_neg c, if_neg c]
  have b (l : List p.Party) (hl : ∀ g ∈ l, g ∈ v.list.signers) (M : Notes R) :
      l.foldlM (setBody C C' s σ v i z) M = l.foldlM (setBody C C' s' σ v i z) M := by
    induction l generalizing M with
    | nil => rfl
    | cons g l ih => simp only [List.foldlM_cons, a M g (hl g (by simp)), ih fun g hg => hl g (by simp [hg])]
  have c (M : Notes R) : setLocks C' s σ v i z M = setLocks C' s' σ v i z M := by
    cases z with
    | none => rfl
    | some z =>
      unfold setLocks
      dsimp only [Option.elim]
      congr 1
      refine List.foldl_ext _ _ _ fun set j hj => ?_
      have := h₂ j (mem_sdiff.1 (mem_toList.1 hj)).1
      rw [if_pos (Option.isSome_some ..)] at this; rw [this]
  simp only [unlockS, c, b _ fun g hg => (mem_filter.1 (mem_toList.1 hg)).1]
theorem bind_leaves {Q α β : Type} {A : Q → Type} {P : α → Prop} {q : Prog Q A α} {f f' : α → Prog Q A β} (h : Leaves P q)
    (e : ∀ a, P a → f a = f' a) : q >>= f = q >>= f' := by
  induction q with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
theorem notes_who (l : Label p) : (J.notes C M l).who = M.who := by cases l <;> rfl
theorem core_same (F : Fine (R := R) C C' ε) (c : Prop) (hc : c ↔ (v.list.signers \ C).erase j ⊆ M.who (.step v))
    (h₁ : c → sent v = 0 ∧ 0 < done v → ∀ l ∈ v.list.signers,
      gateSum C' J.setting (J.notes C M (.step v)) v s l = gateSum C' J.setting (J.notes C M (.step v)) v s' l)
    (h₂ : c → sent v < done v → ∀ g ∈ keepers v.list.signers,
      guardSum C' J.setting (J.notes C M (.step v)) v s g = guardSum C' J.setting (J.notes C M (.step v)) v s' g)
    (h₃ : c → ∀ i : Fin 16, Released v i → J.Live v i → ∀ g ∈ v.list.signers, J.setting.chain C' v s i g = J.setting.chain C' v s' i g ∧
      if J.Passes v i then (J.setting.kit v i).accept C' (s.2 i) g = (J.setting.kit v i).accept C' (s'.2 i) g
      else ((J.setting.kit v i).seeds C' (s.2 i) g).1 = ((J.setting.kit v i).seeds C' (s'.2 i) g).1) :
    core C C' s j v J M = core C C' s' j v J M := by
  unfold core
  rw [fake_same (s := s) (s' := s') F (fun x => h₁ (hc.2 x)) fun x => h₂ (hc.2 x)]
  refine bind_leaves (who_fake s' _ _ j _) fun r hr => congrArg (· >>= _) ?_
  generalize r.2 = N at hr
  induction List.finRange 16 generalizing N with
  | nil => rfl
  | cons i l ih =>
    have e : askS C C' s J v N i = askS C C' s' J v N i := by
      unfold askS; split_ifs with a
      · have x : c := hc.2 (subset_insert_iff.1 (by simpa only [hr, update_self, notes_who] using a.2.1))
        refine unlock_same F (fun g hg => (h₃ x i a.1 a.2.2 g hg).1) fun g hg => ?_
        have := (h₃ x i a.1 a.2.2 g hg).2
        unfold Job.answer
        split_ifs at this ⊢ with y z z <;> first | exact this | simp_all
      · rfl
    rw [List.foldlM_cons, List.foldlM_cons, e]
    exact bind_leaves (who_ask s' J v _ N i hr) ih

end MoulinTables.Wire.Locks
