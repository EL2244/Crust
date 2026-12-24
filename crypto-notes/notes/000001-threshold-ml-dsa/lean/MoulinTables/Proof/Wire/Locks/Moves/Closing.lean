import MoulinTables.Proof.Wire.Locks.Moves.Rel

/-! # What a complete view sets -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)

/-- The value that is set over the stream of the keeper apart. -/
def streamSet (σ : Setting R) (v : View p) (i : Fin 16) (pass : Bool) (s : Secrets R) (g : p.Party) (b : (p.Party → R.K) × Vec 5 Fq) (M : Notes R) :
    (p.Party → R.K) × Vec 5 Fq := let S := v.list.signers; let n := σ.kit v i
  (fun k => if k ∈ S then bodyOf (M.sent (.step v) g) i k - ((if pass then n.accept C' (s.2 i) k else (n.seeds C' (s.2 i) k).1) -
    bodyOf (∑ k ∈ S ∩ C, term C' σ {} 0 s k (.step v) S + ∑ k ∈ (S \ C).erase g, M.sent (.step v) k) i k) else b.1 k, b.2)
def lockSets (σ : Setting R) (v : View p) (i : Fin 16) (s : Secrets R) (z : Vec 5 Fq) (M : Notes R) (L : List p.Party)
    (t : (z : Hash R) → Option z.Val) : (z : Hash R) → Option z.Val :=
  L.foldl (fun set j => update set (.lock v i j ((σ.kit v i).accept C' (s.2 i) j))
    (some (M.points (.step v) j i - σ.response C' v { μ := fun _ => z } i j))) t
def unlocked (σ : Setting R) (v : View p) (i : Fin 16) (z : Option (Vec 5 Fq)) (s : Secrets R) (g : p.Party) (b : (p.Party → R.K) × Vec 5 Fq)
    (M : Notes R) : Notes R :=
  let t := update M.set (.body v i g (σ.chain C' v s i g)) (some (streamSet C C' σ v i z.isSome s g b M))
  z.elim { M with set := t } fun z => { M with passed := insert (v.list, i.val) M.passed, set := lockSets C' σ v i s z M (v.list.signers \ C').toList t }

variable {C C'} {S : Side R} {K : Cells R} {v : View p} {s : Secrets R} {g : p.Party} {J : Job R}
theorem op_secrets (h : Has K v s) : lawWith (host C') (secretsO (.step v)) (S, K) = .pure (s, S, K) := by
  erw [lawWith_call, host_secrets, secrets_pure h, PMF.pure_map]
theorem unlock_pure {σ : Setting R} {i : Fin 16} {z b} {M : Notes R} (h : Has K v s) (e : {g ∈ v.list.signers | Apart C' v.list.signers g} = {g})
    (hb : K (.spot (.body v i g)) = some b) : lawWith (host C') (unlockO C C' σ v i z M) (S, K) = .pure (unlocked C C' σ v i z s g b M, S, K) := by
  have o : lawWith (host C') (op (.own (.body v i g))) (S, K) = .pure (b, S, K) := by
    erw [lawWith_call, host_own, ro_some _ hb, PMF.pure_map]
  simp only [unlockO, e, toList_singleton, List.foldlM_cons, List.foldlM_nil, lawWith_seq, op_secrets h, PMF.pure_bind, bind_assoc, pure_bind]
  erw [o]
  simp only [PMF.pure_bind, lawWith_pure]
  cases z <;> rfl

/-- The notes `N` extend `M` by good values. -/
structure Extends (G : (z : Hash R) → z.Val → Prop) (M N : Notes R) : Prop where
  (who : N.who = M.who) (sent : N.sent = M.sent) (points : N.points = M.points)
  good : (∀ z y, M.set z = some y → G z y) → ∀ z y, N.set z = some y → G z y
  keeps : ∀ z, M.set z ≠ none → N.set z ≠ none
  passed : M.passed ⊆ N.passed
theorem Extends.refl (G) (M : Notes R) : Extends G M M := ⟨rfl, rfl, rfl, id, fun _ => id, subset_rfl⟩
theorem Extends.trans {G} {M N O : Notes R} (a : Extends G M N) (b : Extends G N O) : Extends G M O :=
  ⟨b.who.trans a.who, b.sent.trans a.sent, b.points.trans a.points, b.good ∘ a.good, fun z => b.keeps z ∘ a.keeps z, a.passed.trans b.passed⟩
theorem good_update {G : (z : Hash R) → z.Val → Prop} {t : (z : Hash R) → Option z.Val} {z y} (h : ∀ z y, t z = some y → G z y) (n : G z y) :
    ∀ z' y', update t z (some y) z' = some y' → G z' y' := fun z' y' e => by
  by_cases c : z' = z
  · subst c; rw [update_self] at e; cases e; exact n
  · rw [update_of_ne c] at e; exact h _ _ e
theorem keeps_update {t : (z : Hash R) → Option z.Val} {z y z'} (h : t z' ≠ none) : update t z (some y) z' ≠ none := by
  by_cases c : z' = z
  · subst c; simp
  · rwa [update_of_ne c]
theorem lockSets_facts {G : (z : Hash R) → z.Val → Prop} {σ i z M} (L : List p.Party) (t)
    (hl : ∀ j ∈ L, G (.lock v i j ((σ.kit v i).accept C' (s.2 i) j)) (M.points (.step v) j i - σ.response C' v { μ := fun _ => z } i j)) :
    ((∀ z y, t z = some y → G z y) → ∀ x y, lockSets C' σ v i s z M L t x = some y → G x y) ∧
    (∀ x, t x ≠ none → lockSets C' σ v i s z M L t x ≠ none) ∧
    ∀ j ∈ L, lockSets C' σ v i s z M L t (.lock v i j ((σ.kit v i).accept C' (s.2 i) j)) ≠ none := by
  induction L generalizing t with
  | nil => exact ⟨id, fun _ => id, nofun⟩
  | cons a L ih =>
    obtain ⟨x, y, w⟩ := ih (update t (.lock v i a ((σ.kit v i).accept C' (s.2 i) a))
      (some (M.points (.step v) a i - σ.response C' v { μ := fun _ => z } i a))) fun j hj => hl j (List.mem_cons_of_mem _ hj)
    exact ⟨fun h => x (good_update h (hl a List.mem_cons_self)), fun c n => y c (keeps_update n),
      List.forall_mem_cons.2 ⟨y _ (by simp), w⟩⟩
/-- The points that position `i` sets. -/
def SetAt (C' : Finset p.Party) (J : Job R) (v : View p) (s : Secrets R) (g : p.Party) (N : Notes R) (i : Fin 16) : Prop :=
  N.set (.body v i g (J.setting.chain C' v s i g)) ≠ none ∧ (J.Passes v i → (v.list, i.val) ∈ N.passed ∧
    ∀ j ∈ v.list.signers \ C', N.set (.lock v i j ((J.setting.kit v i).accept C' (s.2 i) j)) ≠ none)
theorem closing_pure {G : (z : Hash R) → z.Val → Prop} {M : Notes R} {b : Fin 16 → (p.Party → R.K) × Vec 5 Fq} (h : Has K v s)
    (e : {g ∈ v.list.signers | Apart C' v.list.signers g} = {g}) (full : v.list.signers \ C ⊆ M.who (.step v))
    (hb : ∀ i : Fin 16, Released v i → K (.spot (.body v i g)) = some (b i))
    (gb : ∀ i : Fin 16, Released v i → J.Live v i → G (.body v i g (J.setting.chain C' v s i g)) (streamSet C C' J.setting v i (J.answer v i).isSome s g (b i) M))
    (gl : ∀ i : Fin 16, Released v i → J.Live v i → J.Passes v i → ∀ j ∈ v.list.signers \ C',
      G (.lock v i j ((J.setting.kit v i).accept C' (s.2 i) j)) (M.points (.step v) j i - J.setting.response C' v
        { μ := fun _ => J.values.μ (position v i).attempt + scale (J.setting.chals.getD i 0) J.values.s₁ } i j)) :
    ∃ N, lawWith (host C') (closing C C' J M (.step v)) (S, K) = .pure (N, { S with opened := S.opened ∪ {c ∈ shows J v | c.In v} }, K) ∧
      Extends G M N ∧ ∀ i : Fin 16, Released v i → J.Live v i → SetAt C' J v s g N i := by
  have loop (L : List (Fin 16)) (N : Notes R) (x : Extends G M N) : ∃ O, lawWith (host C') (L.foldlM (asks C C' J v) N) (S, K) = .pure (O, S, K) ∧
      Extends G N O ∧ ∀ i ∈ L, Released v i.val → J.Live v i → SetAt C' J v s g O i := by
    induction L generalizing N with
    | nil => exact ⟨N, rfl, .refl .., nofun⟩
    | cons i L ih =>
      have one : ∃ O, lawWith (host C') (asks C C' J v N i) (S, K) = .pure (O, S, K) ∧ Extends G N O ∧
          (Released v i → J.Live v i → SetAt C' J v s g O i) := by
        unfold asks
        split_ifs with c
        swap; · exact ⟨N, rfl, .refl .., fun a b => absurd ⟨a, x.who ▸ full, b⟩ c⟩
        refine ⟨_, unlock_pure h e (hb i c.1), ?_⟩
        have gb := gb i c.1 c.2.2
        have eb (P : Bool) : streamSet C C' J.setting v i P s g (b i) M = streamSet C C' J.setting v i P s g (b i) N := by
          simp only [streamSet, x.sent]
        rw [eb] at gb
        by_cases ps : J.Passes v i
        · obtain ⟨a₁, a₂, a₃⟩ := lockSets_facts (G := G) (σ := J.setting) (M := N) (s := s) (v.list.signers \ C').toList
            (update N.set (.body v i g (J.setting.chain C' v s i g)) (some (streamSet C C' J.setting v i true s g (b i) N)))
            fun j hj => x.points ▸ gl i c.1 c.2.2 ps j (mem_toList.1 hj)
          rw [Job.answer, if_pos ps] at gb ⊢
          exact ⟨⟨rfl, rfl, rfl, fun h => a₁ (good_update h gb), fun z n => a₂ z (keeps_update n), Set.subset_insert _ _⟩,
            fun _ _ => ⟨a₂ _ (by simp), fun _ => ⟨Set.mem_insert _ _, fun j hj => a₃ j (mem_toList.2 hj)⟩⟩⟩
        · rw [Job.answer, if_neg ps] at gb ⊢
          exact ⟨⟨rfl, rfl, rfl, fun h => good_update h gb, fun z n => keeps_update n, subset_rfl⟩,
            fun _ _ => ⟨by simp [unlocked], fun c => absurd c ps⟩⟩
      obtain ⟨O, e₁, x₁, s₁⟩ := one
      obtain ⟨O', e₂, x₂, s₂⟩ := ih O (x.trans x₁)
      refine ⟨O', by rw [List.foldlM_cons, lawWith_seq, e₁, PMF.pure_bind, e₂], x₁.trans x₂, List.forall_mem_cons.2 ⟨fun a b => ?_, s₂⟩⟩
      exact ⟨x₂.keeps _ (s₁ a b).1, fun ps => ⟨x₂.passed ((s₁ a b).2 ps).1, fun j hj => x₂.keeps _ (((s₁ a b).2 ps).2 j hj)⟩⟩
  obtain ⟨N, e₁, x, s₁⟩ := loop (List.finRange 16) M (.refl ..)
  refine ⟨N, ?_, x, fun i => s₁ i (List.mem_finRange i)⟩
  simp only [closing, lawWith_seq, e₁, PMF.pure_bind, opening, x.who, if_pos full]
  erw [lawWith_call, host_open, PMF.pure_bind]; rfl
theorem closing_open {M : Notes R} (n : ¬ v.list.signers \ C ⊆ M.who (.step v)) (t : St R) :
    lawWith (host C') (closing C C' J M (.step v)) t = .pure (M, t) := by
  have loop (L : List (Fin 16)) : L.foldlM (asks C C' J v) M = pure M := by
    induction L with
    | nil => rfl
    | cons i L ih => rw [List.foldlM_cons, asks, if_neg fun c => n c.2.1, pure_bind, ih]
  simp only [closing, loop, pure_bind, opening, if_neg n, lawWith_pure]

end MoulinTables.Wire.Locks
