import Seed.Proof.PhaseKemPlant
import Seed.Proof.Keys.Law
/-! # In the second world of IND-CCA the flag is a guess, and the bound for one link -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct α : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  (kem : Kem Sd Cn EK DK Ct K) (c : Link F f)
/-- The shared key at a place. -/
def Op.key (W : World w Sd Cn) (u : KCall w.toCore) : Op w → Option K
  | .enc ek r i t j => some (W.enc ek (r, i, W.at' r.1 i t, j)).2 | .dec n j t d => some (W.dec u (n, j, W.at' n j t) d)
  | .val κ => some κ | _ => none
/-- The place holds the challenge's key. -/
def Own (ω : Both w Sd Cn) (u : KCall w.toCore) : Op w → Prop
  | .enc ek r i t j => Lk c ω.2.1.1 (r, i, t.getD (ω.2.1.1 r.1 i), j) ∧ ek = (kem.keygen ω.1.1).1
  | .dec n j t d => To c ω.2.1.1 (n, j, t.getD (ω.2.1.1 n j)) ∧
      (d = (kem.encaps (kem.keygen ω.1.1).1 ω.1.2.1).1 ∨ d ∉ u.ciphertexts)
  | _ => False
def keysAt (ω : Both w Sd Cn) (σ : Scene F w.τ) (u : KCall w.toCore) : Finset K :=
  {κ | ∃ o, Reads (QW kem c false ω) σ u o ∧ ¬ Own kem c ω u o ∧ o.key (QW kem c false ω) u = some κ}
def setKey (ω : Both w Sd Cn) (g : K) : Both w Sd Cn := ((ω.1.1, ω.1.2.1, g), ω.2.1, ω.2.2.1,
  fun r b i j κ => ω.2.2.2.1 r b i j (Equiv.swap ω.1.2.2 g κ), ω.2.2.2.2)
def roundCall : KCall w.toCore → Bool := (· matches .act (.round ..))

variable {kem c} {W W' : World w Sd Cn} {σ σ' : Scene F w.τ} {u : KCall w.toCore} {xs ys : List (KCall w.toCore)} {N : ℕ}
  {ω : Both w Sd Cn} {g : K} {o : Op w}
theorem kept_out {O : Ct → K} {y t} (h : t ∉ u.ciphertexts) : kept O y u t = y.2 := by
  unfold kept
  rw [List.find?_eq_none.2]
  · rfl
  · intro a ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
    simpa using fun e : s = t => h (e ▸ (List.mem_filter.1 hs).1)
theorem ct_setKey (ek a) : ((QW kem c false (setKey ω g)).enc ek a).1 = ((QW kem c false ω).enc ek a).1 := by
  change (if _ then _ else _ : Ct × K).1 = (if _ then _ else _ : Ct × K).1
  rw [apply_ite Prod.fst, apply_ite Prod.fst]
  rfl
theorem key_own (h : Own kem c ω u o) : o.key (QW kem c false ω) u = some ω.1.2.2 := by
  cases o <;> try exact h.elim
  · exact congrArg (fun y : Ct × K => some y.2) (if_pos ⟨h.1.1, h.1.2, h.2⟩)
  · refine congrArg some ((if_pos h.1).trans ?_)
    split_ifs with a
    · rfl
    · exact kept_out (h.2.resolve_left a)
theorem key_other (h : ¬ Own kem c ω u o) : o.key (QW kem c false (setKey ω g)) u = o.key (QW kem c false ω) u := by
  cases o <;> try rfl
  · exact congrArg (fun y : Ct × K => some y.2) ((if_neg fun a => h ⟨⟨a.1, a.2.1⟩, a.2.2⟩).trans
      (if_neg fun a => h ⟨⟨a.1, a.2.1⟩, a.2.2⟩).symm)
  · refine congrArg some (ite_congr rfl (fun a => ?_) fun _ => rfl)
    have := not_or.1 fun b => h ⟨a, b⟩
    exact ((if_neg this.1).trans (kept_mem (y := challenge kem false (setKey ω g).1) (not_not.1 this.2) this.1)).trans
      ((if_neg this.1).trans (kept_mem (y := challenge kem false ω.1) (not_not.1 this.2) this.1)).symm
theorem reads_setKey (h : Reads (QW kem c false ω) σ u o) : Reads (QW kem c false (setKey ω g)) σ u o := by
  cases h with
  | pk a b => exact .pk a b
  | vals a b => exact .vals a b
  | enc a b d e => exact .enc a b d e
  | dec a b d e => exact .dec a b d e
  | pk' a b => exact .pk' a b
  | vals' a b => exact .vals' a b
  | enc' a b d => exact .enc' a b d
  | dec' a b d e => rw [← ct_setKey (g := g)]; exact .dec' a b d e
  | val => exact .val
theorem setKey_back : setKey (setKey ω g) ω.1.2.2 = ω := by
  simp only [setKey, Equiv.swap_comm g, Equiv.swap_apply_self]
theorem keysAt_setKey : keysAt kem c (setKey ω g) σ u = keysAt kem c ω σ u := filter_congr fun κ _ =>
  exists_congr fun o => ⟨fun ⟨a, b, d⟩ => ⟨setKey_back (ω := ω) (g := g) ▸ reads_setKey a, by cases o <;> exact b,
    (key_other (by cases o <;> exact b)).symm.trans d⟩,
    fun ⟨a, b, d⟩ => ⟨reads_setKey a, by cases o <;> exact b, (key_other b).trans d⟩⟩
theorem alike_setKey (ht : Sane (QW kem c false ω) σ) (h : ¬ c.Open σ) (h1 : ω.1.2.2 ∉ keysAt kem c ω σ u)
    (h2 : g ∉ keysAt kem c ω σ u) :
    Akin (QW kem c false ω) (QW kem c false (setKey ω g)) σ u := by
  refine ⟨fun o ho => ?_, ?_⟩
  · have key : ∀ a a', o.key (QW kem c false ω) u = some a → o.key (QW kem c false (setKey ω g)) u = some a' →
        Streams (QW kem c false ω) (QW kem c false (setKey ω g)) a a' ∧ (¬ Own kem c ω u o → a' = a) := fun a a' e
            e' => by
      by_cases b : Own kem c ω u o
      · cases (key_own b).symm.trans e
        cases (key_own (ω := setKey ω g) (by cases o <;> exact b)).symm.trans e'
        exact ⟨fun r t i j => congrArg (ω.2.2.2.1 r t i j) (Equiv.swap_apply_right _ _), fun d => absurd b d⟩
      · cases e'.symm.trans ((key_other b).trans e)
        have m : a ∈ keysAt kem c ω σ u := mem_filter.2 ⟨mem_univ _, o, ho, b, e⟩
        exact ⟨fun r t i j => congrArg (ω.2.2.2.1 r t i j)
          (Equiv.swap_apply_of_ne_of_ne (fun d => h1 (d ▸ m)) fun d => h2 (d ▸ m)), fun _ => rfl⟩
    cases o with
    | pk => rfl
    | vals => exact ⟨rfl, rfl⟩
    | val κ => exact (key κ κ rfl rfl).1
    | enc ek r i t j =>
      refine ⟨ct_setKey _ _, (key _ _ rfl rfl).1, fun e => (key _ _ rfl rfl).2 fun b => h ?_⟩
      obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 e
      exact open_of b.1.1 (.inl (congrArg (·.1) b.1.2)) (ho.shown ht rfl)
    | dec n j t d =>
      refine ⟨(key _ _ rfl rfl).1, fun e => (key _ _ rfl rfl).2 fun b => h ?_⟩
      obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 e
      exact open_of b.1.1 (.inr (congrArg (·.1) b.1.2)) (ho.shown ht rfl)
  · rcases u with (_ | _ | ⟨j, x⟩ | _) | (⟨r, i, s⟩ | b | b | ⟨n, i⟩ | _) | _ | _ <;> try trivial
    · exact fun _ => rfl
    · exact .inl rfl

theorem card_pairs {C : Finset F} (hC : #C ≤ N) (t : F → Option K) : #(C.biUnion fun i => (t i).toFinset) ≤ N :=
  (card_biUnion_le_card_mul _ _ 1 fun i _ => by cases t i <;> simp).trans (by omega)
theorem listed_mem (ht : Sane W σ) {j x l ek} (h : (rn σ j x).2 l = some ek) : l ∈ w.base.committee := by
  by_cases a : (σ.mem j).last = some .join
  · rw [rn_join a] at h; exact (joins_sig h).1
  · have key : ∀ m : Member F w.τ, (∀ J ∈ m.joins, ∀ i, (J i).isSome → i ∈ w.base.committee) →
        (runOf (pl w) m).2 l = some ek → l ∈ w.base.committee := fun m b d => by
      change (m.joins.getD fun _ => none) l = _ at d
      cases e : m.joins with
      | none => rw [e] at d; cases d
      | some J => rw [e] at d; exact b J e l (by rw [show J l = _ from d]; rfl)
    refine key _ ?_ ((congrFun (if_neg a) l).symm.trans h)
    split_ifs
    · obtain ⟨J, a, b, e, hJ⟩ := catchUp_eq (pl w) (σ.mem j) (fil σ x)
      rw [e]
      rcases hJ with rfl | ⟨J', rfl, hJ⟩
      · exact (ht.mem j).among
      · exact fun _ c i d => by cases c; exact (mem_sdiff.1 (hJ i d)).1
    · exact (ht.mem j).among
theorem card_keys (hN : #w.base.committee ≤ N) (ht : Sane W σ) (P : Op w → Prop) :
    #{κ | ∃ o, Reads W σ u o ∧ P o ∧ o.key W u = some κ} ≤ if roundCall u then 2 * (N + 1) ^ 2 else 1 := by
  by_cases hu : ∃ j x, u = .act (.round j x)
  · obtain ⟨j, x, rfl⟩ := hu
    let C := w.base.committee; let r := rn σ j x; let y := hear σ j x; let sd := seeds σ j x
    let u : KCall w.toCore := .act (.round j x)
    have sh : ∀ i s, sd i = some s → i ∈ C := fun i s a => (seeds_sig ht a).1
    refine (card_le_card (t := (C.biUnion fun l => ((r.2 l).bind fun ek => (Op.enc ek r j none l).key W u).toFinset) ∪
      (C.biUnion fun i => (((y .deal i).bind (·.2.1)).bind fun p => (Op.dec r.1 j none p.1).key W u).toFinset) ∪
      (C.biUnion fun i => C.biUnion fun l => ((sd i).bind fun s => (r.2 l).bind fun ek =>
        (Op.enc ek r i (some s) l).key W u).toFinset) ∪
      C.biUnion fun i => C.biUnion fun l => ((sd i).bind fun s => (sd l).bind fun s' => (r.2 l).bind
        fun ek => (Op.dec r.1 l (some s') (W.enc ek (r, i, s, l)).1).key W u).toFinset) fun κ hκ => ?_).trans ?_
    · obtain ⟨-, o, h1, -, h2⟩ := mem_filter.1 hκ
      simp only [mem_union, mem_biUnion, Option.mem_toFinset, Option.mem_def]
      cases h1 with
      | enc _ _ _ a => exact .inl (.inl (.inl ⟨_, listed_mem ht a, by rw [a]; exact h2⟩))
      | dec _ _ a b => exact .inl (.inl (.inr ⟨_, a, by simp only [y]; rw [b]; exact h2⟩))
      | enc' _ a b => exact .inl (.inr ⟨_, sh _ _ a, _, listed_mem ht b, by simp only [sd]; rw [a, b]; exact h2⟩)
      | dec' _ a b d => exact .inr ⟨_, sh _ _ a, _, sh _ _ b, by simp only [sd]; rw [a, b, d]; exact h2⟩
      | _ => cases h2
    · have two : ∀ t : F → F → Option K, #(C.biUnion fun i => C.biUnion fun l => (t i l).toFinset) ≤ N * N := fun t =>
        (card_biUnion_le_card_mul _ _ N fun i _ => card_pairs hN _).trans (Nat.mul_le_mul_right _ hN)
      refine ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
        (add_le_add (card_pairs hN _) (card_pairs hN _))) (two _))) (two _))).trans ?_
      change _ ≤ 2 * (N + 1) ^ 2
      nlinarith
  · refine le_trans (card_le_one.2 fun a ha b hb => ?_) (by split_ifs <;> nlinarith)
    obtain ⟨-, o, h1, -, h2⟩ := mem_filter.1 ha
    obtain ⟨-, o', h3, -, h4⟩ := mem_filter.1 hb
    cases h1 <;> first | exact absurd ⟨_, _, rfl⟩ hu | skip
    cases h3
    exact Option.some.inj (h2.symm.trans h4)
theorem flag_false (hN : #w.base.committee ≤ N) (𝒜 : KAdversary w.toCore Sd Cn α) (q n : ℕ)
    (hq : 𝒜.Calls (fun _ => true) q) (hn : 𝒜.Calls roundCall n) :
    (Tree.prob (fun ω : Both w Sd Cn => (QW kem c false ω).ans) 𝒜 fun _ ω xs =>
      Flag c (QW kem c false ω) (challenge kem false ω.1).2 xs).toReal ≤
      2 * (q + 2 * (N + 1) ^ 2 * n) / Fintype.card K := by
  have := Tree.guess_le (fun ω : Both w Sd Cn => (QW kem c false ω).ans) (·.1.2.2) setKey
    (fun ω xs u => keysAt kem c ω ((QW kem c false ω).after xs) u) (fun ω xs => ¬ c.Open ((QW kem c false ω).after xs))
    roundCall (2 * (N + 1) ^ 2) (fun _ _ => rfl) (fun _ _ => setKey_back) (fun ω xs u => card_keys hN tidy_after _)
    (fun _ _ _ a b d => b (d.later (later_after a))) (fun ω g xs h h1 h2 => by
      have al : ∀ u ys, u :: ys <:+ xs → Akin (QW kem c false ω) (QW kem c false (setKey ω g))
          ((QW kem c false ω).after ys) u := fun u ys a => alike_setKey tidy_after
        (fun b => h (b.later (later_after ((List.suffix_cons _ _).trans a))))
        (fun b => h1 (Tree.mem_seen.2 ⟨u, ys, a, b⟩)) fun b => h2 (Tree.mem_seen.2 ⟨u, ys, a, b⟩)
      refine ⟨fun u ys a => ans_congr (W := QW kem c false ω) (W' := QW kem c false (setKey ω g)) rfl
        fun v zs b => al v zs (b.trans a), fun u => ?_⟩
      rw [after_congr (W := QW kem c false ω) (W' := QW kem c false (setKey ω g)) rfl al, keysAt_setKey]) 𝒜 q n hq hn
  refine le_trans (Tree.toReal_mono' _ _ fun _ ω xs ⟨u, ys, a, b, d⟩ => ⟨u, ys, a, b, ?_⟩)
      (this.trans_eq (by push_cast; rfl))
  rcases u with _ | _ | _ | _ <;> cases d
  exact mem_filter.2 ⟨mem_univ _, _, .val, id, rfl⟩

variable (kem c) in
/-- The link is struck on a path with no guess. -/
def Hit (y : Drawn w Sd Cn) (xs : List (KCall w.toCore)) : Prop := ∃ ys, ys <:+ xs ∧ Live c (RW kem y) ys ∧
  ∃ r : w.τ.Run, r.1.1 = c.1 ∧ Sent ((RW kem y).after ys) r c.2.1 ∧ (r.2 c.2.2).isSome ∧
    Struck kem c (RW kem y) (y.1.2.1 (r.1, c.2.2, y.1.1 r.1 c.2.2)) (y.1.2.2 (r, c.2.1, y.1.1 r.1 c.2.1, c.2.2)) ys
theorem link_le (hN : #w.base.committee ≤ N) (𝒜 : KAdversary w.toCore Sd Cn α) (q n : ℕ)
    (hq : 𝒜.Calls (fun _ => true) q) (hn : 𝒜.Calls roundCall n) :
    (Tree.prob (krep kem) 𝒜 fun _ => Hit kem c).toReal ≤
      kem.cca (toCca kem c 𝒜) true - kem.cca (toCca kem c 𝒜) false + kem.fails +
        2 * (q + 2 * (N + 1) ^ 2 * n) / Fintype.card K := by
  let e : Both w Sd Cn ≃ Spared w Sd Cn × K :=
    ⟨fun ω => (spare ω, ω.1.2.2), fun a => ((a.1.2.1, a.1.2.2, a.2), a.1.1), fun _ => rfl, fun _ => rfl⟩
  let e' : Both w Sd Cn ≃ (Sd × Cn) × (K × Drawn w Sd Cn) :=
    ⟨fun ω => ((ω.1.1, ω.1.2.1), ω.1.2.2, ω.2), fun a => ((a.1.1, a.1.2, a.2.1), a.2.2), fun _ => rfl, fun _ => rfl⟩
  have h1 := (Tree.prob_comp (Equiv.refl (Spared w Sd Cn)) (krep kem) 𝒜 fun _ => Hit kem c).symm.trans_le
    ((struck_le 𝒜).trans_eq (Tree.prob_comp e _ 𝒜 _).symm)
  have h2 : (Tree.prob (fun ω : Both w Sd Cn => krep kem (mw c (spare ω))) 𝒜 fun _ ω _ =>
      Fails kem ω.1.1 ω.1.2.1).toReal = kem.fails := by
    rw [Tree.prob_toReal]
    simp only [Tree.val_const, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero]
    rw [Tree.mean_ind, Kem.fails]
    exact (Keys.share_equiv e' fun a => Fails kem a.1.1 a.1.2).trans (Keys.share_fst fun a : Sd × Cn => Fails kem a.1
        a.2)
  have h3 := ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (plant_le (kem := kem) (c := c) 𝒜)
  have h4 := flag_false (kem := kem) (c := c) hN 𝒜 q n hq hn
  rw [← cca_eq] at h3 h4
  have h5 := (ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) h1).trans ((Tree.toReal_mono' _ _ fun _ ω xs h =>
    (_root_.em (Fails kem ω.1.1 ω.1.2.1)).imp_right (And.intro · h)).trans (Tree.toReal_or' _ _ _ _))
  linarith [h5.trans (add_le_add h2.le h3)]
end Seed.Phase.Real
