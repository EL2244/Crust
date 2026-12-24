import MoulinUnaided.Proof.Box.KeepBaseBox
open Common Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box.KeepWave
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Keep
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {r of no : ℕ} {l : List KeyState} {k : KeyState} {α β : Type}

theorem set_again {l : List α} {c : ℕ} {a : α} (e : l[c]? = some a) : l.set c a = l := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact List.set_getElem_self h
theorem map_set_same {l : List α} {c : ℕ} {a b : α} (f : α → β) (e : l[c]? = some a) (h : f b = f a) :
    (l.set c b).map f = l.map f := by rw [List.map_set, h, ← List.map_set, set_again e]
theorem mem_set_cases {l : List α} {c : ℕ} {x b : α} (h : x ∈ l.set c b) : x = b ∨ ∃ c' ≠ c, l[c']? = some x := by
  obtain ⟨c', e⟩ := List.mem_iff_getElem?.1 h
  rw [List.getElem?_set] at e
  split_ifs at e with h1 h2
  · exact .inl (Option.some.inj e).symm
  · exact .inr ⟨c', Ne.symm h1, e⟩
theorem pairwise_at {l : List α} {R : α → α → Prop} (p : l.Pairwise R) (symm : ∀ a b, R a b → R b a) {c c' : ℕ} {a b : α}
    (n : c ≠ c') (e : l[c]? = some a) (e' : l[c']? = some b) : R a b := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨h', rfl⟩ := List.getElem?_eq_some_iff.1 e'
  rcases lt_or_gt_of_ne n with n | n
  · exact List.pairwise_iff_getElem.1 p _ _ h h' n
  · exact symm _ _ (List.pairwise_iff_getElem.1 p _ _ h' h n)

variable {t t' t'' : Moulin.Proof.Box.Attempts} {τ : Moulin.Proof.Box.Attempt} {S : Finset Tn} {N : Tn → Moulin.Proof.Box.Attempt → Moulin.Proof.Box.Stage → Prop} {i : Tn}
theorem get_put (t : Moulin.Proof.Box.Attempts) (no no' : ℕ) (i i' : Fin 4) (τ : Moulin.Proof.Box.Attempt) :
    (t.put no i τ).get no' i' = (t.get no' i').map fun x => if no' = no ∧ i' = i then τ else x := by
  obtain ⟨bs, _⟩ := t
  simp only [Attempts.get, Attempts.put]
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨n, x⟩ := b
    by_cases h : no' = n
    · subst h
      by_cases h' : no' = no
      · subst h'; simp [update_apply]
      · simp [h']
    · have h' : (no' == n) = false := by simpa using h
      rw [List.map_cons]
      by_cases e : n = no
      · subst e; simpa only [if_true, List.lookup_cons, h'] using ih
      · simpa only [e, if_false, List.lookup_cons, h'] using ih
structure Moves (r : ℕ) (S : Finset Tn) (N : Tn → Moulin.Proof.Box.Attempt → Moulin.Proof.Box.Stage → Prop) (t t' : Moulin.Proof.Box.Attempts) : Prop where
  nos : t'.blocks.map (·.1) = t.blocks.map (·.1)
  other : ∀ r' i, ¬ (r' = r ∧ i ∈ S) → t'.get (blockNo r' i) i.2 = t.get (blockNo r' i) i.2
  moved : ∀ i ∈ S, ∀ τ ∈ t.get (blockNo r i) i.2, ∃ x, N i τ x ∧ t'.get (blockNo r i) i.2 = some { τ with stage := x }
theorem Moves.refl : Moves r ∅ N t t := ⟨rfl, fun _ _ _ => rfl, fun _ h => absurd h (notMem_empty _)⟩
theorem Moves.skip (m : Moves r S N t t') (n : i ∉ S) (h : ∀ τ ∈ t.get (blockNo r i) i.2, N i τ τ.stage) :
    Moves r (insert i S) N t t' :=
  ⟨m.nos, fun r' j y => m.other r' j fun z => y ⟨z.1, mem_insert_of_mem z.2⟩, fun j hj τ e => by
    rcases mem_insert.1 hj with rfl | hj
    · exact ⟨_, h τ e, (m.other r j fun z => n z.2).trans e⟩
    · exact m.moved j hj τ e⟩
theorem Moves.put (m : Moves r S N t t') (n : i ∉ S) (e : t.get (blockNo r i) i.2 = some τ) {x} (h : N i τ x)
    (b : t''.blocks = (t'.put (blockNo r i) i.2 { τ with stage := x }).blocks) : Moves r (insert i S) N t t'' := by
  have get (r' j) : t''.get (blockNo r' j) j.2 = (t'.get (blockNo r' j) j.2).map fun y =>
      if blockNo r' j = blockNo r i ∧ j.2 = i.2 then { τ with stage := x } else y := by
    rw [← get_put]; simp only [Attempts.get, b]
  have keep (r' j) (y : ¬ (r' = r ∧ j = i)) : t''.get (blockNo r' j) j.2 = t'.get (blockNo r' j) j.2 := by
    rw [get]
    simp only [show ¬ (blockNo r' j = blockNo r i ∧ j.2 = i.2) from fun z => y (block_inj z.1 z.2), if_false, Option.map_id']
  refine ⟨?_, fun r' j y => ?_, fun j hj τ' e' => ?_⟩
  · rw [b, ← m.nos, Attempts.put, List.map_map]
    exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs with z <;> simp only [z]
  · exact (keep r' j fun z => y ⟨z.1, z.2 ▸ mem_insert_self ..⟩).trans (m.other r' j fun z => y ⟨z.1, mem_insert_of_mem z.2⟩)
  · rcases mem_insert.1 hj with rfl | hj
    · cases e.symm.trans e'
      exact ⟨x, h, by rw [get, m.other r j fun z => n z.2, e]; simp⟩
    · rw [keep r j fun z => n (z.2 ▸ hj)]; exact m.moved j hj τ' e'
theorem Moves.stay (h : ∀ i τ, N i τ τ.stage) : Moves r S N t t := ⟨rfl, fun _ _ _ => rfl, fun i _ τ e => ⟨_, h i τ, e⟩⟩
theorem Moves.at (m : Moves r S N t t') (e : t.get (blockNo r i) i.2 = some τ) :
    ∃ x, (i ∈ S ∧ N i τ x ∨ i ∉ S ∧ x = τ.stage) ∧ t'.get (blockNo r i) i.2 = some { τ with stage := x } := by
  by_cases h : i ∈ S
  · obtain ⟨x, y, z⟩ := m.moved i h τ e
    exact ⟨x, .inl ⟨h, y⟩, z⟩
  · exact ⟨_, .inr ⟨h, rfl⟩, (m.other r i fun z => h z.2).trans e⟩
theorem try_eq {D : Duo G} (e : (D.holder of).tries.get (blockNo r i) i.2 = some τ) : D.try of r i = τ := by
  rw [Duo.try, e]; rfl
theorem Moves.duo {D : Duo G} (m : Moves r S N (D.holder of).tries t') (lt : of < D.2.length) {x} (h : D.At of r i x) :
    let D' : Duo G := (D.1, D.2.set of { D.holder of with tries := t' })
    (D.try of r i).stage = x ∧ ∃ x', (i ∈ S ∧ N i (D.try of r i) x' ∨ i ∉ S ∧ x' = x) ∧ D'.At of r i x' ∧
      D'.try of r i = { D.try of r i with stage := x' } := by
  intro D'
  obtain ⟨τ, e, rfl⟩ := h
  obtain ⟨x', y, z⟩ := m.at e
  have z' : (D'.holder of).tries.get (blockNo r i) i.2 = some { τ with stage := x' } := by
    rw [holder_set (D' := D') rfl lt, if_pos rfl]; exact z
  rw [try_eq e]
  exact ⟨rfl, x', y, ⟨_, z', rfl⟩, try_eq z'⟩

variable {pk : PK} {T : Vec 6 Fq} {p : Fin 4}
theorem next1_all (hk : l[of]? = some k) (live : k.live = some (pk, T)) (e : k.tries.get no p = some τ) (st : τ.stage = .made)
    (cap : k.tries.mus.length < G.N) (m aw sh d) : All (onBox G O (under of (.use (.commit no p m aw sh)) d) l) fun y =>
      let w := Common.image pk.A τ.y; let mu := O.mu pk m
      y = (w, l.set of { k with tries := { k.tries.put no p
        { τ with stage := .opened mu w (O.pick k.cls.row pk.A mu (digits w aw sh)) } with mus := mu :: k.tries.mus } }) := by
  refine All.under hk ?_
  cases τ; cases st
  simp only [Box.step, live, Box.use, e, hash_eq, show k.tries.mus.length < G.caps.opens from cap, if_true, fixed_map,
    fixed_bind, fixed_digest, fixed_steer, PMF.pure_bind, fixed_pure, PMF.pure_map]
  exact All.pure ⟨_, rfl, rfl⟩
theorem next2_all (hk : l[of]? = some k) (live : k.live = some (pk, T)) (e : k.tries.get no p = some τ) {mu w x}
    (st : τ.stage = .opened mu w x) (c d) : All (onBox G O (under of (.use (.test no p c)) d) l) fun y =>
      let gv : Moulin.Fp := logRatio k.cls.row τ.x k.s c + τ.gn + τ.gr
      y = (gv, l.set of { k with tries := k.tries.put no p { τ with stage := .gated mu w x c gv } }) := by
  refine All.under hk ?_
  cases τ; cases st
  simp only [Box.step, live, Box.use, e, fixed_map, fixed_pure, PMF.pure_map]
  exact All.pure ⟨_, rfl, rfl⟩
theorem next3_all (hk : l[of]? = some k) (d) : All (onBox G O (under of (.use (.release no p)) d) l) fun y => y.2 = l ∨
    ∃ τ ∈ k.tries.get no p, (τ.stage matches .gated ..) ∧
      y.2 = l.set of { k with tries := k.tries.put no p { τ with stage := .done } } := by
  rw [onBox_under O l hk]
  refine All.map ?_
  simp only [Box.step]
  split
  · simp only [Box.use, fixed_map, fixed_pure, PMF.pure_map]
    refine All.pure ?_
    split
    · next e => split_ifs <;> first | exact .inl rfl | exact .inr ⟨_, e, rfl, rfl⟩
    · exact .inl rfl
  · exact All.pure (.inl rfl)

theorem each_all : ∀ (n : ℕ) (f : Fin n → Boxed α) (I : ℕ → List KeyState → Prop) (R : Fin n → α → Prop),
    (∀ (i : Fin n) l, I i l → All (onBox G O (f i) l) fun y => I (i + 1) y.2 ∧ R i y.1) →
      ∀ l, I 0 l → All (onBox G O (each n f) l) fun y => I n y.2 ∧ ∀ i, R i (y.1 i)
  | 0, _, _, _, _, _, h => All.pure ⟨h, nofun⟩
  | n + 1, f, I, R, step, l, h => by
    simp only [each, onBox_bind, onBox_pure]
    exact All.bind (step 0 l h) fun y hy => All.bind (each_all n _ (fun i => I (i + 1)) (fun i => R i.succ)
      (fun i => step i.succ) y.2 hy.1) fun z hz => All.pure ⟨hz.1, Fin.cases hy.2 hz.2⟩
theorem onTries_all {x : Tn → Option α} {f : Tn → α → Boxed β} (I : Finset Tn → List KeyState → Prop)
    (R : Tn → Option β → Prop) (skip : ∀ i, x i = none → R i none)
    (step : ∀ S i y l, i ∉ S → (∀ j ∈ S, (x j).isSome) → x i = some y → I S l →
      All (onBox G O (f i y) l) fun z => I (insert i S) z.2 ∧ R i (some z.1))
    (h : I ∅ l) : All (onBox G O (onAttempts x f) l) fun z => I {i | (x i).isSome} z.2 ∧ ∀ i, R i (z.1 i) := by
  let S (n : ℕ) : Finset Tn := {j | (x j).isSome ∧ 4 * j.1.val + j.2.val < n}
  have S0 : S 0 = ∅ := by simp [S]
  have S32 : S (4 * 8) = ({i | (x i).isSome} : Finset Tn) := filter_congr fun j _ => and_iff_left (by have := j.1.2; have := j.2.2; omega)
  have ne {b i} {j : Tn} (n : j ≠ (b, i)) : 4 * j.1.val + j.2.val ≠ 4 * b.val + i.val := fun e => by
    have := j.2.2; have := i.2
    exact n (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
  rw [onAttempts, onBox_map]
  refine All.map ((each_all 8 _ (fun b => I (S (4 * b))) (fun b v => ∀ i, R (b, i) (v i)) (fun b l hl =>
    each_all 4 _ (fun i => I (S (4 * b + i))) (fun i => R (b, i)) (fun i l hl => ?_) l hl) l (S0 ▸ h)).mono
    fun z hz => ⟨S32 ▸ hz.1, fun i => hz.2 i.1 i.2⟩)
  cases e : x (b, i) with
  | none =>
    refine All.pure ⟨?_, skip _ e⟩
    rwa [show S (4 * b + (i + 1)) = S (4 * b + i) from filter_congr fun j _ => and_congr_right fun hj => by
      have := ne (j := j) (b := b) (i := i) fun z => by rw [z, e] at hj; cases hj
      omega]
  | some y =>
    rw [Option.elim, onBox_map, show S (4 * b + (i + 1)) = insert (b, i) (S (4 * b + i)) from ?_]
    · exact All.map (step _ _ y l (by simp [S]) (fun j hj => (mem_filter.1 hj).2.1) e hl)
    ext j
    by_cases z : j = (b, i)
    · simp [S, z, e]
    · have := ne z
      simp only [S, mem_insert, z, false_or, mem_filter, mem_univ, true_and]
      exact and_congr_right fun _ => by omega
end MoulinUnaided.Box.KeepWave
