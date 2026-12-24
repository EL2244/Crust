import MoulinTables.Proof.Two.Engine.Digest.Defs

/-! # Forests determine lists, views, chains and keys, and their sizes -/
noncomputable section
namespace MoulinTables.Two.Run.Hashing
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Forest
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Digests
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V}

section General
variable {T γ δ : Type}
theorem both_one {f f' : Forest T} {t t' b b'} (e : f.both (one t b) = f'.both (one t' b')) : f = f' ∧ t = t' ∧ b = b' := by
  induction f generalizing f' with
  | nil =>
    cases f' with
    | nil => cases e; exact ⟨rfl, rfl, rfl⟩
    | cons s c r => cases r <;> simp [Forest.both, one] at e
  | cons s c r _ ih =>
    cases f' with
    | nil => cases r <;> simp [Forest.both, one] at e
    | cons s' c' r' =>
      simp only [Forest.both, cons.injEq] at e
      obtain ⟨rfl, rfl, e⟩ := e
      obtain ⟨rfl, h⟩ := ih e
      exact ⟨rfl, h⟩
theorem fold_inj {f f' : Forest T → γ → Forest T} {a a' : Forest T} (P : γ → δ) (h : ∀ d x d' x', f d x = f' d' x' → d = d' ∧ P x = P x')
    (n : ∀ d x, f d x ≠ a') (n' : ∀ d x, f' d x ≠ a) {l l' : List γ} (e : l.foldl f a = l'.foldl f' a') : l.map P = l'.map P ∧ a = a' := by
  induction l using List.reverseRecOn generalizing l' with
  | nil =>
    induction l' using List.reverseRecOn with
    | nil => exact ⟨rfl, e⟩
    | append_singleton l' x _ => rw [List.foldl_append] at e; exact absurd e.symm (n' _ _)
  | append_singleton l x ih =>
    induction l' using List.reverseRecOn with
    | nil => rw [List.foldl_append] at e; exact absurd e (n _ _)
    | append_singleton l' x' _ =>
      rw [List.foldl_append, List.foldl_append] at e
      obtain ⟨d, q⟩ := h _ _ _ _ e
      exact ⟨by rw [List.map_append, List.map_append, (ih d).1, List.map_singleton, List.map_singleton, q], (ih d).2⟩
theorem trees_both (f g : Forest T) : (f.both g).trees.length = f.trees.length + g.trees.length := by
  induction f with
  | nil => simp [Forest.both, Forest.trees]
  | cons t b r _ ih => simp only [Forest.both, Forest.trees, List.length_cons, List.length_append, ih]; omega
theorem trees_one (t : T) (b : Forest T) : (one t b).trees.length = b.trees.length + 1 := by simp [one, Forest.trees]
theorem trees_fold {f : Forest T → γ → Forest T} {k : ℕ} (h : ∀ d x, (f d x).trees.length = d.trees.length + k) (l : List γ) (a : Forest T) :
    (l.foldl f a).trees.length = a.trees.length + k * l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih, h, List.length_cons]; ring
end General

theorem list_inj {l l' : Listing p} (h : Paired l) (h' : Paired l') (e : F.ofList l = F.ofList l') : l = l' := by
  obtain ⟨S, m, c, x⟩ := l
  obtain ⟨S', m', c', x'⟩ := l'
  simp only [ofList, one, cons.injEq, Tag.list.injEq, and_true] at e
  obtain ⟨⟨rfl, rfl, rfl⟩, e⟩ := e
  have k := h.2; have k' := h'.2
  dsimp only at k k'
  clear h h'
  congr 1
  induction x generalizing x' with
  | nil => cases x' <;> first | rfl | cases e
  | cons y x ih =>
    cases x' with
    | nil => cases e
    | cons y' x' =>
      simp only [List.foldr_cons, cons.injEq, Tag.attempt.injEq, true_and] at e
      rw [ih _ e.2 (fun z hz => k z (List.mem_cons_of_mem _ hz)) fun z hz => k' z (List.mem_cons_of_mem _ hz)]
      have a := k y List.mem_cons_self; have a' := k' y' List.mem_cons_self
      obtain ⟨_, _, _⟩ := y; obtain ⟨_, _, _⟩ := y'
      dsimp only at e a a'
      rw [a, a', e.1.1, e.1.2]
theorem view_inj {v v' : View p} (h : Small v) (h' : Small v') (e : F.ofView v = F.ofView v') : v = v' := by
  obtain ⟨l, κ, _ | ⟨c, s⟩⟩ := v
  · exact absurd rfl h.1
  obtain ⟨l', κ', _ | ⟨c', s'⟩⟩ := v'
  · exact absurd rfl h'.1
  obtain ⟨a, b⟩ := fold_inj (f := fun d c => one (Tag.next (F := F) c) d) (f' := fun d c => one (.next c) d) id
    (fun _ _ _ _ e => by cases e; exact ⟨rfl, rfl⟩) (fun _ _ e => by simp [one] at e) (fun _ _ e => by simp [one] at e) e
  simp only [one, cons.injEq, Tag.first.injEq, and_true, List.map_id] at a b
  rw [a, b.1.1, b.1.2, show l = l' from list_inj h.2.1 h'.2.1 b.2]
theorem chain_one (v : View p) (j : p.Party) (k : Chain F.R) : ∃ t b, ofChain v j k = one t b := by
  unfold ofChain
  induction k.2.zipIdx using List.reverseRecOn with
  | nil => exact ⟨_, _, rfl⟩
  | append_singleton l x _ => rw [List.foldl_append]; exact ⟨_, _, rfl⟩
theorem chain_inj {v : View p} {j j' : p.Party} {k k' : Chain F.R} (e : ofChain v j k = ofChain v j' k') : j = j' ∧ k = k' := by
  obtain ⟨a, b⟩ := fold_inj (f := fun c (x : Bunch F.R × ℕ) => one (Tag.reject (F := F)) (c.both (one (.key (attemptAt v x.2) j false x.1))))
    (f' := fun c x => one .reject (c.both (one (.key (attemptAt v x.2) j' false x.1)))) Prod.fst (fun _ _ _ _ e => by
      simp only [one, cons.injEq, true_and, and_true] at e
      obtain ⟨d, t, -⟩ := both_one e
      exact ⟨d, (Tag.key.inj t).2.2.2⟩) (fun _ _ e => by simp [one] at e) (fun _ _ e => by simp [one] at e) e
  simp only [one, cons.injEq, Tag.chain.injEq, and_true, List.zipIdx_map_fst] at a b
  exact ⟨b.1, Prod.ext b.2 a⟩

theorem size_list {l : Listing p} (h : Paired l) : (F.ofList l).trees.length ≤ 17 := by
  have (x : List Position) : (x.foldr (fun x r => cons (Tag.attempt (F := F) x.attempt x.commit) nil r) nil).trees.length = x.length := by
    induction x with
    | nil => rfl
    | cons y x ih => simp only [List.foldr_cons, Forest.trees, List.nil_append, List.length_cons, ih]
  rw [ofList, trees_one, this]; exact Nat.succ_le_succ h.1
theorem size_view {v : View p} (h : Small v) : (F.ofView v).trees.length ≤ 33 := by
  obtain ⟨l, κ, _ | ⟨c, s⟩⟩ := v
  · exact absurd rfl h.1
  have a := size_list (F := F) h.2.1
  have b : s.length + 1 ≤ 16 := h.2.2
  have := trees_fold (f := fun d c => one (Tag.next (F := F) c) d) (k := 1) (fun _ _ => trees_one ..) s (one (.first κ c) (F.ofList l))
  rw [trees_one] at this
  exact this.trans_le (by dsimp only at a; omega)
theorem size_chain {v : View p} (h : Small v) (j : p.Party) {k : Chain F.R} (n : k.2.length ≤ 16) : (ofChain v j k).trees.length ≤ 50 := by
  have a := size_list (F := F) h.2.1
  rw [ofChain, trees_fold (k := 2) (fun _ _ => by rw [trees_one, trees_both, trees_one]; rfl), trees_one, List.length_zipIdx]
  omega

theorem schemeOk : SchemeOk := fun p F C C' V L G => {
  small := by
    rintro (((z | z) | z) | z)
    · cases z <;> exact Finite.to_countable
    · exact Finite.to_countable
    · rcases z with z | l | _ | _ | _ | _ | _
      · cases z <;> exact Finite.to_countable
      · cases l <;> exact Finite.to_countable
      all_goals exact Finite.to_countable
    · exact Finite.to_countable
  small' := by rintro (_ | _ | _ | _) <;> exact Finite.to_countable
  one := by
    rintro (i | ⟨i, j⟩ | _ | ⟨k, _ | _, a⟩) z z' g g' e
    · obtain ⟨t, b, c⟩ := chain_one z.1 z.2.1 z.2.2
      obtain ⟨t', b', c'⟩ := chain_one z'.1 z'.2.1 z'.2.2
      have e' : (F.ofView z.1).both (one t b) = (F.ofView z'.1).both (one t' b') := by rw [← c, ← c']; exact e
      obtain ⟨x, rfl, rfl⟩ := both_one e'
      have v := view_inj g.1 g'.1 x
      rw [← v] at c'
      have := chain_inj (c.trans c'.symm)
      exact Prod.ext v (Prod.ext this.1 this.2)
    · obtain ⟨x, t, -⟩ := both_one e
      exact Prod.ext (view_inj g g' x) (Tag.key.inj t).2.2.2
    exacts [list_inj g g' e, list_inj g g' e, view_inj g g' e]
  apart := by
    rintro ⟨i | ⟨i, j⟩ | _ | ⟨k, _ | _, a⟩, z⟩ ⟨i' | ⟨i', j'⟩ | _ | ⟨k', _ | _, a'⟩, z'⟩ e <;> first | (cases e; done) | skip
    · obtain ⟨_, _, _⟩ := z; obtain ⟨_, _, _⟩ := z'; cases e; rfl
    · obtain ⟨_, _⟩ := z; obtain ⟨_, _⟩ := z'; cases e; rfl
    all_goals cases e; rfl
  law := by
    rintro (i | ⟨i, j⟩ | _ | ⟨k, _ | _, a⟩) z
    exacts [PMF.map_id _, PMF.map_id _, PMF.map_id _, unif_map_equiv (G.same _).symm, unif_map_equiv (G.same _).symm] }

end MoulinTables.Two.Run.Hashing
