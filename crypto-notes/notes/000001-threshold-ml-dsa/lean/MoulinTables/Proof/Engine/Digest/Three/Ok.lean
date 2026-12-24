import MoulinTables.Proof.Engine.Digest.Three.Defs

/-! # Digests in three rounds: forests fix their labels -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Run.Hashing
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Opened Forest
open _root_.MoulinTables.Run.Frame Digests Digest
variable {p : Profile} {F : Frame p} {T : Type}

/-- Trees of one tag each, one over the other. -/
def pile (l : List T) (f : Forest T) : Forest T := l.foldl (fun c t => one t c) f
theorem pile_snoc (l : List T) (t : T) (f : Forest T) : pile (l ++ [t]) f = one t (pile l f) := by simp [pile]
theorem pile_one (l : List T) (b : T) (f : Forest T) : ∃ t g, pile l (one b f) = one t g := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨b, f, rfl⟩
  | append_singleton l t _ => exact ⟨t, _, pile_snoc ..⟩
theorem pile_inj {ok : T → Prop} {l l' : List T} {b b' : T} {f f' : Forest T} (h : ∀ t ∈ l, ok t) (h' : ∀ t ∈ l', ok t) (n : ¬ ok b) (n' : ¬ ok b')
    (e : pile l (one b f) = pile l' (one b' f')) : l = l' ∧ b = b' ∧ f = f' := by
  induction l using List.reverseRecOn generalizing l' with
  | nil =>
    induction l' using List.reverseRecOn with
    | nil => cases e; exact ⟨rfl, rfl, rfl⟩
    | append_singleton l' t _ => rw [pile_snoc] at e; cases e; exact (n (h' _ (by simp))).elim
  | append_singleton l t ih =>
    induction l' using List.reverseRecOn with
    | nil => rw [pile_snoc] at e; cases e; exact (n' (h _ (by simp))).elim
    | append_singleton l' t' _ =>
      rw [pile_snoc, pile_snoc] at e
      obtain ⟨rfl, e, -⟩ := Forest.cons.inj e
      obtain ⟨rfl, a⟩ := ih (fun x hx => h x (by simp [hx])) (fun x hx => h' x (by simp [hx])) e
      exact ⟨rfl, a⟩
theorem ofList_inj {l l' : Listing p} (e : F.ofList l = F.ofList l') : l = l' := by
  obtain ⟨S, m, c, x⟩ := l; obtain ⟨S', m', c', x'⟩ := l'
  obtain ⟨a, b, -⟩ := Forest.cons.inj e
  obtain ⟨rfl, rfl, rfl, k⟩ := Tag.list.inj a
  dsimp only at k b
  obtain rfl : x = x' := by
    clear e a
    induction x generalizing x' with
    | nil => cases x' with | nil => rfl | cons => cases b
    | cons y x ih =>
      cases x' with
      | nil => cases b
      | cons y' x' =>
        obtain ⟨t, -, r⟩ := Forest.cons.inj b
        obtain ⟨k₁, k₂⟩ := List.cons.inj k
        obtain ⟨t₁, t₂⟩ := Tag.attempt.inj t
        rw [ih _ r k₂]
        cases y; cases y'; cases k₁; cases t₁; cases t₂; rfl
  rfl
theorem ofView_eq {v : View p} {s l} (h : v.steps = s :: l) :
    F.ofView v = pile (l.map fun s => Tag.next s.1 s.2) (one (.first v.toss s.1 s.2) (F.ofList v.list)) := by
  simp only [ofView, h, pile, List.foldl_map]
theorem ofView_inj {v v' : View p} (h : v.steps ≠ []) (h' : v'.steps ≠ []) (e : F.ofView v = F.ofView v') : v = v' := by
  obtain ⟨s, l, a⟩ := List.exists_cons_of_ne_nil h
  obtain ⟨s', l', a'⟩ := List.exists_cons_of_ne_nil h'
  rw [ofView_eq a, ofView_eq a'] at e
  obtain ⟨e₁, e₂, e₃⟩ := pile_inj (ok := fun t : F.Tag => ∃ D c, t = .next D c) (List.forall_mem_map.2 fun _ _ => ⟨_, _, rfl⟩)
    (List.forall_mem_map.2 fun _ _ => ⟨_, _, rfl⟩) (by simp) (by simp) e
  obtain ⟨t, s₁, s₂⟩ := Tag.first.inj e₂
  have : l = l' := List.map_injective_iff.2 (fun x y d => Prod.ext (Tag.next.inj d).1 (Tag.next.inj d).2) e₁
  obtain ⟨_, _, _⟩ := v; obtain ⟨_, _, _⟩ := v'
  cases ofList_inj e₃; cases t; cases a; cases a'; cases this; rw [Prod.ext s₁ s₂]
theorem links_ok (g : List ℕ) (x : List F.R.L) (k : List F.R.K) : ∀ t ∈ links g x k, (∃ y, t = .keeper y) ∨ ∃ y, t = .reject y := by
  induction g generalizing x k with
  | nil => simp [links]
  | cons n g ih =>
    cases n with
    | zero => exact ih x k
    | succ n =>
      intro t ht
      simp only [links, List.mem_append, List.mem_map] at ht
      rcases ht with (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) | ht
      exacts [.inl ⟨y, rfl⟩, .inr ⟨y, rfl⟩, ih _ _ t ht]
theorem links_keepers (g : List ℕ) (s) (x : List F.R.L) (k : List F.R.K) (h : x.length ≤ (starts s g).length) :
    (links g x k).filterMap (fun | .keeper y => some y | _ => none) = x := by
  induction g generalizing s x k with
  | nil => exact (List.length_eq_zero_iff.1 (Nat.le_zero.1 h)).symm
  | cons n g ih =>
    cases n with
    | zero => exact ih (s + 0) x k (by simpa [starts] using h)
    | succ n =>
      have := ih (s + (n + 1)) (x.drop 1) (k.drop (n + 1)) (by simp [starts] at h ⊢; omega)
      simp only [links, List.filterMap_append, List.filterMap_map, this, comp_def, List.filterMap_some, List.filterMap_none, List.append_nil, List.take_append_drop]
theorem links_rejects (g : List ℕ) (x : List F.R.L) (k : List F.R.K) (h : k.length ≤ g.sum) :
    (links g x k).filterMap (fun | .reject y => some y | _ => none) = k := by
  induction g generalizing x k with
  | nil => exact (List.length_eq_zero_iff.1 (Nat.le_zero.1 h)).symm
  | cons n g ih =>
    cases n with
    | zero => exact ih x k (by simpa using h)
    | succ n =>
      have := ih (x.drop 1) (k.drop (n + 1)) (by simp at h ⊢; omega)
      simp only [links, List.filterMap_append, List.filterMap_map, this, comp_def, List.filterMap_some, List.filterMap_none, List.nil_append, List.take_append_drop]
theorem body_inj {v v' : View p} {j j'} {k k' : Chain F.R} (h : Linked v k) (h' : Linked v' k')
    (e : (F.ofView v).both (ofChain v j k) = (F.ofView v').both (ofChain v' j' k')) : (v, j, k) = (v', j', k') := by
  obtain ⟨s, l, a⟩ := List.exists_cons_of_ne_nil h.1.1
  obtain ⟨s', l', a'⟩ := List.exists_cons_of_ne_nil h'.1.1
  obtain ⟨t, g, o⟩ : ∃ t g, F.ofView v = one t g := ofView_eq (F := F) a ▸ pile_one ..
  obtain ⟨t', g', o'⟩ : ∃ t g, F.ofView v' = one t g := ofView_eq (F := F) a' ▸ pile_one ..
  rw [o, o'] at e
  obtain ⟨rfl, rfl, c⟩ := Forest.cons.inj e
  obtain rfl := ofView_inj h.1.1 h'.1.1 (o.trans o'.symm)
  obtain ⟨e₁, e₂, -⟩ := pile_inj (links_ok _ _ _) (links_ok _ _ _) (by simp) (by simp) c
  obtain ⟨rfl, e₃⟩ := Tag.chain.inj e₂
  have x : k.2.1 = k'.2.1 := (links_keepers _ 0 _ _ h.2.1).symm.trans (e₁ ▸ links_keepers _ 0 _ _ h'.2.1)
  have y : k.2.2 = k'.2.2 := (links_rejects _ _ _ h.2.2.1).symm.trans (e₁ ▸ links_rejects _ _ _ h'.2.2.1)
  rw [Prod.ext e₃ (Prod.ext x y)]
end MoulinTables.Run.Hashing
namespace MoulinTables.Run
open Hashing Common

theorem schemeOk : SchemeOk := fun p F C C' V L G =>
  { small := by
      rintro ((((_ | _ | _) | _) | ((_ | _) | (_ | _ | _) | _ | _)) | _) <;> exact Finite.to_countable
    small' := by rintro (_ | _ | _ | _) <;> exact Finite.to_countable
    one := by
      rintro (_ | _ | _ | ⟨_, _ | _, _⟩) z z' h h' e
      exacts [body_inj h h' e, ofView_inj h.1 h'.1 e, ofList_inj e, ofList_inj e, ofView_inj h.1 h'.1 e]
    apart := by
      rintro ⟨_ | _ | _ | ⟨_, _ | _, _⟩, z⟩ ⟨_ | _ | _ | ⟨_, _ | _, _⟩, z'⟩ e <;> first | (cases e; rfl) | cases e | skip
      obtain ⟨_, _, _⟩ := z; obtain ⟨_, _, _⟩ := z'; cases e; rfl
    law := by
      rintro (_ | _ | _ | ⟨_, _ | _, _⟩) z
      exacts [PMF.map_id _, PMF.map_id _, PMF.map_id _, unif_map_equiv (G.same _).symm, unif_map_equiv (G.same _).symm] }

end MoulinTables.Run
