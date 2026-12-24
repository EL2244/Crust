import Ml87.Glaze.MoulinUnaided.Bytes.Kept
import Ml87.Glaze.MoulinUnaided.Bytes.Played
-- A copy of `MoulinUnaided.Bytes.Main`, cut to what is used here, with no constant changed.
/-! # The engine's running digest on bytes: the theorems -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Bytes
open Common Common.Channels Moulin.Engine Classical Function
variable {G : Setup} {Γ : Suite G} {B : Type} {W : Writing G B} {H : B → Piece}
attribute [local irreducible] ZMod openFrom

/-- Two formed histories with one digest have tails whose last inputs are written differently, with one value. -/
theorem walk (h : Name G ⊕ Piece × Common G → Piece) (bytes : ∀ y, h y = H (W.write (.inl y))) {s s'} (a : W.Named s) (b : W.Named s') :
    ∀ l l', Forms W s l → Forms W s' l' → (s, l) ≠ (s', l') → chain h s l = chain h s' l' → ∃ t ∈ l.tails, ∃ t' ∈ l'.tails,
      W.write (.inl (lastInput h s t)) ≠ W.write (.inl (lastInput h s' t')) ∧ h (lastInput h s t) = h (lastInput h s' t')
  | [], [], _, _, ne, same => ⟨[], by simp, [], by simp, fun e => ne (by rw [W.name _ _ a b e]), same⟩
  | [], c :: l, _, _, _, same => ⟨[], by simp, c :: l, by simp, W.label _ _, same⟩
  | c :: l, [], _, _, _, same => ⟨c :: l, by simp, [], by simp, (W.label _ _).symm, same⟩
  | c :: l, c' :: l', f, f', ne, same => by
    by_cases e : W.write (.inl (lastInput h s (c :: l))) = W.write (.inl (lastInput h s' (c' :: l')))
    swap; · exact ⟨c :: l, by simp, c' :: l', by simp, e, same⟩
    obtain ⟨t, m, t', m', r⟩ := walk h bytes a b l l' f.2 f'.2 (fun u => ne (by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj u
      rw [W.reply _ _ _ _ _ f.1 f'.1 e])) (W.digest _ _ e)
    exact ⟨t, by simp only [List.tails, List.mem_cons, m, or_true], t', by simp only [List.tails, List.mem_cons, m', or_true], r⟩
theorem Forms.tail {s} : ∀ {l t : List (Common G)}, Forms W s l → t ∈ l.tails → Forms W s t
  | [], _, f, m => by rw [List.mem_singleton.1 m]; trivial
  | _ :: _, _, f, m => (List.mem_cons.1 m).elim (· ▸ f) fun m => f.2.tail m
theorem chain_eq (h : Name G ⊕ Piece × Common G → Piece) (s l) : chain h s l = h (lastInput h s l) := by cases l <;> rfl
/-- An input that serves a formed input of a stream is a rest, or the last input of a formed history whose tails serve too. -/
theorem served {x y} (g : Good W Γ x) (m : Γ.Hashes y x) : (∃ r, y = .inr r) ∨ ∃ s l, W.Named s ∧ Forms W s l ∧
    y = .inl (lastInput (Γ.hash ∘ .inl) s l) ∧ ∀ t ∈ l.tails, Γ.Hashes (.inl (lastInput (Γ.hash ∘ .inl) s t)) x := by
  rcases x with ⟨e, i, j, d, v⟩ | ⟨s, _⟩
  · rcases m with ⟨l, m, rfl⟩ | ⟨r, _, rfl⟩
    · exact .inr ⟨_, l, g.1, g.2.tail m, rfl, fun t u => .inl ⟨t, (List.mem_tails ..).2 (((List.mem_tails ..).1 u).trans ((List.mem_tails ..).1 m)), rfl⟩⟩
    · exact .inl ⟨r, rfl⟩
  · exact .inr ⟨s, [], g, trivial, m, fun t u => by rw [List.mem_singleton.1 u]; rfl⟩
theorem clash (bytes : Γ.hash = H ∘ W.write) {x x' y y'} (g : Good W Γ x) (g' : Good W Γ x') (m : Γ.Hashes y x) (m' : Γ.Hashes y' x') (ne : y ≠ y')
    (same : Γ.hash y = Γ.hash y') : ∃ z z', Γ.Hashes z x ∧ Γ.Hashes z' x' ∧ W.write z ≠ W.write z' ∧ H (W.write z) = H (W.write z') := by
  by_cases e : W.write y = W.write y'
  swap; · exact ⟨y, y', m, m', e, by rwa [bytes] at same⟩
  rcases served g m with ⟨r, rfl⟩ | ⟨s, l, a, f, rfl, tl⟩
  · exact absurd (W.rest _ _ e).symm ne
  rcases served g' m' with ⟨r, rfl⟩ | ⟨s', l', a', f', rfl, tl'⟩
  · exact absurd (W.rest _ _ e.symm) ne
  obtain ⟨t, u, t', u', r⟩ := walk (H := H) (Γ.hash ∘ .inl) (fun _ => by rw [bytes]; rfl) a a' l l' f f'
    (fun c => ne (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj c; rfl)) (by rw [chain_eq, chain_eq]; exact same)
  exact ⟨_, _, tl t u, tl' t' u', r.1, by simpa only [bytes, comp_apply] using r.2⟩

theorem hash_le {F : Face G} {α : Type} {K : After F α} {D : Open K Γ Prop} (bytes : Γ.hash = H ∘ W.write) (h : Safe (Asked W Γ) D fun _ => True) :
    collision (.random K.ν) (fun y => pure (Γ.hash y)) (toHash K D) ≤ collision (.random K.ν) (fun b => pure (H b)) (toBytes W H K D) := by
  have safe : ∀ r ∈ ((Env.random K.ν).law (D.serve (keeps fun _ => unif _) fun _ => none)).support, ∀ x, r.2 x ≠ none → Good W Γ x.2 :=
    (h.keeps fun _ => unif _).law (.random K.ν)
  unfold toHash toBytes
  generalize D.serve (keeps fun _ => unif _) (fun _ => none) = p at safe ⊢
  refine (collision_bind _ Γ.hash p _).trans_le ((Env.pr_mono_map _ _ fun r m u => ?_).trans_eq (collision_bind _ H p _).symm)
  obtain ⟨⟨y, y'⟩, ⟨x, t, a⟩, ⟨x', t', a'⟩, ne, same⟩ := found u.1
  obtain ⟨z, z', b, b', e⟩ := clash bytes (safe r m x t) (safe r m x' t') a a' ne same
  exact (chosen (p := fun p : B × B => (∃ y x, r.2 x ≠ none ∧ Γ.Hashes y x.2 ∧ p.1 = W.write y) ∧ (∃ y x, r.2 x ≠ none ∧ Γ.Hashes y x.2 ∧ p.2 = W.write y) ∧
    p.1 ≠ p.2 ∧ H p.1 = H p.2) _ ⟨(W.write z, W.write z'), ⟨z, x, t, b, rfl⟩, ⟨z', x', t', b', rfl⟩, e⟩).2.2

theorem onBytes : OnBytes := fun _ _ _ _ _ _ _ _ _ _ _ _ bytes start sp => hash_le bytes (safe_openFrom start sp)
end MoulinUnaided.EngineWire.Bytes
