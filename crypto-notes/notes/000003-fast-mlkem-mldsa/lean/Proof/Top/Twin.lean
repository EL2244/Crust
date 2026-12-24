import Proof.Top.Calm
/-! # Two runs of a tree with the same leakage -/
namespace PQ.Top
open NistP.Edge

def seenAt (M : List Nat → Meaning) (tag : List Nat) (ins : List In) (σ i : List Bytes) : Obs :=
  ((M tag).seen i, (ins.zip (M tag).sig.inWord).map (In.view σ))

/-- Two runs, under the contracts `M` and `M'`, take the same path, leak the same, and end with values related by `Ψ`. -/
def Twin (M M' : List Nat → Meaning) : Tree → List Bytes → List Bytes → (Nat → List Bytes → List Bytes → Prop) → Prop
  | .leaf c vals, σ, τ, Ψ => Ψ c (vals.map (·.bytes σ)) (vals.map (·.bytes τ))
  | .call tag ins rest, σ, τ, Ψ => ∀ i j, Ins σ ins i → Ins τ ins j → seenAt M tag ins σ i = seenAt M' tag ins τ j ∧
      ∀ o u, (M tag).post i o → o.map (·.length) = (M tag).sig.outSizes → (M' tag).post j u → u.map (·.length) = (M' tag).sig.outSizes →
        Twin M M' rest (σ ++ o) (τ ++ u) Ψ
  | .bin o t a b rest, σ, τ, Ψ => ∀ r u, o.eval t (a.nat σ) (b.nat σ) = some r → r < 2 ^ 64 → o.eval t (a.nat τ) (b.nat τ) = some u →
      u < 2 ^ 64 → (compares o = true → r = u) ∧ Twin M M' rest (σ ++ [word r]) (τ ++ [word u]) Ψ
  | .cast s t a rest, σ, τ, Ψ => Twin M M' rest (σ ++ [word (t.pat (s.val (a.nat σ)))]) (τ ++ [word (t.pat (s.val (a.nat τ)))]) Ψ
  | .test c yes no, σ, τ, Ψ => (c.nat σ = 0 ↔ c.nat τ = 0) ∧ if c.nat σ = 0 then Twin M M' no σ τ Ψ else Twin M M' yes σ τ Ψ
  | .upTo ix bound rest, σ, τ, Ψ => ix.nat σ ≤ bound → ix.nat τ ≤ bound → Twin M M' rest σ τ Ψ
  | .sub t rest, σ, τ, Ψ => Twin M M' t σ τ fun _ v w => Twin M M' rest (σ ++ v) (τ ++ w) Ψ
  | .most code t rest, σ, τ, Ψ => Twin M M' t σ τ fun c v w => if c = code then Twin M M' rest (σ ++ v) (τ ++ w) Ψ else Ψ c v w
  | .loop code init body, σ, τ, Ψ => ∃ J : List Bytes → List Bytes → Prop, J (init.map (·.bytes σ)) (init.map (·.bytes τ)) ∧
      ∀ φ ψ, J φ ψ → Twin M M' body (σ ++ φ) (τ ++ ψ) fun c v w => if c = code then J v w else Ψ c v w
  | .stuck _, _, _, _ => True

abbrev Stop := Option (Nat × List Bytes)

/-- A run, or a prefix of one; inside a loop, from the values of an iteration. -/
inductive Path (M : List Nat → Meaning) : Tree → Option (List Bytes) → List Bytes → List Obs → Stop → Prop
  | stop {T φ σ} : Path M T φ σ [] none
  | leaf {c vals σ} : Path M (.leaf c vals) none σ [] (some (c, vals.map (·.bytes σ)))
  | called {tag ins rest σ i} : Ins σ ins i → Path M (.call tag ins rest) none σ [seenAt M tag ins σ i] none
  | call {tag ins rest σ i o l e} : Ins σ ins i → (M tag).post i o → o.map (·.length) = (M tag).sig.outSizes →
      Path M rest none (σ ++ o) l e → Path M (.call tag ins rest) none σ (seenAt M tag ins σ i :: l) e
  | bin {o t a b rest σ r l e} : o.eval t (a.nat σ) (b.nat σ) = some r → r < 2 ^ 64 → Path M rest none (σ ++ [word r]) l e →
      Path M (.bin o t a b rest) none σ (([], if compares o then [r] else []) :: l) e
  | cast {s t a rest σ l e} : Path M rest none (σ ++ [word (t.pat (s.val (a.nat σ)))]) l e → Path M (.cast s t a rest) none σ l e
  | no {c yes no σ l e} : c.nat σ = 0 → Path M no none σ l e → Path M (.test c yes no) none σ (([], [0]) :: l) e
  | yes {c yes no σ l e} : c.nat σ ≠ 0 → Path M yes none σ l e → Path M (.test c yes no) none σ (([], [1]) :: l) e
  | upTo {ix bound rest σ l e} : ix.nat σ ≤ bound → Path M rest none σ l e → Path M (.upTo ix bound rest) none σ l e
  | inSub {t rest σ l} : Path M t none σ l none → Path M (.sub t rest) none σ l none
  | sub {t rest σ l c v l' e} : Path M t none σ l (some (c, v)) → Path M rest none (σ ++ v) l' e → Path M (.sub t rest) none σ (l ++ l') e
  | inMost {code t rest σ l e} : Path M t none σ l e → (∀ v, e ≠ some (code, v)) → Path M (.most code t rest) none σ l e
  | most {code t rest σ l v l' e} : Path M t none σ l (some (code, v)) → Path M rest none (σ ++ v) l' e →
      Path M (.most code t rest) none σ (l ++ l') e
  | enter {code init body σ l e} : Path M (.loop code init body) (some (init.map (·.bytes σ))) σ l e → Path M (.loop code init body) none σ l e
  | last {code init body φ σ l e} : Path M body none (σ ++ φ) l e → (∀ v, e ≠ some (code, v)) → Path M (.loop code init body) (some φ) σ l e
  | round {code init body φ σ l v l' e} : Path M body none (σ ++ φ) l (some (code, v)) → Path M (.loop code init body) (some v) σ l' e →
      Path M (.loop code init body) (some φ) σ (l ++ l') e

variable {M M' : List Nat → Meaning}

def Alike (Ψ : Nat → List Bytes → List Bytes → Prop) (l : List Obs) (e : Stop) (l' : List Obs) (e' : Stop) : Prop :=
  match e, e' with
  | none, none => l <+: l' ∨ l' <+: l
  | none, some _ => l <+: l'
  | some _, none => l' <+: l
  | some a, some b => l = l' ∧ a.1 = b.1 ∧ Ψ a.1 a.2 b.2

theorem Alike.nil {Ψ l e} : Alike Ψ [] none l e := by cases e <;> simp [Alike]
theorem Alike.nil' {Ψ l e} : Alike Ψ l e [] none := by cases e <;> simp [Alike]
theorem Alike.app {Ψ l e l' e'} (k : List Obs) (h : Alike Ψ l e l' e') : Alike Ψ (k ++ l) e (k ++ l') e' := by
  cases e <;> cases e' <;> simpa [Alike] using h
theorem Alike.cons {Ψ l e l' e' x} (h : Alike Ψ l e l' e') : Alike Ψ (x :: l) e (x :: l') e' := h.app [x]
theorem Alike.left {Ψ l l'} (h : l <+: l') (k e) : Alike Ψ l none (l' ++ k) e := by
  have := h.trans (List.prefix_append l' k)
  cases e; exact .inl this; exact this
theorem Alike.right {Ψ l l'} (h : l' <+: l) (k e) : Alike Ψ (l ++ k) e l' none := by
  have := h.trans (List.prefix_append l k)
  cases e; exact .inr this; exact this

/-- Both runs leave a subtree by a leaf with another code. -/
theorem Alike.other {Ψ code} {A : List Bytes → List Bytes → Prop} {l e l' e'}
    (h : Alike (fun c v w => if c = code then A v w else Ψ c v w) l e l' e') (n : ∀ v, e ≠ some (code, v)) : Alike Ψ l e l' e' := by
  rcases e with _ | ⟨c, v⟩ <;> rcases e' with _ | _ <;> try exact h
  have : c ≠ code := fun e => n v (e ▸ rfl)
  exact ⟨h.1, h.2.1, by simpa [this] using h.2.2⟩

def TwinAt (M M' : List Nat → Meaning) (T : Tree) (φ ψ : Option (List Bytes)) (σ τ : List Bytes) (Ψ : Nat → List Bytes → List Bytes → Prop) : Prop :=
  match φ, ψ, T with
  | none, none, T => Twin M M' T σ τ Ψ
  | some φ, some ψ, .loop code _ body => ∃ J : List Bytes → List Bytes → Prop, J φ ψ ∧
      ∀ φ ψ, J φ ψ → Twin M M' body (σ ++ φ) (τ ++ ψ) fun c v w => if c = code then J v w else Ψ c v w
  | _, _, _ => False

theorem Path.alike {T φ σ l e} (p : Path M T φ σ l e) : ∀ {ψ τ l' e' Ψ}, TwinAt M M' T φ ψ σ τ Ψ → Path M' T ψ τ l' e' → Alike Ψ l e l' e' := by
  induction p with
  | stop => exact fun _ _ => .nil
  | leaf => intro ψ _ _ _ _ h q; cases q with
    | stop => exact .nil'
    | leaf => exact ⟨rfl, rfl, h⟩
  | called i => intro ψ _ _ _ _ h q; cases q with
    | stop => exact .nil'
    | called j => rw [(h _ _ i j).1]; exact .cons .nil
    | call j => rw [(h _ _ i j).1]; exact .cons .nil
  | call i a b _ ih => intro ψ _ _ _ _ h q; cases q with
    | stop => exact .nil'
    | called j => rw [(h _ _ i j).1]; exact .cons .nil'
    | call j c d q => rw [(h _ _ i j).1]; exact .cons (ih (ψ := none) ((h _ _ i j).2 _ _ a b c d) q)
  | bin a b _ ih => intro ψ _ _ _ _ h q; cases q with
    | stop => exact .nil'
    | bin c d q =>
      have := h _ _ a b c d
      split
      · rw [← this.1 ‹_›]; exact .cons (ih (ψ := none) this.2 q)
      · exact .cons (ih (ψ := none) this.2 q)
  | cast _ ih => intro ψ _ _ _ _ h q; cases q with
    | stop => exact .nil'
    | cast q => exact ih (ψ := none) h q
  | no a _ ih => intro ψ _ _ _ _ h q; cases q with
    | stop => exact .nil'
    | no b q => exact .cons (ih (ψ := none) (by simpa [a, TwinAt] using h.2) q)
    | yes b q => exact absurd (h.1.1 a) b
  | yes a _ ih => intro ψ _ _ _ _ h q; cases q with
    | stop => exact .nil'
    | no b q => exact absurd (h.1.2 b) a
    | yes b q => exact .cons (ih (ψ := none) (by simpa [a, TwinAt] using h.2) q)
  | upTo a _ ih => intro ψ _ _ _ _ h q; cases q with
    | stop => exact .nil'
    | upTo b q => exact ih (ψ := none) (h a b) q
  | inSub _ ih => intro ψ _ _ _ _ h q; cases q with
    | stop => exact .nil'
    | inSub q => exact (ih (ψ := none) h q :)
    | sub q => exact .left (ih (ψ := none) h q) _ _
  | sub _ _ i1 i2 => intro ψ _ _ _ _ h q; cases q with
    | stop => exact .nil'
    | inSub q => exact .right (i1 (ψ := none) h q) _ _
    | sub q q' => obtain ⟨rfl, -, k⟩ := i1 (ψ := none) h q; exact .app _ (i2 (ψ := none) k q')
  | @inMost _ _ _ _ _ e _ n ih => intro ψ _ _ _ _ h q; cases q with
    | stop => exact .nil'
    | inMost q => exact (ih (ψ := none) h q).other n
    | most q =>
      have := ih (ψ := none) h q
      rcases e with _ | ⟨c, v⟩
      · exact .left this _ _
      · cases this.2.1; exact absurd rfl (n v)
  | most _ _ i1 i2 => intro ψ _ _ e' _ h q; cases q with
    | stop => exact .nil'
    | inMost q n =>
      have := i1 (ψ := none) h q
      rcases e' with _ | ⟨c, v⟩
      · exact .right this _ _
      · cases this.2.1; exact absurd rfl (n v)
    | most q q' => obtain ⟨rfl, -, k⟩ := i1 (ψ := none) h q; exact .app _ (i2 (ψ := none) (by simpa [TwinAt] using k) q')
  | enter _ ih => intro ψ _ _ _ _ h q; cases q with
    | stop => exact .nil'
    | enter q => exact ih (ψ := some _) h q
    | last | round => exact h.elim
  | @last _ _ _ _ _ _ e _ n ih => intro ψ _ _ _ _ h q; cases q with
    | stop => exact .nil'
    | enter => exact h.elim
    | last q => obtain ⟨J, j, h⟩ := h; exact (ih (ψ := none) (h _ _ j) q).other n
    | round q =>
      obtain ⟨J, j, h⟩ := h
      have := ih (ψ := none) (h _ _ j) q
      rcases e with _ | ⟨c, v⟩
      · exact .left this _ _
      · cases this.2.1; exact absurd rfl (n v)
  | round _ _ i1 i2 => intro ψ _ _ e' _ h q; cases q with
    | stop => exact .nil'
    | enter => exact h.elim
    | last q n =>
      obtain ⟨J, j, h⟩ := h
      have := i1 (ψ := none) (h _ _ j) q
      rcases e' with _ | ⟨c, v⟩
      · exact .right this _ _
      · cases this.2.1; exact absurd rfl (n v)
    | round q q' =>
      obtain ⟨J, j, h⟩ := h
      obtain ⟨rfl, -, k⟩ := i1 (ψ := none) (h _ _ j) q
      exact .app _ (i2 (ψ := some _) ⟨J, by simpa using k, h⟩ q')

/-- `f` lists the observations of these runs from position `p` on. -/
def Lists (f : Nat → Obs) (p : Nat) (Q : List Obs → Stop → Prop) : Prop := ∀ l e, Q l e → ∀ i x, l[i]? = some x → f (p + i) = x

theorem Lists.after {f p Q Q'} (h : Lists f p Q) (k : List Obs) (a : ∀ l e, Q' l e → ∃ e', Q (k ++ l) e') : Lists f (p + k.length) Q' :=
  fun l e q i x hx => by
    obtain ⟨e', q⟩ := a l e q
    rw [Nat.add_assoc]; exact h _ _ q _ x (by simpa [List.getElem?_append_right] using hx)

theorem Lists.sees {f p Q x} (h : Lists f p Q) (a : Q [x] none) : Sees (some f) p x := fun _ e => by cases e; exact h _ _ a 0 x rfl

theorem Good.calm_of {f T} : ∀ {σ p} {Φ : Nat → List Bytes → Prop}, Good M T σ Φ → Lists f p (Path M T none σ) →
    Calm M (some f) T σ p fun c v q => Φ c v ∧ ∃ l, Path M T none σ l (some (c, v)) ∧ q = p + l.length := by
  induction T with
  | leaf => exact fun h _ => ⟨h, [], .leaf, rfl⟩
  | call _ _ _ ih =>
    refine fun h s i hi => ⟨(h i hi).1, s.sees (.called hi), fun o a b => ?_⟩
    exact (ih ((h i hi).2 o a b) (s.after [_] fun _ _ q => ⟨_, .call hi a b q⟩)).mono fun _ _ _ ⟨x, l, q, e⟩ =>
      ⟨x, _, .call hi a b q, by simp [e]; omega⟩
  | bin _ _ _ _ _ ih =>
    refine fun h s r a b => ⟨fun c => by simpa [c] using s.sees (.bin a b .stop), ?_⟩
    exact (ih (h r a b) (s.after [_] fun _ _ q => ⟨_, .bin a b q⟩)).mono fun _ _ _ ⟨x, l, q, e⟩ => ⟨x, _, .bin a b q, by simp [e]; omega⟩
  | cast _ _ _ _ ih => exact fun h s => (ih h fun _ _ q => s _ _ (.cast q)).mono fun _ _ _ ⟨x, l, q, e⟩ => ⟨x, l, .cast q, e⟩
  | test c _ _ i1 i2 =>
    intro σ _ _ h s; simp only [Calm, Good] at h ⊢
    by_cases z : c.nat σ = 0 <;> simp only [z, ite_true, ite_false] at h ⊢
    · exact ⟨s.sees (.no z .stop), (i2 h (s.after [_] fun _ _ q => ⟨_, .no z q⟩)).mono fun _ _ _ ⟨x, l, q, e⟩ =>
        ⟨x, _, .no z q, by simp [e]; omega⟩⟩
    · exact ⟨s.sees (.yes z .stop), (i1 h (s.after [_] fun _ _ q => ⟨_, .yes z q⟩)).mono fun _ _ _ ⟨x, l, q, e⟩ =>
        ⟨x, _, .yes z q, by simp [e]; omega⟩⟩
  | upTo _ _ _ ih => exact fun h s => ⟨h.1, (ih h.2 fun _ _ q => s _ _ (.upTo h.1 q)).mono fun _ _ _ ⟨x, l, q, e⟩ => ⟨x, l, .upTo h.1 q, e⟩⟩
  | sub t _ i1 i2 =>
    intro σ p _ h s
    have s1 : Lists f p (Path M t none σ) := fun l e q => by
      rcases e with _ | ⟨c, v⟩
      · exact s _ _ (.inSub q)
      · simpa using s _ _ (.sub q .stop)
    refine (i1 h s1).mono fun _ _ _ ⟨x, l, q, e⟩ => e ▸ (i2 x (s.after l fun _ _ q' => ⟨_, .sub q q'⟩)).mono fun _ _ _ ⟨x, l', q', e⟩ =>
      ⟨x, _, .sub q q', by simp [e]; omega⟩
  | most code t _ i1 i2 =>
    intro σ p _ h s
    have s1 : Lists f p (Path M t none σ) := fun l e q => by
      by_cases n : ∀ v, e ≠ some (code, v)
      · exact s _ _ (.inMost q n)
      · obtain ⟨v, rfl⟩ : ∃ v, e = some (code, v) := by simpa using n
        simpa using s _ _ (.most q .stop)
    refine (i1 h s1).mono fun c _ _ ⟨x, l, q, e⟩ => ?_
    by_cases z : c = code <;> simp only [z, ite_true, ite_false] at x ⊢
    · subst z
      exact e ▸ (i2 x (s.after l fun _ _ q' => ⟨_, .most q q'⟩)).mono fun _ _ _ ⟨x, l', q', e⟩ => ⟨x, _, .most q q', by simp [e]; omega⟩
    · exact ⟨x, l, .inMost q (by simp [z]), e⟩
  | loop code init body ih =>
    rintro σ p _ ⟨I, k, h0, h⟩ s
    refine ⟨fun φ k q => I φ k ∧ ∃ l, q = p + l.length ∧ ∀ l' e, Path M (.loop code init body) (some φ) σ l' e →
      Path M (.loop code init body) none σ (l ++ l') e, k, ⟨h0, [], rfl, fun _ _ => .enter⟩, ?_⟩
    rintro φ k _ ⟨i, l0, rfl, r⟩
    have s1 : Lists f (p + l0.length) (Path M body none (σ ++ φ)) := s.after l0 fun l e q => by
      by_cases n : ∀ v, e ≠ some (code, v)
      · exact ⟨_, r _ _ (.last q n)⟩
      · obtain ⟨v, rfl⟩ : ∃ v, e = some (code, v) := by simpa using n
        exact ⟨_, by simpa using r _ _ (.round q .stop)⟩
    refine (ih (h φ k i) s1).mono fun c v _ ⟨x, l, q, e⟩ => ?_
    by_cases z : c = code <;> simp only [z, ite_true, ite_false] at x ⊢
    · subst z
      obtain ⟨k', lt, x⟩ := x
      exact ⟨k', lt, x, l0 ++ l, by simp [e]; omega, fun l' e' q' => by rw [List.append_assoc]; exact r _ _ (.round q q')⟩
    · exact ⟨x, l0 ++ l, r _ _ (.last q (by simp [z])), by simp [e]; omega⟩
  | stuck => exact fun h _ => h.elim

/-- If any two runs, in any two worlds, from inputs with the same `look` satisfy `Twin`, the observations are a function of `look`. -/
theorem calm_of_twin {T} {ι α : Type} (M : ι → List Nat → Meaning) (C : ι → List Bytes → Prop) (look : ι → List Bytes → α)
    (h : ∀ w w' σ τ, C w σ → C w' τ → look w σ = look w' τ → Twin (M w) (M w') T σ τ fun _ _ _ => True) :
    ∃ ω : α → Nat → Obs, ∀ w σ Φ, C w σ → Good (M w) T σ Φ → Calm (M w) (some (ω (look w σ))) T σ 0 fun c v _ => Φ c v := by
  classical
  let S (a : α) (i : Nat) (x : Obs) := ∃ w σ l e, C w σ ∧ look w σ = a ∧ Path (M w) T none σ l e ∧ l[i]? = some x
  refine ⟨fun a i => if e : ∃ x, S a i x then e.choose else ([], []), fun w σ Φ c g => (g.calm_of fun l e q i x hx => ?_).mono fun _ _ _ h => h.1⟩
  have ex : ∃ x, S (look w σ) i x := ⟨x, w, σ, l, e, c, rfl, q, hx⟩
  simp only [Nat.zero_add, ex, dite_true]
  obtain ⟨w', τ, l', e', c', same, q', hy⟩ := ex.choose_spec
  have a := q.alike (ψ := none) (h w w' σ τ c c' same.symm) q'
  have : l <+: l' ∨ l' <+: l := by
    rcases e with _ | _ <;> rcases e' with _ | _
    · exact a
    · exact .inl a
    · exact .inr a
    · exact .inl (a.1 ▸ List.prefix_rfl)
  rcases this with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1, hx] at hy; exact (Option.some.inj hy).symm
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1, hy] at hx; exact Option.some.inj hx

end PQ.Top
