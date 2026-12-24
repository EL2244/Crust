import Proof.Sharing
namespace Upgrade.Sharing
variable {sha : Bytes → Digest} {verify : Key → Digest → Bytes → Prop} {E : Curve} {sites : List (Site E)} {tx tx' : Tx}

theorem Variant.describes (V : Variant sites tx tx') {d i} (h : Describes d tx' i) : Describes d tx i := by
  obtain ⟨f, v, l, x', e', a, o, o', p⟩ := h
  have e₁ := congrArg (·[i]?) V.ins
  have e₂ := congrArg (·[i]?) V.leaves
  simp only [List.getElem?_map, Option.mem_def.1 e', Option.map_some] at e₁ e₂
  cases e : tx.ins[i]? with
  | none => simp [e] at e₁
  | some x =>
    simp only [e, Option.map_some, Option.some.injEq] at e₁ e₂
    exact ⟨f, v.trans V.version, l.trans V.locktime, x, e, V.ins ▸ e₁ ▸ a, V.outs ▸ o, V.outs ▸ o', e₂ ▸ p⟩

/-- A description names its input. -/
theorem Describes.input (n : (tx.ins.map (·.outpoint)).Nodup) {d i j} (h : Describes d tx i) (h' : Describes d tx j) :
    i = j := by
  obtain ⟨-, -, -, x, e, a, -⟩ := h
  obtain ⟨-, -, -, y, e', a', -⟩ := h'
  cases k : d.ins with
  | inl l => rw [k] at a a'; exact a.2.symm.trans a'.2
  | inr p =>
    rw [k] at a a'
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
    obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.1 e'
    refine (n.getElem_inj_iff (hi := by simpa) (hj := by simpa)).1 ?_
    simpa using congrArg Prevout.outpoint (a.symm.trans a')

theorem Opens.head {e ρ rest} (h : Opens e ρ rest) : ∃ k, e.head? = some k ∧ flags k = record :=
  let ⟨_, _, k, _, f, e⟩ := h; ⟨k, by simp [e, Record.bytes], f⟩

theorem sigs_eq {I : Issued E} (once : ∀ k m σ σ', I.ec k m σ → I.ec k m σ' → σ = σ') {m} : ∀ {ks a b},
    List.Forall₂ (fun k σ => I.ec k m σ) ks a → List.Forall₂ (fun k σ => I.ec k m σ) ks b → a = b
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h t, .cons h' t' => by rw [once _ _ _ _ h h', sigs_eq once t t']

theorem exists_sig {α β} {r : α → β → Prop} {k} : ∀ {ks a}, List.Forall₂ r ks a → k ∈ ks → ∃ σ, r k σ
  | _, _, .cons h _, .head _ => ⟨_, h⟩
  | _, _, .cons _ t, .tail _ m => exists_sig t m

theorem desc_hashed {K d p} : d.hashed sha ⊆ checkHashed sha K d p := by
  cases p <;> simp +contextual [checkHashed, List.subset_def]

/-- An argument, by the form that its flags give it. -/
theorem Presents.form {arg p k} (h : Presents tx arg p) (e : arg.head? = some k) :
    flags k = 0 ∧ (∃ σ, p = .inl σ ∧ arg = k :: σ) ∨ flags k = record ∧ (∃ ρ, p = .inr ρ ∧ arg = ρ.bytes k) ∨
    flags k = reference ∧ ∃ ρ s, p = .inr ρ ∧ arg = k :: s ∧ s.length = 4 ∧
      ∃ e ∈ tx.element (num (s.take 2)) (num (s.drop 2)), ∃ rest, Opens e ρ rest := by
  obtain _ | ⟨k', s⟩ := arg
  · cases e
  obtain rfl : k' = k := by simpa using e
  rcases p with σ | ρ
  · exact .inl ⟨h.1, σ, rfl, by rw [h.2]⟩
  rcases h with ⟨-, -, k, -, f, e⟩ | ⟨f, h⟩
  · obtain rfl : k' = k := (List.cons.inj e).1
    exact .inr (.inl ⟨f, ρ, rfl, by simpa using e⟩)
  · exact .inr (.inr ⟨f, ρ, s, rfl, rfl, h⟩)

structure Careful (sha verify) (sites : List (Site E)) (tx read I) : Prop extends Signed sha verify sites tx read I where
  once : Once I
  used : Used sites tx read I
  single : Single sites tx read
  separated : Separated sha sites tx read I

variable {read read' : Site E → Reading} {I : Issued E} (H : Careful sha verify sites tx read I) (V : Variant sites tx tx')
  (P : ∀ s ∈ sites, s.Passes sha verify tx' (read' s)) (G : ∀ s ∈ sites, s.Genuine sha I (read' s))
  (C : Clear sha (allHashed sha sites read read' I))
include H V P G C

/-- A site keeps its description, what it presents and its elliptic-curve signatures. -/
theorem same_reading {s} (m : s ∈ sites) :
    (read' s).d = (read s).d ∧ (read' s).p = (read s).p ∧ (read' s).ecSigs = (read s).ecSigs := by
  obtain ⟨⟨⟨K', r', σ'⟩, m', rfl, e'⟩, g'⟩ := G s m
  obtain ⟨p, ⟨⟨K, r, σ⟩, m₀, k, e⟩, g⟩ := H.passes s m
  obtain rfl : K = s.K := k
  have sub : ∀ {x} (_ : x ∈ I.shrincs), x.2.1.hashed sha x.1 ⊆ allHashed sha sites read read' I :=
    fun a _ b => List.mem_append_right _ (List.mem_flatMap.2 ⟨_, a, b⟩)
  obtain ⟨a', b'⟩ := supplied C (c := s.check tx' (read' s)) (P s m).2.2.1 (H.fits _ m')
    (fun _ b => List.mem_append_left _ (List.mem_flatMap.2 ⟨s, m, List.mem_append_right _ b⟩)) (sub m') (congrArg Prod.fst e')
  obtain ⟨a, b⟩ := supplied C (c := s.check tx (read s)) p.2.2.1 (H.fits _ m₀)
    (fun _ b => List.mem_append_left _ (List.mem_flatMap.2 ⟨s, m, List.mem_append_left _ b⟩)) (sub m₀) (congrArg Prod.fst e)
  have D := V.describes (P s m).2.2.1.1
  have d : (read' s).d = (read s).d := by
    rcases H.separated s m with alone | ⟨κ, mκ, only⟩
    · obtain ⟨s₀, m₁, k, d⟩ := H.used _ m' _ a' _ D
      have p₀ := (H.passes s₀ m₁).1
      obtain rfl : s₀ = s := alone _ m₁ (Describes.input (d := (read s₀).d) H.inputs p₀.2.2.1.1 (by rw [d]; exact D)) k
        (p₀.2.1.symm.trans (by rw [d]; exact (P s m).2.1))
      exact d.symm
    · obtain ⟨x, hx⟩ := exists_sig g' mκ
      exact sighash_inj C D.1 p.2.2.1.1.1
        (fun _ b => List.mem_append_left _ (List.mem_flatMap.2 ⟨s, m, List.mem_append_right _ (desc_hashed b)⟩))
        (fun _ b => List.mem_append_left _ (List.mem_flatMap.2 ⟨s, m, List.mem_append_left _ (desc_hashed b)⟩))
        (only _ x D (P s m).2.1 hx)
  obtain ⟨rfl, rfl⟩ : r' = r ∧ σ' = σ := by simpa using H.once.1 _ m' _ m₀ rfl (read s).d (by rw [← d]; exact a') a
  refine ⟨d, ?_, sigs_eq H.once.2 (d ▸ g') g⟩
  have A' := (P s m).2.2.1.2.2.2
  have A := p.2.2.1.2.2.2
  have e' := congrArg Prod.snd e'
  have e := congrArg Prod.snd e
  generalize (read' s).p = q' at *
  generalize (read s).p = q at *
  rcases q' with x' | ⟨κ', l', x'⟩ <;> rcases q with x | ⟨κ, l, x⟩
  · exact congrArg _ (e'.symm.trans e)
  · obtain ⟨_, b, -⟩ := b; cases b'.symm.trans b
  · obtain ⟨_, b', -⟩ := b'; cases b'.symm.trans b
  · obtain ⟨_, rfl, b'⟩ := b'
    obtain ⟨_, ⟨⟩, b⟩ := b
    obtain rfl : κ' = κ := A'.1.trans A.1.symm
    obtain rfl : l' = l := b'.trans b.symm
    obtain rfl : x' = x := e'.symm.trans e
    rfl

theorem same_site {s} (m : s ∈ sites) : s.argument tx' = s.argument tx := by
  have main : ∀ s ∈ sites, (flags (read s).d.kind = reference → (read' s).arg = (read s).arg) →
      s.argument tx' = s.argument tx := fun s m r => by
    obtain ⟨d, p, e⟩ := same_reading H V P G C m
    obtain ⟨a', -, ⟨-, h', q', -⟩, -⟩ := P s m
    obtain ⟨a, -, ⟨-, h, q, -⟩, -⟩ := (H.passes s m).1
    rw [a', a, e]; congr 2
    simp only [Site.check, d, p] at h h' q q'
    rcases q.form h with ⟨f, x, y, z⟩ | ⟨f, x, y, z⟩ | ⟨f, -⟩ <;> [skip; skip; exact r f] <;>
      rcases q'.form h' with ⟨f', x', y', z'⟩ | ⟨f', x', y', z'⟩ | ⟨f', -⟩ <;>
      first | exact absurd (f.symm.trans f') (by decide) | (cases y.symm.trans y'; rw [z, z'])
  refine main s m fun f => ?_
  obtain ⟨d, p, -⟩ := same_reading H V P G C m
  obtain ⟨-, -, ⟨-, h', q', -⟩, -⟩ := P s m
  obtain ⟨-, -, ⟨-, h, q, -⟩, -⟩ := (H.passes s m).1
  simp only [Site.check, d, p] at h h' q q'
  rcases q.form h with ⟨f₀, -⟩ | ⟨f₀, -⟩ | ⟨-, ρ, x, y, z, l, e, k, rest, o⟩
  · exact absurd (f.symm.trans f₀) (by decide)
  · exact absurd (f.symm.trans f₀) (by decide)
  rcases q'.form h' with ⟨f₀, -⟩ | ⟨f₀, -⟩ | ⟨-, ρ', x', y', z', l', e', k', rest', o'⟩
  · exact absurd (f.symm.trans f₀) (by decide)
  · exact absurd (f.symm.trans f₀) (by decide)
  cases y.symm.trans y'
  have : tx'.element (num (x'.take 2)) (num (x'.drop 2)) = tx.element (num (x'.take 2)) (num (x'.drop 2)) := by
    rcases V.elements _ _ with e | ⟨s₁, m₁, a, b⟩
    · exact e
    have at₁ : ∀ t : Tx, t.element (num (x'.take 2)) (num (x'.drop 2)) = s₁.argument t := fun t => by
      rw [Site.argument, a, b]; rfl
    simp only [at₁] at k' ⊢
    refine main s₁ m₁ fun f₁ => ?_
    obtain ⟨κ, u, v⟩ := o'.head
    obtain ⟨a', -, ⟨-, h₁, -⟩, -⟩ := P s₁ m₁
    obtain rfl : _ = e' := Option.some.inj (a'.symm.trans k')
    simp only [Site.check, (same_reading H V P G C m₁).1] at h₁
    obtain rfl : (read s₁).d.kind = κ := by simpa [h₁] using u
    exact absurd (f₁.symm.trans v) (by decide)
  obtain ⟨a, b⟩ := H.single s m ρ y _ _ _ _ _ _ e' (this ▸ k') e k o' o
  rw [z, z', ← List.take_append_drop 2 x, ← List.take_append_drop 2 x', ← le_num (x.take 2), ← le_num (x.drop 2),
    ← le_num (x'.take 2), ← le_num (x'.drop 2), a, b]
  simp [l, l']

theorem same_tx : tx' = tx := by
  have el : ∀ i k, tx'.element i k = tx.element i k := fun i k =>
    (V.elements i k).elim id fun ⟨s, m, a, b⟩ => by simpa [Site.argument, a, b] using same_site H V P G C m
  have : tx'.ins = tx.ins := List.ext_getElem? fun i => by
    have e := congrArg (·[i]?) V.ins
    have el := el i
    simp only [List.getElem?_map, Tx.element] at e el
    rcases a : tx'.ins[i]? with _ | ⟨p', w'⟩ <;> rcases b : tx.ins[i]? with _ | ⟨p, w⟩ <;> simp [a, b] at e el ⊢
    exact ⟨e, List.ext_getElem? el⟩
  obtain ⟨v, l, o, -⟩ := V
  cases tx; cases tx'; simp_all

omit G C in
theorem rigid : tx' = tx ∨ (∃ s ∈ sites, ¬ s.Genuine sha I (read' s)) ∨
    ∃ x y, collision sha (allHashed sha sites read read' I) = some (x, y) ∧ x ≠ y ∧ sha x = sha y := by
  by_cases G : ∀ s ∈ sites, s.Genuine sha I (read' s)
  · exact (clear_or _).elim (fun C => .inl (same_tx H V P G C)) fun C => .inr (.inr C)
  · exact .inr (.inl (by simpa using G))

end Upgrade.Sharing
