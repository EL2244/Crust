import Graupel.Moves.Quantum.Proof.KeyPlan
/-! # The names of stored keys: handles and written points -/
noncomputable section
namespace Graupel.Reshare.Moves.Named.Stored
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
variable {L : Line} {kem : Kem} {u : ℕ}

/-- A handle is the n-th stored key that one party makes with another. -/
abbrev Handle (u : ℕ) := (Party × Party) × Fin u
/-- The two parties that an input under a stored key names. -/
def sides : PrfIn kem.CT → Option (Finset Party)
  | .base (.pad p q ..) | .base (.gate p q ..) => some {p, q} | .tag t => some {t.lo.party, t.hi.party} | _ => none
/-- A handle of two parties that is not made yet. -/
def spare (γ : Ghost L kem (Handle u)) (p : Party × Party) : Option (Fin u) :=
  @dite _ (∃ n, γ.tied (p, n) = none) (propDecidable _) (fun h => some h.choose) fun _ => none
section
variable (v : Vault L kem) (γ : Ghost L kem (Handle u)) (s : Seat L) (r : ℕ) (rid : Digest)
/-- The point z gives the stored key of s with j, under a pair key of these two machines, and it was not read or written. -/
def Ready (j : Party) (z : Spot L kem.CT) : Prop := j ≠ s.2 ∧ ∃ tid lo hi a b, v.link s r (newNo j) = some (.link tid lo hi a b) ∧
  Alike (s, s.1, j) (a, b) ∧ z = cell (.link tid lo hi a b) (.stored rid (min s.2 j) (max s.2 j)) ∧
  (∀ k, .used (.link tid lo hi a b) k (.stored rid (min s.2 j) (max s.2 j)) true ∉ v.log) ∧ γ.W z = none
def New (z : Spot L kem.CT) (η : Handle u) : Prop := η.1.1 = s.2 ∧ Ready v γ s r rid η.1.2 z ∧ spare γ η.1 = some η.2
def sown : Ghost L kem (Handle u) where
  W z := @dite _ (∃ η, New v γ s r rid z η) (propDecidable _) (fun h => some (h.choose, 0)) fun _ => γ.W z
  tied η := if ∃ z, New v γ s r rid z η then some (s, s.1, η.1.2) else γ.tied η
end
def plant : Door L kem → Vault L kem → Ghost L kem (Handle u) → Key → Ghost L kem (Handle u)
  | .key s _ (.keep r rid ..), v, γ, _ => sown v γ s r rid
  | _, _, γ, _ => γ
variable (L kem u) in
def naming : Naming L kem where
  H := Handle u
  may η x := sides x = some {η.1.1, η.1.2}
  early e _ := e
  first := ⟨fun _ => none, fun _ => none⟩
  plant := plant

theorem alike_symm {e e' : Seat L × Seat L} (a : Alike e e') : Alike e' e := a.imp Eq.symm fun z => by rw [z, Prod.swap_swap]
theorem alike_trans {e e' e'' : Seat L × Seat L} (a : Alike e e') (b : Alike e' e'') : Alike e e'' := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl
  exacts [.inl rfl, .inr rfl, .inr rfl, .inl (Prod.swap_swap _)]
theorem alike_sorted (s : Seat L) (j : Party) : Alike (s, s.1, j) ((s.1, min s.2 j), s.1, max s.2 j) := by
  rcases le_total s.2 j with o | o <;> simp [Alike, o]
theorem pair_sorted (i j : Party) : ({i, j} : Finset Party) = {min i j, max i j} := by
  rcases le_total i j with o | o <;> simp [o, pair_comm]
theorem sorted_inj {i j j' : Party} (a : min i j = min i j') (b : max i j = max i j') : j = j' := by
  rcases le_total i j with p | p <;> rcases le_total i j' with q | q <;>
    simp only [min_eq_left, max_eq_right, min_eq_right, max_eq_left, p, q] at a b <;> first | exact a | exact b | exact a.trans b | exact b.trans a
variable {v v' : Vault L kem} {γ : Ghost L kem (Handle u)} {s : Seat L} {r : ℕ} {rid : Digest} {z z' : Spot L kem.CT} {η η' : Handle u}
theorem spare_spec {p n} (e : spare γ p = some n) : γ.tied (p, n) = none := by
  unfold spare at e; split at e <;> cases e; exact Exists.choose_spec ‹∃ n, γ.tied (p, n) = none›
theorem New.free (a : New v γ s r rid z η) : γ.tied η = none := spare_spec a.2.2
theorem New.blank (a : New v γ s r rid z η) : γ.W z = none := let ⟨_, ⟨_, _, _, _, _, _, w⟩, _⟩ := a; w.2.2.2.2
theorem New.handle (a : New v γ s r rid z η) (b : New v γ s r rid z η') : η = η' := by
  obtain ⟨⟨i, j⟩, n⟩ := η; obtain ⟨⟨i', j'⟩, n'⟩ := η'
  obtain ⟨rfl, ⟨o, _, _, _, _, _, -, -, rfl, -⟩, c⟩ := a
  obtain ⟨e, ⟨o', _, _, _, _, _, -, -, w, -⟩, c'⟩ := b
  obtain rfl : i' = s.2 := e
  simp only [cell, Spot.own.injEq, Sum.inl.injEq, Prod.mk.injEq, PrfIn.stored.injEq, true_and] at w
  obtain rfl : j = j' := sorted_inj w.2.1 w.2.2
  exact congrArg _ (Option.some.inj (c.symm.trans c'))
theorem New.point (a : New v γ s r rid z η) (b : New v γ s r rid z' η) : z = z' := by
  obtain ⟨-, ⟨-, _, _, _, _, _, e, -, rfl, -⟩, -⟩ := a; obtain ⟨-, ⟨-, _, _, _, _, _, e', -, rfl, -⟩, -⟩ := b
  rw [Option.some.inj (e.symm.trans e')]
theorem New.wrote (a : New v γ s r rid z η) : (sown v γ s r rid).W z = some (η, 0) ∧ (sown v γ s r rid).tied η = some (s, s.1, η.1.2) :=
  ⟨(dif_pos ⟨η, a⟩).trans (by rw [(Exists.choose_spec ⟨η, a⟩).handle a]), if_pos ⟨z, a⟩⟩
theorem sown_W : (sown v γ s r rid).W z = γ.W z ∨ ∃ η, New v γ s r rid z η := (Classical.em _).symm.imp_left fun n => dif_neg n
theorem sown_tied {e} (a : γ.tied η = some e) : (sown v γ s r rid).tied η = some e :=
  (if_neg fun ⟨_, b⟩ => by cases b.free.symm.trans a).trans a
theorem plant_cases (x : Door L kem) (v γ) (c : Key) : plant (u := u) x v γ c = γ ∧ (∀ s ek r rid h share n, x ≠ .key s ek (.keep r rid h share n)) ∨
    ∃ s ek r rid h share n, x = .key s ek (.keep r rid h share n) ∧ plant x v γ c = sown v γ s r rid := by
  unfold plant; split
  exacts [.inr ⟨_, _, _, _, _, _, _, rfl, rfl⟩, .inl ⟨rfl, by assumption⟩]
theorem plant_tied {x c e} (a : γ.tied η = some e) : (plant x v γ c).tied η = some e := by
  rcases plant_cases x v γ c with ⟨p, -⟩ | ⟨_, _, _, _, _, _, _, -, p⟩ <;> rw [p]; exacts [a, sown_tied a]
theorem plant_W {x c w} (a : γ.W z = some w) : (plant x v γ c).W z = some w := by
  rcases plant_cases x v γ c with ⟨p, -⟩ | ⟨_, _, _, _, _, _, _, -, p⟩ <;> rw [p]; · exact a
  exact sown_W.elim (·.trans a) fun ⟨_, b⟩ => nomatch b.blank.symm.trans a

/-- Each written point gives a stored key of the two parties of its handle, and no handle is written twice. -/
def Good (γ : Ghost L kem (Handle u)) : Prop := (∀ z z' η c c', γ.W z = some (η, c) → γ.W z' = some (η, c') → z = z') ∧
  ∀ z η c, γ.W z = some (η, c) → c = 0 ∧ ∃ e ∈ γ.tied η, ∃ tid lo hi a b rid p q c', z = cell (.link tid lo hi a b) (.stored rid p q) ∧
    Alike e (a, b) ∧ Alike e ((c', p), c', q) ∧ ({η.1.1, η.1.2} : Finset Party) = {p, q}
theorem Good.plant (g : Good γ) (x v c) : Good (plant x v γ c) := by
  rcases plant_cases x v γ c with ⟨p, -⟩ | ⟨s, _, r, rid, _, _, _, -, p⟩ <;> rw [p]; · exact g
  have old {z η c} (a : γ.W z = some (η, c)) {z'} (b : New v γ s r rid z' η) : False := by
    obtain ⟨-, _, e, -⟩ := g.2 _ _ _ a; cases b.free.symm.trans e
  have new {z η η' c} (a : (sown v γ s r rid).W z = some (η, c)) (b : New v γ s r rid z η') : η' = η ∧ 0 = c :=
    Prod.mk.inj (Option.some.inj (b.wrote.1.symm.trans a))
  refine ⟨fun z z' η c c' a a' => ?_, fun z η c a => ?_⟩
  · rcases sown_W (z := z) with e | ⟨_, b⟩ <;> rcases sown_W (z := z') with e' | ⟨_, b'⟩
    · exact g.1 _ _ _ _ _ (e.symm.trans a) (e'.symm.trans a')
    · exact (old (e.symm.trans a) ((new a' b').1 ▸ b')).elim
    · exact (old (e'.symm.trans a') ((new a b).1 ▸ b)).elim
    · exact ((new a b).1 ▸ b).point ((new a' b').1 ▸ b')
  · rcases sown_W (z := z) with e | ⟨_, b⟩
    · obtain ⟨o, e', t, w⟩ := g.2 _ _ _ (e.symm.trans a); exact ⟨o, e', sown_tied t, w⟩
    obtain ⟨rfl, rfl⟩ := new a b
    have t := b.wrote.2
    obtain ⟨i, ⟨-, _, _, _, _, _, -, al, e, -⟩, -⟩ := b
    exact ⟨rfl, _, t, _, _, _, _, _, _, _, _, _, e, al, alike_sorted .., i ▸ pair_sorted ..⟩

/-! ## The laws on the ghost -/
theorem few_of (N : Naming L kem) {b} (h : ∀ x (T : Finset N.H), (∀ η ∈ T, N.may η x) → #T ≤ b) (x) : #{η | N.may η x} ≤ b :=
  h x _ fun _ m => (mem_filter.1 m).2
theorem few (x : PrfIn kem.CT) (T : Finset (Handle u)) (h : ∀ η ∈ T, sides x = some {η.1.1, η.1.2}) : #T ≤ 2 * u := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨η, m⟩; · exact Nat.zero_le _
  refine (card_le_card (t := ({η.1, η.1.swap} : Finset _) ×ˢ univ) fun η' m' => ?_).trans ?_
  · have e : ({η'.1.1, η'.1.2} : Finset Party) = {η.1.1, η.1.2} := Option.some.inj ((h _ m').symm.trans (h _ m))
    have := Set.pair_eq_pair_iff.1 (by simpa using congrArg SetLike.coe e : ({η'.1.1, η'.1.2} : Set Party) = {η.1.1, η.1.2})
    simpa [Prod.ext_iff] using this
  · rw [card_product, card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right _ card_le_two
theorem fit {l} (x v c) (a : Fit 5 γ l) : Fit 5 (plant x v γ c) l := fun z η c' w => by
  rcases plant_cases x v γ c with ⟨p, -⟩ | ⟨s, _, r, rid, _, _, _, -, p⟩ <;> rw [p] at w ⊢; · exact a _ _ _ w
  rcases sown_W (z := z) with e | ⟨_, b⟩
  · obtain ⟨e', t, o⟩ := a _ _ _ (e.symm.trans w); exact ⟨e', sown_tied t, o⟩
  obtain ⟨⟩ := b.wrote.1.symm.trans w
  have t := b.wrote.2
  obtain ⟨-, ⟨-, _, _, _, _, _, -, al, e, -⟩, -⟩ := b
  exact ⟨_, t, .inr (.inr ⟨_, _, _, _, _, _, _, _, _, e, al, alike_sorted .., rfl⟩)⟩
theorem blind (x c c') (a : Like v v') : plant x v' γ c' = plant x v γ c := by
  have e (s r rid) : New v' γ s r rid = New v γ s r rid := by
    funext z η; simp only [New, Ready, a.link, ← not_exists, a.used]
  unfold plant; split
  · rw [sown, sown, e]
  · rfl
theorem drawn : Written 5 (naming L kem u) := by
  refine ⟨fun _ _ => rfl, Good, ⟨fun _ _ _ _ _ e => (nomatch e), fun _ _ _ e => nomatch e⟩, fun γ g => ⟨g.1, fun z w => ?_, fun x v c => ⟨g.plant x v c, fun z => ?_⟩⟩⟩
  · obtain ⟨⟨η, c⟩, w⟩ := Option.ne_none_iff_exists'.1 w
    obtain ⟨-, _, -, _, _, _, _, _, _, _, _, _, e, -⟩ := g.2 _ _ _ w
    exact .inr ⟨_, _, e, le_refl 4, .inr ⟨_, _, _, rfl⟩⟩
  · change (plant x v γ c).W z = _ ∨ _
    rcases plant_cases x v γ c with ⟨p, -⟩ | ⟨s, _, r, rid, _, _, _, rfl, p⟩ <;> rw [p]; · exact .inl rfl
    refine sown_W.imp_right fun ⟨_, b⟩ => ⟨b.blank, ?_⟩
    obtain ⟨-, ⟨-, _, _, _, _, _, -, -, e, n, -⟩, -⟩ := b
    exact ⟨_, _, e, n, nofun⟩
end Graupel.Reshare.Moves.Named.Stored
