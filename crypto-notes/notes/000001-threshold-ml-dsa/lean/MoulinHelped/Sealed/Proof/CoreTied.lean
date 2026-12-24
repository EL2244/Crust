import MoulinHelped.Sealed.Proof.CoreBase
noncomputable section
namespace MoulinHelped.Sealed.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {l l' : Seen G} {t t' : Task G} {x x' : Sown G} {v v' v₀ v₀' : Dig} {H H' : Hist G}

theorem Apart.eq (A : Apart l) {a b : Hashed G} (h : (Sum.inl a, v) ∈ l) (h' : (Sum.inl b, v) ∈ l) : a = b := Sum.inl.inj (A _ h _ h' rfl)
theorem Tied.mono (h : Tied l t x v H) (u : l ⊆ l') : Tied l' t x v H := by
  induction h with
  | first n s a b c d => exact .first n s a (u b) (u c) (u d)
  | next r h tags sum list v' _ b c ih => exact .next r h tags sum list v' ih (u b) (u c)
theorem Led.mono {rs} (h : Led l v₀ v rs) (u : l ⊆ l') : Led l' v₀ v rs := by
  induction h with
  | first => exact .first
  | next r v' _ b ih => exact .next r v' ih (u b)
theorem Tied.root (h : Tied l t x v H) : Tied l t x x.th [] := by
  induction h with
  | first n s a b c d => exact .first n s a b c d
  | next _ _ _ _ _ _ _ _ _ ih => exact ih
theorem Tied.named (h : Tied l t x v H) : ∃ nonces, nonces x.i = x.nonce ∧ (.inl (.rid t nonces), x.rid) ∈ l ∧ (.inr (x.i, x.s), x.nonce) ∈ l := by
  induction h with
  | first n s a b c d => exact ⟨n, a, c, b⟩
  | next _ _ _ _ _ _ _ _ _ ih => exact ih
theorem Tied.tail {e} (h : Tied l t x v (e :: H)) : ∃ u list, Tied l t x u H ∧ (.inl (.view u e.1 list), v) ∈ l := by
  cases h with | next r h tags sum list _ a b c => exact ⟨_, list, a, c⟩
theorem Tied.view (h : Tied l t x v H) : ∃ u r list, (Sum.inl (.view u r list), v) ∈ l := by
  cases h with
  | first n s a b c d => exact ⟨_, _, _, d⟩
  | next r h tags sum list _ a b c => exact ⟨_, _, _, c⟩
theorem Tied.ne_rid (A : Apart l) (h : Tied l t x v H) {nonces} (h' : (.inl (.rid t' nonces), v) ∈ l) : False := by
  obtain ⟨_, _, _, a⟩ := h.view; cases A.eq a h'
/-- One identifier, one party. -/
theorem Tied.rid (A : Apart l) (h : Tied l t x v H) (h' : Tied l t' x' v' H') (e : x.rid = x'.rid) : t = t' ∧ (x.i = x'.i → x.s = x'.s ∧ x.nonce = x'.nonce) := by
  obtain ⟨n, a, b, c⟩ := h.named
  obtain ⟨n', a', b', c'⟩ := h'.named
  rw [← e] at b'
  obtain ⟨e₁, e₂⟩ := Hashed.rid.inj (A.eq b b')
  refine ⟨e₁, fun u => ?_⟩
  have nn : x.nonce = x'.nonce := by rw [← a, ← a', e₂, u]
  exact ⟨(Prod.mk.inj (Sum.inr.inj (A _ c _ c' nn))).2, nn⟩
theorem Tied.both (A : Apart l) (h : Tied l t x v H) (h' : Tied l t' x' v H') :
    x.rid = x'.rid ∧ x.th = x'.th ∧ H.map (·.1) = H'.map (·.1) ∧ (x.i = x'.i → H = H') := by
  induction h generalizing H' with
  | first n s a b c d =>
    generalize e : x.th = w at h' d
    cases h' with
    | first n' s' a' b' c' d' => exact ⟨(Hashed.view.inj (A.eq d d')).1, rfl, rfl, fun _ => rfl⟩
    | next r h tags sum list _ a' b' c' => exact ((Hashed.view.inj (A.eq d c')).1 ▸ a').ne_rid A c |>.elim
  | next r h tags sum list w a b c ih =>
    generalize e : w = w' at h' c
    cases h' with
    | first n' s' a' b' c' d' => exact ((Hashed.view.inj (A.eq c d')).1 ▸ a).ne_rid A c' |>.elim
    | next r' h' tags' sum' list' _ a' b' c' =>
      obtain ⟨rfl, rfl, rfl⟩ := Hashed.view.inj (A.eq c c')
      obtain ⟨e₁, e₂, e₃, e₄⟩ := ih a'
      refine ⟨e₁, e₂, by simp only [List.map_cons, e₃], fun u => ?_⟩
      rw [← u] at b'
      rw [e₄ u, (Hashed.part.inj (A.eq b b')).1]
/-- One hash, two parties. -/
theorem Tied.across (A : Apart l) (h : Tied l t x v H) (h' : Tied l t' x' v H') : t = t' ∧ x.rid = x'.rid ∧ x.th = x'.th ∧ H.map (·.1) = H'.map (·.1) :=
  have := h.both A h'; ⟨(h.rid A h' this.1).1, this.1, this.2.1, this.2.2.1⟩
/-- One hash, one party: Lemma 1. -/
theorem Tied.same (A : Apart l) (h : Tied l t x v H) (h' : Tied l t' x' v H') (e : x.i = x'.i) : t = t' ∧ x = x' ∧ H = H' := by
  obtain ⟨e₁, e₂, -, e₄⟩ := h.both A h'
  obtain ⟨e₅, e₆⟩ := h.rid A h' e₁
  refine ⟨e₅, ?_, e₄ e⟩
  obtain ⟨a, b⟩ := e₆ e
  cases x; cases x'; simp_all
/-- The seeds of a draw on a hash belong to one session. -/
theorem Tied.sown (A : Apart l) (_ : ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a.2 = b.2) (h : Tied l t x x.th []) (h' : Tied l t' x' x'.th [])
    (e : (x.i, x.s, x.th) = (x'.i, x'.s, x'.th)) : x = x' := by
  simp only [Prod.mk.injEq] at e
  exact (h.same A (e.2.2 ▸ h') e.1).2.1
theorem Before.unique (A : Apart l) {u u'} (h : Before l u v) (h' : Before l u' v) : u = u' := by
  obtain ⟨_, _, a⟩ := h; obtain ⟨_, _, b⟩ := h'; exact (Hashed.view.inj (A.eq a b)).1
theorem Led.lane {th ts m rs} (o : (.inl (.opening th false ts m), v₀) ∈ l) (h : Led l v₀ v rs) : Track l th ts m v₀ rs v := by
  induction h with
  | first => exact .first o
  | next r v' _ b ih => exact .next ih b
theorem Led.unique (A : Apart l) {th th' ts ts' m m' rs rs'} (o : (.inl (.opening th false ts m), v₀) ∈ l) (o' : (.inl (.opening th' false ts' m'), v₀') ∈ l)
    (h : Led l v₀ v rs) (h' : Led l v₀' v rs') : v₀ = v₀' ∧ th = th' ∧ ts = ts' ∧ m = m' ∧ rs = rs' :=
  let ⟨a, b, c, d, e⟩ := (h.lane o).unique A (h'.lane o'); ⟨d, a, b, c, e⟩
/-- The log is a function of its inputs, so equal common parts give equal hashes. -/
theorem Led.same (T : ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a.2 = b.2) {rs} (h : Led l v₀ v rs) (h' : Led l v₀ v' rs) : v = v' := by
  induction h generalizing v' with
  | first => cases h'; rfl
  | next r w _ b ih => cases h' with | next _ _ a' b' => cases ih a'; exact T _ b _ b' rfl
theorem Led.ne_tied (A : Apart l) {th ts m rs} (o : (.inl (.opening th false ts m), v₀) ∈ l) (h : Led l v₀ v rs) (h' : Tied l t x v H) : False := by
  obtain ⟨_, _, _, a⟩ := h'.view
  cases h with
  | first => cases A.eq a o
  | next _ _ _ b => cases A.eq a b
theorem Summed.mono {Y} (h : Summed l v₀ v Y) (u : l ⊆ l') : Summed l' v₀ v Y := by
  induction h with
  | first => exact .first
  | next s k y w _ b ih => exact .next s k y w ih (u b)
theorem Summed.ctx {th ts m Y} (o : (.inl (.opening th true ts m), v₀) ∈ l) (h : Summed l v₀ v Y) : ∃ c, Ctx l th ts m v₀ c v ∧ Y = c.map (·.2.2) := by
  induction h with
  | first => exact ⟨[], .first o, rfl⟩
  | next s k y w _ b ih => obtain ⟨c, a, e⟩ := ih; exact ⟨(s, k, y) :: c, .next a b, by rw [e]; rfl⟩
theorem Summed.tail {y Y} (h : Summed l v₀ v (y :: Y)) : ∃ u s k, Summed l v₀ u Y ∧ (.inl (.context u s k y), v) ∈ l := by
  cases h with | next s k _ _ a b => exact ⟨_, s, k, a, b⟩
theorem Summed.nil (h : Summed l v₀ v []) : v = v₀ := by cases h; rfl
theorem Summed.unique (A : Apart l) {th th' ts ts' m m' Y Y'} (o : (.inl (.opening th true ts m), v₀) ∈ l) (o' : (.inl (.opening th' true ts' m'), v₀') ∈ l)
    (h : Summed l v₀ v Y) (h' : Summed l v₀' v Y') : v₀ = v₀' ∧ th = th' ∧ ts = ts' ∧ m = m' ∧ Y = Y' := by
  obtain ⟨c, a, rfl⟩ := h.ctx o; obtain ⟨c', a', rfl⟩ := h'.ctx o'
  obtain ⟨e₁, e₂, e₃, e₄, rfl⟩ := a.unique A a'; exact ⟨e₄, e₁, e₂, e₃, rfl⟩
/-- The context before, the step, the key less its mask and the sum follow from a context. -/
theorem context_eq (A : Apart l) {u u' s s' k k' y y'} (a : (.inl (.context u s k y), v) ∈ l) (b : (.inl (.context u' s' k' y'), v) ∈ l) :
    u = u' ∧ s = s' ∧ k = k' ∧ y = y' := Hashed.context.inj (A.eq a b)
theorem opening_eq (A : Apart l) {th th' f f' ts ts' m m'} (a : (.inl (.opening th f ts m), v) ∈ l) (b : (.inl (.opening th' f' ts' m'), v) ∈ l) :
    th = th' ∧ f = f' ∧ ts = ts' ∧ m = m' := Hashed.opening.inj (A.eq a b)
theorem Summed.kind (A : Apart l) {th ts m Y} (o : (.inl (.opening th true ts m), v₀) ∈ l) (h : Summed l v₀ v Y) {y : Hashed G} (a : (.inl y, v) ∈ l) :
    y = .opening th true ts m ∨ ∃ u s k z, y = .context u s k z := let ⟨_, c, _⟩ := h.ctx o; c.kind A a
theorem Summed.ne_tied (A : Apart l) {th ts m Y} (o : (.inl (.opening th true ts m), v₀) ∈ l) (h : Summed l v₀ v Y) (h' : Tied l t x v H) : False := by
  obtain ⟨_, _, _, a⟩ := h'.view
  obtain e | ⟨_, _, _, _, e⟩ := h.kind A o a <;> cases e
theorem Summed.ne_led (A : Apart l) {th ts m Y th' ts' m' rs} (o : (.inl (.opening th true ts m), v₀) ∈ l) (h : Summed l v₀ v Y)
    (o' : (.inl (.opening th' false ts' m'), v₀') ∈ l) (h' : Led l v₀' v rs) : False := let ⟨_, c, _⟩ := h.ctx o; c.ne_track A (h'.lane o')
theorem Summed.ne_deposit (A : Apart l) {th ts m Y rid k} (o : (.inl (.opening th true ts m), v₀) ∈ l) (h : Summed l v₀ v Y)
    (a : (.inl (.deposit rid k), v) ∈ l) : False := let ⟨_, c, _⟩ := h.ctx o; c.ne_deposit A a
theorem True'.fun {g : Fix G} (h : True' g l) : ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a.2 = b.2 := fun a ma b mb e => by rw [h a ma, h b mb, e]
theorem under_shifted (c : Stream) (m m' : Bytes) (h : m'.length = m.length) (k : m.length ≤ 2 ^ 25) :
    under (shifted c m) m' = under c (List.zipWith (· ^^^ ·) m' m) := by
  refine List.ext_getElem (by simp [under, h]) fun n u u' => ?_
  have lt : n < m.length := by simpa [under, h] using u
  have lt' : n < 2 ^ 25 := lt.trans_le k
  simp only [under, List.getElem_mapIdx, List.getElem_zipWith, nth, lt', dite_true, shifted, List.getD_eq_getElem _ _ lt]
  ext; simp only [Fin.xor_val_of_two_pow (w := 8), Nat.xor_assoc, Nat.xor_comm (m[n] : ℕ)]
end MoulinHelped.Sealed.Core
