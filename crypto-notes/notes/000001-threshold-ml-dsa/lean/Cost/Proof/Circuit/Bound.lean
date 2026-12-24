import Cost.Proof.Circuit.More
/-! # Rules that bound a layout

Lays c t u m n K says that c is laid on the shape t with the result u, in at most m units forward and n d units back, and
reads no more than K d of its input. -/
noncomputable section
namespace Cost.Circuit
open Classical Common Val Shape
variable {L : Lent} {a g m m' m'' w : ℕ} {t u u' x y : Shape} {c c' b : Code} {n n' n'' N : Need → ℕ} {K K' K'' M : Need → Need}

variable (L a g) in
def Lays (c : Code) (t u : Shape) (m : ℕ) (n : Need → ℕ) (K : Need → Need) : Prop :=
  ∃ z, lay L a g c t = some z ∧ z.out = u ∧ z.pre ≤ m ∧ ∀ d, (z.back d).1 ≤ n d ∧ (z.back d).2.Sub (K d)
theorem lays_of {k : Need → ℕ × Need} {i : ℕ} (h : lay L a g c t = laid u i k) (hm : i + 1 ≤ m)
    (hk : ∀ d, d ≠ .none → (k d).1 ≤ n d ∧ (k d).2.Sub (K d)) : Lays L a g c t u m n K := by
  refine ⟨_, h, rfl, hm, fun d => ?_⟩
  dsimp only
  split
  · exact ⟨Nat.zero_le _, Need.none_sub _⟩
  · exact ⟨Nat.zero_le _, Need.none_sub _⟩
  · exact hk _ fun e => by subst e; simp_all
theorem Lays.mono (h : Lays L a g c t u m n K) (hm : m ≤ m') (hn : ∀ d, n d ≤ n' d) (hK : ∀ d, (K d).Sub (K' d)) :
    Lays L a g c t u m' n' K' :=
  let ⟨z, h1, h2, h3, h4⟩ := h; ⟨z, h1, h2, h3.trans hm, fun d => ⟨(h4 d).1.trans (hn d), (h4 d).2.trans (hK d)⟩⟩
theorem lays_fst : Lays L a g .fst (node x y) x 1 (fun _ => 0) fun d => .part 1 d .none :=
  lays_of rfl le_rfl fun _ _ => ⟨le_rfl, .refl _⟩
theorem lays_snd : Lays L a g .snd (node x y) y 1 (fun _ => 0) fun d => .part 1 .none d :=
  lays_of rfl le_rfl fun _ _ => ⟨le_rfl, .refl _⟩
theorem lays_num {k : ℕ} : Lays L a g (.num k) t (known (num k)) 1 (fun _ => 0) fun _ => .none :=
  ⟨_, rfl, rfl, le_rfl, fun _ => ⟨le_rfl, trivial⟩⟩
theorem Lays.comp (h : Lays L a g c' t u m n K) (h' : Lays L a g c u u' m' n' K')
    (H : ∀ d e, e.Sub (K' d) → n e ≤ N d ∧ (K e).Sub (M d)) : Lays L a g (.comp c c') t u' (m + m' + 1) (fun d => n' d + N d) M := by
  obtain ⟨z, h1, rfl, h3, h4⟩ := h; obtain ⟨z', h5, rfl, h7, h8⟩ := h'
  refine lays_of (by simp only [lay, h1, h5, Option.bind_eq_bind, Option.bind_some]; rfl) (by omega) fun d _ => ?_
  have := H d _ (h8 d).2
  exact ⟨add_le_add (h8 d).1 ((h4 _).1.trans this.1), (h4 _).2.trans this.2⟩
theorem Lays.pair (h : Lays L a g c t u m n K) (h' : Lays L a g c' t u' m' n' K') : Lays L a g (.pair c c') t (both u u') (m + m' + 1)
    (fun d => n d.fst + n' d.snd) fun d => (K d.fst).union (K' d.snd) := by
  obtain ⟨z, h1, rfl, h3, h4⟩ := h; obtain ⟨z', h5, rfl, h7, h8⟩ := h'
  exact lays_of (by simp only [lay, h1, h5, Option.bind_eq_bind, Option.bind_some]; rfl) (by omega) fun d _ =>
    ⟨add_le_add (h4 _).1 (h8 _).1, (h4 _).2.union (h8 _).2⟩
theorem Lays.zero (h : Lays L a g b t (known (num 0)) m n K) (h' : Lays L a g c' t u m' n' K') :
    Lays L a g (.ite b c c') t u (m + m' + 1) n' K' := by
  obtain ⟨⟨_, i, k⟩, h1, rfl, h3, h4⟩ := h; obtain ⟨z', h5, rfl, h7, h8⟩ := h'
  exact lays_of (by simp only [lay, h1, h5, Option.bind_eq_bind, Option.bind_some]; rfl) (by simp only at h3; omega) fun d _ => h8 d
theorem Lays.test (h : Lays L a g b t (cell w x y) m n K) (h' : Lays L a g c t u m' n' K') (h'' : Lays L a g c' t u' m'' n'' K'') :
    Lays L a g (.ite b c c') t (u.join u') (m + m' + m'' + (u.join u').text + min u.text u'.text + 1)
      (fun d => n (.part (w + 1) .none .none) + n' ((u.join u').trim d) + n'' ((u.join u').trim d) + w + 1 + (u.join u').reads d)
      fun d => (K (.part (w + 1) .none .none)).union ((K' ((u.join u').trim d)).union (K'' ((u.join u').trim d))) := by
  obtain ⟨⟨_, i, k⟩, h1, rfl, h3, h4⟩ := h; obtain ⟨z', h5, rfl, h7, h8⟩ := h'; obtain ⟨z'', h9, rfl, h11, h12⟩ := h''
  refine lays_of (by simp only [lay, h1, h5, h9, Option.bind_eq_bind, Option.bind_some]; rfl) (by simp only at h3; omega) fun d _ =>
    ⟨?_, (h4 _).2.union ((h8 _).2.union (h12 _).2)⟩
  have := (h4 (.part (w + 1) .none .none)).1; have := (h8 ((z'.out.join z''.out).trim d)).1
  have := (h12 ((z'.out.join z''.out).trim d)).1
  simp only at *; omega
/-- A register for a number of w bits. -/
abbrev reg (w : ℕ) : Shape := cell w (known (num 0)) (known (num 0))
/-- A shift or a cut by a constant renames wires. -/
theorem lays_shr {k : ℕ} : Lays L a g (.op .shr) (node (reg w) (known (num k))) (bits (w - k))
    (k.size + (w + k.size + (w - k)) / 2 ^ 64 + 1) (fun _ => 0) fun _ => .all :=
  lays_of rfl le_rfl fun d _ => ⟨by dsimp only; split <;> exact le_rfl, Need.sub_all _⟩
theorem lays_low {k : ℕ} : Lays L a g (.op .low) (node (reg w) (known (num k))) (bits (min w k))
    (k.size + (w + k.size + min w k) / 2 ^ 64 + 1) (fun _ => 0) fun _ => .all :=
  lays_of rfl le_rfl fun d _ => ⟨by dsimp only; split <;> exact le_rfl, Need.sub_all _⟩
theorem lays_get {T : Val} (h : w < keyBits) : Lays L a g (.op .get) (node (table T u) (reg w)) u (w / 2 ^ 64 + 4)
    (fun d => (w + w / 2 ^ 64 + 5 + u.reads d + 2 * a) * a) fun _ => .all :=
  lays_of (if_neg (by simp only [Shape.right, Shape.size, Val.size, Nat.size_zero, keyBits] at *; omega))
    (by simp only [Shape.right, Shape.text, Val.size, Nat.size_zero]; omega) fun d _ => ⟨Nat.mul_le_mul_right a (by
      simp only [Shape.right, Shape.whole, Shape.reads, Shape.text, Need.cut, Need.fst, Need.snd, Val.size, Nat.size_zero]; omega), Need.sub_all _⟩
theorem lays_ask (h : L.out none t = some u) : Lays L a g .ask t u 1
    (fun d => t.whole + L.fee none t u d + g * ((t.size - 1) / 1088 + max 1 (L.squeeze none t u d))) fun _ => .all :=
  lays_of (by rw [lay, called, h]; rfl) le_rfl fun _ _ => ⟨le_rfl, Need.sub_all _⟩
end Cost.Circuit
