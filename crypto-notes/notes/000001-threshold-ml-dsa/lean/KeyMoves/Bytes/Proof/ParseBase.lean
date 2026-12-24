import KeyMoves.Bytes.Proof.Fine

/-! # In a book with no accident a string is found in one way, and the readings of single strings are injective -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {X : Case F} {b : Book F} {σ : Term T} {s d n : ℕ}

theorem Scene.task_inj (G : Scene F) : Injective G.task := fun a b h => by
  cases a <;> cases b <;> simp_all [Scene.task, G.com_inj.eq_iff]
theorem Scene.block_inj (G : Scene F) : Injective G.block := fun a b h => by
  rcases a with _ | ⟨a, a'⟩ <;> rcases b with _ | ⟨b, b'⟩ <;> simp_all [Scene.block, G.com_inj.eq_iff]
theorem Scene.shown_isSome (G : Scene F) (σ : Term T) (r r' : Raw F) : (G.shown σ r).isSome = (G.shown σ r').isSome := by cases σ <;> rfl
namespace Case
theorem str_of_shown (h : X.G.shown σ (X.raw σ) = some s) : X.str σ = s := by simp [Case.str, h]
theorem Fit.got_eq (f : X.Fit b) (h : b.Has σ) : b.got σ = some (X.raw σ) := by
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 h
  rw [e, f.got σ r e]
theorem Fit.shows (f : X.Fit b) : b.Shows X.G σ s ↔ b.Has σ ∧ X.G.shown σ (X.raw σ) = some s :=
  ⟨fun ⟨r, m, e⟩ => ⟨Option.isSome_iff_exists.2 ⟨r, m⟩, f.got σ r m ▸ e⟩, fun ⟨h, e⟩ => ⟨_, f.got_eq h, e⟩⟩
theorem Fit.str (f : X.Fit b) (h : b.Has σ) (e : (X.G.shown σ (X.raw σ)).isSome) : b.str X.G σ = X.str σ := by
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 e
  simp [Book.str, Case.str, f.got_eq h, e]
namespace Fine
variable (f : X.Fine b)
include f
theorem find_iff : b.find X.G s = some σ ↔ b.Has σ ∧ X.G.shown σ (X.raw σ) = some s := by
  rw [← f.toFit.shows, Book.find]
  split
  · next h => exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg some (f.one _ _ s h.choose_spec e)⟩
  · next h => exact ⟨nofun, fun e => (h ⟨σ, e⟩).elim⟩
theorem find_has (h : b.find X.G s = some σ) : b.Has σ := (f.find_iff.1 h).1
theorem find_str (h : b.find X.G s = some σ) : X.str σ = s := str_of_shown (f.find_iff.1 h).2
theorem find_shape (h : b.find X.G s = some σ) : X.Shaped b σ := f.shape σ (f.find_has h)
theorem find_inj {s'} (h : b.find X.G s = some σ) (h' : b.find X.G s' = some σ) : s = s' := (f.find_str h).symm.trans (f.find_str h')
theorem find_of (h : b.Has σ) (e : (X.G.shown σ (X.raw σ)).isSome) : b.find X.G (X.str σ) = some σ := by
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 e
  rw [str_of_shown e]; exact f.find_iff.2 ⟨h, e⟩
theorem sums_iff {x y} : b.Sums X.G x y s ↔ X.G.Mates x y ∧ b.Has (.key x) ∧ b.Has (.key y) ∧ X.str (.key x) ^^^ X.str (.key y) = s := by
  simp only [Book.Sums, f.toFit.shows]
  constructor
  · rintro ⟨m, u, v, ⟨a, c⟩, ⟨a', c'⟩, e⟩; exact ⟨m, a, a', by rw [str_of_shown c, str_of_shown c', e]⟩
  · rintro ⟨m, a, a', e⟩; exact ⟨m, _, _, ⟨a, rfl⟩, ⟨a', rfl⟩, e⟩
theorem sum_iff {k} : b.sum X.G s = some k ↔ ∃ x y, k = .both x y ∧ X.G.Mates x y ∧ b.Has (.key x) ∧ b.Has (.key y) ∧ X.str (.key x) ^^^ X.str (.key y) = s := by
  simp only [← f.sums_iff]
  rw [Book.sum]
  split
  · next h =>
    refine ⟨fun e => ⟨_, _, (Option.some.inj e).symm, h.choose_spec⟩, ?_⟩
    rintro ⟨x, y, rfl, e⟩
    obtain ⟨a, c⟩ := f.sums _ _ _ _ s h.choose_spec e
    rw [a, c]
  · next h => exact ⟨nofun, fun ⟨x, y, _, e⟩ => (h ⟨(x, y), e⟩).elim⟩
theorem name_eq {w} : b.name X.G d = X.G.H w ↔ b.Has (.hash w) ∧ d = X.str (.hash w) := by
  constructor
  · intro h; unfold Book.name at h
    split at h
    · next w' e => cases X.G.H_inj h; exact ⟨f.find_has e, (f.find_str e).symm⟩
    · exact (X.G.H_ne w d h.symm).elim
  · rintro ⟨h, rfl⟩; simp [Book.name, f.find_of h rfl]
theorem key_cases : (b.key X.G s = .own s ∧ ∀ k, b.find X.G s ≠ some (.key k)) ∨ ∃ k, b.key X.G s = k ∧ b.find X.G s = some (.key k) ∧ Made k := by
  unfold Book.key
  split
  · next k e => exact .inr ⟨k, rfl, e, f.find_shape e⟩
  · next e => exact .inl ⟨rfl, e⟩
theorem key_simple : Simple (b.key X.G s) := by
  rcases f.key_cases (s := s) with ⟨e, -⟩ | ⟨k, e, -, m⟩
  exacts [.inr ⟨s, e⟩, .inl (e ▸ m)]
omit f in
theorem bits_made {k} (m : Made k) : X.bits k = X.str (.key k) := by cases k <;> first | rfl | exact m.elim
theorem key_bits : X.bits (b.key X.G s) = s := by
  rcases f.key_cases (s := s) with ⟨e, -⟩ | ⟨k, e, h, m⟩
  · rw [e]; rfl
  · rw [e, bits_made m, f.find_str h]
theorem key_has (h : Made (b.key X.G s)) : b.Has (.key (b.key X.G s)) := by
  rcases f.key_cases (s := s) with ⟨e, -⟩ | ⟨k, e, h', m⟩
  · rw [e] at h; exact h.elim
  · rw [e]; exact f.find_has h'
theorem bitsOf_key : b.bitsOf X.G (b.key X.G s) = s := by
  rcases f.key_cases (s := s) with ⟨e, -⟩ | ⟨k, e, h, m⟩
  · rw [e]; rfl
  · rw [e, ← f.find_str h, ← f.toFit.str (f.find_has h) rfl]; cases k <;> first | rfl | exact m.elim
theorem name_inj : Injective (b.name X.G) := fun d d' h => by
  have odd {d d'} (h : b.name X.G d = b.name X.G d') {w} (e : b.name X.G d = X.G.H w) : d = d' := (f.name_eq.1 e).2.trans (f.name_eq.1 (h ▸ e)).2.symm
  have form (d) : (∃ w, b.name X.G d = X.G.H w) ∨ b.name X.G d = 2 * d := by
    unfold Book.name; split
    exacts [.inl ⟨_, rfl⟩, .inr rfl]
  rcases form d with ⟨w, e⟩ | e
  · exact odd h e
  · rcases form d' with ⟨w, e'⟩ | e'
    · exact (odd h.symm e').symm
    · omega
theorem key_inj : Injective (b.key X.G) := fun _ _ h => f.key_bits.symm.trans (h ▸ f.key_bits)
theorem nonce_inj : Injective (b.nonce X.G) := fun x x' h => by
  have form (x : Nonce) : (∃ p n, b.nonce X.G x = (p, n) ∧ x.1 = 0 ∧ b.find X.G x.2 = some (.nonce p n) ∧ p < F.n) ∨ b.nonce X.G x = (F.n + x.1, x.2) := by
    unfold Book.nonce; split
    · next p n a e => exact .inl ⟨p, n, rfl, a, e, f.find_shape e⟩
    · exact .inr rfl
  rcases form x with ⟨p, n, e, a, c, l⟩ | e <;> rcases form x' with ⟨p', n', e', a', c', l'⟩ | e' <;> rw [e, e', Prod.mk.injEq] at h
  · obtain ⟨rfl, rfl⟩ := h; exact Prod.ext (a.trans a'.symm) (f.find_inj c c')
  · exact absurd h.1 (Nat.ne_of_lt (Nat.lt_add_right _ l))
  · exact absurd h.1.symm (Nat.ne_of_lt (Nat.lt_add_right _ l'))
  · exact Prod.ext (Nat.add_left_cancel h.1) h.2
omit f in
theorem simple_ne {k x : Key (On T)} (h : Simple k) : k ≠ junk x := by rintro rfl; rcases h with h | ⟨_, h⟩; exacts [h, nomatch h]
omit f in
theorem junk_inj : Injective (junk : Key (On T) → Key (On T)) := fun _ _ h => by simpa [junk] using h
omit f in
theorem via_cases (k) (g : Term T → Option (Key (On T))) :
    b.via X.G k g = junk k ∨ ∃ d σ, k = .own d ∧ b.find X.G d = some σ ∧ g σ = some (b.via X.G k g) := by
  unfold Book.via
  split
  · next d =>
    rcases e : b.find X.G d with _ | σ
    · exact .inl rfl
    · rcases e' : g σ with _ | x
      · exact .inl (by simp [e'])
      · exact .inr ⟨d, σ, rfl, e, by simp [e']⟩
  · exact .inl rfl
omit f in
theorem via_eq {k x} {g : Term T → Option (Key (On T))} (e : b.via X.G k g = x) : x = junk k ∨ ∃ d σ, k = .own d ∧ b.find X.G d = some σ ∧ g σ = some x :=
  e ▸ via_cases k g
theorem via_inj {g : Term T → Option (Key (On T))} (one : ∀ σ σ' k, g σ = some k → g σ' = some k → σ = σ')
    (real : ∀ σ k x, X.Shaped b σ → g σ = some k → k ≠ junk x) : Injective (b.via X.G · g) := fun k k' h => by
  dsimp only at h
  rcases via_cases (X := X) (b := b) k g with e | ⟨d, σ, rfl, a, c⟩ <;> rcases via_cases (X := X) (b := b) k' g with e' | ⟨d', σ', rfl, a', c'⟩
  · exact junk_inj (e.symm.trans (h.trans e'))
  · exact (real _ _ _ (f.find_shape a') c' (h.symm.trans e)).elim
  · exact (real _ _ _ (f.find_shape a) c (h.trans e')).elim
  · cases one _ _ _ c (h ▸ c'); rw [f.find_inj a a']
theorem half_inj (t nc i j) : Injective (b.half X.G t nc i j) := f.via_inj
  (fun σ σ' k h h' => by cases σ <;> cases σ' <;> simp_all)
  fun σ k x m h => by cases σ <;> simp at h; exact h.2 ▸ simple_ne m
theorem seedHash_inj (i) : Injective (b.seedHash X.G i) := f.via_inj
  (fun σ σ' k h h' => by cases σ <;> cases σ' <;> simp at h h'; obtain ⟨rfl, rfl⟩ := h; simp_all)
  fun σ k x m h => by cases σ <;> simp at h; rw [← h.2]; simp [junk]
theorem mark_inj (rid W) : Injective (b.mark X.G rid W) := f.via_inj
  (fun σ σ' k h h' => by cases σ <;> cases σ' <;> simp_all)
  fun σ k x m h => by cases σ <;> simp at h; exact h.2 ▸ simple_ne m
theorem print_inj (rid j l) : Injective (b.print X.G rid j l) := f.via_inj
  (fun σ σ' k h h' => by cases σ <;> cases σ' <;> simp_all)
  fun σ k x m h => by cases σ <;> simp at h; exact h.2 ▸ simple_ne m
omit f in
theorem ct_cases (c : Ct (On T)) : b.ct X.G c = ⟨F.n + c.target, junk c.secret⟩ ∨ ∃ d p K j n, c = ⟨0, .own d⟩ ∧ b.find X.G d = some (.cap (.kept p K j n)) ∧
    b.ct X.G c = ⟨((K.line j).getD (0, 0)).1, .kept p K j n⟩ := by
  unfold Book.ct
  split
  · next p K j n a e =>
    rcases via_eq e with e' | ⟨d, σ, a', e', g⟩
    · simp [junk] at e'
    · cases σ <;> simp at g
      exact .inr ⟨d, p, K, j, n, by cases c; simp_all, g ▸ e', rfl⟩
  · exact .inl rfl
theorem ct_inj : Injective (b.ct X.G) := fun c c' h => by
  rcases ct_cases (X := X) (b := b) c with e | ⟨d, p, K, j, n, rfl, a, e⟩ <;> rcases ct_cases (X := X) (b := b) c' with e' | ⟨d', p', K', j', n', rfl, a', e'⟩ <;>
    rw [e, e'] at h <;> simp only [junk, Ct.mk.injEq, reduceCtorEq, and_false, Key.both.injEq, and_true, Nat.add_left_cancel_iff] at h
  · cases c; cases c'; simp_all
  · rw [f.find_inj a (h.2 ▸ a')]
theorem seal_inj : Injective (b.seal X.G) := fun x x' h => by
  have form (x : Seal (On T)) : (∃ d k, x = .honest (.own d) ∧ b.find X.G d = some (.seal k) ∧ b.seal X.G x = .honest k) ∨
      (∃ d k c, x = .honest (.own d) ∧ b.find X.G d = some (.cell k c) ∧ Simple k ∧ b.seal X.G x = .named k c) ∨
      (∃ k, x = .honest k ∧ b.seal X.G x = .named (junk k) 0) ∨ ∃ k c, x = .named k c ∧ b.seal X.G x = .named (.stray 0 0 k) c := by
    unfold Book.seal; split
    · split
      · next e => exact .inl ⟨_, _, rfl, e, rfl⟩
      · next e => exact .inr (.inl ⟨_, _, _, rfl, e, (f.find_shape e).1, rfl⟩)
      · exact .inr (.inr (.inl ⟨_, rfl, rfl⟩))
    · exact .inr (.inr (.inl ⟨_, rfl, rfl⟩))
    · exact .inr (.inr (.inr ⟨_, _, rfl, rfl⟩))
  have ns {k x : Key (On T)} (h : Simple k) : k ≠ .stray 0 0 x := by rintro rfl; rcases h with h | ⟨_, h⟩; exacts [h, nomatch h]
  rcases form x with ⟨d, k, rfl, a, e⟩ | ⟨d, k, c, rfl, a, m, e⟩ | ⟨k, rfl, e⟩ | ⟨k, c, rfl, e⟩ <;>
    rcases form x' with ⟨d', k', rfl, a', e'⟩ | ⟨d', k', c', rfl, a', m', e'⟩ | ⟨k', rfl, e'⟩ | ⟨k', c', rfl, e'⟩ <;> rw [e, e'] at h <;>
    simp only [reduceCtorEq, Seal.honest.injEq, Seal.named.injEq] at h
  · subst h; rw [f.find_inj a a']
  · obtain ⟨rfl, rfl⟩ := h; rw [f.find_inj a a']
  · exact (simple_ne m h.1).elim
  · exact (ns m h.1).elim
  · exact (simple_ne m' h.1.symm).elim
  · rw [junk_inj h.1]
  · simp [junk] at h
  · exact (ns m' h.1.symm).elim
  · simp [junk] at h
  · simp_all
theorem covers_simple {w w'} (h : b.Covers X.G w w') : Simple w'.stream := by
  obtain ⟨-, ne, len, h⟩ := h
  obtain ⟨k, l, e⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨k', l', e'⟩ := List.exists_cons_of_ne_nil (l := w'.keys) (by intro e'; simp [e, e'] at len)
  obtain ⟨c, -, a⟩ := h 0 k k' (by simp [e]) (by simp [e'])
  exact (f.find_shape a).1
theorem wrap_inj : Injective (b.wrap X.G) := fun w w' h => by
  unfold Book.wrap at h
  split at h <;> split at h
  · next a a' =>
    have c := a.choose_spec; have c' := a'.choose_spec
    rw [← h] at c'
    obtain ⟨s₁, -, len, c⟩ := c; obtain ⟨s₂, -, len', c'⟩ := c'
    have : w.keys = w'.keys := List.ext_getElem (len.trans len'.symm) fun i h₁ h₂ => by
      obtain ⟨x, e, m⟩ := c i _ _ (List.getElem?_eq_getElem h₁) (List.getElem?_eq_getElem (len ▸ h₁))
      obtain ⟨x', e', m'⟩ := c' i _ _ (List.getElem?_eq_getElem h₂) (List.getElem?_eq_getElem (len ▸ h₁))
      rw [e, e', f.find_inj m m']
    cases w; cases w'; simp_all
  · next a _ => exact (simple_ne (f.covers_simple a.choose_spec) (congrArg Wrap.stream h)).elim
  · next _ a => exact (simple_ne (f.covers_simple a.choose_spec) (congrArg Wrap.stream h).symm).elim
  · cases w; cases w'; simp_all [junk]
end Fine
end Case
end KeyMoves.Bytes
