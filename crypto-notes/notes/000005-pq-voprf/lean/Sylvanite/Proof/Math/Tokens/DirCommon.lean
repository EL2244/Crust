import Sylvanite.Proof.Math.Tokens.DirOlder
/-! Lists from one checked history select alike, on the model. -/
namespace Sylvanite.Tok.Dir

/-- `Served`, by a version that came no later than `u`. -/
def Held (h : List Mirror) (c : Consistent) (u : ℕ) : Prop :=
  ∃ pre m post, h = pre ++ m :: post ∧ m.served = c.listed ∧ (∀ y ∈ pre, c.time ≤ y.time + maxAge) ∧ m.time ≤ u

def Launched (h : List Mirror) (k : ℕ) : Prop := ∀ m ∈ h.getLast?, ∃ x ∈ m.served.keys, x.kind = k

theorem Held.served {h c u} (s : Held h c u) : Served h c.listed c.time :=
  let ⟨p, m, q, a, b, d, _⟩ := s; ⟨p, m, q, a, b, d⟩

theorem Hist.mono {w m h} (H : Hist w (m :: h)) : ∀ y ∈ h, y.time ≤ m.time := by
  induction h generalizing m with
  | nil => simp
  | cons x h ih =>
    cases H with
    | next H e =>
      obtain ⟨-, t, -, -, l, -⟩ := next_some e
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · have := ih H y hy; omega

theorem Launched.seen {w k p m q} (H : Hist w (p ++ m :: q)) (l : Launched (p ++ m :: q) k) : hasKind m.seen k = true := by
  obtain ⟨r, z, E⟩ : ∃ r z, m :: q = r ++ [z] := ⟨_, _, (List.dropLast_append_getLast (by simp)).symm⟩
  obtain ⟨x, hx, kx⟩ := l z (by rw [E, ← List.append_assoc]; simp)
  exact hasKind_iff.2 ⟨x, Served.seen H.suffix (a := 0) ⟨r, z, [], E, rfl, by simp⟩ x hx, kx⟩

/-- A key that has started is in every held version, unless it has ended at the publisher. -/
theorem Held.has {w h c c' u u' e} (H : Hist w h) (l : Launched h e.kind) (s : Held h c u) (s' : Held h c' u')
    (i : e ∈ c.listed.keys) (n : e.nb < c.time + w) (n' : e.nb < c'.time + w) (z : 0 < e.na) :
    e ∈ c'.listed.keys ∨ e.na ≤ u' := by
  obtain ⟨p, m, q, rfl, a, t, -⟩ := s
  obtain ⟨p', m', q', E, a', t', v⟩ := s'
  rw [← a] at i; rw [← a']
  rcases List.append_eq_append_iff.1 E with ⟨r, rfl, E'⟩ | ⟨r, rfl, E'⟩
  · have H' : Hist w (r ++ m' :: q') := E' ▸ H.suffix
    have A := H'.after (fun y hy => t' y (by simp [hy])) E'.symm
    rcases A.notice e i z (Launched.seen (E ▸ H) (E ▸ l)) with h | h
    exacts [.inl h, by omega]
  · have G : Hist w (m' :: q') := (E ▸ H).suffix
    rcases (E' ▸ G : Hist w (r ++ m :: q)).stays (fun y hy => t y (by simp [hy])) E'.symm i n with h | ⟨y, hy, h⟩
    · exact .inl h
    · have : y ∈ m' :: q' := E' ▸ by simp [hy]
      rcases List.mem_cons.1 this with rfl | j
      · omega
      · have := G.mono y j; omega

theorem Held.ord {w h c u} (H : Hist w h) (s : Held h c u) : Ordered c.listed.keys :=
  let ⟨_, i, E⟩ := s.served.mem; let ⟨_, G⟩ := H.at i; E ▸ G.good.ord

theorem Held.sub {h c u} (s : Held h c u) : ∀ e ∈ c.listed.keys, ∃ m ∈ h, e ∈ m.served.keys :=
  let ⟨m, i, E⟩ := s.served.mem; fun _ j => ⟨m, i, E ▸ j⟩

theorem alike {w o h c c' k n n'} (H : Hist w h) (l : Launched h k) (s : Held h c (n + o)) (s' : Held h c' (n' + o))
    (a : n < c.time + w) (a' : n' < c'.time + w) (hn : n ≤ n') : current c k n = current c' k n' ∨
      ∃ x, (∃ m ∈ h, x ∈ m.served.keys) ∧ x.kind = k ∧ (n < x.nb ∧ x.nb ≤ n' ∨ n < x.na ∧ x.na ≤ n' + o) := by
  rcases x : current c k n with _ | e <;> rcases x' : current c' k n' with _ | e'
  · exact .inl rfl
  · obtain ⟨j, rfl, u⟩ := mem_valid.1 (current_some x').1
    unfold Entry.ValidAt at u
    by_cases p : n < e'.nb
    · exact .inr ⟨e', s'.sub _ j, rfl, .inl ⟨p, u.1⟩⟩
    rcases Held.has H l s' s j (by omega) (by omega) (by omega) with q | q
    · obtain ⟨z, hz, kz, p₁, p₂⟩ := current_none (s.ord H) x (mem_valid.2 ⟨q, rfl, by omega, by omega⟩)
      have := not_newer H s.served s'.served a a' hz p₂ (current_newest x').2 kz (by omega); omega
    · exact .inr ⟨e', s'.sub _ j, rfl, .inr ⟨by omega, by omega⟩⟩
  · obtain ⟨j, rfl, u⟩ := mem_valid.1 (current_some x).1
    unfold Entry.ValidAt at u
    by_cases p : e.na ≤ n' + o
    · exact .inr ⟨e, s.sub _ j, rfl, .inr ⟨u.2, p⟩⟩
    rcases Held.has H l s s' j (by omega) (by omega) (by omega) with q | q
    · obtain ⟨z, hz, kz, p₁, p₂⟩ := current_none (s'.ord H) x' (mem_valid.2 ⟨q, rfl, by omega, by omega⟩)
      by_cases r : n < z.nb
      · exact .inr ⟨z, s'.sub _ hz, kz, .inl ⟨r, p₂⟩⟩
      have := not_newer H s'.served s.served a' a hz p₂ (current_newest x).2 kz (by omega); omega
    · omega
  · obtain ⟨j, t, -⟩ := mem_valid.1 (current_some x).1
    obtain ⟨j', t', -⟩ := mem_valid.1 (current_some x').1
    rcases one_key H s.served s'.served a a' hn x x' with q | q | q
    · exact .inl (congrArg _ q)
    · exact .inr ⟨e', s'.sub _ j', t', .inl q⟩
    · exact .inr ⟨e, s.sub _ j, t, .inr ⟨q.1, by omega⟩⟩

theorem span {w o h c k n u e} (H : Hist w h) (l : Launched h k) (s : Held h c u) (a : n < c.time + w)
    (x : current c k n = some e) : ∃ b, e.nb + max w 1 ≤ b ∧ b ≤ e.na ∧ e.na ≤ b + tail ∧
    ∀ c' n', Held h c' (n' + o) → n' < c'.time + w → e.nb ≤ n' →
      (n' < b → current c' k n' = some e ∨ e.na ≤ n' + o) ∧ ∀ e', current c' k n' = some e' → e.nb ≤ e'.nb := by
  obtain ⟨j, rfl, u⟩ := mem_valid.1 (current_some x).1
  unfold Entry.ValidAt at u
  obtain ⟨b, b₁, b₂, b₃, f⟩ := (served_rules H).span (s.sub _ j)
  exact ⟨b, b₁, b₂, b₃, fun c' n' s' a' p => ⟨fun q => (Held.has H l s s' j (by omega) (by omega) (by omega)).imp_left
    fun r => f c' (s'.ord H) s'.sub r n' p q, fun e' x' =>
    not_newer H s.served s'.served a a' j u.1 (current_newest x').2 (current_newest x').1.symm p⟩⟩

theorem back {w h c c' k u u' n n' e} (H : Hist w h) (l : Launched h k) (s : Held h c u) (s' : Held h c' u')
    (a : n < c.time + w) (a' : n' < c'.time + w) (x : current c k n = some e) :
    (n = n' → u' < e.na → current c' k n' = some e) ∧ ∀ e', n ≤ n' → current c' k n' = some e' → e.nb ≤ e'.nb := by
  obtain ⟨j, rfl, v⟩ := mem_valid.1 (current_some x).1
  unfold Entry.ValidAt at v
  refine ⟨?_, fun e' p x' => not_newer H s.served s'.served a a' j v.1 (current_newest x').2
    (current_newest x').1.symm (by omega)⟩
  rintro rfl p
  have q := (Held.has H l s s' j (by omega) (by omega) (by omega)).resolve_right (by omega)
  rcases x' : current c' e.kind n with _ | e'
  · obtain ⟨z, hz, kz, p₁, p₂⟩ := current_none (s'.ord H) x' (mem_valid.2 ⟨q, rfl, v⟩)
    have := not_newer H s'.served s.served a' a hz p₂ (current_newest x).2 kz (by omega); omega
  · rcases one_key H s.served s'.served a a' le_rfl x x' with r | r | r
    exacts [congrArg _ r.symm, by omega, by omega]

end Sylvanite.Tok.Dir
