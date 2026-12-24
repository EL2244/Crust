import Sylvanite.Proof.Math.Tokens.DirRules
/-! The keys under which clients show tokens, on the model. -/
namespace Sylvanite.Tok.Dir

theorem hasKind_iff {l k} : hasKind l k = true ↔ ∃ x ∈ l, x.kind = k := by simp [hasKind]

/-- A key stays listed until its end. -/
theorem Hist.stays {w x pre m post m' rest e} (H : Hist w (pre ++ m :: post)) (hx : ∀ y ∈ pre, x ≤ y.time + maxAge)
    (E : pre ++ m :: post = m' :: rest) (i : e ∈ m.served.keys) (n : e.nb < x + w) :
    e ∈ m'.served.keys ∨ ∃ y ∈ pre, e.na ≤ y.time := by
  induction pre generalizing m' rest with
  | nil => obtain ⟨rfl, -⟩ := List.cons.inj E; exact .inl i
  | cons y pre ih =>
    obtain ⟨rfl, -⟩ := List.cons.inj E
    have hy := hx y (by simp)
    obtain ⟨p, ps, ep⟩ : ∃ p ps, pre ++ m :: post = p :: ps := by cases pre <;> simp
    rw [List.cons_append, ep] at H
    cases H with
    | next H e' =>
    rcases ih (ep ▸ H) (fun z hz => hx z (by simp [hz])) ep with h | ⟨z, hz, h⟩
    · obtain ⟨a, t, -⟩ := next_some e'
      by_cases hd : e ∈ y.served.keys
      · exact .inl hd
      · exact .inr ⟨y, by simp, t ▸ (next_rules e').2.2.2 e h (a ▸ hd)⟩
    · exact .inr ⟨z, by simp [hz], h⟩

theorem After.notNewer {w x m m' n n' e e'} (A : After w x m m') (G' : Good w m') (hn : n < x + w)
    (i : e ∈ m.served.keys) (u : e.nb ≤ n) (h' : Newest m'.served.keys n' e') (hk : e.kind = e'.kind)
    (v : e.nb ≤ n') (z : 0 < e.na) : e.nb ≤ e'.nb := by
  by_contra lt
  obtain ⟨m2, v2, x2⟩ := h'
  unfold Entry.ValidAt at v2
  rcases A.drop e i (by omega) (by omega) with h | h
  · have := x2 e h hk v (by rintro rfl; omega); omega
  · have := List.any_eq_false.1 G'.behind e h
    simp only [List.any_eq_true, not_exists, not_and, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this e' m2 ⟨hk.symm, by omega⟩ (by omega)

theorem not_newer {w h d d' a a' n n' e e'} (H : Hist w h) (s : Served h d a) (s' : Served h d' a')
    (hn : n < a + w) (hn' : n' < a' + w) (i : e ∈ d.keys) (u : e.nb ≤ n) (x' : Newest d'.keys n' e')
    (hk : e.kind = e'.kind) (v : e.nb ≤ n') : e.nb ≤ e'.nb := by
  have z : 0 < e.na := by
    obtain ⟨m, hm, E⟩ := s.mem
    have := (served_rules H).long e ⟨m, hm, E ▸ i⟩; omega
  obtain ⟨p, m, q, rfl, rfl, t⟩ := s
  obtain ⟨p', m', q', E, rfl, t'⟩ := s'
  have G' := (E ▸ H).suffix.good
  rcases List.append_eq_append_iff.1 E with ⟨r, rfl, E'⟩ | ⟨r, rfl, E'⟩
  · have H' : Hist w (r ++ m' :: q') := E' ▸ H.suffix
    have A := H'.after (fun y hy => t' y (by simp [hy])) E'.symm
    rcases A.notice e i (by omega) (hasKind_iff.2 ⟨e', G'.sub _ x'.1, hk.symm⟩) with h | h
    · by_cases ne : e = e'
      exacts [ne ▸ le_rfl, (x'.2.2 e h hk v ne).le]
    · omega
  · have H' : Hist w (r ++ m :: q) := E' ▸ (E ▸ H).suffix
    exact (H'.after (fun y hy => t y (by simp [hy])) E'.symm).notNewer G' hn i u x' hk v z

/-- Two keys selected from recent copies are equal unless the later one starts between the readings. -/
theorem same_key {w h c c' k n n' e e'} (H : Hist w h) (s : Served h c.listed c.time) (s' : Served h c'.listed c'.time)
    (a : n < c.time + w) (a' : n' < c'.time + w) (hn : n ≤ n') (x : current c k n = some e)
    (x' : current c' k n' = some e') : e = e' ∨ (n < e'.nb ∧ e'.nb ≤ n') := by
  obtain ⟨t, y⟩ := current_newest x
  obtain ⟨t', y'⟩ := current_newest x'
  have v := y.2.1
  have v' := y'.2.1
  unfold Entry.ValidAt at v v'
  by_cases p : n < e'.nb
  · exact .inr ⟨p, v'.1⟩
  have l1 := not_newer H s s' a a' y.1 v.1 y' (t.trans t'.symm) (by omega)
  have l2 := not_newer H s' s a' a y'.1 v'.1 y (t'.trans t.symm) (by omega)
  obtain ⟨m, hm, E⟩ := s.mem
  obtain ⟨m', hm', E'⟩ := s'.mem
  left; by_contra ne
  have := (served_rules H).gap e e' ⟨m, hm, E ▸ y.1⟩ ⟨m', hm', E' ▸ y'.1⟩ (t.trans t'.symm) ne
  omega

end Sylvanite.Tok.Dir
