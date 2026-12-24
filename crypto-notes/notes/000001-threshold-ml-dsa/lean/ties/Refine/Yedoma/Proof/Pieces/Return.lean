import Refine.Yedoma.Statement.Pieces
import Refine.Yedoma.Proof.Gives
import Refine.Yedoma.Proof.Builder.Clear
/-! # The steps on pieces and numbers return -/
namespace Refine.Yedoma.Pieces
open Aeneas Aeneas.Std Rust yedoma Builder
open _root_.seed_engine.program (Wire Public)
open Refine.SeedEngine (bit)
open Common (q)

theorem cut_le (count parts k : ℕ) : count * k / parts ≤ count * (k + 1) / parts :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
theorem cut_top {count parts k : ℕ} (h : k ≤ parts) : count * k / parts ≤ count :=
  Nat.div_le_of_le_mul (by rw [mul_comm parts]; exact Nat.mul_le_mul_left _ h)
theorem size_lt {count parts k : ℕ} (h : k < parts) (hc : count < lanes) : size count parts k < lanes :=
  ((Nat.sub_le _ _).trans (cut_top h)).trans_lt hc
theorem Cover.within {n n' : Net} {count r l} (h : Cover n count r l) (a : n.Within n') : Cover n' count r l :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk => by
    obtain ⟨⟨o, e⟩, e'⟩ := h.2.2.2 k hk
    obtain ⟨o', e, -⟩ := a.node e
    exact ⟨⟨o', e⟩, a.shown e'⟩⟩
/-- A map in Option returns if each item does. -/
theorem mapM_some {α γ : Type} {g : γ → Option α} (Q : ℕ → α → Prop) {l : List γ} (h : ∀ i (hi : i < l.length), ∃ a ∈ g l[i], Q i a) :
    ∃ m ∈ l.mapM g, m.length = l.length ∧ ∀ i (hi : i < m.length), Q i m[i] := by
  induction l generalizing Q with
  | nil => exact ⟨[], rfl, rfl, nofun⟩
  | cons c l ih =>
    obtain ⟨a, e, ha⟩ := h 0 (by simp)
    obtain ⟨m, e', len, hm⟩ := ih (fun i => Q (i + 1)) fun i hi => h (i + 1) (by simpa using hi)
    refine ⟨a :: m, ?_, by simp [len], fun i hi => ?_⟩
    · simp only [List.getElem_cons_zero, Option.mem_def] at e e'
      simp [List.mapM_cons, e, e']
    · cases i with
      | zero => exact ha
      | succ i => exact hm i (by simpa using hi)
theorem flatten_cover {m : List (List ℕ)} {count : ℕ} (h : ∀ i (hi : i < m.length), m[i].length = size count m.length i) (k : ℕ)
    (hk : k ≤ m.length) : (m.take k).flatten.length = count * k / m.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := cut_le count m.length k
    rw [List.take_succ_eq_append_getElem (by omega), List.flatten_append, List.length_append, ih (by omega)]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, h k (by omega), size]
    omega
theorem digits_lt (l : List ℕ) (h : ∀ a ∈ l, a < 2) : Nat.ofDigits 2 l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun b m => h b (by simp [m])
    have := h a (by simp)
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

theorem opened_returns {y : Replies} {n done count r l} (S : y.Stand n done) (h : Cover n count r l) (hr : r + 1 ≤ done)
    (red : ∀ p v, y.residues q p = some v → ∀ a ∈ v, a < q) : ∃ v ∈ opened y l, v.length = count ∧ ∀ a ∈ v, a < q := by
  obtain ⟨m, e, len, hm⟩ := mapM_some (g := fun x : Wire × Public => y.residues q x.2)
    (fun i v => v.length = size count l.length i ∧ ∀ a ∈ v, a < q) (l := l) fun i hi => by
      obtain ⟨v, ev, hv⟩ := (S _ _ (h.2.2.2 i hi).2 rfl hr (size_lt hi h.1)).2 (.inl rfl)
      exact ⟨v, ev, hv, red _ _ ev⟩
  refine ⟨m.flatten, by simp [opened, h.2.1, Option.mem_def.1 e], ?_, fun a ha => ?_⟩
  · have := flatten_cover (count := count) (m := m) (fun i hi => len ▸ (hm i hi).1) m.length le_rfl
    rw [List.take_length, Nat.mul_div_cancel _ (len ▸ h.2.2.1)] at this
    exact this
  · obtain ⟨v, hv, ha⟩ := List.mem_flatten.1 ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact (hm i hi).2 a ha
theorem number_returns {y : Replies} {n done digits lane} (S : y.Stand n done) (len : digits.length ≤ 32)
    (h : ∀ p ∈ digits, ∃ x ∈ n.shown p, x.ring = .Bit ∧ x.reply ∧ x.ready ≤ done ∧ lane < x.count ∧ x.count < lanes) :
    ∃ k ∈ number y digits lane, k < 2 ^ digits.length := by
  obtain ⟨m, e, hl, hm⟩ := mapM_some (g := fun p => (y.bits p).bind fun l => if lane / 64 < l.length then some (bit l lane).toNat else none)
    (fun _ a => a < 2) (l := digits) fun i hi => by
      obtain ⟨x, ex, h1, h2, h3, h4, h5⟩ := h _ (List.getElem_mem hi)
      obtain ⟨l, el, hl, -⟩ := (S _ _ ex h2 h3 h5).1 h1
      exact ⟨(bit l lane).toNat, by simp [Option.mem_def.1 el, hl]; omega, Bool.toNat_lt _⟩
  refine ⟨Nat.ofDigits 2 m, by simp [number, len, Option.mem_def.1 e], hl ▸ digits_lt m fun a ha => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact hm i hi

variable [X : Engine] {E : Sight} {V : Values}
theorem latest_returns (B : Builds E) (u : Built) (l) (h : ∀ p ∈ l, ∃ x ∈ u.net.shown p, x.ready ≤ u.net.last) :
    (reading E V).Gives 0 u (latest l) fun r u' =>
      u' = u ∧ r ≤ u.net.last ∧ (∀ p ∈ l, ∀ x ∈ u.net.shown p, x.ready ≤ r) ∧ (l ≠ [] → ∃ p ∈ l, ∃ x ∈ u.net.shown p, x.ready = r) := by
  have C := builderClear' (V := V) B
  refine gives_sound fun s _ => ?_
  have := s.small
  have := late_big
  refine ((C.foldlM (k := 0) (l := l) (fun i r u' => u' = u ∧ r ≤ u.net.last ∧ (∀ p ∈ l.take i, ∀ x ∈ u.net.shown p, x.ready ≤ r) ∧
    (i = 0 ∧ r = 0 ∨ ∃ p ∈ l, ∃ x ∈ u.net.shown p, x.ready = r)) ⟨rfl, by simp⟩ ?_).more (by simp)).imp ?_
  · rintro i hi r u' - ⟨rfl, h1, h2, h3⟩
    obtain ⟨x, e, hx⟩ := h _ (List.getElem_mem hi)
    refine C.map ((gives_readyPublic B e (by omega)).imp ?_)
    rintro _ _ - ⟨rfl, rfl⟩
    refine ⟨rfl, max_le h1 hx, fun p m z ez => ?_, .inr ?_⟩
    · rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton] at m
      rcases m with m | rfl
      · exact (h2 p m z ez).trans (le_max_left _ _)
      · cases Option.mem_unique e ez; exact le_max_right _ _
    · rcases le_total r x.ready with k | k
      · exact ⟨_, List.getElem_mem hi, x, e, (max_eq_right k).symm⟩
      · rw [max_eq_left k]
        exact h3.elim (fun z => ⟨_, List.getElem_mem hi, x, e, by omega⟩) id
  · rintro r u' - ⟨rfl, h1, h2, h3⟩
    exact ⟨rfl, h1, by simpa using h2, fun ne => h3.elim (fun z => (ne (List.length_eq_zero_iff.1 z.1)).elim) id⟩

theorem pieces_returns (B : Builds E) (u : Built) (parts members count r : ℕ) (h0 : 0 < parts) (h1 : parts ≤ 32) (h2 : members ≤ 32)
    (h3 : count < lanes) (h4 : r ≤ 8 * u.net.calls + 4) : (reading E V).Gives (133 * parts + 3 * count) u (pieces parts members count r) fun l u' =>
      l.length = parts ∧ Cover u'.net count r l ∧ r + 1 ≤ u'.net.last := by
  have C := builderClear' (V := V) B
  refine gives_sound fun s _ => ?_
  have := s.small
  have := late_big
  refine C.bind (gives_get (k := 0)) (by omega) ?_
  rintro _ u - ⟨rfl, rfl⟩
  refine C.bind (C.need (k := 0) ⟨h1, h2, h3, s.sets.2.1⟩) (by omega) ?_
  rintro _ u - rfl
  refine ((C.mapM (k := 133 + 3 * (count / parts)) (l := List.range parts) (fun k (x : Wire × Public) (u' : Built) =>
    ((∃ o, u'.net.node x.1 = some ⟨.Residue, size count parts k, r, .given, .free, 0#u32, o⟩) ∧
      u'.net.shown x.2 = some ⟨.Residue, size count parts k, r + 1, true, .form [] (some x.1)⟩) ∧ r + 1 ≤ u'.net.last) ?_ ?_).more
    (by have := Nat.mul_div_le count parts; simp [Nat.mul_add, Nat.mul_left_comm parts 3]; omega)).imp ?_
  · rintro i x a b k later ⟨⟨⟨o, e⟩, e'⟩, hl⟩
    have w : a.net.Within b.net := later.2.2.1.1
    obtain ⟨o', e, -⟩ := w.node e
    exact ⟨⟨⟨o', e⟩, w.shown e'⟩, hl.trans w.last⟩
  · intro i hi a later
    have ca : u.net.calls ≤ a.net.calls := later.2.2.1.2.2.2.2
    simp only [List.getElem_range, List.length_range] at hi ⊢
    refine C.bind (gives_given B (size_lt hi h3) (by omega) (.inr (.inl rfl))) (by omega) ?_
    rintro w b later' ⟨add, -⟩
    have cb : a.net.calls ≤ b.net.calls := later'.2.2.1.2.2.2.2
    have e := add.node
    have k : b.net.kept [] (some w) = ⟨.Residue, size count parts i, r + 1, .kept, .form [] (some w), 0#u32, false⟩ := by
      simp [Net.kept, Net.wires, Net.ring, Net.count, Net.ready, e]
    refine C.bind (gives_open B (l := []) (a := some w) (r := 0) ⟨by simp [Net.wires], by simp, by simpa [Net.wires] using Net.has_of e⟩
      (by rw [k]; simp; omega)) (by
        have := Nat.add_div (a := count * i) (b := count) h0
        simp only [k, Node.price, span, size, Nat.mul_succ, List.length_nil, reduceCtorEq, if_false]
        split at this <;> omega) ?_
    rintro p c later'' ⟨sh, -⟩
    simp only [k, show max (r + 1) (0 + 1) = r + 1 by omega] at sh
    obtain ⟨o, e', -⟩ := Net.Within.node later''.2.2.1.1 e
    exact C.pure ⟨⟨⟨o, e'⟩, sh.shown⟩, (sh.sent nofun).last ▸ le_max_right _ _⟩
  · rintro l u' - ⟨len, hl⟩
    simp only [List.length_range] at len
    exact ⟨len, ⟨h3, len ▸ h1, len ▸ h0, fun k hk => len ▸ (hl k hk).1⟩, (hl 0 (len ▸ h0)).2⟩

/-- A fold on a run that keeps what it shows. -/
theorem plays_foldlM {α γ : Type} {x : Seen} {f : α → γ → Play.Plays α} (P : ℕ → α → Prop) {l : List γ} {a : α} (h0 : P 0 a)
    (hs : ∀ i (h : i < l.length) a, P i a → E.Plays x (f a l[i]) fun b r => P (i + 1) b ∧ E.Runs r x) :
    E.Plays x (l.foldlM f a) fun b r => P l.length b ∧ E.Runs r x := by
  induction l generalizing P a with
  | nil => exact fun r h => ⟨a, r, rfl, h0, h⟩
  | cons c l ih =>
    intro r h
    obtain ⟨b, r', e, hb, h'⟩ := hs 0 (by simp) a h0 r h
    obtain ⟨b', r'', e', hb'⟩ := ih (fun i => P (i + 1)) hb (fun i hi a => hs (i + 1) (by simpa using hi) a) r' h'
    exact ⟨b', r'', run_foldlM_cons.2 ⟨b, r', e, e'⟩, hb'⟩
theorem give_returns (S : Serves E) {x count r l form} (h : Cover x.net count r l) (hx : x.Until r) (len : form.length = count)
    (red : ∀ a ∈ form, a < q) : E.Plays x (give l form) fun _ r => E.Runs r x := by
  intro t ht
  obtain ⟨a, t', e, -, ht'⟩ := plays_foldlM (E := E) (x := x) (l := l) (a := 0) (fun i a => a = count * i / l.length) (f := fun a y => do
    let n ← Play.count y.1
    need (a + n ≤ form.length)
    Play.giveResidues y.1 ((form.drop a).take n)
    pure (a + n)) (by simp) (fun i hi a ha t ht => by
      obtain ⟨⟨o, e⟩, -⟩ := h.2.2.2 i hi
      have lt := size_lt hi h.1
      obtain ⟨_, ec, rfl⟩ := (S.points t x _ _ ht e lt).1
      have := cut_le count l.length i
      have := cut_top (count := count) (show i + 1 ≤ l.length from hi)
      have sum : a + size count l.length i = count * (i + 1) / l.length := by rw [ha, size]; omega
      obtain ⟨_, t', eg, ht'⟩ := (S.gives x _ _ e lt).2.1 ((form.drop a).take (size count l.length i)) (.inl rfl) rfl hx
        (by simp; omega) (fun b m => red b (List.mem_of_mem_drop (List.mem_of_mem_take m))) t ht
      exact ⟨_, t', run_bind.2 ⟨_, t, ec, run_bind.2 ⟨(), t, run_need.2 ⟨by simp; omega, rfl⟩, run_bind.2 ⟨(), t', eg, rfl⟩⟩⟩, sum, ht'⟩) t ht
  exact ⟨(), t', run_bind.2 ⟨a, t', e, rfl⟩, ht'⟩
omit X in
theorem reduced {bits residues m p v} (h : (Replies.of bits residues).residues m p = some v) : ∀ a ∈ v, a < m := by
  simp only [Replies.of, someUnder, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨w, -, ⟨-, hq⟩, rfl⟩ := h
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact hq b hb

end Refine.Yedoma.Pieces
