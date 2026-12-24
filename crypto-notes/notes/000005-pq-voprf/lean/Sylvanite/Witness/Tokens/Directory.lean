import Meta.Num
import Sylvanite.Proof.Math.Tokens.DirOlder
/-! The consistency theorem is not vacuous, and it fails with less notice for new keys, with older copies, or if keys that start
within a window and a day may leave the list. -/
namespace Sylvanite.Tok.Dir

/-- `next` with two parameters: the notice for new keys, and the keys that may leave the list unnoticed. -/
def nextBy (notice : ℕ) (free : Entry → Bool) (m : Mirror) (d : Directory) (now w : ℕ) : Option Mirror :=
  let kept := m.served.keys.filter (!free ·)
  let seen := union m.seen d.keys
  let dropped := union m.dropped (gone kept d.keys 0)
  if m.time ≤ now ∧ now + w + maxAge ≤ top ∧ d.keys.length ≤ maxKeys ∧ m.served.keys.length ≤ maxKeys ∧
    m.seen.length ≤ maxSeen ∧ m.dropped.length ≤ maxSeen ∧ seen.length ≤ maxSeen ∧ dropped.length ≤ maxSeen ∧
    Ordered d.keys ∧ spaced seen w ∧ !far d.keys now ∧ !early d.keys m.seen m.served.keys (now + notice) 0 ∧
    !behind d.keys dropped ∧ gone kept d.keys now = [] ∧ spent d.keys m.seen now = false ∧ m.served.uri = d.uri
  then some ⟨d, now, seen, dropped⟩ else none

theorem nextBy_eq (m d now w) : nextBy (w + maxAge) (fun _ => false) m d now w = next m d now w := by
  simp only [nextBy, next, Nat.add_assoc, Bool.not_false, List.filter_true]

/-- A mirror serves `d`, then `d'` from time `t`. A new client accepts `d` at a time `a ≤ t + age`, another accepts
`d'`, and at one time within their windows they select the keys `e` and `e'`. Keys that start `drop` or more after `t` may
leave the list. -/
def Select (notice : ℕ) (drop : Option ℕ) (age w : ℕ) (e e' : Entry) : Prop :=
  ∃ d d' t₀ t a a' n, a ≤ t + age ∧ t ≤ a' ∧ a ≤ n ∧ n < a + w ∧ a' ≤ n ∧ n < a' + w ∧
    (∀ x ∈ d.keys ++ d'.keys, entryOk x) ∧
    ((first d t₀ w).bind fun m => nextBy notice (fun x => drop.any (t + · ≤ x.nb)) m d' t w).isSome ∧
    ((accept d a w).bind fun c => current c e.kind n) = some e ∧
    ((accept d' a' w).bind fun c => current c e.kind n) = some e'

theorem select_same {w e e'} (h : Select (w + maxAge) none maxAge w e e') : e = e' := by
  obtain ⟨d, d', t₀, t, a, a', n, h1, -, -, h3, -, h5, -, hm, hc, hc'⟩ := h
  obtain ⟨m', hm⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨m, f, nx⟩ := Option.bind_eq_some_iff.1 hm
  replace nx := (nextBy_eq ..).symm.trans nx
  obtain ⟨c, r, x⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨c', r', x'⟩ := Option.bind_eq_some_iff.1 hc'
  have f' : m.served = d := by
    simp only [first] at f
    split_ifs at f
    exact Option.some.inj f ▸ rfl
  obtain ⟨s, tm, -⟩ := next_some nx
  obtain ⟨rfl, -⟩ := accept_some r
  obtain ⟨rfl, -⟩ := accept_some r'
  rcases one_key (.next (.first f) nx) (c := ⟨d, a⟩) (c' := ⟨d', a'⟩) ⟨[m'], m, [], rfl, f', by simpa [tm] using h1⟩
    ⟨[], m', [m], rfl, s, by simp⟩ h3 h5 le_rfl x x' with h | h | h
  · exact h
  · omega
  · omega

abbrev day : ℕ := 86400
def keyA : Entry := ⟨0x5303, 3 :: List.replicate num(digestBytes) 1, 100 * day, 150 * day⟩
def keyB : Entry := ⟨0x5303, 3 :: List.replicate num(digestBytes) 2, 120 * day, 220 * day⟩

/-- Under the rules, two clients with different copies do select a key. -/
theorem select_some : Select (8 * day) none day (7 * day) keyA keyA :=
  ⟨⟨[], [keyA]⟩, ⟨[], [keyB, keyA]⟩, 110 * day, 112 * day, 113 * day, 113 * day, 119 * day, by decide +kernel⟩

/-- A mirror that lets a key go before its start allows a split. -/
theorem split_drop : Select (8 * day) (some 0) day (7 * day) keyB keyA :=
  ⟨⟨[], [keyB, keyA]⟩, ⟨[], [keyA]⟩, 110 * day, 120 * day - 1, 120 * day - 2, 120 * day, 120 * day, by decide +kernel⟩

/-- So does one that lets it go until a second less than a window and a day before its start, -/
theorem split_drop' : Select (8 * day) (some (8 * day - 1)) day (7 * day) keyB keyA :=
  ⟨⟨[], [keyB, keyA]⟩, ⟨[], [keyA]⟩, 110 * day, 112 * day + 1, 113 * day + 1, 120 * day, 120 * day, by decide +kernel⟩

/-- one second less of notice, -/
theorem split_notice : Select (8 * day - 1) none day (7 * day) keyA keyB :=
  ⟨⟨[], [keyA]⟩, ⟨[], [keyB, keyA]⟩, 110 * day, 112 * day + 1, 113 * day + 1, 120 * day, 120 * day, by decide +kernel⟩

/-- and a copy one second older than `maxAge`. -/
theorem split_age : Select (8 * day) none (day + 1) (7 * day) keyA keyB :=
  ⟨⟨[], [keyA]⟩, ⟨[], [keyB, keyA]⟩, 110 * day, 112 * day, 113 * day + 1, 120 * day, 120 * day, by decide +kernel⟩

/-- A list with a gap after a short key is accepted, and the older key does not come back; a longer tail is refused. -/
theorem no_return : ((shipped ⟨[], [{ keyB with na := 130 * day }, keyA]⟩ (7 * day)).map fun c =>
      [119 * day, 130 * day].map (current c 0x5303)) = some [some keyA, none] ∧
    shipped ⟨[], [keyB, { keyA with na := 150 * day + 1 }]⟩ (7 * day) = none := by decide +kernel

end Sylvanite.Tok.Dir
