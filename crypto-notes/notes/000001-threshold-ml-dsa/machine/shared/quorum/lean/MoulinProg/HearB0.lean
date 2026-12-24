import MoulinProg.HearA
/-! What the reader of claims tests. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable {o : Ops} {s key : Vec} {st : Claim}

open Rd
def nameLen (s : Vec) : Nat := if rd s 0 = 16 then 2 + 256 * rd s 1 else 1
def Terns (s : Vec) (l : Nat) : Prop := ∀ k, k < l → 2 ≤ k → rd s k ≤ 1 ∨ rd s k = 255
def EchoAt (s : Vec) (l a b : Nat) : Prop := (rd s 0 ≤ 16 ∧ rd s 0 ≠ 14 ∧ l ≤ 1538) ∧
  (a ≤ 32768 ∧ b ≤ 32768 ∧ s.size = l + 40 + lenP a + 3 * b) ∧ SegV s l (a, b) 0 16291530649 ∧ Terns s l
def EchoIs (s : Vec) : Prop := EchoAt s (nameLen s) (Num.le s.toList (nameLen s) 4) (Num.le s.toList (nameLen s + 4) 4)
theorem name_of {nm : Tn} (h : Has s 0 (encTn nm)) (ok : TnOk nm) :
    rd s 0 ≤ 16 ∧ (rd s 0 = 14 ↔ nm = .acc) ∧ nameLen s = (encTn nm).length ∧ Terns s (nameLen s) := by
  cases nm
  case gv cs =>
    rw [encTn, has_cons, has_cons] at h
    obtain ⟨⟨-, a⟩, ⟨-, b⟩, c⟩ := h
    have e : nameLen s = 2 + 256 * cs.length := by rw [nameLen, if_pos a, ← b]
    refine ⟨by omega, ⟨fun c => by omega, nofun⟩, by rw [e, encTn, List.length_cons, List.length_cons, hear_chals]; omega, fun k u v => ?_⟩
    have l : k - 2 < (cs.flatMap encChal).length := by rw [hear_chals]; omega
    have g := c.get l
    rw [show 0 + 1 + 1 + (k - 2) = k by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l, Option.getD_some] at g
    obtain ⟨z, hz, m⟩ := List.mem_flatMap.1 (List.getElem_mem l)
    obtain ⟨n, hn, m⟩ := List.mem_map.1 m
    have := ok.2 z hz n (List.mem_range.1 hn)
    omega
  all_goals
    have a := (has_one.1 h).2
    have e : nameLen s = 1 := if_neg (by omega)
    exact ⟨by omega, ⟨fun c => by first | rfl | omega, fun c => by first | omega | cases c⟩, e, fun k u v => by omega⟩
theorem tn_small : ∀ x, x < 16 → ∃ nm, encTn nm = [x] ∧ TnOk nm ∧ ∀ cs, nm ≠ .gv cs
  | 0, _ => ⟨.dealt, rfl, trivial, nofun⟩ | 1, _ => ⟨.gate, rfl, trivial, nofun⟩ | 2, _ => ⟨.locked, rfl, trivial, nofun⟩
  | 3, _ => ⟨.coin, rfl, trivial, nofun⟩ | 4, _ => ⟨.rows, rfl, trivial, nofun⟩ | 5, _ => ⟨.omega, rfl, trivial, nofun⟩
  | 6, _ => ⟨.Tz, rfl, trivial, nofun⟩ | 7, _ => ⟨.T, rfl, trivial, nofun⟩ | 8, _ => ⟨.stored, rfl, trivial, nofun⟩
  | 9, _ => ⟨.load, rfl, trivial, nofun⟩ | 10, _ => ⟨.loaded, rfl, trivial, nofun⟩ | 11, _ => ⟨.sign, rfl, trivial, nofun⟩
  | 12, _ => ⟨.w, rfl, trivial, nofun⟩ | 13, _ => ⟨.wListed, rfl, trivial, nofun⟩ | 14, _ => ⟨.acc, rfl, trivial, nofun⟩
  | 15, _ => ⟨.held, rfl, trivial, nofun⟩ | _ + 16, h => absurd h (by omega)
theorem hear_rows {a : Vec} : ∀ (L : List (Sig.NP Int)) (d : Nat), d ≤ a.size → (∀ j (hj : j < L.length), Has a (d + 256 * j) (encChal L[j])) →
    Has a d (L.flatMap encChal)
  | [], _, h, _ => has_iff.2 ⟨h, nofun⟩
  | c :: L, d, _, g => by
    have g0 : Has a d (encChal c) := g 0 (by simp)
    have z := g0.1
    rw [hear_chal] at z
    rw [List.flatMap_cons, has_append, hear_chal]
    exact ⟨g0, hear_rows L _ z fun j hj => by have := g (j + 1) (by simpa using hj); rwa [show d + 256 * (j + 1) = d + 256 + 256 * j by omega] at this⟩
theorem name_to (a : rd s 0 ≤ 16) (b : nameLen s ≤ 1538) (c : nameLen s ≤ s.size) (t : Terns s (nameLen s)) :
    ∃ nm, TnOk nm ∧ (∀ cs, nm = .gv cs → cs.length ≤ 6) ∧ Has s 0 (encTn nm) := by
  by_cases e : rd s 0 = 16
  · rw [nameLen, if_pos e] at b c t
    obtain ⟨F, hF⟩ : ∃ F : Nat → Sig.NP Int, ∀ u n, n < 256 → (F u).coeff n = if rd s (2 + 256 * u + n) = 255 then -1 else (rd s (2 + 256 * u + n) : Int) :=
      ⟨fun u => .ofCoeffs fun n => if rd s (2 + 256 * u + n) = 255 then -1 else (rd s (2 + 256 * u + n) : Int), fun u n h => Sig.NP.coeff_ofCoeffs _ h⟩
    have l : (tab (rd s 1) F).length = rd s 1 := by simp [tab]
    refine ⟨.gv (tab (rd s 1) F), ⟨by omega, fun z hz n hn => ?_⟩, fun cs h => by cases h; omega, ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      have := List.mem_range.1 hu
      have := t (2 + 256 * u + n) (by omega) (by omega)
      rw [hF u n hn]
      split <;> omega
    · rw [encTn, has_cons, has_cons]
      refine ⟨⟨by omega, e⟩, ⟨by omega, l.symm⟩, hear_rows _ _ (by omega) fun u hu => has_iff.2 ⟨by rw [hear_chal]; omega, fun n hn => ?_⟩⟩
      rw [hear_chal] at hn
      have := t (2 + 256 * u + n) (by omega) (by omega)
      have g : (encChal (F u)).getD n 0 = ((F u).coeff n % 256).toNat := by simp [encChal, tab, List.getD_eq_getElem?_getD, hn]
      rw [show (tab (rd s 1) F)[u] = F u by simp [tab], g, hF u n hn, show 0 + 1 + 1 + 256 * u + n = 2 + 256 * u + n by omega]
      split <;> omega
  · obtain ⟨nm, x, y, z⟩ := tn_small (rd s 0) (by omega)
    rw [nameLen, if_neg e] at c
    exact ⟨nm, y, fun cs h => absurd h (z cs), x ▸ has_one.2 ⟨c, rfl⟩⟩
theorem echo_of {y : Y} {nm : Tn} {x : E2E.Vec} (bs : Bnd s 256) (h : Has s 0 (encTn nm ++ encV x)) (ok : TnOk nm) (m : Small (.echo y nm x))
    (z : s.size = (encTn nm ++ encV x).length + 32) : EchoIs s ↔ nm ≠ .acc := by
  obtain ⟨h1, h2⟩ := has_append.1 h
  obtain ⟨a, b, c, d⟩ := name_of h1 ok
  have l := tn_len m.1
  have p := m.2.1
  have q := m.2.2
  have v := length_encV (v := x) (n := (x.p.length, x.q.length)) ⟨rfl, rfl⟩
  rw [List.length_append, v, ← c] at z
  rw [Nat.zero_add, ← c] at h2
  dsimp only at z
  have g : SegV s (nameLen s) (x.p.length, x.q.length) 0 16291530649 := ⟨x, ⟨rfl, rfl⟩, h2, fun u _ => ⟨Nat.zero_le _, valP_lt u⟩⟩
  obtain ⟨e1, e2, -⟩ := (segV_iff bs (by omega) (by omega) (by omega)).1 g
  rw [EchoIs, e1, e2]
  exact ⟨fun k u => k.1.2.1 (b.2 u), fun k => ⟨⟨a, fun u => k (b.1 u), by omega⟩, ⟨p, q, by omega⟩, g, d⟩⟩
theorem echo_to (h : EchoIs s) : ∃ nm x, TnOk nm ∧ VecOk x ∧ (∀ y, Small (.echo y nm x)) ∧ Has s 0 (encTn nm ++ encV x) ∧
    s.size = (encTn nm ++ encV x).length + 32 := by
  obtain ⟨⟨a, -, b⟩, ⟨c, d, e⟩, ⟨x, hx, g, -⟩, t⟩ := h
  obtain ⟨nm, u, v, w⟩ := name_to a b (by omega) t
  have n := (name_of w u).2.2.1
  have l := length_encV hx
  have p := hx.1
  have q := hx.2
  dsimp only at l p q
  exact ⟨nm, x, u, ⟨by omega, by omega⟩, fun _ => ⟨v, by omega, by omega⟩, has_append.2 ⟨w, by rw [Nat.zero_add, ← n]; exact g⟩,
    by rw [List.length_append]; omega⟩
/-- The length of tau, if the type and its rest pass. -/
noncomputable def tauLen (s : Vec) : Nat :=
  if rd s 131 = 0 then 64 * bit (s.size = 261 ∧ rd s 196 ≤ 2) else if rd s 131 = 1 then 32 * bit (EchoIs (slice s 196 (s.size - 196)))
  else if rd s 131 = 2 then 192 * bit (s.size = 388) else if rd s 131 = 3 ∧ s.size = 248 then
    45 * bit (((rd s 196 < 24 ∧ rd s 197 < 3) ∧ SegP s 198 1 0 16291530649) ∧ SegP s 203 10 0 16291530649) else 0
theorem mul_bit {p q : Prop} {_ : Decidable p} {_ : Decidable q} {n : Nat} (h : p ↔ q) : n * bit p = if q then n else 0 := by
  by_cases c : q
  · rw [bit_pos (h.2 c), if_pos c, Nat.mul_one]
  · rw [bit_neg fun d => c (h.1 d), if_neg c, Nat.mul_zero]
theorem tau_of (bs : Bnd s 256) (h : Reads s st) : tauLen s = if st.Form then st.tau.length else 0 := by
  obtain ⟨-, -, -, -, -, a, -, b, c, z⟩ := h.laid
  obtain ⟨nm, i, j, fp, ty, tau⟩ := st
  cases ty <;> dsimp only [tyNo, tyRest] at a b c z ⊢ <;> unfold tauLen
  case view y w =>
    have t : Octs 64 tau := h.1.2
    have u : wtByte w ≤ 2 := by rcases w with _ | _ | _ <;> decide
    rw [if_pos a, t.1]
    exact mul_bit ⟨fun _ => trivial, fun _ => ⟨by have := t.1; simp only [List.length_cons, List.length_nil] at z; omega,
      by rw [(has_one.1 b).2]; exact u⟩⟩
  case echo y n x =>
    have t : Octs 32 tau := h.1.2.1
    rw [if_neg (by omega), if_pos a, t.1]
    rw [t.1] at z
    exact mul_bit (echo_of bs.slice ((Has.shift (by omega) (by omega)).2 b) h.1.2.2.1 h.2.1 (by rw [size_slice (by omega)]; omega))
  case run y =>
    have t : Octs 192 tau := h.1.2
    rw [if_neg (by omega), if_neg (by omega), if_pos a, t.1]
    exact mul_bit ⟨fun _ => trivial, fun _ => by rw [z, t.1]; rfl⟩
  case term y p n x =>
    have t : Octs 45 tau := h.1.2.1
    have l : (p :: n :: encP [x]).length = 7 := by rw [List.length_cons, List.length_cons, encP_one, length_le]
    rw [l] at c z
    rw [has_cons, has_cons] at b
    obtain ⟨⟨-, rfl⟩, ⟨-, rfl⟩, b3⟩ := b
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨a, by rw [z, t.1]⟩, t.1]
    refine mul_bit ⟨fun ⟨⟨k, _⟩, u, v, w, _⟩ => ⟨k.1, k.2, ten_spec.2 u v ?_⟩, fun k => ?_⟩
    · have e1 := w.slice
      have e2 := c.slice
      rw [length_encP, v, show lenP 10 = 45 from rfl] at e1
      rw [t.1] at e2
      exact e1.symm.trans e2
    · have g := ten_spec.1 (show readTen tau ≠ [] from k.2.2)
      exact ⟨⟨⟨k.1, k.2.1⟩, [x], rfl, b3, fun u _ => ⟨Nat.zero_le _, valP_lt u⟩⟩, readTen tau, g.1, by rw [g.2]; exact c, fun u _ => ⟨Nat.zero_le _, valP_lt u⟩⟩
theorem hear_some {x : Nat} (h : x + 64 ≤ s.size) (b : Bnd s 256) : ∃ y : Y, Has s x (bytesOf y) := by
  refine ⟨fun k => ⟨rd s (x + k), b _⟩, has_iff.2 ⟨by simpa [bytesOf] using h, fun k hk => ?_⟩⟩
  have l : k < 64 := by simpa [bytesOf] using hk
  simp [bytesOf, List.getD_eq_getElem?_getD, l]
theorem reads_mk (bs : Bnd s 256) (h0 : rd s 0 = 5) (F : Y → Ty) (n : Nat) (h : ∀ y, tyY (F y) = y ∧ rd s 131 = tyNo (F y) ∧ Has s 196 (tyRest (F y)) ∧
    s.size = 196 + (tyRest (F y)).length + n ∧ Small (F y) ∧ ∀ nm i j fp tau, Octs 64 fp → Octs n tau → ClaimOk ⟨nm, i, j, fp, F y, tau⟩) :
    ∃ st, Reads s st := by
  have z := (h fun _ => 0).2.2.2.1
  obtain ⟨nm, a⟩ := hear_some (x := 1) (by omega) bs
  obtain ⟨y, b⟩ := hear_some (x := 132) (by omega) bs
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h y
  have c := has_cut (o := 67) (n := 64) bs (by omega)
  have d := has_cut (o := 196 + (tyRest (F y)).length) (n := n) bs (by omega)
  exact ⟨⟨nm, ⟨rd s 65, bs 65⟩, ⟨rd s 66, bs 66⟩, _, F y, _⟩, h6 _ _ _ _ _ c.1 d.1, h5,
    (laid_iff c.1.1).2 ⟨h0, a, rfl, rfl, c.2, h2, h1.symm ▸ b, h3, d.2, h4.trans (congrArg _ d.1.1.symm)⟩⟩
theorem of_mul_bit {p : Prop} {_ : Decidable p} {n : Nat} (h : n * bit p ≠ 0) : p := Decidable.byContradiction fun c => h (by rw [bit_neg c, Nat.mul_zero])
theorem tau_to (bs : Bnd s 256) (hs : 197 ≤ s.size) (h0 : rd s 0 = 5) (h : tauLen s ≠ 0) : ∃ st, Reads s st := by
  unfold tauLen at h
  split at h
  · next a =>
    have b := of_mul_bit h
    obtain ⟨w, e⟩ : ∃ w : Wt, rd s 196 = wtByte w := by
      have : rd s 196 = 0 ∨ rd s 196 = 1 ∨ rd s 196 = 2 := by omega
      rcases this with e | e | e
      · exact ⟨some false, e⟩
      · exact ⟨some true, e⟩
      · exact ⟨none, e⟩
    exact reads_mk bs h0 (.view · w) 64 fun y => ⟨rfl, a, has_one.2 ⟨by omega, e⟩, b.1, trivial, fun _ _ _ _ _ u v => ⟨u, v⟩⟩
  split at h
  · next a =>
    obtain ⟨nm, x, u, v, w, g, z⟩ := echo_to (of_mul_bit h)
    rw [size_slice (by omega)] at z
    exact reads_mk bs h0 (.echo · nm x) 32 fun y => ⟨rfl, a, (Has.shift (by omega) (by omega)).1 g, by dsimp only [tyRest]; omega, w y,
      fun _ _ _ _ _ c d => ⟨c, d, u, v⟩⟩
  split at h
  · next a => exact reads_mk bs h0 .run 192 fun y => ⟨rfl, a, has_nil.2 (by omega), of_mul_bit h, trivial, fun _ _ _ _ _ u v => ⟨u, v⟩⟩
  split at h
  · next a =>
    obtain ⟨⟨-, l, u, v, -⟩, -⟩ := of_mul_bit h
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 u
    exact reads_mk bs h0 (.term · (rd s 196) (rd s 197) x) 45 fun y => ⟨rfl, a.1, has_cons.2 ⟨⟨by omega, rfl⟩, has_cons.2 ⟨⟨by omega, rfl⟩, v⟩⟩,
      by rw [a.2, tyRest, List.length_cons, List.length_cons, encP_one, length_le], trivial, fun _ _ _ _ _ c d => ⟨c, d, bs _, bs _⟩⟩
  · exact absurd rfl h
end Threshold.JPf
