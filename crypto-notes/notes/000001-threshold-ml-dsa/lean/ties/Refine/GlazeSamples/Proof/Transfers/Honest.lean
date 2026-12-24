import Refine.GlazeSamples.Statement.Transfers
import Refine.GlazeLasting.Proof.Setup.Honest
/-! # An honest pair in the transfers, at 220 -/
noncomputable section
namespace Refine.GlazeSamples.Transfers.Fair
open GlazeLasting GlazeLasting.Setup.Honest
open GlazeLasting.Setup hiding Run Chooser Holder End turnBytes exchange Honest
open Classical Rust Finset
open Common (Bytes)
open GlazeJoined (cut)
open Trees (grown read_length)
open GlazeLasting.Setup.Turns

open Trees (Grown)

theorem low_chi (ρ : Run) (seed ν) (h : ν < 8 * ρ.size) : Low (ρ.chi seed ν) := by
  have : 48 ≤ ρ.size := by rw [Run.size]; split <;> omega
  rw [Run.chi]; split
  · exact low_bits (by simp [Mldsa.read])
  · exact fun j hj => by rw [Pi.single_apply, if_neg (by omega)]

/-- The columns of the holder are those of the chooser, plus digit times choice. -/
def Matches (C : Chooser) (H : Holder) : Prop := H.run = C.run ∧ H.digits.length = 27 ∧ (∀ x ∈ H.digits, x < 256) ∧
  ∀ c < 216, ∀ ν < 8 * C.run.size, H.columns c ν = C.columns c ν + bit H.digits[c / 8]! (c % 8) * C.choices ν

theorem test_answer {C : Chooser} {H : Holder} (h : Matches C H) {n : ℕ} (hn : n ≤ 8 * C.run.size) : let y := C.answer H.seed n
    ∃ s, H.test y.2 n = .ok s ∧ s.length = 64 * n ∧ ∀ ν < n, (cut 32 2 (cut 64 n s)[ν]!)[y.1.choices[ν]!.val]! = (cut 32 n y.1.strings)[ν]! := by
  obtain ⟨run, -, -, cols⟩ := h
  intro y
  have out (ν x) : (C.run.out ν x).length = 32 := by simp [Run.out, Mldsa.read]
  set u := ∑ ν ∈ range (8 * C.run.size), C.choices ν • C.run.chi H.seed ν with hu
  have lu : Low u := Low.sum fun ν hν => (low_chi _ _ _ (mem_range.1 hν)).smul _
  have p0 : bitsOf ((y.2.drop (20 * 0)).take 20) = u := by
    show bitsOf (((bytesOf 20 u ++ _).drop 0).take 20) = u
    rw [List.drop_zero, List.take_left' (bytesOf_len ..), bits_low lu]
  have ps (τ) (hτ : τ < 27) : bitsOf ((y.2.drop (20 * (τ + 1))).take 20) = C.run.weighed C.columns H.seed τ := by
    show bitsOf (((bytesOf 20 u ++ _).drop _).take 20) = _
    rw [show 20 * (τ + 1) = 20 + 20 * τ by ring, ← List.drop_drop, List.drop_left' (bytesOf_len ..), flat_at _ 20 (fun _ => bytesOf_len ..) hτ]
    exact bits_low (Low.sum fun ν hν => (low_chi _ _ _ (mem_range.1 hν)).times _)
  have pass : ∀ τ < 27, H.run.weighed H.columns H.seed τ = bitsOf ((y.2.drop (20 * (τ + 1))).take 20) +
      times (bit H.digits[τ]!) (bitsOf ((y.2.drop (20 * 0)).take 20)) := fun τ hτ => by
    rw [p0, ps τ hτ, run, hu, times_sum, Run.weighed, Run.weighed, ← sum_add_distrib]
    refine sum_congr rfl fun ν hν => ?_
    rw [← times_scale, ← times_add]
    refine times_congr (fun e he => ?_) _
    rw [Pi.add_apply, cols _ (by omega) ν (mem_range.1 hν), show (8 * τ + e) / 8 = τ by omega, show (8 * τ + e) % 8 = e by omega]
  have each (ν) : (H.run.out ν (H.columns · ν) ++ H.run.out ν fun c => H.columns c ν + bit H.digits[c / 8]! (c % 8)).length = 64 := by simp [run, out]
  refine ⟨_, by rw [Holder.test]; simp only [need, if_pos pass]; rfl, flat_len _ 64 each n, fun ν hν => ?_⟩
  rw [cut_flat _ 64 each hν]
  show (_ : List Bytes)[((List.range n).map fun ν => Fin.ofNat 256 (C.choices ν).val)[ν]!.val]! = (cut 32 n ((List.range n).flatMap _))[ν]!
  rw [cut_flat _ 32 (fun _ => out ..) hν, getElem!_pos (List.map _ _) ν (by simpa using hν), List.getElem_map, List.getElem_range, run]
  have same {x z : Bits} (e : ∀ c < 216, x c = z c) : C.run.out ν x = C.run.out ν z := by rw [Run.out, Run.out, bytesOf_congr (n := 27) e]
  rcases two_cases (C.choices ν) with c | c <;> rw [c]
  · show List.take 32 (List.drop 0 _) = _
    rw [List.drop_zero, List.take_left' (out ..)]
    exact same fun k hk => by rw [cols k hk ν (by omega), c, mul_zero, add_zero]
  · show List.take 32 (List.drop 32 _) = _
    rw [List.drop_left' (out ..), List.take_of_length_le (out ..).le]
    exact same fun k hk => by rw [cols k hk ν (by omega), c, mul_one, add_assoc, add_self2, add_zero]

/-- The places with bit e, turned by the digit. -/
theorem turned_sum (g : ℕ → Bits) {Δ e : ℕ} (hΔ : Δ < 256) (he : e < 8) :
    ∑ y ∈ range 256 with e = 8 ∨ y.testBit e, g (y ^^^ Δ) =
      ∑ x ∈ range 256 with e = 8 ∨ x.testBit e, g x + bit Δ e • ∑ x ∈ range 256 with 8 = 8 ∨ x.testBit 8, g x := by
  have lt (x) (hx : x ∈ range 256) : x ^^^ Δ ∈ range 256 := mem_range.2 (Nat.xor_lt_two_pow (n := 8) (mem_range.1 hx) hΔ)
  have back (x : ℕ) : x ^^^ Δ ^^^ Δ = x := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [sum_filter, sum_filter, sum_filter, smul_sum, ← sum_add_distrib]
  refine sum_bij' (fun y _ => y ^^^ Δ) (fun x _ => x ^^^ Δ) lt lt (fun y _ => back y) (fun x _ => back x) fun y _ => ?_
  have two : g (y ^^^ Δ) + g (y ^^^ Δ) = 0 := funext fun j => add_self2 _
  simp only [Nat.testBit_xor, bit, show e ≠ 8 by omega, false_or, true_or, if_true]
  cases y.testBit e <;> cases Δ.testBit e <;> simp [two]

theorem hold_matches (ρ : Run) (O : Grown) (roots strings seed : Bytes) (p : Picked) :
    let m := O.grow ρ.names 8 (cut 32 27 roots) ((cut 64 216 strings).map (cut 32 2)); let s := cut 32 216 p.strings; let Δ := O.digits 8 p.choices
    m.length = 17280 → O.Passes ρ.names 8 m p.choices s → Δ.length = 27 → (∀ x ∈ Δ, x < 256) →
    (∀ τ < 27, ∀ y, 0 < y → y < 256 → ((O.turned ρ.names 8 τ Δ (O.paths ρ.names 8 m p.choices s)).drop (32 * y)).take 32 =
      ((O.leaves ρ.names 8 τ (cut 32 27 roots)[τ]!).drop (32 * (y ^^^ Δ[τ]!))).take 32) →
    ∃ H, ρ.hold O (ρ.grow O roots strings).2 p seed = .ok H ∧ Matches (ρ.grow O roots strings).1 H ∧ H.seed = seed := by
  intro m s Δ lm pass lΔ small turned
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → Bits, g = fun τ x => ρ.G τ x (((O.leaves ρ.names 8 τ (cut 32 27 roots)[τ]!).drop (32 * x)).take 32) := ⟨_, rfl⟩
  obtain ⟨sum, hsum⟩ : ∃ sum : ℕ → ℕ → Bits, sum = fun τ e => ∑ x ∈ range 256 with e = 8 ∨ x.testBit e, g τ x := ⟨_, rfl⟩
  have whole : ρ.grow O roots strings = (⟨ρ, sum 0 8, fun c => sum (c / 8) (c % 8)⟩, m ++ (List.range' 1 26).flatMap fun τ => bytesOf ρ.size (sum τ 8 + sum 0 8)) := by
    simp only [Run.grow, hsum, hg, Run.spread, Nat.xor_zero, m]
  rw [whole, Run.hold]
  simp only [List.take_left' lm, need]
  have pass' : O.Passes ρ.names 8 m p.choices (cut 32 216 p.strings) := pass
  rw [if_pos pass']
  refine ⟨_, rfl, ⟨rfl, lΔ, small, fun c hc ν hν => ?_⟩, rfl⟩
  have τ27 : c / 8 < 27 := by omega
  have e8 : c % 8 < 8 := Nat.mod_lt _ (by decide)
  have d : Δ[c / 8]! < 256 := by rw [getElem!_pos Δ _ (lΔ ▸ τ27)]; exact small _ (List.getElem_mem _)
  have own : ρ.spread (c / 8) (O.turned ρ.names 8 (c / 8) Δ (O.paths ρ.names 8 m p.choices s)) Δ[c / 8]! (c % 8) =
      sum (c / 8) (c % 8) + bit Δ[c / 8]! (c % 8) • sum (c / 8) 8 := by
    rw [hsum]
    refine Eq.trans (sum_congr rfl fun y hy => ?_) (turned_sum (g (c / 8)) d e8)
    obtain ⟨y1, y2⟩ := mem_filter.1 hy
    have : 0 < y := Nat.pos_of_ne_zero fun q => by subst q; simp at y2; omega
    rw [turned _ τ27 y this (mem_range.1 y1), hg]
  show (ρ.spread _ _ _ _ + _) ν = sum (c / 8) (c % 8) ν + bit Δ[c / 8]! (c % 8) * sum 0 8 ν
  erw [own]
  generalize c / 8 = τ at *
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with q
  · subst q; rw [Pi.zero_apply, mul_zero, add_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, τ = k + 1 := ⟨τ - 1, by omega⟩
    rw [← List.drop_drop, List.drop_left' lm, List.range'_eq_map_range, List.flatMap_map, Nat.add_sub_cancel, mul_comm k,
      flat_at _ ρ.size (fun _ => bytesOf_len ..) (show k < 26 by omega), bits_bytes _ _ hν, add_comm 1 k, Pi.add_apply, add_assoc, ← mul_add, ← add_assoc (sum _ 8 ν),
      add_self2, zero_add]
variable {ρ : Run} {roots s seed : Bytes} {p : Picked}
theorem chosen (h : Agree 216 s p) (c : ℕ) (hc : c < 27) (l : ℕ) (hl : l < 8) :
    (cut 32 216 p.strings)[8 * c + l]! = (((cut 64 216 s).map (cut 32 2))[8 * c + l]!)[Trees.choice 8 c p.choices l]! := by
  obtain ⟨le, e⟩ := h.2 (8 * c + l) (by omega)
  rw [cut_at _ (by omega), e, cut, List.map_map, range_at _ (by omega), Function.comp, Trees.choice, Nat.mod_eq_of_lt (by omega), cut_at _ (by omega),
    List.drop_take, List.take_take, List.drop_drop, min_eq_left (by omega)]
theorem grow_length : (grown.grow ρ.names 8 (cut 32 27 roots) ((cut 64 216 s).map (cut 32 2))).length = 17280 := by
  simp only [grown]
  rw [flat_size (n := 64 * 8 + 128) fun x => Trees.message_length .., List.length_zipIdx, cut, List.length_map, List.length_range]
theorem sent_length : (ρ.grow grown roots s).2.length = 17280 + 26 * ρ.size := by
  rw [Run.grow, List.length_append, grow_length, flat_size fun _ => bytesOf_len .., List.length_range']
theorem hold_honest (h : Agree 216 s p) : ∃ H, ρ.hold grown (ρ.grow grown roots s).2 p seed = .ok H ∧ Matches (ρ.grow grown roots s).1 H ∧ H.seed = seed := by
  have ek : p.choices.length / 8 = 27 := by rw [h.1]
  have d {τ} (hτ : τ < 27) : (grown.digits 8 p.choices)[τ]! = Trees.digit 8 τ p.choices := by simp only [grown, ek]; exact range_at _ hτ
  refine hold_matches ρ grown roots s seed p grow_length (Trees.honest ρ.names 8 27 roots p.choices _ _ [] [] (by decide) h.1 (chosen h)).1
    (by simp only [grown, ek, List.length_map, List.length_range]) (fun x hx => ?_) fun τ hτ y y0 h1 => ?_
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact Trees.digit_lt (b := 8)
  have whole : grown.grow ρ.names 8 (cut 32 27 roots) ((cut 64 216 s).map (cut 32 2)) =
      (List.range 27).flatMap (fun c => Trees.message ρ.names 8 c ((roots.drop (32 * c)).take 32) ((cut 64 216 s).map (cut 32 2))) ++ [] := by
    have : (cut 32 27 roots).zipIdx = (List.range 27).map fun c => ((roots.drop (32 * c)).take 32, c) := List.ext_getElem (by simp [cut]) fun _ _ _ => by simp [cut]
    simp only [grown, this, List.flatMap_map, List.append_nil]
  have at' {c} (hc : c < 27) := Trees.flat_at (f := fun c => Trees.message ρ.names 8 c ((roots.drop (32 * c)).take 32) ((cut 64 216 s).map (cut 32 2)))
    (fun _ _ => Trees.message_length ..) [] hc
  rw [← whole] at at'
  generalize grown.grow ρ.names 8 (cut 32 27 roots) ((cut 64 216 s).map (cut 32 2)) = m at *
  have len (c) (hc : c < 27) : (Trees.path ρ.names 8 c (m.drop ((64 * 8 + 128) * c)) p.choices (cut 32 216 p.strings) 8).length = 32 * 8 := by
    obtain ⟨t, ht⟩ := at' hc
    exact Trees.path_length _ _ _ _ _ _ (by rw [ht, List.length_append, Trees.message_length]; omega)
  obtain ⟨u, hu⟩ := Trees.flat_at len [] hτ
  obtain ⟨t, ht⟩ := at' hτ
  have lp := len τ hτ
  have lt : y ^^^ Trees.digit 8 τ p.choices < 256 := Nat.xor_lt_two_pow (n := 8) h1 Trees.digit_lt
  have paths : (grown.paths ρ.names 8 m p.choices (cut 32 216 p.strings)).drop (32 * 8 * τ) =
      Trees.path ρ.names 8 τ (m.drop ((64 * 8 + 128) * τ)) p.choices (cut 32 216 p.strings) 8 ++ u := by
    simp only [grown, ek]; rw [← List.append_nil (List.flatMap ..)]; exact hu
  generalize hP : Trees.path ρ.names 8 τ (m.drop ((64 * 8 + 128) * τ)) p.choices (cut 32 216 p.strings) 8 = P at *
  have side (l) (hl : l < 8) : ((P ++ u).drop (32 * l)).take 32 = Trees.node ρ.names τ ((roots.drop (32 * τ)).take 32) (l + 1) (Trees.digit 8 τ p.choices / 2 ^ (8 - (l + 1)) ^^^ 1) := by
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), ← hP, ht]
    exact Trees.path_honest (chosen h τ hτ) le_rfl l hl
  have kl (x) : (Trees.known ρ.names τ 8 (Trees.digit 8 τ p.choices) (P ++ u) 8 x).length = 32 := by
    rw [Trees.known]; split_ifs
    · exact List.length_replicate
    · rw [List.length_take, List.length_drop, List.length_append]; omega
    · exact read_length ..
  have e1 (D X) : grown.turned ρ.names 8 τ D X = (List.range (2 ^ 8)).flatMap fun y => Trees.known ρ.names τ 8 D[τ]! (X.drop (32 * 8 * τ)) 8 (y ^^^ D[τ]!) := rfl
  have e2 (r) : grown.leaves ρ.names 8 τ r = (List.range (2 ^ 8)).flatMap (Trees.node ρ.names τ r 8) := rfl
  rw [e1, e2, d hτ, paths, piece' (n := 2 ^ 8) (fun _ _ => kl _) h1, piece' (n := 2 ^ 8) (f := Trees.node ρ.names τ _ 8) (fun _ _ => read_length ..) lt, Trees.known_upto le_rfl side le_rfl lt (by simpa using y0.ne'), cut_at _ hτ]
theorem test_honest {C : Chooser} {H : Holder} (h : Matches C H) {n : ℕ} (hn : n ≤ 8 * C.run.size) :
    (C.answer H.seed n).2.length = 560 ∧ ∃ s, H.test (C.answer H.seed n).2 n = .ok s ∧ Agree n s (C.answer H.seed n).1 := by
  obtain ⟨s, e, -, same⟩ := test_answer h hn
  refine ⟨by rw [Chooser.answer, List.length_append, flat_size fun _ => bytesOf_len .., bytesOf_len]; rfl, s, e, by simp [Chooser.answer], fun ν hν => ?_⟩
  have le : (C.answer H.seed n).1.choices[ν]!.val ≤ 1 := by
    rw [Chooser.answer, range_at _ hν]; rcases two_cases (C.choices ν) with z | z <;> rw [z] <;> decide
  have := same ν hν
  rw [cut_at _ hν, cut_at _ hν, cut_at _ (by omega), List.drop_take, List.take_take, List.drop_drop, min_eq_left (by omega)] at this
  exact ⟨le, this.symm⟩
theorem agree_take (h : Agree 436 s p) : Agree 220 (s.take (64 * 220)) ⟨p.choices.take 220, p.strings.take (32 * 220)⟩ := by
  refine ⟨by rw [List.length_take, h.1]; rfl, fun ν hν => ?_⟩
  obtain ⟨le, e⟩ := h.2 ν (by omega)
  have : (p.choices.take 220)[ν]! = p.choices[ν]! := by simp [List.getElem?_take_of_lt hν]
  rw [this, List.drop_take, List.drop_take, List.take_take, List.take_take, min_eq_left (by omega), min_eq_left (by omega)]
  exact ⟨le, e⟩
theorem agree_drop (h : Agree 436 s p) : Agree 216 (s.drop (64 * 220)) ⟨p.choices.drop 220, p.strings.drop (32 * 220)⟩ := by
  refine ⟨by rw [List.length_drop, h.1], fun ν hν => ?_⟩
  rw [List.getElem!_drop, List.drop_drop, List.drop_drop, ← mul_add, ← add_assoc, ← mul_add]
  exact h.2 _ (by omega)

variable {O : Trees.Grown} {k y out : Bytes} {q q' : End} {t : ℕ}
theorem turn_idle (hn : q.next = some t) (ht : t < 8) (hl : y.length = if t = 0 then 0 else turnBytes (t - 1) (¬ Grows q.own q.partner))
    (c : ¬ (Grows q.own q.partner ↔ t % 2 = 1)) : q.turn O k t y = (.ok [], { q with next := some (t + 1) }) := by
  simp only [End.turn, need, if_pos (And.intro hn ht), if_pos hl, if_neg c]; rfl
theorem turn_sends (hn : q.next = some t) (ht : t < 8) (hl : y.length = if t = 0 then 0 else turnBytes (t - 1) (¬ Grows q.own q.partner))
    (c : Grows q.own q.partner ↔ t % 2 = 1) (h : End.step O k { q with next := some (t + 1) } t y = .ok (out, q')) : q.turn O k t y = (.ok out, q') := by
  simp only [End.turn, need, if_pos (And.intro hn ht), if_pos hl, if_pos c]
  show (match End.step O k _ t y with | .ok (out, p) => _ | .error e => _) = _
  rw [h]

attribute [local irreducible] Run.grow Chooser.answer Run.hold Holder.test grown Mldsa.read Draws.stream turbo MoulinUnaided.Wire.unpack bitsOf List.range
theorem honest : Honest := by
  intro sid i j k k' K D z a gi gj lK lD lz la rel
  have same : psid sid j i = psid sid i j := by rw [psid, psid, min_comm, max_comm]
  rw [End.start, End.start, same]
  generalize psid sid i j = ps
  let g0 : End := ⟨ps, i, j, some 0, some (K, D), none, none, none, none, none⟩
  let h0 : End := ⟨ps, j, i, some 0, some (z, a), none, none, none, none, none⟩
  let b (t : ℕ) := (bitsOf (h0.draw k' "base-bit" 27) t).val
  let x0 : Picked := ⟨(List.range 216).map fun t => .ofNat 256 (b t), (List.range 216).flatMap fun t => h0.str t fun c => z[5 * t + c]!⟩
  let v : List Glaze.F := (List.range 216).map fun t => (b t : Glaze.F) - a[t]!
  have lv : v.length = 216 := by simp only [v, List.length_map, List.length_range]
  have back : MoulinUnaided.Wire.unpack 44 216 (MoulinUnaided.Wire.packMod v) = v.map ZMod.val := by
    have := MoulinUnaided.Wire.unpack_pack (bits := 44) (l := v.map ZMod.val) fun x hx => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx; exact (ZMod.val_lt u).trans (by decide)
    rwa [List.length_map, lv] at this
  let x (t c : ℕ) : Glaze.F := K[5 * t + c]! - ((v.map ZMod.val)[t]! : Glaze.F) * D[5 * (t / 4) + c]!
  let s0 : Bytes := (List.range 216).flatMap fun t => g0.str t (x t) ++ g0.str t fun c => x t c + D[5 * (t / 4) + c]!
  have sl (t w) : (g0.str t w).length = 32 := read_length ..
  have a0 : Agree 216 s0 x0 := ⟨by simp only [x0, List.length_map, List.length_range], fun t ht => by
    obtain ⟨r, hr⟩ := Trees.flat_at (f := fun t => g0.str t (x t) ++ g0.str t fun c => x t c + D[5 * (t / 4) + c]!) (w := 64) (n := 216)
      (fun _ _ => by rw [List.length_append, sl, sl]) [] ht
    rw [List.append_nil] at hr
    have xv (c) : x t c = K[5 * t + c]! - ((b t : Glaze.F) - a[t]!) * D[5 * (t / 4) + c]! := by simp only [x, v, List.map_map, range_at _ ht, Function.comp, ZMod.natCast_zmod_val]
    have str {w w' : ℕ → Glaze.F} (e : ∀ c < 5, w c = w' c) : h0.str t w = g0.str t w' := by
      simp only [End.str]; rw [List.flatMap_congr fun c hc => by rw [e c (List.mem_range.1 hc)]]
    simp only [x0, range_at _ ht]
    rw [piece' (f := fun t => h0.str t fun c => z[5 * t + c]!) (fun _ _ => read_length ..) ht, ← List.drop_drop, hr]
    rcases two_cases (bitsOf (h0.draw k' "base-bit" 27) t) with e | e <;> simp only [b, e] at xv ⊢
    · exact ⟨by decide, by
        rw [show 32 * (Fin.ofNat 256 (ZMod.val (0 : ZMod 2))).val = 0 from rfl, List.drop_zero, List.append_assoc, List.take_left' (sl ..)]
        exact str fun c hc => by rw [xv, rel t ht c hc, ZMod.val_zero]; push_cast; ring⟩
    · exact ⟨by decide, by
        rw [show 32 * (Fin.ofNat 256 (ZMod.val (1 : ZMod 2))).val = 32 from rfl, List.append_assoc, List.drop_left' (sl ..), List.take_left' (sl ..)]
        exact str fun c hc => by rw [xv, rel t ht c hc, show ZMod.val (1 : ZMod 2) = 1 from rfl]; push_cast; ring⟩⟩
  let ρ1 : Run := ⟨ps, i, j, 1⟩; let ρ2 : Run := ⟨ps, j, i, 2⟩
  obtain ⟨H1, e1, m1, d1⟩ := hold_honest (ρ := ρ1) (roots := g0.draw k "run-root" 864) (seed := h0.draw k' "run-seed" 32) a0
  obtain ⟨l1, s1, t1, a1⟩ := test_honest m1 (n := 436) (by rw [Run.grow]; exact (by decide : 436 ≤ 8 * 75))
  obtain ⟨H2, e2, m2, d2⟩ := hold_honest (ρ := ρ2) (roots := h0.draw k' "run-root" 864) (seed := g0.draw k "run-seed" 32) (agree_drop a1)
  obtain ⟨l2, s2, t2, a2⟩ := test_honest m2 (n := 220) (by rw [Run.grow]; exact (by decide : 220 ≤ 8 * 48))
  rw [d1] at l1 t1 a1 e2; rw [d2] at l2 t2 a2
  have n1 : (ρ1.grow grown (g0.draw k "run-root" 864) s0).2.length = 17280 + 1950 := sent_length
  have n2 : (ρ2.grow grown (h0.draw k' "run-root" 864) (s1.drop (64 * 220))).2.length = 17280 + 1248 := sent_length
  have n0 : (MoulinUnaided.Wire.packMod v).length = 1188 := by simp only [MoulinUnaided.Wire.packMod, MoulinUnaided.Wire.pack, List.length_ofFn, List.length_map, lv]; rfl
  have small : ∀ u ∈ v.map ZMod.val, u < Moulin.P := fun u hu => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 hu; exact ZMod.val_lt w
  have r1 : (h0.draw k' "run-seed" 32).length = 32 := read_length ..
  have r2 : (g0.draw k "run-seed" 32).length = 32 := read_length ..
  let C1 := ρ1.grow grown (g0.draw k "run-root" 864) s0; let A1 := C1.1.answer (h0.draw k' "run-seed" 32) 436
  let C2 := ρ2.grow grown (h0.draw k' "run-root" 864) (s1.drop (64 * 220)); let A2 := C2.1.answer (g0.draw k "run-seed" 32) 220
  let R1 : Picked := ⟨A1.1.choices.take 220, A1.1.strings.take (32 * 220)⟩; let U1 : Picked := ⟨A1.1.choices.drop 220, A1.1.strings.drop (32 * 220)⟩
  have G0 : g0.turn grown k 0 [] = (.ok [], ⟨ps, i, j, some 1, some (K, D), none, none, none, none, none⟩) := turn_idle rfl (by decide) rfl (by simp [g0, gi])
  have I0 : h0.turn grown k' 0 [] = (.ok (MoulinUnaided.Wire.packMod v), ⟨ps, j, i, some 1, none, some x0, none, none, none, none⟩) :=
    turn_sends rfl (by decide) rfl (by simp [h0, gj]) (by simp only [End.step, due, need, h0, Option.elim, bind, Except.bind, lz, la]; rfl)
  have G1 : End.turn grown k ⟨ps, i, j, some 1, some (K, D), none, none, none, none, none⟩ 1 (MoulinUnaided.Wire.packMod v) =
      (.ok C1.2, ⟨ps, i, j, some 2, none, none, none, some C1.1, none, none⟩) :=
    turn_sends rfl (by decide) (by simp [turnBytes, gi, n0]) (by simp [gi]) (by simp only [End.step, due, need, lK, lD, back, Option.elim, bind, Except.bind, if_pos small]; rfl)
  have I1 : End.turn grown k' ⟨ps, j, i, some 1, none, some x0, none, none, none, none⟩ 1 [] = (.ok [], ⟨ps, j, i, some 2, none, some x0, none, none, none, none⟩) :=
    turn_idle rfl (by decide) (by simp [turnBytes, gj]) (by simp [gj])
  have G2 : End.turn grown k ⟨ps, i, j, some 2, none, none, none, some C1.1, none, none⟩ 2 [] = (.ok [], ⟨ps, i, j, some 3, none, none, none, some C1.1, none, none⟩) :=
    turn_idle rfl (by decide) (by simp [turnBytes, gi]) (by simp [gi])
  have I2 : End.turn grown k' ⟨ps, j, i, some 2, none, some x0, none, none, none, none⟩ 2 C1.2 =
      (.ok (h0.draw k' "run-seed" 32), ⟨ps, j, i, some 3, none, none, none, none, some H1, none⟩) :=
    turn_sends rfl (by decide) (n1.trans (by simp [turnBytes, gj])) (by simp [gj]) (congrArg (· >>= fun h => pure (_, (⟨ps, j, i, some 3, none, none, none, none, some h, none⟩ : End))) e1)
  have G3 : End.turn grown k ⟨ps, i, j, some 3, none, none, none, some C1.1, none, none⟩ 3 (h0.draw k' "run-seed" 32) =
      (.ok A1.2, ⟨ps, i, j, some 4, none, some U1, some R1, none, none, none⟩) := turn_sends rfl (by decide) (r1.trans (by simp [turnBytes, gi])) (by simp [gi]) rfl
  have I3 : End.turn grown k' ⟨ps, j, i, some 3, none, none, none, none, some H1, none⟩ 3 [] = (.ok [], ⟨ps, j, i, some 4, none, none, none, none, some H1, none⟩) :=
    turn_idle rfl (by decide) (by simp [turnBytes, gj]) (by simp [gj])
  have G4 : End.turn grown k ⟨ps, i, j, some 4, none, some U1, some R1, none, none, none⟩ 4 [] = (.ok [], ⟨ps, i, j, some 5, none, some U1, some R1, none, none, none⟩) :=
    turn_idle rfl (by decide) (by simp [turnBytes, gi]) (by simp [gi])
  have I4 : End.turn grown k' ⟨ps, j, i, some 4, none, none, none, none, some H1, none⟩ 4 A1.2 =
      (.ok C2.2, ⟨ps, j, i, some 5, none, none, none, some C2.1, none, some (s1.take (64 * 220))⟩) :=
    turn_sends rfl (by decide) (l1.trans (by simp [turnBytes, gj])) (by simp [gj])
      (congrArg (· >>= fun s : Bytes => pure (End.grow grown k' ⟨ps, j, i, some 5, none, none, none, none, none, some (List.take (64 * 220) s)⟩ 2 (List.drop (64 * 220) s))) t1)
  have G5 : End.turn grown k ⟨ps, i, j, some 5, none, some U1, some R1, none, none, none⟩ 5 C2.2 =
      (.ok (g0.draw k "run-seed" 32), ⟨ps, i, j, some 6, none, none, some R1, none, some H2, none⟩) :=
    turn_sends rfl (by decide) (n2.trans (by simp [turnBytes, gi])) (by simp [gi]) (congrArg (· >>= fun h => pure (_, (⟨ps, i, j, some 6, none, none, some R1, none, some h, none⟩ : End))) e2)
  have I5 : End.turn grown k' ⟨ps, j, i, some 5, none, none, none, some C2.1, none, some (s1.take (64 * 220))⟩ 5 [] =
      (.ok [], ⟨ps, j, i, some 6, none, none, none, some C2.1, none, some (s1.take (64 * 220))⟩) := turn_idle rfl (by decide) (by simp [turnBytes, gj]) (by simp [gj])
  have G6 : End.turn grown k ⟨ps, i, j, some 6, none, none, some R1, none, some H2, none⟩ 6 [] = (.ok [], ⟨ps, i, j, some 7, none, none, some R1, none, some H2, none⟩) :=
    turn_idle rfl (by decide) (by simp [turnBytes, gi]) (by simp [gi])
  have I6 : End.turn grown k' ⟨ps, j, i, some 6, none, none, none, some C2.1, none, some (s1.take (64 * 220))⟩ 6 (g0.draw k "run-seed" 32) =
      (.ok A2.2, ⟨ps, j, i, some 7, none, none, some A2.1, none, none, some (s1.take (64 * 220))⟩) := turn_sends rfl (by decide) (r2.trans (by simp [turnBytes, gj])) (by simp [gj]) rfl
  have G7 : End.turn grown k ⟨ps, i, j, some 7, none, none, some R1, none, some H2, none⟩ 7 A2.2 = (.ok [], ⟨ps, i, j, some 8, none, none, some R1, none, none, some s2⟩) :=
    turn_sends rfl (by decide) (l2.trans (by simp [turnBytes, gi])) (by simp [gi])
      (congrArg (· >>= fun s => pure ([], (⟨ps, i, j, some 8, none, none, some R1, none, none, some s⟩ : End))) t2)
  have I7 : End.turn grown k' ⟨ps, j, i, some 7, none, none, some A2.1, none, none, some (s1.take (64 * 220))⟩ 7 [] =
      (.ok [], ⟨ps, j, i, some 8, none, none, some A2.1, none, none, some (s1.take (64 * 220))⟩) := turn_idle rfl (by decide) (by simp [turnBytes, gj]) (by simp [gj])
  refine ⟨⟨ps, i, j, some 8, none, none, some R1, none, none, some s2⟩, ⟨ps, j, i, some 8, none, none, some A2.1, none, none, some (s1.take (64 * 220))⟩, ?_,
    ⟨s2, rfl, _, rfl, a2⟩, _, rfl, _, rfl, agree_take a1⟩
  show exchange k k' g0 h0 = _
  rw [exchange, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.foldlM_cons, List.foldlM_nil, bind, Except.bind, pure, Except.pure, G0, I0, G1, I1, G2, I2, G3, I3, G4, I4, G5, I5, G6, I6, G7, I7]
  rfl
end Refine.GlazeSamples.Transfers.Fair
