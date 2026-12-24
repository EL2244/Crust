import Refine.GlazeLasting.Statement.SetupHonest
import Refine.GlazeLasting.Proof.Setup.Honest.Run
import Refine.GlazeLasting.Proof.Honest
import Refine.MoulinUnaided.Proof.Bytes
/-! # An honest pair in the transfers -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Honest
open Classical Rust Finset
open Common (Bytes)
open GlazeJoined (cut)
open Trees (grown read_length)
open Turns

theorem piece {α : Type} {f : ℕ → List α} {w n i : ℕ} (h : ∀ i < n, (f i).length = w) (hi : i < n) (r : List α) : (((List.range n).flatMap f ++ r).drop (w * i)).take w = f i := by
  obtain ⟨t, ht⟩ := Trees.flat_at h r hi
  rw [ht, List.take_left' (h i hi)]
theorem piece' {α : Type} {f : ℕ → List α} {w n i : ℕ} (h : ∀ i < n, (f i).length = w) (hi : i < n) : (((List.range n).flatMap f).drop (w * i)).take w = f i := by
  simpa only [List.append_nil] using piece h hi []
theorem flat_size {α β : Type} {l : List α} {f : α → List β} {n : ℕ} (h : ∀ x, (f x).length = n) : (l.flatMap f).length = l.length * n := by
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => n) fun x _ => h x]; simp
theorem range_at {α : Type} [Inhabited α] (f : ℕ → α) {n i : ℕ} (h : i < n) : ((List.range n).map f)[i]! = f i := by
  rw [getElem!_pos _ i (by rwa [List.length_map, List.length_range]), List.getElem_map, List.getElem_range]
theorem cut_at {w n i : ℕ} (b : Bytes) (h : i < n) : (cut w n b)[i]! = (b.drop (w * i)).take w := range_at _ h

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
theorem agree_take (h : Agree 557 s p) : Agree 341 (s.take (64 * 341)) ⟨p.choices.take 341, p.strings.take (32 * 341)⟩ := by
  refine ⟨by rw [List.length_take, h.1]; rfl, fun ν hν => ?_⟩
  obtain ⟨le, e⟩ := h.2 ν (by omega)
  have : (p.choices.take 341)[ν]! = p.choices[ν]! := by simp [List.getElem?_take_of_lt hν]
  rw [this, List.drop_take, List.drop_take, List.take_take, List.take_take, min_eq_left (by omega), min_eq_left (by omega)]
  exact ⟨le, e⟩
theorem agree_drop (h : Agree 557 s p) : Agree 216 (s.drop (64 * 341)) ⟨p.choices.drop 341, p.strings.drop (32 * 341)⟩ := by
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
  obtain ⟨l1, s1, t1, a1⟩ := test_honest m1 (n := 557) (by rw [Run.grow]; exact (by decide : 557 ≤ 8 * 90))
  obtain ⟨H2, e2, m2, d2⟩ := hold_honest (ρ := ρ2) (roots := h0.draw k' "run-root" 864) (seed := g0.draw k "run-seed" 32) (agree_drop a1)
  obtain ⟨l2, s2, t2, a2⟩ := test_honest m2 (n := 341) (by rw [Run.grow]; exact (by decide : 341 ≤ 8 * 63))
  rw [d1] at l1 t1 a1 e2; rw [d2] at l2 t2 a2
  have n1 : (ρ1.grow grown (g0.draw k "run-root" 864) s0).2.length = 17280 + 2340 := sent_length
  have n2 : (ρ2.grow grown (h0.draw k' "run-root" 864) (s1.drop (64 * 341))).2.length = 17280 + 1638 := sent_length
  have n0 : (MoulinUnaided.Wire.packMod v).length = 1188 := by simp only [MoulinUnaided.Wire.packMod, MoulinUnaided.Wire.pack, List.length_ofFn, List.length_map, lv]; rfl
  have small : ∀ u ∈ v.map ZMod.val, u < Moulin.P := fun u hu => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 hu; exact ZMod.val_lt w
  have r1 : (h0.draw k' "run-seed" 32).length = 32 := read_length ..
  have r2 : (g0.draw k "run-seed" 32).length = 32 := read_length ..
  let C1 := ρ1.grow grown (g0.draw k "run-root" 864) s0; let A1 := C1.1.answer (h0.draw k' "run-seed" 32) 557
  let C2 := ρ2.grow grown (h0.draw k' "run-root" 864) (s1.drop (64 * 341)); let A2 := C2.1.answer (g0.draw k "run-seed" 32) 341
  let R1 : Picked := ⟨A1.1.choices.take 341, A1.1.strings.take (32 * 341)⟩; let U1 : Picked := ⟨A1.1.choices.drop 341, A1.1.strings.drop (32 * 341)⟩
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
      (.ok C2.2, ⟨ps, j, i, some 5, none, none, none, some C2.1, none, some (s1.take (64 * 341))⟩) :=
    turn_sends rfl (by decide) (l1.trans (by simp [turnBytes, gj])) (by simp [gj])
      (congrArg (· >>= fun s : Bytes => pure (End.grow grown k' ⟨ps, j, i, some 5, none, none, none, none, none, some (List.take (64 * 341) s)⟩ 2 (List.drop (64 * 341) s))) t1)
  have G5 : End.turn grown k ⟨ps, i, j, some 5, none, some U1, some R1, none, none, none⟩ 5 C2.2 =
      (.ok (g0.draw k "run-seed" 32), ⟨ps, i, j, some 6, none, none, some R1, none, some H2, none⟩) :=
    turn_sends rfl (by decide) (n2.trans (by simp [turnBytes, gi])) (by simp [gi]) (congrArg (· >>= fun h => pure (_, (⟨ps, i, j, some 6, none, none, some R1, none, some h, none⟩ : End))) e2)
  have I5 : End.turn grown k' ⟨ps, j, i, some 5, none, none, none, some C2.1, none, some (s1.take (64 * 341))⟩ 5 [] =
      (.ok [], ⟨ps, j, i, some 6, none, none, none, some C2.1, none, some (s1.take (64 * 341))⟩) := turn_idle rfl (by decide) (by simp [turnBytes, gj]) (by simp [gj])
  have G6 : End.turn grown k ⟨ps, i, j, some 6, none, none, some R1, none, some H2, none⟩ 6 [] = (.ok [], ⟨ps, i, j, some 7, none, none, some R1, none, some H2, none⟩) :=
    turn_idle rfl (by decide) (by simp [turnBytes, gi]) (by simp [gi])
  have I6 : End.turn grown k' ⟨ps, j, i, some 6, none, none, none, some C2.1, none, some (s1.take (64 * 341))⟩ 6 (g0.draw k "run-seed" 32) =
      (.ok A2.2, ⟨ps, j, i, some 7, none, none, some A2.1, none, none, some (s1.take (64 * 341))⟩) := turn_sends rfl (by decide) (r2.trans (by simp [turnBytes, gj])) (by simp [gj]) rfl
  have G7 : End.turn grown k ⟨ps, i, j, some 7, none, none, some R1, none, some H2, none⟩ 7 A2.2 = (.ok [], ⟨ps, i, j, some 8, none, none, some R1, none, none, some s2⟩) :=
    turn_sends rfl (by decide) (l2.trans (by simp [turnBytes, gi])) (by simp [gi])
      (congrArg (· >>= fun s => pure ([], (⟨ps, i, j, some 8, none, none, some R1, none, none, some s⟩ : End))) t2)
  have I7 : End.turn grown k' ⟨ps, j, i, some 7, none, none, some A2.1, none, none, some (s1.take (64 * 341))⟩ 7 [] =
      (.ok [], ⟨ps, j, i, some 8, none, none, some A2.1, none, none, some (s1.take (64 * 341))⟩) := turn_idle rfl (by decide) (by simp [turnBytes, gj]) (by simp [gj])
  refine ⟨⟨ps, i, j, some 8, none, none, some R1, none, none, some s2⟩, ⟨ps, j, i, some 8, none, none, some A2.1, none, none, some (s1.take (64 * 341))⟩, ?_,
    ⟨s2, rfl, _, rfl, a2⟩, _, rfl, _, rfl, agree_take a1⟩
  show exchange k k' g0 h0 = _
  rw [exchange, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide +kernel]
  simp only [List.foldlM_cons, List.foldlM_nil, bind, Except.bind, pure, Except.pure, G0, I0, G1, I1, G2, I2, G3, I3, G4, I4, G5, I5, G6, I6, G7, I7]
  rfl
end Refine.GlazeLasting.Setup.Honest
