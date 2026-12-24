import Refine.Serac.Proof.Sources.Built
/-! # What the engine draws for this program -/
noncomputable section
namespace Refine.Serac.Proof.Sources
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Build
open Refine.SeedEngine.Proof serac
open seed_engine.program hiding Ring Unit
open Rust (nats bytes)
open Common (Bytes)

/-- The readers give the points and values x of the plan P. -/
def Reads (o : draw.Outside) (P : Plan) (x : Mem) : Prop := ∀ w : Usize, w.val < P.nodes.val.length → let ring := (node P w.val).ring
  (ring = .K → draw.Outside.k o w ⦃ l => elsK l.val = (x.points w.val).ks ⦄ ∧ draw.Outside.known_k o w ⦃ l => elsK l.val = (x.values w.val).ks ⦄) ∧
  (draw.Outside.f o w ⦃ l => RedF l.val ∧ elsF l.val = (x.points w.val).fs ⦄ ∧
    draw.Outside.known_f o w ⦃ l => RedF l.val ∧ elsF l.val = (x.values w.val).fs ⦄) ∧
  (ring = .P → draw.Outside.p o w ⦃ l => RedP l.val ∧ l.val.map resP = (x.points w.val).ps ⦄ ∧
    draw.Outside.known_p o w ⦃ l => RedP l.val ∧ l.val.map resP = (x.values w.val).ps ⦄)

variable {aes : Cipher} {P : Plan} {k : keys.Keys} {id : Bytes} {m : Mem} {o : draw.Outside} {w a : ℕ} {v : Option Usize}
  {count slot start : Usize} {copy apart}
theorem read_k (h : Reads o P (Batch.drawn aes P k .Release id m)) (ht : P.terms = k.terms) (hw : w < P.nodes.val.length)
    (f : Fills P w ⟨familyOf v, .K, count, slot, copy, apart⟩ start) (ha : start.val = a) :
    o.k (word w) ⦃ l => elsK l.val = (List.range count.val).map fun i => total k id (v.map (·.val)) (phiE k slot.val) (pieceK aes k a i) ⦄ ∧
    (v = some k.me → o.known_k (word w) ⦃ l => elsK l.val = (List.range count.val).map fun i => total k id (v.map (·.val)) 1 (pieceK aes k a i) ⦄) := by
  have := (h (word w) (by rwa [word_val f.1])).1 (by rw [word_val f.1]; exact f.2.1)
  rw [word_val f.1, f.points, total_k f, ht, ha] at this
  refine ⟨this.1, fun e => ?_⟩
  subst e
  have g := this.2
  rwa [f.values rfl, total_k f, ha] at g
theorem read_f (h : Reads o P (Batch.drawn aes P k .Release id m)) (hw : w < P.nodes.val.length)
    (f : Fills P w ⟨familyOf v, .F, count, 0#usize, copy, apart⟩ start) (ha : start.val = a) :
    o.f (word w) ⦃ l => RedF l.val ∧ elsF l.val = (List.range count.val).map fun i => total k id (v.map (·.val)) (phiF k) (pieceF aes k a i) ⦄ ∧
    (v = some k.me → o.known_f (word w) ⦃ l => RedF l.val ∧
      elsF l.val = (List.range count.val).map fun i => total k id (v.map (·.val)) 1 (pieceF aes k a i) ⦄) := by
  have := (h (word w) (by rwa [word_val f.1])).2.1
  have e0 : (fun U => inF (phis P.terms (0#usize).val k.me.val U).q) = phiF k := by funext U; simp [phis, phiF]
  rw [word_val f.1, f.points, total_f f, e0, ha] at this
  refine ⟨this.1, fun e => ?_⟩
  subst e
  have g := this.2
  have e1 : (fun U => inF ((1 : ℕ → Weights) U).q) = 1 := funext fun _ => map_one (AdjoinRoot.of _)
  rwa [f.values rfl, total_f f, e1, ha] at g
theorem read_p (h : Reads o P (Batch.drawn aes P k .Release id m)) (hw : w < P.nodes.val.length)
    (f : Fills P w ⟨familyOf v, .P, count, slot, copy, apart⟩ start) (ha : start.val = a) :
    o.p (word w) ⦃ l => l.val.length = count.val ∧ RedP l.val ∧ ∀ i, 6 * i + 6 ≤ count.val →
      sixFrom ((nats l.val).drop (6 * i)) = total k id (v.map (·.val)) (phiSix k) (pieceSix aes k a i) ⦄ ∧
    (v = some k.me → o.known_p (word w) ⦃ l => l.val.length = count.val ∧ RedP l.val ∧ ∀ i, 6 * i + 6 ≤ count.val →
      sixFrom ((nats l.val).drop (6 * i)) = total k id (v.map (·.val)) 1 (pieceSix aes k a i) ⦄) := by
  have := (h (word w) (by rwa [word_val f.1])).2.2 (by rw [word_val f.1]; exact f.2.1)
  rw [word_val f.1, f.points] at this
  subst ha
  refine ⟨spec_mono this.1 fun l ⟨r, e⟩ => ⟨(total_p f _ _ e).1, r, (total_p f _ _ e).2⟩, fun e => ?_⟩
  subst e
  have g := this.2
  have e1 : (fun U => inSix ((1 : ℕ → Weights) U).p) = 1 := funext fun _ => inSix_one
  rw [f.values rfl] at g
  exact spec_mono g fun l ⟨r, e⟩ => ⟨(total_p f _ _ e).1, r, e1 ▸ (total_p f _ _ e).2⟩

theorem start_val {A : List Entry} {e : Entry} {a : ℕ} (h : e.copy = none) (ha : ends A = a) (hs : a < 2 ^ 32) : (startOf A e).val = a := by
  rw [startOf, if_pos h, ha, word_val hs]
theorem drawn_of {w : release.Sources} {κ : ℕ} {keepers : List Usize} {n wide : Usize} (h : Reads o w.plan (Batch.drawn aes w.plan k .Release id m))
    (ht : w.plan.terms = k.terms) (hn : n.val = keepers.length) (hn' : keepers.length ≤ 32) (hκ : 0 < κ ∧ κ ≤ 32) (hw : wide.val = 6 * keepers.length)
    (hl : w.plan.nodes.val.length = (entries κ keepers n wide slot).length)
    (fill : ∀ A e B, entries κ keepers n wide slot = A ++ e :: B → Fills w.plan A.length e (startOf A e)) (h1 : w.top.val = (List.range κ).map word)
    (h2 : w.keys.val = (List.range keepers.length).map fun i => triple (κ + 3 * i)) (h3 : w.blinds = triple (κ + 3 * keepers.length)) :
    Drawn w o keepers.length κ ((nats keepers).idxOf? k.me.val) (secrets aes k id (nats keepers) slot.val) := by
  have lt : (tops n κ).length = κ := by simp [tops]
  have hl : w.plan.nodes.val.length = κ + 3 * keepers.length + 3 := by rw [hl, entries, List.length_append, List.length_append, lt, keyed_length]; rfl
  have et := ends_tops n (by omega) hκ.1
  have ln : (nats keepers).length = keepers.length := by simp [nats]
  have key (i) (hi : i < keepers.length) : HoldKeys w.keys.val[i]! o.k o.f o.p ((secrets aes k id (nats keepers) slot.val).keys i) ∧
      (keepers[i] = k.me → HoldKeys w.keys.val[i]! o.known_k o.known_f o.known_p (keysAt aes k id k.me.val (2 * keepers.length + 10 * i) 1 1 1)) := by
    set A := tops n κ ++ (keepers.take i).flatMap keyed with hA
    have la : A.length = κ + 3 * i := by rw [hA, List.length_append, lt, keyed_length, List.length_take, min_eq_left hi.le]
    have ea : ends A = 2 * keepers.length + 10 * i := by rw [hA, ends_append, et, ends_keyed, List.length_take, min_eq_left hi.le, hn]
    obtain ⟨B, split⟩ : ∃ B, entries κ keepers n wide slot = A ++ (keyed keepers[i] ++ B) := by
      have : keepers.flatMap keyed = (keepers.take i).flatMap keyed ++ (keyed keepers[i] ++ (keepers.drop (i + 1)).flatMap keyed) := by
        rw [← List.flatMap_cons, ← List.flatMap_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
      exact ⟨_, by rw [entries, this, hA]; simp only [List.append_assoc]; rfl⟩
    have f0 := fill A _ _ split
    have f1 := fill (A ++ [_]) _ _ (split.trans (List.append_cons ..))
    have f2 := fill (A ++ [_] ++ [_]) _ _ (split.trans ((List.append_cons ..).trans (List.append_cons ..)))
    simp only [List.length_append, la, List.length_singleton] at f0 f1 f2
    have r0 := read_k (v := some keepers[i]) h ht (by omega) f0 (start_val rfl ea (by omega))
    have r1 := read_f (v := some keepers[i]) (a := 2 * keepers.length + 10 * i + 4) h (by omega) f1 (start_val rfl (by
      rw [ends_append, ea]; simp [ends, blocksOf, unitOf, room, unitBytes, word_val]) (by omega))
    have r2 := read_p (v := some keepers[i]) (a := 2 * keepers.length + 10 * i + 7) h (by omega) f2 (start_val rfl (by
      rw [ends_append, ends_append, ea]; simp [ends, blocksOf, unitOf, room, unitBytes, word_val]) (by omega))
    have ev : (nats keepers)[i]! = keepers[i].val := by simp [nats, hi]
    rw [h2, getElem!_pos _ i (by simpa using hi), List.getElem_map, List.getElem_range]
    refine ⟨⟨?_, ?_, spec_mono r2.1 fun l ⟨a, b, c⟩ => ⟨a, b, ?_⟩⟩, fun e => ⟨?_, ?_, spec_mono (r2.2 (congrArg some e)) fun l ⟨a, b, c⟩ => ⟨a, b, ?_⟩⟩⟩
    · simp only [secrets, ln, ev]; exact r0.1
    · simp only [secrets, ln, ev]; exact r1.1
    · simp only [secrets, ln, ev]; exact c 0 (by simp)
    · exact e ▸ r0.2 (congrArg some e)
    · exact e ▸ r1.2 (congrArg some e)
    · exact e ▸ c 0 (by simp)
  set A := tops n κ ++ keepers.flatMap keyed with hA
  have la : A.length = κ + 3 * keepers.length := by rw [hA, List.length_append, lt, keyed_length]
  have ea : ends A = 12 * keepers.length := by rw [hA, ends_append, et, ends_keyed, hn]; omega
  have f0 := fill A _ _ rfl
  have f1 := fill (A ++ [_]) _ _ (List.append_cons ..)
  have f2 := fill (A ++ [_] ++ [_]) _ _ ((List.append_cons ..).trans (List.append_cons ..))
  simp only [List.length_append, la, List.length_singleton] at f0 f1 f2
  have w11 := word_val (show 11 * keepers.length < 2 ^ 32 by omega)
  have w6 := word_val (show 6 * keepers.length < 2 ^ 32 by omega)
  have r0 := read_f (v := none) h (by omega) f0 (start_val rfl ea (by omega))
  have r1 := read_p (v := none) (a := 12 * keepers.length + (11 * keepers.length + 3) / 4) h (by omega) f1 (start_val rfl (by
    rw [ends_append, ea]; simp [ends, blocksOf, unitOf, room, unitBytes, hn, w11]; omega) (by omega))
  have r2 := read_k (v := none) (a := 15 * keepers.length + (11 * keepers.length + 3) / 4) h ht (by omega) f2 (start_val rfl (by
    rw [ends_append, ends_append, ea]; simp [ends, blocksOf, unitOf, room, unitBytes, hn, hw, w11, w6]; omega) (by omega))
  rw [hn] at r0 r2
  rw [hw] at r1
  refine ⟨⟨by simp [h2], fun i hi => (key i hi).1⟩, fun i hi => ?_, ⟨by simp [h1], fun s hs => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨hi', e, -⟩ := List.idxOf?_eq_some_iff.1 hi
    have e' : (nats keepers).idxOf k.me.val = i := by rw [List.idxOf_eq_getD_idxOf?, Option.mem_def.1 hi]; rfl
    simp only [secrets, ln, e']
    exact (key i (ln ▸ hi')).2 (UScalar.eq_of_val_eq (by simpa [nats] using e))
  · have split : entries κ keepers n wide slot = (tops n κ).take s ++ (tops n κ)[s] :: ((entries κ keepers n wide slot).drop (s + 1)) := by
      conv_lhs => rw [← List.take_append_drop s (entries ..), List.drop_eq_getElem_cons (by simp [entries, lt]; omega)]
      simp only [entries, List.append_assoc, List.take_append_of_le_length (show s ≤ (tops n κ).length by omega),
        List.getElem_append_left (show s < (tops n κ).length by omega)]
    have f := fill _ _ _ split
    simp only [List.length_take, lt, min_eq_left hs.le] at f
    simp only [tops, List.getElem_map, List.getElem_range] at f
    have r := (read_k (v := none) (a := 0) h ht (by omega) f (by
      rcases Nat.eq_zero_or_pos s with rfl | c
      · exact start_val rfl rfl (by norm_num)
      · rw [startOf, if_neg (by simp [c])]; rfl)).1
    rw [hn, word_val (by omega)] at r
    rw [h1, getElem!_pos _ s (by simpa using hs), List.getElem_map, List.getElem_range]
    exact r
  · rw [h3]; simp only [secrets, ln]; exact r0.1
  · rw [h3]; simp only [secrets, ln]; exact spec_mono r1.1 fun l ⟨a, b, c⟩ => ⟨a, b, fun i hi => c i (by omega)⟩
  · rw [h3]; simp only [secrets, ln]; exact r2.1

end Refine.Serac.Proof.Sources
