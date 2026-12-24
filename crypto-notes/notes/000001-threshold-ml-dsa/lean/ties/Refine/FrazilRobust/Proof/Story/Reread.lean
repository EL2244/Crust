import Refine.FrazilRobust.Proof.Story.Encode
import Refine.FrazilRobust.Proof.Story.Sums
import Refine.SeedEngine.Proof.Relay.Codes
/-! The case of a dispute, read and written. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Refine.SeedEngine.Large (P)
open Refine.SeedEngineFirm (birthBytes)
open frazil.key (Group)
open seed_engine (Abort)
open Common (Bytes)

theorem except_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x
  · cases h
  · exact ⟨_, rfl, h⟩
theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a : Except ε α) >>= f = f a := rfl
theorem error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) : (Except.error e : Except ε α) >>= f = .error e := rfl
theorem cutOff_ok {n b x} (h : cutOff n b = .ok x) : x.1.length = n ∧ x.1 ++ x.2 = b := by
  unfold cutOff at h
  split_ifs at h with c
  cases h
  exact ⟨List.length_take_of_le c, List.take_append_drop ..⟩
theorem cutOff_append {n} {a : Bytes} (b) (h : a.length = n) : cutOff n (a ++ b) = .ok (a, b) := by
  rw [cutOff, if_pos (by simp [h]), List.take_left' h, List.drop_left' h]
theorem need_ok {c e u} (h : need c e = .ok u) : c := by by_contra k; simp [need, k] at h
theorem need_pos {c : Prop} (e) (h : c) : need c e = .ok () := if_pos h
theorem need_neg {c : Prop} (e) (h : ¬ c) : need c e = .error e := if_neg h
theorem orElse_ok {α : Type} {e} {x : Option α} {y} (h : orElse e x = .ok y) : x = some y := by cases x <;> cases h; rfl
theorem sourcesIn_ok {g : Group} : ∀ {n b x}, sourcesIn g n b = .ok x →
    x.1.length = n ∧ (∀ s ∈ x.1, IsSource g s) ∧ x.1.flatMap (birthBytes ·.birth) ++ x.2 = b
  | 0, _, _, h => by cases h; simp
  | n + 1, b, _, h => by
    obtain ⟨u, h1, h⟩ := except_bind h
    obtain ⟨s, h2, h⟩ := except_bind h
    obtain ⟨r, h3, h⟩ := except_bind h
    cases h
    obtain ⟨a, c, d⟩ := sourcesIn_ok h3
    exact ⟨by simp [a], by simpa [(sourceIn_ok h2).1] using c, by simp [(sourceIn_ok h2).2, d, (cutOff_ok h1).2]⟩
theorem sourcesIn_put {g : Group} (r : Bytes) : ∀ l : List items.Source, (∀ s ∈ l, IsSource g s) →
    sourcesIn g l.length (l.flatMap (birthBytes ·.birth) ++ r) = .ok (l, r)
  | [], _ => rfl
  | s :: l, h => by
    have := h s (by simp)
    rw [List.length_cons, sourcesIn, List.flatMap_cons, List.append_assoc, cutOff_append _ (IsSource.bytes_length this), ok_bind, sourceIn_eq this, ok_bind,
      sourcesIn_put r l fun a ha => h a (by simp [ha])]
    rfl

/-- m pieces of c bytes. -/
def chunks (c m : ℕ) (u : Bytes) : List Bytes := (List.range m).map fun i => (u.drop (c * i)).take c
theorem chunks_flatten (c m : ℕ) (u : Bytes) : (chunks c m u).flatten = u.take (c * m) := by
  induction m with
  | zero => simp [chunks]
  | succ m ih => rw [chunks, List.range_succ, List.map_append, List.flatten_append, ← chunks, ih, Nat.mul_succ, List.take_add]; simp
theorem chunks_length {c m : ℕ} {u : Bytes} (h : c * m ≤ u.length) : ∀ x ∈ chunks c m u, x.length = c := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have := Nat.mul_le_mul_left c (List.mem_range.1 hi)
  rw [Nat.mul_succ] at this
  simp; omega
theorem chunks_put {α : Type} (c : ℕ) (f : α → Bytes) : ∀ l : List α, (∀ x ∈ l, (f x).length = c) → chunks c l.length (l.flatMap f) = l.map f
  | [], _ => rfl
  | x :: l, h => by
    have e := h x (by simp)
    rw [List.map_cons, ← chunks_put c f l fun a ha => h a (by simp [ha]), chunks, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, chunks]
    refine List.cons_eq_cons.2 ⟨by simp [← e], List.map_congr_left fun i _ => ?_⟩
    simp only [Function.comp, List.flatMap_cons, Nat.succ_eq_add_one, Nat.mul_succ]
    rw [Nat.add_comm, ← List.drop_drop, List.drop_left' e]
theorem le_at (b : Bytes) {i : ℕ} (h : i < b.length) : le 1 (b.getD i 0).val = (b.drop i).take 1 := by
  rw [← number_byte, le_part _ _ (by simp; omega)]
theorem le_small {k : ℕ} (h : k < 256) : le 1 k = [⟨k, h⟩] := by simp [le, Fin.ext_iff, Nat.mod_eq_of_lt h]
def strideIn (x : Bytes) : Stride := ⟨zeros 64, (x.getD 0 0).val, (x.getD 1 0).val⟩
def seatIn (x : Bytes) : Seat := ⟨((x.getD 0 0).val, (x.getD 1 0).val), ((x.getD 2 0).val, number ((x.drop 3).take 2)), [], (0, 0)⟩
theorem strides_eq (n : ℕ) (t : Bytes) : ((List.range n).map fun i => Stride.mk (zeros 64) (t.getD (2 * i) 0).val (t.getD (2 * i + 1) 0).val) =
    (chunks 2 n t).map strideIn := by
  simp [chunks, strideIn, List.getD_eq_getElem?_getD]
/-- The reader, with its parts named. -/
theorem taleIn_eq (g : Group) (b : Bytes) : taleIn g b = (do
    let head ← cutOff 137 b
    let n (i : ℕ) := (head.1.getD i 0).val
    let s ← sourcesIn g (n 133) head.2
    let t ← cutOff (2 * n 134) s.2
    let y : Tale := ⟨number (head.1.take 4), s.1, (n 135, n 136), [], zeros 64, [], (chunks 2 (n 134) t.1).map strideIn, [], []⟩
    need (y.Sized g (n 132)) .Order
    let u ← cutOff (53 * y.masked) t.2
    need (∀ x ∈ (chunks 53 y.masked u.1).map seatIn, y.Has 0 x.attempt ∧ y.Has 1 x.kit) .Order
    let numbers ← orElse .Malformed (unpackP y.released u.2)
    pure ({ y with seats := (chunks 53 y.masked u.1).map seatIn, hashes := (chunks 53 y.masked u.1).map (·.drop 5), numbers },
      ⟨(head.1.drop 4).take 64, n 132, (head.1.drop 68).take 64⟩)) := by
  simp only [taleIn, strides_eq]; rfl

theorem told_of_read {g : Group} {b y x} (h : taleIn g b = .ok (y, x)) : y.Told g x.height ∧ y.bytes x = b := by
  rw [taleIn_eq] at h
  obtain ⟨⟨a, b1⟩, e1, h⟩ := except_bind h
  obtain ⟨⟨s, b2⟩, e2, h⟩ := except_bind h
  obtain ⟨⟨t, b3⟩, e3, h⟩ := except_bind h
  obtain ⟨_, e4, h⟩ := except_bind h
  obtain ⟨⟨u, b4⟩, e5, h⟩ := except_bind h
  obtain ⟨_, e6, h⟩ := except_bind h
  obtain ⟨v, e7, h⟩ := except_bind h
  obtain ⟨l1, rfl⟩ := cutOff_ok e1
  obtain ⟨l2, -, rfl⟩ := sourcesIn_ok e2
  obtain ⟨l3, rfl⟩ := cutOff_ok e3
  obtain ⟨l5, rfl⟩ := cutOff_ok e5
  have e7 := orElse_ok e7
  have z := need_ok e4
  dsimp only at *
  generalize hy : Tale.mk _ s _ [] _ [] _ [] [] = w at *
  have l6 := chunks_length l5.ge
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  subst hy
  refine ⟨⟨⟨z.1, z.2⟩, ⟨by simp only [List.length_map, chunks, List.length_range]; exact le_rfl, need_ok e6⟩,
    ⟨by simp only [List.length_map, chunks, List.length_range]; rfl, fun x hx => ?_⟩, Large.unpackP_length e7, Large.unpackP_lt e7⟩, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    simp [l6 c hc]
  · have p : pack 49 v = b4 := (Batch.Proof.Codes.unpack_some (Option.filter_eq_some_iff.1 e7).1).2.2.2
    have q1 : ((chunks 2 (a.getD 134 0).val t).map strideIn).flatMap (fun s => le 1 s.masked ++ le 1 s.released) = t := by
      rw [List.flatMap_map, List.flatMap_congr (g := id) fun c hc => ?_, List.flatMap_id, chunks_flatten, List.take_of_length_le l3.le]
      have := chunks_length l3.ge c hc
      rw [strideIn, le_at _ (by omega), le_at _ (by omega), List.drop_zero, ← List.take_add]
      exact List.take_of_length_le this.le
    simp only [Tale.bytes, List.zip_map', List.flatMap_map, p, q1, l2, List.length_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.flatMap_congr (g := id) fun c hc => ?_, List.flatMap_id, chunks_flatten, List.take_of_length_le l5.le,
      show (chunks 2 (a.getD 134 0).val t).length = (a.getD 134 0).val by simp [chunks], le_part _ _ (by omega),
      le_at _ (by omega), le_at _ (by omega), le_at _ (by omega), le_at _ (by omega), le_at _ (by omega)]
    · simp only [← List.append_assoc, ← List.take_add]
      rw [List.take_of_length_le l1.le]
    · have := l6 c hc
      rw [seatIn, le_at _ (by omega), le_at _ (by omega), le_at _ (by omega), le_part _ _ (by simp; omega), List.drop_zero]
      simp only [← List.take_add]
      exact List.take_append_drop ..

theorem inTurn_iff (y : Tale) : y.InTurn ↔ ∀ k (h : k < y.steps.length),
    y.steps[k].released = y.maskedIn k - y.releasedIn k ∧ 0 < y.steps[k].masked + y.steps[k].released :=
  ⟨fun h k hk => h (_, k) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk)), fun h s hs => by
    obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hs)
    exact e ▸ h _ hk⟩
theorem released_le {y : Tale} (h : y.InTurn) : ∀ k ≤ y.steps.length, y.releasedIn k ≤ y.maskedIn k
  | 0, _ => le_rfl
  | k + 1, hk => by
    have := released_le h k (by omega)
    rw [Tale.releasedIn_succ y hk, Tale.maskedIn_succ y hk, ((inTurn_iff y).1 h k hk).1]; omega
theorem unpackP_put {l : List ℕ} (h : ∀ x ∈ l, x < P) : unpackP l.length (pack 49 l) = some l := by
  rw [Large.unpackP, Batch.Proof.Codes.unpack_pack fun x hx => (h x hx).trans (by decide)]
  simpa [Option.filter] using h
theorem has_lt {g : Group} {y : Tale} {h k x} (z : y.Sized g h) (e : y.Has k x) (hk : k < 3) : x.1 < 256 ∧ x.2 < if k = 1 then 512 else 128 := by
  obtain ⟨s, hs, e⟩ := e
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 hs
  have := (z.signers.2.2 _ (List.getElem_mem l)).1.body.1
  have := z.counts.1
  unfold InBounds at *
  interval_cases k <;> simp at e ⊢ <;> omega

theorem read_of_told {g : Group} (y : Tale) (x : Feud) (h : y.Told g x.height) (hd : x.d.length = 64) (hl : x.dl.length = 64) (hs : y.steps.length < 256) :
    taleIn g (y.bytes x) = .ok ({ y with first := zeros 64, shown := [], steps := y.steps.map ({ · with d := zeros 64 })
                                         seats := (y.seats.take y.masked).map ({ · with shown := [], told := (0, 0) }) }, x) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := h.counts
  have rm : y.released ≤ y.masked := released_le c2 _ le_rfl
  have coin := has_lt h.toSized c5 (by omega)
  have lt : ∀ s ∈ y.steps, s.masked < 256 ∧ s.released < 256 := fun s hs => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    have := Tale.maskedIn_succ y hk; have := Tale.releasedIn_succ y hk
    have := Tale.maskedIn_le y (k + 1); have := Tale.releasedIn_le y (k + 1); omega
  generalize ea : le 4 y.signers ++ x.d ++ x.dl ++ [x.height, y.sources.length, y.steps.length, y.coin.1, y.coin.2].flatMap (le 1) = a
  have la : a.length = 137 := by simp [← ea, hd, hl]
  have lp : (le 4 y.signers ++ x.d ++ x.dl).length = 132 := by simp [hd, hl]
  have n : (a.getD 132 0).val = x.height ∧ (a.getD 133 0).val = y.sources.length ∧ (a.getD 134 0).val = y.steps.length ∧
      (a.getD 135 0).val = y.coin.1 ∧ (a.getD 136 0).val = y.coin.2 := by
    rw [← ea]
    generalize le 4 y.signers ++ x.d ++ x.dl = p at lp
    simp only [List.flatMap_cons,
      le_small (show x.height < 256 by omega), le_small (show y.sources.length < 256 by omega), le_small hs, le_small coin.1,
      le_small (show y.coin.2 < 256 by have := coin.2; simp at this; omega)]
    simp [lp]
  obtain ⟨n2, n3, n4, n5, n6⟩ := n
  have n0 : number (a.take 4) = y.signers := by
    rw [← ea, List.append_assoc, List.append_assoc, List.take_left' (le_length ..), number_le]
    exact Nat.mod_eq_of_lt h.signers.2.1
  have nd : (a.drop 4).take 64 = x.d := by rw [← ea, List.append_assoc, List.append_assoc, List.drop_left' (le_length ..), List.take_left' hd]
  have nl : (a.drop 68).take 64 = x.dl := by rw [← ea, List.append_assoc, List.drop_left' (by simp [hd]), List.take_left' hl]
  have st : (chunks 2 y.steps.length (y.steps.flatMap fun s => le 1 s.masked ++ le 1 s.released)).map strideIn = y.steps.map ({ · with d := zeros 64 }) := by
    rw [chunks_put 2 _ _ fun _ _ => by simp, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    simp [strideIn, le_small (lt s hs).1, le_small (lt s hs).2]
  let z : Tale := ⟨y.signers, y.sources, y.coin, [], zeros 64, [], y.steps.map ({ · with d := zeros 64 }), [], []⟩
  have zm : z.maskedIn = y.maskedIn := funext fun k => by simp [z, Tale.maskedIn, ← List.map_take, Function.comp_def]
  have zr : z.releasedIn = y.releasedIn := funext fun k => by simp [z, Tale.releasedIn, ← List.map_take, Function.comp_def]
  have zm' : z.masked = y.masked := by rw [Tale.masked, zm]; simp [z, Tale.masked]
  have zr' : z.released = y.released := by rw [Tale.released, zr]; simp [z, Tale.released]
  have zs : z.Sized g x.height := ⟨h.signers, c1, (inTurn_iff z).2 fun k hk => by
    simpa [z, zm, zr] using (inTurn_iff y).1 c2 k (by simpa [z] using hk), zm' ▸ c3, zr' ▸ c4, c5⟩
  let f (s : Seat × Bytes) := le 1 s.1.attempt.1 ++ le 1 s.1.attempt.2 ++ le 1 s.1.kit.1 ++ le 2 s.1.kit.2 ++ s.2
  have lz : (y.seats.zip y.hashes).length = y.masked := by have := h.seats.1; simp [h.hashes.1]; omega
  have lf : ∀ s ∈ y.seats.zip y.hashes, (f s).length = 53 := fun s hs => by simp [f, h.hashes.2 _ (List.of_mem_zip hs).2]
  have ch : chunks 53 y.masked ((y.seats.zip y.hashes).flatMap f) = (y.seats.zip y.hashes).map f := lz ▸ chunks_put 53 f _ lf
  have se : ((y.seats.zip y.hashes).map f).map seatIn = (y.seats.take y.masked).map ({ · with shown := [], told := (0, 0) }) := by
    rw [show y.seats.take y.masked = (y.seats.zip y.hashes).map Prod.fst from List.ext_getElem (by simp [lz, h.seats.1]) fun _ _ _ => by simp,
      List.map_map, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    have k := h.seats.2 _ (List.of_mem_zip hs).1
    have k1 := has_lt h.toSized k.1 (by omega)
    have k2 := has_lt h.toSized k.2 (by omega)
    simp only [reduceIte, zero_ne_one] at k1 k2
    simp [seatIn, f, le_small k1.1, le_small (show s.1.attempt.2 < 256 by omega), le_small k2.1, List.take_left' (le_length 2 _), number_le,
      Nat.mod_eq_of_lt (show s.1.kit.2 < 65536 by omega)]
  have ha : ((y.seats.zip y.hashes).map f).map (·.drop 5) = y.hashes := by
    rw [List.map_map, List.map_congr_left (f := _ ∘ f) (g := Prod.snd) fun s _ => List.drop_left' (by simp), List.map_snd_zip (by have := h.seats.1; have := h.hashes.1; omega)]
  rw [taleIn_eq, Tale.bytes, ea, List.append_assoc, List.append_assoc, List.append_assoc, cutOff_append _ la, ok_bind]
  simp only [n0, n2, n3, n4, n5, n6, nd, nl]
  rw [sourcesIn_put _ _ fun s hs => (h.signers.2.2 s hs).1, ok_bind, cutOff_append _ (flatMap_length _ 2 (fun _ => by simp) _), ok_bind]
  simp only [st]
  rw [need_pos _ zs, ok_bind, zm', zr', cutOff_append _ (by rw [← lz, List.length_flatMap, List.map_congr_left lf]; simp [Nat.mul_comm]), ok_bind]
  simp only [f] at ch se ha
  simp only [ch, se, ha]
  rw [need_pos, ok_bind, ← h.numbers.1, unpackP_put h.numbers.2]
  · rfl
  · intro s hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
    exact h.seats.2 u (List.mem_of_mem_take hu)

end Refine.FrazilRobust.Proof
