import Refine.SeedEngine.Proof.Honest.PadsMath
import Refine.SeedEngine.Proof.Honest.WideBase
import Refine.SeedEngine.Proof.Relay.ShortSums
/-! # Public vectors in all rings form a group -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Wide
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Codes Pads
variable {m c : ℕ} {ring : Ring} {v w : Vec}

/-- The width of a ring of values modulo 2^n. -/
def bitsOf : Ring → ℕ | .Z n | .L n => n.val | _ => 0
/-- The modulus of its words. -/
def modOf : Ring → ℕ | .Z _ | .L _ => 2 ^ 64 | .Large | .Large6 => Large.P | _ => wideP
/-- A vector that bytes can give. -/
def Told (m : ℕ) (ring : Ring) (c : ℕ) (v : Vec) : Prop :=
  PlainRing ring ∧ v.Fills m 1 ring c ∨ (WideRing ring ∧ ∃ l, l.length = wideLen ring c ∧ v = ofWide ring c l) ∨
    ShortRing ring ∧ ∃ l, l.length = shortLen ring c ∧ v = ofShort ring c l
def lanes (ring : Ring) (v : Vec) (i : ℕ) : (K × F × Fq) × Lam (bitsOf ring) × Fp × Six × Fs × P26 × Large.Fp × Large.Six :=
  (Pads.lane v i, (v.ls _).getD i 0, v.ps.getD i 0, v.sixes.getD i 0, v.ss.getD i 0, v.ts.getD i 0,
    v.larges.getD i 0, v.large6s.getD i 0)
theorem wide_add (h : WideRing ring) {a b : List ℕ} (e : a.length = b.length) :
    ofWide ring c (addMod (modOf ring) a b) = (ofWide ring c a).add (ofWide ring c b) := by
  rcases h with ⟨n, rfl | rfl, -, h⟩ | rfl | rfl | rfl | rfl
  exacts [ofZ_add n (by omega) c a b, ofL_add n (by omega) c e, ofP_add c a b, ofSix_add c e, ofLarge_add c a b, ofLarge6_add c e]
theorem cast_neg {R : Type} [CommRing R] {M : ℕ} (h : (M : R) = 0) (p : 0 < M) (a : ℕ) : ((M - a % M : ℕ) : R) = -a := by
  rw [Nat.cast_sub (Nat.mod_lt _ p).le, h, zero_sub]
  conv_rhs => rw [← Nat.mod_add_div a M, Nat.cast_add, Nat.cast_mul, h, zero_mul, add_zero]
theorem neg_get {R : Type} [CommRing R] {M : ℕ} (h : (M : R) = 0) (p : 0 < M) (l : List ℕ) (i : ℕ) :
    (((l.map fun a => M - a % M)[i]! : ℕ) : R) = -(l[i]! : ℕ) := by
  by_cases c : i < l.length <;> simp [c, cast_neg h p]
theorem wide_neg (h : WideRing ring) (a : List ℕ) : ofWide ring c (a.map fun x => modOf ring - x % modOf ring) = (ofWide ring c a).neg := by
  have six : ((wideP : ℕ) : Six) = 0 := by rw [← inSix_nat, ZMod.natCast_self, inSix_zero]
  have big : ((Large.P : ℕ) : Large.Six) = 0 := by rw [← Large.inSix_nat, ZMod.natCast_self, Large.inSix_zero]
  rcases h with ⟨n, rfl | rfl, -, h⟩ | rfl | rfl | rfl | rfl
  · have z : ((2 ^ 64 : ℕ) : Lam n.val) = 0 := by rw [Nat.cast_pow, Nat.cast_ofNat]; exact two_pow_L (by omega)
    simp only [ofWide, numbersOf_eq, Vec.neg, modOf, List.map_map, Function.comp_def, cast_neg z (by norm_num)]
  · have z : ((2 ^ 64 : ℕ) : Lam n.val) = 0 := by rw [Nat.cast_pow, Nat.cast_ofNat]; exact two_pow_L (by omega)
    simp only [ofWide, wholeL, Vec.neg, modOf, List.map_map, Function.comp_def, along, neg_get z (by norm_num), neg_mul, sum_neg_distrib]
  · simp only [ofWide, Vec.neg, modOf, List.map_map, Function.comp_def, cast_neg (ZMod.natCast_self wideP) wideP_pos]
  · simp only [ofWide, wholeSix, Vec.neg, modOf, List.map_map, Function.comp_def, sixFrom, ← List.map_drop, neg_get six wideP_pos, neg_mul,
      sum_neg_distrib]
  · simp only [ofWide, Vec.neg, modOf, List.map_map, Function.comp_def, cast_neg (ZMod.natCast_self Large.P) Large.P_pos]
  · simp only [ofWide, wholeLarge, Vec.neg, modOf, List.map_map, Function.comp_def, Large.sixFrom, ← List.map_drop, neg_get big Large.P_pos,
      neg_mul, sum_neg_distrib]
theorem short_map (h : ShortRing ring) (f : ℕ → ℕ) (g : P26 → P26) (g' : Fs → Fs) (a : List ℕ) (e : ∀ x, ((f x : ℕ) : Fs) = g' x)
    (e' : ∀ l : List ℕ, pOf (l.map f) = g (pOf l)) :
    ofShort ring c (a.map f) = match ofShort ring c a with | .ten l => .ten (l.map g') | .p26 l => .p26 (l.map g) | v => v := by
  rcases h with rfl | rfl
  · simp only [ofShort, List.map_map, Function.comp_def, e]
  · simp only [ofShort, pList, List.map_map, Function.comp_def, ← List.map_drop, ← List.map_take, e']
theorem short_neg (h : ShortRing ring) (a : List ℕ) : ofShort ring c (a.map fun x => 1021 - x % 1021) = (ofShort ring c a).neg := by
  have z : ((1021 : ℕ) : P26) = 0 := by simpa using (cast_mod_p 1021).symm
  rw [short_map h _ (- ·) (- ·) a (cast_neg (ZMod.natCast_self 1021) (by norm_num)) fun l => by
    simp only [pOf_eq, List.length_map, neg_get z (by norm_num), neg_mul, sum_neg_distrib]]
  rcases h with rfl | rfl <;> rfl
theorem short_mod (h : ShortRing ring) (a : List ℕ) : ofShort ring c (a.map (· % 1021)) = ofShort ring c a := by
  rw [short_map h _ id id a (ZMod.natCast_mod · 1021) fun l => by simp only [pOf_eq, List.length_map, mod_get, cast_mod_p, id]]
  rcases h with rfl | rfl <;> simp [ofShort]
theorem apart (ring : Ring) : ¬ (PlainRing ring ∧ WideRing ring) ∧ ¬ (PlainRing ring ∧ ShortRing ring) ∧ ¬ (WideRing ring ∧ ShortRing ring) := by
  cases ring <;> simp [PlainRing, WideRing, ShortRing]
namespace Told
theorem add (hm : Degree m) (h : Told m ring c v) (h' : Told m ring c w) : Told m ring c (v.add w) := by
  obtain ⟨x, y, z⟩ := apart ring
  rcases h with ⟨p, h⟩ | ⟨p, a, la, rfl⟩ | ⟨p, a, la, rfl⟩ <;> rcases h' with ⟨q, h'⟩ | ⟨q, b, lb, rfl⟩ | ⟨q, b, lb, rfl⟩ <;> try tauto
  · exact .inl ⟨p, h.add hm (.inl rfl) h'⟩
  · exact .inr (.inl ⟨p, _, by simp [addMod, la, lb], (wide_add p (la.trans lb.symm)).symm⟩)
  · exact .inr (.inr ⟨p, _, by simp [addMod, la, lb], (ofShort_add p c (la.trans lb.symm)).symm⟩)
theorem neg (h : Told m ring c v) : Told m ring c v.neg := by
  rcases h with ⟨p, h⟩ | ⟨p, a, la, rfl⟩ | ⟨p, a, la, rfl⟩
  exacts [.inl ⟨p, h.neg⟩, .inr (.inl ⟨p, _, by simpa using la, (wide_neg p a).symm⟩), .inr (.inr ⟨p, _, by simpa using la, (short_neg p a).symm⟩)]
theorem zero (hr : RingOk ring) : Told m ring c (.zero ring c) :=
  hr.imp (fun p => ⟨p, .zero m 1 p c⟩) (·.imp (fun p => ⟨p, _, by simp, (ofWide_zeros p c).symm⟩) fun p => ⟨p, _, by simp, (ofShort_zeros p c).symm⟩)
theorem of_decode (hr : RingOk ring) {b} (h : decode ring c b = some v) : Told m ring c v := by
  refine hr.imp (fun p => ⟨p, .of_decode m p h⟩) (·.imp (fun p => ⟨p, ?_⟩) fun p => ⟨p, ?_⟩)
  swap
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 (decode_short p .. ▸ h); exact ⟨l, (unpackS_facts e).1, rfl⟩
  rcases p with ⟨n, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 (decode_Z .. ▸ h); exact ⟨l, (unpack_some e).2.1, rfl⟩
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 (decode_L .. ▸ h); exact ⟨l, (unpack_some e).2.1, rfl⟩
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 (decode_P' .. ▸ h); exact ⟨l, (unpackPrimes_some e).2.1, rfl⟩
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 (decode_Six .. ▸ h); exact ⟨l, (unpackPrimes_some e).2.1, rfl⟩
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 (decode_Large' .. ▸ h); exact ⟨l, (unpackLarge_some e).2.1, rfl⟩
  · obtain ⟨l, e, rfl⟩ := Option.map_eq_some_iff.1 (decode_Large6 .. ▸ h); exact ⟨l, (unpackLarge_some e).2.1, rfl⟩
theorem reads (hm : Degree m) (h : Told m ring c v) : decode ring c (encode m ring v) = some v := by
  rcases h with ⟨-, h⟩ | ⟨p, l, e, rfl⟩ | ⟨p, l, e, rfl⟩
  · exact h.decode_encode hm
  swap
  · have lt : ∀ x ∈ l.map (· % 1021), x < 1021 := fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact Nat.mod_lt _ (by norm_num)
    have := unpackS_pack lt
    rw [List.length_map, e] at this
    rw [← short_mod p, decode_short p, show encode m ring (ofShort ring c (l.map (· % 1021))) = pack 10 (l.map (· % 1021)) by
      rcases p with rfl | rfl
      exacts [encode_ten lt, encode_p26 (by rw [List.length_map]; exact e) lt], this]
    rfl
  have lt : ∀ x ∈ l.map (· % wideP), x < wideP := fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact Nat.mod_lt _ wideP_pos
  have lt' : ∀ x ∈ l.map (· % Large.P), x < Large.P := fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact Nat.mod_lt _ Large.P_pos
  have back := unpackLarge_pack lt'
  rw [List.length_map, e] at back
  rcases p with ⟨n, rfl | rfl, p, -⟩ | rfl | rfl | rfl | rfl <;> simp only [wideLen] at e back
  · have := unpack_pack (mods_lt n.val l)
    rw [List.length_map, e] at this
    rw [ofWide, encode_numbers hm n p, decode_Z, this]; exact congrArg some (ofZ_mod n c l)
  · have := unpack_pack (mods_lt n.val l)
    rw [List.length_map, e] at this
    rw [ofWide, encode_wholeL n p e, decode_L, this]; exact congrArg some (ofL_mod n c l)
  · have s : ofWide .P c (l.map (· % wideP)) = ofWide .P c l := by simp only [ofWide, List.map_map, Function.comp_def, ZMod.natCast_mod]
    rw [← s, ofWide, encode_big lt, decode_P']
    exact congrArg (Option.map _) (unpackPrimes_pack (whole := false) (by simpa using e) lt)
  · have s : ofWide .Six c (l.map (· % wideP)) = ofWide .Six c l := by
      simp only [ofWide, wholeSix, sixFrom, ← List.map_drop, mod_get, cast_mod_P]
    rw [← s, show ofWide .Six c (l.map (· % wideP)) = wholeSix c _ from rfl, encode_six (by simpa using e) lt, decode_Six]
    exact congrArg (Option.map _) (unpackPrimes_pack (whole := true) (by simpa using e) lt)
  · have s : ofWide .Large c (l.map (· % Large.P)) = ofWide .Large c l := by
      simp only [ofWide, List.map_map, Function.comp_def, ZMod.natCast_mod]
    rw [← s, ofWide, encode_large lt', decode_Large']
    exact congrArg (Option.map _) back
  · have s : ofWide .Large6 c (l.map (· % Large.P)) = ofWide .Large6 c l := by
      simp only [ofWide, wholeLarge, Large.sixFrom, ← List.map_drop, mod_get, cast_mod_large]
    rw [← s, show ofWide .Large6 c (l.map (· % Large.P)) = wholeLarge c _ from rfl, encode_large6 (by simpa using e) lt', decode_Large6]
    exact congrArg (Option.map _) back
theorem ok (h : Told m ring c v) : RingOk ring := h.imp (·.1) (·.imp (·.1) (·.1))
theorem has (hm : Degree m) (h : Told m ring c v) : v.Has ring c := has_of_decode h.ok (h.reads hm)
theorem shape (hr : RingOk ring) (a : v.Has ring c) (b : w.Has ring c) : (∃ x y, v = .k x ∧ w = .k y ∧ x.length = y.length) ∨
    (∃ x y, v = .q x ∧ w = .q y ∧ x.length = y.length) ∨ (∃ x y, v = .f x ∧ w = .f y ∧ x.length = y.length) ∨
    (∃ x y, v = .two (bitsOf ring) x ∧ w = .two (bitsOf ring) y ∧ x.length = y.length) ∨
    (∃ x y, v = .big x ∧ w = .big y ∧ x.length = y.length) ∨ (∃ x y, v = .six x ∧ w = .six y ∧ x.length = y.length) ∨
    (∃ x y, v = .large x ∧ w = .large y ∧ x.length = y.length) ∨ (∃ x y, v = .large6 x ∧ w = .large6 y ∧ x.length = y.length) ∨
    (∃ x y, v = .ten x ∧ w = .ten y ∧ x.length = y.length) ∨ ∃ x y, v = .p26 x ∧ w = .p26 y ∧ x.length = y.length := by
  rcases hr with (rfl | rfl | rfl | rfl) | (⟨n, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl) | rfl | rfl
  · exact .inl ⟨_, _, a.1, b.1, a.2.trans b.2.symm⟩
  · exact .inr (.inl ⟨_, _, a.1, b.1, a.2.trans b.2.symm⟩)
  · exact .inl ⟨_, _, a.1, b.1, a.2.trans b.2.symm⟩
  · exact .inr (.inr (.inl ⟨_, _, a.1, b.1, a.2.trans b.2.symm⟩))
  · exact .inr (.inr (.inr (.inl ⟨_, _, a.1, b.1, a.2.trans b.2.symm⟩)))
  · exact .inr (.inr (.inr (.inl ⟨_, _, a.1, b.1, a.2.trans b.2.symm⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, a.1, b.1, a.2.trans b.2.symm⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, a.1, b.1, a.2.trans b.2.symm⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, a.1, b.1, a.2.trans b.2.symm⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, a.1, b.1, a.2.trans b.2.symm⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, a.1, b.1, a.2.trans b.2.symm⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, a.1, b.1, a.2.trans b.2.symm⟩))))))))
theorem lanes_add (hm : Degree m) (h : Told m ring c v) (h' : Told m ring c w) (i : ℕ) :
    lanes ring (v.add w) i = lanes ring v i + lanes ring w i := by
  rcases shape h.ok (h.has hm) (h'.has hm) with e | e | e | e | e | e | e | e | e | e <;> obtain ⟨x, y, rfl, rfl, e⟩ := e <;>
    simp only [lanes, Pads.lane, Vec.add, map_readAt_self, Vec.ls, Vec.ks, Vec.fs, Vec.qs, Vec.ps, Vec.sixes, Vec.ss, Vec.ts, Vec.larges,
      Vec.large6s, List.getD_nil, Prod.mk_add_mk,
      add_zero, getD_zip _ (add_zero _) e]
theorem lanes_neg (hm : Degree m) (h : Told m ring c v) (i : ℕ) : lanes ring v.neg i = -lanes ring v i := by
  rcases shape h.ok (h.has hm) (h.has hm) with e | e | e | e | e | e | e | e | e | e <;> obtain ⟨x, -, rfl, -⟩ := e <;>
    simp only [lanes, Pads.lane, Vec.neg, map_readAt_self, Vec.ls, Vec.ks, Vec.fs, Vec.qs, Vec.ps, Vec.sixes, Vec.ss, Vec.ts, Vec.larges,
      Vec.large6s, List.getD_nil, Prod.neg_mk,
      neg_zero, getD_map0 _ neg_zero]
theorem ext (hm : Degree m) (h : Told m ring c v) (h' : Told m ring c w) (e : ∀ i, lanes ring v i = lanes ring w i) : v = w := by
  have a := h.has hm
  have b := h'.has hm
  rcases h.ok with (rfl | rfl | rfl | rfl) | (⟨n, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl) | rfl | rfl <;> rw [a.1, b.1] <;> congr 1
  · exact list_ext a.2 b.2 fun i _ => congrArg (·.1.1) (e i)
  · exact list_ext a.2 b.2 fun i _ => congrArg (·.1.2.2) (e i)
  · exact list_ext a.2 b.2 fun i _ => congrArg (·.1.1) (e i)
  · exact list_ext a.2 b.2 fun i _ => congrArg (·.1.2.1) (e i)
  · exact list_ext a.2 b.2 fun i _ => congrArg (·.2.1) (e i)
  · exact list_ext a.2 b.2 fun i _ => congrArg (·.2.1) (e i)
  · exact list_ext a.2 b.2 fun i _ => congrArg (·.2.2.1) (e i)
  · exact list_ext a.2 b.2 fun i _ => congrArg (·.2.2.2.1) (e i)
  · exact list_ext a.2 b.2 fun i _ => congrArg (·.2.2.2.2.2.2.1) (e i)
  · exact list_ext a.2 b.2 fun i _ => congrArg (·.2.2.2.2.2.2.2) (e i)
  · exact list_ext a.2 b.2 fun i _ => congrArg (·.2.2.2.2.1) (e i)
  · exact list_ext a.2 b.2 fun i _ => congrArg (·.2.2.2.2.2.1) (e i)
theorem of_nextVec (hr : RingOk ring) {t i j} (h : nextVec t i ring c = some (v, j)) : Told m ring c v := by
  refine hr.imp (fun p => ⟨p, .of_nextVec m p h⟩) (·.imp (fun p => ⟨p, ?_⟩) fun p => ⟨p, ?_⟩)
  swap
  · rcases p with rfl | rfl <;> obtain ⟨a, e, f⟩ := Option.map_eq_some_iff.1 h <;> cases f
    · exact ⟨a.1, (Pads.manyBelowP_facts e).1, by simp [ofShort, ← List.map_eq_flatMap]⟩
    · exact ⟨a.1, (Pads.manyBelowP_facts e).1, rfl⟩
  have many {t} : ∀ {n i l j}, manyBelowWide t n i = some (l, j) → l.length = n := by
    intro n
    induction n with
    | zero => rintro i l j ⟨⟩; rfl
    | succ n ih =>
      intro i l j e
      obtain ⟨a, -, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨b, e', f⟩ := Option.map_eq_some_iff.1 e
      cases f
      exact congrArg (· + 1) (ih e')
  rcases p with ⟨n, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl
  · cases h; exact ⟨_, split_length .., rfl⟩
  · cases h; exact ⟨_, split_length .., rfl⟩
  · obtain ⟨a, e, f⟩ := Option.map_eq_some_iff.1 h
    cases f
    exact ⟨a.1, many e, by simp [ofWide, ← List.map_eq_flatMap]⟩
  · obtain ⟨a, e, f⟩ := Option.map_eq_some_iff.1 h
    cases f
    exact ⟨a.1, many e, rfl⟩
  · obtain ⟨a, e, f⟩ := Option.map_eq_some_iff.1 h
    cases f
    exact ⟨a.1, (Large.manyWide_far e).1, by simp [ofWide, ← List.map_eq_flatMap]⟩
  · obtain ⟨a, e, f⟩ := Option.map_eq_some_iff.1 h
    cases f
    exact ⟨a.1, (Large.manyWide_far e).1, rfl⟩
end Told
theorem fold_add (hm : Degree m) {f : ℕ → Vec} : ∀ {L : List ℕ} {z : Vec}, Told m ring c z → (∀ j ∈ L, Told m ring c (f j)) →
    Told m ring c (L.foldl (fun s j => s.add (f j)) z) ∧
      ∀ i, lanes ring (L.foldl (fun s j => s.add (f j)) z) i = lanes ring z i + (L.map fun j => lanes ring (f j) i).sum
  | [], z, hz, _ => by simpa using hz
  | j :: L, z, hz, h => by
    have hj := h j (by simp)
    obtain ⟨a, b⟩ := fold_add hm (L := L) (hz.add hm hj) fun l hl => h l (by simp [hl])
    exact ⟨a, fun i => by rw [List.foldl_cons, b, hz.lanes_add hm hj, List.map_cons, List.sum_cons, add_assoc]⟩
theorem moved_lanes {P : Plan} (hm : Degree m) {me p : ℕ} {a : ℕ → ℕ → Vec} : ∀ {O : List ℕ} {v : Vec}, Told m ring c v →
    (∀ l ∈ O, Sends (step P p) l → Told m ring c (a l p)) → Told m ring c (Pads.moved P me a O p v) ∧ ∀ i, lanes ring (Pads.moved P me a O p v) i =
      lanes ring v i + (O.map fun l => if Sends (step P p) l then (if me < l then lanes ring (a l p) i else -lanes ring (a l p) i) else 0).sum
  | [], v, hv, _ => by simpa [Pads.moved] using hv
  | l :: O, v, hv, h => by
    have tail : ∀ l' ∈ O, Sends (step P p) l' → Told m ring c (a l' p) := fun l' hl => h l' (by simp [hl])
    by_cases s : Sends (step P p) l
    · have hl := h l (by simp) s
      by_cases o : me < l
      · obtain ⟨b, d⟩ := moved_lanes hm (me := me) (hv.add hm hl) tail
        exact ⟨by simpa [Pads.moved, s, o, Vec.move] using b, fun i => by simpa [Pads.moved, s, o, Vec.move, hv.lanes_add hm hl, add_assoc] using d i⟩
      · obtain ⟨b, d⟩ := moved_lanes hm (me := me) (hv.add hm hl.neg) tail
        exact ⟨by simpa [Pads.moved, s, o, Vec.move, Vec.sub] using b,
          fun i => by simpa [Pads.moved, s, o, Vec.move, Vec.sub, hv.lanes_add hm hl.neg, hl.lanes_neg hm, add_assoc] using d i⟩
    · obtain ⟨b, d⟩ := moved_lanes hm (me := me) hv tail
      exact ⟨by simpa [Pads.moved, s] using b, fun i => by simpa [Pads.moved, s] using d i⟩

end Refine.SeedEngine.Batch.Proof.Wide
