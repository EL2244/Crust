import Refine.MoulinUnaided.Apart.Proof.Draws
import Refine.MoulinUnaided.Proof.HonestTools
import Refine.MoulinUnaided.Proof.Ring.Modulus
/-! # The streams of tosses, of the string and of the other uses -/
noncomputable section
namespace Refine.MoulinUnaided.Apart
open Classical Finset Common _root_.Moulin.Engine Refine.MoulinUnaided.Ring Refine.MoulinUnaided.Engine
open Refine.MoulinUnaided.Wire (Calls Stream Landed check purpose le ascii word)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open Refine.MoulinUnaided.Wire.Guards (ok_bind ok_check)
open Refine.MoulinUnaided.Wire.Streams (due_ok)

theorem place_le {G : Setup} (T n) (s : Column G) : (Engine.place T n s).1 < 2 ^ 16 := by cases s <;> simp [Engine.place]
theorem first_toss : First := fun G D => by
  refine ⟨fun x => let c := Engine.place D.T x.2.2.1 x.2.1; let p := 2 * c.2 + x.2.2.2
    ((⟨c.1, place_le ..⟩, x.1.castLE (by omega)), p / 8, ⟨p % 8, by omega⟩), ?_, fun f r s n => rfl⟩
  rintro ⟨r, s, n, e⟩ hx ⟨r', s', n', e'⟩ hy h
  simp only [Prod.mk.injEq, Fin.mk.injEq, Fin.castLE_inj] at h
  obtain ⟨⟨a, rfl⟩, b, c⟩ := h
  have d : (Engine.place D.T n s).2 = (Engine.place D.T n' s').2 := by omega
  obtain rfl : e = e' := Fin.ext (by omega)
  clear b c
  suffices s = s' ∧ n = n' by rw [this.1, this.2]
  simp only [Set.mem_ofPred_eq] at hx hy
  cases s <;> cases s' <;> simp only [Engine.place, Meets, reduceCtorEq, false_and, true_and, Column.ph.injEq, Column.e0.injEq, Column.e1.injEq, Column.rk.injEq,
    Column.e2.injEq, Column.e3.injEq, Fin.ext_iff] at a d hx hy ⊢ <;> omega
theorem later : Later := by
  refine ⟨⟨Sum.elim (fun x => (x.1.castLE (by omega), x.2.castLE (by omega))) fun l => (⟨12 + l, by omega⟩, 0), ?_, fun G H j s t f weigh r h => ?_⟩,
    fun l => (⟨l + 1, by omega⟩, 0), fun a b h => Fin.ext (by simpa using h), fun H t g => ?_⟩
  · rintro (⟨a, b⟩ | a) (⟨c, d⟩ | c) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at h ⊢ <;> omega
  · obtain ⟨_, -, h⟩ := ok_bind h
    cases h
    refine ⟨fun c i => ?_, fun _ => rfl⟩
    simp only [linkWeights, Engine.apart, Engine.joined, Sum.elim_inl, Fin.val_castLE, Fin.val_ofNat]
    congr 3; funext x
    refine propext (and_congr_right' (and_congr_right' (forall₂_congr fun g hg => ?_)))
    rw [Nat.mod_eq_of_lt (by have := end_le (modOf c); omega)]
  · simp only [Wire.dealWeights, Wire.uniform, List.range', List.mapM_cons, List.mapM_nil, List.ofFn_succ, List.ofFn_zero, Fin.forall_fin_succ,
      IsEmpty.forall_iff, and_true, Fin.val_zero, Fin.val_succ, Nat.reduceAdd]
    cases Wire.draw Moulin.P 5895 (t.stream H 1 0) <;> cases Wire.draw Moulin.P 5895 (t.stream H 2 0) <;> cases Wire.draw Moulin.P 5895 (t.stream H 3 0) <;>
      cases Wire.draw Moulin.P 5895 (t.stream H 4 0) <;> cases Wire.draw Moulin.P 5895 (t.stream H 5 0) <;> cases Wire.draw Moulin.P 5895 (t.stream H 6 0) <;>
      simp [Bind.bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
theorem opened {H : Calls} {sid j title c rnd n y} (h : Wire.uncommit H sid j title c rnd n = some y) : y.length = n ∧ Wire.commit H sid j title y rnd = c := by
  simp only [Wire.uncommit, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨a, b⟩, rfl⟩ := h
  have l : (Wire.veil H sid j title rnd n).2.length = (c.drop 64).length := by simp [Wire.veil, Wire.Run.first_length, a]
  have l' : (Wire.xor (Wire.veil H sid j title rnd n).2 (c.drop 64)).length = n := by simp [Wire.xor, l, a]
  exact ⟨l', by rw [Wire.commit, l', Wire.Run.xor_back l, b, List.take_append_drop]⟩
theorem in_turns : Turns := by
  refine ⟨fun H sid l i k l' i' ι t h => ?_, fun ε ω H E ch c p l => ⟨fun r h => ?_, fun w r pa => ⟨fun h => ?_, fun h => ?_⟩⟩,
    fun x => [x.1.sid, le 2 x.1.number, x.1.total, le 2 x.2.1, le 2 x.2.2], ?_, fun _ _ => rfl⟩
  · obtain ⟨_, a, h⟩ := ok_bind h
    cases h
    refine ⟨_, by rw [List.map_map, List.map_map]; rfl, fun f hf => ?_⟩
    have a := ok_check a
    rw [Option.mem_def.1 hf] at a ⊢
    refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun j hj => ?_)
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (a _ (List.mem_map_of_mem hj))
    simpa only [e, Function.comp, Option.getD_some] using opened e
  · obtain ⟨t, a, h⟩ := ok_bind h
    obtain ⟨e, -, h⟩ := ok_bind h
    obtain ⟨f, -, h⟩ := ok_bind h
    obtain ⟨x, b, h⟩ := ok_bind h
    obtain ⟨k, d, a⟩ := ok_bind a
    cases h
    exact ⟨t, e, f, x, ⟨k, due_ok d, a⟩, b, rfl⟩
  · simp only [Wire.Prep.finalCheck, if_true, pa] at h
    obtain ⟨t, a, h⟩ := ok_bind h
    obtain ⟨e, -, h⟩ := ok_bind h
    obtain ⟨f, -, h⟩ := ok_bind h
    obtain ⟨x, b, h⟩ := ok_bind h
    obtain ⟨k, d, a⟩ := ok_bind a
    cases h
    exact ⟨t, e, f, x, ⟨k, due_ok d, a⟩, b, rfl, rfl⟩
  · simp only [Wire.Prep.finalCheck, pa, not_true, if_false, if_true, Nat.reduceEqDiff] at h
    obtain ⟨t, a, h⟩ := ok_bind h
    obtain ⟨e, -, h⟩ := ok_bind h
    obtain ⟨f, -, h⟩ := ok_bind h
    obtain ⟨x, b, h⟩ := ok_bind h
    obtain ⟨k, d, a⟩ := ok_bind a
    cases h
    exact ⟨t, e, f, x, ⟨k, due_ok d, a⟩, b, rfl⟩
  · rintro ⟨⟨s, n, t⟩, i, r⟩ hx ⟨⟨s', n', t'⟩, i', r'⟩ hy h
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨rfl, a, rfl, b, c⟩ := h
    rw [show n = n' from le_same hx hy a, Fin.ext (le_same i.2 i'.2 b), Fin.ext (le_same r.2 r'.2 c)]
def Elt.title : Elt → Fin 7 | .ct _ => 0 | .ka => 1 | .ca => 2 | .cb => 3 | .cm => 4 | .ae .. => 5 | .w .. => 6
def Elt.seed : Elt → Option Bytes | .w s .. => s | _ => none
def Elt.nums : Elt → ℕ × ℕ | .ct k => (k, 0) | .ae i e => (i, e) | .w _ p g e => (32 * p + g, e) | _ => (0, 0)
def titles : Fin 7 → String := !["ct", "ka", "ca", "cb", "cm", "ae", "w"]
theorem titles_differ : ∀ a b, ascii (titles a) = ascii (titles b) → a = b := by decide +kernel
theorem filled_mod (m : Modulus) (n) (f : ℕ → Stream) : filledIn m n (fun p => f (p % 4)) = filledIn m n f := by
  funext i
  simp only [filledIn, Engine.joined]
  congr 1; funext x
  refine propext (and_congr_right' (and_congr_right' (forall₂_congr fun g hg => ?_)))
  rw [Nat.mod_eq_of_lt (by have := end_le m; omega)]
theorem strings : Strings := by
  refine ⟨fun x => [ascii (titles x.1.title)] ++ x.1.seed.toList ++ [le 2 x.1.nums.1, le 2 x.1.nums.2, le 2 x.2], ?_, fun G H seed => ?_⟩
  · rintro ⟨x, p⟩ ⟨y, p'⟩ h
    have lt (x : Elt) : x.nums.1 < 2 ^ 16 ∧ x.nums.2 < 2 ^ 16 := by cases x <;> simp only [Elt.nums] <;> omega
    obtain ⟨a, b⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true, List.singleton_append] at a b
    have t := titles_differ _ _ a.1; have s : x.seed = y.seed := by have := a.2; revert this; cases x.seed <;> cases y.seed <;> simp
    have b1 := le_same (lt x).1 (lt y).1 b.1; have b2 := le_same (lt x).2 (lt y).2 b.2.1
    obtain rfl : p = p' := Fin.ext (le_same (by omega) (by omega) b.2.2)
    congr 1
    cases x <;> cases y <;> simp only [Elt.title, Elt.seed, Elt.nums, Fin.reduceEq, Elt.ct.injEq, Elt.ae.injEq, Elt.w.injEq, Fin.ext_iff] at t s b1 b2 ⊢ <;> first | omega | exact ⟨s, by omega⟩
  · have e (m d title seed k k') : crsElem H m d title seed k k' = elem d (filledIn m (16384 / d) fun p =>
        H.g (purpose "crs") ([ascii title] ++ Option.toList seed ++ [le 2 k, le 2 k', le 2 (p % 4)])) 0 :=
      congrArg (elem d · 0) (filled_mod m _ fun g => H.g (purpose "crs") ([ascii title] ++ Option.toList seed ++ [le 2 k, le 2 k', le 2 g])).symm
    simp only [strOf, e, Fin.val_ofNat, Elt.title, Elt.seed, Elt.nums, titles, Matrix.cons_val, implies_true, true_and]
    intro j p hp g c
    simp only [hp, Nat.add_sub_cancel]
theorem first_split (f : Stream) (a n) : (f.first (a + n)).take a = f.first a ∧ (f.first (a + n)).drop a = (past f a).first n :=
  ⟨List.ext_getElem (by simp [Wire.Run.first_length]) fun _ _ _ => by simp [Wire.Stream.first],
    List.ext_getElem (by simp [Wire.Run.first_length]) fun _ _ _ => by simp [Wire.Stream.first, past]⟩
theorem others : Others := by
  refine ⟨by decide +kernel, ⟨fun x => [x.1, Wire.packMod (List.ofFn x.2.1), le 2 x.2.2], ?_, fun _ _ _ _ _ => rfl⟩, fun H sid j title x rnd => ?_, fun H K seed => ?_⟩
  · rintro ⟨s, d, l⟩ ⟨s', d', l'⟩ h
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨rfl, a, b⟩ := h
    have := congrArg (Wire.readMod Moulin.P) a
    have c (n) : 8 * ((n * Wire.bitsOf Moulin.P + 7) / 8) / Wire.bitsOf Moulin.P = n := by rw [Wire.bitsOf_P]; omega
    rw [Wire.read_pack c, Wire.read_pack c] at this
    rw [List.ofFn_injective this, Fin.ext (le_same (by omega) (by omega) b)]
  · simp only [Wire.commit, Wire.veil, first_split]
  · have := first_split (H.g (purpose "identity") [seed]) 64 64
    simp only [Wire.Identity.new, this.1, this.2]
end Refine.MoulinUnaided.Apart
