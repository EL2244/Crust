import Rime.Counted.Proof.Samplers.Enc
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace Rime.Counted
open Classical Finset Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Pair q scale modq image)
open Cost.Data (code)
open Rime.Counted.Library.Programs (Le)
variable {E : Library} {v w : Val} {c c' c'' d : Code} {a b j k m m' m'' n W : ℕ}
set_option maxRecDepth 20000
theorem byteXor_made : Made 150 fun c => ∀ E (z : _root_.Cost.Held (both (sized (wd 256) : _root_.Cost.Rep (Fin 256)) (sized (wd 256) : _root_.Cost.Rep (Fin 256)))),
    Ev E z.w (Fin.ofNat 256 (z.a.1.val ^^^ z.a.2.val)) (sized 9) c 1600 :=
  ⟨_, fun E z => (((xor_made 8).spec E ⟨(z.a.1.val, z.a.2.val), z.w, ⟨z.ok.1.1, z.ok.1.1 ▸ fin_size (b := 8) le_rfl z.a.1⟩,
    z.ok.2.1, z.ok.2.1 ▸ fin_size (b := 8) le_rfl z.a.2⟩).as fun _ e => by
      have : z.a.1.val ^^^ z.a.2.val < 256 := Nat.xor_lt_two_pow (n := 8) z.a.1.2 z.a.2.2
      exact ⟨e.trans (congrArg num (Nat.mod_eq_of_lt this).symm), e ▸ Nat.succ_le_succ (Nat.size_le.2 this)⟩).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem unpack_made : Made 120 fun c => ∀ k E (y : Bytes) w, sized (8 * k + 2) y w →
    Ev E w y.reverse (many (sized (wd 256)) k) c (k * (16 * k + 3 * wd k + 80) + 16 * k + 4 * wd (8 * k + 2) + 60) :=
  ⟨_, fun k E y w p => by
    have : Has _ y w := ⟨p⟩
    have l : y.length ≤ k := by have := (sized_pack.1 p).2; omega
    have h := Ev.upToBy (E := E) (v := w) (n := y.length) (N := k) (x := ()) (e := ()) (r := fun _ s => s = pair w (num 0))
      (r' := fun _ s => many (sized (wd 256)) k y.reverse s.snd) (c' := .pair .id (.num 0)) (m' := 3)
      (c := .pair (ap .shr (.comp .fst .snd) (.num 8)) (.pair (ap .low (.comp .fst .snd) (.num 8)) (.comp .snd .snd))) (m := 16 * k + 50)
      (fun i s => s.fst = code (y.drop i) ∧ many (sized (wd 256)) i (y.take i).reverse s.snd) (Ev.upto inferInstance l)
      ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ e => e ▸ ⟨p.1, many_nil.2 rfl⟩) (fun i hi s ⟨g, g'⟩ => by
        have e := List.drop_eq_getElem_cons hi
        have X : Ev E (pair (pair w (num i)) s) (pack ([y[i]] ++ y.drop (i + 1))) (sized (8 * k + 2)) (.comp .fst .snd) 3 :=
          ⟨_, _, rfl, sized_pack.2 ⟨g.trans (by rw [e]; rfl), by simp; omega⟩, le_rfl⟩
        have A := X.shr (ev_num 8 5); have B := X.low (ev_num 8 5)
        have C : Ev E (pair (pair w (num i)) s) () (fun _ t => t = s.snd) (.comp .snd .snd) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
        refine ((A.two (B.two C)).as fun _ ⟨a, _, e₁, g₁, b, _, e₂, g₂, e₃⟩ => ?_).le (by omega)
        subst e₁ e₂ e₃
        refine ⟨g₁.1.trans (congrArg num (pack_div [y[i]] _)), ?_⟩
        rw [List.take_add_one, List.getElem?_eq_getElem hi, List.reverse_append]
        exact many.cons ⟨g₂.1.trans (congrArg num ((pack_mod [y[i]] _).trans (by simp [body]))), g₂.1 ▸ (congrArg (·.size + 1)
          ((pack_mod [y[i]] _).trans (by simp [body]))).trans_le (Small.out y[i])⟩ g')
      fun s g => by rw [List.take_length] at g; exact g.2.le (by simpa using l)
    exact (h.comp fun _ g => ev_snd' g).le (by simp only [wd_eq]; nlinarith), Sized.out.trans (by decide +kernel)⟩
theorem xorUpTo_made (k : ℕ) : Made (wd k + 950) fun c => ∀ a E (x y : Bytes) u w, sized a x u → sized (8 * k + 2) y w →
    Ev E (pair u w) (xorBytes x y) (sized (8 * k + 2)) c (k * (48 * k + 13 * wd k + 2100) + 40 * k + 8 * wd (8 * k + 2) + 20 * a + 5 * wd k + 400) :=
  ⟨_, fun a E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Fixed k := ⟨⟩
    have l : y.length ≤ k := by have := (sized_pack.1 p').2; omega
    have X := (inferInstance : Ev E (pair u w) (x.take k) (sized (8 * k + 2)) _ _).comp (unpack_made.spec k E _)
    have Y := (ev_snd (E := E) (v := u) p').comp (unpack_made.spec k E _)
    have X' := (inferInstance : Ev E (pair u w) (x.take k).reverse.reverse _ _ _); have Y' := (inferInstance : Ev E (pair u w) y.reverse.reverse _ _ _)
    have Z := Ev.zipWith (f := fun a b : Fin 256 => Fin.ofNat 256 (a.val ^^^ b.val)) X' Y' fun z => (ev_snd z.ok).comp fun t g =>
      byteXor_made.spec E ⟨z.a, t, g⟩
    rw [List.reverse_reverse, List.reverse_reverse, show List.zipWith _ (x.take k) y = xorBytes x y from
      List.ext_getElem (by simp [xorBytes]; omega) (by simp [xorBytes])] at Z
    refine (inferInstance : Ev E _ (xorBytes x y).reverse _ _ _).packed.le ?_
    have : a.size ≤ a := Nat.size_le.2 Nat.lt_two_pow_self
    simp only [wd_eq]; nlinarith, Sized.out.trans (by simp only [wd_eq, sz, show Nat.size 8 = 4 ∧ Nat.size 3 = 2 by decide +kernel]; omega)⟩
theorem xorBytes_made : Made 1000 fun c => ∀ a E (x y : Bytes) u w, sized a x u → sized 3842 y w →
    Ev E (pair u w) (xorBytes x y) (sized 3842) c (12200000 + 20 * a) :=
  ⟨_, fun a E x y u w p p' => ((xorUpTo_made 480).spec a E x y u w p p').le (by
    rw [show wd 480 = 10 by decide +kernel, show wd (8 * 480 + 2) = 13 by decide +kernel]; omega), Sized.out.trans (by decide +kernel)⟩
theorem keyXor_made : Made 1000 fun c => ∀ E (x y : Key), Ev E (code (x, y)) (Rime.xor x y) (sized 258) c 130000 :=
  ⟨_, fun E x y => (((xorUpTo_made 32).spec 258 E x.bytes y.bytes _ _ ⟨rfl, Small.out x⟩ ⟨rfl, Small.out y⟩).ofList
    (List.ext_getElem (by simp [xorBytes, B.bytes]) fun i _ _ => Fin.ext (by
      simp only [xorBytes, B.bytes, List.getElem_ofFn, List.getElem_zipWith, Rime.xor, Fin.val_ofNat]
      exact (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (Fin.isLt _) (Fin.isLt _))).symm))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem hide_made : Made 1300 fun c => ∀ k k' E (x y : List Key) u w, many exact k x u → many exact k' y w →
    Ev E (pair u w) (List.zipWith Rime.xor x y) (many (sized 258) k) c (k * (130100 + 2 * k) + 200) :=
  ⟨_, fun k k' E x y u w p p' => (Ev.zipWith (ev_fst p) (ev_snd p') fun z => Ev.onTwo (inferInstance : Ev E _ z.a.1 exact _ _)
    (inferInstance : Ev E _ z.a.2 exact _ _) (keyXor_made.spec E z.a.1 z.a.2)).le (by
      have : k.size ≤ k := Nat.size_le.2 Nat.lt_two_pow_self
      nlinarith), Sized.out.trans (by decide +kernel)⟩
theorem flat_made : Made 300 fun c => ∀ k E (l : List Key) w, many exact k l w →
    Ev E w (flat l) (sized (256 * k + 2)) c (k * (3000 * k + 1500) + 100) :=
  ⟨_, fun k E l w p => by
    have h : Ev E w (l.map B.bytes) (many (sized 258) k) .id 1 := ev_id (by
      clear E; induction l generalizing k w with
      | nil => exact many_nil.2 (many_nil.1 p)
      | cons x l ih => obtain ⟨a, b, rfl, g, g'⟩ := p.split; exact (many.cons ⟨g, g ▸ Small.out x⟩ (ih _ _ g')).le (by simpa using p.1))
    have len : (flat l).length = 32 * l.length := by simp [flat, B.bytes, List.length_flatMap, mul_comm]
    refine ((inferInstance : Ev E w (l.map B.bytes).flatten _ _ _).tight ?_).le ?_
    · have := p.1; exact (sized_pack (y := flat l) (a := 256 * k + 2)).2 ⟨rfl, by omega⟩ |>.2
    · have : k.size ≤ k := Nat.size_le.2 Nat.lt_two_pow_self
      have : (k * 258 + 2).size ≤ k * 258 + 2 := Nat.size_le.2 Nat.lt_two_pow_self
      simp only [wd_eq]; nlinarith, Sized.out.trans (by decide +kernel)⟩
theorem keys_eq (y : Bytes) (i : ℕ) (h : i < y.length / 32) : List.ofFn (fun j : Fin 32 => y.getD (32 * i + j) 0) = (y.drop (32 * i)).take 32 :=
  List.ext_getElem (by simp; omega) fun j a b => by
    simp only [List.length_ofFn] at a
    simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show 32 * i + j < y.length by omega), Option.getD_some]
theorem keys_made : Made 400 fun c => ∀ k E (y : Bytes) w, sized (256 * k + 257) y w →
    Ev E w (keys y) (many (sized 258) k) c (k * (8000 * k + 9000) + 3000 * k + 3000) :=
  ⟨_, fun k E y w p => by
    have : Has _ y w := ⟨p⟩
    have l : y.length / 32 ≤ k := by have := (sized_pack.1 p).2; omega
    have N : Ev E w (y.length / 2 ^ 5) (upto k) _ _ := Ev.upto (b := wd (256 * k + 257)) inferInstance l
    have L : Ev E w (List.range (y.length / 32)) (many (fun i u => upto k i u ∧ i < y.length / 32) k) _ _ :=
      (inferInstance : Ev E w (List.range (y.length / 2 ^ 5)) (many (upto k) k) _ _).as fun _ g =>
        many_and g fun _ => List.mem_range.1
    have R := L.revMap (f := fun i (j : Fin 32) => y.getD (32 * i + j) 0) fun z =>
      have : Ev E (pair w z.w) z.a (sized (wd k)) .snd 1 := ev_snd (upto_sized z.ok.1)
      (inferInstance : Ev E (pair w z.w) ((y.drop (32 * z.a)).take 32) (sized _) _ _).ofList (keys_eq y _ z.ok.2)
    have := (inferInstance : Ev E w ((List.range (y.length / 32)).map fun i (j : Fin 32) => y.getD (32 * i + j) 0).reverse.reverse _ _ _)
    rw [List.reverse_reverse] at this
    refine this.le ?_
    have : k.size ≤ k := Nat.size_le.2 Nat.lt_two_pow_self
    have : (256 * k + 257).size ≤ k + 9 := Nat.size_le.2 (by have := @Nat.lt_two_pow_self k; rw [pow_add]; omega)
    simp only [wd_eq, show Nat.size 32 = 6 ∧ Nat.size 5 = 3 by decide +kernel]; nlinarith, Sized.out.trans (by decide +kernel)⟩
end Rime.Counted
