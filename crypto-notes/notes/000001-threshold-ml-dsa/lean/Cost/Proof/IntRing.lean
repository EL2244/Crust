import Cost.Proof.IntSum
import Cost.Proof.Mat
import Cost.Proof.LogicParts
/-! # The maps of FIPS 204 in Common.MLDSA, as they stand

Each map has one code, found by instance search, and an instance that calls it. -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
namespace Cost
open Classical Common Val
open Data (code)
variable {E : Library} {v : Val} {c c' : Code} {a b k m m' n : ℕ}
theorem sz : Nat.size 0 = 0 ∧ Nat.size 1 = 1 ∧ Nat.size 2 = 2 ∧ Nat.size 16 = 5 ∧ Nat.size 256 = 9 ∧ Nat.size 512 = 10 ∧
    Nat.size 1024 = 11 ∧ Nat.size 1280 = 11 ∧ Nat.size 1536 = 11 ∧ Nat.size 8192 = 14 ∧ Nat.size 523776 = 19 ∧
    Nat.size 8380417 = 23 ∧ Nat.size 4190208 = 22 := by decide +kernel

/-! ## Rounding -/
theorem modpm_made : Made 450 (Binary modpm (fun a b => max a b + 2) fun a b => (a + b) * b + 45 * (a + b) + 600) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    exact ((Ev.once (x := (x % y, y)) (f := fun z => if z.1 ≤ z.2 / 2 then z.1 else z.1 - z.2) inferInstance
      fun _ => inferInstance).mono (fun _ t => ⟨t.1, t.2.trans (by beta_reduce; omega)⟩) (by simp only [wd_eq, sz]; omega)),
    Sized.out.trans (by decide +kernel)⟩
instance {x y : ℤ} [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] : Ev E v (modpm x y) (sized (max a b + 2))
    (.comp modpm_made.code (.pair c c')) (m + m' + 1 + ((a + b) * b + 45 * (a + b) + 600) + 1) := h.via h' (modpm_made.spec a b E x y)
theorem high_made : Made 800 fun c => ∀ E (t : Vec 6 Fq) w, vec 6 t w → Ev E w (high t) (table (sized (wd 1024))) c 8610000 :=
  ⟨_, fun E t w p => by
    have : Has _ t w := ⟨p⟩
    exact Ev.le (by (rewrite [high_fun]; beta_reduce); infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {t r} [h : Ev E v t r c m] [s : Sub r (vec 6)] :
    Ev E v (high t) (table (sized (wd 1024))) (.comp high_made.code c) (m + 8610000 + 1) :=
  h.comp fun w p => high_made.spec E t w (s.out _ _ p)
theorem decompose_made : Made 1200 fun c => ∀ E (r : Fq) w, sized (wd q) r w →
    Ev E w (decompose r) (both (sized 32) (sized 32)) c 7400 :=
  ⟨_, fun E r w p => by
    have : Has _ r w := ⟨p⟩
    rewrite [decompose_form]
    exact ((Ev.once (x := ((r.val : ℤ), modpm r.val 523776)) (f := fun z => if z.1 - z.2 = q - 1 then ((0 : ℤ), z.2 - 1)
      else ((z.1 - z.2) / 523776, z.2)) (r' := both (sized _) (sized _)) inferInstance fun _ => inferInstance).mono
      (fun _ t => ⟨⟨t.1.1, t.1.2.trans (by decide +kernel)⟩, t.2.1, t.2.2.trans (by decide +kernel)⟩) (by decide +kernel)),
    Sized.out.trans (by decide +kernel)⟩
instance {x : Fq} [h : Ev E v x (sized a) c m] :
    Ev E v (decompose x) (both (sized 32) (sized 32)) (.comp decompose_made.code c) (m + 7400 + 1) :=
  h.comp fun w p => decompose_made.spec E x w ⟨p.1, p.1 ▸ Small.out x⟩
theorem useHint_made : Made 1550 fun c => ∀ E (h : Bool) (r : Fq) u w, sized 2 h u → sized (wd q) r w →
    Ev E (pair u w) (useHint h r) (sized (wd 16)) c 8100 :=
  ⟨_, fun E h r u w p p' => by
    have : Has _ h u := ⟨p⟩; have : Has _ r w := ⟨p'⟩
    rewrite [useHint_form]
    exact ((Ev.once (x := (h, decompose r)) (f := fun z => (if z.1 then (if 0 < z.2.2 then z.2.1 + 1 else z.2.1 - 1)
      else z.2.1 : ZMod 16)) (r' := sized _) inferInstance fun _ => inferInstance).tight (Small.out _)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance {h : Bool} {x : Fq} [g : Ev E v h (sized a) c m] [g' : Ev E v x (sized b) c' m'] :
    Ev E v (useHint h x) (sized (wd 16)) (.comp useHint_made.code (.pair c c')) (m + m' + 1 + 8100 + 1) :=
  g.via g' fun u w p p' => useHint_made.spec E h x u w ⟨p.1, p.1 ▸ Small.out h⟩ ⟨p'.1, p'.1 ▸ Small.out x⟩
theorem centre_made : Made 100 fun c => ∀ E (r : Fq) w, sized (wd q) r w → Ev E w r.valMinAbs (sized 26) c 190 :=
  ⟨_, fun E r w p => by
    have : Has _ r w := ⟨p⟩
    have := size_int r.valMinAbs; have := Nat.size_le_size (ZMod.natAbs_valMinAbs_le r)
    exact (Ev.tight inferInstance (by simp only [q, Nat.reduceDiv, sz] at *; omega)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : Fq} [h : Ev E v x (sized a) c m] : Ev E v x.valMinAbs (sized 26) (.comp centre_made.code c) (m + 190 + 1) :=
  h.comp fun w p => centre_made.spec E x w ⟨p.1, p.1 ▸ Small.out x⟩

/-! ## Vectors of each length. The argument is computed once. -/
section
variable {S : Type} {α : Type}
instance {x : Vec n Fq} {r r'} [h : Ev E v x (table r) c m]
    [h' : ∀ z : Held (table r : Rep (Vec n Fq)), Ev E (under v z.w) (fun i => (z.a i).valMinAbs) (table r') c' m'] :
    Ev E v (centred x) (table r') (.comp c' c) (m + m' + 1) := h.once (f := centred) h'
instance {x : Vec n ℤ} {r r'} [h : Ev E v x (table r) c m]
    [h' : ∀ z : Held (table r : Rep (Vec n ℤ)), Ev E (under v z.w) (fun i => (z.a i : Fq)) (table r') c' m'] :
    Ev E v (modq x) (table r') (.comp c' c) (m + m' + 1) := h.once (f := modq) h'
theorem size_made (n : ℕ) : Made (wd n + 60) fun c => ∀ a E (x : Fin n → ℤ) w, table (sized a) x w →
    Ev E w (Common.size x) (sized (max 1 a)) c (n * (2 * a + 4 * wd n + 50) + 1 + wd n + 9) :=
  ⟨_, fun a E x w p => by
    have : Has _ x w := ⟨p⟩; have : Fixed n := ⟨⟩
    exact Ev.le (by unfold Common.size; infer_instance) 
      (by iterate 3 refine Nat.add_le_add_right ?_ _
          exact Nat.mul_le_mul_left n (by simp only [wd_eq]; omega)),
    Sized.out.trans (by simp only [wd_eq, sz]; omega)⟩
instance {x : Fin n → ℤ} [Fixed n] [h : Ev E v x (table (sized a)) c m] : Ev E v (Common.size x) (sized (max 1 a))
    (.comp (size_made n).code c) (m + (n * (2 * a + 4 * wd n + 50) + 1 + wd n + 9) + 1) := h.comp ((size_made n).spec a E x)
instance {z : ℤ} {r} [h : Ev E v z r c m] : Ev E v (z : ℤ).cast r c m := h
instance [CommRing S] {x : Fin 256 → ℤ} {y : Vec n S} {r₁ r₂ r'}
    [h : Ev E v (fun k => (x k : S), y) (both (table r₁) (table r₂)) c m]
    [h' : ∀ z : Held (both (table r₁ : Rep (Fin 256 → S)) (table r₂ : Rep (Vec n S))), Ev E (under v z.w) (fun i : Fin (n * 256) => ∑ e, (if e ≤ i.modNat then z.a.1 (i.modNat - e) else
      -z.a.1 (i.modNat - e)) * z.a.2 (finProdFinEquiv (i.divNat, e))) (table r') c' m'] :
    Ev E v (scale x y) (table r') (.comp c' c) (m + m' + 1) :=
  h.once (f := fun z (i : Fin (n * 256)) => ringMul z.1 z.2 i.divNat i.modNat) h'
instance [CommRing S] {g : ZMod 512} {y : Vec n S} {r} [h : Ev E v
    (scale (fun k => if g.val = k then 1 else if g.val = k + 256 then -1 else 0) y) (table r) c m] :
    Ev E v (rot g y) (table r) c m := h
end

/-! ## The shapes that the games use -/
theorem image_made : Made 1000 fun c => ∀ a b E (A : Mat) (s : Pair) u w, mat A u → both (table (sized a)) (table (sized b)) s w →
    Ev E (pair u w) (image A s) (vec 6) c (7780000000 + 30720 * a + 36864 * b) :=
  ⟨_, fun a b E A s u w p p' => by
    have : Has _ A u := ⟨p⟩; have : Has _ s w := ⟨p'⟩
    exact Ev.le (by unfold image; infer_instance) (by simp only [wd_eq, sz, Nat.reduceMul]; omega), Sized.out.trans (by decide +kernel)⟩
instance {A : Mat} {s : Pair} {r} [h : Ev E v A r c m] [h' : Ev E v s (both (table (sized a)) (table (sized b))) c' m'] [t : Sub r mat] :
    Ev E v (image A s) (vec 6) (.comp image_made.code (.pair c c')) (m + m' + 1 + (7780000000 + 30720 * a + 36864 * b) + 1) :=
  h.via h' fun u w p p' => image_made.spec a b E A s u w (t.out _ _ p) p'
theorem scaleInt5 : Made 520 fun c => ∀ a b E (x : Fin 256 → ℤ) (y : Vec 5 ℤ) u w, table (sized a) x u → table (sized b) y w →
    Ev E (pair u w) (scale x y) (table (sized (a + b + 13))) c (419000000 + 7864320 * a + 8192000 * b + 327680 * (a * b)) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    exact Ev.mono (r := table (sized _)) inferInstance (fun _ t i => ⟨(t i).1, (t i).2.trans (by simp only [wd_eq, sz]; omega)⟩) (by simp only [wd_eq, sz, Nat.reduceMul, max_eq_right (Nat.le_succ a), Nat.succ_eq_add_one, add_one_mul a]; omega), Sized.out.trans (by decide +kernel)⟩
theorem scaleInt6 : Made 520 fun c => ∀ a b E (x : Fin 256 → ℤ) (y : Vec 6 ℤ) u w, table (sized a) x u → table (sized b) y w →
    Ev E (pair u w) (scale x y) (table (sized (a + b + 13))) c (503000000 + 9437184 * a + 9830400 * b + 393216 * (a * b)) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    exact Ev.mono (r := table (sized _)) inferInstance (fun _ t i => ⟨(t i).1, (t i).2.trans (by simp only [wd_eq, sz]; omega)⟩) (by simp only [wd_eq, sz, Nat.reduceMul, max_eq_right (Nat.le_succ a), Nat.succ_eq_add_one, add_one_mul a]; omega), Sized.out.trans (by decide +kernel)⟩
theorem scaleMod5 : Made 600 fun c => ∀ a E (x : Fin 256 → ℤ) (y : Vec 5 Fq) u w, table (sized a) x u → vec 5 y w →
    Ev E (pair u w) (scale x y) (vec 5) c (1314000000 + 6144 * a) :=
  ⟨_, fun a E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    exact Ev.mono (r := table (sized _)) inferInstance (fun _ t i => t i) (by simp only [wd_eq, sz, Nat.reduceMul]; omega), Sized.out.trans (by decide +kernel)⟩
theorem scaleMod6 : Made 600 fun c => ∀ a E (x : Fin 256 → ℤ) (y : Vec 6 Fq) u w, table (sized a) x u → vec 6 y w →
    Ev E (pair u w) (scale x y) (vec 6) c (1577000000 + 6144 * a) :=
  ⟨_, fun a E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    exact Ev.mono (r := table (sized _)) inferInstance (fun _ t i => t i) (by simp only [wd_eq, sz, Nat.reduceMul]; omega), Sized.out.trans (by decide +kernel)⟩
instance {x} {y : Vec 5 ℤ} [h : Ev E v x (table (sized a)) c m] [h' : Ev E v y (table (sized b)) c' m'] :
    Ev E v (scale x y) (table (sized (a + b + 13))) (.comp scaleInt5.code (.pair c c')) (m + m' + 1 + (419000000 + 7864320 * a + 8192000 * b + 327680 * (a * b)) + 1) :=
  h.via h' (scaleInt5.spec a b E x y)
instance {x} {y : Vec 6 ℤ} [h : Ev E v x (table (sized a)) c m] [h' : Ev E v y (table (sized b)) c' m'] :
    Ev E v (scale x y) (table (sized (a + b + 13))) (.comp scaleInt6.code (.pair c c')) (m + m' + 1 + (503000000 + 9437184 * a + 9830400 * b + 393216 * (a * b)) + 1) :=
  h.via h' (scaleInt6.spec a b E x y)
instance {x} {y : Vec 5 Fq} {r} [h : Ev E v x (table (sized a)) c m] [h' : Ev E v y r c' m'] [s : Sub r (vec 5)] :
    Ev E v (scale x y) (vec 5) (.comp scaleMod5.code (.pair c c')) (m + m' + 1 + (1314000000 + 6144 * a) + 1) :=
  h.via h' fun u w p p' => scaleMod5.spec a E x y u w p (s.out _ _ p')
instance {x} {y : Vec 6 Fq} {r} [h : Ev E v x (table (sized a)) c m] [h' : Ev E v y r c' m'] [s : Sub r (vec 6)] :
    Ev E v (scale x y) (vec 6) (.comp scaleMod6.code (.pair c c')) (m + m' + 1 + (1577000000 + 6144 * a) + 1) :=
  h.via h' fun u w p p' => scaleMod6.spec a E x y u w p (s.out _ _ p')
end Cost
