import Glaze.Game.Proof.Line.SpecPair
/-! # Code for vectors, signs and the rules of the stream -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.SpecCode
open Common hiding Vec
open Classical Cost Cost.Val
open Cost.Leak (near_sized held_lt below)
open Cost.Short (ev_both)
open Cost.Nilas (lib ex_bind')
open Data (code)
variable {E : Library} {v w : Val} {c c' : Cost.Code} {a b k m m' n : ℕ} {x y : ℤ}
variable {Q : Type} {R : Q → Type} {J : Port Q R}

theorem evAt {α : Type} {x : α} {r : Rep α} {u u' : Val} (h : Ev E (.pair v u') x r c m) (e : u = u') : Ev E (.pair v u) x r c m := e ▸ h
theorem exAt {α : Type} {p : Prog Q R α} {r : Rep α} {u u' : Val} (h : Ex E 0 J (.pair v u') p r c m) (e : u = u') : Ex E 0 J (.pair v u) p r c m := e ▸ h

/-! ## Vectors -/
abbrev entryOf (odd : ℕ) (g : ℤ × ℤ) : ℤ := ((if odd % 2 = 0 then g.1 else g.2) + 2 ^ 19) / 2 ^ 20
theorem entry_made : Cost.Made 7200 fun g => ∀ E (ω : Fin 129 → Spec.Words) (t i : Fin 257) w, pairs ω w →
    Ev E (.pair (.pair w (num t)) (num i)) (Spec.vector t ω i) (int 48) g 1010000 :=
  ⟨_, fun E ω t i w p => by
    have : Has _ ω w := ⟨p⟩; have : Has (sized 10) t (num t) := ⟨held_lt (k := 9) (by omega)⟩
    have : Has (sized 10) i (num i) := ⟨held_lt (k := 9) (by omega)⟩
    let j : Fin 129 := ⟨(i - t) / 2, by omega⟩
    have : Ev E (.pair (.pair w (num t)) (num i)) j _ _ _ := (inferInstance : Ev E _ ((i.val - t.val) / 2) (sized _) _ _).fin rfl
    have g := (inferInstance : Ev E (.pair (.pair w (num t)) (num i)) (ω j) _ _ _).comp (pair_made.spec E (ω j))
    have more (y : ℤ × ℤ) (z : Val) (q : both (sized 62) (sized 62) y z) :
        Ev E (.pair (.pair (.pair w (num t)) (num i)) z) (entryOf (i.val - t.val) y) (sized _) _ _ := have : Has _ y z := ⟨q⟩; inferInstance
    have e : Ev E (.pair (.pair w (num t)) (num i)) (entryOf (i.val - t.val) (Spec.pair (ω j))) (int 48) _ _ :=
      (g.keep fun z q => more _ z q).as fun _ q => held (k := 44) (by have := pair_le (ω j); unfold entryOf; split_ifs <;> omega) q
    exact (inferInstance : Ev E (.pair (.pair w (num t)) (num i)) (if t ≤ i then entryOf (i.val - t.val) (Spec.pair (ω j)) else 0) _ _ _).mono
      (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem vector_made : Cost.Made 7300 fun g => ∀ E (ω : Fin 129 → Spec.Words) (t : Fin 257) w, pairs ω w →
    Ev E (.pair w (num t)) (Spec.vector t ω) (table (int 48)) g 260000000 :=
  ⟨_, fun E ω t w p => (evTable (f := Spec.vector t ω) (s := fun _ => int 48) (hn := ⟨evFixedUpto⟩)
    (h := fun i => evAt (entry_made.spec E ω t i.a w p) i.ok.1)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem _root_.Glaze.Game.Line.vectorCode : VectorCode :=
  ⟨_, fun E ω t w p => (vector_made.spec E ω t w p).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem _root_.Glaze.Game.Line.signCode : SignCode :=
  ⟨_, fun E ω t w p => by
    have : Ev E (.pair w (num t)) (Spec.vector t ω t) _ _ _ := evAfter (c' := .pair .id .snd) (k := 3) (entry_made.spec E ω t t w p) rfl
    exact (inferInstance : Ev E (.pair w (num t)) (if 0 ≤ Spec.vector t ω t then (1 : ℤ) else -1) _ _ _).mono
      (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem kept_made : Cost.Made 8100 fun g => ∀ E (ω : Fin 129 → Spec.Words) (t : Fin 257) w, pairs ω w →
    Ev E (.pair w (num t)) ((257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, Spec.vector t ω i ^ 2) (sized 2) g 270000000 :=
  ⟨_, fun E ω t w p => by
    have : Has (sized 10) t (num t) := ⟨held_lt (k := 9) (by omega)⟩
    have more (V : Fin 257 → ℤ) (z : Val) (q : table (int 48) V z) :
        Ev E (.pair (.pair w (num t)) z) ((257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * ∑ i, V i ^ 2) (sized 2) _ _ := have : Has _ V z := ⟨q⟩; inferInstance
    exact ((vector_made.spec E ω t w p).keep fun z q => more _ z q).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem _root_.Glaze.Game.Line.keptTestCode : KeptCode :=
  ⟨_, fun E ω t w p => (kept_made.spec E ω t w p).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem _root_.Glaze.Game.Line.staysCode : StaysCode :=
  ⟨_, fun E ω w p => by
    have : Has _ ω w := ⟨p⟩
    have one (t : Cost.Held (sized (wd 257) : Rep (Fin 257))) := (inferInstance : Ev E (.pair w t.w) (∀ j, 2 ^ 28 ≤ (ω t.a j).1.val) _ _ _).andThen fun _ =>
      (inferInstance : Ev E (.pair w t.w) (ω t.a) _ _ _).via (ev_snd t.ok) fun u z q q' => evAt (kept_made.spec E (ω t.a) t.a u q) q'.1
    exact (evAll (hn := ⟨evFixedUpto⟩) (h := one)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

end Glaze.Game.Line.SpecCode
