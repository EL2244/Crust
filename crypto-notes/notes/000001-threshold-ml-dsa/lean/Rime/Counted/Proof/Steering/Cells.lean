import Rime.Counted.Proof.Library.IntBall
import Rime.Counted.Proof.Steering.Best
import Rime.Counted.Proof.Steering.CellsEq
import Rime.Counted.Proof.Steering.Pack
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
namespace Rime.Counted.Steering.In
open Classical Finset Cost.Val
open Rime
open Common (q Bytes Mat Vec Fq Out Pair Prog PK Sig scale modq high sampleInBall w1Encode modpm ringMul)
open Common.Negacyclic (divNat_pair modNat_pair pair_div_mod)
open Cost.Data (code)
open scoped Rime.Counted.Steering.In.Quick
variable {α β : Type} {E : Library} {v w : Val} {c c' : Code} {a b k m m' n N : ℕ}

def offsets : _root_.Cost.Rep (Vec 6 ℤ) := fun o w => ∃ f : Flat, table (sized 18) f w ∧ ∀ p, o p + 65536 = f p
def cellsAt : _root_.Cost.Rep Cells := fun C w => table (sized 6146) (fun j => w1Encode (C.w1 j)) w.fst ∧ table offsets C.o w.snd
def own [Data α] : _root_.Cost.Rep α := fun a w => w = code a
section
variable [Data α] [Data β] {x : α} {y : β}
theorem codeFst : Ev E (code (x, y)) x own .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
theorem codeSnd : Ev E (code (x, y)) y own .snd 1 := ⟨_, _, rfl, rfl, le_rfl⟩
theorem Ev.onCode {γ : Type} {e : γ} {r : _root_.Cost.Rep γ} (h : Ev E v x own c m) (g : Ev E (code x) e r c' n) :
    Ev E v e r (.comp c' c) (m + n + 1) := h.comp fun _ p => p ▸ g
end
theorem loadMat_made : Made 200 fun c => ∀ E (A : Mat), Ev E (code A) A mat c 594100 :=
  ⟨_, fun E A => by
    have one (y : Fq) : sized (wd q) y (code y) := ⟨rfl, Small.out y⟩
    have hA : Ev E (code A) A _ .id 1 := ⟨_, _, rfl, listed_code (listed_code (listed_code one)) A, le_rfl⟩
    exact Ev.le (hA.load fun _ => Ev.load inferInstance fun _ => Ev.load inferInstance fun _ => inferInstance) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem loadVec_made (n : ℕ) : Made (wd n + 60) fun c => ∀ (α : Type) [Data α] (r : _root_.Cost.Rep α) E (f : Fin n → α), (∀ i, r (f i) (code (f i))) →
    Ev E (code f) f (table r) c (n * (4 * n.size + 41) + wd n + 15) :=
  ⟨_, fun α _ r E f p => have : Fixed n := ⟨⟩
    ((ev_id (r := listed r) ⟨_, code_listed f, p⟩).load fun z => ev_id z.ok).le (by ring_nf; omega),
    Sized.out.trans (by norm_num [wd_eq, size_log]; omega)⟩
theorem Ev.tabulate {f : Fin n → β} {r : _root_.Cost.Rep β} [Fixed n] (h : ∀ i : Held (sized (wd n) : _root_.Cost.Rep (Fin n)), Ev E (pair v i.w) (f i.a) r c m) :
    Ev E v f (table r) (upToBy (.num n) (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst))))
      (n * (m + 2 * n.size + 11 + 2 * n.size + 17) + 1 + wd n + 9) := evTable (hn := ⟨evFixedUpto⟩) (s := fun _ => r)
theorem phase_made : Made 65 fun c => ∀ E (x : Fq) w, sized (wd q) x w → Ev E w (phaseN x) (upto 65536) c 1153 :=
  ⟨_, fun E x w p => have : Has _ x w := ⟨p⟩
    (Ev.upto (by unfold phaseN; infer_instance) (phaseN_le x)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : Fq} [h : Ev E v x (sized (wd q)) c m] : Ev E v (phaseN x) (upto 65536) (.comp phase_made.code c) (m + 1153 + 1) :=
  h.comp (phase_made.spec E x)
theorem bothOf {x : α} {y : β} {r r'} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') :
    Ev E v (x, y) (both r r') (.pair c c') (m + m' + 1) := inferInstance
theorem grids_made : Made 810 fun c => ∀ E (A : Mat) (W : Vec 6 Fq), Ev E (code (A, W)) (gridsOf A W) (both grid (both grid grid)) c 6676300 :=
  ⟨_, fun E A W => by
    have hA := Ev.onCode (codeFst (E := E) (y := W)) (loadMat_made.spec E A)
    have hW := Ev.onCode (codeSnd (E := E) (x := A)) ((loadVec_made _).spec Fq (sized (wd q)) E W fun i => ⟨rfl, Small.out _⟩)
    exact (Ev.once (x := (A, W)) (r := both mat (vec 6)) (f := fun z => gridsOf z.1 z.2) (bothOf hA hW)
      fun z => bothOf (Ev.tabulate fun i => Ev.tabulate fun k => by unfold gridOf; infer_instance)
        (bothOf (Ev.tabulate fun i => Ev.tabulate fun k => by unfold gridOf; infer_instance)
          (Ev.tabulate fun i => Ev.tabulate fun k => by unfold gridOf; infer_instance))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem values_made : Made 445 fun c => ∀ E (z : Held (both (both grid (both grid grid)) (both (upto 512) (upto 512)))),
    Ev E z.w (valuesOf z.a.1.1 z.a.1.2.1 z.a.1.2.2 z.a.2.1 z.a.2.2) (table (sized 17)) c 2376300 :=
  ⟨_, fun E z => Ev.le (by unfold valuesOf; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem nextKey_made : Made 115 fun c => ∀ E K b u w, many (sized 25) 1536 K u → sized 26 b w → Ev E (pair u w) (nextKey K b) (sized 25) c 264300 :=
  ⟨_, fun E K b u w p p' => have : Has _ K u := ⟨p⟩; have : Has _ b w := ⟨p'⟩
    Ev.le (Ev.foldl (sized 25) inferInstance inferInstance fun _ => inferInstance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {K b} [h : Ev E v K (many (sized 25) 1536) c m] [h' : Ev E v b (sized a) c' m'] [l : Le a 26] :
    Ev E v (nextKey K b) (sized 25) (.comp nextKey_made.code (.pair c c')) (m + m' + 1 + 264300 + 1) :=
  h.via h' fun u w p p' => nextKey_made.spec E K b u w p (sized_le l.out p')
abbrev three : _root_.Cost.Rep (Fin (6 * 256) × Fin (6 * 256) × Fin (6 * 256)) := both (sized 12) (both (sized 12) (sized 12))
instance [h : Ev E v (Fin.ofNat (6 * 256) (k % 2 ^ 11)) (sized a) c m] : Ev E v (placeOf k) (sized 12) c m :=
  h.tight (Small.out _ |>.trans (by decide +kernel))
theorem places_made : Made 680 fun c => ∀ E (z : Held (table (sized 17) : _root_.Cost.Rep Flat)), Ev E z.w (placesOf z.a) three c 1635500 :=
  ⟨_, fun E z => by
    have K : Ev E z.w (keyOf z.a) (table (sized 25)) _ _ := Ev.as (e := keyOf z.a) (r := table (sized _)) (by unfold keyOf; infer_instance)
      fun _ g p => ⟨(g p).1, (g p).1 ▸ Nat.succ_le_succ (Nat.size_le.2 (by have := p.isLt; unfold keyOf; omega))⟩
    have h1 := Ev.once (E := E) (v := z.w) (x := List.ofFn (keyOf z.a)) (r := many (sized 25) 1536) (f := fun L => (L, nextKey L 0))
      (r' := both (many (sized 25) 1536) (sized 25)) inferInstance fun _ => inferInstance
    have h2 := h1.once (f := fun y => (y.1, y.2, nextKey y.1 (y.2 + 1))) (r' := both (many (sized 25) 1536) (both (sized 25) (sized 25)))
      fun _ => inferInstance
    have h3 := h2.once (f := fun y => (placeOf y.2.1, placeOf y.2.2, placeOf (nextKey y.1 (y.2.2 + 1)))) (r' := three)
      fun _ => inferInstance
    unfold placesOf thirdKeys
    dsimp only at h3 ⊢
    exact h3.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem setIf_made : Made 30 fun c => ∀ E a (z : Held (both (table (sized a) : _root_.Cost.Rep Flat) (both (sized 2 : _root_.Cost.Rep Bool)
    (both (sized 12 : _root_.Cost.Rep (Fin (6 * 256))) (sized a : _root_.Cost.Rep ℕ))))), Ev E z.w (setIf z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2) (table (sized a)) c 55 :=
  ⟨_, fun E a z => Ev.mono (r := table (sized _)) (by unfold setIf; infer_instance) (fun _ g i => sized_le (by omega) (g i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance {f b p y} [h : Ev E v (f, b, p, y) (both (table (sized a)) (both (sized 2) (both (sized 12) (sized a)))) c m] :
    Ev E v (setIf f b p y) (table (sized a)) (.comp setIf_made.code c) (m + 55 + 1) :=
  h.comp fun w g => (setIf_made.spec E a ⟨(f, b, p, y), w, g⟩).le (by decide)
theorem mix_made : Made 280 fun c => ∀ E a (z : Held (both (both (table (sized a) : _root_.Cost.Rep Flat) (table (sized a) : _root_.Cost.Rep Flat))
    (both three (sized 5 : _root_.Cost.Rep (Fin 8))))), Ev E z.w (mix z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2) (table (sized a)) c 500 :=
  ⟨_, fun E a z => Ev.le (by unfold mix; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {f g p i} [h : Ev E v ((f, g), p, i) (both (both (table (sized a)) (table (sized a))) (both three (sized (wd 8)))) c m] :
    Ev E v (mix f g p i) (table (sized a)) (.comp mix_made.code c) (m + 500 + 1) :=
  h.comp fun w u => (mix_made.spec E a ⟨((f, g), p, i), w, wd8 ▸ u⟩).le (by decide)
namespace Quick
scoped instance {f : Fin (6 * 256) → ℕ} [h : Ev E v f (table (sized 5)) c m] :
    Ev E v (bitPack 4 f) (sized 6146) (.comp pack4_made.code c) (m + 1107300 + 1) := h.comp (pack4_made.spec E f)
end Quick
def formsOf (V : Flat) := ((highOf V, highAlt V), (lowOf V, lowAlt V), placesOf V)
abbrev forms : _root_.Cost.Rep ((Flat × Flat) × (Flat × Flat) × Fin (6 * 256) × Fin (6 * 256) × Fin (6 * 256)) :=
  both (both (table (sized 5)) (table (sized 5))) (both (both (table (sized 18)) (table (sized 18))) three)
theorem narrow {f : Fin n → ℕ} (h : Ev E v f (table (sized a)) c m) (e : ∀ i, f i < 2 ^ b) : Ev E v f (table (sized (b + 1))) c m :=
  h.as fun _ g i => ⟨(g i).1, (g i).1 ▸ Nat.succ_le_succ (Nat.size_le.2 (e i))⟩
theorem forms_made : Made 1115 fun c => ∀ E (z : Held (table (sized 17) : _root_.Cost.Rep Flat)), Ev E z.w (formsOf z.a) forms c 3084300 :=
  ⟨_, fun E z => by
    have lt (p) : z.a p < 2 ^ 16 := Nat.size_le.1 (Nat.le_of_succ_le_succ (sized_num.1 (z.ok p)).2)
    exact (bothOf (bothOf (narrow (b := 4) (by unfold highOf; infer_instance) fun p => by have := lt p; unfold highOf; omega)
      (narrow (b := 4) (by unfold highAlt; infer_instance) fun p => by unfold highAlt; omega))
      (bothOf (bothOf (narrow (b := 17) (by unfold lowOf; infer_instance) fun p => by unfold lowOf; omega)
      (narrow (b := 17) (by unfold lowAlt; infer_instance) fun p => by unfold lowAlt; split_ifs <;> omega)) (places_made.spec E z))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem from_made : Made 2070 fun c => ∀ E κ (z : Held (table (sized 17) : _root_.Cost.Rep Flat)), Ev E z.w (cellsFrom κ z.a) cellsAt c 11952000 :=
  ⟨_, fun E κ z => by
    have lt (p) : z.a p < 2 ^ 16 := Nat.size_le.1 (Nat.le_of_succ_le_succ (sized_num.1 (z.ok p)).2)
    have h := (forms_made.spec E z).once (r' := both (table (sized 6146)) (table (table (sized 18))))
      (f := fun y => (fun j => bitPack 4 (mix y.1.1 y.1.2 y.2.2 j), fun j => mix y.2.1.1 y.2.1.2 y.2.2 j))
      fun y => bothOf (Ev.tabulate fun _ => inferInstance) (Ev.tabulate fun _ => inferInstance)
    refine (h.as fun _ g => ⟨fun j => ?_, fun j => ⟨_, g.2 j, fun p => (from_eq κ lt j p).2⟩⟩).le (by decide +kernel)
    (rewrite [w1Encode_fun]; beta_reduce); beta_reduce; rw [funext fun p => (from_eq κ lt j p).1]; exact g.1 j, Sized.out.trans (by decide +kernel)⟩
theorem cells_fast (hid : ℕ) : Made 5500 fun c => hid < 2 ^ 15 → ∀ E (A : Mat) (W : Vec 6 Fq),
    Ev E (code (A, W)) (cells A hid W) cellsAt c 460610000 :=
  ⟨_, fun e E A W => by
    have r (v) : Ev E v (radius hid) (upto 43) (.num (radius hid % 64)) 7 := by
      have := radius_le e
      exact ⟨_, _, rfl, ⟨congrArg num (Nat.mod_eq_of_lt (by omega)), this⟩, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩
    have h1 := (grids_made.spec E A W).once (f := fun G => (G, bestOf' (radius hid) G))
      (r' := both (both grid (both grid grid)) (sized 14)) fun G => bothOf (ev_id G.ok)
        ((bothOf (r _) (ev_id G.ok)).once (f := bestOf) (best_made.spec E))
    have h2 := h1.once (f := fun y => (y.1, 512 - y.2.val / 2 ^ 9, 512 - y.2.val % 2 ^ 9))
      (r' := both (both grid (both grid grid)) (both (upto 512) (upto 512))) fun _ => bothOf inferInstance (bothOf Ev.want Ev.want)
    have h3 := h2.once (f := fun y => valuesOf y.1.1 y.1.2.1 y.1.2.2 y.2.1 y.2.2) (values_made.spec E)
    rw [cells_eq]
    exact (h3.once (from_made.spec E _)).le (by decide +kernel), by
      have : Sized (.num (radius hid % 64)) 7 := ⟨Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩
      exact Sized.out.trans (by decide +kernel)⟩
end Rime.Counted.Steering.In
