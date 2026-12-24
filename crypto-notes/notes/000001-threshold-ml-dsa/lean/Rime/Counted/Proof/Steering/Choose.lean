import Rime.Counted.Proof.Steering.ChooseEq
import Rime.Counted.Proof.Steering.Sparse
open Cost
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

theorem Ev.twice {γ : Type} {x : α} {y : β} {r r'} {s : _root_.Cost.Rep γ} {d : Code} (f : α → β → γ) (h : Ev E v x r c m) (h' : Ev E v y r' c' m')
    (g : ∀ z : Held (both r r'), Ev E z.w (f z.a.1 z.a.2) s d n) : Ev E v (f x y) s (.comp d (.pair c c')) (m + m' + 1 + n + 1) :=
  (bothOf h h').once (f := fun z => f z.1 z.2) g
theorem Ev.left {x : α × β} {r r'} (h : Ev E v x (both r r') c m) : Ev E v x.1 r (.comp .fst c) (m + 1 + 1) := inferInstance
theorem Ev.right {x : α × β} {r r'} (h : Ev E v x (both r r') c m) : Ev E v x.2 r' (.comp .snd c) (m + 1 + 1) := inferInstance
theorem ev_fst' {r : _root_.Cost.Rep α} {x : α} {u : Val} (h : r x u) : Ev E (pair u w) x r .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
instance {x y : ℕ} {r r'} [h : Ev E v (x, y) (both r r') c m] [h' : ∀ z : Held (both r r'),
    Ev E (under v z.w) (z.a.1 - z.a.2 + (z.a.2 - z.a.1)) (sized a) c' m'] : Ev E v (gap x y) (sized a) (.comp c' c) (m + m' + 1) :=
  h.once (f := fun z : ℕ × ℕ => z.1 - z.2 + (z.2 - z.1)) h'
namespace Quick
scoped instance {k : Fin 256} [h : Ev E v (Fin.ofNat 256 ((256 - k.val) % 2 ^ 8)) (sized a) c m] : Ev E v (-k) (sized a) c m :=
  (show -k = Fin.ofNat 256 ((256 - k.val) % 2 ^ 8) from Fin.ext (by rw [Fin.val_neg', Fin.val_ofNat]; exact (Nat.mod_mod _ 256).symm)) ▸ h
end Quick
theorem termSum_use {X L k} {W : ℕ} (l : W < 2 ^ b) (h : Ev E v X (below 768 (sized (a + 1))) c m) {c'' m''}
    (h' : Ev E v k (sized 9) c' m') (h'' : Ev E v L (many (upto 512) W) c'' m'') : Ev E v (termSum X L k) (sized (a + b + 1))
      (.comp termSum_made.code (.pair c (.pair c' c''))) (m + (m' + m'' + 1) + 1 + (W * (2 * a + 2 * b + 90) + 20) + 1) :=
  (h.two (h'.two h'')).comp fun _ ⟨_, _, e, g, _, _, e', g', g''⟩ => e ▸ e' ▸ termSum_made.spec E a b W X L k _ _ _ l g g' g''
theorem overlap_made : Made 175 fun c => ∀ E (z : Held (both (below 768 (sized (2 + 1))) (many (upto 512) 49))),
    Ev E z.w (overlap z.a.1 z.a.2) (sized 30) c 702000 :=
  ⟨_, fun E z => by
    have t (i : Held (sized (wd 127) : _root_.Cost.Rep (Fin 127))) := termSum_use (E := E) (v := pair z.w i.w) (X := z.a.1) (L := z.a.2)
      (k := .ofNat _ ((i.a.val + 1) % 2 ^ 8)) (b := 6) (W := 49) (by norm_num) inferInstance inferInstance inferInstance
    exact Ev.mono (r := sized _) (evSumNat (h := fun i => have := t i; inferInstance)) (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem raised_made : Made 425 fun c => ∀ E (x : Challenge) w, (∀ k, |x k| ≤ 1) → table (sized 5) x w →
    Ev E w (ext 2 (raised x)) (below 768 (sized (2 + 1))) c 259400 :=
  ⟨_, fun E x w hx p => have : Has _ x w := ⟨p⟩
    ((Ev.tabulate (r := upto 2) fun k => Ev.upto (by unfold raised conj; infer_instance) (raised_spec hx _).1).once (f := ext 2)
      ((extAll_made 2).spec E _ (by decide +kernel))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem admits_made : Made 690 fun c => ∀ E (x : Challenge) u w, (∀ k, |x k| ≤ 1) → table (sized 5) x u → many (upto 512) 256 (starts x) w →
    Ev E (pair u w) (admissible x = true) (sized 2) c 974400 :=
  ⟨_, fun E x u w hx p p' => by
    have h1 (L : List ℕ) (g : many (upto 512) 256 L w) : Ev E (pair u w) (L.length = 49) (sized 2) _ _ :=
      have : Has _ L w := ⟨g⟩; inferInstance
    have h2 (l : (starts x).length = 49) := (Ev.twice overlap ((ev_fst' p).comp fun t => raised_made.spec E x t hx)
      (ev_snd (p'.le l.le)) (overlap_made.spec E)).once (f := (· ≤ 2048)) (r' := sized 2) fun _ => inferInstance
    have h := (h1 _ p').andThen h2
    exact (h.test (admissible_iff hx).symm).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem started_made : Made 350 fun c => ∀ E (x : Challenge), (∀ k, |x k| ≤ 1) →
    Ev E (code x) (x, starts x) (both (table (sized 5)) (many (upto 512) 256)) c 114400 :=
  ⟨_, fun E x hx => ((loadChal hx).comp fun w p => bothOf (ev_id p)
    (starts_made.spec E 256 x w p ((card_filter_le ..).trans (by simp)))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem pair_eta {x : α × β} {r r'} (h : Ev E v x (both r r') c m) :
    Ev E v x (fun x w => ∃ u u', w = pair u u' ∧ r x.1 u ∧ r' x.2 u') (.comp (.pair .fst .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, ⟨_, _, rfl, g.1, g.2⟩, le_rfl⟩
theorem admissible_fast : Made 1050 fun c => ∀ E (x : Challenge), (∀ k, |x k| ≤ 1) → Ev E (code x) (admissible x) (sized 2) c 1089000 :=
  ⟨_, fun E x hx => (((pair_eta (started_made.spec E x hx)).comp fun _ ⟨u, w, e, p, p'⟩ => e ▸ admits_made.spec E x u w hx p p').bool
    Iff.rfl).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

theorem sizeOf_made : Made 95 fun c => ∀ E y w, sized 19 y w → Ev E w (sizeOf' y) (sized 16) c 320 :=
  ⟨_, fun E y w p => have : Has _ y w := ⟨p⟩
    ((Ev.once (x := gap ((y + 20224) % 2 ^ 16) 32768) (f := fun g => min g 32767) (r := sized _) (r' := sized _) inferInstance
      fun _ => inferInstance).tight (Nat.succ_le_succ (Nat.size_le.2 (by omega)))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem cost_made : Made 125 fun c => ∀ E (z : Held (both (both (upto 4920) (upto 3025800)) (sized 16))),
    Ev E z.w (costOf z.a.1.1 z.a.1.2 z.a.2) (sized 23) c 376 :=
  ⟨_, fun E z => by
    have b (x : ℕ) : (z.a.1.1 - x) / 2 ^ 2 ≤ 1230 := by have := z.ok.1.1.2; omega
    have h1 := (inferInstance : Ev E z.w ((z.a.1.1 - (16384 - z.a.2)) / 2 ^ 2) (sized _) _ _).tight (b := 12)
      (Nat.succ_le_succ (Nat.size_le.2 ((b _).trans_lt (by norm_num))))
    have h2 := (inferInstance : Ev E z.w ((z.a.1.1 - (z.a.2 - 16384)) / 2 ^ 2) (sized _) _ _).tight (b := 12)
      (Nat.succ_le_succ (Nat.size_le.2 ((b _).trans_lt (by norm_num))))
    refine (Ev.tight (by unfold costOf; infer_instance) (Nat.succ_le_succ (Nat.size_le.2 ?_))).le (by decide +kernel)
    have := z.ok.1.2.2; have := Nat.pow_le_pow_left (b (16384 - z.a.2)) 2
    unfold costOf; split_ifs <;> omega, Sized.out.trans (by decide +kernel)⟩
instance {y} [h : Ev E v y (sized a) c m] [l : Le a 19] : Ev E v (sizeOf' y) (sized 16) (.comp sizeOf_made.code c) (m + 320 + 1) :=
  h.comp fun w p => sizeOf_made.spec E y w (sized_le l.out p)
instance {r t y} [h : Ev E v ((r, t), y) (both (both (upto 4920) (upto 3025800)) (sized 16)) c m] :
    Ev E v (costOf r t y) (sized 23) (.comp cost_made.code c) (m + 376 + 1) :=
  h.comp fun w p => cost_made.spec E ⟨((r, t), y), w, p⟩
abbrev bounds : _root_.Cost.Rep (ℕ × ℕ) := both (upto 4920) (upto 3025800)
instance {x i} [h : Ev E v x (sized a) c m] [h' : Ev E v i (sized b) c' m'] : Ev E v (lane 15 x i) (sized 16)
    (ap .low (ap .shr c (ap .mul (.num 15) c')) (.num 15)) (m + m' + 2 * a + 6 * b + 26) :=
  Ev.le (inferInstance : Ev E v (x / 2 ^ (lit 15 * i) % 2 ^ 15) _ _ _) (by norm_num [wd_eq, size_log]; omega)
theorem maskScore_made : Made 385 fun c => ∀ E (z : Held (both bounds (both (table (sized 18) : _root_.Cost.Rep Flat) (table (sized (85 + 6 + 1)) : _root_.Cost.Rep (Fin 256 → ℕ))))),
    Ev E z.w (maskScore z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2) (sized 37) c 1860000 :=
  ⟨_, fun E z => Ev.mono (r := sized _) (by unfold maskScore; infer_instance) (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
abbrev keyLanes : _root_.Cost.Rep (ℕ → ℕ) := below 768 (sized (85 + 1))
theorem scoreIf_made : Made 1600 fun c => ∀ E (z : Held (both bounds (both keyLanes (table (sized 18) : _root_.Cost.Rep Flat)))) (x : Challenge), (∀ k, |x k| ≤ 1) →
    Ev E (pair z.w (code x)) (scoreIf z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2 x) (maybe (sized 37)) c 6385200 :=
  ⟨_, fun E z x hx => by
    have h := (Ev.onCode (ev_snd (v := z.w) rfl) (started_made.spec E x hx)).keep (E := E) fun u g =>
      Ev.branch (p := admissible x = true) (e := scoreIf z.a.1.1 z.a.1.2 z.a.2.1 z.a.2.2 x) (r := maybe (sized 37))
        ((pair_eta (ev_snd g)).comp fun _ ⟨_, _, e, p, p'⟩ => e ▸ admits_made.spec E x _ _ hx p p') (fun _ => test_zero)
        (fun a => by
          have X : Ev E (pair (pair z.w (code x)) u) z.a _ (.comp .fst .fst) 3 := ⟨_, _, rfl, z.ok, le_rfl⟩
          have L : Ev E (pair (pair z.w (code x)) u) (starts x) (many (upto 512) 49) (.comp .snd .snd) 3 :=
            ⟨_, _, rfl, many.le (l := starts x) g.2 ((admissible_iff hx).1 a).1.le, le_rfl⟩
          have C := Ev.twice (fun (X : ℕ → ℕ) (L : List ℕ) => termSum X L) (Ev.left (Ev.right X)) L
            (columns_made.spec E 85 6 49 (by norm_num) :)
          have S := Ev.twice (fun (y : ℕ × ℕ) (z : Flat × (Fin 256 → ℕ)) => maskScore y.1 y.2 z.1 z.2) (Ev.left X)
            (bothOf (Ev.right (Ev.right X)) C) fun y => by exact maskScore_made.spec E y
          dsimp only at S
          rw [scoreIf, if_pos a]; exact S.tag 1 fun _ u => ⟨rfl, u⟩)
        fun a => by rw [scoreIf, if_neg a]; exact evNone
    exact h.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem wide_key : wd (stack 15 fun _ : Fin 6 => 512) = 86 := by decide +kernel
theorem keyLanes_made : Made 535 fun c => ∀ E (t : Vec 6 Fq), Ev E (code t) (lanes 15 512 (keyGrid t)) keyLanes c 2831000 :=
  ⟨_, fun E t => by
    have U := ((loadVec_made _).spec Fq (sized 24) E t fun i => fq_sized _).once
      (f := fun t => packed 15 (keyGrid t)) (r' := table (upto (stack 15 fun _ : Fin 6 => 512))) fun z => Ev.tabulate fun k =>
        have (i : Held (sized (wd 6) : _root_.Cost.Rep (Fin 6))) : Ev E (pair (pair z.w k.w) i.w) (keyGrid z.a i.a k.a) (sized 11) _ _ :=
          Ev.tight (by unfold keyGrid lowKey; infer_instance) (Nat.succ_le_succ (Nat.size_le.2 ((lowKey_spec _).1.trans_lt (by norm_num))))
        Ev.upto (by unfold packed; infer_instance) (packed_le (fun _ _ => (lowKey_spec _).1) _)
    rw [lanes_eq (G := keyGrid t) fun _ _ => (lowKey_spec _).1]
    refine (U.once (f := ext _) ((extAll_made _).spec E (85 + 1) wide_key.le)).le ?_
    rw [wide_key]; exact (by decide +kernel), Sized.out.trans (by rw [wide_key]; exact (by decide +kernel))⟩
theorem first_made : Made 485 fun c => ∀ E (z : Held (table (maybe (sized 37)))), Ev E z.w (firstOf z.a) (maybe (sized 5)) c 4200 :=
  ⟨_, fun E z => Ev.le (by rw [← wd8]; unfold firstOf; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem scores_made : Made 1685 fun c => ∀ E (z : Held (both (both bounds keyLanes) (both (table (table (sized 18)) : _root_.Cost.Rep (Fin 8 → Flat))
    (table own : _root_.Cost.Rep (Fin 8 → Challenge))))), (∀ m k, |z.a.2.2 m k| ≤ 1) →
    Ev E z.w (fun m => scoreIf z.a.1.1.1 z.a.1.1.2 z.a.1.2 (z.a.2.1 m) (z.a.2.2 m)) (table (maybe (sized 37))) c 51082500 :=
  ⟨_, fun E z hx => (Ev.tabulate fun i => ((inferInstance : Want E (pair z.w i.w) (z.a.1.1, z.a.1.2, z.a.2.1 i.a)
    (both bounds (both keyLanes (table (sized 18)))) _ _).out.two (inferInstance : Want E (pair z.w i.w) (z.a.2.2 i.a) own _ _).out).comp
      fun _ ⟨u, _, e, g, g'⟩ => e ▸ g' ▸ scoreIf_made.spec E ⟨_, u, g⟩ _ (hx _)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem choose_fast (hid : ℕ) : Made 2760 fun c => hid < 2 ^ 15 → ∀ E (t : Vec 6 Fq) (C : Cells) (x : Fin 8 → Challenge) w, (∀ m k, |x m k| ≤ 1) →
    both own (both cellsAt (table own)) (t, C, x) w → Ev E w (Rime.choose hid t C x) (maybe (sized 5)) c 53918000 :=
  ⟨_, fun e E t C x w hx p => by
    choose O hO hO' using p.2.1.2
    have r := reach_le e; have r' : 2 * (reach hid / 4) ^ 2 ≤ 3025800 := by
      have := Nat.pow_le_pow_left (show reach hid / 4 ≤ 1230 by omega) 2; omega
    have B : Ev E w (reach hid, 2 * (reach hid / 4) ^ 2) bounds (.pair (.num (reach hid % 2 ^ 13)) (.num (2 * (reach hid / 4) ^ 2 % 2 ^ 22))) 38 := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have : (reach hid).size ≤ 13 := Nat.size_le.2 (by omega)
      have : (2 * (reach hid / 4) ^ 2).size ≤ 22 := Nat.size_le.2 (by omega)
      exact ⟨_, _, rfl, ⟨⟨rfl, r⟩, rfl, r'⟩, by omega⟩
    have X := Ev.onCode (⟨_, _, rfl, p.1, le_rfl⟩ : Ev E w t own .fst 1) (keyLanes_made.spec E t)
    have hO₁ : Ev E w O (table (table (sized 18))) (.comp .snd (.comp .fst .snd)) 5 := ⟨_, _, rfl, hO, le_rfl⟩
    have hx₁ : Ev E w x (table own) (.comp .snd .snd) 3 := ⟨_, _, rfl, p.2.2, le_rfl⟩
    have S := (bothOf (bothOf B X) (bothOf hO₁ hx₁)).comp
      (e' := fun m => scoreIf (reach hid) (2 * (reach hid / 4) ^ 2) (lanes 15 512 (keyGrid t)) (O m) (x m))
      fun u g => scores_made.spec E ⟨_, u, g⟩ hx
    rw [choose_eq hid t C hx hO']
    exact (S.once (f := firstOf) (first_made.spec E)).le (by decide +kernel), by
      have (n b : ℕ) : Sized (.num (n % 2 ^ b)) (b + 1) := ⟨Nat.succ_le_succ (Nat.size_le.2 (Nat.mod_lt _ (by positivity)))⟩
      exact Sized.out.trans (by decide +kernel)⟩
end Rime.Counted.Steering.In
