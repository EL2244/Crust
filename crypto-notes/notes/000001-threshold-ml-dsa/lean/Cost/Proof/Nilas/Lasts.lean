import Cost.Proof.Nilas.Keys
import Cost.Proof.Short.Last
/-! # The last steps of the solver of MSIS and of the forger -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
variable {L : ℕ} {E : Library} {v : Val}

theorem message_made : Made 250 fun c => ∀ E L (o : Output (stock L)) u, Ev E (pair (code o) u) (formatted o.ctx o.M) (sized (2 * (code o).size + 16)) c
    (48 * (code o).size + 1100) :=
  ⟨_, fun E L o u => by
    have := parts o
    exact (evAfter (v := pair (code o) u) (c' := .pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))
      (k := 21) (prefixed_made.spec E (code o).size o.ctx o.M (pair (code o.ctx) (code o.M)) ⟨⟨rfl, by change (code o.ctx).size ≤ _; omega⟩,
        ⟨rfl, by change (code o.M).size ≤ _; omega⟩⟩) rfl).le (by omega), Sized.out.trans (by decide +kernel)⟩

/-! ## MSIS -/
theorem find_product {α β : Type} (p : α × β → Bool) (l' : List β) : ∀ l : List α,
    (l.product l').find? p = (l.find? fun x => l'.any fun y => p (x, y)).bind fun x => (l'.find? fun y => p (x, y)).map (x, ·)
  | [] => rfl
  | x :: l => by
    rw [show (x :: l).product l' = l'.map (x, ·) ++ l.product l' from rfl, List.find?_append, List.find?_map, find_product p l' l, List.find?_cons]
    cases e : l'.any fun y => p (x, y)
    · rw [show l'.find? (p ∘ (x, ·)) = none by simpa using e]; rfl
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 (by simpa using e) : (l'.find? fun y => p (x, y)).isSome)
      simp only [Option.bind_some, Function.comp_def, hy]; rfl
abbrev Spot := Vec 6 (ZMod 16) × Sig
def spot (B : ℕ) : Rep Spot := fun x w => sized 11000 x.1 w.fst ∧ sized B x.2 w.snd.fst ∧ vec 5 x.2.z w.snd.snd
def twins (x : Spot × Spot) : Bool := x.1.1 = x.2.1 ∧ x.1.2 ≠ x.2.2
theorem twins_made : Made 60 fun c => ∀ E B x y u w, spot B x u → spot B y w → Ev E (pair u w) (twins (x, y)) (sized 2) c (22100 + 2 * B) :=
  ⟨_, fun E B x y u w p p' => by
    have : Ev E (pair u w) x.1 (sized 11000) (.comp .fst .fst) 3 := ⟨_, _, rfl, p.1, le_rfl⟩
    have : Ev E (pair u w) y.1 (sized 11000) (.comp .fst .snd) 3 := ⟨_, _, rfl, p'.1, le_rfl⟩
    have : Ev E (pair u w) x.2 (sized B) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, p.2.1, le_rfl⟩
    have : Ev E (pair u w) y.2 (sized B) (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, p'.2.1, le_rfl⟩
    exact ((inferInstance : Ev E (pair u w) (x.1 = y.1 ∧ ¬ x.2 = y.2) (sized 2) _ _).bool (by simp [twins])).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
def solution (A : Mat) (l : List Spot) : Vec 5 Fq × Vec 6 Fq :=
  ((l.product l).find? twins).elim 0 fun x => (x.1.2.z - x.2.2.z, -(A.app (x.1.2.z - x.2.2.z)))
theorem solution_made : Made 6000 fun c => ∀ E B k A l u w, k ≤ B → mat A u → many (spot B) k l w →
    Ev E (pair u w) (solution A l) (sized 71000) c ((k + 1) ^ 2 * (23000 + 4 * B) + 311100000) := by
  apply Exists.intro
  refine ⟨fun E B k A l u w hk p p' => ?_, ?_⟩
  · have s : k.size ≤ B := (Nat.size_le.2 k.lt_two_pow_self).trans hk
    have t (a : Val) (x : Held (spot B)) (y : Held (spot B)) : Ev E (pair (pair a x.w) y.w) (twins (x.a, y.a)) (sized 2) _ _ :=
      evAfter (c' := .pair (.comp .snd .fst) .snd) (k := 5) (twins_made.spec E B _ _ _ _ x.ok y.ok) rfl
    have l₁ : Ev E (pair u w) l (many (spot B) k) .snd 1 := ev_snd p'
    have l₂ (x : Val) : Ev E (pair (pair u w) x) l (many (spot B) k) (.comp .snd .fst) 3 := Short.ev_sf p'
    have f (x : Held (spot B)) : Ev E (pair (pair u w) x.w) (l.find? fun y => twins (x.a, y)) (maybe (spot B)) _ (k * (22200 + 3 * B) + 20) :=
      Ev.le inferInstance (Nat.add_le_add_right (k := 16) (show 3 + 1 + _ ≤ k * (22200 + 3 * B) + 4 from
        (Nat.add_comm ..).trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) _)))
    have a (x : Held (spot B)) : Ev E (pair (pair u w) x.w) (l.any fun y => twins (x.a, y)) (sized 2) _ (k * (22200 + 3 * B) + 30) :=
      ((inferInstance : Ev E (pair (pair u w) x.w) (l.find? fun y => twins (x.a, y)).isSome (sized 2) _ _).as fun _ e => by
        rwa [show (l.any fun y => twins (x.a, y)) = (l.find? fun y => twins (x.a, y)).isSome from Bool.eq_iff_iff.2 (by simp)]).le (by omega)
    have g : Ev E (pair u w) (l.find? fun x => l.any fun y => twins (x, y)) (maybe (spot B)) _ (k * (k * (22200 + 3 * B) + 100 + B) + 18) :=
      Ev.le inferInstance (Nat.add_le_add_right (k := 16) (show 1 + 1 + _ ≤ k * (k * (22200 + 3 * B) + 100 + B) + 2 from
        (Nat.add_comm ..).trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) _)))
    have z (y) : Ev E y (A, (0 : Vec 5 Fq), (none : Option (Vec 5 Fq))).2 (both (vec 5) (maybe (vec 5))) (.num 0) 1 :=
      ⟨_, _, rfl, ⟨fun i => by change sized _ _ ((num 0).get _); rw [get_zero]; exact ⟨rfl, Small.out (0 : Fq)⟩, rfl⟩, le_rfl⟩
    have h := Ev.caseOption (r' := both (vec 5) (maybe (vec 5))) (fun o : Option Spot => (o.bind fun x => (l.find? fun y => twins (x, y)).map (x, ·)).elim ((0 : Vec 5 Fq), none) fun x => (x.1.2.z, some x.2.2.z))
        g (z _) fun x => Ev.caseOption (fun o : Option Spot => (o.map (x.a, ·)).elim ((0 : Vec 5 Fq), none) fun x => (x.1.2.z, some x.2.2.z)) (f x) (z _) fun y =>
          (⟨pair x.w.snd.snd (pair (num 1) y.w.snd.snd), _, rfl, ⟨x.ok.2.2, rfl, y.ok.2.2⟩, le_rfl⟩ : Ev E (pair (pair (pair u w) x.w) y.w) (x.a.2.z, some y.a.2.z) _
            (.pair (.comp .snd (.comp .snd (.comp .snd .fst))) (.pair (.num 1) (.comp .snd (.comp .snd .snd)))) 16)
    refine (((Short.ev_both (Short.ev_fst p) h).comp fun y e => short_made.spec E A _ _ y e).as fun y e => ?_).le ?_
    · unfold solution
      rw [← find_product] at e
      cases e' : (l.product l).find? twins <;> rw [e'] at e
      · rwa [show Ladder.short A 0 none = 0 from Prod.ext (sub_self _) (by simp only [Ladder.short, Option.getD_none, sub_self]; funext i; simp [Mat.app, ringMul])] at e
      · exact e
    · have e : (k + 1) ^ 2 * (23000 + 4 * B) = k * (k * (22200 + 3 * B) + 100 + B) + k * (22200 + 3 * B) + (k * k * (800 + B) + k * (23700 + 4 * B) + 23000 + 4 * B) := by ring
      omega
  · exact Sized.out.trans (by decide +kernel)
def lastMsis (O : Oracles) (a : Rho × Mat) (o : Output (stock L)) : Prog O.Q O.R (Vec 5 Fq × Vec 6 Fq) :=
  solution a.2 <$> o.sigs.mapM fun s => (fun x => (x.2.1, s)) <$> recompute O.hash (o.c.pk a) (formatted o.ctx o.M) s
/-- The steps of the last step for each pair of signatures, on an output of B bits. -/
def perPair (O : Oracles) (B : ℕ) : ℕ := 770000000 + 3 * O.fix + 16300 * O.slope + 120 * B + 4 * (O.slope * B)
theorem lastMsis_made : Made 25000 fun c => ∀ (O : Oracles) L a (o : Output (stock L)) u, world a u →
    Ex O.library 0 O.port (pair (code o) u) (lastMsis O a o) (sized 71000) c ((o.sigs.length + 1) ^ 2 * perPair O (code o).size) := by
  apply Exists.intro
  refine ⟨fun O L a o u h => ?_, ?_⟩
  · let B := 2 * (code o).size + 16; let k := o.sigs.length
    have := parts o
    have len : k < (code o.sigs).size := (many_of_code o.sigs le_rfl).2
    have s : k.size ≤ (code o).size := (Nat.size_le.2 k.lt_two_pow_self).trans (by omega)
    have sg : Ev O.library (pair (code o) u) o.sigs (many (sized B) k) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) 11 :=
      ⟨_, _, rfl, many_code fun x hx => ⟨rfl, (part_le hx).trans (by omega)⟩, le_rfl⟩
    have args := Short.ev_both (Short.ev_both (key_made.spec O.library L a o u h) (message_made.spec O.library L o u))
      (Short.ev_both sg (⟨_, _, rfl, h.2, le_rfl⟩ : Ev O.library (pair (code o) u) a.2 mat (.comp .snd .snd) 3))
    refine (Ex.from args fun w p => by
      have one (z : Held (sized B : Rep Sig)) : Ex O.library 0 O.port (pair w z.w) ((fun x => (x.2.1, z.a)) <$> recompute O.hash (o.c.pk a) (formatted o.ctx o.M) z.a)
          (spot B) _ _ :=
        have h2 : Ev O.library (pair w z.w) z.a.ct (sized B) (.comp .fst .snd) 3 :=
          ⟨_, _, rfl, by obtain ⟨e, u⟩ := z.ok; rw [e] at u ⊢; exact ⟨rfl, (le_pair u).1⟩, le_rfl⟩
        have h3 := evAfter (v := pair w z.w) (c' := .comp .fst (.comp .snd .snd)) (k := 5) (loadFive.spec O.library z.a.z) (by rw [z.ok.1]; rfl)
        have h4 := evAfter (v := pair w z.w) (c' := .comp .snd (.comp .snd .snd)) (k := 5) (loadHint.spec O.library z.a.h) (by rw [z.ok.1]; rfl)
        have k₁ : Ev O.library (pair w z.w) (o.c.pk a) pkey (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, p.1.1, le_rfl⟩
        have k₂ : Ev O.library (pair w z.w) (formatted o.ctx o.M) (sized B) (.comp .snd (.comp .fst .fst)) 5 := ⟨_, _, rfl, p.1.2, le_rfl⟩
        have sig : Ev O.library (pair w z.w) z.a (sigOf B) _ _ := (Short.ev_both h2 (Short.ev_both h3 h4)).as fun _ => id
        Ex.mapBy (Ex.from (Short.ev_both k₁ (Short.ev_both k₂ sig)) (recompute_made.spec O B _ _ _)) fun r =>
          (((⟨_, _, rfl, r.ok.2.1, le_rfl⟩ : Ev O.library (pair (pair w z.w) r.w) r.a.2.1 w1vec (.comp .fst (.comp .snd .snd)) 5).store (N := 6 * 256)).two
            ((Short.ev_sf z.ok).two (Short.ev_up h3))).as fun _ ⟨_, _, e, x, _, _, e', y, y'⟩ => by
            subst e e' x; exact ⟨⟨rfl, (Small.out r.a.2.1).trans (by norm_num [wd_eq, size_log])⟩, y, y'⟩
      have l : Ev O.library w o.sigs (many (sized B) k) (.comp .fst .snd) 3 := ⟨_, _, rfl, p.2.1, le_rfl⟩
      exact Ex.mapBy (f := solution a.2) (inferInstance : Ex O.library 0 O.port w (o.sigs.mapM _) (many (spot B) k) _ _) fun y =>
        evAfter (c' := .pair (.comp .snd (.comp .snd .fst)) .snd) (k := 7) (solution_made.spec O.library B k a.2 y.a w.snd.snd y.w (by omega) p.2.2 y.ok) rfl).mono
      (fun _ _ => id) ?_
    have w : wd (6 * 256) = 12 := by norm_num [wd_eq, size_log]
    have w' : (6 * 256).size = 11 := by norm_num [size_log]
    have e : O.slope * B = 2 * (O.slope * (code o).size) + 16 * O.slope := by simp only [B]; ring
    rw [w, w', e]
    change _ ≤ (k + 1) ^ 2 * _
    let X := 445000000 + 3 * O.fix + 16300 * O.slope + 30 * (code o).size + 4 * (O.slope * (code o).size)
    have a₁ := Nat.mul_le_mul_left k (show 5 + (5 + (3 + (160000 + 5 + 1 + (160000 + 5 + 1) + 1) + 1) + 1) + 1 + (438000000 + 3 * O.fix + 16200 * O.slope + 12 * B +
      2 * (2 * (O.slope * (code o).size) + 16 * O.slope)) + 1 + (5 + 12 + 1 + (6 * 256 * (5 * 11 + 30 + 2 * 11 + 17) + 1 + 1 + 9) + 1 + (3 + (160000 + 5 + 1 + 2) + 1) + 1) +
      3 + 10 + k.size + 23 ≤ X - (28 + (code o).size) by simp only [X, B]; omega)
    have a₂ := Nat.mul_le_mul_left k (show 5 + k.size + 23 ≤ 28 + (code o).size by omega)
    have a₃ : k * (X - (28 + (code o).size)) + k * (28 + (code o).size) = k * X := by rw [← Nat.mul_add, Nat.sub_add_cancel (by simp only [X]; omega)]
    have one : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ k.succ_pos
    have a₄ := Nat.mul_le_mul_right X (show k ≤ (k + 1) ^ 2 by nlinarith)
    have a₅ := Nat.mul_le_mul_right (313000000 + 48 * (code o).size) one
    have a₆ := Nat.mul_le_mul_left ((k + 1) ^ 2) (show X + (23000 + 4 * B) + (313000000 + 48 * (code o).size) ≤ perPair O (code o).size by simp only [X, B, perPair]; omega)
    rw [Nat.mul_add, Nat.mul_add ((k + 1) ^ 2) X] at a₆
    omega
  · exact Sized.out.trans (by decide +kernel)

/-! ## The forged vouch -/
theorem small_made : Made 200 fun c => ∀ E B (S : List ℕ), (code S).size ≤ B → Ev E (code S) (S.map (Fin.ofNat 256) : Bytes) (sized (8 * B + 2)) c (60 * (B + 1) ^ 2 + 4000 * B) := by
  apply Exists.intro
  refine ⟨fun E B S h => ?_, ?_⟩
  · have a : Ev E (code S) S (many (sized B) B) .id 1 := ev_id (many_of_code S h).1
    have b : Ev E (code S) S.reverse (many (sized B) B) _ _ := inferInstance
    have s : B.size ≤ B := Nat.size_le.2 B.lt_two_pow_self
    refine (b.walk (e := (S.map (Fin.ofNat 256) : Bytes)) (s₁ := sized (8 * B + 2)) (m'' := 44 * B + 200) (fun d s => s = code (d.reverse.map (Fin.ofNat 256) : Bytes))
      (inferInstance : Ev E _ ([] : Bytes) (sized 2) _ _) (fun _ e => e.1) (fun d y t e u s g g' => by
        have l : d.length < B := done_lt e b.long
        have x : Ev E (pair (pair (code S) s) u) (d.reverse.map (Fin.ofNat 256) : Bytes) (sized (8 * B + 2)) _ _ :=
          Ev.soFar (sized_pack.2 ⟨g', by simp; omega⟩)
        have z : Ev E (pair (pair (code S) s) u) y (sized B) _ _ := ev_snd g
        exact ((inferInstance : Ev E _ (Fin.ofNat 256 y :: (d.reverse.map (Fin.ofNat 256) : Bytes)) (sized _) _ _).as fun _ q => by
          rw [List.reverse_append]; exact q.1).le (by norm_num [wd_eq, size_log]; omega)) fun _ e => by
        rw [List.reverse_reverse] at e; exact sized_pack.2 ⟨e, by have := a.long; simp; omega⟩).le (by nlinarith)
  · exact Sized.out.trans (by decide +kernel)
/-- The places of the list that hold the key. -/
theorem spots_made : Made 100 fun c => ∀ E B (C : Committee Instance) pk, (code C.keys).size ≤ B →
    Ev E (pair (code pk) (code C.keys)) (fun j => C.key j = some pk) (table (sized 2)) c (B * (2 ^ 19 + 100 + 6 * B) + 30) := by
  apply Exists.intro
  refine ⟨fun E B C pk h => ?_, ?_⟩
  · have a : Ev E (pair (code pk) (code C.keys)) C.keys (many (sized (2 ^ 18)) B) .snd 1 :=
      ev_snd ((many_code fun x _ => ⟨rfl, size_instance x⟩).le ((many_of_code _ h).2.le.trans h))
    have s : B.size ≤ B := Nat.size_le.2 B.lt_two_pow_self
    refine (((a.walk (e := ()) (x := ()) (s₀ := fun _ s => s = pair (num 1) (num 0)) (s₁ := fun _ s => table (sized 2) (fun j => C.key j = some pk) s.snd) (m'' := 2 ^ 19 + 70 + 4 * B)
      (c'' := .pair (ap .add (.comp .fst (.comp .snd .fst)) (.num 1)) (ap .put (.comp .snd (.comp .snd .fst))
        (.pair (.comp .fst (.comp .snd .fst)) (ap .eq .snd (.comp .fst (.comp .fst .fst))))))
      (fun d s => s.fst = num (d.length + 1) ∧ ∀ j : ℕ, s.snd.get (num j).path = code (j ≠ 0 ∧ d[j - 1]? = some pk))
      (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E _ () _ (.pair (.num 1) (.num 0)) 4) (by rintro _ rfl; exact ⟨rfl, fun j => by simp [Val.snd, get_zero, code]⟩)
      (fun d y t e u s g g' => by
        have l : d.length < B := done_lt e a.long
        have l' : (d.length + 1).size ≤ B := (Nat.size_le_size l).trans (Nat.size_le.2 B.lt_two_pow_self)
        obtain ⟨rfl, g⟩ := g
        obtain _ | ⟨s₁, s₂⟩ := s; · exact absurd g'.1 (by simp [Val.fst])
        obtain rfl : s₁ = num (d.length + 1) := g'.1
        refine ⟨_, _, rfl, ⟨by simp [Val.fst, Val.snd, Val.nat], fun j => ?_⟩, ?_⟩
        · change (s₂.put (num (d.length + 1)).path (num (if code y = code pk then 1 else 0))).get _ = _
          rw [get_put]
          split_ifs with e₁ e₂
          · rw [num.inj e₁, code_inj e₂]; simp [code]
          · rw [num.inj e₁]; simp [code, show ¬ y = pk from fun x => e₂ (x ▸ rfl)]
          · refine (g'.2 j).trans (congrArg code (propext (and_congr_right fun j0 => ?_)))
            have : j ≠ d.length + 1 := fun x => e₁ (x ▸ rfl)
            rcases lt_or_ge (j - 1) d.length with o | o
            · rw [List.getElem?_append_left o]
            · rw [List.getElem?_eq_none o, List.getElem?_eq_none (by simp; omega)]
        · have := size_instance pk
          simp only [Val.fst, Val.snd, Val.nat, Val.size, Nat.size_one]; omega)
      fun s e j => by
        rw [show s.snd.get (code j).path = _ from e.2 j, show (j ≠ 0 ∧ C.keys[j - 1]? = some pk) = (C.key j = some pk) by
          unfold Committee.key; split_ifs with x <;> simp [x]]
        exact ⟨rfl, Small.out _⟩).comp fun w x => (⟨_, _, rfl, x, le_rfl⟩ : Ev E w (fun j => C.key j = some pk) (table (sized 2)) .snd 1))).le ?_
    have := Nat.mul_le_mul_left B (show 2 ^ 19 + 70 + 4 * B + B.size + 23 ≤ 2 ^ 19 + 100 + 6 * B by omega); omega
  · exact Sized.out.trans (by decide +kernel)
theorem ev_join {x y : Bytes} {a b m m' c c'} (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m') : Ev E v (x ++ y) (sized (a + b))
    (.comp (ap .add (ap .low .fst (span .fst)) (ap .shl .snd (span .fst))) (.pair c c')) (m + m' + 10 * a + 2 * b + 40) :=
  Ev.le inferInstance (by have := wd_le a; omega)
theorem vouchAt_made : Made 400 fun c => ∀ E B (S : List ℕ) (V : List Sig) (f : ℕ → Prop) w, both (both (many (sized B) B) (many (sized B) B)) (table (sized 2)) ((S, V), f) w →
    Ev E w ((S.zip V).find? fun x => f x.1) (maybe (both (sized B) (sized B))) c (B * (16 * B + 300) + 100) :=
  ⟨_, fun E B S V f w p => by
    have s : B.size ≤ B := Nat.size_le.2 B.lt_two_pow_self
    refine ((ev_id p).once (f := fun y : (List ℕ × List Sig) × (ℕ → Prop) => (y.1.1.zip y.1.2).find? fun x => y.2 x.1) fun _ => inferInstance).le ?_
    have := Nat.mul_le_mul_left B s
    norm_num; nlinarith, Sized.out.trans (by decide +kernel)⟩
theorem blank_made : Made 300 fun c => ∀ E L v, Ev E v (default : (stock L).Sig) (sized 50000) c 400000 :=
  ⟨_, fun E L v => (evAfter (c' := .num 0) (k := 1) (u := num 0)
      (((ev_num 1 2).two ((⟨_, _, rfl, fun i => by rw [get_zero]; exact ⟨rfl, Small.out (0 : Fq)⟩, le_rfl⟩ : Ev E (num 0) (0 : Vec 5 Fq) (vec 5) .id 1).store (N := 5 * 256) |>.two
        ((⟨_, _, rfl, fun i => by rw [get_zero]; exact ⟨rfl, by decide⟩, le_rfl⟩ : Ev E (num 0) (fun _ => false : Vec 6 Bool) (table (sized 2)) .id 1).store (N := 6 * 256)))).as
        (r' := sized 50000) fun _ ⟨_, _, e, x, u, u', e', y, y'⟩ => ⟨by subst e e' y y'; rw [x.1]; rfl, by
          have a₁ : u.size ≤ 32001 := y ▸ (Small.out (0 : Vec 5 Fq)).trans (by decide +kernel)
          have a₂ : u'.size ≤ 5000 := y' ▸ (Small.out (fun _ => false : Vec 6 Bool)).trans (by decide +kernel)
          have := x.2; subst e e'; simp only [Val.size]; omega⟩) rfl).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def forged (a : Rho × Mat) (pk : Instance) (o : Output (stock L)) (h : Dig) : Bytes × Sig :=
  (formatted vouchContext (Vouch.bytes ⟨h, o.c.S, o.c.pk a, o.c.terms⟩),
    ((o.c.S.zip o.c.vouches).find? fun x => o.L.key x.1 = some pk).elim (default : (stock L).Sig) (·.2))
/-- On ((the output, (the world, the challenge key)), the list's hash). -/
theorem forged_made : Made 7000 fun c => ∀ E L a pk (o : Output (stock L)) h u, world a u → Ev E (pair (pair (code o) (pair u (code pk))) (code h)) (forged a pk o h)
    (sized (90000 + 19 * (code o).size)) c (100 * ((code o).size + 1) ^ 2 + 540000 * (code o).size + 12000000) := by
  apply Exists.intro
  refine ⟨fun E L a pk o h u hu => ?_, ?_⟩
  · let v := pair (pair (code o) (pair u (code pk))) (code h); let B := (code o).size
    have := parts o
    have s : B.size ≤ B := Nat.size_le.2 B.lt_two_pow_self
    have t₀ : (code o.c.terms).size = (code o.c.terms.notBefore).size + ((code o.c.terms.notAfter).size + (code o.c.terms.free).size + 1) + 1 := rfl
    have out : Ev E v o asCode (.comp .fst .fst) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
    have cert (c' : Code) (w : Val) (k : ℕ) {α : Type} {x : α} {r : Rep α} {c m} (e : run E c' (code o).snd.fst = pure (w, k)) (f : Ev E w x r c m) :=
      evAfter (v := v) (c' := .comp .fst (.comp .snd (.comp .fst .fst))) (k := 7) (evAfter f e) rfl
    have b₁ : Ev E v (List.ofFn h) (sized 514) .snd 1 := ⟨_, _, rfl, ⟨rfl, dig_size h⟩, le_rfl⟩
    have S := cert .fst _ 1 rfl (ev_id (r := many (sized B) B) (many_of_code o.c.S (by omega)).1)
    have b₂ := Mldsa.wide 1 ((inferInstance : Ev E v o.c.S.length (upto B) _ _).as fun _ => upto_sized)
    have b₃ := cert .fst _ 1 rfl (small_made.spec E B o.c.S (by omega))
    have k := evAfter (v := v) (c' := .pair (.comp .fst .fst) (.comp .fst (.comp .snd .fst))) (k := 9) (key_made.spec E L a o u hu) rfl
    have b₄ := k.comp (pkEncode_made.spec E _)
    have τ (c' : Code) (w : Val) (k : ℕ) {α : Type} {x : α} {r : Rep α} (e : run E c' (code o.c.terms) = pure (w, k)) (f : r x w) :=
      cert (.comp .fst (.comp .snd (.comp .snd (.comp .snd .snd)))) _ 9 rfl (⟨_, _, e, f, le_rfl⟩ : Ev E (code o.c.terms) x r c' k)
    have b₅ := Mldsa.wide 8 (τ .fst _ 1 (x := o.c.terms.notBefore) (r := sized B) rfl ⟨rfl, by change (code o.c.terms.notBefore).size ≤ _; omega⟩)
    have b₆ := Mldsa.wide 8 (τ (.comp .fst .snd) _ 3 (x := o.c.terms.notAfter) (r := sized B) rfl ⟨rfl, by change (code o.c.terms.notAfter).size ≤ _; omega⟩)
    have b₈ := τ (.comp .snd .snd) _ 3 (x := o.c.terms.free) (r := sized B) rfl ⟨rfl, by change (code o.c.terms.free).size ≤ _; omega⟩
    have b₇ := Mldsa.wide 1 (inferInstance : Ev E v o.c.terms.free.length (sized _) _ _)
    have bytes := (ev_join (ev_join (ev_join (ev_join b₁ b₂) b₃) b₄) (ev_join (ev_join (ev_join b₅ b₆) b₇) b₈)).as (r' := sized (9 * B + 17000)) fun _ => sized_le (by omega)
    have ctx : Ev E v vouchContext (sized (9 * B + 17000)) _ _ := (ev_word (k := 12) _ (by decide)).as fun _ => sized_le (by omega)
    have msg := (Short.ev_both ctx bytes).comp (prefixed_made.spec E _ _ _)
    have V := cert (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))) _ 9 rfl (ev_id (r := many (sized B) B) (many_of_code o.c.vouches (by omega)).1)
    have T := evAfter (v := v) (c' := .pair (.comp .snd (.comp .snd .fst)) (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst)))))) (k := 17)
      (spots_made.spec E B o.L pk ((le_pair (le_pair (le_pair (show (code o.L).size ≤ B by omega)).2).2).2)) rfl
    have F := (Short.ev_both (Short.ev_both S V) T).comp (vouchAt_made.spec E B _ _ _)
    have blank := (blank_made.spec E L v).as (r' := sized (B + 50000)) fun _ => sized_le (by omega)
    have σ := Ev.caseOption (r' := sized (B + 50000)) (fun p : Option (ℕ × (stock L).Sig) => p.elim default (·.2)) F blank fun z =>
      (⟨_, _, rfl, sized_le (Nat.le_add_right _ _) z.ok.2, le_rfl⟩ : Ev E (pair v z.w) z.a.2 (sized (B + 50000)) (.comp .snd .snd) 3)
    refine ((msg.two σ).as ?_).le ?_
    · rintro _ ⟨_, _, rfl, x, y⟩
      refine ⟨by rw [x.1, y.1]; rfl, ?_⟩
      have := x.2; have := y.2; simp only [Val.size]; omega
    · have := wd_le B
      change _ ≤ 100 * (B + 1) ^ 2 + 540000 * B + 12000000
      generalize wd B = z at *; generalize B.size = z' at *
      have := Nat.mul_le_mul_left B s
      rw [show wd (8 * 1) = 5 by norm_num [wd_eq, size_log], show wd (8 * 8) = 8 by norm_num [wd_eq, size_log],
        max_eq_left (by decide : 3 ≤ 400000)]
      nlinarith
  · exact Sized.out.trans (by decide +kernel)
end Cost.Nilas
