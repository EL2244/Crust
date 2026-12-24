import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemSafeRep
/-! # New entries of the safe -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver.Safes
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open Relay (listOf block)
open scoped ENNReal
variable {G : Setup} {α γ : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' n p β π : ℕ} {s : St G}

/-! ## Lists -/
theorem ownedBy_append {l : List α} {o : List (Option (Party G))} (e : o.length = l.length) (x : α) (a) (h : Party G) :
    (ownedBy (l ++ [x]) (o ++ [a]) h).reverse = if a = some h then x :: (ownedBy l o h).reverse else (ownedBy l o h).reverse := by
  rw [ownedBy, List.zip_append e.symm, List.filterMap_append]; split_ifs with q <;> simp [ownedBy, q]
theorem callsOf_append (l : List (Source G)) (x : Source G) (h : Party G) :
    (callsOf (l ++ [x]) h).reverse = if x.owner = some h then l.length :: (callsOf l h).reverse else (callsOf l h).reverse := by
  have : (List.range l.length).filter (fun n => ∃ y ∈ (l ++ [x])[n]?, y.owner = some h) = callsOf l h :=
    List.filter_congr fun n e => by rw [List.getElem?_append_left (List.mem_range.1 e)]
  rw [callsOf, List.length_append, List.length_singleton, List.range_succ, List.filter_append, this]; split_ifs with q <;> simp [q]
theorem callsOf_congr {l l' : List (Source G)} (e : l'.map (·.owner) = l.map (·.owner)) (h : Party G) : callsOf l' h = callsOf l h := by
  have key (l : List (Source G)) : callsOf l h = (List.range (l.map (·.owner)).length).filter fun n => (l.map (·.owner))[n]? = some (some h) := by
    simp [callsOf]
  rw [key, key, e]
theorem sum_modify (g : α → ℕ) (f : α → α) (e : ∀ x, g (f x) ≤ g x + 1) : ∀ (l : List α) n, ((l.modify n f).map g).sum ≤ (l.map g).sum + 1
  | [], _ => by simp
  | x :: l, 0 => by have := e x; simp; omega
  | x :: l, n + 1 => by have := sum_modify g f e l n; simp at *; omega
theorem map_modify (g : α → γ) (f : α → α) (e : ∀ x, g (f x) = g x) (l : List α) (n : ℕ) : (l.modify n f).map g = l.map g :=
  List.ext_getElem? fun i => by simp only [List.getElem?_map, List.getElem?_modify]; cases l[i]? <;> simp [apply_ite g, e]
theorem at_append {l : List α} {x : α} : (l ++ [x])[l.length]? = some x ∧ ∀ i, i ≠ l.length → (l ++ [x])[i]? = l[i]? :=
  ⟨by simp, fun i e => by
    rcases lt_or_gt_of_ne e with q | q
    exacts [List.getElem?_append_left q, by rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none q.le]]⟩
theorem ev_cnt {x : ℕ} (h : Ev E v x (upto j) c m) (e : j ≤ 2 ^ 290) : Ev E v x cnt c m := h.cnt (by omega)
theorem ev_more {x : ℕ} (h : Ev E v x (upto j) c m) (e : j ≤ 2 ^ 290) (l : x < j) : Ev E v (x + 1) (upto j) (ap .add c (.num 1)) (m + 310) :=
  have := ev_cnt h e
  ((inferInstance : Ev E v (x + 1) _ _ _).as fun _ g => ⟨g.1, l⟩).le (by omega)

/-! ## Secrets -/
theorem addKem {x : ℕ ⊕ Bytes} (h : Ev E v s (held β j p) c m) (h' : Ev E v x item c' m') (l : s.1.kems.length < j) :
    Ev E v ({ s.1 with kems := s.1.kems ++ [x] }, s.2) (held β j p) (putCode 1 (putCode 0 c (ap .add (getCode 0 c) (.num 1)))
      (ap .put (getCode 1 c) (.pair (getCode 0 c) (.pair (.num 1) c')))) (4 * m + m' + 1100) :=
  have g := good h
  Ev.le (ev_done (ev_put 1 (ev_put 0 (ev_begin _ h) (ev_more (get0 h) g.1.cap l) fun _ q => by simpa [slot] using q)
    (tput (get1 h) (ev_cnt (get0 h) g.1.cap) (ev_some h') at_append.1 at_append.2)) { g.1 with } g.2) (by omega)
theorem name_made : Made 300 fun g => ∀ (G : Setup) [Fair G] E β j p (s : St G) x o w u u', held β j p s w → sized 520 x u → maybe seat o u' →
    s.1.names.length < j → Ev E (pair w (pair u u')) ({ s.1 with names := s.1.names ++ [x], namesOf := s.1.namesOf ++ [o] }, s.2) (held β j (p + 1)) g 2400 := by
  apply Exists.intro; refine ⟨fun G _ E β j p s x o w u u' h hx ho l => ?_, ?_⟩
  · have H : Ev E (pair w (pair u u')) s (held β j p) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have X : Ev E (pair w (pair u u')) x (sized 520) (.comp .fst .snd) 3 := ⟨_, _, rfl, hx, le_rfl⟩
    have O : Ev E (pair w (pair u u')) o (maybe seat) (.comp .snd .snd) 3 := ⟨_, _, rfl, ho, le_rfl⟩
    have g := h.2.1
    refine Ev.le (ev_done (ev_put 13 (ev_put 4 (ev_begin _ H) (evAdd (get4 H) X (l.trans_le g.cap)))
      (ev_push (get13 H) O X (ownedBy_append g.lens.2.1 x o))) { g with lens := by have := g.lens; simp; omega } ?_) (by omega)
    have := h.2.2.1
    simp only [weight, part, List.countP_append, List.countP_singleton] at *; split_ifs <;> omega
  · exact Sized.out.trans (by decide +kernel)
theorem pair_made : Made 300 fun g => ∀ (G : Setup) [Fair G] E β j p (s : St G) x o w u u', held β j p s w → sized 520 x u → maybe seat o u' →
    s.1.pairs.length < j → Ev E (pair w (pair u u')) ({ s.1 with pairs := s.1.pairs ++ [x], pairsOf := s.1.pairsOf ++ [o] }, s.2) (held β j (p + 1)) g 3100 := by
  apply Exists.intro; refine ⟨fun G _ E β j p s x o w u u' h hx ho l => ?_, ?_⟩
  · have H : Ev E (pair w (pair u u')) s (held β j p) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have X : Ev E (pair w (pair u u')) x (sized 520) (.comp .fst .snd) 3 := ⟨_, _, rfl, hx, le_rfl⟩
    have O : Ev E (pair w (pair u u')) o (maybe seat) (.comp .snd .snd) 3 := ⟨_, _, rfl, ho, le_rfl⟩
    have g := h.2.1
    have P : Ev E (pair w (pair u u')) s.1.pairs shelf _ _ := get2 H
    refine Ev.le (ev_done (ev_put 12 (ev_put 3 (ev_put 2 (ev_begin _ H) (evAdd P X (l.trans_le g.cap)))
      (tput (f' := fun n => (s.1.pairsOf ++ [o]).getD n none) (get3 H) (inferInstance : Ev E _ s.1.pairs.length _ _ _) O (by simp [← g.lens.1]) fun n e => by
        simp only [List.getD_eq_getElem?_getD, at_append.2 n (g.lens.1 ▸ e)]))
      (ev_push (get12 H) O X (ownedBy_append g.lens.1 x o))) { g with lens := by have := g.lens; simp; omega } ?_) (by omega)
    have := h.2.2.1
    simp only [weight, part, List.countP_append, List.countP_singleton] at *; split_ifs <;> omega
  · exact Sized.out.trans (by decide +kernel)

/-! ## The source -/
def called (x : Safe G) : Safe G := { x with hedge := (x.hedge.1, x.hedge.2 + 1), pos := 0, sources := x.sources ++ [⟨x.owner, x.hedge, none, []⟩] }
theorem call_made : Made 300 fun g => ∀ (G : Setup) [Fair G] E β j p (s : St G) w, 2 ^ 20 ≤ β → held β j p s w → s.1.sources.length < j →
    Ev E w (called s.1, s.2) (held β j (p + 1)) g (β + 2600) := by
  apply Exists.intro; refine ⟨fun G _ E β j p s w big h l => ?_, ?_⟩
  · have H : Ev E w s (held β j p) .id 1 := ev_id h
    have g := h.2.1
    have Y : Ev E w s.1.hedge (hedged β) _ _ := get5 H
    have N := ev_cnt (get8 H) g.cap
    have Z : Ev E w (s.1.hedge.2 + 1) (sized (β + 1)) _ _ := (inferInstance : Ev E w (s.1.hedge.2 + 1) _ _ _).as fun _ q => ⟨q.1, q.1 ▸ size_lt.2 (by
      have := g.hedge; have := g.cap; have := Nat.pow_le_pow_right (n := 2) (by decide) (show 290 ≤ β - 1 by omega)
      rw [show β = β - 1 + 1 by omega, pow_succ]; omega)⟩
    refine Ev.le (ev_done (ev_put 11 (ev_put 9 (ev_put 8 (ev_put 7 (ev_put 5 (ev_begin _ H) (evBoth (inferInstance : Ev E w s.1.hedge.1 _ _ _) Z))
      (ev_num 0 1) fun _ q => ⟨q.1, Nat.zero_le _⟩) (ev_more (get8 H) g.cap l) fun _ q => by simpa [slot, called] using q)
      (tput (get9 H) N (ev_some (x := (⟨s.1.owner, s.1.hedge, none, []⟩ : Source G)) ((evBoth evNone (evBoth Y (Cost.evNil (k := 0)))).as fun _ => id)) at_append.1 at_append.2))
      (ev_push (get11 H) (get6 H) N (callsOf_append _ _))) ⟨g.cap, g.lens, by have := g.hedge; simp [called]; omega, ?_, by simp [called, span],
        fun x e => ?_⟩ ?_) (by omega)
    · simp only [called, List.mem_append, List.mem_singleton]
      rintro x (e | rfl)
      exacts [g.items x e, by simp [span]]
    · obtain ⟨y, q, q'⟩ := g.opened x e
      exact ⟨y, by rw [called, List.getElem?_append_left (List.getElem?_eq_some_iff.1 q).1]; exact q, q'⟩
    · have := h.2.2.1
      simp only [weight, part, called, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, load, List.length_nil] at *; split_ifs <;> omega
  · exact Sized.out.trans (by decide +kernel)
theorem note_made : Made 200 fun g => ∀ (G : Setup) E β j p (s : St G) x w u u', held β j p s w → item x u → upto 64 (width x) u' → 32 ≤ width x →
    s.1.pos + width x ≤ 2 ^ 25 → Ev E (pair w (pair u u')) (s.1.note (width x) x, s.2) (held β j (p + 1)) g 2400 := by
  apply Exists.intro; refine ⟨fun G E β j p s x w u u' h hx hn lo hi => ?_, ?_⟩
  · have H : Ev E (pair w (pair u u')) s (held β j p) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have X : Ev E (pair w (pair u u')) x item (.comp .fst .snd) 3 := ⟨_, _, rfl, hx, le_rfl⟩
    have N : Ev E (pair w (pair u u')) (width x) (sized 8) (.comp .snd .snd) 3 := ⟨_, _, rfl, sized_le (by decide +kernel) (upto_sized hn), le_rfl⟩
    have P : Ev E (pair w (pair u u')) s.1.pos (sized 27) _ _ := get7 H
    have g := h.2.1
    have L := ev_cnt (get8 H) g.cap
    have L' : Ev E (pair w (pair u u')) (s.1.sources.length - 1) cnt _ _ := (inferInstance : Ev E _ (s.1.sources.length - 1) _ _ _).as fun _ q => q
    let f (y : Source G) : Source G := { y with items := y.items ++ [x] }
    have T := tput (f' := fun n : ℕ => (s.1.sources.modify (s.1.sources.length - 1) f)[n]?) (get9 H) L'
      (Ev.caseOption (·.map f) (tget (get9 H) L') evNone fun z =>
        ev_some (x := f z.a) (r := source β) ((evBoth (c := .comp .fst .snd) (m := 3) ⟨_, _, rfl, z.ok.1, le_rfl⟩ (evBoth (c := .comp .fst (.comp .snd .snd)) (m := 5) ⟨_, _, rfl, z.ok.2.1, le_rfl⟩
          ((X.inRound.two (c' := .comp .snd (.comp .snd .snd)) (m' := 5) (r' := listOf item) ⟨_, _, rfl, z.ok.2.2, le_rfl⟩).as fun _ ⟨_, _, e, q, q'⟩ => by
            subst e; simpa [listOf, f] using many.cons q q'))).as fun _ => id))
      (by simp) fun n e => by simp [e.symm]
    have o := callsOf_congr (map_modify (·.owner) f (fun _ => rfl) s.1.sources (s.1.sources.length - 1))
    have A := ev_put 7 (ev_begin (s.1.note (width x) x, s.2) H) (inferInstance : Ev E _ (s.1.pos + width x) _ _ _) fun _ q => ⟨q.1, hi⟩
    refine Ev.le (ev_done (ev_put 9 A T)
      ⟨g.cap, g.lens, by simpa [Safe.note] using g.hedge, fun y e => ?_, fun y e => ?_, fun y e => ?_⟩ ?_ rfl fun i e u => ?_) (by clear * -; omega)
    · obtain ⟨n, q⟩ := List.getElem?_of_mem e
      simp only [Safe.note, List.getElem?_modify, Option.map_eq_map, Option.map_eq_some_iff] at q
      obtain ⟨z, q, rfl⟩ := q
      have b := g.items z (List.mem_of_getElem? q)
      split_ifs with e'
      · have := g.last z (by rw [List.getLast?_eq_getElem?, e']; exact q)
        exact ⟨by simp [span] at *; omega, fun y o => (List.mem_append.1 o).elim (b.2 y) fun o => List.mem_singleton.1 o ▸ lo⟩
      · exact b
    · simp only [Safe.note, List.getLast?_eq_getElem?, List.length_modify, List.getElem?_modify, Option.mem_def, Option.map_eq_map,
        Option.map_eq_some_iff, if_true] at e ⊢
      obtain ⟨z, q, rfl⟩ := e
      have := g.last z (by rw [List.getLast?_eq_getElem?]; exact q)
      simp [span] at *; omega
    · obtain ⟨z, q, q'⟩ := g.opened y e
      exact ⟨_, by simp only [Safe.note, List.getElem?_modify, Option.mem_def.1 q]; rfl, by split_ifs <;> exact q'⟩
    · have := h.2.2.1
      have := sum_modify (load fun o => ∀ h ∈ o, h ∉ s.2) f (fun y => by
        simp only [f, load, List.length_append, List.length_singleton]; split_ifs <;> omega) s.1.sources (s.1.sources.length - 1)
      simp only [weight, part, Safe.note, f] at *; omega
    · unfold slot; split <;> first | exact id | exact absurd (by decide) e | simp only [f, Safe.note, List.length_modify, imp_self] at o ⊢
      simp only [o, imp_self]
  · exact Sized.out.trans (by decide +kernel)
def roomed (n : ℕ) (x : Safe G) : Safe G := if 2 ^ 25 < x.pos + n then called x else x
theorem room_eq (n : ℕ) (x : Safe G) : x.room false n = pure (roomed n x) := by unfold Safe.room roomed; split_ifs <;> rfl
/-- The next bytes of the source stand for x. -/
def noted (x : ℕ ⊕ Bytes) (y : Safe G) : Safe G := (roomed (width x) y).note (width x) x
theorem noted_made : Made 600 fun g => ∀ (G : Setup) [Fair G] E β j p (s : St G) x w u u', 2 ^ 20 ≤ β → held β j p s w → item x u → upto 64 (width x) u' →
    32 ≤ width x → s.1.sources.length < j → Ev E (pair w (pair u u')) (noted x s.1, s.2) (held β j (p + 2)) g (β + 5200) := by
  apply Exists.intro; refine ⟨fun G _ E β j p s x w u u' big h hx hn lo l => ?_, ?_⟩
  · have H : Ev E (pair w (pair u u')) s (held β j p) .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
    have N : Ev E (pair w (pair u u')) (width x) (sized 8) (.comp .snd .snd) 3 := ⟨_, _, rfl, sized_le (by decide +kernel) (upto_sized hn), le_rfl⟩
    have P : Ev E (pair w (pair u u')) s.1.pos (sized 27) _ _ := get7 H
    have C := ev_num (E := E) (v := pair w (pair u u')) (2 ^ 25) 27 (by decide +kernel)
    have R := (inferInstance : Ev E _ (2 ^ 25 < s.1.pos + width x) _ _ _).branch (e := (roomed (width x) s.1, s.2)) (r := held β j (p + 1)) (fun _ => test_zero)
      (fun e => by rw [roomed, if_pos e]; exact H.comp fun _ q => call_made.spec G E β j p s _ big q l)
      fun e => by rw [roomed, if_neg e]; exact H.as fun _ q => q.mono le_rfl (Nat.le_succ p) q.2.1.cap
    refine (R.via (ev_snd (r := fun (_ : Unit) t => t = pair u u') (x := ()) rfl) fun _ _ q e => e ▸
      note_made.spec G E β j (p + 1) (roomed (width x) s.1, s.2) x _ u u' q hx hn lo ?_).le (by norm_num [wd_eq, size_lit]; omega)
    have := hn.2
    unfold roomed; split_ifs <;> simp only [called] <;> omega
  · exact Sized.out.trans (by decide +kernel)
theorem noted_same (x) (y : Safe G) : (noted x y).kems = y.kems ∧ (noted x y).names = y.names ∧ (noted x y).owner = y.owner := by
  unfold noted roomed; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
end MoulinMajority.Adaptive.OnBytes.Code.Solver.Safes
