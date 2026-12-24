import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemSafeReveal
import MoulinMajority.Counted.Proof.Programs.TopPartRefuse
/-! # The fall of a host -/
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
variable {G : Setup} {α γ : Type} {E : Library} {v : Val} {c : Code} {m : ℕ} {h : Party G} (k : Kit G)

theorem callsOf_map (F : Source G → γ) (d : γ) (l : List (Source G)) :
    (callsOf l h).map (fun n => l[n]?.elim d F) = (l.filter (·.owner = some h)).map F := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    have e : (callsOf l h).map (fun n => (l ++ [x])[n]?.elim d F) = _ := (List.map_congr_left fun n o => by
      rw [at_append.2 n (List.mem_range.1 (List.mem_filter.1 o).1).ne]).trans ih
    rw [← List.reverse_reverse (callsOf _ h), callsOf_append, List.filter_append]
    split_ifs with q <;> simp [q, e]
theorem work_sum (y : Safe G) : ((callsOf y.sources h).map (work y)).sum = (y.sources.map (load (· = some h))).sum ∧
    (callsOf y.sources h).length ≤ (y.sources.map (load (· = some h))).sum := by
  have e : (callsOf y.sources h).map (work y) = _ := callsOf_map (fun x => 1 + x.items.length) 0 y.sources
  rw [← List.length_map (work y), e]
  induction y.sources with
  | nil => simp
  | cons x l ih => by_cases q : x.owner = some h <;> simp [load, q] at * <;> omega
theorem owned_le {P : Option (Party G) → Prop} (e : P (some h)) : ∀ (l : List α) (o : List (Option (Party G))), (ownedBy l o h).length ≤ o.countP (P ·) ∧ (ownedBy l o h).length ≤ l.length
  | [], _ => by simp [ownedBy]
  | _ :: _, [] => by simp [ownedBy]
  | x :: l, a :: o => by have := owned_le e l o; by_cases q : a = some h <;> simp [ownedBy, q, e, List.countP_cons] at * <;> omega
theorem weight_fall {D} (e : h ∉ D) (y : Safe G) : weight (y, h :: D) + part (· = some h) y ≤ weight (y, D) := by
  have key {P Q R : Option (Party G) → Prop} (a : ∀ o, P o → R o ∧ ¬ Q o) (b : ∀ o, Q o → R o) : part P y + part Q y ≤ part R y := by
    have one (l : List (Option (Party G))) : l.countP (P ·) + l.countP (Q ·) ≤ l.countP (R ·) := by
      induction l with
      | nil => simp
      | cons o l ih => have := a o; have := b o; simp only [List.countP_cons, decide_eq_true_eq]; split_ifs <;> first | omega | tauto
    have two (l : List (Source G)) : (l.map (load P)).sum + (l.map (load Q)).sum ≤ (l.map (load R)).sum := by
      induction l with
      | nil => simp
      | cons x l ih => have := a x.owner; have := b x.owner; simp only [List.map_cons, List.sum_cons, load]; split_ifs <;> first | omega | tauto
    have := one y.pairsOf; have := one y.namesOf; have := two y.sources
    unfold part; omega
  exact key (fun o q => ⟨fun g u a => q g u (List.mem_cons_of_mem _ a), fun u => q h u List.mem_cons_self⟩) fun o q g u => by cases q.symm.trans u; exact e
theorem ev_turned {l : List Bytes} (h : Ev E v l.reverse (listOf (sized 520)) c m) (e : l.length ≤ 2 ^ 290) :
    Ev E v l (sized (l.length * 521 + 1)) (walk c (.num 0) (.pair .snd (.comp .snd .fst))) (m + l.length * 320 + 17) := by
  have h : Ev E v l.reverse (many (sized 520) l.length) c m := h.as fun _ q => q.le (by simp)
  have := Nat.mul_le_mul_left l.length (show 5 + l.length.size + 23 ≤ 320 by have := Nat.size_le.2 (e.trans_lt (by decide : 2 ^ 290 < 2 ^ 291)); omega)
  exact (List.reverse_reverse l ▸ (inferInstance : Ev E v l.reverse.reverse _ _ _)).coded.le (by omega)
theorem leak_made : Made 400 fun g => ∀ (G : Setup) [Fair G] E β b j p (h : Party G) seed (y : Safe G) D u w, sized 514 seed u → held β j p (y, D) w → h ∉ D →
    leakBits β j ≤ b → Ev E (pair (pair (code h) u) w) ((⟨seed, coinsOf y.sources h, ownedBy y.pairs y.pairsOf h, ownedBy y.names y.namesOf h⟩ : Leak),
      { y with pos := 2 ^ 25 }, h :: D) (Cost.both (secReply b (.fall h [] [])) (held β j (p - part (· = some h) y))) g
      (part (· = some h) y * 2 ^ 11 + 2 ^ 12) := by
  apply Exists.intro; refine ⟨fun G _ E β b j p h seed y D u w hu hw new big => ?_, ?_⟩
  · have H := ev_snd (E := E) (v := pair (code h) u) hw
    have P : Ev E (pair (pair (code h) u) w) h seat (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨rfl, Adaptive.Code.seat_size h⟩, le_rfl⟩
    have g : Good β j y := hw.2.1
    have none {v} : Ev E v ([] : Bytes) (sized 514) (.num 1) 2 := ⟨_, _, rfl, sized_pack.2 ⟨rfl, by decide⟩, le_rfl⟩
    have n₁ : (callsOf y.sources h).length ≤ j := (List.length_filter_le ..).trans (by simpa using (hw.2.2.2 8).2)
    have I : Ev E (pair (pair (code h) u) w) (callsOf y.sources h).reverse (many cnt (callsOf y.sources h).length) _ _ :=
      (tget (get11 H) P).as fun _ q => q.le (by simp)
    have A := I.revMap (s := sized (2 * β + 1100))
      (f := fun n => y.sources[n]?.elim ([], [], 0) fun x => (x.coin.getD [], x.hedge)) fun z =>
      Ev.caseOption (r' := sized (2 * β + 1100)) (·.elim ([], [], 0) fun x : Source G => (x.coin.getD [], x.hedge)) (tget (get9 H.inRound) (ev_snd z.ok))
        (evLe (evPair none (evPair none (ev_num 0 1))) (by omega)) fun x =>
          evLe (evPair (Ev.caseOption (·.getD []) (c := .comp .fst .snd) (m := 3) (r := block) ⟨_, _, rfl, x.ok.1, le_rfl⟩ none fun z => ev_snd z.ok.1)
            (evPair (x := x.a.hedge.1) (y := x.a.hedge.2) (c := .comp .fst (.comp .fst (.comp .snd .snd))) (c' := .comp .snd (.comp .fst (.comp .snd .snd)))
              (m := 7) (m' := 7) ⟨_, _, rfl, x.ok.2.1.1, le_rfl⟩ ⟨_, _, rfl, x.ok.2.1.2, le_rfl⟩)) (by omega)
    rw [List.map_reverse, List.reverse_reverse, callsOf_map] at A
    have w₁ := (work_sum (h := h) y).2; have w₂ := owned_le (P := (· = some h)) rfl y.pairs y.pairsOf
    have w₃ := owned_le (P := (· = some h)) rfl y.names y.namesOf
    have := g.lens; have := g.cap
    have s₁ := Nat.size_le.2 (show (callsOf y.sources h).length < 2 ^ 291 by omega)
    have P₂ := tget (get12 H) P; have P₃ := tget (get13 H) P
    have L := evPair (Ev.soFar (u := w) hu) (evPair A.coded (evPair (ev_turned (l := ownedBy y.pairs y.pairsOf h) P₂ (by omega))
      (ev_turned (l := ownedBy y.names y.namesOf h) P₃ (by omega))))
    have C := ev_num (E := E) (v := pair (pair (code h) u) w) (2 ^ 25) 27 (by decide +kernel)
    refine Ev.le (evBoth (L.as fun _ q => ⟨q.1, q.2.trans (le_trans ?_ big)⟩) (ev_done (ev_put 10 (ev_put 7 (ev_begin ({ y with pos := 2 ^ 25 }, h :: D) H) C
      fun _ q => ⟨q.1, le_rfl⟩) ((get10 H).insert (s' := h :: D) P (by simp))) { g with last := fun x o => (g.items x (List.mem_of_getLast? o)).1 } ?_)) ?_
    · have := Nat.mul_le_mul_right (2 * β + 1100 + 1) n₁
      simp only [leakBits, Nat.mul_add, Nat.add_mul, Nat.mul_comm j] at *; omega
    · have := weight_fall new y; have := hw.2.2.1
      change weight (y, h :: D) ≤ _; omega
    · have := Nat.mul_le_mul_left (callsOf y.sources h).length s₁
      simp only [part, Nat.mul_add]; norm_num; omega
  · exact Sized.out.trans (by decide +kernel)
/-- The entries that a fall of h walks. -/
def mass (s : St G) (h : Party G) : ℕ := if h ∈ s.2 then 0 else part (· = some h) s.1
def unit (π : ℕ) : ℕ := 2 ^ 23 + 20 * π
theorem fall_made : Made 11000 fun g => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ b j p h set pads v (s : St G) t, secCall β (.fall h set pads) v →
    held β j p s t → leakBits β j ≤ b → mass s h ≤ p ∧ Cost.Ex E δ (low β G φ true) (pair v t) (once k (.fall h set pads) s)
      (Cost.both (secReply b (.fall h set pads)) (held β j (p - mass s h))) g (mass s h * unit π + 2 ^ 13 + φ.sec) := by
  have : Sized (quote MoulinMajority.Counted.Programs.Part.blank) 514 := ⟨by rw [size_quote, MoulinMajority.Counted.Programs.Part.size_blank]⟩
  apply Exists.intro; refine ⟨fun E β π L δ φ b j p h set pads v ⟨y, D⟩ t ⟨a, a', e, _⟩ hs big => ⟨?_, ?_⟩, ?_⟩
  · unfold mass; split_ifs with q
    exacts [Nat.zero_le _, (Nat.le_add_left ..).trans ((weight_fall q y).trans hs.2.2.1)]
  · subst e
    have := L.large
    have H := ev_snd (E := E) (v := tuple [num 28, code h, a, a']) hs
    have P : Ev E (pair (tuple [num 28, code h, a, a']) t) h seat (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, ⟨rfl, Adaptive.Code.seat_size h⟩, le_rfl⟩
    have T := evMem (h := get10 H) (h' := P)
    have g := hs.2.1
    have n₁ : (callsOf y.sources h).length ≤ 2 ^ 290 := (List.length_filter_le ..).trans (by simpa using (hs.2.2.2 8).2.trans g.cap)
    have s₁ := Nat.size_le.2 (n₁.trans_lt (by decide : 2 ^ 290 < 2 ^ 291))
    rw [once, mass, Subsingleton.elim (List.instDecidableMemOfLawfulBEq ..) (propDecidable _)]
    apply exLe
    · apply Adaptive.Code.ex_either T
      · intro q
        rw [if_pos q]
        refine exPure (evBoth (c := .pair (quote MoulinMajority.Counted.Programs.Part.blank) (.pair (.num 0) (.pair (.num 0) (.num 0)))) (m := 520)
          (((evPair (x := (0 : Dig)) (a := 514) (m := 514) ⟨_, _, run_quote .., ?_, ?_⟩ (evPair (evNil (α := Bytes × Bytes × ℕ))
            (evPair (evNil (α := Bytes)) (evNil (α := Bytes))))).as fun _ q => ⟨q.1, q.2.trans (le_trans ?_ big)⟩).le (by omega)) H)
        · exact ⟨MoulinMajority.Counted.Programs.Part.blank_code, MoulinMajority.Counted.Programs.Part.size_blank.le⟩
        · exact MoulinMajority.Counted.Programs.Part.size_blank.le
        · exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos j))
      intro q
      rw [if_neg q]
      apply exAs (Safe.ringed (.fall h) >>= fun r => (fun y' => ((⟨r.1, coinsOf y'.sources h, ownedBy y'.pairs y'.pairsOf h, ownedBy y'.names y'.namesOf h⟩ : Leak),
        { y' with pos := 2 ^ 25 }, h :: D)) <$> (callsOf y.sources h).foldlM (Safe.reveal r.2) y)
      · exact congrArg (Prog.ask _) (funext fun ⟨_, _⟩ => bind_bind ((callsOf y.sources h).foldlM _ y) _ _)
      apply exBind (exRing (z := true) (x := .fall h) (evPair (ev_num 5 4) (evPair P (ev_num 0 1))) ⟨rfl, rfl⟩ (by simp [code, Val.fst]))
      intro r
      have I : Ev E (pair (pair (tuple [num 28, code h, a, a']) t) r.w) (callsOf y.sources h).reverse (many cnt (callsOf y.sources h).length) _ _ :=
        (tget (get11 H.inRound) P.inRound).as fun _ q => q.le (by simp)
      apply exMap (Adaptive.Code.ex_foldSum (fun n => work y n * (2 ^ 22 + 20 * β) + 2 ^ 10 + 26) (fun y' w => held β j p (y', D) w ∧ Same y y')
        (List.reverse_reverse (callsOf y.sources h) ▸ (inferInstance : Ev E _ (callsOf y.sources h).reverse.reverse _ _ _))
        (H.inRound.as fun _ q => ⟨q, rfl, rfl, rfl⟩) fun n _ y' w u q q' => (((reveal_made.spec G E δ β φ j p h r.a.2 y' D n _ w u L.large.2.2 r.ok.2 q.1 q').after
          (c' := .pair (.pair (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))) (.comp .snd (.comp .snd (.comp .fst .fst))))
            (.comp .snd .fst)) .snd) (k := 25) rfl).mono
          (fun _ _ o => ⟨o.1, o.2.1.trans q.2.1, o.2.2.1.trans q.2.2.1, o.2.2.2.trans q.2.2.2⟩) (by rw [q.2.work])))
      intro y'
      exact y'.ok.2.part _ ▸ evAfter (c' := .pair (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) (.comp .fst (.comp .snd .fst))) .snd) (k := 17)
        (leak_made.spec G E β b j p h r.a.1 y'.a D _ _ r.ok.1 y'.ok.1 q big) rfl
    · split_ifs
      · omega
      have w := work_sum (h := h) y
      have e := List.sum_le_sum (l := callsOf y.sources h) (f := fun n => work y n * (2 ^ 22 + 20 * β) + 2 ^ 10 + 26 + (callsOf y.sources h).length.size + 23)
        (g := fun n => work y n * (2 ^ 22 + 20 * π) + 2 ^ 11) fun n _ => by have := Nat.mul_le_mul_left (work y n) (show 2 ^ 22 + 20 * β ≤ 2 ^ 22 + 20 * π by omega); omega
      rw [List.sum_map_add (f := fun n => work y n * _), List.sum_map_mul_right, List.map_const', List.sum_replicate, smul_eq_mul, w.1] at e
      have := Nat.mul_le_mul_left (callsOf y.sources h).length (show 5 + (callsOf y.sources h).length.size + 23 ≤ 320 by omega)
      have o : (y.sources.map (load (· = some h))).sum ≤ part (· = some h) y := by unfold part; omega
      have := Nat.mul_le_mul_right (2 ^ 22 + 20 * π) o
      have : part (· = some h) y * unit π = part (· = some h) y * (2 ^ 22 + 20 * π) + part (· = some h) y * 2 ^ 22 := by unfold unit; ring
      simp only [cond]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Solver.Safes
