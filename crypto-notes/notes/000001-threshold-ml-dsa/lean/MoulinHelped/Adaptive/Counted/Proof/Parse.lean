import MoulinHelped.Adaptive.Counted.Proof.ParseParts
/-! # A written move, loaded as the steps hold it -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped MoulinHelped.Adaptive.Counted
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' : Code} {b m m' n β : ℕ}

namespace Words
/-- c runs on the part at place i. -/
theorem ev_part (i : ℕ) {x : α} {r : Cost.Rep α} (h : Ev E (place i v) x r c m) : Ev E v x r (.comp c (placeCode i)) (m + 2 * i + 2) :=
  (Ev.comp (e := ()) (r := fun _ u => u = place i v) ⟨_, _, run_place i v, rfl, le_rfl⟩ fun _ e => e ▸ h).le (by omega)
theorem ev_same (i : ℕ) : Ev E v () (fun _ u => u = place i v) (placeCode i) (2 * i + 1) := ⟨_, _, run_place i v, rfl, le_rfl⟩
theorem range_made : Made 513 fun c => ∀ E v, Ev E v (List.range 64) (many (sized 7) 64) c 513 :=
  have h (x : ℕ) (e : x ∈ List.range 64) : (code x).size ≤ 7 := size_le_of_lt (d := 6) (List.mem_range.1 e)
  ⟨_, fun E v => ⟨_, _, run_quote E _ _, many_code fun x e => ⟨rfl, h x e⟩, list_size h⟩, (size_quote _).trans_le (list_size h)⟩
theorem audited_made : Made 1024 fun c => ∀ E (l : List ℕ), l.length ≤ 64 → (∀ x ∈ l, x < 64) → Ev E (code l) l.toFinset audits c (2 ^ 20) :=
  ⟨_, fun E l h h' => by
    have : Has (many (sized 7) 64) l (code l) := ⟨(many_code fun x e => ⟨rfl, size_le_of_lt (d := 6) (h' x e)⟩).le h⟩
    have := range_made.spec E (code l)
    have e : (List.range 64).filter (fun x => decide (x ∈ l)) = l.toFinset.sort (· ≤ ·) :=
      List.Pairwise.eq_of_mem_iff (List.pairwise_lt_range.filter _) (sortedLT_sort l.toFinset).pairwise (by simpa using h')
    exact Ev.le ((Ev.coded (l := (List.range 64).filter fun x => decide (x ∈ l)) inferInstance).as fun _ u =>
      And.intro (u.1.trans (congrArg code e)) fun x g => by simpa using h' x (by simpa using g)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem rows_made : Made 128 fun c => ∀ E (s : ℕ) (l : List Bool), s ≤ 2 ^ 17 → l.length ≤ 2 ^ 23 →
    Ev E (pair (num s) (code l)) (fun g n => l.getD (s * g + n) false) rows c (2 ^ 31) :=
  ⟨_, fun E s l h h' => by
    have : Blank (sized 2) false := ⟨rfl, by decide⟩
    refine (((ev_same 0).two (ev_places (x := false) (ev_snd ((many_code (r := sized 2) fun x _ => ⟨rfl, Small.out x⟩).le h')))).as ?_).le (by decide)
    rintro _ ⟨_, u, rfl, rfl, p⟩
    have := size_le_of_lt (h.trans_lt (show _ < 2 ^ 18 by decide)); have := p.2
    exact ⟨by change (code s).size + u.size + 1 ≤ _; omega, s, h, rfl, by simpa [Val.snd] using p.1,
      fun n e => List.getD_eq_default _ _ (by omega), by simp⟩, Sized.out.trans (by decide +kernel)⟩
theorem request_size {x : List ℕ × Bytes} (h : x.1.length ≤ 32) (h' : ∀ τ ∈ x.1, τ < 32) : (code x.1).size ≤ 225 :=
  (list_size fun τ e => size_le_of_lt (d := 5) (h' τ e)).trans (by omega)
theorem broadcast_made : Made (2 ^ 13) fun c => ∀ (G : Setup) [Fair G] E β (r : Counted.Cast G), r.Tidy β → Ev E (code r) r.read (common β) c (2 ^ 39) :=
  ⟨_, fun G _ E β r ⟨h₀, h₁, h₂, h₃, h₅, h₆, h₇, h₈, h₉, h⟩ => by
    have R : Ev E (code r) _ rows _ _ := ((ev_same 6).two (ev_same 7)).comp (by
      rintro _ ⟨_, _, rfl, rfl, rfl⟩; exact rows_made.spec E r.stride r.rows h₆ h₇)
    have A : Ev E (code r) () (fun _ u => u = code r.fast)
        (.comp .snd (.comp (.comp .snd (.comp .snd .snd)) (.comp (.comp .snd (.comp .snd .snd)) (.comp .snd (.comp .snd .snd))))) 19 := ⟨_, _, rfl, rfl, le_rfl⟩
    refine (((ev_part 0 (vector_made.spec E r.sum _ ⟨rfl, h₀⟩)).two ((ev_part 1 (vector_made.spec E r.word _ ⟨rfl, h₁⟩)).two
      ((ev_part 2 (entries_made.spec G E r.list h₂)).two ((ev_part 3 (nonces_made.spec G E r.nonces h₃.1 h₃.2)).two ((ev_same 4).two
      ((ev_part 5 (audited_made.spec E r.audited h₅.1 h₅.2)).two (R.two ((ev_same 8).two ((ev_same 9).two (A.two evEnd)))))))))).as ?_).le (by omega)
    rintro _ ⟨_, _, rfl, u₀, _, _, rfl, u₁, _, _, rfl, u₂, _, _, rfl, u₃, _, _, rfl, rfl, _, _, rfl, u₅, _, _, rfl, u₆, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
    have := request_size h₈.1 h₈.2
    exact ⟨_, _, _, _, _, _, _, _, _, rfl, u₀, u₁, u₂, u₃, rfl, u₅, u₆,
      ⟨⟨rfl, by change (code r.request.1).size + (code r.request.2).size + 1 ≤ _; omega⟩, h₈.1, h₈.2, h₉⟩, _, rfl, rfl, h⟩,
    Sized.out.trans (by decide +kernel)⟩
theorem priv_made : Made (2 ^ 13) fun c => ∀ (G : Setup) [Fair G] E (p : Counted.Direct G), p.Tidy → Ev E (code p) p.read priv c (40 * 2 ^ 38 + 2 ^ 40) :=
  ⟨_, fun G _ E p ⟨h₀, h₁, h₂, h₃⟩ => by
    have S := Ev.toParties (⟨_, _, rfl, many_seats h₃, le_rfl⟩ : Ev E (code p) p.spoiled _ (.comp .snd (.comp .snd .snd)) 5)
      ((List.toFinset_card_le _).trans h₃)
    refine (((ev_part 0 (ev_lookup (x := none) (ev_id (many_given h₀.1 h₀.2)) (arcs_made.spec E))).two
      ((((ev_part 1 (entries_made.spec G E p.plain h₁)).two (ev_part 2 (entries_made.spec G E p.kept h₂))).two (S.two evEnd)))).as ?_).le
      (by decide +kernel)
    rintro _ ⟨_, _, rfl, u₀, _, _, rfl, ⟨_, _, rfl, u₁, u₂⟩, _, _, rfl, u₃, rfl⟩
    refine ⟨_, _, _, rfl, ⟨fun j => ?_, u₀.2.trans (by decide)⟩, ⟨u₁, u₂, rfl⟩, u₃⟩
    exact (congrArg (maybe arcs · _) (by simp only [Counted.Direct.read]; cases p.named.lookup j <;> rfl)).mpr (u₀.1 j), Sized.out.trans (by decide +kernel)⟩
theorem early_made : Made 1024 fun c => ∀ (G : Setup) [Fair G] E (p : Private G) w, priv p w → Ev E w p privE c (2 ^ 21) :=
  ⟨_, fun G _ E p _ ⟨a, b, c, e, h₀, h₁, h₂⟩ => by
    subst e
    refine (((ev_same 0).two (((ev_part 1 (ev_part 0 (thin_made.spec G E _ _ h₁.1))).two (ev_part 1 (Ev.comp (c := .snd) (m := 1)
      ⟨_, _, rfl, h₁.2.1, le_rfl⟩ (thin_made.spec G E _)))).two ((ev_same 2).two evEnd))).as ?_).le (by omega)
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, ⟨_, _, rfl, u, u'⟩, _, _, rfl, rfl, rfl⟩
    exact ⟨_, _, _, rfl, h₀, ⟨u, u', rfl⟩, h₂⟩, Sized.out.trans (by decide +kernel)⟩
theorem narrow_draft {t : Task G} (h : Counted.Narrow t) : draft β t (code t) := by
  have key (x : KeyInfo) (g : x.runNo < 2 ^ 256 ∧ x.keyNo < 2 ^ 256 ∧ x.committee < 2 ^ 256) : record x (code x) := by
    have := size_le_of_lt g.1; have := size_le_of_lt g.2.1; have := size_le_of_lt g.2.2; have := size_T x.t
    have : (code x.rho).size ≤ 258 := Small.out x.rho
    exact ⟨⟨rfl, by
      change (code x.runNo).size + ((code x.keyNo).size + ((code x.committee).size + ((code x.rho).size + (code x.t).size + 1) + 1) + 1) + 1 ≤ _
      omega⟩, g.1.trans (by decide), g.2.1.trans (by decide)⟩
  exact ⟨⟨rfl, h.1.trans (by omega)⟩, fun o => ⟨⟨rfl, h.1⟩, o, by cases t; exacts [trivial, key _ h.2, key _ h.2]⟩⟩
/-- The tag and the number stay, and c loads the parts after them. -/
theorem ev_head {x : α} {r} {z : Move G} (h : Ev E v x r c m) (e : ∀ a, r x a → moveCall β z (pair (place 0 v) (pair (place 1 v) a))) :
    Ev E v z (moveCall β) (.pair (placeCode 0) (.pair (placeCode 1) c)) (m + 6) :=
  (((ev_same 0).two ((ev_same 1).two h)).as (by rintro _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, u⟩; exact e _ u)).le (by omega)
/-- The same for two parts. -/
theorem ev_move {x : α} {y : γ} {r r'} {z : Move G} (h : Ev E v x r c m) (h' : Ev E v y r' c' m')
    (e : ∀ a b, r x a → r' y b → moveCall β z (tuple [place 0 v, place 1 v, a, b])) :
    Ev E v z (moveCall β) (.pair (placeCode 0) (.pair (placeCode 1) (.pair c (.pair c' (.num 0))))) (m + m' + 9) :=
  (ev_head (h.two (h'.two evEnd)) (by rintro _ ⟨_, _, rfl, u, _, _, rfl, u', rfl⟩; exact e _ _ u u')).le (by omega)
theorem tries_fit {ts : List ℕ} (h : ts.length ≤ 32 ∧ ∀ τ ∈ ts, τ < 32) (e : 2 ^ 20 ≤ β) : fits (16 * β) (many (sized 9) β) ts (code ts) :=
  ⟨(many_code fun τ g => ⟨rfl, (size_le_of_lt (d := 5) (h.2 τ g)).trans (by decide)⟩).le (h.1.trans (by omega)),
    (request_size (x := (ts, [])) h.1 h.2).trans (by omega)⟩
theorem parsed (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] (z : Counted.Call G) x, z.act = .move x → ¬ z.isOra → z.Tidy β →
    Ev E (code z) x (moveCall β) c (2 ^ 44) := by
  let P (c c' : Code) : Code := .pair (placeCode 0) (.pair (placeCode 1) (.pair c (.pair c' (.num 0))))
  refine ⟨Cost.pick .fst ([.id, .pair .fst (.pair (placeCode 1) (.pair (placeCode 2) (.num 0))),
    P (.comp broadcast_made.code (placeCode 2)) (.comp early_made.code (.comp priv_made.code (placeCode 3))), .id, .id, .pair .fst (.num 0),
    P (.comp broadcast_made.code (placeCode 2)) (.comp priv_made.code (placeCode 3)), P (placeCode 2) (placeCode 3)] ++ List.replicate 20 .id ++
    [.pair (placeCode 0) (.pair (placeCode 1) (.pair (placeCode 2) (.pair (placeCode 3)
      (.pair (.comp vector_made.code (.comp (.comp .snd .snd) (.comp .snd .snd))) (.num 0))))),
    P (.comp broadcast_made.code (placeCode 2)) (.comp vector_made.code (.comp .snd (.comp .snd .snd))),
    .pair (placeCode 0) (.pair (placeCode 1) (.pair (.comp broadcast_made.code (.comp .snd .snd)) (.num 0)))]) 0,
    fun E β π L z x e o t => ?_, by simp only [P, List.reduceReplicate, List.cons_append, List.nil_append]; exact Sized.out.trans (by decide +kernel)⟩
  have := L.large.1
  have no {i : ℕ} (g : i < 2 ^ 256) : cnt i (code i) := cnt_of (g.trans (by decide))
  cases z with
  | h | a | tie => exact absurd rfl o
  | fall => cases e
  | start j t' l => cases e; exact Ev.le (ev_pick (k := 1) rfl rfl rfl ⟨_, 13, rfl, ⟨_, rfl, narrow_draft t.1⟩, le_rfl⟩) (by omega)
  | reply i r p l =>
    cases e
    exact Ev.le (ev_pick (k := 2) rfl rfl rfl (ev_move (ev_part 2 (broadcast_made.spec G E β r t.2.1))
      ((ev_part 3 (priv_made.spec G E p t.2.2.1)).comp (early_made.spec G E _)) fun _ _ u u' => ⟨_, _, _, rfl, no t.1, u, u'⟩)) (by omega)
  | abort i => cases e; exact Ev.le (ev_pick (k := 3) rfl rfl rfl (ev_id ⟨rfl, no t⟩)) (by omega)
  | look => cases e; exact Ev.le (ev_pick (k := 4) rfl rfl rfl (ev_id rfl)) (by omega)
  | watch i => cases e; exact Ev.le (ev_pick (k := 5) rfl rfl rfl ⟨_, 3, rfl, rfl, le_rfl⟩) (by omega)
  | next i r p l =>
    cases e
    exact Ev.le (ev_pick (k := 6) rfl rfl rfl (ev_move (ev_part 2 (broadcast_made.spec G E β r t.2.1)) (ev_part 3 (priv_made.spec G E p t.2.2.1))
      fun _ _ u u' => ⟨_, _, _, rfl, no t.1, u, u'⟩)) (by omega)
  | sign i ts y l =>
    cases e
    exact Ev.le (ev_pick (k := 7) rfl rfl rfl (ev_move (ev_same 2) (ev_same 3) fun _ _ u u' =>
      ⟨_, _, _, rfl, no t.1, u ▸ tries_fit t.2.1 this, u' ▸ ⟨rfl, t.2.2.1⟩⟩)) (by omega)
  | fastSign i ts y l =>
    cases e
    refine Ev.le (ev_pick (k := 28) rfl rfl rfl (ev_head ((ev_same 2).two ((ev_same 3).two ((Ev.comp (m := 7) ⟨_, _, rfl, ⟨rfl, t.2.2.2⟩, le_rfl⟩
      (vector_made.spec E l)).two evEnd))) ?_)) (by omega)
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, u, rfl⟩
    exact ⟨_, _, _, _, rfl, no t.1, tries_fit t.2.1 this, ⟨rfl, t.2.2.1⟩, u⟩
  | fastNext i r l =>
    cases e
    exact Ev.le (ev_pick (k := 29) rfl rfl rfl (ev_move (ev_part 2 (broadcast_made.spec G E β r t.2.1))
      (Ev.comp (m := 5) ⟨_, _, rfl, ⟨rfl, t.2.2⟩, le_rfl⟩ (vector_made.spec E l)) fun _ _ u u' => ⟨_, _, _, rfl, no t.1, u, u'⟩)) (by omega)
  | peek i r =>
    cases e
    refine Ev.le (ev_pick (k := 30) rfl rfl rfl (ev_head ((Ev.comp (e := ()) (r := fun _ u => u = code r) (m := 3) ⟨_, _, rfl, rfl, le_rfl⟩
      fun _ g => g ▸ broadcast_made.spec G E β r t.2).two evEnd) ?_)) (by omega)
    rintro _ ⟨_, _, rfl, u, rfl⟩
    exact ⟨_, _, rfl, no t.1, u⟩

theorem size_list [Data α] {l : List α} (h : l.length ≤ n) (h' : ∀ x ∈ l, (code x).size ≤ b) : (code l).size ≤ n * (b + 1) + 1 :=
  (list_size h').trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ h))
theorem size_two [Data α] [Data γ] (x : α) (y : γ) : (code (x, y)).size = (code x).size + (code y).size + 1 := rfl
theorem size_given [Data α] [Data γ] [s : Cost.Small α m] {l : List (α × γ)} (h : l.length ≤ n) (h' : ∀ x ∈ l, (code x.2).size ≤ b) :
    (code l).size ≤ n * (m + b + 1 + 1) + 1 := size_list h fun x e => Nat.succ_le_succ (Nat.add_le_add (s.out _) (h' x e))
theorem size_twins {l : List Twin} (h : l.length ≤ n) : (code l).size ≤ n * (70 + 1) + 1 := size_list h fun x _ => size_twin x
theorem size_strand {l : Counted.Strand} (h : l.Tidy) : (code l).size ≤ 11 * 2 ^ 29 := (size_given h.1 fun y e => size_twins (h.2 y e)).trans (by decide)
variable [Fair G]
theorem size_entries {l : List (Party G × List Twin)} (h : Counted.Entries l) : (code l).size ≤ 2 ^ 37 :=
  (size_given h.1 fun y e => size_twins (h.2 y e)).trans (by decide)
theorem size_seats {l : List (Party G)} (h : l.length ≤ 256) : (code l).size ≤ 2 ^ 17 := (size_list h fun j _ => seat_size j).trans (by decide)
theorem size_cast {r : Counted.Cast G} (h : r.Tidy β) : (code r).size ≤ 2 ^ 38 + 2 * β := by
  obtain ⟨h₀, h₁, h₂, h₃, h₅, h₆, h₇, h₈, h₉, h⟩ := h
  have := size_twins h₀; have := size_twins h₁; have := size_entries h₂; have : (code r.sid).size ≤ 514 := Small.out r.sid
  have := size_given (b := 516) h₃.1 fun y e => by
    have := h₃.2 y e
    rcases y with ⟨_, i | i⟩
    exacts [size_tag zero_le_one ((size_le_of_lt this).trans (by decide : _ ≤ 513)), size_tag le_rfl (size_le_of_lt this)]
  have := size_list h₅.1 fun x e => size_le_of_lt (d := 6) (h₅.2 x e)
  have := size_le_of_lt (h₆.trans_lt (show _ < 2 ^ 18 by decide)); have := size_list h₇ fun x _ => Small.out x
  have := request_size h₈.1 h₈.2; have : (code r.fast).size ≤ 2 := Small.out r.fast
  change (code (r.sum, r.word, r.list, r.nonces, r.sid, r.audited, r.stride, r.rows, (r.request.1, r.request.2), r.aux, r.fast)).size ≤ _
  simp only [size_two]; omega
theorem size_own {p : Counted.Direct G} (h : p.Tidy) : (code p).size ≤ 2 ^ 42 := by
  have := size_given h.1.1 fun y e => Nat.succ_le_succ (Nat.add_le_add (size_strand (h.1.2 y e).1) (size_strand (h.1.2 y e).2))
  have := size_entries h.2.1; have := size_entries h.2.2.1; have := size_seats h.2.2.2
  change (code (p.named, p.plain, p.kept, p.spoiled)).size ≤ _
  simp only [size_two]; omega
theorem size_call {z : Counted.Call G} (o : ¬ z.isOra) (t : z.Tidy β) : (code z).size ≤ 2 ^ 45 + 2 * β := by
  have tag (i : Fin 32) : (code i.val).size ≤ 6 := size_le_of_lt (d := 5) i.isLt
  cases z with
  | h | a | tie => exact absurd rfl o
  | look | fall j => exact le_add_right ((Nat.succ_le_succ (Nat.add_le_add (size_le_of_lt (d := 4) (by simp)) (Small.out _))).trans (by decide))
  | abort i | watch i => exact le_add_right ((Nat.succ_le_succ (Nat.add_le_add (size_le_of_lt (d := 4) (by simp)) (size_le_of_lt t))).trans (by decide))
  | start j x l =>
    have := tag 1; have := seat_size j; have := t.1.1; have := size_seats t.2
    change (code ((1 : Fin 32).val, j, x, l)).size ≤ _; simp only [size_two]; omega
  | reply i r p l =>
    have := tag 2; have := size_le_of_lt t.1; have := size_cast t.2.1; have := size_own t.2.2.1; have := size_seats t.2.2.2
    change (code ((2 : Fin 32).val, i, r, p, l)).size ≤ _; simp only [size_two]; omega
  | next i r p l =>
    have := tag 6; have := size_le_of_lt t.1; have := size_cast t.2.1; have := size_own t.2.2.1; have := size_seats t.2.2.2
    change (code ((6 : Fin 32).val, i, r, p, l)).size ≤ _; simp only [size_two]; omega
  | sign i ts y l =>
    have := tag 7; have := size_le_of_lt t.1; have := request_size (x := (ts, y)) t.2.1.1 t.2.1.2; have := t.2.2.1; have := size_seats t.2.2.2
    change (code ((7 : Fin 32).val, i, ts, y, l)).size ≤ _; simp only [size_two] at *; omega
  | fastSign i ts y l =>
    have := tag 28; have := size_le_of_lt t.1; have := request_size (x := (ts, y)) t.2.1.1 t.2.1.2; have := t.2.2.1; have := size_twins t.2.2.2
    change (code ((28 : Fin 32).val, i, ts, y, l)).size ≤ _; simp only [size_two] at *; omega
  | fastNext i r l =>
    have := tag 29; have := size_le_of_lt t.1; have := size_cast t.2.1; have := size_twins t.2.2
    change (code ((29 : Fin 32).val, i, r, l)).size ≤ _; simp only [size_two]; omega
  | peek i r =>
    have := tag 30; have := size_le_of_lt t.1; have := size_cast t.2
    change (code ((30 : Fin 32).val, i, r)).size ≤ _; simp only [size_two]; omega
end Words
theorem parses (k : Kit G) : Parses k := ⟨Words.parsed k, fun _ _ => Words.size_call⟩
end MoulinHelped.Adaptive.Code
