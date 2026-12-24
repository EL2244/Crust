import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemRingState
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.AnswerChunk
/-! # The solver's answers to the safe and to logged queries -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell)
open Counted.Kem (Asked)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open MoulinMajority.Adaptive.Code (table.put table.get)
open scoped ENNReal
variable {G : Setup} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c₀ c₁ c₂ c₃ : Code} {a b j q m m₀ m₁ m₂ m₃ β π f f' f'' : ℕ} {s : Keys G}
  (k : Kit G) (p : Party G × Party G)

abbrev Out := Prog (ManyKeys.Ask Unit ⊕ Bool × UniformCell) (Two Asked Cells)
def reads (i : Bool) (s : Keys G) (d : List (Party G × Bytes)) (x : PairPoint) : Out (Stream × Keys G) :=
  (fun u => (u, { s.1 with tried := d }, s.2.1, x :: s.2.2.1, false)) <$> ringOut i (.inr x)
def sends (s : Keys G) (g h : Party G) : Out (Bytes × Bytes × Bytes) :=
  if (g, h) = p then .ask (.inl (.enc ())) fun r => .ret (r.elim ([], [], []) fun r => (r.1, List.ofFn r.2, []))
  else Ring.encaps k (if h = p.2 then s.2.1 else (k.K.gen (s.1.seeds h)).1) none
def opens (s : Keys G) (h : Party G) (ct : Bytes) : Out Bytes :=
  if h = p.2 then .ask (.inl (.dec () ct)) fun r => .ret (List.ofFn (r.getD 0)) else pure (s.1.decaps k h ct)
section
variable {k p} (e : s.2.2.2 = false) {i : Bool} {h : Party G} {y : Bytes}
include e
theorem host_ask {key} : (ringM k p).host (i, .ask key y) s = reads i s s.1.tried (s.1.point true key y) := by
  dsimp only [toKem]; rw [if_neg (by simp [e])]; rfl
theorem host_mine {n} : (ringM k p).host (i, .mine n y) s = reads i s s.1.tried (s.1.under true n y) := by
  dsimp only [toKem]; rw [if_neg (by simp [e])]; rfl
theorem host_theirs {ct} : (ringM k p).host (i, .theirs h ct y) s = (gotBy s.1.made (h, ct)).elim
    (opens k p s h ct >>= fun key => reads i s (s.1.tried ++ [(h, ct)]) (s.1.point true key y)) fun n => reads i s s.1.tried (s.1.under true n y) := by
  dsimp only [toKem, Ring.step, gotBy]; rw [if_neg (by simp [e])]
  simp only [true_and]
  cases List.findIdx? _ s.1.made
  · dsimp only [Option.elim, opens]; split_ifs <;> rfl
  · rfl
theorem host_enc {g} : (ringM k p).host (i, .enc g h none) s = if s.1.May k g h then (fun y => (some (y.1, s.1.made.length),
    { s.1 with made := s.1.made ++ [⟨g, h, y.1, y.2.1, y.2.2⟩] }, s.2.1, s.2.2.1, false)) <$> sends k p s g h else pure (none, s) := by
  obtain ⟨r, y, l, _⟩ := s; cases e
  dsimp only [toKem, Ring.step, sends]; rw [if_neg (by simp)]
  split_ifs <;> rfl
theorem host_fall (o : ¬ (h = p.1 ∨ h = p.2)) : (ringM k p).host (i, .fall h) s =
    pure ((s.1.seeds h, fun n => (s.1.made[n]?.filter (·.sender = h)).elim [] (·.coins)), fallen s.1 h, s.2.1, s.2.2.1, false) := by
  dsimp only [toKem]; rw [if_neg (by simpa [e] using o)]
  show Prog.ret _ = Prog.ret _; unfold fallen Ends; congr!
end
variable {k p}
theorem ex_reads {i : Bool} {x : PairPoint} {y d} (h : Ev E v s (keys j q) c m) (e : s.2.2.2 = false) (o : x.2 = y) (h₀ : Ev E v i (sized 2) c₀ m₀)
    (h₁ : Ev E v x.1 (either (sized a) cnt) c₁ m₁) (h₂ : Ev E v (ends y) tailR c₂ m₂) (h₃ : Ev E v y (sized b) c₃ m₃)
    (l : max a 301 + b + 11 ≤ if i then 2 ^ 15 else big β + 2 ^ 13) : Cost.Ex E δ (low β f f' f'') v (reads i s d x)
      (Cost.both (if i then stream else heads) (keys (j + 1) (q + final))) (.comp read_made.code (.pair (.pair (.pair c c₁) c₂) (.pair c₀ c₃)))
      (m + m₀ + m₁ + m₂ + m₃ + 10 * a + b + (if i then f' else f'') + 1100) :=
  exLe (Ex.from (((h.two h₁).two h₂).two (h₀.two h₃)) fun _ ⟨_, _, e₀, ⟨_, _, e₁, ⟨_, _, e₂, g, g₁⟩, g₂⟩, _, _, e₃, g₀, g₃⟩ =>
    e₀ ▸ e₁ ▸ e₂ ▸ e₃ ▸ read_made.spec E δ β f f' f'' G a b j q s i x d _ _ _ _ _ g e g₀ g₁ (o ▸ g₂) (o ▸ g₃) l) (by omega)
theorem ev_ends {y : Bytes} (h : Ev E v y (sized b) c m) : Ev E v (ends y) tailR (.comp ends_made.code c) (m + (17 * b + b / 16 + 2 ^ 11) + 1) :=
  h.comp (ends_made.spec E b y)
theorem ev_under {n : ℕ} {y : Bytes} (h : Ev E v s (keys j q) c m) (h₀ : Ev E v n cnt c₀ m₀) (h₁ : Ev E v (ends y) tailR c₁ m₁) :
    Ev E v (s.1.under true n y).1 (either (sized 258) cnt) (.comp under_made.code (.pair (.pair c c₀) c₁)) (m + m₀ + 1 + m₁ + 1 + 54000 + 1) :=
  ((h.two h₀).two h₁).comp fun _ ⟨_, _, e, ⟨_, _, e', g, g₀⟩, g₁⟩ => e ▸ e' ▸ under_made.spec E G j q s n y _ _ _ g g₀ g₁
theorem under_snd (r : Ring G) (n y) : (r.under true n y).2 = y := by unfold Ring.under; split_ifs <;> rfl
theorem ex_game {x : ManyKeys.Ask Unit} (h : Ev E v x (sized b) c m) (l : b ≤ 2 ^ 14 + 8) :
    Cost.Ex E δ (low β f f' f'') v (call (.inl x)) (sized (α := x.Reply) (2 ^ 14)) (.comp .ask (.pair (.num 0) c)) (m + f + 2 ^ 15) :=
  exLe (asked (J := low β f f' f'') (x := .inl x) (s := 2 ^ 14 + 10) (f := f) (evPair (ev_num 0 1) h) fun _ g => by
    obtain ⟨_, _, -, u, -⟩ := h.out
    exact ⟨⟨_, congrArg _ g.1, rfl, (u.1 ▸ u.2).trans l⟩, g.2.trans (by omega), le_rfl⟩) (by omega)
theorem ex_keep {Q α γ : Type} {R : Q → Type} {J : Port Q R} {x : α} {r : Rep α} {p : Prog Q R γ} {r' : Rep γ} (h : Ev E v x r c m)
    (h' : ∀ u, r x u → Cost.Ex E δ J (pair v u) p r' c₀ m₀) : Cost.Ex E δ J v p r' (.comp c₀ (.pair .id c)) (m + m₀ + 3) :=
  exLe (Ex.from ((ev_id (r := fun (_ : Unit) u => u = v) (x := ()) rfl).two h) fun _ ⟨_, u, e, g, g'⟩ => e ▸ g ▸ h' u g') (by omega)
theorem ex_elim {Q α γ : Type} {R : Q → Type} {J : Port Q R} {o : Option α} {r : Rep α} {p : Prog Q R γ} {p' : α → Prog Q R γ} {r' : Rep γ}
    (h : Ev E v o (maybe r) c m) (h₀ : Cost.Ex E δ J v p r' c₀ m₀) (h₁ : ∀ z : Held r, Cost.Ex E δ J (pair v z.w) (p' z.a) r' c₁ m₁) :
    Cost.Ex E δ J v (o.elim p p') r' (orElse c c₁ c₀) (m + max m₀ m₁ + 11) := Ex.caseOption (·.elim p p') h h₀ h₁
theorem ev_no : Ev E v false (sized 2) (.num 0) 1 := inferInstance
theorem ev_arg {α : Type} {x : α} {r : Rep α} {t : Val} (i : ℕ) (h : r x (place i v)) : Ev E (pair v t) x r (.comp (placeCode i) .fst) (2 * i + 3) :=
  (ev_part i).as fun _ g => g ▸ h
/-- What a call may cost, with the credit that it adds. -/
def Plays (k : Kit G) (p : Party G × Party G) (P : RingCall G → Prop) (g : Code) : Prop := ∀ E β π [Lends E G k β π] δ f f' f'' j q i x (s : Keys G) v t,
  P x → ringCall β (i, x) v → keys j q s t → s.2.2.2 = false → ¬ (x = .fall p.1 ∨ x = .fall p.2) → j < 2 ^ 290 →
  ∃ n n', Cost.Ex E δ (low β f f' f'') (pair v t) ((ringM k p).host (i, x) s) (Cost.both (ringReply (i, x)) (keys (j + 1) n')) g n ∧
    n + n' + 2 ^ 12 ≤ (if i then 2 ^ 30 + f' else 2 ^ 33 + 2 ^ 8 * π + f + f'') + q
variable (k p)
theorem ask_made : Made 1500 (Plays k p (· matches .ask ..)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f f' f'' j q i x s v t P h h' e _ l => ?_, ?_⟩
  · rcases x with ⟨key, y⟩ | ⟨g, o, _⟩ | ⟨n, y⟩ | ⟨o, ct, y⟩ | o <;> cases P
    obtain ⟨rfl, o⟩ := h
    have := L.large
    have Y : Ev E (pair (tuple [num 1, code i, code key, code y]) t) y (sized (code y).size) _ _ := ev_arg 3 ⟨rfl, le_rfl⟩
    have I : Ev E (pair (tuple [num 1, code i, code key, code y]) t) i (sized 2) _ _ := ev_arg 1 ⟨rfl, Small.out i⟩
    have K : Ev E (pair (tuple [num 1, code i, code key, code y]) t) key (sized (code key).size) _ _ := ev_arg 2 ⟨rfl, le_rfl⟩
    refine' ⟨_, _, host_ask e ▸ ex_keep (ev_ends Y) fun u g => ex_reads (Ev.soFar h') e rfl I.inRound (ev_point (Ev.soFar h') K.inRound (ev_snd g)) (ev_snd g) Y.inRound ?ga, ?gb⟩
    all_goals cases i <;> simp only [long, big, final, Bool.false_eq_true, if_false, if_true] at o ⊢ <;> omega
  · exact Sized.out.trans (by decide +kernel)
theorem mine_made : Made 2000 (Plays k p (· matches .mine ..)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f f' f'' j q i x s v t P h h' e _ l => ?_, ?_⟩
  · rcases x with ⟨key, y⟩ | ⟨g, o, _⟩ | ⟨n, y⟩ | ⟨o, ct, y⟩ | o <;> cases P
    obtain ⟨a, c, rfl, h₀, h₁, rfl⟩ := h
    have := L.large
    have Y : Ev E (pair (tuple [num 3, a, c]) t) y (sized (long β false)) _ _ := ev_arg 2 h₁
    refine' ⟨_, _, host_mine e ▸ ex_keep (ev_ends Y) fun u g => ex_reads (Ev.soFar h') e (under_snd ..) ev_no
      (ev_under (Ev.soFar h') (ev_arg 1 h₀).inRound (ev_snd g)) (ev_snd g) Y.inRound ?ga, ?gb⟩
    all_goals simp only [long, big, final, Bool.false_eq_true, if_false, if_true]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem theirs_made : Made 5000 (Plays k p (· matches .theirs ..)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f f' f'' j q i x s v t P h h' e _ l => ?_, ?_⟩
  · rcases x with ⟨key, y⟩ | ⟨g, o, _⟩ | ⟨n, y⟩ | ⟨o, ct, y⟩ | o <;> cases P
    obtain ⟨a, c, rfl, h₀, h₁, rfl⟩ := h
    have := L.large
    have Y : Ev E (pair (tuple [num 4, code o, a, c]) t) y (sized (long β false)) _ _ := ev_arg 3 h₁
    have O : Ev E (pair (tuple [num 4, code o, a, c]) t) o seat _ _ := ev_arg 1 (seat_sized (E := E) o)
    have C : Ev E (pair (tuple [num 4, code o, a, c]) t) ct (sized (2 ^ 14)) _ _ := ev_arg 2 h₀
    have T : Ev E (pair (tuple [num 4, code o, a, c]) t) s (keys j q) _ _ := ev_snd h'
    have S := table.get (ev_seeds T) O
    have P := (seat_made p.2).spec E (pair (tuple [num 4, code o, a, c]) t)
    have D : Cost.Ex E δ (low β f f' f'') (pair (tuple [num 4, code o, a, c]) t) (opens k p s o ct) (sized 258) _ _ :=
      exIte (Ev.want (e := o = p.2) (r := sized 2))
        (fun _ => onAsk (ex_game (x := .dec () ct) ((evPair (ev_num 2 3) C).as fun _ => id) (by omega)) fun z => exRet (Ev.caseOption (r := sized 258)
          (fun r : Option Coins => List.ofFn (r.getD 0)) ((ev_snd z.ok).as fun _ u => Sub.out (r := maybe (sized (2 ^ 14))) _ _ (Sub.out (r := sized (2 ^ 14)) _ _ u))
          (evCode (e := List.ofFn (0 : Coins))) fun y => (ev_snd y.ok).as fun _ => id))
        fun _ => exPure ((ev_dec (y := (k.K.gen (s.1.seeds o)).2) (ev_key (b := 2 ^ 17) Ev.want (L.short _).2) C).as fun _ => id)
    refine' ⟨_, _, exAs _ (host_theirs e) (ex_keep (ev_ends Y) fun u g => ex_elim (table.get ((ev_made T).place 4 fun _ g => g.2.2.2.2.1) (evPair O C)).inRound
      (exBind (D.after (c' := .fst) rfl) fun z => ex_reads T.inRound.inRound e rfl ev_no
        (ev_point T.inRound.inRound (ev_snd z.ok) (Ev.soFar g)) (Ev.soFar g) Y.inRound.inRound ?ga)
      fun z => exLe (n' := long β false + f'' + 2 ^ 17) (ex_reads T.inRound.inRound e (under_snd ..) ev_no
        (ev_under T.inRound.inRound (ev_snd z.ok) (Ev.soFar g)) (Ev.soFar g) Y.inRound.inRound ?gb) ?gc), ?gd⟩
    all_goals simp only [long, big, final, Bool.false_eq_true, if_false, if_true, wd_eq, size_lit]; norm_num; omega
  · exact Sized.out.trans (by decide +kernel)
theorem enc_made : Made 5000 (Plays k p (· matches .enc ..)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f f' f'' j q i x s v t P h h' e _ l => ?_, ?_⟩
  · rcases x with ⟨key, y⟩ | ⟨g, o, _⟩ | ⟨n, y⟩ | ⟨o, ct, y⟩ | o <;> cases P
    obtain ⟨rfl, rfl, rfl⟩ := h
    have A : Ev E (pair (tuple [num 2, code g, code o]) t) g seat _ _ := ev_arg 1 (seat_sized (E := E) g)
    have B : Ev E (pair (tuple [num 2, code g, code o]) t) o seat _ _ := ev_arg 2 (seat_sized (E := E) o)
    have T : Ev E (pair (tuple [num 2, code g, code o]) t) s (keys j q) _ _ := ev_snd h'
    have S := table.get (ev_seeds T) B
    have P₁ := (seat_made p.1).spec E (pair (tuple [num 2, code g, code o]) t)
    have P₂ := (seat_made p.2).spec E (pair (tuple [num 2, code g, code o]) t)
    have D : Ev E (pair (tuple [num 2, code g, code o]) t) s.1.down asSet _ _ := T.place 2 fun _ g => g.2.2.2.1
    have N := table.get ((ev_made T).place 3 fun _ g => g.2.2.2.1) (evPair A B)
    have R : Ev E (pair (tuple [num 2, code g, code o]) t) k.r (sized 257) _ _ := Counted.Programs.evEnd.comp fun _ e => e ▸ L.cap
    have I : Ev E (pair (tuple [num 2, code g, code o]) t) ((g, o) ∈ k.pairs) (sized 2) _ _ := (evPair A B).comp fun _ e => e.1 ▸ L.paired g o
    have K : Ev E (pair (tuple [num 2, code g, code o]) t) (if o = p.2 then s.2.1 else (k.K.gen (s.1.seeds o)).1) (sized 32770) _ _ :=
      evIte (Ev.want (e := o = p.2) (r := sized 2)) (fun _ => T.comp (c' := .comp .snd .fst) (m' := 3) fun _ q => ⟨_, _, rfl, q.2.1.2, le_rfl⟩)
        fun _ => ev_key (b := 2 ^ 17) Ev.want (L.short _).1
    have X : Cost.Ex E δ (low β f f' f'') (pair (tuple [num 2, code g, code o]) t) (sends k p s g o)
        (Cost.both (sized (2 ^ 14)) (Cost.both (sized 258) (sized 258))) _ _ :=
      exIte ((Ev.want (e := g = p.1 ∧ o = p.2) (r := sized 2)).test (Prod.ext_iff (x := (g, o))).symm)
        (fun _ => onAsk (ex_game (x := .enc ()) ((evPair (ev_num 1 2) (ev_num 0 1)).as fun _ => id) (by omega)) fun z => exRet (Ev.caseOption
          (r := Cost.both (sized (2 ^ 14)) (sized 258)) (fun r : Option (Bytes × Coins) => r.elim (([], [], []) : Bytes × Bytes × Bytes) fun r => (r.1, List.ofFn r.2, []))
          ((ev_snd z.ok).as fun _ u => Sub.out (r := maybe (Cost.both (sized (2 ^ 14)) (sized (2 ^ 14)))) _ _
            (Sub.out (r := maybe (sized (2 ^ 14))) _ _ (Sub.out (r := sized (2 ^ 14)) _ _ u)))
          (evBoth (evCode (e := ([] : Bytes))) (evBoth (evCode (e := ([] : Bytes))) (evCode (e := ([] : Bytes)))))
          fun y => evBoth (evCode (e := y.a.1)) (evBoth (evCode (e := List.ofFn y.a.2)) (evCode (e := ([] : Bytes))))))
        fun _ => exMap ((bytes_fixed 32).spec E δ _ _ _ _) fun z => Ev.keep (ev_enc K.inRound (ev_snd z.ok) le_rfl) fun u y =>
          evBoth (⟨_, _, rfl, by rw [y.1]; exact ⟨rfl, (le_pair (y.1 ▸ y.2)).1⟩, le_rfl⟩ : Ev E _ _ _ (.comp .fst .snd) 3)
            (evBoth (⟨_, _, rfl, by rw [y.1]; exact ⟨rfl, Small.out (α := Coins) _⟩, le_rfl⟩ : Ev E _ _ _ (.comp .snd .snd) 3) ((Ev.soFar z.ok).as fun _ => id))
    refine' ⟨_, q + 2 * visit, exAs _ (host_enc e) (exIte ((Ev.want (e := (g, o) ∈ k.pairs ∧ k.host o = o ∧ ¬ g ∈ s.1.down ∧ ¬ o ∈ s.1.down ∧
      sentTo s.1.made (g, o) < k.r) (r := sized 2)).test Iff.rfl) (fun d => exMap X fun z => evBoth
        (have := ((ev_made T).place 0 fun _ g => g.1).inRound (s := z.w); Ev.want (r := maybe (Cost.both (sized (2 ^ 14)) cnt))) (Adaptive.Code.use2 T.inRound
          (evBoth A.inRound (evBoth B.inRound (ev_snd z.ok))) fun _ _ a a' => push_made.spec E G j q s ⟨g, o, z.a.1, z.a.2.1, z.a.2.2⟩ _ _ a e a'
            (by omega) d.2.2.1 d.2.2.2.1))
      fun _ => exPure (evBoth (Ev.want (r := maybe (Cost.both (sized (2 ^ 14)) cnt))) (T.as fun _ a => a.mono (Nat.le_succ j) (Nat.le_add_right ..)))), ?gd⟩
    simp only [visit, Bool.false_eq_true, if_false, wd_eq, size_lit]; norm_num; omega
  · exact Sized.out.trans (by decide +kernel)
theorem falls_made : Made 1000 (Plays k p (· matches .fall ..)) := by
  apply Exists.intro; refine ⟨fun E β π L δ f f' f'' j q i x s v t P h h' e d l => ?_, ?_⟩
  · rcases x with ⟨key, y⟩ | ⟨g, o, _⟩ | ⟨n, y⟩ | ⟨o, ct, y⟩ | o <;> cases P
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨n, a, b⟩ := fall_made.spec E G j q s o t _ h' e (seat_sized (E := E) o) l
    refine ⟨_, q - n, host_fall e (by simpa using d) ▸ exPure (evAfter (c' := .pair .snd (.comp (placeCode 1) .fst))
      (b.as fun _ u => And.intro u.1 (u.2.mono (Nat.le_succ j) le_rfl)) rfl), ?_⟩
    simp only [if_true]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Solver
