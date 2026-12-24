import Rime.Counted.Proof.Lattice.Log
import Rime.Counted.Proof.Lattice.Try
import Rime.Counted.Proof.Sums.Law
open Cost Rime.Core
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 2100
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Lattice
open Classical Finset Function Common Cost.Val
open Rime
open Rime.Core (Cover Write Kept Try Att State)
open Common (Bytes Mat Vec Fq Out Pair Prog P unif call sample each take w1Encode sampleInBall scale)
open Cost.Data (code)
open Rime.Counted.Library.Tables (Tab Since)
open Rime.Counted.Steering (len hashAt light len_sized)
open Rime.Constants (coin)
variable {E : Library} {δ : ENNReal} {v a : Val} {c c' : Code} {b m m' n B f g A : ℕ} {x : Caps} {φ : Fees} {how : Write} {s : Core.State}

def stateParts (s : Core.State) := (s.set, s.rho, s.A, s.star 0, s.dealt, s.lost, s.atts)
abbrev held (r : _root_.Cost.Rep Cover) : _root_.Cost.Rep Core.State :=
  via stateParts (both r (both exact (both mats (both exact (both (maybe (both exact exact)) (both (sized 2) log))))))
instance {ρ} [h : Ev E v s (via stateParts ρ) c m] : Ev E v (stateParts s) ρ c m := h.as fun _ => id
instance {ρ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈} [h : Ev E v (x₈, x₁, x₂, x₄ 0, x₅, x₆, x₇) ρ c m] :
    Ev E v (⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈⟩ : Core.State) (via stateParts ρ) c m := h.as fun _ => id
instance {r} [h : Ev E v (stateParts s).1 r c m] : Ev E v s.set r c m := h
instance {r} [h : Ev E v (stateParts s).2.1 r c m] : Ev E v s.rho r c m := h
instance {r} [h : Ev E v (stateParts s).2.2.1 r c m] : Ev E v s.A r c m := h
instance {r} [h : Ev E v (stateParts s).2.2.2.1 r c m] : Ev E v (s.star 0) r c m := h
instance {r} [h : Ev E v (stateParts s).2.2.2.2.1 r c m] : Ev E v s.dealt r c m := h
instance {r} [h : Ev E v (stateParts s).2.2.2.2.2.1 r c m] : Ev E v s.lost r c m := h
instance {r} [h : Ev E v (stateParts s).2.2.2.2.2.2 r c m] : Ev E v s.atts r c m := h
def starOf (how : Write) (T rest : Vec 6 Fq) : Vec 6 Fq := match how with | .called => T - rest | _ => T
def na (x : Caps) : ℕ := x.W.qS * x.ρ.K
def Sound (x : Caps) (how : Write) (s : Core.State) : Prop := s.g = none ∧ s.star = starOf how (s.star 0) ∧ s.atts.length ≤ na x
def inner (x : Caps) (how : Write) (a : Val) : _root_.Cost.Rep Core.State := fun s w => Sound x how s ∧ held (cov x how a (writes how * s.atts.length)) s w
def dealing' (s : Core.State) : ℕ := if s.dealt = none then 2000300 else 0
def need (x : Caps) (A : ℕ) (s : Core.State) : ℕ := dealing' s + if s.lost then 0 else (na x - s.atts.length) * A
def after (x : Caps) (how : Write) (a : Val) (A : ℕ) (s : Core.State) (k : ℕ) : _root_.Cost.Rep Core.State := fun s' w => inner x how a s' w ∧ need x A s' + k ≤ need x A s
theorem na_lt (L : Lends E x φ) : na x < 2 ^ 264 := by
  have := L.caps; have := Nat.mul_le_mul_left x.W.qS (row_facts _ L.row).2.2.2.1; unfold na; omega
theorem writes_le : writes how ≤ 8 := by cases how <;> decide
theorem room (L : Lends E x φ) (h : n ≤ na x) : writes how * n + 8 < 2 ^ 300 := by
  have := na_lt L; have := Nat.mul_le_mul (writes_le (how := how)) h; omega

theorem star_made (how) : Made 1000 fun c => ∀ E (z : Vec 6 Fq × Vec 6 Fq) w, both exact exact z w → Ev E w (starOf how z.1 z.2) exact c 1000020 := by
  cases how with
  | called => exact ⟨_, fun E z w h => ((evSubVec (h := ev_fst h.1) (h' := ev_snd' h.2)).as fun _ p => p.1).le (by decide +kernel),
      Sized.out.trans (by decide +kernel)⟩
  | _ => exact ⟨_, fun E z w h => (ev_fst h.1).le (by decide), by decide⟩
def dealing (s : Core.State) (rest y : Vec 6 Fq) : Option (Vec 6 Fq) × Core.State :=
  if s.dealt = none then (some y, { s with dealt := some (y, y + rest) }) else (none, s)
theorem dealing_made : Made 1200 fun c => ∀ E r (z : (Core.State × Vec 6 Fq) × Vec 6 Fq) w, both (both (held r) exact) exact z w →
    Ev E w (dealing z.1.1 z.1.2 z.2) (both exact (held r)) c 1000200 := by
  apply Exists.intro; refine ⟨fun E r z w h => ?_, ?_⟩
  · have : Has _ z w := ⟨h⟩
    have sum : Ev E w (z.2 + z.1.2) exact _ _ := (evAddVec (h := part) (h' := part)).as fun _ p => p.1
    refine Ev.le (Ev.branch (p := z.1.1.dealt = none) Ev.wantCode (fun _ => test_zero)
      (fun g => ((((ev_snd' h.2).tag 1 (y := some z.2) (r' := exact) fun _ p => congrArg _ p).two
        (Ev.want : Ev E w ({ z.1.1 with dealt := some (z.2, z.2 + z.1.2) } : Core.State) (held r) _ _)).as fun _ ⟨_, _, e, p, p'⟩ => by
          rw [dealing, if_pos g, e]; exact ⟨p, p'⟩))
      fun g => (⟨_, _, rfl, by rw [dealing, if_neg g]; exact ⟨rfl, h.1.1⟩, le_rfl⟩ : Ev E w _ _ (.pair (.num 0) (.comp .fst .fst)) 5)) ?_
    decide +kernel
  · exact Sized.out.trans (by decide +kernel)
variable (x) in
theorem deal_made (how) : Made 2400 fun c => ∀ E a A (rest : Vec 6 Fq) (s : Core.State) t, inner x how a s t →
    Ev E (pair (code rest) t) (dealing s rest (s.star rest)) (both exact (after x how a A s (dealing' s))) c (dealing' s + 30) :=
  ⟨_, fun E a A rest s t h => by
    have : Has _ s t := ⟨h.2⟩; have : Has exact rest (code rest) := ⟨rfl⟩
    have H := ((Ev.want : Ev E (pair (code rest) t) (s, rest) (both (held (cov x how a (writes how * s.atts.length))) exact) _ _).two
      ((Ev.want : Ev E _ (s.star 0, rest) _ _ _).comp (star_made how |>.spec E _))).comp fun _ ⟨u, u', e, p, p'⟩ =>
        dealing_made.spec E _ ((s, rest), s.star rest) _ (by subst e; exact ⟨p, by rw [h.1.2.1]; exact p'⟩)
    refine Ev.le (Ev.branch (p := s.dealt = none) (m' := dealing' s + 3) (m'' := dealing' s + 3) (c'' := .pair (.num 0) .snd) Ev.wantCode
      (fun _ => test_zero) (fun g => (H.as fun _ p => ⟨p.1, ?_⟩).le (by rw [dealing', if_pos g]; decide +kernel)) fun g =>
        ⟨_, _, rfl, ?_, Nat.le_add_left 3 _⟩) (by omega)
    · rw [dealing, if_neg g, dealing', if_neg g]; exact ⟨rfl, h, le_rfl⟩
    · rw [dealing, if_pos g] at p ⊢
      exact ⟨⟨h.1, p.2⟩, by simp only [need, dealing', g, reduceCtorEq, if_true, if_false]; omega⟩, Sized.out.trans (by decide +kernel)⟩
def peeking (s : Core.State) (n i : ℕ) : Option (Bool × Option Pair) × Core.State := ((peek s.atts n i).1, { s with atts := (peek s.atts n i).2 })
theorem peek_eq {F m} (n i) : Core.answer F m (.peek n i) s = pure (peeking s n i) := by
  unfold peeking peek; simp only [Core.answer]
  cases s.atts[n]? with
  | none => rfl
  | some t => simp only [Option.elim]; by_cases q : t.pick.isSome ∧ i < t.coins.length <;> simp only [q, if_true, if_false, and_self]; rfl
theorem peek_length (l n i) : (peek l n i).2.length = l.length := by
  unfold peek; cases l[n]? with
  | none => rfl
  | some t => simp only [Option.elim]; split_ifs <;> simp
variable (x) in
theorem peeking_made (how) : Made 1500 fun c => ∀ E a A (z : ℕ × ℕ) (s : Core.State) p t, both cnt (upto 5) z p → inner x how a s t →
    Ev E (pair p t) (peeking s z.1 z.2) (both peekReply (after x how a A s 0)) c 18700 :=
  ⟨_, fun E a A z s p t hp h => by
    have : Has _ s t := ⟨h.2⟩; have : Has _ z p := ⟨hp⟩
    refine ((((Ev.want : Ev E (pair p t) (s.atts, z) _ _ _).comp (peek_made.spec E _)).keep (y := peeking s z.1 z.2)
      (r' := both peekReply (held (cov x how a (writes how * s.atts.length)))) fun u q => by
        have : Has _ _ u := ⟨q⟩; unfold peeking; generalize peek s.atts z.1 z.2 = y at *; exact Ev.want).as fun _ q => ⟨q.1, ⟨⟨h.1.1, h.1.2.1, ?_⟩, ?_⟩, ?_⟩).le
      (by decide +kernel)
    · exact (peek_length ..).trans_le h.1.2.2
    · simp only [peeking, peek_length]; exact q.2
    · simp only [peeking, need, dealing', peek_length]; rfl, Sized.out.trans (by decide +kernel)⟩

abbrev drawReply : _root_.Cost.Rep (Option (High × Option Pick)) := coded fun r => ∀ y ∈ r, ∀ p ∈ y.2, Fine p
def closing (how : Write) (s : Core.State) (mu : Dig) (coins : List Bool) (r : Option Raw) : Option (High × Option Pick) × Core.State :=
  r.elim (none, { s with lost := true }) fun r => (some (cellOf r.1.1, r.1.2.1),
    { s with atts := s.atts ++ [⟨mu, r.1.2.1, coins, r.1.2.2, ∅⟩], set := store how r.2.1 r.2.2 })
variable (x) in
theorem closing_made (how) : Made (typedText + 2800) fun c => Used how → ∀ E φ [Lends E x φ] a A (s : Core.State) (z : Dig × List Bool) r t p w,
    z.2 ≠ [] → ¬ s.lost → s.atts.length < na x → inner x how a s t → both exact (many (sized 2) 5) z p →
    maybe (raw (cov x how a (writes how * s.atts.length))) r w →
    Ev E (pair (pair t p) w) (closing how s z.1 z.2 r) (both drawReply (after x how a A s A)) c (storeSteps how + 603000) := by
  apply Exists.intro; refine ⟨fun U E φ L a A s z r t p w ne nl lt h hp hw => ?_, ?_⟩
  · have : Has _ s t := ⟨h.2⟩; have : Has _ z p := ⟨hp⟩
    have cr : dealing' s + (na x - (s.atts.length + 1)) * A + A ≤ need x A s := by
      rw [need, if_neg nl, Nat.add_assoc, ← Nat.succ_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have := na_lt L
    refine Ev.le (Ev.caseOption (closing how s z.1 z.2) (ev_snd hw)
      ((Ev.want : Ev E _ ((none : Option (High × Option Pick)), ({ s with lost := true } : Core.State)) (both (maybe never) (held (cov x how a (writes how * s.atts.length)))) _ _).as
        fun _ q => ⟨⟨q.1, nofun⟩, ⟨h.1, q.2⟩, (show dealing' s + 0 + A ≤ _ by omega)⟩) fun y =>
      have h₁ := (((evHigh (h := part (x := y.a.1.1))).two ((Ev.want : Ev E (pair (pair (pair t p) w) y.w) y.a.1.2.1 _ _ _).comp
        (opt_made.spec E _ _ _))).tag 1 (r' := drawReply) (y := some (cellOf y.a.1.1, y.a.1.2.1))
        fun _ ⟨_, _, e, q, q'⟩ => ⟨by rw [e, q.1, q'.1]; rfl, fun _ u => Option.some.inj u ▸ q'.2⟩)
      have : Ev E (pair (pair (pair t p) w) y.w) (store how y.a.2.1 y.a.2.2) _ _ _ :=
        (Ev.want : Ev E _ y.a.2 _ _ _).comp fun u => (store_made x how).spec U E φ a _ _ u (room (how := how) L h.1.2.2)
      have : Ev E (pair (pair (pair t p) w) y.w) (s.atts ++ [⟨z.1, y.a.1.2.1, z.2, y.a.1.2.2, ∅⟩]) log _ _ :=
        (Ev.want : Ev E _ (s.atts, z.1, (⟨z.1, y.a.1.2.1, z.2, y.a.1.2.2, ∅⟩ : Att)) _ _ _).comp fun u => append_made.spec E _ u (show s.atts.length < _ by omega)
          (fun q => notMem_empty _ (q 0 (List.length_pos_iff.2 ne)).1) rfl
      (h₁.two (Ev.want : Ev E _ ({ s with atts := s.atts ++ [⟨z.1, y.a.1.2.1, z.2, y.a.1.2.2, ∅⟩], set := store how y.a.2.1 y.a.2.2 } : Core.State)
        (held (cov x how a (writes how * s.atts.length + writes how))) _ _)).as fun _ ⟨_, _, e, q, q'⟩ => e ▸ ⟨q, ⟨⟨h.1.1, h.1.2.1,
          List.length_append.trans_le lt⟩, by simp only [closing, Option.elim, List.length_append, List.length_singleton, Nat.mul_succ]; exact q'⟩, by
          simp only [closing, Option.elim, need, if_neg nl, List.length_append, List.length_singleton] at cr ⊢; exact cr⟩) ?_
    simp only [Nat.size_one]; omega
  · exact Sized.out.trans (by norm_num [size_log]; omega)
theorem ev_succ {i : Fin 5} (h : Ev E v i exact c m) : Up E v (i + 1) 5 (ap .add c (.num 1)) (m + 9) :=
  ⟨(h.op .add (k := 5) (ev_num 1 2) fun _ _ p p' => by
    rw [p, p'.1]; exact ⟨⟨rfl, i.isLt⟩, Nat.succ_le_succ (Nat.succ_le_succ (Nat.size_le.2 (i.isLt.trans (by decide))))⟩).le (by omega)⟩
instance {l : List Bool} [h : Ev E v (∀ y ∈ l, y = true) (sized b) c m] : Ev E v (l.all id) (sized 2) c m := h.bool (by simp)
def drawn (how : Write) (s : Core.State) (y : Scene x) : P (Option (High × Option Pick) × Core.State) :=
  sample (each (y.2.2.2.2.2.2.1 + 1) fun _ => coin (1 / Core.rowM x.ρ)) >>= fun cs => pure (List.ofFn cs) >>= fun coins =>
  attempt how y (coins.all id) s.set >>= fun r => pure (closing how s y.2.2.2.1 coins r)
variable (x) in
theorem drawn_made (how) : Made (typedText + 63700) fun c => Used how → ∀ E φ [Lends E x φ] δ [Gauss E x δ φ] B f g a A (s : Core.State) y t u,
    ¬ s.lost → s.atts.length < na x →
    inner x how a s t → scene y u → _root_.Cost.Ex E δ (hashAt (B + 2 ^ 13) f g) (pair t u) (drawn (x := x) how s y)
      (both drawReply (after x how a A s A)) c (storeSteps how + 670500 +
        (x.tries * (trySteps + 2816 * φ.γ + 9 * f + 3474 * g + asked how f g) + (steerSteps + pickSteps + 440400 + 8 * f + 3088 * g + asked how f g))) :=
  ⟨_, fun U E φ L δ _ B f g a A s y t u nl lt h hu => by
    have : Has _ s t := ⟨h.2⟩; have : Has _ y u := ⟨hu⟩
    have : Up E (pair t u) (y.2.2.2.2.2.2.1 + 1) 5 _ _ := ev_succ part
    unfold drawn
    refine upTo' (nxt (r := table (sized 2)) inferInstance fun cs =>
      have : Up E (pair (pair t u) cs.w) (y.2.2.2.2.2.2.1 + 1) 5 _ _ := ⟨this.ev.inRound⟩
      nxt (r := fun l w => many (sized 2) 5 l w ∧ l ≠ []) (Ex.pure (h := Ev.want.as fun _ q => ⟨q, by simp⟩)) fun l =>
      have : Has _ l.a l.w := ⟨l.ok.1⟩
      nxt (from2 (Ev.want : Ev E _ (y, l.a.all id) (both scene (sized 2)) _ _) Ev.want fun p p' q q' =>
        ((attempt_made x how).spec U E φ δ B f g a _ y _ s.set p.fst p.snd p' (room L h.1.2.2) q.1 q.2 q').after
          (c' := .pair (.pair (.comp .fst .fst) (.comp .snd .fst)) .snd) rfl) fun r =>
      Ex.pure (h := Ev.via ((show Ev E (pair (pair (pair (pair t u) cs.w) l.w) r.w) s (inner x how a) (.comp .fst (.comp .fst (.comp .fst .fst))) 7 from ⟨_, _, rfl, h, le_rfl⟩).two
        (Ev.want : Ev E _ (y.2.2.2.1, l.a) (both exact (many (sized 2) 5)) _ _)) (ev_snd r.ok) fun _ w ⟨t', p, e, q, q'⟩ q'' =>
          e ▸ (closing_made x how).spec U E φ a A s (y.2.2.2.1, l.a) r.a t' p w l.ok.2 nl lt q q' q'')) ?_
    norm_num [wd_eq, size_log]; omega, Sized.out.trans (by norm_num [size_log])⟩
end Rime.Counted.Lattice
