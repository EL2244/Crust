import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemRingRep
import MoulinMajority.Counted.Proof.Programs.TopPartRefuse
/-! # The first and the last step of the solver, and its replies once it has stopped -/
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
open Query (var_place)
open MoulinMajority.Counted.Programs (lower ev_lower_fits)
open MoulinMajority.Counted.Programs.Part (blank blank_code size_blank count_zero)
variable {G : Setup} {E : Library} {v w : Val} {c : Code} {m : ℕ}

/-! ## The last step -/
/-- A point with the key e met the secret of the encapsulation A from the side, where A and B made the two ciphertexts of its input. -/
def meets (p : Party G × Party G) (cap : ℕ → Option (Cap G)) (e : Bytes ⊕ ℕ) (A B : Option ℕ) : Prop := A.elim False fun n => (cap n).elim False fun x =>
  (x.1 = p.1 ∧ x.2.1 = p.2) ∧ e.elim (· = x.2.2.2) fun i =>
    if i = n then B.elim False fun n' => ¬ n' = n ∧ (cap n').elim False (·.2.2.2 = x.2.2.2) else (cap i).elim [] (·.2.2.2) = x.2.2.2
theorem withCt_eq {l : List (Capsule G)} (d : (l.map (·.ct)).Nodup) {y n} : withCt l y = some n ↔ ∃ x ∈ l[n]?, x.ct = y := by
  rw [withCt, List.findIdx?_eq_some_iff_getElem]
  refine ⟨fun ⟨h, e, _⟩ => ⟨_, List.getElem?_eq_getElem h, of_decide_eq_true e⟩, fun ⟨x, q, e⟩ => ?_⟩
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 q
  refine ⟨h, decide_eq_true e, fun i l' g => l'.ne ?_⟩
  exact (List.Nodup.getElem_inj_iff d (hi := by simp; omega) (hj := by simpa using h)).1 (by simpa [e] using g)
theorem meets_iff {r : Ring G} (d : (r.made.map (·.ct)).Nodup) (s : ∀ x ∈ r.made, x.key.length ≤ 32) (p) (z : Bytes ⊕ ℕ) (t t' : Bytes) :
    meets p (capAt r.made) (z.map (·.take 33) id) (withCt r.made t) (withCt r.made t') ↔ ∃ n, ∃ x ∈ r.made[n]?, (x.sender, x.host) = p ∧ x.ct = t ∧
      if z = .inr n then ∃ n' ≠ n, ∃ x' ∈ r.made[n']?, x'.ct = t' ∧ x'.key = x.key else z.elim id (r.made[·]?.elim [] (·.key)) = x.key := by
  have one {y} {P : ℕ → Prop} : (withCt r.made y).elim False P ↔ ∃ n, (∃ x ∈ r.made[n]?, x.ct = y) ∧ P n := by
    simp only [← withCt_eq d]; cases withCt r.made y <;> simp
  have cap {n} {P : Cap G → Prop} : (capAt r.made n).elim False P ↔ ∃ x ∈ r.made[n]?, P (x.sender, x.host, x.ct, x.key) := by
    unfold capAt; cases r.made[n]? <;> simp
  simp only [meets, one, cap]
  refine exists_congr fun n => ?_
  cases e : r.made[n]? with
  | none => simp
  | some x =>
    have := s x (List.mem_of_getElem? e)
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Prod.ext_iff, and_left_comm (a := x.ct = t)]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rcases z with key | i
    · simp only [Sum.map_inl, Sum.elim_inl, reduceCtorEq, if_false, id]
      exact ⟨fun g => by rw [← g, List.take_of_length_le]; have := congrArg List.length g; simp at this; omega,
        fun g => by rw [g, List.take_of_length_le (by omega)]⟩
    · simp only [Sum.map_inr, Sum.elim_inr, id, Sum.inr.injEq]
      split_ifs
      · exact exists_congr fun n' => by cases r.made[n']? <;> simp [and_left_comm]
      · unfold capAt; cases r.made[i]? <;> rfl
theorem met_iff {r : Ring G} {l : List PairPoint} (d : (r.made.map (·.ct)).Nodup) (s : ∀ x ∈ r.made, x.key.length ≤ 32) (p) :
    (∃ e ∈ l.map entry, meets p (capAt r.made) e.1 (withCt r.made e.2.1) (withCt r.made e.2.2) ∨
      meets p (capAt r.made) e.1 (withCt r.made e.2.2) (withCt r.made e.2.1)) ↔ ∃ n, (∃ x ∈ r.made[n]?, (x.sender, x.host) = p) ∧ r.Met l n := by
  have apart {n n' x x'} (e : x ∈ r.made[n]?) (e' : x' ∈ r.made[n']?) (g : x'.ct = x.ct) : n' = n :=
    Option.some.inj (((withCt_eq d).2 ⟨_, e', g⟩).symm.trans ((withCt_eq d).2 ⟨_, e, rfl⟩))
  simp only [List.mem_map, exists_exists_and_eq_and, entry, meets_iff d s, ends, Ring.Met, tails, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨z, m, ⟨n, x, e, q, t, g⟩ | ⟨n, x, e, q, t, g⟩⟩
    all_goals
      refine ⟨n, ⟨x, e, q⟩, x, e, z, m, by simp [t], ?_⟩
      split_ifs at g ⊢
      exacts [let ⟨n', a, x', b, t', k⟩ := g; ⟨n', a, x', b, by simp [t'], k⟩, g]
  · rintro ⟨n, ⟨x, e, q⟩, _, e', z, m, t, g⟩
    obtain rfl := Option.mem_unique e' e
    refine ⟨z, m, t.imp (fun t => ⟨n, _, e, q, t, ?_⟩) fun t => ⟨n, _, e, q, t, ?_⟩⟩ <;> split_ifs at g ⊢
    exacts [let ⟨n', a, x', b, t', k⟩ := g; ⟨n', a, x', b, t'.resolve_left fun t' => a (apart e b (t'.trans t.symm)), k⟩, g,
      let ⟨n', a, x', b, t', k⟩ := g; ⟨n', a, x', b, t'.resolve_right fun t' => a (apart e b (t'.trans t.symm)), k⟩, g]
theorem meets_made : Made 600 fun g => ∀ (G : Setup) E (p : Party G × Party G) cap e (z : Option ℕ × Option ℕ) u₀ u₁ u₂ u₃, Cost.both seat seat p u₀ →
    table (maybe capR) cap u₁ → either (sized 266) cnt e u₂ → Cost.both (maybe cnt) (maybe cnt) z u₃ →
    Ev E (pair (pair (pair u₀ u₁) u₂) u₃) (meets p cap e z.1 z.2) (sized 2) g 4200 := by
  apply Exists.intro; refine ⟨fun G E p cap e z u₀ u₁ u₂ u₃ h₀ h₁ h₂ h₃ => ?_, ?_⟩
  · have : Has (Cost.both seat seat) p u₀ := ⟨h₀⟩
    have : Has (table (maybe capR)) cap u₁ := ⟨h₁⟩
    have : Has (either (sized 266) cnt) e u₂ := ⟨h₂⟩
    have : Has (Cost.both (maybe cnt) (maybe cnt)) z u₃ := ⟨h₃⟩
    exact Ev.mono (r := sized _) (by unfold meets; infer_instance) (fun _ => sized_le (by decide)) (by decide)
  · exact Sized.out.trans (by decide +kernel)
theorem hit_made (p : Party G × Party G) : Made 2000 fun g => ∀ E [Fair G] (l : List (Capsule G)) (e : (Bytes ⊕ ℕ) × Tails) t u, madeAt l t → entryR e u →
    Ev E (pair t u) (meets p (capAt l) e.1 (withCt l e.2.1) (withCt l e.2.2) ∨ meets p (capAt l) e.1 (withCt l e.2.2) (withCt l e.2.1)) (sized 2) g 59500 := by
  apply Exists.intro; refine ⟨fun E _ l e t u h h' => ?_, ?_⟩
  · have : Has entryR e u := ⟨h'⟩
    have T := (var_place (v := u) 5 h.2.2.2.2.2.1).out E
    refine' (Ev.keep (evBoth (evBoth ((seat_made p.1).spec E _) ((seat_made p.2).spec E _)) (evBoth (table.get T (Ev.want (e := e.2.1) (r := sized 12546)))
      (table.get T (Ev.want (e := e.2.2) (r := sized 12546))))) fun s q => ?a).le ?b
    case a =>
      have go {x : Option ℕ × Option ℕ} {c m} (H : Ev E (pair (pair t u) s) x (Cost.both (maybe cnt) (maybe cnt)) c m) :=
        ((((⟨_, 3, rfl, q.1, le_rfl⟩ : Ev E (pair (pair t u) s) p (Cost.both seat seat) (.comp .fst .snd) 3).two
          ((var_place (v := u) 1 h.2.1).out E).inRound).two (Ev.want (e := e.1) (r := either (sized 266) cnt))).two H).comp
          fun _ ⟨_, _, e₀, ⟨_, _, e₁, ⟨_, _, e₂, a, b⟩, d⟩, f⟩ => e₀ ▸ e₁ ▸ e₂ ▸ meets_made.spec G E p _ e.1 x _ _ _ _ a b d f
      have A := go (x := (withCt l e.2.1, withCt l e.2.2)) (c := .comp .snd .snd) ⟨_, 3, rfl, q.2, le_rfl⟩
      have B := go (x := (withCt l e.2.2, withCt l e.2.1)) (c := .pair (.comp .snd (.comp .snd .snd)) (.comp .fst (.comp .snd .snd)))
        ⟨_, 11, rfl, ⟨q.2.2, q.2.1⟩, le_rfl⟩
      exact A.branch (e := _ ∨ _) (r := sized 2) (fun _ => test_zero) (fun g => ev_true (.inl g)) fun g => B.test (or_iff_right g).symm
    case b => decide
  · exact Sized.out.trans (by decide +kernel)
theorem last_made (p : Party G × Party G) : Made (2 ^ 14) fun g => ∀ E [Fair G] j c (s : Keys G) t w, j ≤ 2 ^ 290 → keys j c s t →
    Ev E (pair w t) (decide ((s.1.made.map (·.ct)).Nodup ∧ ∃ n, (∃ x ∈ s.1.made[n]?, (x.sender, x.host) = p) ∧ s.1.Met s.2.2.1 n)) (sized 2) g (2 ^ 9 + c) := by
  apply Exists.intro; refine ⟨fun E _ j c s t w hj h => ?_, ?_⟩
  · have M : Ev E (pair w t) s.1.made madeAt _ _ := (ev_snd h).place 1 fun _ q => q.2.2.1
    have D : Ev E (pair w t) (¬ (s.1.made.map (·.ct)).Nodup) (sized 2) _ _ := M.place 6 fun _ q => q.2.2.2.2.2.2.1
    have L : Ev E (pair w t) (s.2.2.1.map entry) (many entryR s.2.2.1.length) _ _ := (ev_snd h).place 4 fun _ q => q.2.2.2.2.2.1.le (by simp)
    have H (z : Held entryR) := (M.inRound.two (ev_snd z.ok)).comp fun _ ⟨_, _, e, a, b⟩ => e ▸ (hit_made p).spec E s.1.made z.a _ _ a b
    have short (x) (m : x ∈ s.1.made) : x.key.length ≤ 32 := by
      obtain ⟨n, e⟩ := List.getElem?_of_mem m
      have := h.2.2.1.2.1 n; rw [capAt, e] at this
      have := (sized_pack.1 this.2.2.2.2).2; dsimp only at this; omega
    have := Nat.size_le_size ((show s.2.2.1.length ≤ j by simpa using h.2.2.2.2.2.1.1).trans hj)
    have := h.1.2
    refine (Ev.bool (p := ¬ ¬ (s.1.made.map (·.ct)).Nodup ∧ ∃ e ∈ s.2.2.1.map entry, _) inferInstance
      (by rw [decide_eq_true_iff, not_not]; exact and_congr_right fun d => (met_iff d short p).symm)).le ?_
    refine le_trans (b := 2 ^ 9 + s.2.2.1.length * final) ?_ (by omega)
    have := Nat.mul_le_mul_left s.2.2.1.length (show 59523 + s.2.2.1.length.size + 23 ≤ final by simp +ground only [] at *; omega)
    simp +ground only [] at *; omega
  · exact Sized.out.trans (by decide +kernel)

/-! ## The first step -/
theorem count_made (n : ℕ) : Made 258 fun c => ∀ E v, n < 2 ^ 256 → Ev E v n (upto n) c 258 :=
  ⟨.num (n % 2 ^ 256), fun E v h => by rw [Nat.mod_eq_of_lt h]; exact ⟨_, _, rfl, ⟨rfl, le_rfl⟩, Nat.succ_le_succ (Nat.size_le.2 (h.trans (by norm_num)))⟩,
    Nat.succ_le_succ (Nat.size_le.2 ((Nat.mod_lt _ (by positivity)).trans (by norm_num)))⟩
instance [h : Fair G] : Up E v G.n G.n (count_made G.n).code 258 := ⟨(count_made G.n).spec E v h.seats⟩
theorem first_made (k : Kit G) (p : Party G × Party G) : Made (2 ^ 13) fun g => ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R)
    (y : Unit → Bytes) w, shortKey y w → Cost.Ex E δ J w ((fun x => (update x.1 p.2 (y ()), x.2, y (), [], false)) <$> Ring.first k)
      (Cost.both hostKeys (keys 0 0)) g ((2 ^ 16 + 4 * π) * (G.n + 1)) := by
  apply Exists.intro; refine ⟨fun E β π L δ Q R J y w h => ?_, ?_⟩
  · have hy : sized 32770 (y ()) w := sized_pack.2 ⟨h.1, by have := h.2; omega⟩
    apply exLe
    · apply exAs ((fun x : Party G → Dig => (update (fun h => (k.K.gen (x h)).1) p.2 (y ()), ({ seeds := x } : Ring G), y (), [], false)) <$> sample (unif _)) rfl
      apply exMap (r := table (sized 514)) inferInstance
      intro z
      have K : Ev E (pair w z.w) (fun h => (k.K.gen (z.a h)).1) (table (sized (2 ^ 17))) _ _ := evTab fun i =>
        have := table.get (ev_snd (E := E) (v := w) z.ok).inRound (ev_snd i.ok); Ev.want
      have Y : Ev E (pair w z.w) (y ()) (sized 32770) .fst 1 := ⟨_, _, rfl, hy, le_rfl⟩
      refine (evBoth (table.put K ((seat_made p.2).spec E _) (evLe Y) (update_self ..) fun _ e => update_of_ne e ..).unload
        ((evBoth (ev_snd z.ok) Y).two MoulinMajority.Counted.Programs.evEnd)).as fun _ q => ⟨q.1, ?_⟩
      obtain ⟨_, _, e, a, rfl⟩ := q.2
      refine e ▸ ⟨⟨⟨le_rfl, ⟨.nil, nofun⟩, nofun⟩, by simp [owed]⟩, a, ⟨count_zero, fun _ => get_zero _, fun _ => get_zero _,
        fun _ => (get_zero _).symm ▸ count_zero, fun _ => get_zero _, fun _ => get_zero _, ⟨by simp [code, place, fst, snd], one_le_two⟩,
        fun _ => (get_zero _).symm ▸ many_nil.2 rfl⟩, asSet_zero nofun, ⟨asSet_zero nofun, count_zero, fun _ => get_zero _⟩, many_nil.2 rfl, rfl, one_le_two⟩
    · have := Nat.mul_le_mul_left G.n (Nat.size_le.2 (Code.Safe.seats_lt (E := E)))
      norm_num [wd_eq, size_lit]; nlinarith
  · exact Sized.out.trans (by decide +kernel)

/-! ## The replies after a stop -/
abbrev zeroCode (N : ℕ) : Code := .comp (MoulinMajority.Counted.Programs.fill (.num N) (.comp .snd .fst)) (.pair .id (quote blank))
theorem zeros_ev (N : ℕ) [Fixed N] (hN : N < 2 ^ 23 := by decide) : Ev E v ()
    (fun _ w => w.size ≤ N * 610 + 1 ∧ ∀ j < N, w.get (num j).path = code ((0 : Stream).read (64 * j) 64))
    (zeroCode N) (N * (4 * N.size + 31) + wd N + 530) :=
  (Ev.keep (x := ()) (r := fun _ u => u = blank) ⟨_, _, run_quote E v _, rfl, size_blank.le⟩ fun _ q =>
    (ev_lower_fits (f := fun _ => (List.replicate 64 0 : Bytes)) (r := sized 514) (hk := MoulinMajority.Counted.Programs.bits_of hN) evFixedUpto fun _ _ =>
      ⟨_, 3, rfl, q ▸ ⟨blank_code, size_blank.le⟩, le_rfl⟩).as fun _ g => ⟨g.2, fun j l => by
        rw [show (0 : Stream).read (64 * j) 64 = List.replicate 64 0 by simp [Stream.read, Moulin.Engine.nth]]; exact (g.1 j l).1⟩).le
    (by rw [show 3 + 4 * N.size + 28 = 4 * N.size + 31 by omega]; omega)
theorem ringIdles : RingIdles := by
  refine ⟨pick .fst [.num 0, .ite (.comp .fst .snd) (zeroCode (2 ^ 19)) (zeroCode 3), .num 0, zeroCode 3, zeroCode 3, .pair (quote blank) (.num 0)] 0,
    fun G E β x v h => ?_, ?_⟩
  · have A (u) : Ev E u (0 : Stream) heads _ (2 ^ 11) := ((zeros_ev 3).as fun _ g => ⟨g.1.trans (by decide), g.2⟩).le (by decide +kernel)
    have B (u) : Ev E u (0 : Stream) stream _ (2 ^ 27) := ((zeros_ev (2 ^ 19)).as fun _ g => ⟨g.1.trans (by decide), g.2⟩).le (by decide +kernel)
    rcases x with ⟨b, ⟨key, y⟩ | ⟨g, j, o⟩ | ⟨n, y⟩ | ⟨j, ct, y⟩ | j⟩
    · obtain ⟨rfl, -⟩ := h
      have F : Ev E (tuple [num 1, code b, code key, code y]) (b = true) (sized 2) (.comp .fst .snd) 3 :=
        ⟨_, _, rfl, ⟨code_bool b, Small.out b⟩, le_rfl⟩
      refine Ev.le (Ev.pick (k := 1) (m := 1) rfl rfl (F.branch (m' := 2 ^ 27) (m'' := 2 ^ 11) (fun _ => test_zero) (fun e => ?_) fun e => ?_)) (by decide +kernel)
      exacts [by subst e; exact B _, by obtain rfl := Bool.eq_false_iff.2 e; exact A _]
    · obtain ⟨rfl, -⟩ := h
      exact Ev.le (Ev.pick (k := 2) (m := 1) (n := 1) rfl rfl ⟨num 0, 1, rfl, rfl, le_rfl⟩) (by decide +kernel)
    · obtain ⟨_, _, rfl, -⟩ := h
      exact Ev.le (Ev.pick (k := 3) (m := 1) rfl rfl (A _)) (by decide +kernel)
    · obtain ⟨_, _, rfl, -⟩ := h
      exact Ev.le (Ev.pick (k := 4) (m := 1) rfl rfl (A _)) (by decide +kernel)
    · obtain ⟨rfl, -⟩ := h
      refine Ev.le (Ev.pick (k := 5) (m := 1) (n := 516) rfl rfl ⟨pair blank (num 0), 516, ?_, ⟨⟨blank_code.trans (congrArg _ ?_), size_blank.le⟩,
        fun _ => none, fun _ => get_zero _, fun _ => rfl⟩, le_rfl⟩) (by decide +kernel)
      exacts [by simp only [run, run_quote, size_blank]; rfl, (by decide +kernel : List.replicate 64 0 = List.ofFn (0 : Dig))]
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Code.Solver
