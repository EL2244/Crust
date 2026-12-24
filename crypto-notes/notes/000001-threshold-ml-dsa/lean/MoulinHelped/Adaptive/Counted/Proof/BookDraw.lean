import Common.Ladder.Proof.Each
import MoulinHelped.Adaptive.Counted.Proof.Code.GameTab
import MoulinHelped.Adaptive.Counted.Proof.Code.PlayMore
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatPack
import MoulinHelped.Adaptive.Counted.Proof.Plan
/-! # The draws for a new session -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
namespace MoulinHelped.Adaptive.Code.Books
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common Simulator
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {Q α : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {v : Val} {c c' : Code} {N n n' k b s : ℕ}
  {r : Cost.Rep α} {μ : Fin N → PMF α}

theorem each_again (i : Fin N) : each N μ = (each N μ).bind fun f => (μ i).map (update f i) :=
  (Ladder.each_resample μ i).trans (PMF.bind_comm _ _ fun x f => PMF.pure (update f i x))
/-- Of independent draws, the code makes the one at place i. -/
theorem ex_place (i : Fin N) (h : Cost.Ex E δ J v (sample (μ i)) r c n) : Cost.Ex E δ J v (sample (each N μ)) (fun f => r (f i)) c n := by
  rw [each_again i]
  exact .alike (alike_bind _ _) (ex_skip fun f => .alike (alike_map _ _) ⟨h.out.left _ fun _ _ _ g => by simpa using g⟩)
theorem alike_places : ∀ l : List (Fin N), Alike (sample (each N μ) : Prog Q R _)
    (sample (each N μ) >>= fun f => l.foldlM (fun f i => update f i <$> sample (μ i)) f)
  | [] => .refl _
  | i :: l => by
    refine (alike_places l).trans ?_
    conv => lhs; rw [each_again i]
    refine ((alike_bind _ _).bind_left _).trans ?_
    change Alike (Prog.bind (Prog.bind _ _) _) _
    rw [bind_bind]
    exact Alike.bind_right _ fun x => (alike_map _ _).bind_left _
theorem mute_places : ∀ (l : List (Fin N)) f, Cost.Mute (l.foldlM (fun f i => update f i <$> sample (μ i)) f : Prog Q R _)
  | [], _ => trivial | _ :: l, _ => fun _ => mute_places l _
theorem ev_placed {d : List (Fin N)} {a : Fin N} {f : Fin N → α} {x : α} {w u y : Val} (hw : atList d (4 * b + s) r f w) (hu : sized b a u)
    (hy : r x y) (hs : y.size ≤ s) : Ev E (pair (pair (pair v w) u) y) (update f a x) (atList (d ++ [a]) (4 * b + s) r) putCode (2 * b + 12) := by
  refine ⟨w.put u.path y, 5 + 5 + 1 + 2 * u.size + 1, rfl, ⟨fun i hi => ?_, ?_⟩, by have := hu.2; omega⟩
  · rw [hu.1, get_put]
    by_cases e : i = a
    · rw [e, if_pos rfl, update_self]; exact hy
    · rw [if_neg fun e' => e (Inj.out e'), update_of_ne e]; exact hw.1 i (by simpa [e] using hi)
  · have := size_put y u.path w; have := length_path u; have := hu.2; have := hw.2
    rw [List.length_append, List.length_singleton, Nat.succ_mul]; omega
abbrev placesCode (c : Code) : Code := foldCode .id (.num 0) (.comp putCode (.pair .id (.comp c .snd)))
/-- Of independent draws for all parties, the code makes those for the parties of a session. -/
theorem ex_seats {t : Task G} {μ : Party G → PMF α} (h : many seat 256 (seats t) v) (h' : ∀ i, Cost.Ex E δ J (code i) (sample (μ i)) r c n)
    (hs : ∀ x w, r x w → w.size ≤ s) :
    Cost.Ex E δ J v (sample (each G.n μ)) (fits (256 * (1028 + s) + 1) (atSeats t r)) (placesCode c) (256 * n + 2 ^ 18) := by
  refine Ex.alike (alike_places (seats t)) (ex_skip fun f => ?_) (.mute _ (mute_places _))
  refine (ex_fold (n'' := n + 531) (fun l f w => ∀ d, seats t = d ++ l → atList d (4 * 257 + s) r f w) (ev_id h)
    ⟨_, _, rfl, fun d e => ?_, le_rfl⟩ fun d a l e y u w hu hw => ?_).mono
    (fun f w g => ⟨(g _ (by simp)).1, (g _ (by simp)).2.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ h.1))⟩) (by simp only [sizes]; omega)
  · obtain rfl : d = [] := by simpa using e
    exact ⟨by simp, by simp [Val.size]⟩
  · refine (((hu.1 ▸ h' a).after (v := pair (pair v w) u) (c' := .snd) rfl).mapThrough' fun z =>
      (ev_placed (hw d e) hu z.ok (hs _ _ z.ok)).as fun _ g d' e' => ?_).mono (fun _ _ => id) (by omega)
    obtain rfl : d' = d ++ [a] := List.append_cancel_right (e'.symm.trans (by simpa using e))
    exact g

theorem home_ok [h : Fair G] (j : Party G) : (Task.keygen (G := G) (G.committee j)).Ok :=
  have e : (G.members (G.committee j)).Nonempty := Manned.out
  ⟨subset_rfl, e, ((h.ok.2 _).2.2.resolve_left e.ne_empty).2.1, trivial⟩
theorem dithOf_made : Made (2 ^ 18 + 2 ^ 9) fun g => ∀ (G : Setup) k E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) (j : Party G),
    Cost.Ex E δ J (code j) (sample (each 64 fun _ => dither (G.roundingRow (G.committee j)))) (fun e => diths (nth e)) g (2 ^ 40 + 2 ^ 16 + 2 * π) :=
  ⟨_, fun G k E β π _ δ Q R J j => by
    have : Has seat j (code j) := ⟨rfl, seat_size j⟩
    exact (Ex.from (Ev.want (e := G.f (G.committee j)) (r := upto 63)) fun w p => diths_made.spec E Q R δ J _ w
      ⟨_, (task_f (home_ok j)).1, p.2, narrow_eq (home_ok j), p.1⟩).mono (fun _ _ => id) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem wideOf_made : Made (2 ^ 17) fun g => ∀ (E : Library) [Flips E] δ (Q : Type) (R : Q → Type) (J : Port Q R) w,
    Cost.Ex E δ J w (sample (each 1301 fun _ => Moulin.Sampler.wide (13, 0))) (fun x => vals (wideOf x)) g (2 ^ 33) :=
  have A := gas_made (13, 0) (by decide +kernel) 1301 (by omega)
  ⟨_, fun E _ δ Q R J u => ((A.spec E Q R δ J u).recode fun z => (ev_casts z.ok.1 (by omega)).as fun _ => id).mono (fun _ _ => id) (by omega),
    Sized.out.trans (by decide +kernel)⟩
theorem secrets_made : Made (2 ^ 10) fun g => ∀ (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) w,
    Cost.Ex E δ J w (sample (unif (Fin 2968 → Twin))) (fun x => vals (nth x)) g (2 ^ 21) :=
  have A := column_made 2968 (by omega)
  ⟨.comp (refitCode 2968) A.code, fun E _ δ Q R J u => ((A.spec E Q R δ J u).recode fun z => (ev_refit (s := 70) z.ok.1 fun _ _ g => g.2).as
    fun _ g => upTill.vals g (by decide +kernel) (by decide +kernel) fun i e => by simp [nth, e.not_gt]).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem excess_made : Made 500 fun g => ∀ (G : Setup) [Fair G] (E : Library) δ π [Gauss E δ π] (Q : Type) (R : Q → Type) (J : Port Q R) (j : Party G),
    Cost.Ex E δ J (num (G.f (G.committee j))) (sample (each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess)) (table (pairs 70)) g
      (90112 * π + 2 ^ 24) :=
  ⟨_, fun G h E δ π _ Q R J j => by
    have := MoulinHelped.Counted.Programs.Simulator.excess_made.spec ⟨G.n, 0, 0, 0, 0, 0, ∅, G.committee, G.point, G.threshold, G.params, G.f⟩ E δ π Q R J
      (.keygen (G.committee j)) (task_f (home_ok j)).1 (task_f (home_ok j)).2.1
      ((h.ok.2 _).2.2.resolve_left (Manned.out (G := G) (ρ := G.committee j)).ne_empty).2.2
    exact this, Sized.out⟩
theorem column_vals : Made (2 ^ 10) fun g => ∀ (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) w,
    Cost.Ex E δ J w (sample (unif (Fin (2 ^ 21) → Twin))) (fun x => vals (nth x)) g (2 ^ 30) :=
  have A := column_made (2 ^ 21) le_rfl
  ⟨.comp (refitCode (2 ^ 21)) A.code, fun E _ δ Q R J u => ((A.spec E Q R δ J u).recode fun z => (ev_refit (s := 70) z.ok.1 fun _ _ g => g.2).as
    fun _ g => upTill.vals g (by decide +kernel) (by decide +kernel) fun i e => by rw [nth, dif_neg e.not_gt]).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- The draws for one round, read at the parties of l. -/
def spareOn (l : List (Party G)) : Cost.Rep (Stored.Spare G) := fun x w => w.size ≤ 2 ^ 50 ∧
  (∀ j ∈ l, ∀ i ∈ l, arc (lateArc (x.1 j i)) (((place 0 w).get (code j).path).get (code i).path)) ∧
  vals (nth x.2.1) (place 1 w) ∧ vals (nth x.2.2) (place 2 w)
theorem ex_both {γ : Type} {r' : Cost.Rep γ} {_ : Fintype (α × γ)} {_ : Nonempty (α × γ)} [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ]
    (h : Cost.Ex E δ J v (sample (unif α)) r c n) (h' : Cost.Ex E δ J v (sample (unif γ)) r' c' n') : Cost.Ex E δ J v (sample (unif (α × γ))) (Cost.both r r')
      (.comp (.comp (.pair (.comp .snd .fst) .snd) (.pair .id (.comp c' .fst))) (.pair .id c)) (n + n' + 16) := by
  rw [unif_pair]
  exact ((Ex.next h fun x => ((h'.after (v := pair v x.w) (c' := .fst) rfl).mapThrough' (f := fun y => (x.a, y)) fun y =>
    ev_pair (ev_snd x.ok).inRound (ev_snd y.ok)).alike (alike_map _ _)).alike (alike_bind _ _)).mono (fun _ _ => id) (by omega)
theorem spare_made (G : Setup) : Made (2 ^ 12) fun g => ∀ (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) (l : List (Party G)) w,
    many cnt 128 l w → Cost.Ex E δ J w (sample (unif (Stored.Spare G))) (spareOn l) g (212 * 2 ^ 35) :=
  ⟨_, fun E _ δ Q R J l w h => by
    have A := ex_sparse (s := 2 ^ 35) (ev_id h) (lateArc_made.spec E Q R δ J w) fun _ _ g => g.2
    have e (n) := Nat.succ_le_succ (Nat.mul_le_mul_right n h.1)
    have T : Cost.Ex E δ J w (sample (unif (Table G))) _ _ _ := ex_sparse (s := 128 * (4 * 301 + 2 ^ 35) + 1) (ev_id h) A fun _ _ g => g.2.trans (e _)
    have C := column_vals.spec E δ Q R J w
    exact ((ex_both T (ex_both C C)).recode fun z => (ev_three (c := .fst) (c' := .comp .fst .snd) (c'' := .comp .snd .snd)
      ⟨_, _, rfl, z.ok.1, le_rfl⟩ ⟨_, _, rfl, z.ok.2.1, le_rfl⟩ ⟨_, _, rfl, z.ok.2.2, le_rfl⟩).as fun _ ⟨_, _, _, q, p, p', p''⟩ => q ▸ ⟨by
        have := p.2.trans (e _); have := p'.1.2; have := p''.1.2; simp only [tuple3, Val.size, sizes]; omega,
        fun j hj i hi => (p.1 j hj).1 i hi, p', p''⟩).mono (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- Uniform draws at all places below n. -/
theorem ex_row [Fintype (Fin n → α)] [Nonempty (Fin n → α)] [Fintype α] [Nonempty α] (h : Cost.Ex E δ J v (sample (unif α)) r c n')
    (hs : ∀ x w, r x w → w.size ≤ s) : Cost.Ex E δ J v (sample (unif (Fin n → α))) (fits (n * (4 * wd n + s) + 1) (table r))
      (sparseCode (quote (code (List.finRange n))) c) ((code (List.finRange n)).size + 1 + n * (n' + 2 * wd n + 19 + n.size + 23) + 16) :=
  (ex_sparse (l := List.finRange n) ⟨_, _, run_quote E v _, many_mono (fun _ _ => id) (many_code fun x _ => ⟨rfl, Small.out x⟩) (by simp), le_rfl⟩ h hs).mono
    (fun _ _ g => ⟨fun i => g.1 i (List.mem_finRange i), by simpa using g.2⟩) le_rfl
/-- The draws for all rounds of the parties of l. -/
def roundsOn (l : List (Party G)) : Cost.Rep (Party G → Fin 32 → Fin 4 → Stored.Spare G) :=
  fun f u => ∀ j ∈ l, table (table (spareOn l)) (f j) (u.get (code j).path)
theorem roundsOn.signers {t : Task G} {f u} (p : roundsOn t.afterCommit.partyList f u) (g : t.attempts ≠ 0) (j) (s : j ∈ t.signers) :
    table (table (spareAt t.afterCommit)) (f j) (u.get (code j).path) := fun a b =>
  have m (i) (s : i ∈ seats t.afterCommit) : i ∈ t.afterCommit.partyList := (List.mem_append.1 s).resolve_right (by
    rw [Task.receiverList, after_new]; cases t <;> first | exact absurd rfl g | simp [Task.receivers])
  have := (p j (by simpa [Task.partyList, after_old] using signers_hold t s) a b).2
  ⟨fun i e i' e' => this.1 i (m i e) i' (m i' e'), this.2⟩
theorem rounds_made (G : Setup) : Made (2 ^ 13) fun g => ∀ (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) (l : List (Party G)) w,
    many cnt 128 l w → Cost.Ex E δ J w (sample (unif (Party G → Fin 32 → Fin 4 → Stored.Spare G))) (roundsOn l) g (425 * 2 ^ 48) :=
  have (n : ℕ) : Sized (quote (code (List.finRange n))) (code (List.finRange n)).size := ⟨(size_quote _).le⟩
  have : Finite (Stored.Spare G) := inferInstance
  let _ : Fintype (Fin 4 → Stored.Spare G) := .ofFinite _; let _ : Fintype (Fin 32 → Fin 4 → Stored.Spare G) := .ofFinite _
  ⟨_, fun E _ δ Q R J l w h => (ex_sparse (ev_id h) (ex_row (ex_row ((spare_made G).spec E δ Q R J l w h) fun _ _ g => g.1) fun _ _ g => g.2)
    fun _ _ g => g.2).mono (fun _ _ g j e a => ((g.1 j e).1 a).1) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- All draws for the session of the task t: its streams, and the rest. -/
def coined (t : Task G) : Cost.Rep (Coins G) := fun ω u => streams t ω.T u.fst ∧ coinsAt t ω u.snd
theorem coins_made (k : Kit G) : Made (2 ^ 19) fun g => ∀ E β π [Lends E G k β π] δ [Gauss E δ π] (Q : Type) (R : Q → Type) (J : Port Q R)
    (t : Task G) w, task t w → Cost.Ex E δ J w (sample (coinLaw G)) (coined t) g (431 * 2 ^ 48 + 2 ^ 17 * π) := by
  apply Exists.intro; refine ⟨fun E β π _ δ _ Q R J t w h => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := min_of_nonempty h.2.1.2.1
    have e : G.committee j = t.committee := (mem_filter.1 (h.2.1.1 (mem_of_min hj))).2
    have : Has task t w := ⟨h⟩
    have L : Ev E w (seats t) (many seat 256) _ _ := inferInstance
    have L' := L.as (r' := many cnt 256) fun _ p => many_mono (fun _ _ => sized_le (by decide)) p p.1
    have T := Ex.from L' ((streamsAt_made G).spec E Q R δ J t)
    have D := (Ex.from L fun _ p => ex_seats p (dithOf_made.spec G k E β π δ Q R J) fun _ _ g => g.1).mono (r₁ := dithsAt t)
      (fun _ _ g => ⟨g.1, g.2.trans (by norm_num)⟩) le_rfl
    have W := (Ex.from L fun _ p => ex_seats p (fun i => wideOf_made.spec E δ Q R J _) fun _ _ g => g.1.2).mono (r₁ := widesAt t)
      (fun _ _ g => ⟨g.1, g.2.trans (by norm_num)⟩) le_rfl
    have P : Cost.Ex E δ J w _ (fun T => streams t (lateOf T)) _ _ := Ex.from L' ((lates_made G).spec E Q R δ J t)
    have X := Ex.from (Ev.want (E := E) (v := w) (e := t.f) (r := upto 63)) fun _ p => ex_place
      (μ := fun j => each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess) j (by
        rw [p.1, Task.f, ← e]; exact excess_made.spec G E δ π Q R J j)
    have A : Ev E w t.afterCommit task _ _ := inferInstance
    have A : Ev E w t.afterCommit.partyList (many seat 128) _ _ := inferInstance
    have S := Ex.from (A.as (r' := many cnt 128) fun _ p => many_mono (fun _ _ => sized_le (by decide)) p p.1) ((rounds_made G).spec E δ Q R J _)
    have : Sized (quote (code (List.finRange 3))) (code (List.finRange 3)).size := ⟨(size_quote _).le⟩
    have U v := (ex_row (n := 3) (secrets_made.spec E δ Q R J v) fun _ _ g => g.1.2).mono (fun _ _ g => g.1) (le_of_le_of_eq (b := 2 ^ 24) (by decide +kernel) rfl)
    have next {α γ} {l : PMF α} {f : α → PMF γ} {r r' v c c' n n'} (a : Cost.Ex E δ J v (sample l) r c n)
      (b : ∀ z : Held r, Cost.Ex E δ J (pair v z.w) (sample (f z.a)) r' c' n') := (Ex.next a b).alike (alike_bind l f)
    have back {α} {l : PMF α} {r v u c n} (a : Cost.Ex E δ J v (sample l) r c n) := a.after (v := pair v u) (c' := .fst) rfl
    have last (a : Held (streams t)) (b : Held (dithsAt t)) (c : Held (widesAt t)) (d : Held fun T => streams t (lateOf T))
        (x : Held (table fun x : Fin 2968 → Twin => vals (nth x) : Cost.Rep (Fin 3 → _))) (y : Held fun f : Party G → Fin 32 → Pair => table (pairs 70) (f j))
        (z : Held (roundsOn t.afterCommit.partyList)) : Cost.Ex E δ J (pair (pair (pair (pair (pair (pair (pair w a.w) b.w) c.w) d.w) x.w) y.w) z.w)
          (sample (pure ⟨a.a, b.a, c.a, d.a, x.a, y.a, z.a⟩)) (coined t) _ _ :=
      .alike (.sure _ _) (Ex.pure (h := ((ev_snd a.ok).inRound.inRound.inRound.inRound.inRound.inRound.two (ev_six (s := coinsAt t)
        (x := ⟨a.a, b.a, c.a, d.a, x.a, y.a, z.a⟩) (ev_snd b.ok).inRound.inRound.inRound.inRound.inRound (ev_snd c.ok).inRound.inRound.inRound.inRound
        (ev_snd d.ok).inRound.inRound.inRound (ev_snd x.ok).inRound.inRound (ev_snd y.ok).inRound (ev_snd z.ok) fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ =>
          ⟨p₀, p₁, p₂, p₃, fun _ i g => Option.some.inj (hj.symm.trans g) ▸ p₄, p₅.signers⟩)).as fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨p, p'⟩))
    refine (next T fun a => next (back D) fun b => next (back (back W)) fun c => next (back (back (back P))) fun d =>
      next (U _) fun x => next (back (back (back (back (back X))))) fun y =>
      next (back (back (back (back (back (back S)))))) (last a b c d x y)).mono (fun _ _ => id) ?_
    simp only [streamSteps]; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Books
