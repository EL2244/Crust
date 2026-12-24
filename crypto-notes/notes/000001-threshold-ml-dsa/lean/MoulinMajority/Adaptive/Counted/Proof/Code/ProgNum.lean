-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ProgNum`.
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgClaims
import MoulinMajority.Adaptive.Static.Proof.Programs.MakeNum
import MoulinMajority.Counted.Proof.Programs.AlgField
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
namespace MoulinMajority.Adaptive.Code.Replay
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Function
open Cost.Data (code)
variable {E : Library} {v u u' : Val} {c c' c'' : Code} {m m' m'' n d d' N M : ℕ}

abbrev digits : _root_.Cost.Rep (ℕ × (ℕ → Fp) × (ℕ → Fp)) := _root_.Cost.both (upto 23) (_root_.Cost.both (lower 46 fp) (lower 23 fp))
def number : _root_.Cost.Rep (Num Fp) := fun x => digits (x.g, x.bits, x.pairs)
theorem ev_number {g : ℕ} {b p : ℕ → Fp} (hg : Ev E v g (upto 23) c m) (hb : ∀ i : Held (upto 46), Ev E (pair v i.w) (b i.a) fp c' m')
    (hp : ∀ i : Held (upto 23), Ev E (pair v i.w) (p i.a) fp c'' m'') :
    Ev E v (⟨g, b, p⟩ : Num Fp) number (.pair c (.pair (fill (.num 46) c') (fill (.num 23) c''))) (m + 46 * m' + 23 * m'' + 4000) :=
  ((hg.two ((ev_lower (ev_fixed 46) fun i _ => hb i).two (ev_lower (ev_fixed 23) fun i _ => hp i))).as
    fun _ ⟨_, _, e, a, _, _, e', b⟩ => by subst e; subst e'; exact ⟨a, b⟩).le (by
      rw [show Nat.size 46 = 6 by decide +kernel, show Nat.size 23 = 5 by decide +kernel]; omega)

def seg (q : ℕ) (low high pair : Fp) : Fp × Fp :=
  (onDigit (fun d => if d < q then 1 else 0) low high pair, onDigit (fun d => if d = q then 1 else 0) low high pair)
theorem seg_made : Made 6000 fun c => ∀ E (z : Held (_root_.Cost.both (sized 64) (_root_.Cost.both fp two))), Ev E z.w (seg z.a.1 z.a.2.1 z.a.2.2.1 z.a.2.2.2) two c (2 ^ 18) :=
  ⟨_, fun E z => by
    simp only [seg, onDigit]
    exact Ev.le (Ev.as inferInstance (Sub.out _)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem segments_made : Made 7000 fun c => ∀ E (z : Held (_root_.Cost.both digits (sized 64))),
    Ev E z.w (Num.segments ⟨z.a.1.1, z.a.1.2.1, z.a.1.2.2⟩ z.a.2) (many two 23) c (2 ^ 23) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · let f (i : ℕ) := seg (z.a.2 / 2 ^ (2 * i) % 4) (z.a.1.2.1 (2 * i)) (z.a.1.2.1 (2 * i + 1)) (z.a.1.2.2 i)
    have e : Num.segments ⟨z.a.1.1, z.a.1.2.1, z.a.1.2.2⟩ z.a.2 = (List.range z.a.1.1).reverse.map f := by
      simp only [Num.segments, f, seg, pow_mul]; congr!
    have hg : z.a.1.1 ≤ 23 := z.ok.1.1.2
    rw [e]
    exact Ev.le (ev_loop (f := fun k => (List.range k).reverse.map f) (N := 23) (many two 23) Ev.want evNil fun i l u p => by
      have h1 : Ev E (pair z.w i.w) (z.a.1.2.1 (2 * i.a)) fp _ _ := ev_at (n := 46) Ev.want Ev.wantCode (by omega)
      have h2 : Ev E (pair z.w i.w) (z.a.1.2.1 (2 * i.a + 1)) fp _ _ := ev_at (n := 46) Ev.want Ev.wantCode (by omega)
      have h3 : Ev E (pair z.w i.w) (z.a.1.2.2 i.a) fp _ _ := ev_at (n := 23) Ev.want Ev.wantCode (by omega)
      have h4 : Ev E (pair z.w i.w) (z.a.2 / 2 ^ (2 * i.a) % 4) (sized 64) _ _ := Ev.want
      have h5 : Ev E (pair z.w i.w) (f i.a) two _ _ := call1 (f := fun y => seg y.1 y.2.1 y.2.2.1 y.2.2.2)
        (x := (z.a.2 / 2 ^ (2 * i.a) % 4, z.a.1.2.1 (2 * i.a), z.a.1.2.1 (2 * i.a + 1), z.a.1.2.2 i.a)) (r := _root_.Cost.both (sized 64) (_root_.Cost.both fp two)) (seg_made.spec E) Ev.want
      exact (h5.inRound.two (ev_snd p)).as fun _ ⟨_, _, e, a, b⟩ => by
        rw [e, List.range_succ, List.reverse_append]; exact (many.cons a b).le (by simp; omega)) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem val_made : Made 2000 fun c => ∀ E (z : Held digits), Ev E z.w (Num.val ⟨z.a.1, z.a.2.1, z.a.2.2⟩) fp c (2 ^ 23) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have hg : z.a.1 ≤ 23 := z.ok.1.2
    exact Ev.le (ev_sum (N := 46) (n := 2 * z.a.1) (Ev.upto Ev.wantCode (by omega)) fun i l => by
      have h1 : Ev E (pair z.w i.w) (z.a.2.1 i.a) fp _ _ := ev_at (n := 46) Ev.want Ev.wantCode (by omega)
      exact ev_fp Ev.wantCode) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
section
variable {x : Num Fp} {k b : ℕ}
scoped instance [h : Ev E v x number c m] : Ev E v x.val fp (.comp val_made.code c) (m + 2 ^ 23 + 1) :=
  h.comp fun u e => val_made.spec E ⟨_, u, e⟩
theorem ev_segments (h : Ev E v x number c m) (h' : Ev E v k (sized 64) c' m') :
    Ev E v (x.segments k) (many two 23) (.comp segments_made.code (.pair c c')) (m + m' + 1 + 2 ^ 23 + 1) :=
  (h.two h').comp fun _ ⟨u, u', e, a, b⟩ => e ▸ segments_made.spec E ⟨((x.g, x.bits, x.pairs), k), pair u u', a, b⟩
end
abbrev doneCode (c : Code) : Code := .pair (.num 1) (.pair (.pair (.num 1) (.pair (.comp c .fst) (.comp .fst ss))) (.comp .snd ss))
abbrev segs (n : ℕ) : _root_.Cost.Rep (List (Fp × Fp)) := many two n
theorem round_made : ∀ n : ℕ, Made (2000 * n + 100) fun c => ∀ E (z : Held (segs (2 * n))),
    Lifted E z.w (mergeRound z.a) (segs n) c (2 ^ 13 * n + 30) (2 * n)
  | 0 => ⟨_, fun E z => by
      obtain ⟨l, w, h⟩ := z
      obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h.1)
      exact (Lifted.done (ev_id h)).le (by omega) le_rfl, Sized.out.trans (by decide +kernel)⟩
  | n + 1 => by
    have step : Made (2000 * n + 1900) fun c => ∀ E (z : Held (_root_.Cost.both two (_root_.Cost.both two (segs (2 * n))))),
        Lifted E z.w (mergeRound (z.a.1 :: z.a.2.1 :: z.a.2.2)) (segs (n + 1)) c (2 ^ 13 * n + 2 ^ 13 - 100) (2 * (n + 1)) := by
      apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
      · rw [mergeRound]
        have h1 : Lifted E z.w (mulShared (if z.a.2.2 = [] then 1 else 2) (fun _ => z.a.1.2) fun i => if i = 0 then z.a.2.1.1 else z.a.2.1.2)
            (capped 2 fp) _ _ 2 := Lifted.times (m := 60) (m' := 30) (by omega)
          (Ev.le (Ev.upto Ev.wantCode (by split_ifs <;> omega)) (by decide +kernel))
          fun i _ => Ev.le (Ev.as inferInstance (Sub.out _)) (by decide +kernel)
        have h2 : Lifted E z.w (mergeRound z.a.2.2) (segs n) _ _ _ :=
          Lifted.call (x := z.a.2.2) Ev.want fun w e => (round_made n).spec E ⟨_, w, e⟩
        exact ((h1.par h2).map (m' := 5000) fun y => by
          have h3 : Ev E (pair z.w y.w) (z.a.1.1 + y.a.1 0, y.a.1 1) two _ _ := Ev.as inferInstance (Sub.out _)
          have h4 : Ev E (pair z.w y.w) y.a.2 (segs n) _ _ := Ev.want
          exact Ev.le ((h3.two h4).as fun _ ⟨_, _, e, a, b⟩ => e ▸ many.cons a b) (by decide +kernel)).le (by omega) (by omega)
      · have : Nat.size 16476570255361 = 44 := by decide +kernel
        have : Nat.size 2 = 2 := by decide +kernel
        exact Sized.out.trans (by norm_num [wd_eq]; omega)
    refine ⟨.ite _ (doneCode .id) _, fun E z => Lifted.le (Lifted.branch (p := z.a.drop 1 = []) (m := 60) (k := 2) (d := 2 * (n + 1)) (c := .ite .snd (.num 0) (.num 1))
      (c'' := step.code) (m' := 21) (m'' := 2 ^ 13 * n + 2 ^ 13 - 100) ?_ (fun e => ?_) fun e => ?_) (by omega) le_rfl, Sized.out.trans (by norm_num; omega)⟩
    · obtain ⟨_ | ⟨x, _ | ⟨y, l⟩⟩, w, h⟩ := z
      · obtain rfl := many_nil.1 h; exact ⟨num 1, _, run_else rfl rfl, ⟨by simp [code], by decide⟩, by decide⟩
      · obtain ⟨_, _, rfl, -, g⟩ := h.split; obtain rfl := many_nil.1 g; exact ⟨num 1, _, run_else rfl rfl, ⟨by simp [code], by decide⟩, by decide⟩
      · obtain ⟨_, _, rfl, -, g⟩ := h.split; obtain ⟨_, _, rfl, -, -⟩ := g.split
        exact ⟨num 0, _, run_then rfl (by simp [Val.snd]) rfl, ⟨by simp [code], by decide⟩, by decide⟩
    · have : mergeRound z.a = pure z.a := by obtain ⟨_ | ⟨x, _ | ⟨y, l⟩⟩, w, h⟩ := z; exacts [rfl, rfl, by cases e]
      rw [this]
      exact (Lifted.done (ev_id (z.ok.le (by have := congrArg List.length e; simp at this; omega)))).le le_rfl (Nat.zero_le _)
    · obtain ⟨_ | ⟨x, _ | ⟨y, l⟩⟩, w, h⟩ := z
      · exact absurd rfl e
      · exact absurd rfl e
      · have hl := h.1
        obtain ⟨a, _, rfl, ha, g⟩ := h.split; obtain ⟨b, t, rfl, hb, g⟩ := g.split
        exact step.spec E ⟨(x, y, l), pair a (pair b t), ha, hb, g.le (by simp at hl; omega)⟩
theorem Lifted.round {l : List (Fp × Fp)} (n : ℕ) (h : Ev E v l (segs (2 * n)) c m) : Lifted E v (mergeRound l) (segs n)
    (.comp (round_made n).code (.pair (.comp c .fst) .snd)) (m + (2 ^ 13 * n + 30) + 5) (2 * n) :=
  call h fun w e => (round_made n).spec E ⟨l, w, e⟩
theorem four_made : Made (2 ^ 16) fun c => ∀ E (z : Held (segs 23)), Lifted E z.w (mergeRounds 4 z.a) (segs 2) c (2 ^ 18) 46 :=
  ⟨_, fun E z => ((Lifted.round 12 (ev_id (z.ok.le (z.ok.1.trans (by omega))))).bind fun a => (Lifted.round 6 (ev_snd a.ok)).bind fun b =>
    (Lifted.round 3 (ev_snd b.ok)).bind fun d => (Lifted.round 2 (ev_snd (d.ok.le (d.ok.1.trans (by omega))))).bind fun e =>
      Lifted.done (ev_snd e.ok)).le (by decide +kernel) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem less_made : Made (2 ^ 17) fun c => ∀ E (z : Held (_root_.Cost.both number (sized 64))), Lifted E z.w (z.a.1.less z.a.2) fp c (2 ^ 24) 48 :=
  ⟨_, fun E z => ((Lifted.call (ev_segments (x := z.a.1) (k := z.a.2) Ev.want Ev.want) fun w e =>
    (Lifted.round 12 (ev_id (e.le (e.1.trans (by omega))))).bind fun a => (Lifted.round 6 (ev_snd a.ok)).bind fun b =>
    (Lifted.round 3 (ev_snd b.ok)).bind fun d => (Lifted.round 2 (ev_snd (d.ok.le (d.ok.1.trans (by omega))))).bind fun e =>
    (Lifted.round 1 (ev_snd e.ok)).bind fun f => Lifted.done (ev_snd f.ok)).map (c' := .comp .fst fs) (m' := 5) fun y => by
      obtain ⟨_ | ⟨x, l⟩, w, h⟩ := y
      · obtain rfl := many_nil.1 h; exact ⟨_, _, rfl, ⟨rfl, (by decide : (num 0).size ≤ 45)⟩, le_rfl⟩
      · obtain ⟨a, _, rfl, g, -⟩ := h.split; exact ⟨_, _, rfl, g.1, le_rfl⟩).le (by decide +kernel) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem Lifted.less {x : Num Fp} {k : ℕ} (h : Ev E v (x, k) (_root_.Cost.both number (sized 64)) c m) :
    Lifted E v (x.less k) fp (.comp less_made.code (.pair (.comp c .fst) .snd)) (m + 2 ^ 24 + 5) 48 :=
  call h fun w e => less_made.spec E ⟨(x, k), w, e⟩
end MoulinMajority.Adaptive.Code.Replay
