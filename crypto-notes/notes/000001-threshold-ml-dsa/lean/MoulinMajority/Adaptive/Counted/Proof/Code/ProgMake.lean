-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ProgMake`.
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgBatch
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
namespace MoulinMajority.Adaptive.Code.Replay
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Function
open Cost.Data (code)
variable {α β γ : Type} {E : Library} {v u u' : Val} {c c' c'' : Code} {m m' m'' n d d' N M : ℕ}

def backOf (half : ℕ → Fp) : ℕ → Fp := below 128 fun i =>
  16412208652801 * ∑ k ∈ range 256, (11917613721794 : Fp) ^ ((2 * k + 1) * (i % 256)) * half (if k < 128 then k else 255 - k)
def squares (r : Row) (gm : ℕ → Fp) : Program Fp ((ℕ → Fp) × Fp) :=
  maskedOpen false 1 ((List.range 127).map fun i => (fun _ => ((r.sc1 : Fp) ^ 2)⁻¹ • gm (i + 1), fun _ => ((r.sc1 : Fp) ^ 2)⁻¹ • gm (i + 1))) 0
    >>= fun x => pure (gm, x 0)
theorem gram_eq' (r : Row) (s : ℕ → Fp) : gram r s = maskedOpen true 128 ((List.range 11).map fun b =>
    (fun k => scaleOf r b ^ 2 • slot s b k, fun k => slot s b (255 - k))) 0 >>= fun half => squares r (backOf half) := by
  refine congrArg₂ bind rfl (funext fun half => congrArg (squares r) (congrArg (below 128) (funext fun i => ?_)))
  rw [intt, inv256_eq, psiInv_eq, sum_range]; rfl
theorem gram_made : Made (2 ^ 17) fun c => ∀ E (z : Held (_root_.Cost.both row (lower 3100 fp))),
    Lifted E z.w (gram z.a.1 z.a.2) (_root_.Cost.both (capped 128 fp) fp) c (15 * 2 ^ 30) 129 :=
  ⟨_, fun E z => by
    rw [gram_eq']
    exact Lifted.le (Lifted.bind (Lifted.masked (M := 128) (by omega) (ev_fixed _) fun k _ => by
        have h0 : Ev E (pair z.w k.w) ((List.range 11).map fun b =>
            (scaleOf z.a.1 b ^ 2 • slot z.a.2 b k.a, slot z.a.2 b (255 - k.a))) (many two 11) _ _ := ev_range 11 fun b _ => by
          have h1 : Ev E (pair (pair z.w k.w) b.w) (scaleOf z.a.1 (11 - 1 - b.a)) fp _ _ := ev_scale gets
          have h2 : Ev E (pair (pair z.w k.w) b.w) (slot z.a.2 (11 - 1 - b.a) k.a) fp _ _ := ev_slot gets
          have h3 : Ev E (pair (pair z.w k.w) b.w) (slot z.a.2 (11 - 1 - b.a) (255 - k.a)) fp _ _ := ev_slot gets
          exact gets
        simp only [List.map_map, Function.comp_def, Pi.zero_apply]; exact gets)
      fun half => Lifted.keep (s := capped 128 fp) (f := squares z.a.1) (ev_capped (ev_fixed 128)
        (fun i l => by simp only [backOf, below, if_pos l]; exact gets) fun i l => if_neg (not_lt.2 l))
      fun gm => Lifted.bind (Lifted.masked (M := 1) (by omega) (ev_fixed _) fun k _ => by
        have h0 : Ev E (pair (pair (pair z.w half.w) gm.w) k.w) ((List.range 127).map fun i =>
            (((z.a.1.sc1 : Fp) ^ 2)⁻¹ • gm.a (i + 1), ((z.a.1.sc1 : Fp) ^ 2)⁻¹ • gm.a (i + 1))) (many two 127) _ _ :=
          ev_range 127 fun i _ => gets
        simp only [List.map_map, Function.comp_def, Pi.zero_apply]; exact gets) fun x => Lifted.done Ev.want)
      (by decide +kernel) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_left {x : α × β} {r s} (h : Ev E v x (_root_.Cost.both r s) c m) : Ev E v x.1 r (.comp .fst c) (m + 1 + 1) := inferInstance
theorem ev_right {x : α × β} {r s} (h : Ev E v x (_root_.Cost.both r s) c m) : Ev E v x.2 s (.comp .snd c) (m + 1 + 1) := inferInstance
theorem ev_twoPairs {x y z t : Fp} {g : Code} (h : Ev E v x fp c m) (h' : Ev E v y fp c' m') (h'' : Ev E v z fp c'' m'') (h₃ : Ev E v t fp g n) :
    Ev E v [(x, y), (z, t)] (many two 127) (.pair (.pair c c') (.pair (.pair c'' g) (.num 0))) (m + m' + m'' + n + 5) :=
  (((h.two h').two ((h''.two h₃).two (evNil (r := two) (k := 0)))).as fun _ ⟨_, _, e, ⟨_, _, e₁, a⟩, _, _, e₂, ⟨_, _, e₃, b⟩, g⟩ => by
    subst e; subst e₁; subst e₂; subst e₃
    exact (many.cons (r := two) (x := (x, y)) (u := pair _ _) a (many.cons (r := two) (x := (z, t)) (u := pair _ _) b g)).le (by simp)).le (by omega)
theorem keyTest_made : Made (2 ^ 17) fun c => ∀ E (z : Held (_root_.Cost.both row (_root_.Cost.both (lower 3 number) (lower 3 fp)))),
    Lifted E z.w (keyTest z.a.1 z.a.2.1 z.a.2.2) (capped 2 fp) c (2 ^ 27) 200 :=
  ⟨_, fun E z => by
    unfold keyTest
    exact Lifted.le (Lifted.bind (Lifted.tell (M := 2) (by omega) (ev_fixed _) fun i _ => by simp only [List.map_nil]; exact gets)
      fun o => Lifted.bind (Lifted.all (M := 4) (r := capped 2 two) (by omega) (ev_fixed _) fun n => Lifted.map
        (Lifted.call (ev_segments (ev_at (n := 3) Ev.want Ev.wantCode (by have := n.ok.2; omega)) gets) fun w e => four_made.spec E ⟨_, w, e⟩)
        fun l => ev_capped (ev_fixed 2) (fun j _ => by
          have h0 : Ev E (pair (pair (pair (pair z.w o.w) n.w) l.w) j.w) (0 : Fp × Fp) two _ _ := Ev.blank
          exact gets) fun j e => List.getD_eq_default _ _ (l.ok.1.trans e))
      fun l => Lifted.masked (M := 2) (by omega) (ev_fixed _) fun i _ => by
        have h1 : Ev E (pair (pair (pair z.w o.w) l.w) i.w) (l.a (2 * i.a) 0) two _ _ := Ev.want
        have h2 : Ev E (pair (pair (pair z.w o.w) l.w) i.w) (l.a (2 * i.a) 1) two _ _ := Ev.want
        have h3 : Ev E (pair (pair (pair z.w o.w) l.w) i.w) (l.a (2 * i.a + 1) 0) two _ _ := Ev.want
        have h4 : Ev E (pair (pair (pair z.w o.w) l.w) i.w) (l.a (2 * i.a + 1) 1) two _ _ := Ev.want
        have h5 : Ev E (pair (pair (pair z.w o.w) l.w) i.w) (-(l.a (2 * i.a + 1) 0).2) fp _ _ := gets
        have h6 : Ev E (pair (pair (pair z.w o.w) l.w) i.w) (if (o.a i.a).val < if i.a = 0 then z.a.1.cap0 else z.a.1.cap1 then 1 else 0 : Fp)
          fp _ _ := gets
        have h7 : Ev E (pair (pair (pair z.w o.w) l.w) i.w) [((l.a (2 * i.a) 0).2, (l.a (2 * i.a) 1).1),
          (-(l.a (2 * i.a + 1) 0).2, (l.a (2 * i.a + 1) 1).1)] (many two 127) _ _ :=
          ev_twoPairs (ev_right h1) (ev_left h2) h5 (ev_left h4)
        have h8 : Ev E (pair (pair (pair z.w o.w) l.w) i.w) ((l.a (2 * i.a) 0).1 - (l.a (2 * i.a + 1) 0).1 +
          if (o.a i.a).val < if i.a = 0 then z.a.1.cap0 else z.a.1.cap1 then 1 else 0) fp _ _ := gets
        exact (h7.two h8).as fun _ ⟨_, _, e, a⟩ => e ▸ a)
      (by decide +kernel) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem unroot3_made : Made 400 fun c => ∀ E (z : Held fp), Ev E z.w (cubeRoot z.a)⁻¹ fp c (2 ^ 20) :=
  ⟨_, fun E z => by rw [unroot3, show 12815110198613 = lit 12815110198613 from rfl]; exact Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def tritOn (u a sq : Fp) : Fp := 573881758233 * (u * a - u * u * sq)
theorem trit_made : Made 2000 fun c => ∀ E (z : Held (_root_.Cost.both fp (_root_.Cost.both fp fp))),
    Ev E z.w (tritOn (cubeRoot z.a.1)⁻¹ z.a.2.1 z.a.2.2) fp c (2 ^ 20 + 2 ^ 16) :=
  ⟨_, fun E z => by
    have h := (ev_pair (call1 (f := fun y => (cubeRoot y)⁻¹) (unroot3_made.spec E) (Ev.want : Ev E z.w z.a.1 fp _ _))
      (Ev.want : Ev E z.w z.a.2 (_root_.Cost.both fp fp) _ _)).once (f := fun y : Fp × Fp × Fp => tritOn y.1 y.2.1 y.2.2) (r' := fp)
      fun y => by unfold tritOn; exact gets
    exact h.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem trits_eq' (n : ℕ) (a : ℕ → Fp) : trits n a = mulShared n a a >>= fun sq => reveal n [(a, sq)] 0 >>= fun y =>
    need (∀ i < n, y i ≠ 0) >>= fun _ => pure (below n fun i => tritOn (cubeRoot (y i))⁻¹ (a i) (sq i)) := by
  refine congrArg₂ bind rfl (funext fun sq => congrArg₂ bind rfl (funext fun y => congrArg₂ bind rfl (funext fun _ =>
    congrArg pure (congrArg (below n) (funext fun i => ?_)))))
  rw [third_eq, tritOn, pow_two]; rfl
theorem trits_made : Made (2 ^ 14) fun c => ∀ E (z : Held (table fp : _root_.Cost.Rep (ℕ → Fp))),
    Lifted E z.w (trits 5632 (after 33 z.a)) (capped 5632 fp) c (6 * 2 ^ 30) 11264 :=
  ⟨_, fun E z => by
    rw [trits_eq']
    exact Lifted.le (Lifted.bind (Lifted.times (M := 5632) (by omega) (ev_fixed _) fun i _ => by simp only [after]; exact gets)
      fun sq => Lifted.bind (Lifted.tell (M := 5632) (by omega) (ev_fixed _) fun i _ => by
        simp only [List.map_cons, List.map_nil, after, Pi.zero_apply]; exact gets)
      fun y => Lifted.bind (f := fun _ => _) (Lifted.need Ev.wantCode) fun g => Lifted.done (ev_capped (ev_fixed 5632) (fun i l => by
        simp only [below, if_pos l]
        exact Ev.comp (e := (y.a i.a, after 33 z.a i.a, sq.a i.a)) (r := _root_.Cost.both fp (_root_.Cost.both fp fp)) (by simp only [after]; exact gets)
          fun w e => trit_made.spec E ⟨_, w, e⟩) fun i l => if_neg (not_lt.2 l)))
      (by decide +kernel) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def keyBits (e : ℕ → Fp) (i : ℕ) : Fp := bit (e i)
def gates (e : ℕ → Fp) : Program Fp (ℕ → (ℕ → Fp) × Fp) := all 6 fun c =>
  paired 22 (after (30720 + 44 * c) (keyBits e)) >>= fun p => Num.less ⟨22, after (30720 + 44 * c) (keyBits e), p⟩ P >>= fun lt =>
    revealBits 1 (fun _ => lt) >>= fun y => pure (p, y 0)
theorem gates_made : Made (2 ^ 18) fun c => ∀ E (z : Held (table fp : _root_.Cost.Rep (ℕ → Fp))),
    Lifted E z.w (gates z.a) (capped 6 (_root_.Cost.both (capped 22 fp) fp)) c (2 ^ 28) 1000 :=
  ⟨_, fun E z => Lifted.le (Lifted.all (M := 6) (by omega) (ev_fixed _) fun c => Lifted.bind
      (Lifted.times (M := 22) (by omega) (ev_fixed _) fun i _ => by simp only [after, keyBits]; exact gets)
      fun p => Lifted.bind (Lifted.less (by
        have h1 : Ev E (pair (pair z.w c.w) p.w) (⟨22, after (30720 + 44 * c.a) (keyBits z.a), p.a⟩ : Num Fp) number _ _ :=
          ev_number (Ev.upto (ev_num 22 6) (by omega)) (fun i => by simp only [after, keyBits]; exact Ev.want) fun i => Ev.want
        have h2 : Ev E (pair (pair z.w c.w) p.w) P (sized 64) _ _ := ev_num P 64 (by decide +kernel)
        exact Ev.want))
      fun lt => Lifted.bind (Lifted.good (Ev.upto (ev_num 1 2) (by omega)) fun _ => Ev.want) fun y => Lifted.done Ev.want)
      (by decide +kernel) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Replay
