import Cost.Proof.BoxDraw
import Cost.Proof.ShapeDep
import Moulin.Counted.IntPad
import Moulin.Counted.ShapeRecMore
import MoulinMajority.Counted.Proof.Programs.BackLaw
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Back
open Classical Finset Shared.Games Shared.GamesMoulin Common Cost.Val
open Cost.Data (code)
open scoped ENNReal
variable {Q α β σ : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {E : Library} {v : Val} {r : Cost.Rep β} {c c' c'' : Code}
  {a b n m m' m'' N N' : ℕ}

instance exBelow [C : Dice E] [h : Ev E v a (sized b) c n] : Cost.Ex E δ J v (sample (below a)) (sized b) (belowCode c) (n + 2 * b + 11) := by
  have H : Ev E v (a - 1) (fun k u => u = pair (num 0) (num k) ∧ k.size < b) (.pair (.num 0) (ap .sub c (.num 1))) _ :=
    ((ev_num 0 1).two (inferInstance : Ev E v (a - 1) (sized b) (ap .sub c (.num 1)) _)).as fun _ ⟨_, _, e, g, g'⟩ =>
      ⟨by rw [e, g.1, g'.1]; rfl, (sized_num.1 g').2⟩
  refine (Ex.drawn (f := b) H Val.nat ?_).mono (fun _ _ => id) (by omega)
  rintro _ ⟨rfl, e⟩
  refine ⟨by rw [(C.below _).1, PMF.map_comp]; rfl, (C.below _).2.trans_le e, fun w hw => ?_⟩
  rw [(C.below _).1] at hw
  obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
  exact sized_num.2 ⟨rfl, (Nat.size_le_size (Nat.le_of_lt_succ x.isLt)).trans_lt e⟩

def cells (N : ℕ) (r : Cost.Rep β) : Cost.Rep (ℕ → β) := fun f w => ∀ i ≤ N, r (f i) (w.get (num i).path)
class AtMost (a b : ℕ) : Prop where out : a ≤ b
instance : AtMost a a := ⟨le_rfl⟩
instance : AtMost 0 a := ⟨Nat.zero_le _⟩
instance (priority := 400) {f : ℕ → β} {x : ℕ} [Source v f] [h : Ev E v f (cells N r) c m] [h' : Ev E v x (upto N') c' m']
    [e : AtMost N' N] : Ev E v (f x) r (ap .get c c') (m + m' + 1 + 2 * wd N' + 1) := h.op .get h' fun _ _ hu hu' =>
  ⟨hu'.1 ▸ hu x (hu'.2.trans e.out), Nat.mul_le_mul_left 2 (upto_sized hu').2⟩
theorem Ev.iter {g : ℕ → β} (hn : Ev E v n (upto N) c'' m'') (h : Ev E v (g 0) r c' m')
    (step : ∀ i < n, ∀ s, r (g i) s → Ev E (pair (pair v (num i)) s) (g (i + 1)) r c m) :
    Ev E v (g n) r (upToBy c'' c' c) (N * (m + 2 * N.size + 17) + m' + m'' + 9) :=
  Ev.upToBy (fun i s => r (g i) s) hn h (fun _ => id) (fun i e s u => (step i e s u).as fun _ => id) fun _ => id
abbrev traceCode (n : ℕ) (c' c : Code) : Code := .comp .snd (upTo n (.comp (.pair .id (ap .put (.num 0) (.pair (.num 0) .id))) c')
  (.comp (.pair .snd (ap .put (.comp .snd (.comp .snd .fst)) (.pair (ap .add (.comp .snd (.comp .fst .fst)) (.num 1)) .snd)))
    (.pair .id (.comp c (.pair .fst (.comp .fst .snd))))))
theorem Ev.trace {g : ℕ → β} (h : Ev E v (g 0) r c' m')
    (step : ∀ i < n, ∀ s, r (g i) s → Ev E (pair (pair v (num i)) s) (g (i + 1)) r c m) :
    Ev E v g (Back.cells n r) (traceCode n c' c) (n * (m + 5 * n.size + 60) + m' + n.size + 30) := by
  have H := Ev.upTo (n := n) (x := ()) (e := g) (r' := fun g s => Back.cells n r g s.snd) (m := m + 3 * n.size + 40)
    (fun i s => r (g i) s.fst ∧ Back.cells i r g s.snd) (r := fun _ s => r (g 0) s.fst ∧ Back.cells 0 r g s.snd)
    (h.comp (c' := .pair .id (ap .put (.num 0) (.pair (.num 0) .id))) (m' := 10) fun w u =>
      ⟨pair w ((num 0).put (num 0).path w), _, rfl, ⟨u, fun i e => by
        obtain rfl : i = 0 := by omega
        rw [Val.snd, get_put, if_pos rfl]; exact u⟩, by simp [Val.fst, Val.snd, Val.size]⟩) (fun _ => id)
    (c := .comp (.pair .snd (ap .put (.comp .snd (.comp .snd .fst)) (.pair (ap .add (.comp .snd (.comp .fst .fst)) (.num 1)) .snd)))
      (.pair .id (.comp c (.pair .fst (.comp .fst .snd))))) (fun i e s ⟨u, u'⟩ => by
      obtain ⟨w, j, h1, h2, h3⟩ := (step i e _ u).out
      have := Nat.size_le_size e.le; have := Nat.size_le_size (show i + 1 ≤ n from e)
      refine ⟨pair w (s.snd.put (num (i + 1)).path w), 1 + (5 + j + 1) + 1 + (1 + (5 + (5 + (Nat.size 1 + 1) + 1 +
        (i.size + Nat.size 1 + 1) + 1 + 1 + 1) + 1 + 2 * ((i + 1).size + 1) + 1) + 1) + 1, ?_, ⟨h2, fun k hk => ?_⟩,
        by rw [Nat.size_one]; omega⟩
      · simp only [run]
        show ((((run E c (pair (pair v (num i)) s.fst)).bind _).bind _).bind _) = _
        rw [h1]; rfl
      · rw [Val.snd, get_put]; split_ifs with e'
        · rw [Val.num.inj e']; exact h2
        · exact u' k (Nat.le_of_lt_succ (lt_of_le_of_ne hk fun e'' => e' (congrArg num e'')))) fun _ u => u.2
  refine (H.comp (c' := .snd) (m' := 1) fun w u => ⟨_, _, rfl, u, le_rfl⟩).le ?_
  have := Nat.mul_le_mul_left n (show m + 3 * n.size + 40 + 2 * n.size + 17 ≤ m + 5 * n.size + 60 by omega)
  omega
theorem Ev.call {u : Val} {cv cx : Code} {k mx x : ℕ} {e : β} (hv : run E cv u = pure (v, k)) (hx : Ev E u x (sized a) cx mx)
    (h : Ev E (pair v (num x)) e r c m) : Ev E u e r (.comp c (.pair cv cx)) (k + mx + m + 2) := by
  have H : Ev E u () (fun _ w => w = v) cv k := ⟨_, _, hv, rfl, le_rfl⟩
  exact ((H.two hx).comp fun _ ⟨_, _, e, g, g'⟩ => by rw [e, g, g'.1]; exact h).le (by omega)
abbrev cellsCode (n : ℕ) (c : Code) : Code := traceCode n (.comp c (.pair .id (.num 0)))
  (.comp c (.pair (.comp .fst .fst) (ap .add (.comp .snd .fst) (.num 1))))
theorem Ev.cells {f : ℕ → β} (h : ∀ i ≤ n, Ev E (pair v (num i)) (f i) r c m) :
    Ev E v f (Back.cells n r) (cellsCode n c) ((n + 1) * (m + 6 * n.size + 80) + 40) := by
  refine (Ev.trace (m := m + n.size + 20) (Ev.call (k := 1) rfl (ev_num 0 1) (h 0 n.zero_le)) fun i e s _ => ?_).le ?_
  · have : Has (upto n) i (num i) := ⟨rfl, e.le⟩
    exact (Ev.call (k := 3) rfl (inferInstance : Ev E _ (i + 1) (sized _) _ _) (h (i + 1) e)).le (by simp only [wd_eq]; omega)
  · rw [show m + n.size + 20 + 5 * n.size + 60 = m + 6 * n.size + 80 by omega, Nat.add_mul]; omega

instance {k K : ℕ} [h : Up E v k K c m] : Ev E v (2 ^ k) (sized (2 + K)) (ap .shl (.num 1) c) (2 + m + 1 + (2 + wd K + K) + 1) :=
  ((ev_num 1 2).shl (h.ev.as fun _ => upto_sized) h.ev.most).as fun _ t => by rwa [one_mul] at t
theorem seek_made (n B : ℕ) : Made (8 * (wd n + wd B) + 200) fun c => ∀ (E : Library) S x a b u w, cells n (sized a) S u → sized b x w →
    Ev E (pair u w) (seek S n B x B) (upto n) c (B * (a + b + 40 * (wd n + B) + 400) + B + 20) := by
  apply Exists.intro; refine ⟨fun E S x a b u w h h' => ?_, ?_⟩
  · have : Has _ S u := ⟨h⟩; have : Has _ x w := ⟨h'⟩
    have : Fixed n := ⟨⟩; have : Fixed B := ⟨⟩
    have sB : B.size ≤ B := Nat.size_le.2 Nat.lt_two_pow_self
    apply Ev.le
    · apply Ev.iter (g := seek S n B x) (N := B) (m := a + b + 40 * wd n + 38 * B + 383) evFixedUpto
        (c' := .num 0) ⟨_, 1, rfl, ⟨rfl, Nat.zero_le _⟩, le_rfl⟩
      intro i e s g
      have : Has (upto n) (seek S n B x i) s := ⟨g⟩; have : Has (upto B) i (num i) := ⟨rfl, e.le⟩
      rw [seek]; generalize seek S n B x i = t at *
      refine Ev.mono inferInstance (fun _ k => ⟨k.1, by have := g.2; split_ifs <;> omega⟩) ?_
      simp only [wd_eq]; omega
    · have := Nat.mul_le_mul_left B (show a + b + 40 * wd n + 38 * B + 383 + 2 * B.size + 17 ≤ a + b + 40 * (wd n + B) + 400 by omega)
      rw [wd_eq B]; omega
  · exact Sized.out.trans (by simp only [wd_eq, Nat.size_one, Nat.size_zero]; omega)
instance {S : ℕ → ℕ} {x B : ℕ} [h : Ev E v S (cells n (sized a)) c m] [h' : Ev E v x (sized b) c' m'] :
    Ev E v (seek S n B x B) (upto n) (.comp (seek_made n B).code (.pair c c'))
      (m + m' + 1 + (B * (a + b + 40 * (wd n + B) + 400) + B + 20) + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ (seek_made n B).spec E S x a b u w g g'
instance {S : ℕ → ℕ} {l B : ℕ} {r : Cost.Rep ℕ}
    [h : Cost.Ex E δ J v (sample ((below (S n - S l)).map fun u => seek S n B (S l + u) B)) r c m] : Cost.Ex E δ J v (sample (choice S l n B)) r c m := h

theorem alike_walk (g : σ → PMF β) (d : σ → β → σ) : ∀ (n : ℕ) (s : σ),
    Alike (sample (walk g d n s) : Prog Q R _) (walk (fun s => sample (g s)) d n s)
  | 0, _ => .sure _ _
  | n + 1, s => (alike_bind _ _).trans (Alike.bind_right _ fun x =>
      (alike_bind _ _).trans (Alike.bind (alike_walk g d n _) fun _ => .sure _ _))
theorem mute_walk (g : σ → PMF β) (d : σ → β → σ) : ∀ (n : ℕ) (s : σ), Cost.Mute (walk (fun s => sample (g s)) d n s : Prog Q R _)
  | 0, _ => trivial
  | n + 1, _ => fun _ => Cost.Mute.bind (f := fun _ => .ret _) (fun _ => trivial) (mute_walk g d n _)
abbrev walkBody (c c' : Code) : Code := .comp (.pair (.num 1) (.pair
    (.pair (.comp .fst (.comp .fst .fst)) (ap .add (.comp .snd (.comp .fst .fst)) (.num 1)))
    (.pair (.comp c' (.pair (.pair (.comp .fst (.comp .fst .fst)) (.comp .fst (.comp .snd .fst))) .snd))
      (ap .put (.comp .snd (.comp .snd .fst)) (.pair (.comp .snd (.comp .fst .fst)) .snd)))))
  (.pair .id (.comp c (.pair (.comp .fst .fst) (.comp .fst .snd))))
variable {g : σ → Prog Q R β} {d : σ → β → σ} {S : Cost.Rep σ}
theorem again_walk (h : ∀ z : Held S, Cost.Ex E δ J (pair v z.w) (g z.a) r c m)
    (h' : ∀ (z : Held S) (y : Held r), Ev E (pair (pair v z.w) y.w) (d z.a y.a) S c' m') :
    ∀ (k i : ℕ) (s : σ) (u t : Val), i + k ≤ N → S s u →
    Sim δ J (fun X (y : Val × ℕ) e => (∀ j : Fin k, r (X j) (y.1.snd.snd.get (num (i + j)).path)) ∧
      (∀ j < i, y.1.snd.snd.get (num j).path = t.get (num j).path) ∧ y.2 + e ≤ k * (m + m' + 4 * N.size + 70) + 1)
      (walk g d k s) (again (run E (walkBody c c')) k (pair (pair v (num i)) (pair u t)))
  | 0, i, s, u, t, _, _ => .ret ⟨fun j => j.elim0, fun _ _ => rfl, by simp⟩
  | k + 1, i, s, u, t, hk, hs => by
    have s1 := Nat.size_le_size (show i ≤ N by omega); have s2 := Nat.size_le_size (show k + 1 ≤ N by omega)
    have one : Sim δ J (fun b (y : Val × ℕ) e => ∃ w u', y.1 = pair (num 1) (pair (pair v (num (i + 1))) (pair u' (t.put (num i).path w))) ∧
        r b w ∧ S (d s b) u' ∧ y.2 + e ≤ m + m' + 3 * N.size + 70) (g s) (run E (walkBody c c') (pair (pair v (num i)) (pair u t))) := by
      rw [← Sim.bind_ret (g s)]
      refine Sim.next ((h ⟨s, u, hs⟩).after (k := 7) rfl) fun b w j e hb hj => ?_
      obtain ⟨u', j', h1, h2, h3⟩ := (h' ⟨s, u, hs⟩ ⟨b, w, hb⟩).out
      simp only [run]
      change Sim _ _ _ _ (((((run E c' (pair (pair v u) w)).bind _).bind _).bind _).bind _)
      rw [show run E c' (pair (pair v u) w) = _ from h1]
      exact .ret ⟨w, u', rfl, hb, h2, by simp only [Op.run, Val.snd, Val.fst, Val.nat, Val.size, Nat.size_one]; omega⟩
    rw [again]
    refine Sim.bind one ?_
    rintro b ⟨_, j⟩ e ⟨w, u', rfl, h1, h2, h3⟩
    change Sim _ _ _ _ (Prog.bind (if num 1 = num 0 then _ else _) _)
    rw [if_neg (by simp)]
    refine ((again_walk h h' k (i + 1) _ u' (t.put (num i).path w) (by omega) h2).maps _ _).mono ?_
    rintro _ _ g' ⟨a', z, ⟨h3, h4, h5⟩, rfl, rfl⟩
    refine ⟨fun j => ?_, fun j hj => ?_, by simp only [Nat.succ_mul] at *; omega⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · change r b (z.1.snd.snd.get (num i).path); rw [h4 i (by omega), get_put, if_pos rfl]; exact h1
      · have := h3 j; rwa [Nat.add_right_comm] at this
    · change z.1.snd.snd.get _ = _; rw [h4 j (by omega), get_put, if_neg (by simp; omega)]
abbrev walkCode (cn cs c c' : Code) : Code :=
  .comp (.comp .snd .snd) (.comp (.loop (walkBody c c')) (.pair cn (.pair (.pair .id (.num 0)) (.pair cs (.num 0)))))
theorem Ex.walk {s : σ} {cs : Code} {ms : ℕ} (hn : Ev E v n (upto N) c'' m'') (hs : Ev E v s S cs ms)
    (h : ∀ z : Held S, Cost.Ex E δ J (pair v z.w) (g z.a) r c m)
    (h' : ∀ (z : Held S) (y : Held r), Ev E (pair (pair v z.w) y.w) (d z.a y.a) S c' m') :
    Cost.Ex E δ J v (Back.walk g d n s) (table r) (walkCode c'' cs c c') (N * (m + m' + 4 * N.size + 70) + m'' + ms + 16) := by
  obtain ⟨_, j, g1, ⟨rfl, g2⟩, g3⟩ := hn.out; obtain ⟨u, j', g4, g5, g6⟩ := hs.out
  refine ⟨?_⟩
  simp only [run, g1, g4]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (again (run E (walkBody c c')) n (pair (pair v (num 0)) (pair u (num 0)))) _) _)
  refine ((again_walk (N := N) h h' n 0 s u (num 0) (by omega) g5).right' _).right _ ?_
  rintro X _ e ⟨y, ⟨h1, -, h2⟩, rfl⟩
  have := Nat.mul_le_mul_right (m + m' + 4 * N.size + 70) g2
  exact ⟨fun j => by have := h1 j; rwa [Nat.zero_add] at this, by simp only [Nat.size_zero]; omega⟩
end MoulinMajority.Counted.Programs.Back
