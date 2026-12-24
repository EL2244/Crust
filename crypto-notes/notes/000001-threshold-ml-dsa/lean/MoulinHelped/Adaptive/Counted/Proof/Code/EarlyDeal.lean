-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.EarlyDeal`.
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyPad
import MoulinHelped.Adaptive.Counted.Proof.Code.PlayMore
import MoulinHelped.Adaptive.Static.Proof.Findings.Deal
import MoulinHelped.Adaptive.Static.Proof.Soundness.CountBad
import MoulinHelped.Counted.Proof.Programs.AlgDot
import MoulinHelped.Counted.Proof.Programs.ProgDot
open Cost MoulinMajority MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {r : _root_.Cost.Rep γ} {c₁ c₂ c₃ c₄ : Code} {m₁ m₂ m₃ m₄ : ℕ} {t : Task G}

abbrev bySeat (c c' : Code) : Code := walk c (.num 0) (ap .put (.comp .snd .fst) (.pair .snd (atCell c')))
theorem ev_bySeat {l : List (Party G)} {f : Party G → γ} [p : Narrow' r s] (h : Ev E v l (many (seatOf t) n) c m)
    (h' : ∀ z : Held (seatOf t), z.a ∈ l → Ev E (pair v z.w) (f z.a) r c' m') :
    Ev E v f (fun f w => w.size ≤ n * (s + 1028) + 1 ∧ ∀ j, if j ∈ l then r (f j) (w.get (code j).path) else w.get (code j).path = num 0)
      (bySeat c c') (m + n * (m' + n.size + 600) + 17) :=
  (h.walk (x := ()) (s₀ := fun _ s => s = num 0) (m' := 1) (m'' := 3 + (1 + (5 + m' + 1) + 1) + 1 + 514 + 1)
    (fun d u => u.size ≤ d.length * (s + 1028) + 1 ∧ ∀ x, if x ∈ d then r (f x) (u.get (code x).path) else u.get (code x).path = num 0)
    ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ e => by subst e; exact ⟨by simp [Val.size], fun _ => by simp [get_zero]⟩)
    (fun d y t e u s g g' => (Ev.soFar (e := ()) (s := fun _ t => t = s) rfl).op .put
      ((ev_snd (x := ()) (r := fun _ t => t = u) rfl).two (h' ⟨y, u, g⟩ (by simp [e])).atCell) fun s' _ e₁ ⟨u', z, e₂, e₃, q⟩ => by
        obtain rfl : s = s' := e₁.symm; obtain rfl : u = u' := e₃.symm; subst e₂
        have := size_put z (code y).path s; have := length_path (code y); have := g.1.2; have := p.out _ _ q; have := g'.1
        have e₄ := g.1.1; subst e₄
        refine ⟨⟨?_, fun x => ?_⟩, ?_⟩
        · simp only [Op.run, Val.fst, Val.snd, List.length_append, List.length_singleton, Nat.succ_mul]; omega
        · simp only [Op.run, Val.fst, Val.snd, get_put, Inj.out.eq_iff]
          by_cases q' : x = y
          · subst q'; simpa using q
          · simpa [q'] using g'.2 x
        · simp only [Op.run, Val.fst]; omega)
    fun _ g => ⟨g.1.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ h.long)), g.2⟩).le (by
      have := Nat.mul_le_mul_left n (show 3 + (1 + (5 + m' + 1) + 1) + 1 + 514 + 1 + n.size + 23 ≤ m' + n.size + 600 by omega); omega)
theorem per_le (a b : ℕ) : ceilDiv a b ≤ a := by
  unfold ceilDiv
  rcases b with _ | b
  · simp
  · rcases a with _ | a
    · exact (Nat.div_eq_of_lt (by omega)).le
    · exact Nat.div_le_of_le_mul (by have := Nat.zero_le (b * a); rw [Nat.succ_mul, Nat.mul_succ]; omega)
scoped instance [h' : Up E v a N c' m'] [h : Ev E v ((a + b - 1) / b) (sized k) c m] :
    Ev E v (ceilDiv a b) (upto N) c m := Ev.upto h ((per_le a b).trans h'.ev.most)

variable {x : Ctx G} {y : Bool} {i : Party G}
theorem curve_cell (e n : ℕ) : x.o.curve x.t x.i y e n = (((x.t.seeded y x.i).map fun a =>
    (weight G.point (x.t.seeded y x.i).toFinset a e, (x.o.streams a).1 (.point y))).map fun z => z.1 * nth z.2 n).sum := by
  rw [PartyState.curve, MoulinMajority.through, Finset.sum_apply, List.sum_toFinset _ (seeded_nodup ..), List.map_map]; rfl
theorem seekTo (E : Library) (v : Val) (a N : ℕ) [h : Up E v a k c m] [e : Le k N] : Ev E v a (upto N) c m :=
  h.ev.as fun _ u => ⟨u.1, u.2.trans e.out⟩
def fullest (t : Task G) (y : Bool) : ℕ := max (t.plan.count t y).1 (t.plan.count t y).2
def deepest (t : Task G) (y : Bool) : ℕ := ceilDiv (fullest t y) t.width
def bulk (t : Task G) (y : Bool) : ℕ := if t.receivers = ∅ then (if y then 240204 else 2200000) else if y then 382464 else 1024
def span (t : Task G) (y : Bool) : ℕ := if t.receivers = ∅ then bulk t y else if y then 5976 else 16
theorem bulk_le (h : view t w) (y : Bool) : fullest t y ≤ bulk t y ∧ (t.degree y + 1) * deepest t y ≤ bulk t y ∧ bulk t y ≤ 2200000 := by
  have h1 := width_eq h.fair.ok h.ok; have h2 := h.width.2; have h3 := h.k1.2; have h4 := h.k2.2; have h5 := h.tries.2; have h9 := h.guards.1.2; have h10 := h.guards.2.2
  have h6 : t.degree y ≤ 63 := by cases y; exacts [h.degree.1.2, h.degree.2.1.2]
  have h7 := Nat.mul_div_le (fullest t y + t.width - 1) t.width
  have h8 := Nat.mul_le_mul (Nat.succ_le_succ h6) (per_le (fullest t y) t.width)
  have plain (e : t.receivers = ∅) (e' : t.degree y = t.f) (g : fullest t y ≤ if y then 240076 else 2199872) :
      fullest t y ≤ bulk t y ∧ (t.degree y + 1) * deepest t y ≤ bulk t y ∧ bulk t y ≤ 2200000 := by
    have := Nat.mul_le_mul_right (deepest t y) (show t.degree y + 1 ≤ t.width by have := h1.2.2 e; omega)
    rw [bulk, if_pos e]; unfold deepest ceilDiv at *; split_ifs at g ⊢ <;> omega
  cases t with
  | keygen ρ => exact plain rfl (by cases y <;> rfl) (by cases y <;> simp only [fullest, Plan.count, Task.plan] at * <;> simp <;> omega)
  | batch S key K =>
    obtain ⟨K, _, _, _⟩ := K
    exact plain rfl (by cases y <;> rfl) (by cases y <;> simp only [fullest, Plan.count, Task.plan, Task.attempts] at * <;> simp <;> omega)
  | reshare S key ρ =>
    rw [bulk, if_neg (show ¬ (Task.reshare S key ρ).receivers = ∅ from h.ok.2.2.2.2.2.ne_empty)]; unfold deepest
    cases y
    · simp [fullest, Plan.count, Nat.le_zero.1 (per_le 0 _)]
    · simp only [fullest, Plan.count] at *; simp at *; omega
theorem span_le (h : view t w) (y : Bool) : fullest t y ≤ span t y ∧ span t y ≤ 2200000 := by
  have := bulk_le h y
  unfold span; split_ifs with e e'
  · omega
  all_goals
    cases t with
    | reshare S key ρ => cases y <;> simp [fullest, Plan.count] at *
    | _ => exact absurd rfl e
theorem deepest_le (h : view t w) (y : Bool) : deepest t y ≤ bulk t y := (per_le ..).trans (bulk_le h y).1
theorem per_mono (h : a ≤ b) : ceilDiv a n ≤ ceilDiv b n := Nat.div_le_div_right (by omega)
theorem lt_deepest (h : view t w) (e : n < fullest t y) : n / t.width < deepest t y := by
  have := width_eq h.fair.ok h.ok
  have h1 := Nat.div_mul_le_self n t.width
  exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.succ_mul]; omega)
scoped instance [h : Ev E v (max (t.plan.count t y).1 (t.plan.count t y).2) (sized k) c m] [h' : Ev E v t view c' m'] :
    Ev E v (fullest t y) (upto (2 ^ 22)) c m := let ⟨_, _, _, u, _⟩ := h'.out; h.upto ((bulk_le u y).1.trans ((bulk_le u y).2.2.trans (by decide)))
scoped instance [h : Ev E v ((fullest t y + t.width - 1) / t.width) (sized k) c m] [h' : Ev E v t view c' m'] :
    Ev E v (deepest t y) (upto (2 ^ 22)) c m := let ⟨_, _, _, u, _⟩ := h'.out; h.upto ((deepest_le u y).trans ((bulk_le u y).2.2.trans (by decide)))
theorem nest_le {J S M : ℕ} (h : J * S ≤ M) (h' : S ≤ M) : S * (J * a + b) ≤ M * (a + b) := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm S J, Nat.mul_add]; exact Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ h')
theorem curve_made : Made 20000 fun g => ∀ (G : Setup) E M (x : Ctx G) (y : Bool) (e n : ℕ) u₁ u₂ u₃ u₄, Has ctx0 x u₁ → Has (sized 2) y u₂ →
    Has (upto 128) e u₃ → Has (upto (2 ^ 22)) n u₄ → (x.t.degree y + 1) * n ≤ M →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (x.o.curve x.t x.i y e) (lower n twin) g (M * 9250 + 2 ^ 29) := by
  apply Exists.intro; refine ⟨fun G E M x y e n u₁ u₂ u₃ u₄ hx _ _ hn l => ?_, ?_⟩
  · have h6 : x.t.degree y ≤ 63 := by cases y; exacts [hx.out.1.degree.1.2, hx.out.1.degree.2.1.2]
    have h0 := Ev.le (n := 2 ^ 29 - 100) ((seekAs E (pair (pair (pair u₁ u₂) u₃) u₄) ((x.t.seeded y x.i).map fun a =>
      (weight G.point (x.t.seeded y x.i).toFinset a e, (x.o.streams a).1 (.point y))) (many (_root_.Cost.both twin (table twin)) 64)).as
      (r' := many (_root_.Cost.both twin (table twin)) (x.t.degree y + 1)) fun _ p => p.le (by rw [List.length_map, Task.seeded, List.length_take]; omega)) (by decide +kernel)
    have h1 := fun w (i : Held (upto (2 ^ 22))) (z : Held (_root_.Cost.both twin (table twin) : _root_.Cost.Rep (Twin × (Fin (2 ^ 21) → Twin)))) =>
      Ev.le (n := 160) (seekAs E (pair (pair w i.w) z.w) (z.a.1, nth z.a.2 i.a) (_root_.Cost.both twin twin)) (by decide +kernel)
    have : n.size ≤ 23 := Nat.size_le.2 (by have := hn.out.2; omega)
    have h2 := nest_le (a := 3143) (b := 6100) l (le_trans (Nat.le_mul_of_pos_left n (by omega)) l)
    have h3 : n * ((x.t.degree y + 1) * 3143 + 6100) + (3 + 10) ≤ M * 9250 + 20 := Nat.add_le_add (h2.trans (Nat.mul_le_mul_left M (by omega))) (by omega)
    refine (h0.keep fun u p => Ev.le (n := M * 9250 + 20) (ev_lower (N := n) (m := (x.t.degree y + 1) * 3143 + 5923)
      (⟨_, 3, rfl, ⟨hn.out.1, le_rfl⟩, le_rfl⟩ : Ev E _ n _ (.comp .snd .fst) 3) fun i _ => (curve_cell e i.a).symm ▸
        (ev_dotT (⟨_, 3, rfl, p, le_rfl⟩ : Ev E _ _ _ (.comp .snd .fst) 3) (by omega) fun z _ => h1 _ ⟨i.a, i.w, i.ok.1, i.ok.2.trans hn.out.2⟩ z).le
          (by omega)) (le_trans (by clear h2 h3; rw [Nat.add_assoc]; exact sum_le (by omega) le_rfl) h3)).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_curve' {e : ℕ} (h₁ : Ev E v x ctx0 c₁ m₁) (h₂ : Ev E v y (sized 2) c₂ m₂) (h₃ : Ev E v e (upto 128) c₃ m₃)
    (h₄ : Ev E v (deepest x.t y) (upto (2 ^ 22)) c₄ m₄) : Ev E v (x.o.curve x.t x.i y e) (lower (deepest x.t y) twin)
      (.comp curve_made.code (.pair (.pair (.pair c₁ c₂) c₃) c₄)) (m₁ + m₂ + m₃ + m₄ + (bulk x.t y * 9250 + 2 ^ 29) + 4) :=
  use4 h₁ h₂ h₃ h₄ fun _ _ _ _ p₁ p₂ p₃ p₄ => curve_made.spec G E _ x y e _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ (bulk_le p₁.1 y).2.1
theorem entry_made : Made 60000 fun g => ∀ (G : Setup) E (x : Ctx G) (y : Bool) (j : Party G) u₁ u₂ u₃, Has ctx0 x u₁ → Has (sized 2) y u₂ →
    Has (seatOf x.t) j u₃ → Ev E (pair (pair u₁ u₂) u₃) (x.t.plan.entry x.t x.i x.o y j) vals g (bulk x.t y * 10400 + (2 ^ 29 + 2 ^ 22)) := by
  apply Exists.intro; refine ⟨fun G E x y j u₁ u₂ u₃ hx _ _ => ?_, ?_⟩
  · have e := deepest_le hx.out.1 y; have e' := (bulk_le hx.out.1 y).2.2
    have h0 := Ev.le (n := 2000) (seekTo E (pair (pair u₁ u₂) u₃) (deepest x.t y) (2 ^ 22)) (by decide +kernel)
    have h1 := ev_curve' (Ev.le (n := 9) (seek E (pair (pair u₁ u₂) u₃) x) (by decide)) (Ev.le (n := 9) (seek E _ y) (by decide))
      (Ev.le (n := 600) (seekTo E _ (G.point j) 128) (by decide +kernel)) h0
    have h2 := Ev.le (n := 5000) (seekAs E (pair (pair u₁ u₂) u₃) ((x.o.streams j).1 (.deal y), ceilDiv (x.t.plan.count x.t y).1 x.t.width,
      ceilDiv (x.t.plan.count x.t y).2 x.t.width) (_root_.Cost.both (table twin) (_root_.Cost.both (upto (2 ^ 22)) (upto (2 ^ 22))))) (by decide +kernel)
    have h3 := fun (z : Held (_root_.Cost.both (_root_.Cost.both (lower (deepest x.t y) twin) (upto (2 ^ 22))) (_root_.Cost.both (table twin) (_root_.Cost.both (upto (2 ^ 22)) (upto (2 ^ 22)))) :
        _root_.Cost.Rep ((Vals × ℕ) × (Fin (2 ^ 21) → Twin) × ℕ × ℕ))) (i : Held (upto (2 ^ 22))) (l : i.a < deepest x.t y) =>
      have := ev_at (E := E) (v := pair z.w i.w) (f := z.a.1.1) (r := twin) (x := i.a) Ev.want Ev.wantCode l
      Ev.le (n := 1000) (hold (fun s : Twin => ((if i.a < z.a.2.2.1 then s.1 else 0, if i.a < z.a.2.2.2 then s.2 else 0) : Twin))
        (seekAs E (pair z.w i.w) (z.a.1.1 i.a + nth z.a.2.1 i.a) twin) fun s => seekAs E _ _ twin) (by decide +kernel)
    refine ((Ev.le (n := 2 ^ 21) (seek E _ (x.t.Unseeded y x.i j)) (by decide +kernel)).branch (fun _ => test_zero) (fun g =>
      (ev_pair (ev_pair h1 h0) h2).comp fun u p => (ev_vals (N := bulk x.t y) (x := cut (ceilDiv (x.t.plan.count x.t y).1 x.t.width,
        ceilDiv (x.t.plan.count x.t y).2 x.t.width) (x.o.curve x.t x.i y (G.point j) + nth ((x.o.streams j).1 (.deal y))))
        (⟨_, 3, rfl, ⟨p.1.2.1, e⟩, le_rfl⟩ : Ev E u _ _ (.comp .snd .fst) 3)
        (e'.trans (by decide)) (fun i l => h3 ⟨_, u, p⟩ ⟨i.a, i.w, i.ok.1, i.ok.2.trans (e'.trans (by decide))⟩ l) fun i l => cut_zero
          ((per_mono (le_max_left ..)).trans l) ((per_mono (le_max_right ..)).trans l)).as
        fun _ q => by rw [Plan.entry, if_pos g]; exact q) fun g => ev_vals0.as fun _ q => by rw [Plan.entry, if_neg g]; exact q).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem entries_made : Made 70000 fun g => ∀ (G : Setup) E (x : Ctx G) (y : Bool) u₁ u₂, Has ctx0 x u₁ → Has (sized 2) y u₂ →
    Ev E (pair u₁ u₂) (x.t.plan.entry x.t x.i x.o y) entries g (bulk x.t y * 1331200 + (2 ^ 36 + 2 ^ 30)) :=
  ⟨_, fun G E x y u₁ u₂ _ _ => ((ev_bySeat (Ev.le (n := 100) (seek E (pair u₁ u₂) (x.t.dealtTo y)) (by decide +kernel)) fun z _ =>
    entry_made.spec G E x y z.a u₁ u₂ z.w inferInstance inferInstance ⟨z.ok⟩).mono (fun _ p => ⟨fun j => by
      have := p.2 j; split_ifs at this with e
      · exact this
      · rw [this, Plan.entry, if_neg fun q => e q.2.1]; exact vals_zero, p.1.trans (by norm_num)⟩)
      (by rw [show Nat.size 128 = 8 by decide +kernel]; omega)), Sized.out.trans (by decide +kernel)⟩
theorem ev_sides {f : Bool → γ} (h : Ev E v (f false) r c m) (h' : Ev E v (f true) r c' m') : Ev E v f (sides r) (.pair c c') (m + m' + 1) :=
  (h.two h').as fun _ ⟨_, _, e, p, q⟩ => e ▸ ⟨p, q, rfl⟩
theorem dealt_made : Made 150000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has ctx0 x u →
    Ev E u (fun b => x.t.plan.entry x.t x.i x.o b) (sides entries) g (99 * 2 ^ 35) :=
  ⟨_, fun G E x u h => (ev_sides (use2 (ev_id h.out) (ev_bool false) fun _ _ p q => entries_made.spec G E x false _ _ ⟨p⟩ ⟨q⟩)
    (use2 (ev_id h.out) (ev_bool true) fun _ _ p q => entries_made.spec G E x true _ _ ⟨p⟩ ⟨q⟩)).le (by
      unfold bulk; split_ifs <;> first | omega | contradiction),
    Sized.out.trans (by decide +kernel)⟩

scoped instance (priority := 1100) [e : Fact (0 < b)] [h : Ev E v a (sized k) c m] [h' : Up E v b N c' m'] :
    Ev E v (a % b) (sized (wd N)) (ap .mod c c') (m + m' + 1 + k * wd N + 1) :=
  have := h'.ev
  (inferInstance : Ev E v (a % b) (sized k) (ap .mod c c') _).as fun _ u =>
    upto_sized ⟨(sized_num.1 u).1, (Nat.mod_lt a e.out).le.trans h'.ev.most⟩
def mixed (t : Task G) (y : Bool) (l : List (ℕ × Vals)) : Vals :=
  cut (t.plan.count t y) fun n => (l.map fun z => (z.1 : Twin) ^ (n % t.width) * z.2 (n / t.width)).sum
theorem outputs_eq {l : List (Party G)} (e : l.Nodup) (got : Party G → Vals) :
    t.plan.outputs t y l got = mixed t y (l.map fun j => (G.point j, got j)) := by
  unfold Plan.outputs mixed; congr 1; funext n; rw [List.sum_toFinset _ e, List.map_map]; rfl
theorem mixed_made : Made 5000 fun g => ∀ (G : Setup) E p (t : Task G) (y : Bool) l u₁ u₂ u₃, Has view t u₁ → Has (sized 2) y u₂ →
    Has (many (_root_.Cost.both (upto 128) (lower p twin)) 128) l u₃ → deepest t y ≤ p →
    Ev E (pair (pair u₁ u₂) u₃) (mixed t y l) vals g (span t y * 402000 + 3 * 2 ^ 30) := by
  apply Exists.intro; refine ⟨fun G E p t y l u₁ u₂ u₃ h _ _ e => ?_, ?_⟩
  · have hw := width_eq h.out.fair.ok h.out.ok; have hw' := h.out.width.2
    have : Fact (0 < t.width) := ⟨by omega⟩
    have b := span_le h.out y
    have h1 := fun z : Held (_root_.Cost.both (upto 128) (lower p twin)) => ev_pair (ev_lower (f := fun k => (z.a.1 : Twin) ^ k) (ev_upto (N := 128) (by decide)) fun k _ =>
      seekAs E (pair (pair (pair (pair u₁ u₂) u₃) z.w) k.w) _ twin) (seek E _ z.a.2)
    have h2 := Ev.le (n := 3 * 2 ^ 30 - 1000) (seek E (pair (pair u₁ u₂) u₃) (l.map fun z => (fun k => (z.1 : Twin) ^ k, z.2))) (by decide +kernel)
    have h3 := fun w (s : Held (_root_.Cost.both (upto 127) (upto (2 ^ 22)))) (z : Held (_root_.Cost.both (lower 128 twin) (lower p twin))) (q : s.a.2 < p) =>
      Ev.le (n := 90) (ev_pair (seekAs E (pair (pair w s.w) z.w) (z.a.1 s.a.1) twin) (ev_at (E := E) (v := pair (pair w s.w) z.w) (f := z.a.2) (r := twin) (x := s.a.2) Ev.want Ev.wantCode q)) (by decide +kernel)
    have h4 := fun (L : Held (many (_root_.Cost.both (lower 128 twin) (lower p twin)) 128)) (i : Held (upto (2 ^ 22))) (q : i.a < fullest t y) =>
      Ev.le (n := 401800) (hold (fun s : Twin => ((if i.a < (t.plan.count t y).1 then s.1 else 0, if i.a < (t.plan.count t y).2 then s.2 else 0) : Twin))
        ((ev_pair ((seek E (pair (pair (pair (pair u₁ u₂) u₃) L.w) i.w) (i.a % t.width)).upto (N := 127) (by
            have := Nat.mod_lt i.a this.out; omega)) ((seek E _ (i.a / t.width)).upto ((Nat.div_le_self ..).trans i.ok.2))).keep fun u q' =>
          ev_dotT (f := fun z : Vals × Vals => z.1 (i.a % t.width)) (g := fun z => z.2 (i.a / t.width)) (seek E _ L.a) (by omega) fun z _ => h3 _ ⟨_, u, q'⟩ z ((lt_deepest h.out q).trans_le e)) fun s => seekAs E _ _ twin) (by decide +kernel)
    exact (h2.keep fun u q => ev_vals (N := span t y) (Ev.le (n := 200) ((seekTo E _ (fullest t y) (2 ^ 22)).as fun _ g => ⟨g.1, b.1⟩) (by decide +kernel))
      (b.2.trans (by decide)) (fun i g => (h4 ⟨_, u, q⟩ ⟨i.a, i.w, i.ok.1, i.ok.2.trans (b.2.trans (by decide))⟩ g).as fun _ g' => by
        simpa only [mixed, cut, List.map_map, Function.comp_def] using g')
      fun i g => cut_zero ((le_max_left ..).trans g) ((le_max_right ..).trans g)).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
def gotOn (x : Ctx G) (y : Bool) (z : Vals) (j : Party G) : Vals :=
  if j = x.i then z else if x.t.Unseeded y j x.i then x.o.received y j - nth ((x.o.streams j).2 (.deal y)) else nth ((x.o.streams j).2 (.point y))
theorem points_eq : x.t.plan.points x.t x.i x.o y = if x.i ∈ x.t.dealtTo y then
    mixed x.t y (x.t.dealers.map fun j => (G.point j, gotOn x y (x.o.curve x.t x.i y (G.point x.i)) j)) else 0 := by
  rw [Plan.points, outputs_eq (dealers_nodup _)]; rfl
theorem got_made : Made 20000 fun g => ∀ (G : Setup) E (x : Ctx G) (y : Bool) z (j : Party G) u₁ u₂ u₃ u₄, Has ctx0 x u₁ → Has (sized 2) y u₂ →
    Has (_root_.Cost.both (lower (deepest x.t y) twin) (upto (2 ^ 22))) (z, deepest x.t y) u₃ → Has (seatOf x.t) j u₄ →
    Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (gotOn x y z j) (lower (deepest x.t y) twin) g (span x.t y * 950 + 2 ^ 21) := by
  apply Exists.intro; refine ⟨fun G E x y z j u₁ u₂ u₃ u₄ hx _ hz _ => ?_, ?_⟩
  · have e : deepest x.t y ≤ span x.t y := (per_le ..).trans (span_le hx.out.1 y).1
    have e' := (span_le hx.out.1 y).2
    have : (span x.t y).size ≤ 22 := Nat.size_le.2 (by omega)
    have hn := fun w => (⟨_, 7, rfl, ⟨hz.out.2.1, e⟩, le_rfl⟩ : Ev E (pair (pair (pair (pair u₁ u₂) u₃) u₄) w) (deepest x.t y) (upto (span x.t y))
      (.comp .snd (.comp .snd (.comp .fst .fst))) 7)
    have h1 := fun w (s : Held (_root_.Cost.both vals (table twin) : _root_.Cost.Rep (Vals × (Fin (2 ^ 21) → Twin)))) (i : Held (upto (2 ^ 22))) =>
      Ev.le (n := 832) (seekAs E (pair (pair w s.w) i.w) (s.a.1 i.a - nth s.a.2 i.a) twin) (by decide +kernel)
    have h2 := fun w (s : Held (table twin : _root_.Cost.Rep (Fin (2 ^ 21) → Twin))) (i : Held (upto (2 ^ 22))) =>
      Ev.le (n := 830) (seekAs E (pair (pair w s.w) i.w) (nth s.a i.a) twin) (by decide +kernel)
    have h3 := (Ev.le (n := 2000) (seekAs E (pair (pair (pair u₁ u₂) u₃) u₄) (x.o.received y j, (x.o.streams j).2 (.deal y)) (_root_.Cost.both vals (table twin)))
      (by decide +kernel)).keep fun u q => Ev.le (n := span x.t y * 950 + 17) (ev_lower (f := x.o.received y j - nth ((x.o.streams j).2 (.deal y))) (hn u)
        fun i _ => h1 _ ⟨_, u, q⟩ ⟨i.a, i.w, i.ok.1, i.ok.2.trans (e'.trans (by decide))⟩) (by rw [Nat.add_assoc]; exact sum_le (by omega) le_rfl)
    have h4 := (Ev.le (n := 2000) (seekAs E (pair (pair (pair u₁ u₂) u₃) u₄) ((x.o.streams j).2 (.point y)) (table twin))
      (by decide +kernel)).keep fun u q => Ev.le (n := span x.t y * 950 + 17) (ev_lower (f := nth ((x.o.streams j).2 (.point y))) (hn u)
        fun i _ => h2 _ ⟨_, u, q⟩ ⟨i.a, i.w, i.ok.1, i.ok.2.trans (e'.trans (by decide))⟩) (by rw [Nat.add_assoc]; exact sum_le (by omega) le_rfl)
    exact ((Ev.le (n := 600) (seek E _ (j = x.i)) (by decide +kernel)).branch (fun _ => test_zero)
      (fun g => (⟨_, 5, rfl, by rw [gotOn, if_pos g]; exact hz.out.1, le_rfl⟩ : Ev E _ _ _ (.comp .fst (.comp .snd .fst)) 5)) fun g =>
      (Ev.le (n := 2 ^ 21 - 5000) (seek E _ (x.t.Unseeded y j x.i)) (by decide +kernel)).branch (fun _ => test_zero)
        (fun g' => h3.as fun _ q => by rw [gotOn, if_neg g, if_pos g']; exact q) fun g' => h4.as fun _ q => by rw [gotOn, if_neg g, if_neg g']; exact q).le
      (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem points_made : Made 60000 fun g => ∀ (G : Setup) E (x : Ctx G) (y : Bool) u₁ u₂, Has ctx0 x u₁ → Has (sized 2) y u₂ →
    Ev E (pair u₁ u₂) (x.t.plan.points x.t x.i x.o y) vals g (span x.t y * 523600 + bulk x.t y * 9250 + 2 ^ 32) := by
  apply Exists.intro; refine ⟨fun G E x y u₁ u₂ hx hy => ?_, ?_⟩
  · have h0 := Ev.le (n := 2000) (seekTo E (pair u₁ u₂) (deepest x.t y) (2 ^ 22)) (by decide +kernel)
    have h1 := ev_pair (ev_curve' (Ev.le (n := 9) (seek E (pair u₁ u₂) x) (by decide)) (Ev.le (n := 9) (seek E _ y) (by decide))
      (Ev.le (n := 600) (seekTo E _ (G.point x.i) 128) (by decide +kernel)) h0) h0
    have h2 := fun u (q : _root_.Cost.both (lower (deepest x.t y) twin) (upto (2 ^ 22)) (x.o.curve x.t x.i y (G.point x.i), deepest x.t y) u) =>
      have := fun j : Held (seatOf x.t) => ev_pair (Ev.le (n := 600) (seekTo E (pair (pair (pair u₁ u₂) u) j.w) (G.point j.a) 128) (by decide +kernel))
        (got_made.spec G E x y _ j.a u₁ u₂ u j.w hx hy ⟨q⟩ ⟨j.ok⟩)
      have := Ev.le (n := 30) (seek E (pair (pair u₁ u₂) u) x.t.dealers) (by decide +kernel)
      use3 (Ev.le (n := 30) (seek E (pair (pair u₁ u₂) u) x.t) (by decide +kernel)) (seek E _ y) (seek E _ (x.t.dealers.map fun j =>
        (G.point j, gotOn x y (x.o.curve x.t x.i y (G.point x.i)) j))) fun _ _ _ p₁ p₂ p₃ => mixed_made.spec G E _ x.t y _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ le_rfl
    exact ((Ev.le (n := 2 ^ 19) (seek E _ (x.i ∈ x.t.dealtTo y)) (by decide +kernel)).branch (fun _ => test_zero)
      (fun g => (h1.keep h2).as fun _ q => by rw [points_eq, if_pos g]; exact q) fun g => ev_vals0.as fun _ q => by rw [points_eq, if_neg g]; exact q).le
      (by rw [show Nat.size 128 = 8 by decide +kernel]; omega)
  · exact Sized.out.trans (by decide +kernel)
def pointsFor (t : Task G) : ℕ := if t.receivers = ∅ then 77 * 2 ^ 34 else 4 * 2 ^ 32
theorem ctxFor_made : Made 130000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has ctx0 x u → Ev E u x ctx g (pointsFor x.t) :=
  ⟨_, fun G E x u h => (((Ev.le (n := 9) (seek E u x.t) (by decide)).two ((Ev.le (n := 9) (seek E u x.i) (by decide)).two
    ((Ev.le (n := 9) (seek E u x.o) (by decide)).two ((ev_sides (f := x.t.plan.points x.t x.i x.o)
    (use2 (ev_id h.out) (ev_bool false) fun _ _ p q => points_made.spec G E x false _ _ ⟨p⟩ ⟨q⟩)
    (use2 (ev_id h.out) (ev_bool true) fun _ _ p q => points_made.spec G E x true _ _ ⟨p⟩ ⟨q⟩)).two evEnd)))).as (r' := ctx) (by
      rintro _ ⟨_, _, rfl, p₁, _, _, rfl, p₂, _, _, rfl, p₃, _, _, rfl, p₄, -⟩; exact ⟨⟨p₁, p₂, p₃⟩, p₄⟩)).le (by
      unfold span bulk pointsFor; split_ifs <;> first | omega | contradiction), Sized.out.trans (by decide +kernel)⟩
theorem pointsFor_le (t : Task G) : pointsFor t ≤ 77 * 2 ^ 34 := by unfold pointsFor; split_ifs <;> omega
theorem ctx_made : Made 130000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has ctx0 x u → Ev E u x ctx g (77 * 2 ^ 34) :=
  ⟨_, fun G E x u h => (ctxFor_made.spec G E x u h).le (pointsFor_le _), Sized.out⟩
end MoulinHelped.Adaptive.Code.Early
