-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.LateSpreadMore`.
import MoulinMajority.Adaptive.Counted.Proof.Code.LateSpread
open Cost MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Late
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}
variable {t : Task G} {i : Party G} {o : OutputShares}

theorem playFlight {s : Outgoing G OutputShares} {f : _ → PostCommit G γ} {r : _root_.Cost.Rep γ} (h : Ev E v s (sent t o) c m)
    (h' : ∀ z : Held (_root_.Cost.both (common β) (sparse 0 vals) : _root_.Cost.Rep (Broadcast G × (Party G → Vals))),
      PlaysLate β E t o (pair v z.w) (f (z.a.1, z.a.2)) r c' n) :
    PlaysLate β E t o v (exchange s >>= f) r (.ite (Plays.head 1 0) (Plays.next c') (Plays.stay 2 c)) (max m n + 23) := Plays.fly h h'
scoped instance {r : Broadcast G} [h : Ev E v r (common β) c m] : Ev E v r.sum vals (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) :=
  h.place 0 fun _ ⟨_, _, _, _, _, _, _, _, _, e, g, _⟩ => e ▸ g
abbrev counts : _root_.Cost.Rep (ℕ × ℕ) := _root_.Cost.both (upto most) (upto most)
def groups (n : ℕ × ℕ) (f : ℕ) : ℕ × ℕ := (ceilDiv n.1 (f + 1), ceilDiv n.2 (f + 1))
theorem per_le (n f : ℕ) : ceilDiv n (f + 1) ≤ n := by
  unfold ceilDiv; rw [Nat.div_le_iff_le_mul_add_pred f.succ_pos]; rcases n with _ | n
  · simp
  · have := Nat.le_mul_of_pos_left (n + 1) f.succ_pos; simp only [Nat.succ_eq_add_one] at *; omega
theorem groups_made : Made (2 ^ 8) fun c => ∀ E (n : ℕ × ℕ) (f : ℕ) w, _root_.Cost.both counts (_root_.Cost.both (upto 63) any) (n, f, ()) w →
    Ev E w (groups n f) counts c (2 ^ 10) :=
  ⟨_, fun E n f w h => by
    have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    have g1 : Ev E w ((n.1 + (f + 1) - 1) / (f + 1)) (sized _) _ _ := Ev.wantCode
    have g2 : Ev E w ((n.2 + (f + 1) - 1) / (f + 1)) (sized _) _ _ := Ev.wantCode
    exact ((g1.two g2).as fun _ ⟨_, _, e, u, u'⟩ => e ▸ ⟨⟨u.1, (per_le ..).trans h.1.1.2⟩, u'.1, (per_le ..).trans h.1.2.2⟩).le
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem joined_made : Made (2 ^ 10) fun c => ∀ E (n : ℕ × ℕ) (x y : Vals), (∀ j, 64 ≤ j → y j = 0) → ∀ w,
    _root_.Cost.both counts (_root_.Cost.both vals (_root_.Cost.both vals any)) (n, x, y, ()) w → Ev E w (cat n x y) vals c (2 ^ 28) :=
  ⟨_, fun E n x y e w h => by
    have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    exact Ev.le (ev_valsTo (most + 64) (fun _ => ev_cell) fun j l => by
      have : n.1 ≤ most := h.1.1.2; have : n.2 ≤ most := h.1.2.2
      simp only [cat]; rw [if_neg (by omega), if_neg (by omega), e _ (by omega), e _ (by omega)])
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem skip_made : Made (2 ^ 10) fun c => ∀ E (n : ℕ × ℕ) (x : Vals) w, _root_.Cost.both counts (_root_.Cost.both vals any) (n, x, ()) w →
    Ev E w (skip n x) vals c (2 ^ 33) :=
  ⟨_, fun E n x w h => by
    have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    exact Ev.le (ev_valsTo long (fun _ => ev_cell) fun j l => by
      have e : ∀ i, long ≤ i → x i = 0 := h.2.1.2
      simp only [skip]; rw [e _ (by omega), e _ (by omega)]) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem values_made : Made (2 ^ 10) fun c => ∀ E (n : ℕ × ℕ) (f : ℕ) (x : ℕ → Vals) w,
    _root_.Cost.both counts (_root_.Cost.both (upto 63) (_root_.Cost.both (lower (f + 1) vals) any)) (n, f, x, ()) w →
    Ev E w (cut n fun k => x (k % (f + 1)) (k / (f + 1))) vals c (2 ^ 28) := by
  apply Exists.intro
  refine ⟨fun E n f x w h => ?_, ?_⟩
  · have := var 0 h.1; have := var 1 h.2.1; have := var 2 h.2.2.1
    apply Ev.le
    · apply ev_valsTo most
      · intro j
        have h1 : Ev E (pair w j.w) (x (j.a % (f + 1))) vals _ _ := ev_at Ev.want Ev.wantCode (Nat.mod_lt _ f.succ_pos)
        have h2 : Ev E (pair w j.w) (x (j.a % (f + 1)) (j.a / (f + 1))) twin _ _ := ev_cell
        exact ev_cell
      · exact fun j l => cut_zero (h.1.1.2.trans l) (h.1.2.2.trans l)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem values_cut {n : ℕ × ℕ} {f : ℕ} {x : ℕ → Vals} (e : n.1 ≤ most) (e' : n.2 ≤ most) : (cut n fun k => x (k % (f + 1)) (k / (f + 1))) =
    cut n fun k => cut (most, most) (x (k % (f + 1))) (k / (f + 1)) := funext fun k => by
  have := Nat.div_le_self k (f + 1)
  simp only [cut]; ext <;> split_ifs <;> first | rfl | omega
theorem spread_made (k : Kit G) : Made (2 ^ 18) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares)
    (n : ℕ × ℕ) (x y : OutputShares → Vals) (st : Step), t.Ok → (∀ j, 64 ≤ j → y o j = 0) → ∀ w,
    _root_.Cost.both seen (_root_.Cost.both counts (_root_.Cost.both vals (_root_.Cost.both vals (_root_.Cost.both step any)))) (see t i, n, cut n (x o), y o, st, ()) w →
    PlaysLate β E t o w (openBatched t i n x y st) (_root_.Cost.both vals vals) c (407 * 2 ^ 38 + 2 ^ 34 + 768 * π) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o n x y st ht hy w h => ?_, ?_⟩
  · have := var 0 h.1; have := var 1 h.2.1; have h1 := var 2 h.2.2.1; have := var 3 h.2.2.2.1; have h2 := var 4 h.2.2.2.2.1
    apply Plays.le
    · apply playFlight
      · have h3 (j : Held (sized 257 : _root_.Cost.Rep (Party G))) : Ev E (pair w j.w) _ _ _ _ := calls (symbols_made.spec E t.f (cut n (x o))
          (G.point j.a) fun j l => cut_zero (h.2.1.1.2.trans l) (h.2.1.2.2.trans l))
        exact ev_sent (ev_body ev_vals0 (h1.out E) (ev_entries Ev.want h3) ev_deal0 ev_seeds0) Ev.want old_seats (ev_bool true)
          (ev_bool true) (h2.out E)
      intro z
      apply playThen (Plays.fitted (ev_fit ht.1 (f_old ht))); intro own
      apply playOnce (calls (groups_made.spec E n t.f)); intro g _
      apply playThen
      · have h3 : Ev E (pair (pair (pair w z.w) own.w) g) (own.a 0) vals _ _ := ev_low
        exact Plays.listing Ev.wantCode (fun _ => calls (joined_made.spec E (groups n t.f) (own.a 0) (y o) hy)) Ev.want old_seats ev_other
      intro l
      apply playThen (Plays.fitted (ev_fitFront ht.1 (f_old ht))); intro d
      apply Plays.done
      have h3 : Ev E (pair (pair (pair (pair (pair w z.w) own.w) g) l.w) d.w) (d.a 0) vals _ _ := ev_at (ev_sf d.ok.1) (ev_num 0 1) one_pos
      have h4 : Ev E (pair (pair (pair (pair (pair w z.w) own.w) g) l.w) d.w) (fun k => cut (most, most) (d.a k)) _ _ _ := ev_ss d.ok.2
      rw [values_cut h.2.1.1.2 h.2.1.2.2]
      exact ((calls (values_made.spec E n t.f fun k => cut (most, most) (d.a k))).two (calls (skip_made.spec E (groups n t.f) (d.a 0)))).as
        fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨p, p'⟩
    · exact Lin.le π (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem ev_tuple2 {x : α} {y : γ} {r r'} (j : ℕ) (h : Ev E v x r c m) (h' : Ev E v y r' c' m') :
    Ev E v (x, y) (fun z w => ∃ a b, w = tuple [num j, a, b] ∧ r z.1 a ∧ r' z.2 b) (.pair (.num j) (.pair c (.pair c' (.num 0))))
      (j.size + m + m' + 5) :=
  (((evTag j).two (h.two (h'.two evEnd))).as (by
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, g, _, _, rfl, g', rfl⟩; exact ⟨_, _, rfl, g, g'⟩)).le (by omega)
theorem storing_made : Made (2 ^ 10) fun c => ∀ (G : Setup) (E : Library) (β : ℕ) (t : Task G) (o : OutputShares) (s : Finset (Party G)) (key : KeyInfo)
    (x : OutputShares → Vals), (∀ j ∈ s, j ∈ seats t) → ∀ w, _root_.Cost.both seatSet (_root_.Cost.both record (_root_.Cost.both vals any)) (s, key, x o, ()) w →
    PlaysLate β E t o w (storing s key x) any c (2 ^ 10) := by
  apply Exists.intro
  refine ⟨fun G E β t o s key x hs w h => ?_, ?_⟩
  · have := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1
    apply Plays.le
    · apply playAsk ((ev_tuple2 4 (h1.out E) (h2.out E)).as fun _ => id); intro z
      apply playFlight (ev_sent ev_body0 Ev.want hs (ev_bool false) (ev_bool false) ev_other); intro y
      have h3 : Ev E (pair (pair w z.w) y.w) key record _ _ := Ev.want
      apply Plays.ask (((evTag 5).two (h3.two evEnd)).as (by rintro _ ⟨_, _, rfl, rfl, _, _, rfl, g, rfl⟩; exact ⟨_, rfl, g⟩))
      exact fun _ => Plays.done (evEnd.as fun _ _ => trivial)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Late
