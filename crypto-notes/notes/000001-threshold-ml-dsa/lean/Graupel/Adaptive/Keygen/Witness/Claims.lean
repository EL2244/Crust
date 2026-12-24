import Graupel.Adaptive.Keygen.Witness.RelayRun
import Graupel.Adaptive.Keygen.Witness.KeysJoin
import Graupel.Adaptive.Keygen.Witness.SmallSame
import Graupel.Adaptive.Keygen.Witness.SmallFalls
import Graupel.Adaptive.Keygen.Witness.SmallBytes
import Graupel.Keygen.Whole.Witness.Claims
import Graupel.Keygen.Whole.Witness.SizesRate
/-! # Key generation under adaptive corruption: honest runs, wins and controls -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind sure_pure Opens)
open Graupel.Keygen.Whole (Held View Point Public Draw honest handed)
open Graupel.Keygen.Whole.Control (honestly falseSums Sizes)
open Graupel.Keygen.Whole.Relay (Path Gives mem_honest mem_uploaders plain falseDigits lists_plain keeps_same t_true t_false opens_at)
open Graupel.Adaptive.Control (loose)
open Plan
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group Keygen.Whole.Group.read Keygen.Whole.phi
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {M : Model (scheme F T N)} {u : Party → Held} {g : (z : Ask) → z.Ans}
  {p : Plan} {ω : Party → D.Ω} {bound ι : ℕ} {when : Party → ℕ} {d : Keygen.Whole.Drawn} {x : Party → Party → Point}
  {K : Party × Party → Key} {P : Public}

/-! ## The parties' own tests -/
theorem dealt_mid (room : T ≤ N) (low : 24 ≤ ι) (k) (j : Party) (lt : j.val < T) : 24 ≤ p.mid N ι k j ↔ j ∉ p.down N 23 := by
  unfold mid
  split_ifs <;> exact level_dealt (by omega) (lt.trans_le room)
theorem echo_mid {b k} (low : 23 ≤ ι) (high : ι ≤ 31) : (p.run T N b (p.mid N ι k)).Echo N (p.down N ι) ι (p.view T N ι) :=
  echo low high fun _ m => (mid_range (by omega) high m k).1
theorem passes (room : T ≤ N) (h : Fixed T N u p) (sizes : p.ρ.Sizes T N ∅) (bit : p.ρ.d.made.bit = 1) (keeps : p.ρ.Keeps)
    (k4 : (p.ρ.v29 T N ∅).K4 T) (low : 22 ≤ ι) (high : ι ≤ 31) (b) {j} (hj : j ∈ honest N (p.down N ι)) {O}
    (listed : ι = 30 → O = honest N (p.down N 30)) (check : ι = 31 → ∑ i with i.val < N,
      (if i ∈ p.O then (p.run T N b (p.mid N 31 j)).vow i else p.c i) = 0) :
    own T N (p.down N ι) (p.run T N b (p.mid N ι j)) j O (p.view T N ι) (p.view T N (ι + 1)) ι := by
  have lt := (mem_honest.1 hj).1
  interval_cases ι
  · trivial
  · intro b
    show p.ρ.d.made.bit b - (p.ρ.own T N ∅ (.bit b) : ℤ) = 1
    rw [bit, Path.own, Finset.sum_apply, sum_eq_zero (f := fun i => (p.ρ.f i).own (.bit b)) fun _ _ => rfl, Int.cast_zero, sub_zero]; rfl
  · trivial
  · exact fun a => sizes.2.1 j (mem_uploaders.2 ⟨mem_honest.2 ⟨lt, notMem_empty _⟩, a⟩)
  · exact Path.lengths sizes
  · trivial
  · exact ⟨echo_mid (by omega) (by omega), k4⟩
  · have := lists_plain (fit_none h.one room h.most) sizes keeps h.none h.lists (mem_honest.2 ⟨lt, notMem_empty j⟩)
    refine ⟨this.1.trans ?_, this.2⟩
    rw [points_eq (dealt_mid room (by omega) _) (by have := mid_range (by omega) (by omega) hj j; omega), h.none, Pi.zero_apply, add_zero,
      point_eq room]
    rfl
  · rw [listed rfl]
    refine ⟨echo_mid (by omega) (by omega), hj, fun i m => ?_⟩
    rw [echo_mid (T := T) (b := b) (k := j) (by omega) (by omega) i m]; rfl
  · have same (i) (m : i ∈ honest N (p.down N 31)) : (p.run T N b (p.mid N 31 j)).own i = p.O :=
      if_pos (mid_range (by omega) le_rfl m j).1
    exact ⟨echo_mid (by omega) le_rfl, fun i m => (same i m).trans (same j hj).symm, same j hj ▸ check rfl⟩
/-- On true forms the committed values add up to 0. -/
theorem check_zero (room : T ≤ N) (h : Fixed T N u p) (same : ∀ v J, p.ρ.sums v J = J) (set : p.O = honest N (p.down N 30)) (b k) :
    ∑ i with i.val < N, (if i ∈ p.O then (p.run T N b (p.mid N 31 k)).vow i else p.c i) = 0 := by
  have fit := fit_none h.one room h.most
  have whole : Path.checkHom (p.ρ.v31 T N ∅) p.ρ.d.whole = 0 := by
    rw [← Path.sum_handed fit p.ρ.d.whole, map_sum]; exact Path.check_all fit same h.coins
  rw [← whole, ← h.sum, map_sum]
  refine sum_congr rfl fun i m => ?_
  have lt := (mem_filter.1 m).2
  rw [set, h.values]
  split_ifs with a
  · refine if_pos ?_
    have := (mem_honest.1 a).2
    unfold mid level last
    simp only [mem_down] at this ⊢
    split_ifs <;> omega
  · exact if_pos (not_not.1 fun c => a (mem_honest.2 ⟨lt, c⟩))

/-! ## Plans -/
variable (T N u when) in
/-- The plan of a path, a schedule and a set of entries. -/
def planned (ρ : Path) (O : Finset Party) : Plan :=
  let q : Plan := ⟨ρ, when, 0, O, 0⟩; let H := handed N (q.down N 21) (mixed (q.down N 21) 0 u) ρ.d.whole
  ⟨ρ, when, H, O, fun j => if j ∈ q.down N 30 then (ρ.v30 T N ∅).check (H j) else 0⟩
variable (T N u when d ω x K P) in
abbrev upright : Plan := planned T N u when (plain d (D.read ∘ ω) x K P 0 fun _ J => J) {j | j.val < N ∧ ¬ (j.val < N ∧ 21 ≤ when j ∧ when j ≤ 30)}
theorem left (few : #(p.down N 32) < N) (most : N ≤ 128) : (honest N (p.down N 31)).Nonempty := by
  have : #(p.down N 32) < #{j : Party | j.val < N} := by rwa [Fin.card_filter_val_lt, min_eq_right most]
  obtain ⟨j, a, b⟩ := exists_mem_notMem_of_card_lt_card this
  exact ⟨j, mem_honest.2 ⟨(mem_filter.1 a).2, fun c => b (down_mono (by omega) c)⟩⟩
/-- What an honest run leaves. -/
structure Left (p : Plan) (ω : Party → D.Ω) (z : Board D E × Bool × Stand T N D F) : Prop where
  (run : z.2.2.2.1 = p.run T N true (p.level N 32)) (fallen : fallen T N F z.2.2.2.2.1 = p.down N 32) (quiet : Quiet z.2.2.2.2.1.log)
  (pub : z.2.2.2.2.1.log.pub = (p.ρ.v31 T N ∅).table) (table : z.1.view.table = (p.ρ.v31 T N ∅).table)
  (opened : z.1.view.opened = (p.ρ.v24 T N ∅).opened)
  (stored : ∀ j ∈ honest N (p.down N 31), (z.2.2.2.2.1.state j).1.secrets.share = p.ρ.share T N ∅ j)
  (seen : ∀ j ∈ p.down N 32, ∃ y, z.1.seen j = some y ∧ D.read y.1.coins = p.ρ.f j ∧ z.1.share T N j = p.ρ.share T N ∅ j)
  (late : ∀ j ∈ due N 32 p.when, ∃ y, z.1.seen j = some (y, z.2.2.2.2.1.state j) ∧ y.keys = (z.2.2.2.2.1.state j).1.secrets.keys)
theorem sure_honest (one : 1 ≤ T) (room : T ≤ N) (most : N ≤ 128) (few : #(falling N when) ≤ bound) (less : #(falling N when) < N)
    (can : ∀ (w : Log (scheme F T N)) j, #{i | w.Corrupt i} + 1 ≤ bound → M.corruptible w j) (e : P.coin = d.coin) (bit : d.made.bit = 1)
    (sizes : Sizes T N ∅ d.made (D.read ∘ ω) P) (gives : Gives (still g) P) :
    Sure g ((honestRun T N D F when).serve (answers T N D F (own T N) M d u)
      (false, ω, .start (D.read ∘ ω) x K, ⟨⟨View.start.table, []⟩, blank T N, ()⟩, [])) (Left (upright T N u ω when d x K P) ω) := by
  generalize hp : upright T N u ω when d x K P = p
  obtain ⟨rfl, rfl, hf, rfl, rfl, rfl⟩ : when = p.when ∧ d = p.ρ.d ∧ D.read ∘ ω = p.ρ.f ∧ x = p.ρ.x ∧ K = p.ρ.K ∧ P = p.ρ.P :=
    hp ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h : Fixed T N u p := ⟨one, most, left less most, e, hp ▸ rfl, hp ▸ rfl, hp ▸ rfl, hp ▸ rfl⟩
  have same (v J) : p.ρ.sums v J = J := hp ▸ rfl
  have zero : p.ρ.δ = 0 := hp ▸ rfl
  have set : p.O = honest N (p.down N 30) := by
    rw [show p.O = ({j | j.val < N ∧ ¬ (j.val < N ∧ 21 ≤ p.when j ∧ p.when j ≤ 30)} : Finset Party) from hp ▸ rfl]
    ext j; simp only [mem_filter, mem_univ, true_and, mem_honest, mem_down]
  rw [hf] at sizes ⊢
  clear hp
  have point (j) : p.point T N j = p.ρ.point T N ∅ j + p.ρ.e j := by rw [h.none, Pi.zero_apply, add_zero, point_eq room]; rfl
  refine (sure_relay ⟨room, hf, few, can⟩ h gives ⟨fun _ _ _ _ _ => by rw [zero, add_zero], fun _ _ _ => by rw [same],
    fun _ _ _ _ _ _ => rfl⟩ (fun G y k => ?_) fun ι low high b j hj O o => passes room h sizes bit (keeps_same same)
      (Path.k4_true (fit_none one room most) sizes same fun _ => by simp only [zero, Pi.zero_apply, mul_zero, sum_const_zero])
      low high b hj (fun a => (o a).trans set) fun _ => check_zero room h same set b j).mono ?_
  · rw [set]
    ext j
    simp only [Board.standing, mem_filter, mem_univ, true_and, mem_honest, ← k.some, Option.not_isSome_iff_eq_none]
  rintro ⟨y, _⟩ ⟨c, rfl, hc, quiet, pub, states, view, knows, late⟩
  dsimp only at view knows late
  have all (i : Party) (lt : i.val < T) : 24 ≤ p.level N 32 i ↔ i ∉ p.down N 23 := level_dealt (by omega) (lt.trans_le room)
  refine ⟨rfl, hc, quiet, pub, (congrArg View.table view).trans rfl, (congrArg View.opened view).trans rfl, fun j m => ?_, fun j m => ?_, fun j m => ⟨_, late j m, ?_⟩⟩
  · dsimp only
    rw [states j m, Path.share, ← point, ← points_eq (b := true) all (by rw [(level_up (by omega) le_rfl m).2]; omega)]
    rfl
  · obtain ⟨z, a⟩ := Option.isSome_iff_exists.1 ((knows.some j).2 m)
    refine ⟨z, a, (knows.facts j z a).1, ?_⟩
    dsimp only
    rw [Board.share, a, Option.elim_some, knows.gathered (fun i lt out => (all i lt).2 fun c => out (down_mono (by omega) c)) a, view, point]
    rfl
  · have := (mem_filter.1 m).2
    dsimp only
    rw [states j (mem_honest.2 ⟨this.1, by rw [mem_down]; omega⟩)]
    rfl

/-! ## The witnesses -/
theorem can_real (w : Log (scheme F T N)) (j) (h : #{i | w.Corrupt i} + 1 ≤ T - 1) : (model F T N).corruptible w j :=
  Adaptive.Control.can_real w j h
theorem ends : Ends := fun T N D E F when one room most few =>
  ⟨(Keygen.Whole.Rate.often T N ∅ room most one).1, trial_ge _ _ fun d _ u ω _ x K P e bit sizes g gives =>
    (sure_honest one room most (by omega) (by omega) can_real e bit sizes gives).mono fun ⟨y, _, _, s, c, _⟩ h => by
      obtain rfl := h.run
      have round (i : Party) (lt : i.val < N) : (upright T N u ω when d x K P).level N 32 i = 32 ↔ i ∉ (upright T N u ω when d x K P).down N 31 := by
        unfold level last
        rw [if_pos lt]
        split_ifs with m <;> simp only [mem_down] at m ⊢ <;> omega
      refine ⟨h.fallen, fun i lt => (round i lt).trans ?_, ?_, all_shares (ρ := (upright T N u ω when d x K P).ρ) one room most sizes rfl
        fun i lt => ?_, fun i m a => h.late i (mem_filter.2 ⟨mem_univ _, (mem_filter.1 m).2.1, a⟩)⟩
      · simp only [mem_down, falling, mem_filter, mem_univ, true_and]
        show ¬ (_ ∧ 21 ≤ when i ∧ when i ≤ 31) ↔ _
        omega
      · rw [show c.log.pub = _ from h.pub]
        exact (t_true (ρ := (upright T N u ω when d x K P).ρ) sizes).trans (add_zero _)
      · split_ifs with a
        · exact h.stored i (mem_honest.2 ⟨lt, (round i lt).1 a⟩)
        · exact let ⟨_, _, _, e⟩ := h.seen i (down_mono (by omega) (not_not.1 fun b => a ((round i lt).2 b))); e⟩
/-- After an honest run, a key that opens the public key gives a signature that passes. -/
theorem sure_signer {key : Board D E → Option (Vec 5 Fq)} {msg} {s} {Q : Forgery types × Bool × Stand T N D F → Prop}
    (run : Sure g ((honestRun T N D F when).serve (answers T N D F (own T N) M d u) s) (Left p ω))
    (found : ∀ z : Board D E × Bool × Stand T N D F, Left p ω z → ∃ v, key z.1 = some v ∧ Opens (p.ρ.v31 T N ∅).table.pk v)
    (goal : ∀ r : Forgery types × Bool × Stand T N D F,
      (#(p.down N 32) < T → ∀ loads c, Sure g ((host T N loads D F c).last r.1 r.2.2) id) →
      (#(p.down N 32) ≤ T → ∀ κ, Sure g (unasked T N D F (loose F T N) κ r.1 r.2.2) id) → Q r) :
    Sure g ((signer T N D F when key msg ()).serve (answers T N D F (own T N) M d u) s) Q := by
  refine sure_serve_bind.2 (run.mono fun z h => ?_)
  obtain ⟨v, e, o⟩ := found z h
  rw [e, h.table]
  exact (sure_sign z.2 h.quiet (congrArg Table.pk h.pub) (by rw [h.run]; rfl) o msg).mono fun r a =>
    goal r (h.fallen ▸ a.2.1) (h.fallen ▸ a.2.2)
theorem won : Won := fun T N D E F when one room most few c msg =>
  ⟨counted_signer when c _ msg, le_of_le_of_eq (trial_ge _ _ fun d hd u ω _ x K P e bit sizes g gives =>
    sure_signer (sure_honest one room most (by omega) (by omega) can_real e bit sizes gives)
      (fun z h => ⟨_, rfl, h.table ▸ epsilon_spec (p := Opens _) ⟨_, h.table ▸ opens_at (f := D.read ∘ ω) (x := x) (K := K) hd sizes⟩⟩)
      fun _ a _ => a few _ c) ((same T N D E F c).2 _).symm⟩

/-! ## The controls -/
theorem thief {key : Board D E → Option (Vec 5 Fq)} (one : 1 ≤ T) (room : T ≤ N) (most : N ≤ 128) (size : #(falling N when) = T)
    (gives : ∀ b : Board D E, (∀ j ∈ falling N when, (b.seen j).isSome) ∨ key b = none)
    (found : ∀ d ∈ Keygen.Whole.Drawn.law.support, ∀ u (ω : Party → D.Ω), (∀ i, D.read (ω i) ∈ Draw.law.support) → ∀ x K P,
      Sizes T N ∅ d.made (D.read ∘ ω) P → ∀ z : Board D E × Bool × Stand T N D F, Left (upright T N u ω when d x K P) ω z →
      key z.1 = some (modq d.made.s.1)) : Thief T N D F when key := fun more _ msg =>
  ⟨trial_ge _ _ fun d hd u ω hω x K P e bit sizes g gives =>
    sure_signer (sure_honest one room most size.le (by omega) (fun _ _ h => h) e bit sizes gives)
      (fun z h => ⟨_, found d hd u ω hω x K P sizes z h, opens_at (f := D.read ∘ ω) (x := x) (K := K) hd sizes⟩) fun _ _ a => a size.le _,
    fun c => thief_zero one when key msg c fun b few => (gives b).resolve_left fun all =>
      (size.ge.trans (card_le_card fun j m => mem_filter.2 ⟨mem_univ _, all j m⟩)).not_gt few⟩
theorem steals : Steals := fun T N D E F when one room most size => thief one room most size
  (fun b => (Classical.em _).imp_right fun a => if_neg a) fun d hd u ω hω x K P sizes z h => by
    have seen (j) (m : j ∈ falling N when) := h.seen j m
    rw [joined, if_pos fun j m => let ⟨_, e, _⟩ := seen j m; by rw [e]; rfl, h.table,
      sum_congr rfl fun j m => let ⟨_, _, _, e⟩ := seen j m; congrArg (lagrange _ j • ·) e]
    exact congrArg some (joined_key (ρ := (upright T N u ω when d x K P).ρ) one room sizes rfl hd hω size.ge)
theorem unmasks : Unmasks := fun T N D E F when one room most set => thief one room most
  (by rw [set, Fin.card_filter_val_lt, min_eq_right (room.trans most)])
  (fun b => (Classical.em _).imp (fun a j m => a j (by simpa [set] using m)) fun a => if_neg a) fun d hd u ω hω x K P sizes z h => by
    have seen (j : Party) (lt : j.val < T) := h.seen j (show j ∈ falling N when from set ▸ mem_filter.2 ⟨mem_univ _, lt⟩)
    rw [unmasked, if_pos fun j lt => let ⟨_, e, _⟩ := seen j lt; by rw [e]; rfl, h.opened,
      sum_congr rfl (g := fun j => (D.read (ω j)).mask) fun j m => let ⟨_, e, a, _⟩ := seen j (mem_filter.1 m).2; by rw [e, Option.elim_some, a]; rfl]
    exact congrArg (some ∘ modq) (unmasked_key (ρ := (upright T N u ω when d x K P).ρ) room sizes)
theorem no_entry (one : 1 ≤ T) (room : T ≤ N) (most : N ≤ 128) (hw : ∀ j, when j = 0) {δ : Vec 6 Fq} (ne : δ ≠ 0) (e : P.coin = d.coin)
    (bit : d.made.bit = 1) (sizes : Sizes T N ∅ d.made (D.read ∘ ω) P) (gives : Gives (still g) P) :
    Sure g ((relay T N D F when (falseSums δ) fun _ => ∅).serve (answers T N D F (cut T N 30 fun C s v => s.Echo N C 30 v) (model F T N) d u)
      (false, ω, .start (D.read ∘ ω) x K, ⟨⟨View.start.table, []⟩, blank T N, ()⟩, [])) fun z =>
      (∀ i : Party, i.val < N → z.2.2.2.1.round i = 32) ∧ z.2.2.2.2.1.log.pub.t ≠ image z.2.2.2.2.1.log.pub.A d.made.s := by
  generalize hp : planned T N u when (plain d (D.read ∘ ω) x K P δ falseDigits) ∅ = p
  obtain ⟨rfl, rfl, hf, rfl, rfl, rfl, rfl⟩ : when = p.when ∧ d = p.ρ.d ∧ D.read ∘ ω = p.ρ.f ∧ x = p.ρ.x ∧ K = p.ρ.K ∧ P = p.ρ.P ∧ δ = p.ρ.δ :=
    hp ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have none (ι) : p.down N ι = ∅ := eq_empty_of_forall_notMem fun j m => absurd (mem_down.1 m).2.1 (by rw [hw]; omega)
  have h : Fixed T N u p := ⟨one, most, left (by rw [none, card_empty]; omega) most, e, hp ▸ rfl, hp ▸ rfl, hp ▸ rfl, hp ▸ rfl⟩
  have sums : p.ρ.sums = falseDigits := hp ▸ rfl
  have set : p.O = ∅ := hp ▸ rfl
  have edits : Edits p.ρ (falseSums p.ρ.δ) := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => by rw [sums]; rfl, fun _ _ r _ a b => by
    cases r <;> first | exact (a _ _ _ rfl).elim | exact (b _ rfl).elim | rfl⟩
  have fit : Fits T N D (model F T N) p ω (T - 1) := ⟨room, hf, by rw [none]; exact Nat.zero_le _, can_real⟩
  clear hp
  rw [hf] at sizes ⊢
  refine Sure.mono (sure_relay (tests := cut T N 30 fun C s v => s.Echo N C 30 v) (own := fun _ => ∅) fit h gives edits (fun _ _ _ => set.symm)
    fun ι low high b j hj O _ => ?_) ?_
  · unfold cut
    split_ifs with n
    · subst n; exact echo_mid (by omega) (by omega)
    · refine passes room h sizes bit (Path.keeps_false sums) (Path.k4_false (fit_none one room most) sizes sums) low high b hj
        (fun a => absurd a n) fun _ => sum_eq_zero fun i _ => (if_neg (set ▸ notMem_empty i)).trans ?_
      rw [h.values, none]; exact if_neg (notMem_empty i)
  rintro ⟨y, _⟩ ⟨c, rfl, -, -, pub, -⟩
  refine ⟨fun i lt => (level_up (p := p) (ι := 31) (by omega) le_rfl (mem_honest.2 ⟨lt, none 31 ▸ notMem_empty i⟩)).2, ?_⟩
  rw [show c.log.pub = _ from pub]
  exact t_false (ρ := p.ρ) sizes ne
attribute [local irreducible] relay in
theorem noOwnEntry : NoOwnEntry := fun _ _ _ _ _ _ one room most _ ne => trial_ge _ _ fun _ _ _ _ _ _ _ _ e bit sizes _ gives =>
  (no_entry one room most (fun _ => rfl) ne e bit sizes gives).mono fun ⟨_, _, _, _, _, _⟩ h => h
theorem controls : Controls := ⟨steals, unmasks, weaker, noOwnEntry⟩
theorem witnesses_of (h : Splits) : Witnesses := ⟨same, tapes, bytes_tape, ends, won, wonAlone_of h won, served, refused⟩
end Graupel.Adaptive.Keygen.Control
