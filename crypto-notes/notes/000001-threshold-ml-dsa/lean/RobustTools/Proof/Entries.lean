import RobustTools.Proof.EntriesShift
/-! Each entry and each opening fouls, or shows a value with the simulated distribution. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Tallying
open SeedEngine (Points Sets Slots)
open SeedEngine.Proof.Hidden
open scoped ENNReal

namespace Entries
set_option linter.unusedSectionVars false
variable {H : Type} [Fintype H] {f : ℕ} {G : Tallying H f} {L : G.Log} {w : G.Table} {κ : G.Key} {j : H} {a : G.Frame} {d : G.Own}

theorem real_enter (w : G.Table) (κ j) (a : G.Frame) (d : G.Own) (c) : real w (.enter κ j a d) c =
    if c ∈ a.rings then d.t c + ∑ i, w.2 a.blind c i * d.e c i + hid c a.P (w.1 κ c) j else 0 := rfl

theorem real_add (form : WordForm) (w e : G.Table) (κ j) (a : G.Frame) (d : G.Own) {c} (hc : c ∈ a.rings) :
    real (w + e) (.enter κ j a d) c = real w (.enter κ j a d) c + (∑ i, e.2 a.blind c i * d.e c i + hid c a.P (e.1 κ c) j) := by
  simp only [real_enter, if_pos hc, Prod.fst_add, Prod.snd_add, Pi.add_apply, hid_add form, add_mul, sum_add_distrib]
  ring

/-- The table gives each entry and each open blind of the log. -/
def Gives (L : G.Log) (w : G.Table) : Prop :=
  (∀ κ l y, L.made κ l = some y → real w (.enter κ l y.1 y.2.1) = y.2.2) ∧ ∀ b β, L.shown b = some β → w.2 b = β

/-- A move that keeps all entries and all open blinds keeps the test. -/
theorem gives_add (form : WordForm) {e : G.Table} (h : ∀ κ l y, L.made κ l = some y → ∀ c ∈ y.1.rings,
    ∑ i, e.2 y.1.blind c i * y.2.1.e c i + hid c y.1.P (e.1 κ c) l = 0) (h' : ∀ b, L.shown b ≠ none → e.2 b = 0) (w : G.Table) :
    Gives L (w + e) ↔ Gives L w := by
  refine and_congr (forall₃_congr fun κ l y => imp_congr_right fun s => Eq.congr_left (funext fun c => ?_))
    (forall₂_congr fun b β => imp_congr_right fun s => ?_)
  · by_cases hc : c ∈ y.1.rings
    · rw [real_add form _ _ _ _ _ _ hc, h κ l y s c hc, add_zero]
    · simp only [real_enter, if_neg hc]
  · rw [Prod.snd_add, Pi.add_apply, h' b (by simp [s]), add_zero]

/-- The log after an entry. -/
def note (L : G.Log) (κ : G.Key) (j : H) (a : G.Frame) (d : G.Own) (m : G.Entry) : G.Log :=
  { L with made := update L.made κ (update (L.made κ) j (some (a, d, m))), foul := L.foul ∨ L.Fouls κ j a }

theorem note_made (n : L.made κ j = none) (m : G.Entry) {κ' l y} :
    (note L κ j a d m).made κ' l = some y ↔ L.made κ' l = some y ∨ (κ' = κ ∧ l = j ∧ y = (a, d, m)) := by
  by_cases e : κ' = κ
  · subst e
    by_cases b : l = j
    · subst b; simp [note, n, eq_comm]
    · simp [note, b]
  · simp [note, e]

theorem note_total {A : Type} [AddCommMonoid A] (n : L.made κ j = none) (m : G.Entry) (φ : G.Own × G.Entry → A) :
    (note L κ j a d m).total κ φ = φ (d, m) + L.total κ φ := by
  simp only [Log.total, note, update_self]
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), update_self, n]
  simp only [Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, zero_add]
  exact congrArg _ (sum_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl)])

theorem total_apply {ι : Type} {A : ι → Type} [∀ i, AddCommMonoid (A i)] (φ : G.Own × G.Entry → (i : ι) → A i) (i : ι) :
    L.total κ φ i = L.total κ (φ · i) := by
  simp only [Log.total, Finset.sum_apply]
  exact sum_congr rfl fun l _ => by cases L.made κ l <;> rfl

theorem total_blinds (c : G.Rg) (β : G.I c → G.K c) :
    ∑ i, β i * L.total κ (·.1.e c i) = L.total κ fun y => ∑ i, β i * y.1.e c i := by
  simp only [Log.total, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => by cases L.made κ l <;> simp

theorem total_sub {A : Type} [AddCommGroup A] (φ ψ : G.Own × G.Entry → A) :
    (L.total κ fun y => φ y - ψ y) = L.total κ φ - L.total κ ψ := by
  simp only [Log.total, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ => by cases L.made κ l <;> simp

/-- What the promises on a call give. -/
structure Fair (L : G.Log) (κ : G.Key) (j : H) (a : G.Frame) : Prop where
  honest : j ∈ a.P \ G.corrupt
  many : 2 * f + 1 ≤ #a.P
  new : L.made κ j = none
  same : ∀ l y, L.made κ l = some y → y.1 = a
  once : L.Others κ a.P j → L.shown a.blind = none → ∀ κ' c, ¬ L.Done κ' a.blind c

theorem fair_of (h : ¬ L.Fouls κ j a) : Fair L κ j a := by
  simp only [Log.Fouls, not_or, not_not, not_lt, not_exists, not_and] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem neat_note (neat : Neat L) (fair : Fair L κ j a) (m : G.Entry) : Neat (note L κ j a d m) := by
  simp only [Neat, note_made fair.new]
  rintro κ' l y (s | ⟨rfl, rfl, rfl⟩)
  · refine ⟨(neat _ _ _ s).1, (neat _ _ _ s).2.1, ?_⟩
    rintro l' y' (s' | ⟨rfl, rfl, rfl⟩)
    exacts [(neat _ _ _ s).2.2 _ _ s', (fair.same _ _ s).symm]
  · refine ⟨fair.honest, fair.many, ?_⟩
    rintro l' y' (s' | ⟨-, rfl, rfl⟩)
    exacts [fair.same _ _ s', rfl]

theorem done_note_self (fair : Fair L κ j a) (m : G.Entry) {b c} :
    (note L κ j a d m).Done κ b c ↔ a.blind = b ∧ c ∈ a.rings ∧ L.Others κ a.P j := by
  constructor
  · rintro ⟨l, y, s, hb, hc, all⟩
    obtain rfl : y.1 = a := by
      rcases (note_made fair.new m).1 s with s | ⟨-, -, rfl⟩
      exacts [fair.same _ _ s, rfl]
    refine ⟨hb, hc, fun l' hl' => ?_⟩
    by_cases e : l' = l
    · subst e
      rcases (note_made fair.new m).1 s with s | ⟨-, e, -⟩
      exacts [by simp [s], absurd e (ne_of_mem_erase hl')]
    · simpa [note, ne_of_mem_erase hl'] using all l' (mem_erase.2 ⟨e, mem_of_mem_erase hl'⟩)
  · rintro ⟨hb, hc, all⟩
    exact ⟨j, (a, d, m), (note_made fair.new m).2 (.inr ⟨rfl, rfl, rfl⟩), hb, hc, fun l hl => by
      simpa [note, ne_of_mem_erase hl] using all l hl⟩

theorem done_note_other {κ' b c} (e : κ' ≠ κ) (m : G.Entry) : (note L κ j a d m).Done κ' b c ↔ L.Done κ' b c := by
  simp [Log.Done, Log.Others, note, e]

theorem gives_note (n : L.made κ j = none) (m : G.Entry) (w : G.Table) :
    Gives (note L κ j a d m) w ↔ Gives L w ∧ real w (.enter κ j a d) = m := by
  simp only [Gives, note_made n]
  constructor
  · exact fun k => ⟨⟨fun _ _ _ s => k.1 _ _ _ (.inl s), k.2⟩, k.1 _ _ _ (.inr ⟨rfl, rfl, rfl⟩)⟩
  · rintro ⟨k, e⟩
    refine ⟨?_, k.2⟩
    rintro κ' l y (s | ⟨rfl, rfl, rfl⟩)
    exacts [k.1 _ _ _ s, e]

variable (form : WordForm) (span : WordSpan) (hides : Hides G.corrupt G.hidden)
include span hides in
/-- At a completed key the honest entries less their terms sum to `Σ β_i Δ_i`. -/
theorem done_sum (neat : Neat L) (k : Gives L w) {b c} (h : L.Done κ b c) :
    ∑ i, w.2 b c i * L.total κ (·.1.e c i) = L.total κ fun y => y.2 c - y.1.t c := by
  obtain ⟨j, y, s, rfl, hc, all⟩ := h
  have zero := sum_hid span hides c (neat _ _ _ s).2.1 (w.1 κ c)
  rw [← univ_inter (_ \ _), ← sum_ite_mem] at zero
  rw [total_blinds]
  refine ((add_zero _).symm.trans (congrArg _ zero.symm)).trans ?_
  rw [Log.total, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  cases s' : L.made κ l with
  | none =>
    have : l ∉ y.1.P \ G.corrupt := fun hl => by
      by_cases e : l = j
      · simp [e, s] at s'
      · exact all l (mem_erase.2 ⟨e, hl⟩) s'
    simp [this]
  | some y' =>
    have e := (neat _ _ _ s).2.2 _ _ s'
    simp only [Option.map_some, Option.getD_some, ← k.1 _ _ _ s', real_enter, e, if_pos hc, if_pos (e ▸ (neat _ _ _ s').1)]
    ring

/-- The tested values at the last entry. -/
def tested (L : G.Log) (κ : G.Key) (d : G.Own) (c : G.Rg) : G.I c → G.K c := d.e c + L.total κ (·.1.e c)
/-- Their ideal. -/
def spanned (L : G.Log) (κ : G.Key) (d : G.Own) (c : G.Rg) : AddSubgroup (G.K c) := (Ideal.span (Set.range (tested L κ d c))).toAddSubgroup

theorem goal_none (h : L.shown a.blind = none) (c) : L.goal κ a d c =
    if G.plain ∧ tested L κ d c ≠ 0 then none else some (d.t c + L.total κ (·.1.t c), spanned L κ d c) := by
  simp only [Log.goal, h]; rfl
theorem goal_some {β} (h : L.shown a.blind = some β) (c) : L.goal κ a d c =
    some (d.t c + L.total κ (·.1.t c) + ∑ i, β c i * tested L κ d c i, ⊥) := by
  simp only [Log.goal, h]; rfl
theorem mem_spanned {c} {y : G.K c} : y ∈ spanned L κ d c ↔ ∃ b : G.I c → G.K c, ∑ i, b i * tested L κ d c i = y :=
  Ideal.mem_span_range_iff_exists_fun

include span hides in
/-- The log fixes the last entry up to `Σ β_i Δ_i`. -/
theorem last_entry (neat : Neat L) (fair : Fair L κ j a) (k : Gives L w) (last : L.Others κ a.P j) {c} (hc : c ∈ a.rings) :
    real w (.enter κ j a d) c = d.t c + L.total κ (·.1.t c) - L.total κ (·.2) c + ∑ i, w.2 a.blind c i * tested L κ d c i := by
  have := done_sum span hides (neat_note (d := d) neat fair (real w (.enter κ j a d))) ((gives_note fair.new _ w).2 ⟨k, rfl⟩)
    ((done_note_self fair _).2 ⟨rfl, hc, last⟩)
  simp only [note_total fair.new] at this
  simp only [tested, Pi.add_apply, total_apply, this, total_sub]
  ring

include form span hides in
theorem enter_shows (plain : G.plain → ∀ c, IsField (G.K c)) (neat : Neat L) (fair : Fair L κ j a) :
    Shows (unif G.Table) (Gives L) (fun w => real w (.enter κ j a d))
      ((unif G.Entry).map ((L.goal κ a d).entry a.rings (L.Others κ a.P j) (L.total κ (·.2)))) := by
  let Spread (c : G.Rg) := L.Others κ a.P j ∧ L.shown a.blind = none ∧ ¬ (G.plain ∧ tested L κ d c ≠ 0)
  refine Table.shows_congr (Table.shows_read (φ := fun w c => if Spread c then
    ∑ i, w.2 a.blind c i * tested L κ d c i + origin (spanned L κ d c) else real w (.enter κ j a d) c) _ fun δ => ?_) fun w k => ?_
  · obtain ⟨b, hb⟩ : ∃ b : G.Blinds, ∀ c, if L.Others κ a.P j ∧ L.shown a.blind = none ∧ c ∈ a.rings then
        ∑ i, b c i * tested L κ d c i = if Spread c then pick (spanned L κ d c) (origin (spanned L κ d c) + δ c) else δ c
        else b c = 0 := by
      refine (skolem (p := fun c (b : G.I c → G.K c) => if L.Others κ a.P j ∧ L.shown a.blind = none ∧ c ∈ a.rings then
        ∑ i, b i * tested L κ d c i = if Spread c then pick (spanned L κ d c) (origin (spanned L κ d c) + δ c) else δ c
        else b = 0)).1 fun c => ?_
      split_ifs with h s
      · exact mem_spanned.1 (pick_mem _ _)
      · obtain ⟨p, ne⟩ : G.plain ∧ tested L κ d c ≠ 0 := not_not.1 fun n => s ⟨h.1, h.2.1, n⟩
        obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
        obtain ⟨v, hv⟩ := (plain p c).mul_inv_cancel hi
        refine ⟨Pi.single i (δ c * v), ?_⟩
        rw [sum_eq_single i (fun i' _ e => by simp [e]) (by simp), Pi.single_eq_same, mul_assoc, mul_comm v, hv, mul_one]
      · exact ⟨0, rfl⟩
    obtain ⟨r, hr⟩ := exists_shift span hides (neat_note (d := d) neat fair 0) (Pi.single a.blind b)
      (fun κ' l c => if κ' = κ ∧ l = j then (if L.Others κ a.P j then ∑ i, b c i * tested L κ d c i else δ c) else 0) fun κ' b' c h => by
        by_cases e : κ' = κ
        · subst e
          obtain ⟨rfl, hc, last⟩ := (done_note_self fair _).1 h
          have : ∑ i, b c i * tested L κ' d c i = (note L κ' j a d 0).total κ' fun y => ∑ i, b c i * y.1.e c i := by
            simp only [note_total fair.new, ← total_blinds, tested, Pi.add_apply, total_apply, mul_add, sum_add_distrib]
          refine Eq.trans (sum_congr rfl fun l _ => ?_) ((sum_sub_distrib (s := univ) (fun l => if l = j then
            ∑ i, b c i * tested L κ' d c i else 0) _).trans (sub_eq_zero.2 ((sum_ite_eq_of_mem' univ j _ (mem_univ j)).trans this)))
          by_cases e : l = j
          · subst e; simp [note, last]
          · cases (note L κ' j a d 0).made κ' l <;> simp [e]
        · have z : (Pi.single a.blind b : G.Blind → G.Blinds) b' c = 0 := by
            by_cases e' : b' = a.blind
            · subst e'
              have := hb c
              rw [Pi.single_eq_same]
              split_ifs at this with h'
              exacts [absurd ((done_note_other e _).1 h) (fair.once h'.1 h'.2.1 _ _),
                absurd ((done_note_other e _).1 h) (fair.once h'.1 h'.2.1 _ _), this]
            · rw [Pi.single_eq_of_ne e']; rfl
          exact sum_eq_zero fun l _ => by cases (note L κ j a d 0).made κ' l <;> simp [e, z]
    refine ⟨(r, Pi.single a.blind b), gives_add form (fun κ' l y s c hc => ?_) fun b' s => ?_, fun w => funext fun c => ?_⟩
    · rw [hr κ' l y ((note_made fair.new 0).2 (.inl s)) c hc, if_neg]
      rintro ⟨rfl, rfl⟩
      simp [fair.new] at s
    · by_cases e : b' = a.blind
      · subst e
        show (Pi.single a.blind b : G.Blind → G.Blinds) a.blind = 0
        rw [Pi.single_eq_same]
        exact funext fun c => by simpa [s] using hb c
      · exact Pi.single_eq_of_ne e _
    · simp only [Committing.Goal.entry, Pi.add_apply]
      refine if_ctx_congr .rfl (fun hc => ?_) fun _ => rfl
      have mv := hr κ j (a, d, 0) ((note_made fair.new 0).2 (.inr ⟨rfl, rfl, rfl⟩)) c hc
      simp only [and_self, if_true] at mv
      have hb := hb c
      by_cases last : L.Others κ a.P j
      · simp only [if_pos last] at mv ⊢
        rcases (L.shown a.blind).eq_none_or_eq_some.symm with ⟨β, sh⟩ | sh
        · simp [goal_some sh, pick_bot]
        · rw [if_pos ⟨last, sh, hc⟩] at hb
          by_cases s : Spread c
          · simp only [goal_none sh, if_neg s.2.2, if_pos s, Option.elim_some, Prod.snd_add, Pi.add_apply, Pi.single_eq_same] at hb ⊢
            rw [pick_add _ (mem_spanned.2 ⟨_, rfl⟩), add_assoc _ (origin _), pick_add _ (mem_spanned.2 ⟨_, rfl⟩), pick_origin, ← hb]
            simp only [add_mul, sum_add_distrib, add_zero]
          · have p : G.plain ∧ tested L κ d c ≠ 0 := not_not.1 fun n => s ⟨last, sh, n⟩
            simp only [goal_none sh, if_pos p, if_neg s, Option.elim_none] at hb ⊢
            rw [real_add form _ _ _ _ _ _ hc, mv, hb]
      · have s : ¬ Spread c := fun s => last s.1
        simp only [if_neg last, if_neg s] at mv ⊢
        rw [real_add form _ _ _ _ _ _ hc, mv]
  · funext c
    simp only [Committing.Goal.entry]
    split_ifs with hc last s s
    · rw [goal_none s.2.1, if_neg s.2.2, Option.elim_some, pick_add _ (mem_spanned.2 ⟨_, rfl⟩), pick_origin, add_zero,
        last_entry span hides neat fair k last hc]
    · rcases (L.shown a.blind).eq_none_or_eq_some.symm with ⟨β, sh⟩ | sh
      · rw [goal_some sh, Option.elim_some, pick_bot, last_entry span hides neat fair k last hc, k.2 _ _ sh]; ring
      · rw [goal_none sh, if_pos (not_not.1 fun n => s ⟨last, sh, n⟩), Option.elim_none]
    · exact absurd s.1 last
    · rfl
    · exact if_neg hc

include form span hides in
theorem open_shows (neat : Neat L) {b} (sh : L.shown b = none) :
    Shows (unif G.Table) (Gives L) (fun w => w.2 b) (given (unif G.Blinds) fun β => ∀ κ c, L.Done κ b c →
      ∑ i, β c i * L.total κ (·.1.e c i) = L.total κ fun y => y.2 c - y.1.t c) := by
  refine shows_given (fun w k κ c h => done_sum span hides neat k h) fun x y hx hy => ?_
  obtain ⟨r, hr⟩ := exists_shift span hides neat (Pi.single b (y - x)) 0 fun κ b' c h => by
    by_cases e : b' = b
    · subst e
      have := sub_eq_zero.2 ((hx κ c h).trans (hy κ c h).symm)
      rw [total_blinds, total_blinds, ← total_sub] at this
      exact (sum_congr rfl fun l _ => by cases L.made κ l <;> simp [sub_mul]).trans this
    · exact sum_eq_zero fun l _ => by cases L.made κ l <;> simp [Pi.single_eq_of_ne e]
  refine ⟨(r, Pi.single b (y - x)), gives_add form hr fun b' s => Pi.single_eq_of_ne (fun e : b' = b => s (e ▸ sh)) _, fun w => ?_⟩
  simp only [Prod.snd_add, Pi.add_apply, Pi.single_eq_same]
  exact ⟨fun e => add_right_cancel (e.trans (add_sub_cancel x y).symm), fun e => e ▸ add_sub_cancel _ y⟩

theorem stay (x : G.Ask) (L : G.Log) (h : L.foul) : ∀ r ∈ (ideal x L).support, r.2.foul := by
  intro r hr
  cases x with
  | enter κ j a d => obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inl h
  | «open» b =>
    simp only [ideal] at hr
    split at hr
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
    · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h

include form span in
theorem step (ok : G.Ok) (x : G.Ask) (L : G.Log) (h : ¬ L.foul ∧ Neat L) :
    Table.Step (unif G.Table) real ideal Gives (·.foul) (fun L => ¬ L.foul ∧ Neat L) x L := by
  cases x with
  | enter κ j a d =>
    by_cases foul : L.Fouls κ j a
    · exact .inl fun r hr => by obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact .inr foul
    refine .inr ⟨note L κ j a d, ?_, fun w _ => ⟨⟨fun e => e.elim h.1 foul, neat_note h.2 (fair_of foul) _⟩,
      gives_note (fair_of foul).new _⟩⟩
    have := (enter_shows (d := d) form span ok.1 ok.2.2 h.2 (fair_of foul)).map fun m => (m, note L κ j a d m)
    rwa [PMF.map_comp] at this
  | «open» b =>
    cases sh : L.shown b with
    | some β =>
      refine .inr ⟨fun _ => L, ?_, fun w k => ⟨h, fun w' => ⟨fun k' => ⟨k', (k'.2 _ _ sh).trans (k.2 _ _ sh).symm⟩, And.left⟩⟩⟩
      simp only [ideal, sh]
      exact shows_const fun w k => congrArg (·, L) (k.2 _ _ sh)
    | none =>
      refine .inr ⟨fun β => { L with shown := update L.shown b (some β) }, ?_, fun w _ => ⟨h, fun w' => ⟨fun k => ⟨⟨k.1, fun b' β s => ?_⟩,
        k.2 b _ (update_self b _ L.shown)⟩, fun k => ⟨k.1.1, fun b' β s => ?_⟩⟩⟩⟩
      · simp only [ideal, sh]
        exact (open_shows form span ok.1 h.2 sh).map fun β => (β, ({ L with shown := update L.shown b (some β) } : G.Log))
      · exact k.2 b' β ((update_of_ne (fun e : b' = b => by simp [e, sh] at s) ..).trans s)
      · by_cases e : b' = b
        · subst e; exact k.2.trans (Option.some.inj ((update_self b' _ L.shown).symm.trans s))
        · exact k.1.2 b' β ((update_of_ne e ..).symm.trans s)
end Entries

theorem entries_of (form : WordForm) (span : WordSpan) : Entries := fun _ _ _ _ ok _ A =>
  Table.within Entries.stay (Entries.step form span ok) ⟨id, fun _ _ _ s => by cases s⟩
    (fun _ => ⟨fun _ _ _ s => (by cases s), fun _ _ s => by cases s⟩) A

end RobustTools.Proof
