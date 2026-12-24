import Graupel.Adaptive.Keys.Proof.HiddenAfter
import Graupel.Adaptive.Keys.Proof.Outer
/-! # Hidden keys: the records, repeated strings and two messages with one μ -/
noncomputable section
namespace Graupel.Adaptive.After.Hidden
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Falls Graupel.Proof
open Common (Game Gains avg avg_pure onSide)
open Common.Hop.Made (rest_zero)
open Graupel.Falls.Mirror (Real Read New closing begin begun pure_le leaves_fixed leaves_fmap fixed_route)
open Graupel.Proof.Text (map_twice then_map map_then leaves_via)
open Graupel.Out.Mu (spends_more)
open Graupel.Tamper.Release (Test Opens)
open scoped ENNReal
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) (rel : Bool) {α : Type}
attribute [local irreducible] Tamper.Short

/-! ## The game with its lists in one state -/
instance (z : Cell) : Countable z.Ans := by rcases z with y | z; exacts [Falls.Mirror.countable_prf y, Falls.Mirror.countable_query z]
abbrev law : (z : Cell) → PMF z.Ans := laws PrfInput.dist Query.law
abbrev Now := Mirror.Now F T N × Finset Party
def serving : (x : Call S F T N) → Now F T N → Prog Cell Cell.Ans (Reply S F T N x × Now F T N)
  | .inl (.inl x), (⟨a, true, κ, s⟩, C) => (fun r => (r.1, ⟨a, true, κ, r.2⟩, C)) <$> hosts F T N C κ x s
  | x, u => (fun r => (r.1, r.2, if r.2.changed && !u.1.changed then univ.filter u.1.s.g.log.Corrupt else u.2)) <$> (Mirror.serving S F T N x u.1).via shared
def starting : Prog Cell Cell.Ans (Given E × Now F T N) := (fun y => (y.1, ⟨false, false, y.2.1, begin F T N y.2.2⟩, ∅)) <$> (opening F T N).via shared
def ending (P : Mirror.Now F T N × Read F T N → Prop) (f : Forgery types) (u : Now F T N) : Prog Cell Cell.Ans Bool :=
  ((fun r => decide (P (u.1, r))) <$> closing F T N f u.1.s).via shared
/-- The game whose verdict is the event P. -/
def event (P : Mirror.Now F T N × Read F T N → Prop) : Game (Given E) (Reply S F T N) (Forgery types) :=
  .on law (starting F T N) (serving S F T N) (ending F T N P)
theorem fixed_shared (g : (z : Cell) → z.Ans) (p : Prog Query Query.Ans α) : fixed g (p.via shared) = fixed (fun z => g (.inr z)) p :=
  fixed_route (fun _ => rfl) p
theorem fixed_any (g : (z : Cell) → z.Ans) (C w x) : ∃ g', ∀ {α : Type} (p : Prog Query Query.Ans α),
    fixed g (p.via (reads F T N C w x)) = fixed g' p :=
  ⟨fun z => eval g (reads F T N C w x z), fixed_route fun | .inl _ => rfl | .inr (k, y) => by simp only [reads]; split_ifs <;> rfl⟩
theorem opening_idle : Leaves (fun y => ∀ i, ∃ p, (y.2.2.state i : State E × List (State E)).1 = ⟨p, fun _ => .idle, fun _ => none⟩) (opening F T N) := by
  unfold opening Tamper.dealer
  simp only [Common.via_bind, Common.via_sample, Common.via_pure]
  exact leaves_fmap (P := fun y : Keys × (Party → State E) => ∀ i, ∃ p, y.2 i = ⟨p, fun _ => .idle, fun _ => none⟩)
    (leaves_bind (leaves_true _) fun _ _ _ _ _ => ⟨_, rfl⟩) fun _ u => u
theorem law_keys : lazy law ((·.2.1) <$> (opening F T N).via shared) (fun _ => none) = keyGenDist := by
  have e : lazy law (keyGen.via fun z => call (R := Cell.Ans) (.inr (.inl z))) (fun _ => none) = keyGenDist := Moment.tables.1 _ _ _ _ _
    Oracle.dist law (fun z => .inr (.inl z)) (fun _ v => v) keyGen (fun _ _ h => by cases h; rfl) fun _ => PMF.map_id _
  have s : (·.2.1) <$> (opening F T N).via shared = (keyGen.via fun z => call (R := Cell.Ans) (.inr (.inl z))) >>= fun κ =>
      sample (unif (Fin (T - 1) → RQ)) >>= fun _ => sample (unif (Party × Party → Key)) >>= fun _ => pure κ := by
    unfold opening Tamper.dealer
    simp only [Common.via_bind, Common.via_sample, Common.via_pure, _root_.map_bind, map_pure, via_via]
    rfl
  rw [s, lazy_bind, ← e, lazy_eq_map (keyGen.via _)]
  refine congrArg _ (funext fun r => ?_)
  exact (PMF.bind_const ..).trans (PMF.bind_const ..)
theorem answer_before (test : Test E) (x a κ g l C u) : answer S F T N test (.inl (.inl x)) ⟨⟨a, false, κ, g, l⟩, C, u⟩ =
    ((fun r => (r.1, ⟨⟨a, false, κ, r.2, l⟩, C, u⟩)) <$> early F T N x g).via shared :=
  (congrArg _ (Common.via_map ..)).trans ((Functor.map_map ..).trans (Eq.symm (Common.via_map ..)))
theorem serving_before (x a κ s C) : serving S F T N (.inl (.inl x)) (⟨a, false, κ, s⟩, C) =
    ((fun r => (r.1, ⟨a, false, κ, { s with g := r.2 }⟩, C)) <$> early F T N x s.g).via shared :=
  (congrArg _ (Common.via_map ..)).trans ((Functor.map_map ..).trans (Eq.symm (Common.via_map ..)))
/-- The record under the opening key after a move. -/
def noted (s : Play F T N) (l : List Release.Entry) : (x : Call S F T N) → Reply S F T N x → List Release.Entry
  | .inl (.inl x), r => if s.changed then entries F T N Opens s.κ s.g x r ++ l else l
  | _, _ => l
variable {S} (A : Adversary S F T N)
/-- A forgery on short keys with no collision. -/
def Wins (r : Mirror.Now F T N × Read F T N) : Prop :=
  r.1.changed ∧ Short r.1.κ ∧ Graupel.Apart F r.2.1.2.hashed ∧ r.2.2.1 ∧ New F T N rel r.2.1.2 r.2.1.1
attribute [local irreducible] opening
/-- The record by a test against the record under the opening key, along an invariant I that holds from all first keys outside bad. -/
theorem chance_le (test : Test E) (new) (bad : Keys → Prop) (I : Play F T N → List Release.Entry → Prop) {ε : ℝ} (e0 : 0 ≤ ε)
    (rare : keyGenDist.toOuterMeasure {κ | bad κ} ≤ .ofReal ε)
    (start : ∀ κ g, ¬ bad κ → (∀ i, ∃ p, (g.state i : State E × List (State E)).1 = ⟨p, fun _ => .idle, fun _ => none⟩) → I ⟨false, false, κ, g, []⟩ [])
    (step : ∀ x s l, I s l → ∀ g, ∀ r ∈ (fixed g (After.answer S F T N test x s)).support, I r.2 (noted S F T N s l x r.1))
    (fin : ∀ (p : Play F T N) (s : Real F T N) f, I p s.entries → p.g = s.g → Short p.κ → new p.record p.g.log f → New F T N rel s f) :
    chance S F T N test new A ≤ (event S F T N (Wins F T N rel)).chance A + ε := by
  let ask := (fun y => decide (bad y.2.1)) <$> (opening F T N).via shared
  have few : lazy law ask (fun _ => none) true ≤ .ofReal ε := by
    refine le_trans (le_of_eq ?_) rare
    rw [← law_keys F T N, lazy_map, lazy_map, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.map_apply]
    exact tsum_congr fun y => by by_cases u : bad y.2.1 <;> simp [u, Set.indicator]
  have form : chance S F T N test new A = (lazy law (play
      ((fun y => (y.1, (⟨⟨false, false, y.2.1, y.2.2, []⟩, ∅, []⟩ : Kept F T N))) <$> (opening F T N).via shared) (answer S F T N test)
      (fun f s => (fun b => @decide (s.play.changed ∧ Short s.play.κ ∧ Graupel.Apart F s.hashed ∧ b) (propDecidable _)) <$>
        ((model F T N).forged 4 (new s.play.record) f s.play.g).via shared) A) (fun _ => none) true).toReal := by
    rw [chance, Falls.Mirror.pr_eq]
    simp only [play, then_map, map_then, map_twice]; rfl
  rw [form, event, chance_on, ← ENNReal.toReal_ofReal e0, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) (le_trans ?_ (add_le_add_right few _))
  refine (lazy_le law _ (play (starting F T N) (serving S F T N) (ending F T N (Wins F T N rel)) A) ask 1 0 fun g => ?_).trans (by simp)
  rw [one_mul, add_zero, ← Up.worth_on, ← Up.worth_on, ← avg_true]
  simp only [Up.Fix.worth, Up.Fix.on, starting, ask, fixed_map, avg_map]
  rw [Common.avg_eq_mean, Common.avg_eq_mean, Common.avg_eq_mean, ← mean_add]
  refine avg_le_avg fun y m => ?_
  by_cases b : bad y.2.1
  · exact (mean_le_one _ fun _ => PMF.coe_le_one ..).trans (le_add_left (by simp [b, indB]))
  simp only [comp_apply]
  refine le_add_right (val_le_rel (fun (s : Kept F T N) (u : Now F T N) => ∃ l, s = ⟨⟨u.1.chosen, u.1.changed, u.1.κ, u.1.s.g, l⟩, u.2, u.1.s.hashed⟩ ∧
    I s.play u.1.s.entries) ?_ ?_ _ _ (⟨false, false, y.2.1, begin F T N y.2.2⟩, ∅) ⟨[], rfl, start _ _ b (leaves_fixed g (leaves_via (opening_idle F T N) _) y m)⟩)
  · rintro f _ u ⟨l, rfl, i⟩
    rw [ending, fixed_shared, fixed_shared, ← fixed_map]
    simp only [Model.forged, closing, then_map, fixed_bind, bind_true]
    exact avg_le_avg fun b _ => (avg_const ..).ge.trans (avg_le_avg fun _ _ => (avg_const ..).ge.trans
      (avg_le_avg fun _ _ => pure_le fun c => ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, fin _ _ _ i rfl c.2.1 c.2.2.2.2⟩))
  rintro x _ ⟨⟨a, c, κ, s⟩, C⟩ G G' ⟨l, rfl, i⟩ le
  have keep := step x _ _ i
  rcases x with (x | d) | z
  · cases c
    · erw [answer_before, serving_before, fixed_shared, fixed_shared, fixed_map, fixed_map, avg_map, avg_map]
      refine avg_le_avg fun r m => le _ _ _ ⟨l, rfl, keep (fun z => g (.inr z)) (r.1, ⟨a, false, κ, r.2, l⟩) ?_⟩
      rw [answer_early, fixed_map]; exact (PMF.mem_support_map_iff ..).2 ⟨r, m, rfl⟩
    · obtain ⟨g', e⟩ := fixed_any F T N g C s.g x
      erw [answer, serving, hosts, fixed_map, fixed_map, avg_map, avg_map, e, e, Mirror.host, fixed_map, avg_map]
      refine avg_le_avg fun r m => le _ _ _ ⟨_, rfl, keep g' (r.1, _) ?_⟩
      rw [answer_late, fixed_map, ← Falls.Mirror.hosting_fst F T N g' x s.g s.hashed]
      exact (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨r, m, rfl⟩, rfl⟩
  · have k := keep (fun z => g (.inr z)) _ ((PMF.mem_support_pure_iff ..).2 rfl)
    cases a <;> cases c <;> refine (avg_pure ..).trans_le (le_of_le_of_eq (le _ _ _ ⟨l, ?_, ?_⟩) (Eq.symm (avg_pure ..))) <;>
      first | rfl | exact k
  · cases a
    · refine (avg_bind ..).trans_le (le_of_le_of_eq (avg_le_avg fun y m => (avg_pure ..).trans_le (le_of_le_of_eq (le _ _ _ ⟨l, ?_, ?_⟩)
        (Eq.symm (avg_pure ..)))) (avg_bind ..).symm)
      exacts [rfl, keep (fun z => g (.inr z)) (_, _) ((PMF.mem_support_bind_iff ..).2 ⟨y, m, (PMF.mem_support_pure_iff ..).2 rfl⟩)]
    · refine (avg_pure ..).trans_le (le_of_le_of_eq (le _ _ _ ⟨l, ?_, ?_⟩) (Eq.symm (avg_pure ..)))
      exacts [rfl, keep (fun z => g (.inr z)) _ ((PMF.mem_support_pure_iff ..).2 rfl)]

/-! ## Repeated strings -/
/-- Each move is a move of the game on public oracles at some table. -/
theorem serving_at (g : (z : Cell) → z.Ans) (x) (u : Now F T N) : ∃ g', ∃ C : _ → Finset Party, fixed g (serving S F T N x u) =
    (fixed g' (Mirror.serving S F T N x u.1)).map fun r => (r.1, r.2, C r) := by
  obtain ⟨⟨a, b, κ, s⟩, C⟩ := u
  have other (x) (e : serving S F T N x (⟨a, b, κ, s⟩, C) = (fun r => (r.1, r.2, if r.2.changed && !b then univ.filter s.g.log.Corrupt else C)) <$>
      (Mirror.serving S F T N x ⟨a, b, κ, s⟩).via shared) : ∃ g', ∃ C' : _ → Finset Party, fixed g (serving S F T N x (⟨a, b, κ, s⟩, C)) =
      (fixed g' (Mirror.serving S F T N x ⟨a, b, κ, s⟩)).map fun r => (r.1, r.2, C' r) := ⟨_, _, by rw [e, fixed_map, fixed_shared]⟩
  rcases x with (x | d) | y
  · cases b
    · exact other _ rfl
    · obtain ⟨g', e⟩ := fixed_any F T N g C s.g x
      refine ⟨g', fun _ => C, (fixed_map ..).trans ((congrArg _ (e _)).trans (Eq.symm ((congrArg _ (fixed_map ..)).trans (PMF.map_comp ..))))⟩
  all_goals exact other _ rfl
set_option exponentiation.threshold 400 in
theorem strings_le : (event S F T N fun r => ¬ r.2.1.2.strings.Nodup).chance A ≤ 1 / 2 ^ 257 := by
  have hc (u : Seed) : unif Seed u ≤ .ofReal (1 / 2 ^ 384) := by
    rw [PMF.uniformOfFintype_apply, one_div, ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
  refine (chance_on ..).trans_le (ENNReal.toReal_le_of_le_ofReal (by positivity) ((lazy_le law _ (pure false) (pure false) 0
    (.ofReal (1 / 2 ^ 257)) fun g => le_add_left ?_).trans (by simp [lazy_pure])))
  refine ((fixes _ _ _ _ _ _ _ law _ _ _ _).1 g).trans_le ?_
  rw [starting, fixed_map, avg_map]
  refine (avg_le_avg fun d m => ?_).trans (avg_const ..).le
  rw [comp_apply]
  refine (val_le_falls (fun u : Now F T N => Falls.Mirror.owed F T N (.ofReal (1 / 2 ^ 384)) u.1.s) (fun a u => ?_) (fun x u => ?_) _ _).trans ?_
  · rw [ending, fixed_shared]
    refine (Falls.Mirror.event_state F T N _ (fun s => ¬ s.strings.Nodup) a u.1.s _).trans ?_
    by_cases n : u.1.s.strings.Nodup
    · simp [n]
    · rw [Falls.Mirror.owed, if_neg n]; exact PMF.coe_le_one ..
  · obtain ⟨g', C, e⟩ := serving_at F T N g x u
    rw [e, avg_map]; exact Mirror.owed_step F T N hc g' x u.1
  · have none : begun F T N (begin F T N d.2.2) = 0 := by
      show blocks F T N d.2.2.log = 0
      rw [blocks, leaves_fixed g (leaves_via (Mirror.opening_leaves F T N) _) d m]; rfl
    rw [Falls.Mirror.owed, if_pos (by exact List.nodup_nil), if_pos (by exact ⟨Nat.zero_le _, none ▸ Nat.zero_le _⟩)]
    exact (rest_zero _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (by norm_num))

/-! ## Two messages with one μ -/
def watch : Cell → Bool | .inr z => Falls.Mirror.watch z | _ => false
def marks : (z : Cell) → z.Ans → (Fin 64 → Fin 256) | .inr z, v => Falls.Mirror.marks z v | _, _ => 0
variable (S) in
abbrev twin := event S F T N fun r => r.2.2.2.1 ∈ r.2.2.2.2
theorem spread : Spread (twin S F T N) watch marks (1 / 2 ^ 512) := by
  rintro (_ | z) (_ | z') y' h h' n
  · cases h
  · cases h
  · cases h'
  · exact Falls.Mirror.spread F T N z z' y' h h' fun e => n (congrArg _ e)
theorem asked_shared (g : (z : Cell) → z.Ans) (p : Prog Query Query.Ans α) : eval g (p.via shared) = eval (fun z => g (.inr z)) p ∧
    asked g (p.via shared) = (asked (fun z => g (.inr z)) p).map .inr := by
  induction p with
  | ret a => exact ⟨rfl, rfl⟩
  | draw q k ih => exact ih _
  | ask z k ih => exact ⟨(ih _).1, (congrArg (· ++ [Sum.inr z]) (ih (g (.inr z))).2).trans (List.map_append (l₂ := [z])).symm⟩
theorem twin_le : (twin S F T N).chance A ≤ ((twin S F T N).logged (isOracle F T N) watch fun _ _ l => ¬ Hop.Apart marks l).chance A := by
  rw [← (collides _ _ _ _ (twin S F T N) (isOracle F T N) watch A).1]
  refine on_le law (fun _ s t => s = t) (fun g G G' le => avg_le_avg fun y _ => le _ _ _ rfl)
    (fun g x s t G G' e le => e ▸ avg_le_avg fun y _ => le _ _ _ rfl) (fun g f s t e => ?_) A
  cases e
  have e : raise ((twin S F T N).last f s.1) = _ := raise_lower _
  have nd := noDraw_serve (r := logger watch) (noDraw_via (r := shared) (noDraw_map (fun r => @decide (r.2.2.1 ∈ r.2.2.2) (propDecidable _))
    (Falls.Mirror.noDraw_closing F T N f s.1.1.s)) fun _ => noDraw_call _) (fun _ _ => fun _ => trivial) s.2
  erw [e, fixed_map, fixed_map, fixed_eval g nd, PMF.pure_map, PMF.pure_map, eval_logger g watch]
  refine pure_le fun h apart => ?_
  simp only [(asked_shared g _).1, (asked_shared g _).2, eval_map, asked_map, decide_eq_true_eq] at h apart
  refine Falls.Mirror.twin_marks F T N (fun z => g (.inr z)) f s.1.1.s [] h fun a u b v c => ?_
  have mem {a : (z : Query) × z.Ans} (u : a ∈ ((asked (fun z => g (.inr z)) (closing F T N f s.1.1.s)).filter Falls.Mirror.watch).map
      (fun z => ⟨z, g (.inr z)⟩) ++ []) : (⟨.inr a.1, a.2⟩ : (z : Cell) × z.Ans) ∈
      (((asked (fun z => g (.inr z)) (closing F T N f s.1.1.s)).map Sum.inr).filter watch).map (fun z => ⟨z, g z⟩) ++ s.2 := by
    obtain ⟨z, m, rfl⟩ := List.mem_map.1 (List.append_nil _ ▸ u)
    exact List.mem_append_left _ (List.mem_map.2 ⟨.inr z, List.mem_filter.2 ⟨List.mem_map_of_mem (List.mem_filter.1 m).1, (List.mem_filter.1 m).2⟩, rfl⟩)
  exact Sum.inr.inj (apart _ (mem u) _ (mem v) c)
theorem calls_route {r : (z : Query) → Prog Cell Cell.Ans z.Ans} (h : ∀ z, Law.Calls watch (r z) (1 * (Falls.Mirror.watch z).toNat))
    {p : Prog Query Query.Ans α} {n : ℕ} (u : Law.Calls Falls.Mirror.watch p n) : Law.Calls watch (p.via r) n := (one_mul n) ▸ calls_via u h
theorem calls_shared (z) : Law.Calls watch (shared z) (1 * (Falls.Mirror.watch z).toNat) := calls_call _ (one_mul _).ge
theorem calls_down {p : Prog Cell Cell.Ans α} {n : ℕ} (u : Law.Calls watch p n) : Law.Calls (onSide watch) (lower p) n :=
  (one_mul n) ▸ calls_via u fun _ => calls_call _ (one_mul _).ge
theorem serving_calls (x : Call S F T N) (u : Now F T N) (hx : ¬ isOracle F T N x) : Law.Calls watch (serving S F T N x u) 1792 ∧
    Leaves (fun y => y.2.1.s.g.log.events.length ≤ u.1.s.g.log.events.length + 1) (serving S F T N x u) := by
  have h := Mirror.serving_calls F T N x u.1 hx
  obtain ⟨⟨a, b, κ, s⟩, C⟩ := u
  have other := And.intro ((Law.calls_map (f := fun r => (r.1, r.2, if r.2.changed && !b then univ.filter s.g.log.Corrupt else C))).2 (calls_route calls_shared h.1))
    (leaves_fmap (f := fun r => (r.1, r.2, if r.2.changed && !b then univ.filter s.g.log.Corrupt else C))
      (P' := fun y => y.2.1.s.g.log.events.length ≤ s.g.log.events.length + 1) (leaves_via h.2 shared) fun _ => id)
  rcases x with (x | d) | y
  · cases b
    · exact other
    · have h' := Falls.Mirror.host_calls F T N x s hx
      rw [serving, hosts, Mirror.host_eq]
      refine ⟨Law.calls_map.2 (calls_route (r := reads F T N C s.g x) (fun | .inl z => calls_shared _ | .inr (k, y) => ?_) (Law.calls_map.2 h'.1)),
        leaves_fmap (leaves_via (leaves_fmap h'.2 fun _ => id) _) fun _ => id⟩
      simp only [reads]; split_ifs <;> exact calls_call _ (Nat.zero_le _)
  all_goals exact other
theorem starting_leaves : Leaves (fun y => y.2.1.s.g.log.events.length = 0) (starting F T N) :=
  leaves_fmap (leaves_via (Mirror.opening_leaves F T N) _) fun _ h => congrArg List.length h
theorem budget (M : ℕ) : (twin S F T N).Budget (isOracle F T N) (onSide watch)
    (fun u m => 1800 * m + 2 * u.1.s.g.log.events.length + 6) M (2 ^ 15 * (M + 2)) where
  first _ := spends_more (k := 0) (P := fun y : Given E × Now F T N => y.2.1.s.g.log.events.length = 0)
    (calls_down (Law.calls_map.2 (calls_route calls_shared (Mirror.opening_calls F T N))))
    (leaves_via (starting_leaves F T N) _)
    (Nat.zero_le _) fun y r h e => by have : 2 ^ 15 * (M + 2) = 32768 * M + 65536 := (by ring); omega
  host x s m hx := spends_more (calls_down (serving_calls F T N x s (by simpa using hx)).1)
    (leaves_via (serving_calls F T N x s (by simpa using hx)).2 _) (by omega) fun y r h e => by omega
  last a s m := Law.calls_mono (calls_down (calls_route calls_shared (Law.calls_map.2 (Falls.Mirror.calls_closing F T N a s.1.s)))) (by omega)
theorem profile : (twin S F T N).Profile (isOracle F T N) (fun _ => false) (fun _ => 1) := by
  rintro (((z | _ | _ | _) | _) | _) ⟨⟨a, _ | _, κ, s⟩, C⟩ hx <;> try cases hx
  · exact ⟨call (Sum.inr (Sum.inr z)), rfl, fun _ => weigh_side _ le_rfl⟩
  have e : (twin S F T N).host (.inl (.inl (.oracle z))) (⟨a, true, κ, s⟩, C) = lower (reads F T N C s.g (.oracle z) z >>= fun v =>
    pure (v, ⟨a, true, κ, s⟩, C)) := congrArg lower (Law.bind_assoc ..)
  rw [e]
  rcases z with z | ⟨k, y⟩
  · exact ⟨call (Sum.inr (Sum.inr (Sum.inl z))), rfl, fun _ => weigh_side _ le_rfl⟩
  simp only [reads]; split_ifs
  exacts [⟨call (Sum.inr (Sum.inl y)), rfl, fun _ => weigh_side _ le_rfl⟩, ⟨call (Sum.inr (Sum.inr (Sum.inr (k, y)))), rfl, fun _ => weigh_side _ le_rfl⟩]

/-! ## The join -/
theorem event_split {P P₁ P₂ : Mirror.Now F T N × Read F T N → Prop} (h : ∀ r, P r → P₁ r ∨ P₂ r) :
    (event S F T N P).chance A ≤ (event S F T N P₁).chance A + (event S F T N P₂).chance A := by
  have e (P : Mirror.Now F T N × Read F T N → Prop) : event S F T N P = { event S F T N fun _ => True with
      last := fun f (u : Now F T N) => (fun r => decide (P r)) <$> lower (((u.1, ·) <$> closing F T N f u.1.s).via shared) } := by
    unfold event Game.on; congr 1; funext f s
    refine Eq.trans (congrArg lower ?_) (Hop.via_map ..)
    rw [ending, ← Common.via_map, map_twice]
  rw [e P, e P₁, e P₂]
  exact splits _ _ _ _ (event S F T N fun _ => True) A _ (fun f (u : Now F T N) => lower (((u.1, ·) <$> closing F T N f u.1.s).via shared)) _ _ _
    fun r u => by simpa using h r (by simpa using u)
/-- The win with no repeated string and no second message with the same μ. -/
def Sound (r : Mirror.Now F T N × Read F T N) : Prop := Wins F T N rel r ∧ r.2.1.2.strings.Nodup ∧ r.2.2.2.1 ∉ r.2.2.2.2
set_option exponentiation.threshold 600 in
theorem wins_le {q M : ℕ} (b : Bounded F T N A q M) : let k : ℝ := q + 2 ^ 15 * (M + 2)
    (event S F T N (Wins F T N rel)).chance A ≤ 1 / 2 ^ 257 + k * (k - 1) / 2 / 2 ^ 512 + (event S F T N (Sound F T N rel)).chance A := by
  intro k
  have mu : (twin S F T N).chance A ≤ k * (k - 1) / 2 / 2 ^ 512 := by
    have := (((collides _ _ _ _ (twin S F T N) (isOracle F T N) watch A).2 (.counted q) 1 (2 ^ 15 * (M + 2)) (profile F T N)
      ((meets _ _ _ _ _).1 A q fun x => (b x).1)).1 _ marks (1 / 2 ^ 512) (by positivity) (spread F T N)).1
      ((owns _ _ _ _ _ _ _ _ (twin S F T N) (isOracle F T N) (onSide watch) A M fun x => (b x).2).2.1 _ _ (budget F T N M))
    refine ((twin_le F T N A).trans this).trans_eq ?_
    simp only [Gains.counted, k]; push_cast; ring
  have s₁ := event_split F T N A (P := Wins F T N rel) (P₁ := Sound F T N rel)
    (P₂ := fun r => ¬ r.2.1.2.strings.Nodup ∨ r.2.2.2.1 ∈ r.2.2.2.2) fun r h => by unfold Sound; tauto
  have s₂ := event_split F T N A (P := fun r => ¬ r.2.1.2.strings.Nodup ∨ r.2.2.2.1 ∈ r.2.2.2.2) fun r h => h
  have := strings_le F T N A
  unfold twin at mu
  linarith
end Graupel.Adaptive.After.Hidden
