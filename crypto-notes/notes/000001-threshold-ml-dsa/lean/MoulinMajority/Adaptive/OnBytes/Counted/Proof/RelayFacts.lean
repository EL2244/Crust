import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayFold
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayNeat
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayRead
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.WideCode
import MoulinMajority.Counted.Proof.Programs.FillPut
/-! # New statements, with their streams -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open scoped ENNReal
open Moulin.Engine (nth)
open MoulinMajority.Counted.Programs (ev_filled evEnd)
variable {α γ Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' c₃ : Code} {b n m m' m'' m₃ β f : ℕ}
  {F : Facts} {t : View} {raw : Place → Option Stream} {x : Place}

def tabs (raw : Place → Option Stream) : Rep View := fun t w => table (maybe (either stream headAt)) t.1 (place 0 w) ∧
  table (maybe (maybe drawn)) t.2 (place 1 w) ∧ table (maybe stream) raw (place 2 w) ∧ backTabs .mk (place 3 w)
theorem facts.tabs (h : facts F w) : tabs F.m.raw F.view w := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
theorem facts.neat (h : facts F w) : Neat F := h.2.2.2.2
theorem tabs.facts (h : tabs F.m.raw t w) (e : F.view = t) (g : Neat F) : facts F w := by subst e; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, g⟩
theorem facts_start {a : Val} (h : backTabs .mk a) : facts ⟨[], {}⟩ (tuple [num 0, num 0, num 0, a]) :=
  ⟨fun _ => get_zero _, fun _ => get_zero _, fun _ => get_zero _, h,
    ⟨nofun, fun _ q => absurd rfl q, nofun, fun _ _ _ _ q => absurd rfl q, fun _ _ q => absurd rfl q, fun _ _ q => absurd rfl q, fun _ q => absurd rfl q⟩⟩
theorem mark_made : Made 100 fun g => ∀ E raw b (t : View) x y d w u a e, tabs raw t w → sized b x u → either stream headAt y a → maybe drawn d e →
    Ev E (pair (pair (pair w u) a) e) (mark x y d t) (tabs raw) g (6 * b + 100) := by
  apply Exists.intro; refine ⟨fun E raw b ⟨K, T⟩ x y d w u a e h h₁ h₂ h₃ => ?_, ?_⟩
  · have : Has _ x u := ⟨h₁⟩; have : Has _ y a := ⟨h₂⟩; have : Has _ d e := ⟨h₃⟩
    have W : Ev E (pair (pair (pair w u) a) e) () (fun _ z => z = w) (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
    have A := W.place 0 (y := K) fun _ q => q ▸ h.1
    have B := W.place 1 (y := T) fun _ q => q ▸ h.2.1
    have : Cost.Source (pair (pair (pair w u) a) e) T := ⟨⟩
    have C := W.comp (e' := ()) (r' := fun _ z => z = w.snd.snd) (c' := .comp .snd .snd) (m' := 3) fun _ q => ⟨_, _, rfl, q ▸ rfl, le_rfl⟩
    exact (evIte (r := tabs raw) (inferInstance : Ev E _ (T x = none) _ _ _) (fun _ => (((inferInstance : Ev E _ (update K x (some y)) _ _ _).two
      ((inferInstance : Ev E _ (update T x (some d)) _ _ _).two C)).as fun _ ⟨_, _, e₁, g₁, _, _, e₂, g₂, g₃⟩ => by
        subst e₁ e₂ g₃; exact ⟨g₁, g₂, h.2.2⟩)) fun _ => W.as fun _ q => q ▸ h).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_mark {y d} (h : Ev E v t (tabs raw) c m) (h' : Ev E v x (sized b) c' m') (h'' : Ev E v y (either stream headAt) c'' m'')
    (h₃ : Ev E v d (maybe drawn) c₃ m₃) : Ev E v (mark x y d t) (tabs raw) (.comp mark_made.code (.pair (.pair (.pair c c') c'') c₃))
      (m + m' + 1 + m'' + 1 + m₃ + 1 + (6 * b + 100) + 1) :=
  (((h.two h').two h'').two h₃).comp fun _ ⟨_, _, e₃, ⟨_, _, e₂, ⟨_, _, e₁, g₀, g₁⟩, g₂⟩, g₃⟩ =>
    e₃ ▸ e₂ ▸ e₁ ▸ mark_made.spec E raw b t x y d _ _ _ _ g₀ g₁ g₂ g₃

/-- The memo after the statements of a group. -/
abbrev after (F : Facts) (g : Group) : Rep Memo := fun m => facts ⟨F.l ++ g.points, m⟩
theorem head_made : Made 200 fun g => ∀ E b (F : Facts) x y w u a, facts F w → sized b x u → headAt y a → Headish x →
    Ev E (pair (pair w u) a) F.m (after F (.head x y)) g (6 * b + 200) := by
  apply Exists.intro; refine ⟨fun E b F x y w u a h h₁ h₂ q => ?_, ?_⟩
  · have : Has _ F.view w := ⟨h.tabs⟩; have : Has _ x u := ⟨h₁⟩
    apply Ev.le
    · exact (ev_mark (y := .inr y) inferInstance inferInstance ((ev_snd h₂).tag 1 fun _ g => ⟨rfl, g⟩) evNone).as fun _ g =>
        tabs.facts (F := ⟨_, _⟩) g (view_head h.neat q y) (neat_head h.neat q y)
    · simp only [Nat.size_one]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem drawsFact_made : Made 6000 fun g => ∀ E δ f (F : Facts) x (h : Bool) d w u a, facts F w → sized 25600 x u → under h d a → Drawish x →
    Cost.Ex E δ (near true (2 ^ 15) f) (pair (pair (pair w u) (code h)) a) ((Group.draws x h d).points.foldlM Stored.keep F.m)
      (after F (.draws x h d)) g (2 ^ 35 + f) := by
  apply Exists.intro; refine ⟨fun E δ f F x o d w u a h h₁ h₂ q => ?_, ?_⟩
  · have : Has _ x u := ⟨h₁⟩; have : Has drawn d a := ⟨h₂.1⟩; have : Has (sized 2) o (code o) := ⟨rfl, Small.out o⟩
    have W (z : Val) : Ev E (pair (pair (pair w u) (code o)) a) () (fun _ z => z = w) (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
    have A := (W w).place 2 (y := F.m.raw) fun _ q => q ▸ h.2.2.1
    apply exLe
    · apply exAs ((fun u => { F.m with raw := update F.m.raw x (some u) }) <$> rawAt F.m x) (by
        simp only [Group.points, List.foldlM_cons, List.foldlM_nil, Stored.keep, Stored.cell, rawAt]; cases F.m.raw x <;> rfl)
      apply exMap (Ex.leaves (P := fun u => ∀ u' ∈ F.m.raw x, u' = u) (exOpt (r' := stream) (inferInstance : Ev E _ (F.m.raw x) _ _ _)
        (ex_cell inferInstance (by decide)) fun z => exPure (ev_snd z.ok)) (by
          cases F.m.raw x; exacts [fun _ _ => nofun, fun _ e => (Option.some.inj e).symm]))
      intro z
      have : Has stream z.a z.w := ⟨z.ok.1⟩
      have A := A.inRound (s := z.w)
      have T : Ev E _ F.view (tabs (update F.m.raw x (some z.a))) _ _ := ((((W w).inRound (s := z.w)).place 0 (y := ()) (r' := fun _ y => y = place 0 w)
        fun _ q => q ▸ rfl).two ((((W w).inRound.place 1 (y := ()) (r' := fun _ y => y = place 1 w) fun _ q => q ▸ rfl).two
        ((inferInstance : Ev E _ (update F.m.raw x (some z.a)) _ _ _).two (((W w).inRound.place 3 (y := ()) (r' := fun _ y => y = place 3 w)
        fun _ q => q ▸ rfl).two evEnd))))).as fun _ ⟨_, _, e₁, g₁, _, _, e₂, g₂, _, _, e₃, g₃, _, _, e₄, g₄, _⟩ => by
          subst e₁ e₂ e₃ e₄ g₁ g₂ g₄; exact ⟨h.1, h.2.1, g₃, h.2.2.2.1⟩
      exact (ev_mark (y := .inl _) (d := some d) T inferInstance ((ev_filled (s := z.a) inferInstance Ev.wantCode inferInstance h₂.2).tag 0
        fun _ g => ⟨rfl, g⟩) Ev.want).as fun _ g => tabs.facts (F := ⟨_, _⟩) g (view_draws h.neat q z.ok.2 _ d) (neat_draws h.neat q _ _ d)
    · simp only [Nat.size_zero]; omega
  · exact Sized.out.trans (by decide +kernel)

/-- The model draws, and the machine does not. -/
theorem ex_ghost {x : α} {r₀ : Rep α} {r : Rep γ} {X : Type} {l : PMF X} {g : X → γ} (h : Ev E v x r₀ c m) (e : ∀ a w, r₀ x w → r (g a) w) :
    Cost.Ex E δ J v (g <$> sample l) r c m := by
  obtain ⟨w, k, h1, h2, h3⟩ := h.out
  exact ⟨h1 ▸ .alike (.refl _) (alike_const' l fun _ _ => .refl _).symm (Sim.same l fun a _ => .ret ⟨e a w h2, h3⟩)⟩
abbrev blockCode (n : ℕ) (c c' c'' : Code) : Code := .ite (.ite (ap .get (.comp (placeCode 1) c) (.comp c' (.pair .id (.num 0)))) (.num 0) (.num 1))
  (.comp (upTo n (.comp c .fst) (.comp mark_made.code (.pair (.pair (.pair .snd (.comp c' (.pair (.comp .fst (.comp .fst .fst)) (.comp .snd .fst))))
    (.pair (.num 0) (ap .get (.comp .snd (.comp .fst .fst)) (.comp .snd .fst)))) (.num 0)))) (.pair .id c'')) c
/-- A dither or the wide masks: n + 1 points p that read the streams of the cell y. -/
theorem ex_block {J : Port _ UniformCell.Ans} {y : Cell} {e : Stated} {p : ℕ → Place} {get : y.Ans → Fin (n + 1) → Stream} (l : n < 8)
    (k : ∀ x j m, Stored.keep m (x, e, j) = (fun y => { m with drawn := y.2 }) <$> Circuits.streams y m.drawn) (h : Ev E v F facts c m)
    (h' : ∀ j ≤ n, Ev E (pair v (num j)) (p j) (sized b) c' m') (h'' : Cost.Ex E δ J v (sample y.law) (fun a => table stream (get a)) c'' m'')
    (new : F.m.drawn.dlookup y ≠ none → F.l.lookup (p 0) ≠ none) (all : F.l.lookup (p 0) ≠ none → ∀ j < n + 1, F.l.lookup (p j) ≠ none)
    (seen : ∀ a j, Facts.known ⟨[(p j, e, j)], { F.m with drawn := ⟨y, a⟩ :: F.m.drawn }⟩ (p j) = some (.inl (nth (get a) j)))
    (none' : ∀ j, told [(p j, e, j)] (p j) = some none)
    (neat : ∀ H, After y F.m H → Neat ⟨F.l ++ (List.range (n + 1)).map fun j => (p j, e, j), { F.m with drawn := H }⟩) :
    Cost.Ex E δ J v (((List.range (n + 1)).map fun j => (p j, e, j)).foldlM Stored.keep F.m)
      (fun m => facts ⟨F.l ++ (List.range (n + 1)).map fun j => (p j, e, j), m⟩) (blockCode (n + 1) c c' c'') (2 * m + 9 * m' + m'' + 50 * b + 2000) := by
  obtain ⟨_, _, -, g, -⟩ := h.out
  have N := g.neat
  have T := h.place 1 (y := told F.l) fun _ q => q.2.1
  have X : Ev E v (p 0) (sized b) (.comp c' (.pair .id (.num 0))) (m' + 3 + 1) := evAfter (h' 0 n.zero_le) rfl
  have : Cost.Source v (told F.l) := ⟨⟩
  rw [keep_block k, ← ite_self (c := told F.l (p 0) = none) (d := inferInstance) (Option.elim ..)]
  apply exLe
  · apply exIte inferInstance
    · intro q
      have q := not_not.1 (mt new (not_not.2 (told_none.1 q)))
      rw [q]
      apply exMap h''
      intro z
      refine Ev.upTo (m := 1 + (m' + 9 + 1) + 1 + 24 + 1 + 1 + 1 + (6 * b + 100) + 1) (fun i => tabs F.m.raw ((List.range i).foldl
        (fun t j => mark (p j) (.inl (nth (get z.a) j)) none t) F.view)) h.inRound (fun _ u => u.tabs) (fun i o s u => ?_) fun _ u =>
        tabs.facts (F := ⟨_, _⟩) u ((view_block (seen z.a) none' _).trans (by rw [view_drawn N (after_new q _).1])) (neat _ (after_new q _))
      have := Nat.size_le.2 (show i < 2 ^ 3 by omega)
      rw [List.range_succ, List.foldl_append]
      exact (ev_mark (y := .inl _) (m'' := 24) (ev_snd u) (evAfter (k := 9) (h' i (by omega)) rfl) ⟨pair (num 0) (z.w.get (num i).path), _, rfl,
        ⟨rfl, by simp only [nth, dif_pos o]; exact z.ok ⟨i, o⟩⟩, by simp only [Val.fst, Val.snd, Val.size, Nat.size_zero]; omega⟩ evNone).as fun _ => id
    · intro q
      have old {m} := view_old (l := F.l) (m := m) (P := (List.range (n + 1)).map fun j => (p j, e, j)) fun _ u => by
        obtain ⟨j, o, rfl⟩ := List.mem_map.1 u; exact all (mt told_none.2 q) j (List.mem_range.1 o)
      cases o : F.m.drawn.dlookup y with
      | none => exact ex_ghost h fun a _ u => tabs.facts (F := ⟨_, _⟩) u.tabs (old.trans (view_drawn N (after_new o a).1)) (neat _ (after_new o a))
      | some a => exact exPure (h.as fun _ u => tabs.facts (F := ⟨_, _⟩) u.tabs old (neat _ ⟨fun _ _ => rfl, by simp [o], fun _ => .inl⟩))
  · have := Nat.size_le.2 (show n + 1 < 2 ^ 4 by omega)
    have := Nat.mul_le_mul (show n + 1 ≤ 8 by omega) (show 1 + (m' + 9 + 1) + 1 + 24 + 1 + 1 + 1 + (6 * b + 100) + 1 + 2 * (n + 1).size + 17 ≤
      m' + 6 * b + 170 by omega)
    omega
theorem point_made (s : String) [Named s] : Made 1500 fun g => ∀ E (c : ℕ) (y : Bytes) (j : ℕ) u w x, hid c u → sized 24576 y w → sized 8 j x →
    Ev E (pair (pair u w) x) ((2, c, label s, y ++ encode [le 2 j]) : Place) (sized 25700) g (2 ^ 19) := by
  apply Exists.intro; refine ⟨fun E c y j u w x h h' h'' => ?_, ?_⟩
  · have : Has _ c u := ⟨h⟩; have : Has _ y w := ⟨h'⟩; have : Has _ j x := ⟨h''⟩
    exact Ev.le evCode (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ev_factAt (s : String) [Named s] {d j : ℕ} {y : Bytes} (h : Ev E v d hid c m) (h' : Ev E v y (sized 24576) c' m') (l : j < 8) :
    Ev E (pair v (num j)) ((2, d, label s, y ++ encode [le 2 j]) : Place) (sized 25700)
      (.comp (point_made s).code (.pair (.comp (.pair c c') .fst) .snd)) (1 + (m + m' + 1) + 1 + 1 + 1 + 2 ^ 19 + 1) :=
  ((h.two h').inRound.two (ev_snd (r := sized 8) (x := j) ⟨rfl, size_lt.2 (by omega)⟩)).comp fun _ ⟨_, _, e, ⟨_, _, e', g, g'⟩, g''⟩ =>
    e ▸ e' ▸ (point_made s).spec E d y j _ _ _ g g' g''
theorem ditherFact_made : Made 14000 fun g => ∀ (E : Library) [Dice E] [Flips E] δ (J : Port _ UniformCell.Ans) (F : Facts) c y r d w u₁ u₂ u₃ u₄,
    facts F w → hid c u₁ → sized 24576 y u₂ → thin r u₃ → pairs 70 d u₄ → Cost.Ex E δ J (pair (pair (pair (pair w u₁) u₂) u₃) u₄)
      ((Group.dither c y r d).points.foldlM Stored.keep F.m) (after F (.dither c y r d)) g (2 ^ 36) := by
  apply Exists.intro; refine ⟨fun E _ _ δ J F c y r d w u₁ u₂ u₃ u₄ h h₁ h₂ h₃ h₄ => ?_, ?_⟩
  · have : Has _ F w := ⟨h⟩; have : Has _ c u₁ := ⟨h₁⟩; have : Has _ y u₂ := ⟨h₂⟩; have : Has _ r u₃ := ⟨h₃⟩; have : Has _ d u₄ := ⟨h₄⟩
    have := (inferInstance : Ev E (pair (pair (pair (pair w u₁) u₂) u₃) u₄) F _ _ _).place 3 (y := BackTabs.mk) fun _ q => q.2.2.2.1
    exact exLe (ex_block (n := 7) (y := .dither (c, y) r d) (get := id) (p := ditherAt c y) (by decide) (fun _ _ _ => Functor.map_map _ _ (Circuits.streams ..)) inferInstance
      (fun j l => ev_factAt "dither" inferInstance inferInstance (by omega)) (Ex.mono inferInstance (fun _ _ g => g.1) le_rfl) (h.neat.dither c y r d)
      (h.neat.dithers c y) (fun _ _ => by simp [Facts.known]) (fun _ => by simp [told]) fun _ => neat_dither h.neat) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance : Named "draw" := ⟨by decide +kernel⟩
theorem wideFact_made : Made 14000 fun g => ∀ (E : Library) [Dice E] [Flips E] δ (J : Port _ UniformCell.Ans) (F : Facts) c d w u₁ u₂,
    facts F w → hid c u₁ → vals d u₂ → Cost.Ex E δ J (pair (pair w u₁) u₂)
      ((Group.wide c d).points.foldlM Stored.keep F.m) (after F (.wide c d)) g (2 ^ 36) := by
  apply Exists.intro; refine ⟨fun E _ _ δ J F c d w u₁ u₂ h h₁ h₂ => ?_, ?_⟩
  · have : Has _ F w := ⟨h⟩; have : Has _ c u₁ := ⟨h₁⟩
    have B := (inferInstance : Ev E (pair (pair w u₁) u₂) F _ _ _).place 3 (y := BackTabs.mk) fun _ q => q.2.2.2.1
    exact exLe (ex_block (n := 3) (y := .wide c d) (get := id) (p := wideAt c) (by decide) (fun _ _ _ => Functor.map_map _ _ (Circuits.streams ..)) inferInstance
      (fun j l => ev_factAt "draw" inferInstance ((ev_word (k := 6) (Fips204.Keccak.encodeString (text "wide")) (by rewrite [Fips204.Keccak.encodeString_form, Fips204.Keccak.leftEncode_form]; decide +kernel)).as fun _ => sized_le (by decide)) (by omega))
      (Ex.from (B.two (ev_snd h₂)) fun _ ⟨_, _, e, g, g'⟩ => e ▸ (Wide.wide_made.spec E δ _ _ J c d _ _ (by unfold backTabs at g; exact g) g').mono
        (fun _ _ g => g.1) le_rfl) (h.neat.wide c d) (h.neat.wides c) (fun _ _ => by simp [Facts.known]) (fun _ => by simp [told])
      fun _ => neat_wide h.neat) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem state_made : Made 60000 fun g => ∀ (E : Library) [Dice E] [Flips E] δ β f (F : Facts) (L : List Group) n n' u w, facts F u →
    listOf (group β) L w → L.countP Group.isHead ≤ n → L.countP (!·.isHead) ≤ n' → n + n' < 2 ^ 330 →
    Cost.Ex E δ (near true (2 ^ 15) f) (pair u w) ((L.flatMap Group.points).foldlM Stored.keep F.m)
      (fun m' => facts ⟨F.l ++ L.flatMap Group.points, m'⟩) g (n * (8 * big β) + n' * (2 ^ 37 + f) + 2 ^ 8) := by
  let step (F : Facts) (g : Group) : OnCells Facts := (⟨F.l ++ g.points, ·⟩) <$> g.points.foldlM Stored.keep F.m
  have fold (L : List Group) : ∀ F : Facts, (L.flatMap Group.points).foldlM Stored.keep F.m = (·.m) <$> L.foldlM step F := by
    induction L with
    | nil => exact fun _ => rfl
    | cons g L ih =>
      intro F
      rw [List.flatMap_cons, List.foldlM_append, List.foldlM_cons, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun m => ih ⟨_, m⟩)
  let at' (i : ℕ) : Code := .comp (placeCode i) .snd
  let old : Code := .comp .snd .fst
  let cs : Code := Cost.pick (.comp .fst .snd) [.comp drawsFact_made.code (.pair (.pair (.pair old (at' 1)) (at' 2)) (at' 3)),
    .comp ditherFact_made.code (.pair (.pair (.pair (.pair old (at' 1)) (at' 2)) (at' 3)) (at' 4)),
    .comp wideFact_made.code (.pair (.pair old (at' 1)) (at' 2)), .comp head_made.code (.pair (.pair old (at' 1)) (at' 2))] 0
  refine ⟨foldCode .snd .fst cs, fun E _ _ δ β f F L n n' u w h h' l l' q => ?_, Sized.out.trans (by decide +kernel)⟩
  let fee (g : Group) : ℕ := if g.isHead then 7 * big β else 2 ^ 36 + 2 ^ 10 + f
  have B : 2 ^ 28 ≤ big β := Nat.le_add_right ..
  have K := ex_folds (E := E) (δ := δ) (J := near true (2 ^ 15) f) (f := step) (c'' := cs) fee
    (fun o F' w => facts F' w ∧ F'.l ++ o.flatMap Group.points = F.l ++ L.flatMap Group.points) (ev_snd (v := u) h')
    (c' := .fst) (m' := 1) ⟨_, _, rfl, ⟨h, rfl⟩, le_rfl⟩ fun ⟨g, z, hz⟩ o _ ⟨F', y, hy, e⟩ => by
    have lift {c m} (H : Cost.Ex E δ (near true (2 ^ 15) f) (pair (pair (pair u w) y) z) (g.points.foldlM Stored.keep F'.m) (after F' g) c m)
        (l : m ≤ fee g) : Cost.Ex E δ _ _ (step F' g) (fun F' w => facts F' w ∧ F'.l ++ o.flatMap Group.points = F.l ++ L.flatMap Group.points) c (fee g) :=
      ⟨H.out.left _ fun _ _ _ r => ⟨⟨r.1, by rw [← e, List.append_assoc]; rfl⟩, r.2.trans l⟩⟩
    rcases g with ⟨x, b, d⟩ | ⟨c, x, r, d⟩ | ⟨c, d⟩ | ⟨x, b⟩
    · obtain ⟨_, _, rfl, g₁, g₂, g₃⟩ := hz
      exact lift (Ex.pick (k := 0) (m := 3) rfl rfl ((drawsFact_made.spec E δ f F' x b d y _ _ hy g₁ g₂ g₃).after (k := 27) rfl))
        (by simp only [fee, Nat.size_zero, Bool.false_eq_true, if_false]; omega)
    · obtain ⟨_, _, _, _, rfl, g₁, g₂, g₃, g₄⟩ := hz
      exact lift (Ex.pick (k := 1) (m := 3) rfl rfl ((ditherFact_made.spec E δ _ F' c x r d y _ _ _ _ hy g₁ g₂ g₃ g₄).after (k := 39) rfl))
        (by simp only [fee, Nat.size_one, Bool.false_eq_true, if_false]; omega)
    · obtain ⟨_, _, rfl, g₁, g₂⟩ := hz
      exact lift (Ex.pick (k := 2) (m := 3) rfl rfl ((wideFact_made.spec E δ _ F' c d y _ _ hy g₁ g₂).after (k := 17) rfl))
        (by simp only [fee, size_lit, Bool.false_eq_true, if_false]; norm_num; omega)
    · obtain ⟨_, _, rfl, g₁, g₂, g₃⟩ := hz
      exact lift (Ex.pick (k := 3) (m := 3) rfl rfl ((exPure (head_made.spec E _ F' x b y _ _ hy g₁ g₂ g₃)).after (k := 17) rfl))
        (by simp only [fee, size_lit, if_true]; norm_num; omega)
  have S : (L.map fee).sum = L.countP Group.isHead * (7 * big β) + L.countP (!·.isHead) * (2 ^ 36 + 2 ^ 10 + f) ∧
      L.length = L.countP Group.isHead + L.countP (!·.isHead) := by
    clear K h' l l'
    induction L with
    | nil => simp
    | cons g L ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, ih.1, ih.2]
      cases e : g.isHead <;> simp [fee, e, Nat.add_mul] <;> omega
  have z : L.length.size ≤ 330 := Nat.size_le.2 (by omega)
  rw [fold]
  refine ⟨K.out.left _ fun F' _ _ r => ⟨by rw [← r.1.2]; simpa using r.1.1, r.2.trans ?_⟩⟩
  have := Nat.mul_le_mul (show L.length ≤ n + n' by omega) (show L.length.size + 23 ≤ 353 by omega)
  have := Nat.mul_le_mul_right (7 * big β) l; have := Nat.mul_le_mul_right (2 ^ 36 + 2 ^ 10 + f) l'
  have := Nat.mul_le_mul_left n (show 7 * big β + 353 ≤ 8 * big β by omega)
  have := Nat.mul_le_mul_left n' (show 2 ^ 36 + 2 ^ 10 + f + 353 ≤ 2 ^ 37 + f by omega)
  rw [S.1]; simp only [Nat.mul_add, Nat.add_mul] at *; omega
end MoulinMajority.Adaptive.OnBytes.Code.Relay
