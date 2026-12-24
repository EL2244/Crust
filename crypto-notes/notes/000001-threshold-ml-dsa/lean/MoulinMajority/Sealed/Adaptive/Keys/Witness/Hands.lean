import MoulinMajority.Sealed.Adaptive.Keys.Witness.HandsKeys
import MoulinMajority.Sealed.Adaptive.Keys.Witness.HandsCourse
import MoulinMajority.Sealed.Adaptive.Keys.Witness.Won
/-! # A key generation and a resharing across falls -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sealed.Seen (needsAt tagsAt)
open MoulinMajority.Sealed.Keys.Seen (inner)
open Shared.Games Moulin.Proof
variable {G : Setup} {o : Tables G} {W : Gear G} {dec : Bytes → Inner G} {K K' : Party G × Party G → Dig} {h x : Party G → Dig} {i j : Party G} {N m n : ℕ} {F : Party G → Option ℕ}
  {z : Both W} {key : MoulinMajority.KeyInfo} {c c' : ℕ → Vals} {g : Oracles} {T : MoulinMajority.Table (Old G)} {P : ℕ → Party G → MoulinMajority.Sessions.Memory (Old G) → Prop}
  {b : ℕ → Party G → MoulinMajority.Message (Old G)} {E : ℕ → Party G → Finset (Party G)}

/-- A session under a new identifier starts with no step. -/
theorem Tidy.anew {M M' : Task G → Dig → Prop} {rid rid'} (t : Tidy M rid n z) (sub : ∀ t r, M t r → M' t r ∧ r ≠ rid') : Tidy M' rid' 0 z :=
  ⟨t.taken, t.armed, fun _ _ u => (sub _ _ (t.marks _ _ u)).1, fun i r => ⟨(t.line i r).1, fun _ u e => let ⟨_, v⟩ := ran_of_age u; ((sub _ _ (t.marks _ _ v)).2 e).elim⟩, t.mute,
    t.stored, t.kept⟩
theorem all_up : MoulinMajority.Sealed.Keys.everyone (handed₀ G key) = everyone (handed₀ G key).up := (up_everyone _).symm
theorem tag_handed (u : n ≤ 5) : MoulinMajority.Sealed.Keys.tagging (handed₀ G key) n = everyone (handed₀ G key).up := (if_neg (by omega)).trans all_up
variable (o W K h x key) in
abbrev newRid : Dig := ridOf o (handed₀ G key) (laterStores o W K h x)
variable (G key c) in
abbrev oldShare (j : Party G) : Vals := if j ∈ G.members 0 then curve (handed₀ G key).f c (G.point j) else 0
variable (o W K h x key) in
abbrev newKey : MoulinMajority.KeyInfo := { key with runNo := MoulinMajority.Sealed.Keys.code (newRid o W K h x key), committee := 1 }
variable (o W K h x N key c c') in
def recordsLater (m : ℕ) (i : Party G) : List (Record G) := recordsAt o W K h x N key c (N + 4) i ++ if m = 7 ∧ i ∈ G.members 1 then
  recorded (newNames o W K h x key (oldShare G key c) i) (some (newKey o W K h x key, curve (G.f 1) c' (G.point i))) else []
variable (o W dec K h x N key c c' P b E K') in
/-- The state before turn m of the resharing. -/
structure Later (m : ℕ) (z : Both W) (y : Dig × Words G) : Prop where
  tidy : Tidy (fun t r => t = born G ∧ r = 0 ∨ t = handed G key.up ∧ r = newRid o W K h x key) (newRid o W K h x key) (m - 1) z
  zero : m = 0 → Holds 1 (laterStores o W K h x) (recordsLater o W K h x N key c c' 0) z ∧ ∀ i, (z.held i).2.procs 1 = none
  one : m = 1 → y.2 = firstWords o W (handed₀ G key) (laterStores o W K h x) ∧ ∀ i ∈ everyone (handed G key.up),
    (z.held i).2.procs 1 = some (firstSeat o W i (laterStores o W K h x i) (handed₀ G key) (oldShare G key c i) (brought o W K h x key i)).up
  holds : 1 ≤ m → Holds 1 (lastStores o W K h x key) (recordsLater o W K h x N key c c' m) z
  now : 2 ≤ m → m ≤ 6 → Now o 1 K' dec (newRid o W K h x key) (handed₀ G key) (m - 1) (P (m - 1)) (oldShare G key c) (newNames o W K h x key (oldShare G key c)) (b (m - 1)) (E (m - 1)) z y
variable (key) in
/-- What the fall of machine i before turn m of the resharing shows. -/
def Within (m : ℕ) (i : Party G) (s : Store G × Desk G) : Prop := 1 ≤ m → (i ∈ G.members 1 → s.2.records = []) ∧
  (i ∈ G.members 1 ∨ i ∈ G.members 0 ∧ m ≤ 5 → ∃ a ∈ s.2.procs 1, a.proc.t = handed G key.up ∧ a.proc.live ∧ a.proc.depth + 1 = m)
theorem Later.within {y} (s : Later o W dec K K' h x N key c c' P b E m z y) (hm : m < 7) (i) : Within key m i (z.held i) := fun pos => by
  refine ⟨fun u => (s.holds pos i).2.1.trans (by rw [recordsLater, recordsAt, if_neg fun v => old_new v.2 u, if_neg fun v => by omega]; rfl), fun u => ?_⟩
  have mi : i ∈ everyone (handed G key.up) := mem_union.2 (u.symm.imp_left (·.1))
  obtain rfl | two := pos.eq_or_lt
  · exact ⟨_, (s.one rfl).2 i mi, rfl, rfl, rfl⟩
  · obtain ⟨a, e, sd, -⟩ := (s.now two (by omega)).seat i mi fun v => u.elim v.2.1 fun w => by have := v.2.2; omega
    exact ⟨_, e, congrArg MoulinMajority.Task.up sd.task, sd.live, by rw [show a.up.proc.depth = _ from up_depth _, sd.depth]; omega⟩
theorem Later.fell {y F' z'} (s : Later o W dec K K' h x N key c c' P b E m z y) (w : Fell F' z z') : Later o W dec K K' h x N key c c' P b E m z' y :=
  ⟨s.tidy.fell w, fun e => ⟨fun i => w.held i ▸ (s.zero e).1 i, fun i => w.held i ▸ (s.zero e).2 i⟩, fun e => ⟨(s.one e).1, fun i m => w.held i ▸ (s.one e).2 i m⟩,
    fun e i => w.held i ▸ s.holds e i, fun e e' => (s.now e e').fell w⟩
variable (o W K h x key c c' g T P b E K') in
/-- The premises of the resharing. -/
structure Set' : Prop where
  (ok : (handed₀ G key).Ok) (home : key.committee = 0) (table : ∀ y, o (.inl (.inl y)) = g y) (wide : ∀ y, wideOf (o (.inr (.wide y))) = 0)
  streams : ∀ a b, T a b = fun u => (o (.inl (.inr (.streams (o (.inl (.inr (.keyed (K' (pairOf a b)) (.run (newRid o W K h x key) (pairOf a b)))))) a b))) : PairStreams) u.up
  keys : ∀ i ∈ everyone (handed G key.up), ∀ j, keyAt o W i (lastStores o W K h x key i) j (upRing (newNames o W K h x key (oldShare G key c) i) j) = K' (pairOf i j)
  course : MoulinMajority.Sealed.Keys.Seen.Course (handed₀ G key) (newRid o W K h x key) g T 5 (fun _ => false) (oldShare G key c) P b E fun _ _ => none
  last : ∀ th, ∀ i ∈ G.members 1, ∀ m, P 5 i m → ∃ m', (∀ th', eval (needsAt (inner (oldTable o K')) i (MoulinMajority.Sealed.Keys.Seen.bare _ i) (newRid o W K h x key) th th')
    (MoulinMajority.Sealed.Keys.replied i (handed₀ G key) m (oldShare G key c i) (newRid o W K h x key) 0 (MoulinMajority.Sealed.Keys.joint (handed₀ G key) (everyone (handed G key.up)) false (b 5))
      (MoulinMajority.Sealed.handedTo (handed₀ G key) false (b 5) i) fun j => tagsAt (inner (oldTable o K')) 0 th (E 5) (b 5) j i) =
    ((.sent {}, tagsAt (inner (oldTable o K')) 0 th' (fun _ => G.members 1) (fun _ => {}) i), m', some (newKey o W K h x key, curve (G.f 1) c' (G.point i)))) ∧ m'.batch.isSome
theorem Later.turn (hW : Undoes W dec) (S : Set' o W K K' h x key c c' g T P b E) {y} (s : Later o W dec K K' h x N key c c' P b E m z y) (hm : m < 7) :
    ∃ y' z', runs o (handTurn W dec key.up m y) z = (y', z') ∧ Calmly z z' ∧ Later o W dec K K' h x N key c c' P b E (m + 1) z' y' := by
  have same (d d') (e : d ≠ 7) (e' : d' ≠ 7) : recordsLater o W K h x N key c c' d = recordsLater o W K h x N key c c' d' := funext fun _ => by simp [recordsLater, e, e']
  have nb (S' k Z) : handed₀ G key ≠ .batch S' k Z := nofun
  have co := S.course
  unfold handTurn
  dsimp only
  split_ifs with h0 h1 h5
  · subst h0
    obtain ⟨z', r, t, cm, hs, st⟩ := start_runs (o := o) (t := handed₀ G key) (v := oldShare G key c) (κ := brought o W K h x key) s.tidy (s.zero rfl).1 S.ok (s.zero rfl).2 fun i _ => by
      unfold Desk.holds brought oldShare
      by_cases u : i ∈ G.members 0
      · rw [if_pos (by exact u), show keyIn (handed₀ G key).up = some key.up from rfl, Option.elim_some, ((s.zero rfl).1 i).2.1, recordsLater, recordsAt, if_pos ⟨rfl, u⟩,
          show (handed₀ G key).f = G.f 0 from congrArg G.f S.home]
        simp [recorded, upRecord, u]
      · rw [if_neg (by exact u)]; simp only [if_neg u]; rfl
    exact ⟨_, z', by rw [runs_map]; exact congrArg (fun y : Words G × Both W => (((0 : Dig), y.1), y.2)) r, cm, t, nofun, fun _ => ⟨rfl, st⟩, fun _ => same 0 1 nofun nofun ▸ hs, nofun⟩
  · subst h1
    have : Nonempty (MoulinMajority.Outgoing (Old G) (MoulinMajority.PartyState (Old G))) := ⟨{}⟩
    have : Nonempty (MoulinMajority.Broadcast (Old G) → (Party G → Vals) → MoulinMajority.PreCommit (Old G) (MoulinMajority.PrepResult (Old G))) := ⟨fun _ _ => .fail⟩
    choose! K₀ q k e e' p₁ b₁ using co.first
    obtain ⟨y', z', r, t, cm, hs, now⟩ := greet_runs (K := K') (dec := dec) (t := handed₀ G key) (K' := fun _ => K') (T := fun _ => T) s.tidy (s.holds le_rfl) (.inr ⟨rfl, rfl⟩) rfl nb
      (s.one rfl).2 (newCts o W K h x key) S.keys (fun i _ j => ⟨(S.streams i j).symm, by rw [S.streams, swap j]; rfl⟩) fun i m => ⟨e i (all_up ▸ m), e' i (all_up ▸ m)⟩
    refine ⟨y', z', (s.one rfl).1 ▸ r, cm, t, nofun, nofun, fun _ => same 1 2 nofun nofun ▸ hs,
      fun _ _ => now.mono (fun i m _ v => v ▸ p₁ i (all_up ▸ m)) (funext fun i => ?_) (funext fun i => (co.quiet i).symm)⟩
    split_ifs with m; exacts [(b₁ i (all_up ▸ m)).symm, (co.out 1 i (all_up ▸ m)).1.symm]
  · obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
    obtain ⟨y', z', r, t, cm, hs, now⟩ := round_runs (P' := P (d + 1)) (u := fun _ => none) hW nb (.inr ⟨rfl, rfl⟩) (tag_handed (by omega)) (tag_handed (by omega))
      (fun _ v => by have := v.2.2; omega) s.tidy (s.holds (by omega)) S.keys (s.now (by omega) (by omega)) false (fun _ _ _ _ _ => S.wide)
      (fun i m v p => ⟨co.waits _ _ _ p, co.step _ (funext S.table) d (by omega) (by omega) _ i (all_up ▸ m) v p⟩) fun j m => co.out _ j (all_up ▸ m)
    exact ⟨y', z', r, cm, t, nofun, fun e => by omega, fun _ => Eq.mp (congrArg (Holds 1 _ · _) (funext fun i => by
      rw [same (d + 1) (d + 1 + 1) (by omega) (by omega)]; simp [recorded])) hs, fun _ _ => now⟩
  · obtain rfl : m = 6 := by omega
    have now := s.now (by omega) le_rfl
    have hs := s.holds (by omega)
    obtain ⟨w₀, e₀, car⟩ := now.carry
    obtain ⟨th, ws⟩ := y
    obtain rfl : ws = _ := e₀
    obtain ⟨sum, list, hl, hsum, r₁⟩ := runs_reply car (handed₀ G key) false (fun _ v => v) z
    have : Nonempty (MoulinMajority.Sessions.Memory (Old G)) := ⟨{}⟩
    have : Nonempty (MoulinMajority.Sealed.Keys.Seat (Old G)) := ⟨⟨{ t := handed₀ G key, source := (0, 0), nonce := 0 }, fun _ => none, 0, 0⟩⟩
    choose! a ha sd pm sh ag rg using fun i (u : i ∈ G.members 1) => now.seat i (mem_union_right _ u) fun v => v.2.1 u
    choose! q e hb using fun i u => S.last th i u _ (pm i u)
    obtain ⟨w, z', a', r₂, went, -, fin⟩ := answers_run (t := handed₀ G key) (n := 5) (q := 1) (S := G.members 1) (K' := fun _ => K') (b := fun _ => {}) (m := q) (a := a)
      (u := fun i => some (newKey o W K h x key, curve (G.f 1) c' (G.point i))) hW s.tidy.taken s.tidy.armed nb
      (fun i u => ⟨ha i u, sd i u, co.waits _ _ _ (pm i u), by rw [(hs i).1, rg i u]; exact S.keys i (mem_union_right _ u), fun _ => S.wide⟩) hl
      (fun i u => tag_handed (n := 5) le_rfl ▸ hsum i (mem_union_right _ u)) (by rw [tag_handed le_rfl]) fun i u => ⟨by rw [sh i u]; exact e i u _, hb i u, MoulinMajority.Sealed.Keys.Seen.slim_blank⟩
    refine ⟨(_, fun i => (w i).up), z', (runs_then o r₁).trans ((runs_then o r₂).trans rfl), went.calmly, s.tidy.went went (Nat.le_succ _) (fun i u _ e => ?_)
      fun i u => ⟨s.tidy.armed i, _, rfl, ?_⟩, nofun, nofun, fun _ i => ?_, fun _ v => by omega⟩
    · simp only [MoulinMajority.Sealed.Keys.Said.up, (fin i u).2.1, ag i u] at e; cases e; exact ⟨.inr ⟨rfl, rfl⟩, rfl, Nat.lt_succ_self _⟩
    · simp only [MoulinMajority.Sealed.Keys.Said.up, (fin i u).2.2.1]; rfl
    · rw [went.held]; split_ifs with u
      · exact ⟨(hs i).1, by dsimp only; rw [(hs i).2.1, rg i u]; simp [recordsLater, u], fun q v => (update_of_ne v.ne' ..).trans ((hs i).2.2 q v)⟩
      · exact ⟨(hs i).1, (hs i).2.1.trans (by simp [recordsLater, u]), (hs i).2.2⟩
theorem hand_run (hW : Undoes W dec) (S : Set' o W K K' h x key c c' g T P b E) {y₀ z₀} (r₀ : runs o (turns W dec N F (N + 5)) ⟨fun _ => none, opening W K h x⟩ = (y₀, z₀))
    (s₀ : Later o W dec K K' h x N key c c' P b E 0 z₀ y₀) (f₀ : ∀ i, z₀.w.log.Corrupt i ↔ ∃ k ∈ F i, k < N + 5) : ∀ m ≤ 7,
    ∃ y z, runs o (handTurns W dec N key.up F m) ⟨fun _ => none, opening W K h x⟩ = (y, z) ∧ Later o W dec K K' h x N key c c' P b E m z y ∧
      ∀ i, (z.w.log.Corrupt i ↔ ∃ k ∈ F i, k < N + 5 + m) ∧ ∀ k < m, F i = some (N + 5 + k) → Within key k i (z.w.state i)
  | 0, _ => ⟨_, _, r₀, s₀, fun i => ⟨f₀ i, nofun⟩⟩
  | m + 1, hm => by
    obtain ⟨y, z, r, s, f⟩ := hand_run hW S r₀ s₀ f₀ m (by omega)
    have up (i) (e : F i = some (N + 5 + m)) : ¬ z.w.log.Corrupt i := fun v => by obtain ⟨k, a, b⟩ := (f i).1.1 v; cases e.symm.trans a; omega
    obtain ⟨z₁, r₁, w⟩ := runs_falls (o := o) (F · = some (N + 5 + m)) id injective_id z s.tidy.taken up (const _ ()) ()
    obtain ⟨y', z₂, r₂, cm, s'⟩ := (s.fell w).turn hW S (by omega)
    refine ⟨y', z₂, (runs_then o r).trans ((runs_then o r₁).trans r₂), s', fun i => ⟨?_, fun k lt e => ?_⟩⟩
    · rw [(cm.2 i).1, w.corrupt, (f i).1]
      exact ⟨fun v => v.elim (fun ⟨k, a, b⟩ => ⟨k, a, by omega⟩) fun v => ⟨_, v.1, by omega⟩,
        fun ⟨k, a, b⟩ => (Nat.lt_succ_iff_lt_or_eq.1 b).elim (fun b => .inl ⟨k, a, b⟩) fun b => .inr ⟨(show k = N + 5 + m from b) ▸ a, i, rfl⟩⟩
    · obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 lt
      · rw [(cm.2 i).2 ((w.corrupt i).2 (.inl ((f i).1.2 ⟨_, e, by omega⟩))), w.state]; exact (f i).2 k lt e
      · rw [(cm.2 i).2 ((w.corrupt i).2 (.inr ⟨e, i, rfl⟩)), w.state, s.tidy.taken.stands (up i e)]; exact s.within (by omega) i
/-! ## The premises -/
theorem halves_card (ρ) (u : ρ < 2) : 64 ≤ #(halves.members ρ) := by
  rw [← card_fin 64]
  refine card_le_card_of_injOn (fun k : Fin 64 => (⟨64 * ρ + k, show _ < 128 by omega⟩ : Party halves)) (fun k _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)) fun a _ b _ e => ?_
  · show (64 * ρ + k) / 64 = ρ; omega
  · have := congrArg Fin.val e; exact Fin.ext (by dsimp only at this; omega)
theorem halves_fit : halves.Fit := by
  refine ⟨fun j => ⟨Nat.succ_pos _, show j.val % 64 + 1 ≤ 128 by omega⟩, fun ρ => ⟨fun a ma b mb u => ?_, by rw [Adaptive.Witness.corrupt_at]; simp, ?_⟩⟩
  · have x : a.val / 64 = ρ := (mem_filter.1 (mem_coe.1 ma)).2
    have y : b.val / 64 = ρ := (mem_filter.1 (mem_coe.1 mb)).2
    have : a.val < b.val := u
    show a.val % 64 + 1 < b.val % 64 + 1
    omega
  · by_cases u : ρ < 2
    · exact .inr ⟨show 3 ≤ 64 by norm_num, halves_card ρ u, rfl⟩
    · refine .inl (eq_empty_of_forall_notMem fun j m => u ?_)
      have : j.val / 64 = ρ := (mem_filter.1 m).2
      have : j.val < 128 := j.2
      omega
/-- A chosen table with the identifier 1 for each resharing. -/
def chosenTwice (g : (z : Moulin.Proof.Box.Ora) → z.Ans) (T : Table G) : Tables G
  | .inl (.inr (.hash (.rid (.reshare ..) _))) => (1 : Dig)
  | z => chosen g T z
theorem handsMet : HandsMet := by
  refine ⟨⟨⟨halves_fit, card_pos.1 ((halves_card 0 (by decide)).trans_lt' (by decide)), by decide⟩, card_pos.1 ((halves_card 1 (by decide)).trans_lt' (by decide)), by decide⟩, rfl, rfl,
    fun G g T => ⟨chosenTwice g T, ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ => MoulinMajority.Sealed.Keys.wideOf_zero⟩, fun _ _ _ _ e => absurd (congrFun e 0) (by decide : (1 : Fin 256) ≠ 0)⟩, ?_⟩
  obtain ⟨W, dec, k, u⟩ := some_gear halves (by decide) MoulinMajority.Sealed.Keys.Seen.Stand.stand
  exact ⟨W, dec, ⟨⟨halves_fit, by decide, by decide, by decide⟩, ⟨halves_fit, le_rfl, le_rfl, le_rfl, by norm_num [moves]⟩, le_trans (b := 2 ^ 200) (by norm_num [own, halves]) (Nat.pow_le_pow_right two_pos (by decide)),
    fun _ _ => k ▸ MoulinMajority.Sealed.Keys.Seen.Stand.toBytes_length _⟩, u, fun _ _ _ _ => ⟨fun _ _ => stand_decaps k .., fun _ _ => stand_decaps k ..⟩⟩

/-! ## The end of the run -/
theorem stands_in (fit : G.Fit) {ρ} (ne : (G.members ρ).Nonempty) {S C : Finset (Party G)} (many : G.threshold ρ ≤ #S) (sub : S ⊆ G.members ρ) (few : G.Bears C) : ∃ j ∈ S, j ∉ C := by
  have := ((fit.2 ρ).2.2.resolve_left ne.ne_empty).1
  by_contra! u
  have := (card_le_card fun j m => mem_inter.2 ⟨sub m, u j m⟩).trans (few ρ)
  unfold Setup.f at this; omega
attribute [local irreducible] handTurns turns in
theorem handsAcrossFalls : HandsAcrossFalls := fun G ⟨hG, ne, cap⟩ g s B hs hb => by
  have ok := tie_ok (C := ∅).1 hG.1
  obtain ⟨T, N, key, c, P, b, E, u, ⟨pads, δ, near⟩, -, few, co, home, img, zero, hu⟩ := MoulinMajority.Sealed.Keys.Seen.key_course (G := Old G) ok rfl hG.2.1 g hs hb (downTable ∅ B)
  refine ⟨upTable T, N, key.up, c, ⟨pads, near⟩, fun W dec hW => ⟨fun _ => paced_moving few, fun o K h x F ch apart un un' bears => ?_⟩⟩
  obtain ⟨K₁, hK₁⟩ := true_keys (K := K) un
  obtain ⟨y₀, z₀, r₀, st, f₀⟩ := turns_run (F := F) hG hW ch.weak co hu hK₁ (N + 5) le_rfl
  obtain ⟨K', hK⟩ := new_keys (K := K) (v := oldShare G key c) home un un'
  have p₀ := (hG.1.2 0).2.2.resolve_left hG.2.1.ne_empty
  have p₁ := (hG.1.2 1).2.2.resolve_left ne.ne_empty
  have tok : (handed₀ G key).Ok := by
    show G.members 0 ⊆ G.members key.committee ∧ _ ∧ G.threshold key.committee ≤ _ ∧ 1 ≠ key.committee ∧ G.params 1 = G.params key.committee ∧ _
    rw [home]; exact ⟨subset_rfl, hG.2.1, p₀.2.1, one_ne_zero, p₁.2.2.trans p₀.2.2.symm, ne⟩
  obtain ⟨c', P', b', E', c0, co', last⟩ := MoulinMajority.Sealed.Keys.Seen.hand_course ok rfl tok g (fun a b u => (o (.inl (.inr (.streams (o (.inl (.inr (.keyed (K' (pairOf a b))
    (.run (newRid o W K h x key) (pairOf a b)))))) a b))) : PairStreams) u.up) (newRid o W K h x key) (c := c) (by rw [zero, MoulinMajority.keyAndGram, cut_cut, min_self, min_self])
  obtain ⟨y, z, r, l, f⟩ := hand_run (F := F) (c' := c') hW ⟨tok, home, ch.1, ch.2.2.2, fun _ _ => rfl, hK, co', fun th i m => all_up (G := G) ▸ last _ th i m⟩ r₀
    ⟨st.tidy.anew fun _ _ v => ⟨.inl v, v.2 ▸ (apart _ _ _ _).symm⟩, fun _ => ⟨fun i => ⟨(st.holds (by omega) i).1, (st.holds (by omega) i).2.1.trans (by simp [recordsLater]),
      fun q v => (st.holds (by omega) i).2.2 q (by omega)⟩, fun i => (st.holds (by omega) i).2.2 1 one_pos⟩, nofun, nofun, nofun⟩ (fun i => (f₀ i).1) 7 le_rfl
  have t := l.tidy
  have hs' := l.holds (by omega)
  have fw : G.Bears (fallen z.w.log) := fun ρ => (card_le_card (inter_subset_inter_left fun j m => by
    obtain ⟨k, a, -⟩ := (f j).1.1 (mem_fallen.1 m); simp [Option.mem_def.1 a])).trans (bears ρ)
  have old (i) (m : i ∈ G.members 0) : ∃ κ, (z.held i).2.records = [(key.up, curve (G.f 0) c (G.point i), κ)] :=
    ⟨_, (hs' i).2.1.trans (by rw [recordsLater, recordsAt, if_pos ⟨rfl, m⟩, if_neg fun v => old_new m v.2]; rfl)⟩
  have new (i) (m : i ∈ G.members 1) : (z.held i).2.records = [((newKey o W K h x key).up, curve (G.f 1) c' (G.point i),
      upRing fun j => if j ∈ G.members 1 then newNames o W K h x key (oldShare G key c) i j else none)] :=
    (hs' i).2.1.trans (by rw [recordsLater, recordsAt, if_neg fun v => old_new v.2 m, if_pos ⟨rfl, m⟩]; rfl)
  obtain ⟨j₀, m₀, s₀⟩ := stands_in hG.1 hG.2.1 p₀.2.1 subset_rfl fw
  obtain ⟨j₁, m₁, s₁⟩ := stands_in hG.1 ne p₁.2.1 subset_rfl fw
  have saved {j k} (up : j ∉ fallen z.w.log) {v κ} (e : (z.held j).2.records = [(k, v, κ)]) : Stored z.w.log k :=
    let ⟨_, _, _, _, a, e⟩ := t.stored j (mem_fallen.not.1 up) _ (e ▸ List.mem_singleton_self _); ⟨j, _, _, _, _, a, e⟩
  have one (Q : Dig → Prop) (a) (v : ∀ y, Q y → y = a) {k} (pos : 0 < k) : {y | Q y}.ncard ≤ k := (Set.ncard_le_ncard (t := {a}) v).trans (by rw [Set.ncard_singleton]; exact pos)
  have same : ((newKey o W K h x key).up.keyNo, (newKey o W K h x key).up.rho, (newKey o W K h x key).up.t) = (key.up.keyNo, key.up.rho, key.up.t) := by
    simp only [MoulinMajority.KeyInfo.up]
  refine ⟨(newKey o W K h x key).up, c', z.w, mem_of_ran o (congrArg (fun r : (Dig × Words G) × Both W => ((), r.2.w)) r ▸ ran_map ..),
    ⟨⟨fw, fun _ r v => ⟨j₀, ?_, mem_fallen.not.1 s₀, (t.line j₀ r).1⟩⟩, ⟨one _ 0 (fun _ ⟨_, v⟩ => (t.marks _ _ v).elim (·.2) (nomatch ·.1)) hG.2.2,
      one _ _ (fun _ ⟨_, _, _, v⟩ => (t.marks _ _ v).elim (nomatch ·.1) (·.2)) cap⟩, (old j₀ m₀).elim fun _ e => saved s₀ e, saved s₁ (new j₁ m₁),
      fun msg ⟨k, S, ts, ⟨i, _, _, _, _, a, e⟩, _, sub, many, did⟩ => ?_⟩, ⟨home, rfl, same, ⟨hs, (ch.1 _).symm ▸ img⟩, zero, c0⟩, fun i m => ?_, fun i m => ?_,
    fun i => ⟨(f i).1, fun n a lo hi => ?_⟩⟩
  · rcases t.marks _ _ v with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact mem_union_left _ m₀
  · obtain ⟨r, m, rfl⟩ := t.kept _ _ _ _ _ a k e
    have : (G.members r.1.committee).Nonempty := by
      rw [(hs' i).2.1, recordsLater, recordsAt, List.mem_append] at m
      rcases m with m | m <;> split_ifs at m
      · rw [show r.1.committee = 0 from (congrArg (·.1.committee) (List.mem_singleton.1 m)).trans home]; exact hG.2.1
      · exact nomatch m
      · rw [show r.1.committee = 1 from congrArg (·.1.committee) (List.mem_singleton.1 m)]; exact ne
      · exact nomatch m
    obtain ⟨j, mj, sj⟩ := stands_in hG.1 this many sub fw
    obtain ⟨_, _, _, _, _, v⟩ := did j mj (mem_fallen.not.1 sj)
    exact t.mute _ _ _ _ _ v
  · obtain ⟨mi, si⟩ := mem_sdiff.1 m
    exact t.taken.stands (mem_fallen.not.1 si) ▸ old i mi
  · obtain ⟨mi, si⟩ := mem_sdiff.1 m
    have e := t.taken.stands (mem_fallen.not.1 si)
    refine ⟨_, e ▸ new i mi, fun j mj => ?_⟩
    obtain ⟨ji, mj⟩ := mem_erase.1 mj
    obtain ⟨mj, sj⟩ := mem_sdiff.1 mj
    have mi' : i ∈ everyone (handed G key.up) := mem_union_right _ mi
    have mate : j ∈ mates i (handed G key.up) := mates_handed.2 ((if_pos mi).mpr ⟨ji, mem_union_right _ mj⟩)
    refine ⟨newName o W h x key i j, _, ?_, by unfold newName; split_ifs <;> rfl, by rw [pairKey_eq, e, (hs' i).1], ?_⟩
    · exact (congrArg (Option.map upHandle) (if_pos mj)).trans ((newNames_up mi').trans (if_pos mate))
    · rw [pairKey_eq, t.taken.stands (mem_fallen.not.1 sj), (hs' j).1, key_both un' mi' mate]
  · obtain ⟨k, rfl⟩ : ∃ k, n = N + 5 + k := ⟨n - (N + 5), by omega⟩
    obtain ⟨a₁, a₂⟩ := (f i).2 k (by omega) a (by omega)
    refine ⟨a₁, fun v => ?_⟩
    obtain ⟨q, b₁, b₂, b₃, b₄⟩ := a₂ (v.imp_right fun v => ⟨v.1, by omega⟩)
    exact ⟨q, b₁, b₂, b₃, by omega⟩
end MoulinMajority.Adaptive.Sealed.Keys.Witness
