import MoulinMajority.Sealed.Adaptive.Keys.Witness.Turns
import MoulinMajority.Adaptive.Witness.Thief
import MoulinMajority.Proof.AlgFit
/-! # A key generation across falls, and the bound on falls -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Given
open Moulin.Proof.Box (Ora Finds)
open Shared.Games Moulin.Proof
variable {G : Setup} {α : Type} {o : Tables G} {W : Gear G} {dec : Bytes → Inner G} {K : Party G × Party G → Dig} {h x : Party G → Dig} {i j : Party G} {n N : ℕ}
  {z : Both W} {F : Party G → Option ℕ}

/-! ## The moves of the network -/
section
variable {c : Threshold.Move (layered W) → Bool} {a b : ℕ}
theorem calls_sum {Q : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ} {f : Fin n → Prog Q R α} {k : Fin n → ℕ} (u : ∀ i, Law.Calls c (f i) (k i)) : Law.Calls c (each n f) (∑ i, k i) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [each_succ, Fin.sum_univ_succ]; exact calls_add (u 0) fun _ => calls_add (m := 0) (ih fun i => u i.succ) fun _ => trivial
theorem calls_look (q : ∀ y, c (.oracle y) = false) (y) : Law.Calls c (look W y) 0 := ⟨by rw [q]; rfl, fun _ => trivial⟩
theorem calls_none {f : Party G → Net W α} (u : ∀ i, Law.Calls c (f i) 0) : Law.Calls c (each G.n f) 0 := calls_each u
theorem calls_toEach {s : Finset (Party G)} {y : Party G → Order G} {k : Party G → ℕ} (u : ∀ i, (c (.step i 0 (.inr (y i)))).toNat ≤ k i) :
    Law.Calls c (toEach W s y) (∑ i, k i) := calls_sum fun i => calls_ite ⟨u i, fun _ => trivial⟩ trivial
theorem calls_gives (g : ∀ i p y, (c (.step i 0 (.inr (.give p y)))).toNat ≤ a) (s p) (y : Party G → Given G) : Law.Calls c (toEach W s fun i => .give p (y i)) (a * G.n) := by
  simpa [mul_comm] using calls_toEach (s := s) fun i => g i p (y i)
theorem calls_reply (q : ∀ y, c (.oracle y) = false) (t s sp y change) : Law.Calls c (replyOn W dec t s sp y change) 0 := by
  refine calls_add (m := 0) (calls_none fun i => ?_) fun _ => calls_add (m := 0) (calls_none fun _ => calls_look q _) fun _ => calls_add (m := 0) (calls_look q _) fun _ => trivial
  unfold openBy; split
  exacts [trivial, Law.calls_map.2 (calls_look q _), trivial]
theorem calls_turns (q : ∀ y, c (.oracle y) = false) (g : ∀ i p y, (c (.step i 0 (.inr (.give p y)))).toNat ≤ a) (f : ∀ i, (c (.corrupt i)).toNat ≤ a)
    (s : Law.Calls c (starting W) b) : ∀ n, Law.Calls c (turns W dec N F (n + 1)) (b + a * G.n * (2 * n + 1)) := by
  have falls (n) : Law.Calls c (each G.n fun i => if F i = some n then discard (fall W i) else pure ()) (G.n * a) :=
    calls_each fun i => calls_ite (Law.calls_map.2 ⟨f i, fun _ => trivial⟩) trivial
  have later (n y) : Law.Calls c (turn W dec N (n + 1) y) (a * G.n) := by
    rw [turn, if_neg (Nat.succ_ne_zero _)]; split_ifs
    · exact Law.calls_mono (calls_add (calls_none fun _ => calls_look q _) fun _ => calls_add (calls_look q _) fun _ => calls_add (calls_look q _) fun _ =>
        calls_add (m := 0) (calls_gives g ..) fun _ => trivial) (by omega)
    · exact Law.calls_mono (calls_add (calls_reply q ..) fun _ => calls_add (m := 0) (calls_gives g ..) fun _ => trivial) (by omega)
  intro n
  induction n with
  | zero => exact Law.calls_mono (p := _ >>= fun _ => turn W dec N 0 _) (calls_add (falls 0) fun _ => Law.calls_map.2 s) (le_of_eq (by ring))
  | succ n ih => exact Law.calls_mono (calls_add ih fun y => calls_add (falls _) fun _ => later n y) (le_of_eq (by ring))
theorem calls_acting (q : ∀ y, c (.oracle y) = false) {p : Net W α} (u : Law.Calls c p n) (d) : Law.Calls c (p.serve (acting W) d) n := by
  refine one_mul n ▸ Common.Threshold.Refused.Proof.calls_serve (fun y d => ?_) u d
  rw [one_mul]
  cases y with
  | corrupt i => exact Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩
  | step i run y =>
    rw [acting]; cases d i
    · exact ⟨le_rfl, fun _ => trivial⟩
    refine Law.calls_map.2 (Law.calls_mono (n := 0) ?_ (Nat.zero_le _))
    generalize running W i _ y = r
    induction r with
    | ret a => trivial
    | draw r k ih => exact fun b _ => ih b
    | ask y k ih => exact calls_add (p := look W y) (m := 0) (calls_look q y) ih
  | _ => exact ⟨le_rfl, fun _ => trivial⟩
end
theorem mates_born : mates i (born G) = (G.members 0).erase i := rfl
theorem everyone_born : everyone (born G) = G.members 0 := union_empty _
theorem paced (hN : N ≤ 30) : Paced (fun _ => making W dec N F) (70 * G.n) univ.offDiag 1 := by
  refine ⟨fun _ => Law.calls_map.2 (calls_acting (fun _ => rfl) (Law.calls_mono (calls_turns (a := 1) (b := G.n) (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl)
    (by simpa [starting] using calls_toEach (c := (!·.isOracle)) (k := fun _ => 1) fun _ => le_rfl) _) (by nlinarith)) _), fun _ => ⟨fun i => ?_, ?_⟩⟩
  · refine Law.calls_map.2 (calls_acting (fun _ => rfl) (Law.calls_mono (calls_turns (a := 0) (b := 1) (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) ?_ _) (by simp)) _)
    simpa [starting] using calls_toEach (c := keyStart i) (k := fun j => if j = i then 1 else 0) fun j => by by_cases u : j = i <;> simp [keyStart, u]
  · refine Law.calls_map.2 (calls_acting (fun _ => rfl) (Law.calls_mono (calls_turns (a := 0) (b := 0) (fun _ => rfl) (fun _ _ _ => le_rfl) (fun _ => le_rfl) ?_ _) (by simp)) _)
    simpa [starting] using calls_toEach (c := outside univ.offDiag) (k := fun _ => 0) fun j => by simp +contextual [outside, mates_born, eq_comm]

/-! ## The keys after round 1 -/
/-- The key generation on the static side. -/
abbrev born₀ (G : Setup) : MoulinMajority.Task (Old G) := .keygen 0
variable (W K h x) in
def firstStores (i : Party G) : Store G := ((opening W K h x).state i).1
variable (o W K h x) in
def names (c : Party G → Ct) (i : Party G) : MoulinMajority.Sealed.Keys.Ring (Old G) := ringAfter (firstSeat o W i (firstStores W K h x i) (born₀ G) 0 fun _ => none) i c
variable (o W K h x) in
abbrev laterStores : Party G → Store G := startedAll o W (born₀ G) (firstStores W K h x)
variable (o W K h x) in
abbrev trueCts : Party G → Party G → Ct := sentTo (born G) (firstWords o W (born₀ G) (firstStores W K h x))
theorem names_up (c : Party G → Ct) : upRing (names o W K h x c i) j = if j ∈ (G.members 0).erase i then some (named i j (made W o h x i j).1 (c j)) else none := by
  unfold upRing names ringAfter
  refine (apply_ite (Option.map upHandle) ..).trans (ite_congr rfl (fun u => congrArg some ?_) fun _ => rfl)
  rw [show (firstSeat o W i (firstStores W K h x i) (born₀ G) 0 fun _ => none).sent j = (made W o h x i j).1 from if_pos u]
  exact apply_ite upHandle ..
theorem true_ct (mi : i ∈ G.members 0) (mj : j ∈ (G.members 0).erase i) : trueCts o W K h x i j = (made W o h x j i).1 :=
  sentTo_first (t := born₀ G) (everyone_born ▸ mem_of_mem_erase mj) (mem_erase.2 ⟨(ne_of_mem_erase mj).symm, mi⟩)
theorem key_named (mi : i ∈ G.members 0) (mj : j ∈ (G.members 0).erase i) (c : Ct) : let e := named i j (made W o h x i j).1 c
    keyAt o W i (laterStores o W K h x i) j (some e) =
      joined (o (.inr (.half (List.ofFn (made W o h x i j).2) (W.input i j e)))) (o (.inr (.half (List.ofFn (decaps W (x i) c)) (W.input j i e)))) := by
  intro e
  have ne := ne_of_mem_erase mj
  rw [key_some ne, (from_named ne ..).1, (from_named ne ..).2, laterStores, startedAll, if_pos (everyone_born ▸ mi)]
  have := look_made (fun j => made W o h x i j) ((mem_sort (· ≤ ·)).2 mj)
  erw [this]; rfl
theorem joined_swap (u v : Stream) : joined u v = joined v u := funext fun k => Fin.ext (congrArg (· % 256) (Nat.xor_comm ..))
theorem true_key (ok : Unfailing W o h x) (mi : i ∈ G.members 0) (mj : j ∈ (G.members 0).erase i) : let y := made W o h x i j; let y' := made W o h x j i; let e := named i j y.1 y'.1
    let k := joined (o (.inr (.half (List.ofFn y.2) (W.input i j e)))) (o (.inr (.half (List.ofFn y'.2) (W.input j i e))))
    keyAt o W i (laterStores o W K h x i) j (some e) = k ∧ keyAt o W j (laterStores o W K h x j) i (some e) = k := by
  intro y y' e k
  have ne := ne_of_mem_erase mj
  refine ⟨(key_named mi mj _).trans (by rw [ok]), ?_⟩
  have := key_named (o := o) (W := W) (K := K) (h := h) (x := x) (mem_of_mem_erase mj) (mem_erase.2 ⟨ne.symm, mi⟩) y.1
  rw [named_swap ne, ok] at this
  exact this.trans (joined_swap ..)
theorem spare_key : keyAt o W i (laterStores o W K h x i) j none = K (pairOf i j) := by unfold laterStores startedAll; split_ifs <;> rfl
theorem true_keys' (ok : Unfailing W o h x) (mi : i ∈ G.members 0) (j) : keyAt o W i (laterStores o W K h x i) j (upRing (names o W K h x (trueCts o W K h x i) i) j) =
    (fun p : Party G × Party G => trueKey W o K h x p.1 p.2) (pairOf i j) := by
  have e (a b) : trueKey W o K h x a b = trueKey W o K h x b a := ite_congr (by simp only [mem_erase, eq_iff_iff]; tauto)
    (fun u => by rw [named_swap (ne_of_mem_erase u.2).symm, joined_swap]) fun _ => congrArg K (swap ..)
  refine Eq.trans ?_ (show trueKey W o K h x i j = _ by rcases le_total i j with u | u <;> simp [pairOf, u, e i j])
  rw [names_up, trueKey]; simp only [mi, true_and]
  split_ifs with u
  exacts [by rw [true_ct mi u]; exact (true_key ok mi u).1, spare_key]
theorem true_keys (ok : Unfailing W o h x) : ∃ K' : Party G × Party G → Dig, ∀ i ∈ G.members 0, ∀ j,
    keyAt o W i (laterStores o W K h x i) j (upRing (names o W K h x (trueCts o W K h x i) i) j) = K' (pairOf i j) :=
  ⟨fun p => trueKey W o K h x p.1 p.2, fun _ => true_keys' ok⟩
theorem Chosen.weak {g T k} (c : Chosen g T o) : Chosen g T o k := ⟨c.1, c.2.1, fun _ _ _ _ _ => c.2.2.1 _ _ _ _ trivial, c.2.2.2⟩

/-! ## The turns -/
theorem born_ok (hG : Ready G) : (born₀ G).Ok := ⟨subset_rfl, hG.2.1, ((hG.1.2 0).2.2.resolve_left hG.2.1.ne_empty).2.1, trivial⟩
theorem tag_born (d) : MoulinMajority.Sealed.Keys.tagging (born₀ G) d = everyone (born₀ G).up := MoulinMajority.Sealed.Keys.Seen.tag_born d
theorem tidy_opening {M rid} : Tidy M rid 0 (⟨fun _ => none, opening W K h x⟩ : Both W) :=
  ⟨fun _ => ⟨nofun, nofun⟩, fun _ => rfl, fun _ _ ⟨_, _, _, _, _, _, m, _⟩ => (nomatch m), fun _ _ => ⟨.nil, nofun⟩, fun _ _ _ _ _ => nofun, fun _ _ => nofun, fun _ _ _ _ _ => nofun⟩
theorem start_born {M rid} (hG : Ready G) (t : Tidy M rid 0 z) (hs : Holds 0 (firstStores W K h x) (fun _ => []) z) (free : ∀ i, (z.held i).2.procs 0 = none) :
    ∃ z', runs o (starting W) z = (firstWords o W (born₀ G) (firstStores W K h x), z') ∧ Tidy M rid 0 z' ∧ Calmly z z' ∧ Holds 0 (laterStores o W K h x) (fun _ => []) z' ∧
      ∀ i ∈ everyone (born G), (z'.held i).2.procs 0 = some (firstSeat o W i (firstStores W K h x i) (born₀ G) 0 fun _ => none).up :=
  start_runs (t := born₀ G) (v := 0) (κ := fun _ _ => none) t hs (born_ok hG) free fun _ _ => ite_self _
variable (o W K h x) in
/-- What the fall of machine i before turn n shows. -/
def Inside (n : ℕ) (i : Party G) (s : Store G × Desk G) : Prop := i ∈ G.members 0 → 1 ≤ n → s.1 = laterStores o W K h x i ∧ s.2.records = [] ∧
  ∃ a ∈ s.2.procs 0, a.proc.t = born G ∧ a.proc.live ∧ a.proc.depth + 1 = n ∧ (2 ≤ n → a.proc.waits)
section
variable {g : Oracles} {T : MoulinMajority.Table (Old G)} {key : MoulinMajority.KeyInfo} {c : ℕ → Vals} {P : ℕ → Party G → MoulinMajority.Sessions.Memory (Old G) → Prop}
  {b : ℕ → Party G → MoulinMajority.Message (Old G)} {E : ℕ → Party G → Finset (Party G)} {u : ℕ → Party G → Option (MoulinMajority.KeyInfo × Vals)} {K' : Party G × Party G → Dig}
variable (o W K h x key c N) in
def recordsAt (d : ℕ) (i : Party G) : List (Record G) := if d = N + 4 ∧ i ∈ G.members 0 then
  recorded (names o W K h x (trueCts o W K h x i) i) (some (key, curve (G.f 0) c (G.point i))) else []
variable (o W dec K h x N F key c P b E K') in
/-- The state before turn n. -/
structure Stage (n : ℕ) (z : Both W) (y : Dig × Words G) : Prop where
  tidy : Tidy (fun t r => t = born G ∧ r = 0) 0 (n - 1) z
  zero : n = 0 → Holds 0 (firstStores W K h x) (fun _ => []) z ∧ ∀ i, (z.held i).2.procs 0 = none
  one : n = 1 → y.2 = firstWords o W (born₀ G) (firstStores W K h x) ∧
    ∀ i ∈ everyone (born G), (z.held i).2.procs 0 = some (firstSeat o W i (firstStores W K h x i) (born₀ G) 0 fun _ => none).up
  holds : 1 ≤ n → Holds 0 (laterStores o W K h x) (recordsAt o W K h x N key c (n - 1)) z
  now : 2 ≤ n → Now o 0 K' dec 0 (born₀ G) (n - 1) (P (n - 1)) 0 (fun i => names o W K h x (trueCts o W K h x i) i) (b (n - 1)) (E (n - 1)) z y
theorem Stage.inside (co : MoulinMajority.Sealed.Keys.Seen.Course (born₀ G) 0 g T (N + 4) (fun d => d = N + 2) 0 P b E u) {y} (s : Stage o W dec K h x N key c P b E K' n z y) (hn : n < N + 5) (i) :
    Inside o W K h x n i (z.held i) := fun mi pos => by
  refine ⟨(s.holds pos i).1, (s.holds pos i).2.1.trans (if_neg fun v => by omega), ?_⟩
  obtain rfl | two := pos.eq_or_lt
  · exact ⟨_, (s.one rfl).2 i (everyone_born ▸ mi), rfl, rfl, rfl, nofun⟩
  · obtain ⟨a, e, sd, pm, -⟩ := (s.now two).seat i (everyone_born ▸ mi) (MoulinMajority.Sealed.Keys.Seen.not_ends _ _)
    exact ⟨_, e, congrArg MoulinMajority.Task.up sd.task, sd.live, by rw [show a.up.proc.depth = _ from up_depth _, sd.depth]; omega,
      fun _ => (up_waits a.proc).trans (co.waits _ _ _ pm)⟩
theorem Stage.fell {y F' z'} (s : Stage o W dec K h x N key c P b E K' n z y) (w : Fell F' z z') : Stage o W dec K h x N key c P b E K' n z' y :=
  ⟨s.tidy.fell w, fun e => ⟨fun i => w.held i ▸ (s.zero e).1 i, fun i => w.held i ▸ (s.zero e).2 i⟩, fun e => ⟨(s.one e).1, fun i m => w.held i ▸ (s.one e).2 i m⟩,
    fun e i => w.held i ▸ s.holds e i, fun e => (s.now e).fell w⟩
theorem Stage.turn (hG : Ready G) (hW : Undoes W dec) (ch : Chosen g (upTable T) o fun p y => y = K' p)
    (co : MoulinMajority.Sealed.Keys.Seen.Course (born₀ G) 0 g T (N + 4) (fun d => d = N + 2) 0 P b E u)
    (hu : ∀ d, 1 ≤ d → d < N + 4 → ∀ j ∈ G.members 0, u d j = if d = N + 3 then some (key, curve (G.f 0) c (G.point j)) else none)
    (hK : ∀ i ∈ G.members 0, ∀ j, keyAt o W i (laterStores o W K h x i) j (upRing (names o W K h x (trueCts o W K h x i) i) j) = K' (pairOf i j))
    {y} (s : Stage o W dec K h x N key c P b E K' n z y) (hn : n < N + 5) :
    ∃ y' z', runs o (turn W dec N n y) z = (y', z') ∧ Calmly z z' ∧ Stage o W dec K h x N key c P b E K' (n + 1) z' y' := by
  have blank (d) (e : d ≠ N + 4) : recordsAt o W K h x N key c d = fun _ => [] := funext fun _ => if_neg fun v => e v.1
  unfold Witness.turn
  split_ifs with h0 h1
  · subst h0
    obtain ⟨z', r, t, cm, hs, st⟩ := start_born (o := o) hG s.tidy (s.zero rfl).1 (s.zero rfl).2
    exact ⟨_, z', by rw [runs_map, r], cm, t, nofun, fun _ => ⟨rfl, st⟩, fun _ => blank 0 (by omega) ▸ hs, nofun⟩
  · subst h1
    have : Nonempty (MoulinMajority.Outgoing (Old G) (MoulinMajority.PartyState (Old G))) := ⟨{}⟩
    have : Nonempty (MoulinMajority.Broadcast (Old G) → (Party G → Vals) → MoulinMajority.PreCommit (Old G) (MoulinMajority.PrepResult (Old G))) := ⟨fun _ _ => .fail⟩
    choose! K₀ m k e e' p₁ b₁ using co.first
    obtain ⟨y', z', r, t, cm, hs, now⟩ := greet_runs (K := K') (dec := dec) (t := born₀ G) (v := 0) (κ := fun _ _ => none) (K' := fun _ => K') (T := fun _ => T) s.tidy (s.holds le_rfl) ⟨rfl, rfl⟩
      (ch.2.1 _).symm MoulinMajority.Sealed.Keys.Seen.not_batch (s.one rfl).2 (trueCts o W K h x) (fun i m => hK i (everyone_born ▸ m))
      (fun i _ j => ⟨funext fun v => (congrFun (ch.2.2.1 _ _ _ _ rfl) _).trans (congrArg (T i j) (use_down_up v)), funext fun v => (congrFun (ch.2.2.1 _ _ _ _ rfl) _).trans (congrArg (T j i) (use_down_up v))⟩)
      fun i m => ⟨e i m, e' i m⟩
    refine ⟨y', z', (s.one rfl).1 ▸ r, cm, t, nofun, nofun, fun _ => ?_, fun _ => now.mono (fun i m _ v => v ▸ p₁ i m) (funext fun i => ?_) (funext fun i => (co.quiet i).symm)⟩
    · rwa [blank _ (by omega)] at hs ⊢
    · split_ifs with m; exacts [(b₁ i m).symm, (co.out 1 i m).1.symm]
  · obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    obtain ⟨y', z', r, t, cm, hs, now⟩ := round_runs (P' := P (d + 1)) (u := u d) hW MoulinMajority.Sealed.Keys.Seen.not_batch ⟨rfl, rfl⟩ (tag_born _) (tag_born _)
      (MoulinMajority.Sealed.Keys.Seen.not_ends · _) s.tidy (s.holds (by omega)) (fun i m => hK i (everyone_born ▸ m)) (s.now (by omega)) (decide (d = N + 2)) (fun _ _ _ _ _ => ch.2.2.2)
      (fun i m v p => ⟨co.waits _ _ _ p, co.step _ (funext ch.1) d (by omega) (by omega) _ i m v p⟩) (co.out _)
    refine ⟨y', z', (by simp : decide (d = N + 2) = decide (d + 1 = N + 3)) ▸ r, cm, t, nofun, fun e => by omega, fun _ => Eq.mp (congrArg (Holds 0 _ · _) (funext fun i => ?_)) hs,
      fun _ => now⟩
    rw [blank (d + 1 - 1) (by omega), List.nil_append, recordsAt, show everyone (born₀ G).up = _ from everyone_born]
    by_cases m : i ∈ G.members 0
    · rw [if_pos m, hu d (by omega) (by omega) i m]
      by_cases e : d = N + 3 <;> simp [e, m, recorded]
    · simp [m]
theorem turns_run (hG : Ready G) (hW : Undoes W dec) (ch : Chosen g (upTable T) o fun p y => y = K' p)
    (co : MoulinMajority.Sealed.Keys.Seen.Course (born₀ G) 0 g T (N + 4) (fun d => d = N + 2) 0 P b E u)
    (hu : ∀ d, 1 ≤ d → d < N + 4 → ∀ j ∈ G.members 0, u d j = if d = N + 3 then some (key, curve (G.f 0) c (G.point j)) else none)
    (hK : ∀ i ∈ G.members 0, ∀ j, keyAt o W i (laterStores o W K h x i) j (upRing (names o W K h x (trueCts o W K h x i) i) j) = K' (pairOf i j)) : ∀ n ≤ N + 5,
    ∃ y z, runs o (turns W dec N F n) ⟨fun _ => none, opening W K h x⟩ = (y, z) ∧ Stage o W dec K h x N key c P b E K' n z y ∧
      ∀ i, (z.w.log.Corrupt i ↔ ∃ k ∈ F i, k < n) ∧ ∀ k ∈ F i, k < n → Inside o W K h x k i (z.w.state i)
  | 0, _ => ⟨_, _, rfl, ⟨tidy_opening, fun _ => ⟨fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, nofun, nofun, nofun⟩, fun _ => ⟨⟨nofun, nofun⟩, nofun⟩⟩
  | n + 1, hn => by
    obtain ⟨y, z, r, s, f⟩ := turns_run hG hW ch co hu hK n (by omega)
    have up (i) (e : F i = some n) : ¬ z.w.log.Corrupt i := fun v => by obtain ⟨k, a, b⟩ := (f i).1.1 v; cases e.symm.trans a; omega
    obtain ⟨z₁, r₁, w⟩ := runs_falls (o := o) (F · = some n) id injective_id z s.tidy.taken up (const _ ()) ()
    obtain ⟨y', z₂, r₂, cm, s'⟩ := (s.fell w).turn hG hW ch co hu hK (by omega)
    refine ⟨y', z₂, (runs_then o r).trans ((runs_then o r₁).trans r₂), s', fun i => ⟨?_, fun k m lt => ?_⟩⟩
    · rw [(cm.2 i).1, w.corrupt, (f i).1]
      exact ⟨fun v => v.elim (fun ⟨k, a, b⟩ => ⟨k, a, by omega⟩) fun v => ⟨n, v.1, by omega⟩,
        fun ⟨k, a, b⟩ => (Nat.lt_succ_iff_lt_or_eq.1 b).elim (fun b => .inl ⟨k, a, b⟩) fun b => .inr ⟨b ▸ a, i, rfl⟩⟩
    · obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 lt
      · rw [(cm.2 i).2 ((w.corrupt i).2 (.inl ((f i).1.2 ⟨k, m, lt⟩))), w.state]; exact (f i).2 k m lt
      · rw [(cm.2 i).2 ((w.corrupt i).2 (.inr ⟨m, i, rfl⟩)), w.state, s.tidy.taken.stands (up i m)]; exact s.inside co (by omega) i
end

/-! ## The end of the run -/
theorem mem_fallen {w : Log (layered W)} : j ∈ fallen w ↔ w.Corrupt j := by simp only [fallen, mem_filter, mem_univ, true_and]
theorem sizes (hG : Ready G) : 3 ≤ G.threshold 0 ∧ G.threshold 0 ≤ #(G.members 0) := let u := (hG.1.2 0).2.2.resolve_left hG.2.1.ne_empty; ⟨u.1, u.2.1⟩
theorem one_stands (hG : Ready G) {S C : Finset (Party G)} (many : G.threshold 0 ≤ #S) (sub : S ⊆ G.members 0) (few : #(G.members 0 ∩ C) ≤ G.f 0 + 1) : ∃ j ∈ S, j ∉ C := by
  have := sizes hG
  by_contra! u
  have := (card_le_card fun j m => mem_inter.2 ⟨sub m, u j m⟩).trans few
  unfold Setup.f at this; omega
/-- All sessions are the key generation under one identifier, and the parties that stand keep to one line. -/
theorem Tidy.ends {rid} (hG : Ready G) (t : Tidy (fun t r => t = born G ∧ r = rid) rid n z) (b : G.Bears (fallen z.w.log)) : Budget z.w.log ∧ Capped z.w.log := by
  obtain ⟨j, m, u⟩ := one_stands hG (sizes hG).2 subset_rfl ((b 0).trans (Nat.le_succ _))
  refine ⟨⟨b, fun _ r v => ?_⟩, (Set.ncard_le_ncard (t := {rid}) (fun r v => v.elim fun _ v => (t.marks _ _ v).2)).trans (by rw [Set.ncard_singleton]; exact hG.2.2), ?_⟩
  · obtain ⟨rfl, rfl⟩ := t.marks _ _ v
    exact ⟨j, everyone_born ▸ m, mem_fallen.not.1 u, (t.line j r).1⟩
  · refine (Set.ncard_le_ncard (t := ∅) fun r v => ?_).trans (by simp)
    obtain ⟨_, _, _, v⟩ := v
    exact nomatch (t.marks _ _ v).1
theorem made_run (hG : Ready G) (g) {s} (hs : InRange s) (hb : bits (G.params 0).row s = (true, true)) (B : Table G) :
    ∃ (T : Table G) (N : ℕ) (key : KeyInfo) (c : ℕ → Vals), N ≤ 30 ∧ Moved B T ∧
    ∀ (W : Gear G) dec o K h x F, Undoes W dec → Chosen g T o (fun p y => y = trueKey W o K h x p.1 p.2) → Unfailing W o h x → G.Bears {i | (F i).isSome} →
      ∃ z : Both W, ran o (making W dec N F) (opening W K h x) = ((), z.w) ∧ Tidy (fun t r => t = born G ∧ r = 0) 0 (N + 4) z ∧ Ended N o K h x F s key c z.w := by
  obtain ⟨T, N, key, c, P, b, E, u, ⟨pads, δ, near⟩, -, few, co, home, img, zero, hu⟩ := MoulinMajority.Sealed.Keys.Seen.key_course (G := Old G) (tie_ok.1 hG.1) rfl hG.2.1 g hs hb (downTable ∅ B)
  refine ⟨upTable T, N, key.up, c, few, ⟨pads, near⟩, fun W dec o K h x F hW ch ok bears => ?_⟩
  obtain ⟨y, z, r, st, f⟩ := turns_run (F := F) hG hW ch co hu (fun _ => true_keys' ok) (N + 5) le_rfl
  have few : G.Bears (fallen z.w.log) := fun ρ => (card_le_card (inter_subset_inter_left fun j m => by
    obtain ⟨k, a, -⟩ := (f j).1.1 (mem_fallen.1 m); simp [Option.mem_def.1 a])).trans (bears ρ)
  have recs (i) (m : i ∈ G.members 0) : (z.held i).2.records = [(key.up, curve (G.f 0) c (G.point i),
      upRing fun j => if j ∈ G.members key.committee then names o W K h x (trueCts o W K h x i) i j else none)] := (st.holds (by omega) i).2.1.trans (if_pos ⟨rfl, m⟩)
  obtain ⟨j, mj, sj⟩ := one_stands hG (sizes hG).2 subset_rfl ((few 0).trans (Nat.le_succ _))
  have one {k} : Stored z.w.log k → k = key.up := fun ⟨i, _, _, _, _, a, e⟩ => by
    obtain ⟨r, m, e⟩ := st.tidy.kept _ _ _ _ _ a k e
    rw [(st.holds (by omega) i).2.1, recordsAt] at m
    split_ifs at m
    exacts [e ▸ congrArg (·.1) (List.mem_singleton.1 m), nomatch m]
  refine ⟨z, congrArg (fun r : (Dig × Words G) × Both W => ((), r.2.w)) r ▸ ran_map .., st.tidy, ⟨(st.tidy.ends hG few).1, (st.tidy.ends hG few).2, ?_,
    fun msg ⟨k, S, ts, a, _, sub, many, did⟩ => ?_⟩, ⟨home, ⟨hs, (ch.1 _).symm ▸ img⟩, zero⟩, fun i m => ?_, fun i => ⟨(f i).1, fun n a m pos lt => ((f i).2 n a lt m pos).2⟩⟩
  · obtain ⟨_, _, _, _, a, e⟩ := st.tidy.stored j (mem_fallen.not.1 sj) _ (recs j mj ▸ List.mem_singleton_self _)
    exact ⟨j, _, _, _, _, a, e⟩
  · rw [one a, show key.up.committee = 0 from home] at sub many
    obtain ⟨i, mi, si⟩ := one_stands hG many sub ((few 0).trans (Nat.le_succ _))
    obtain ⟨_, _, _, _, _, v⟩ := did i mi (mem_fallen.not.1 si)
    exact st.tidy.mute _ _ _ _ _ v
  · obtain ⟨mi, si⟩ := mem_sdiff.1 m
    have e := st.tidy.taken.stands (mem_fallen.not.1 si)
    refine ⟨_, e ▸ recs i mi, fun j mj => ⟨?_, ?_, fun v => ?_⟩⟩
    · rw [← true_ct (K := K) mi mj, ← if_pos mj (t := some _) (e := none), ← names_up]
      exact congrArg (Option.map upHandle) (if_pos (home ▸ mem_of_mem_erase mj))
    · rw [pairKey_eq, e, (st.holds (by omega) i).1, (true_key ok mi mj).1, trueKey, if_pos ⟨mi, mj⟩]
    · rw [pairKey_eq, trueKey, if_pos ⟨mi, mj⟩, ← (true_key (K := K) ok mi mj).2]
      by_cases c : z.w.log.Corrupt j
      · obtain ⟨k, a, lt⟩ := (f j).1.1 c
        rw [((f j).2 k a lt (mem_of_mem_erase mj) (Nat.pos_of_ne_zero fun e => v (e ▸ a))).1]
      · rw [st.tidy.taken.stands c, (st.holds (by omega) j).1]
theorem storesAcrossFalls : StoresAcrossFalls := fun G hG g s B hs hb =>
  let ⟨T, N, key, c, few, near, run⟩ := made_run hG g hs hb B
  ⟨T, N, key, c, near, fun W dec hW => ⟨fun _ => paced few, fun o K h x F ch ok b => let ⟨z, r, _, e⟩ := run W dec o K h x F hW ch ok b; ⟨z.w, mem_of_ran o r, e⟩⟩⟩
end MoulinMajority.Adaptive.Sealed.Keys.Witness
