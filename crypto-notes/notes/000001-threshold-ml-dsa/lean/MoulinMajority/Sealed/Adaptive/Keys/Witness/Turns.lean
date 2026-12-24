import MoulinMajority.Sealed.Adaptive.Keys.Witness.Rounds
/-! # The turns of a key run, with the machines that the network has taken -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sealed.Seen (needsAt markAt dueAt tagsAt)
open MoulinMajority.Sealed.Keys.Seen (wishes inner Carry)
variable {G : Setup} {o : Tables G} {W : Gear G} {p n : ℕ} {K : Party G × Party G → Dig} {dec : Bytes → Inner G} {z z' : Both W} {rid : Dig}
  {t : MoulinMajority.Task (Old G)} {S : Finset (Party G)} {M : Task G → Dig → Prop} {x : Dig × Words G} {st : Party G → Store G} {κ : Party G → MoulinMajority.Sealed.Keys.Ring (Old G)}
  {R : Party G → List (Record G)} {v : Party G → Vals}

/-- Marks name the sessions M, the steps of each party lie on one line and below n under rid, nobody got a command, and each record of a standing party was stored in the game. -/
structure Tidy (M : Task G → Dig → Prop) (rid : Dig) (n : ℕ) (z : Both W) : Prop where
  taken : z.Taken
  armed : ∀ i, (z.held i).2.armed = []
  marks : ∀ t r, Ran z.w.log t r → M t r
  line : ∀ i r, (ages z.w.log i r).Nodup ∧ ∀ k ∈ ages z.w.log i r, r = rid → k < n
  mute : ∀ i run c y l, .step i run (.inl c) y l ∉ z.w.log.events
  stored : ∀ i, ¬ z.w.log.Corrupt i → ∀ r ∈ (z.held i).2.records, ∃ run x y l, .step i run x y l ∈ z.w.log.events ∧ y.stored = some r.1
  kept : ∀ i run x y l, .step i run x y l ∈ z.w.log.events → ∀ k ∈ y.stored, ∃ r ∈ (z.held i).2.records, r.1 = k
theorem Tidy.went {x y d n'} (h : Tidy M rid n z) (w : Went S x y d z z') (le : n ≤ n') (hm : ∀ i ∈ S, ∀ m ∈ (y i).mark, M m.1 m.2.1 ∧ m.2 = (rid, n) ∧ n < n')
    (hr : ∀ i ∈ S, (d i).2.armed = [] ∧ ∃ l, (d i).2.records = (z.held i).2.records ++ l ∧ l.map (·.1) = (y i).stored.toList) : Tidy M rid n' z' := by
  refine ⟨w.taken, fun i => ?_, fun t r ⟨i, run, x, u, k, l, m, e⟩ => ?_, fun i r => ?_, fun i run c u l m => ?_, fun i c r m => ?_, fun i run c u l m k e => ?_⟩
  · rw [w.held]; split_ifs with u; exacts [(hr i u).1, h.armed i]
  · rcases (w.events _).1 m with m | ⟨j, a, -, b⟩
    · exact h.marks _ _ ⟨_, _, _, _, _, _, m, e⟩
    · cases b; exact (hm _ a _ e).1
  · have up : ∀ k ∈ ages z.w.log i r, r = rid → k < n' := fun k m e => ((h.line i r).2 k m e).trans_le le
    rw [w.ages]; split_ifs with u
    swap; · exact ⟨(h.line i r).1, up⟩
    unfold adds
    cases e : (y i).mark with
    | none => exact ⟨(h.line i r).1, up⟩
    | some m =>
      obtain ⟨t, r', k⟩ := m
      obtain ⟨-, a, b⟩ := hm i u.1 _ e
      cases a
      by_cases c : rid = r
      · subst c
        simp only [Option.filter_some, decide_true, if_true, Option.map_some, Option.toList_some, List.singleton_append, List.nodup_cons, List.mem_cons]
        exact ⟨⟨fun m => ((h.line i rid).2 _ m rfl).false, (h.line i rid).1⟩, fun k m _ => m.elim (· ▸ b) (up k · rfl)⟩
      · simp only [Option.filter_some, c, decide_false, Bool.false_eq_true, if_false, Option.map_none, Option.toList_none, List.nil_append]; exact ⟨(h.line i r).1, up⟩
  · rcases (w.events _).1 m with m | ⟨j, -, -, b⟩
    exacts [h.mute _ _ _ _ _ m, nomatch b]
  · have c' := (w.corrupt i).not.1 c
    have old (u : r ∈ (z.held i).2.records) : ∃ run x y l, .step i run x y l ∈ z'.w.log.events ∧ y.stored = some r.1 :=
      let ⟨_, _, _, _, a, b⟩ := h.stored i c' r u; ⟨_, _, _, _, (w.events _).2 (.inl a), b⟩
    rw [w.held] at m
    split_ifs at m with u
    swap; · exact old m
    obtain ⟨l, a, b⟩ := (hr i u).2
    exact (List.mem_append.1 (a ▸ m)).elim old fun e => ⟨_, _, _, _, (w.events _).2 (.inr ⟨i, u, c', rfl⟩), Option.mem_toList.1 (b ▸ List.mem_map_of_mem e)⟩
  · rw [w.held]
    rcases (w.events _).1 m with m | ⟨j, a, -, b⟩
    · obtain ⟨r, m, e⟩ := h.kept _ _ _ _ _ m k e
      split_ifs with v
      exacts [let ⟨_, a, _⟩ := (hr i v).2; ⟨r, a ▸ List.mem_append_left _ m, e⟩, ⟨r, m, e⟩]
    · cases b
      obtain ⟨l, c, b⟩ := (hr i a).2
      obtain ⟨r, m, e⟩ := List.mem_map.1 (b ▸ Option.mem_toList.2 e)
      rw [if_pos a]; exact ⟨r, c ▸ List.mem_append_right _ m, e⟩
theorem Tidy.fell {F} (h : Tidy M rid n z) (w : Fell F z z') : Tidy M rid n z' :=
  ⟨w.taken, fun i => w.held i ▸ h.armed i, fun t r ⟨_, _, _, _, _, _, m, e⟩ => h.marks t r ⟨_, _, _, _, _, _, w.step.1 m, e⟩, fun i r => w.ages i r ▸ h.line i r,
    fun _ _ _ _ _ m => h.mute _ _ _ _ _ (w.step.1 m), fun i c r m => let ⟨_, _, _, _, a, b⟩ := h.stored i (fun u => c ((w.corrupt i).2 (.inl u))) r (w.held i ▸ m)
      ⟨_, _, _, _, w.step.2 a, b⟩, fun i _ _ _ _ m => w.held i ▸ h.kept _ _ _ _ _ (w.step.1 m)⟩
/-- No machine fell, and the game kept the state of those that had fallen. -/
def Calmly (z z' : Both W) : Prop := z'.w.shared = z.w.shared ∧ ∀ i, (z'.w.log.Corrupt i ↔ z.w.log.Corrupt i) ∧ (z.w.log.Corrupt i → z'.w.state i = z.w.state i)
theorem Went.calmly {x y d} (w : Went S x y d z z') : Calmly z z' := ⟨w.shared, fun i => ⟨w.corrupt i, w.frozen i⟩⟩
theorem Calmly.trans {z'' : Both W} (h : Calmly z z') (h' : Calmly z' z'') : Calmly z z'' :=
  ⟨h'.1.trans h.1, fun i => ⟨(h'.2 i).1.trans (h.2 i).1, fun u => ((h'.2 i).2 ((h.2 i).1.2 u)).trans ((h.2 i).2 u)⟩⟩
/-- The machines hold the stores st and the records R, and no process above p. -/
def Holds (p : ℕ) (st : Party G → Store G) (R : Party G → List (Record G)) (z : Both W) : Prop :=
  ∀ i, (z.held i).1 = st i ∧ (z.held i).2.records = R i ∧ ∀ q, p < q → (z.held i).2.procs q = none

/-! ## Rounds 1 and 2 -/
variable (o W t st) in
def firstWords (i : Party G) : Said G := if i ∈ everyone t.up then
  { word := .nonce (nonceAt o i (st i)), cts := ((mates i t.up).sort (· ≤ ·)).map fun j => (sealedFor o W i (st i) t.up j).1 } else {}
variable (o W t st) in
def startedAll (i : Party G) : Store G := if i ∈ everyone t.up then started o W i (st i) t.up else st i
theorem start_runs (h : Tidy M rid 0 z) (hs : Holds p st R z) (ok : t.Ok) (free : ∀ i, (z.held i).2.procs p = none)
    (hold : ∀ i ∈ everyone t.up, (z.held i).2.holds i t.up = some (v i, upRing (κ i))) :
    ∃ z', runs o (toEach W (everyone t.up) fun _ => .start p t.up (0, 0)) z = (firstWords o W t st, z') ∧ Tidy M rid 0 z' ∧ Calmly z z' ∧ Holds p (startedAll o W t st) R z' ∧
      ∀ i ∈ everyone t.up, (z'.held i).2.procs p = some (firstSeat o W i (st i) t (v i) (κ i)).up := by
  obtain ⟨z', r, w⟩ := runs_toEach (o := o) (x := fun _ => .start p t.up (0, 0)) (y := firstWords o W t st) (d := fun i => (started o W i (st i) t.up,
      { (z.held i).2 with procs := update (z.held i).2.procs p (some (firstSeat o W i (st i) t (v i) (κ i)).up) })) h.taken
    (fun i u => by rw [firstWords, if_pos u, ← (hs i).1]; exact start_at (hold i u) (free i) ok u) fun i u => if_neg u
  refine ⟨z', r, h.went w le_rfl (fun i u m e => by rw [firstWords, if_pos u] at e; cases e) fun i u => ⟨h.armed i, [], (List.append_nil _).symm, by rw [firstWords, if_pos u]; rfl⟩, w.calmly, fun i => ?_,
    fun i u => by rw [w.held, if_pos u]; exact update_self ..⟩
  rw [w.held, startedAll]; split_ifs
  exacts [⟨rfl, (hs i).2.1, fun q u => (update_of_ne u.ne' ..).trans ((hs i).2.2 q u)⟩, hs i]
theorem sentTo_first {i j} (mj : j ∈ everyone t.up) (mi : i ∈ mates j t.up) : sentTo t.up (firstWords o W t st) i j = (sealedFor o W j (st j) t.up i).1 := by
  rw [sentTo, firstWords, if_pos mj, zip_look]; exact if_pos mi
variable (o dec K p t rid) in
/-- Process p of each party of t stands on the hash x.1 after n replies, with the names κ, a memory that meets P and the share v, and has sent b with tags for E. -/
structure Now (n : ℕ) (P : Party G → MoulinMajority.Sessions.Memory (Old G) → Prop) (v : Party G → Vals) (κ : Party G → MoulinMajority.Sealed.Keys.Ring (Old G))
    (b : Party G → MoulinMajority.Message (Old G)) (E : Party G → Finset (Party G)) (z : Both W) (x : Dig × Words G) : Prop where
  seat : ∀ i ∈ everyone t.up, ¬ MoulinMajority.Sealed.Keys.Seen.Ends t i n → ∃ a : MoulinMajority.Sealed.Keys.Seat (Old G), (z.held i).2.procs p = some a.up ∧
    MoulinMajority.Sealed.Seen.Stand t rid x.1 n a.proc ∧ P i a.proc.memory ∧ a.share = v i ∧ a.proc.age = n ∧ a.ring = κ i
  carry : ∃ w : Party G → MoulinMajority.Sealed.Keys.Said (Old G), x.2 = (fun i => (w i).up) ∧
    Carry (oldTable o K) (oldDec dec) (everyone t.up) x.1 n w b (tagsAt (inner (oldTable o K)) 0 x.1 E b)
  said : ∀ i ∈ everyone t.up, (x.2 i).mark = some (t.up, rid, n - 1)
theorem Now.fell {P b E F} (h : Now o p K dec rid t n P v κ b E z x) (w : Fell F z z') : Now o p K dec rid t n P v κ b E z' x :=
  ⟨fun i u v => w.held i ▸ h.seat i u v, h.carry, h.said⟩
theorem Now.mono {P P' b b' E E'} (h : Now o p K dec rid t n P v κ b E z x) (hP : ∀ i ∈ everyone t.up, ∀ m, P i m → P' i m) (hb : b = b') (hE : E = E') :
    Now o p K dec rid t n P' v κ b' E' z x := by
  subst hb hE
  exact ⟨fun i u v => let ⟨a, h₁, h₂, h₃, h₄⟩ := h.seat i u v; ⟨a, h₁, h₂, hP i u _ h₃, h₄⟩, h.carry, h.said⟩
variable (o t st) in
/-- The identifier of the run. -/
def ridOf : Dig := o (.inl (.inr (.hash (.rid t.up (only (everyone t.up) fun i => nonceAt o i (st i))))))
attribute [local irreducible] MoulinMajority.Plan.party MoulinMajority.Task.plan in
theorem greet_runs {st' : Party G → Store G} (h : Tidy M rid 0 z) (hs : Holds p st' R z) (hM : M t.up rid) (hr : rid = ridOf o t st) (nb : ∀ S key K, t ≠ .batch S key K)
    (seat : ∀ i ∈ everyone t.up, (z.held i).2.procs p = some (firstSeat o W i (st i) t (v i) (κ i)).up) (c : Party G → Party G → Ct) {K' : Party G → Party G × Party G → Dig}
    (hK : ∀ i ∈ everyone t.up, ∀ j, keyAt o W i (st' i) j (upRing (ringAfter (firstSeat o W i (st i) t (v i) (κ i)) i (c i)) j) = K' i (pairOf i j))
    {T : Party G → MoulinMajority.Table (Old G)} (hT : ∀ i ∈ everyone t.up, ∀ j, wishes (oldTable o (K' i)) i (.flow j none rid true) = T i i j ∧
      wishes (oldTable o (K' i)) i (.flow j none rid false) = T i j i) {K₀ k : Party G → _} {y : Party G → _}
    (first : ∀ i ∈ everyone t.up, t.plan.party t i = .send {} (K₀ i) ∧ K₀ i {} 0 = .send (y i) (k i)) :
    ∃ x z', runs o (greeting W p t.up (firstWords o W t st) c) z = (x, z') ∧ Tidy M rid 1 z' ∧ Calmly z z' ∧ Holds p st' R z' ∧
      Now o p K dec rid t 1 (fun i m => m = { batch := some (MoulinMajority.Sealed.Seen.dealt t (T i) i (y i) (k i)) }) v (fun i => ringAfter (firstSeat o W i (st i) t (v i) (κ i)) i (c i))
        (fun i => if i ∈ everyone t.up then (y i).body ⟨fun j => (T i i j, T i j i), 0, 0⟩ else {}) (fun _ => ∅) z' x := by
  let u (i : Party G) : Dig := match (firstWords o W t st i).word with | .nonce u => u | _ => 0
  have hu (i) (m : i ∈ everyone t.up) : u i = nonceAt o i (st i) := by simp only [u, firstWords, if_pos m]
  have hr' : rid = o (.inl (.inr (.hash (.rid t.up (only (everyone t.up) u))))) :=
    hr.trans (congrArg (fun f => (o (.inl (.inr (.hash (.rid t.up f)))) : Dig)) (funext fun i => ite_congr rfl (fun m => (hu i m).symm) fun _ => rfl))
  let list (i : Party G) : Dig := o (.inr (.cts (only (mates i t.up) (c i))))
  let th : Dig := o (.inl (.inr (.hash (.view rid {} (only (everyone t.up) list)))))
  let w (i : Party G) : MoulinMajority.Sealed.Keys.Said (Old G) := if i ∈ everyone t.up then
    { word := .deal ((y i).body ⟨fun j => (T i i j, T i j i), 0, 0⟩) [] [], mark := some (t, rid, 0) } else {}
  obtain ⟨z', r, went⟩ := runs_toEach (o := o) (x := fun i => .give p (.greet u (c i) list)) (y := fun i => (w i).up) h.taken
    (fun i m => by
      have := greet_at (s := st' i) (d := (z.held i).2) (list := list) (th := th) (hK i m) (h.armed i) (seat i m) rfl nb ⟨rfl, rfl, rfl⟩ (hu i m) rfl hr' rfl (hT i m)
        (first i m).1 (first i m).2
      rw [← (hs i).1] at this
      simp only [w, if_pos m]; exact this) fun i m => by simp only [w, if_neg m]; rfl
  refine ⟨(th, fun i => (w i).up), z', ?_, h.went went zero_le_one (fun i m _ e => ?_) fun i m => ⟨h.armed i, [], (List.append_nil _).symm, by simp only [w, if_pos m]; rfl⟩, went.calmly, fun i => ?_, fun i m _ => ?_,
    ⟨w, rfl, fun j => ?_⟩, fun i m => by simp only [w, if_pos m]; rfl⟩
  · exact (runs_then o (runs_each o (v := list) fun i => rfl)).trans ((runs_then o (a := rid) (z' := z) (by exact congrArg (fun y : Dig => (y, z)) hr'.symm)).trans
      ((runs_then o (a := th) (z' := z) rfl).trans ((runs_then o r).trans rfl)))
  · simp only [w, if_pos m] at e; cases e; exact ⟨hM, rfl, one_pos⟩
  · rw [went.held]; split_ifs
    exacts [⟨(hs i).1, (hs i).2.1, fun q u => (update_of_ne u.ne' ..).trans ((hs i).2.2 q u)⟩, hs i]
  · exact ⟨_, by rw [went.held, if_pos m]; exact update_self .., ⟨rfl, rfl, rfl, rfl, rfl, one_ne_zero⟩, rfl, rfl, rfl, rfl⟩
  · have e : tagsAt (inner (oldTable o K)) 0 th (fun _ => ∅) (fun i => if i ∈ everyone t.up then (y i).body ⟨fun j => (T i i j, T i j i), 0, 0⟩ else {}) j = 0 :=
      if_neg (notMem_empty _)
    split_ifs with hj a
    exacts [⟨⟨[], [], by simp only [if_pos hj, w]⟩, e⟩, (a rfl).elim, ⟨by simp only [if_neg hj, w], if_neg hj, e⟩]

/-! ## Later rounds -/
/-- The record that a step stores. -/
def recorded (κ : MoulinMajority.Sealed.Keys.Ring (Old G)) (y : Option (MoulinMajority.KeyInfo × Vals)) : List (Record G) :=
  (y.map fun x => upRecord (x.1, x.2, fun j => if j ∈ G.members x.1.committee then κ j else none)).toList
theorem answers_run {q : ℕ} {th th' : Dig} (hW : Undoes W dec) (tk : z.Taken) (ar : ∀ i, (z.held i).2.armed = []) (nb : ∀ S key K, t ≠ .batch S key K)
    {a : Party G → MoulinMajority.Sealed.Keys.Seat (Old G)} {K' : Party G → Party G × Party G → Dig}
    (ha : ∀ i ∈ S, (z.held i).2.procs q = some (a i).up ∧ MoulinMajority.Sealed.Seen.Stand t rid th n (a i).proc ∧ (a i).proc.waits ∧
      (∀ j, keyAt o W i (z.held i).1 j (upRing (a i).ring j) = K' i (pairOf i j)) ∧ (MoulinMajority.Sealed.commits (a i).proc.memory → ∀ y, wideOf (o (.inr (.wide y))) = 0))
    {r : MoulinMajority.Broadcast (Old G)} {handed : Party G → _} {tags : Party G → _} {sum : Party G → _} {list : Party G → Dig} (hl : ∀ i, list i = o (.inl (.inr (.hash (.part (handed i) (tags i) (sum i))))))
    (hsum : ∀ i ∈ S, sum i = if n = 1 then none else some (dueAt (inner (oldTable o (K' i))) 0 .view th (MoulinMajority.Sealed.Keys.tagging t n) i))
    (e' : th' = o (.inl (.inr (.hash (.view th r.up (only (MoulinMajority.Sealed.Keys.tagging t n) list)))))) {b : Party G → _} {y : Party G → _} {m : Party G → _} {u : Party G → _}
    (step : ∀ i ∈ S, eval (needsAt (inner (oldTable o (K' i))) i (MoulinMajority.Sealed.Keys.Seen.bare _ i) rid th th')
      (MoulinMajority.Sealed.Keys.replied i t (a i).proc.memory (a i).share rid 0 r (handed i) (tags i)) = ((.sent (b i), y i), m i, u i) ∧ (m i).batch.isSome ∧
      MoulinMajority.Sealed.Keys.Slim (b i)) : let S' := MoulinMajority.Sealed.Keys.tagging t (n + 1)
    ∃ (w : Party G → MoulinMajority.Sealed.Keys.Said (Old G)) (z' : Both W) (a' : Party G → MoulinMajority.Sealed.Keys.Seat (Old G)), let x i := Order.give q (.layer (.reply r.up (handed i) (tags i) (sum i) list))
      runs o (toEach W S x) z = (fun i => (w i).up, z') ∧ Went S x (fun i => (w i).up) (fun i => ((z.held i).1, { (z.held i).2 with
        records := (z.held i).2.records ++ recorded (a i).ring (u i), procs := update (z.held i).2.procs q (some (a' i).up) })) z z' ∧ (∀ i ∉ S, w i = {}) ∧
      ∀ i ∈ S, (∃ hs c sd, (w i).word = .sealed ((others S' i).map fun k => markAt (inner (oldTable o (K' i))) 0 .view i k th', hs,
          under (o (.inl (.inr (.cover .view (dueAt (inner (oldTable o (K' i))) 0 .view th' S' i) th' i)))) (List.replicate 48 0 ++ c)) ∧
          oldDec dec c = ({ b i with seeds := fun _ => none }, sd, y i)) ∧ (w i).mark = some (t, rid, (a i).proc.age) ∧ (w i).stored = (u i).map (·.1) ∧
        (a' i).share = (a i).share ∧ (a' i).ring = (a i).ring ∧ (a' i).proc.memory = m i ∧ (a' i).proc.age = (a i).proc.age + 1 ∧
        (¬ MoulinMajority.Sealed.Keys.Seen.Ends t i (n + 1) → MoulinMajority.Sealed.Seen.Stand t rid th' (n + 1) (a' i).proc) := by
  intro S'
  have e := fun i (c : i ∈ S) => reply_at (s := (z.held i).1) (ha i c).2.2.2.1 (ha i c).2.2.2.2 (ar i) (ha i c).1 nb (ha i c).2.1 (ha i c).2.2.1 (list := list) (hl i) (hsum i c) e'
    (step i c).1 (step i c).2.1
  choose! hs l hl' e using e
  let a₁ (i) : MoulinMajority.Sealed.Proc (Old G) := { (a i).proc with th := th', past := r :: (a i).proc.past, memory := m i }
  let w (i : Party G) : MoulinMajority.Sealed.Keys.Said (Old G) := if i ∈ S then
    { word := .sealed ((others S' i).map fun k => markAt (inner (oldTable o (K' i))) 0 .view i k th', hs i,
        under (o (.inl (.inr (.cover .view (dueAt (inner (oldTable o (K' i))) 0 .view th' S' i) th' i))))
          (List.replicate 48 0 ++ (a₁ i).bytes i (MoulinMajority.Sealed.Keys.formOf (W.down ∅)) (b i) 0 (y i))),
      mark := some (t, rid, (a i).proc.age), stored := (u i).map (·.1) } else {}
  obtain ⟨z', r', went⟩ := runs_toEach (o := o) (x := fun i => .give q (.layer (.reply r.up (handed i) (tags i) (sum i) list))) (y := fun i => (w i).up) tk
    (fun i c => (e i c).trans (Prod.ext (by simp only [w, if_pos c]; cases u i <;> rfl) rfl)) fun i c => by simp only [w, if_neg c]; rfl
  refine ⟨w, z', fun i => { a i with proc := { a₁ i with live := l i, age := (a i).proc.age + 1 } }, r', went, fun i c => if_neg c, fun i c => ?_⟩
  have nx := (ha i c).2.1.next th' r ((a i).proc.age + 1) (step i c).2.1
  simp only [w, if_pos c]
  exact ⟨⟨_, _, _, rfl, hW.old _ _ _ ({ b i with seeds := fun _ => none }, _, _) (step i c).2.2 rfl⟩, trivial, trivial, trivial, trivial, rfl, trivial,
    fun v => ⟨nx.task, nx.rid, rfl, hl' i c v, nx.depth, nx.pos⟩⟩
theorem round_runs (hW : Undoes W dec) (nb : ∀ S key K, t ≠ .batch S key K) (hM : M t.up rid) (h₀ : MoulinMajority.Sealed.Keys.tagging t n = everyone t.up)
    (h₁ : MoulinMajority.Sealed.Keys.tagging t (n + 1) = everyone t.up) (going : ∀ i, ¬ MoulinMajority.Sealed.Keys.Seen.Ends t i n) (tidy : Tidy M rid n z) (hs : Holds p st R z)
    (hK : ∀ i ∈ everyone t.up, ∀ j, keyAt o W i (st i) j (upRing (κ i) j) = K (pairOf i j)) {P P' : Party G → _ → Prop} {b b' : Party G → _} {E E' : Party G → _} (h : Now o p K dec rid t n P v κ b E z x) (sp : Bool)
    (hw : ∀ i ∈ everyone t.up, ∀ m, P i m → MoulinMajority.Sealed.commits m → ∀ y, wideOf (o (.inr (.wide y))) = 0) {u : Party G → Option (MoulinMajority.KeyInfo × Vals)}
    (step : ∀ i ∈ everyone t.up, ∀ m, P i m → ({ t := t, source := (0, 0), nonce := 0, memory := m } : MoulinMajority.Sealed.Proc (Old G)).waits ∧ ∃ m', (∀ th',
      eval (needsAt (inner (oldTable o K)) i (MoulinMajority.Sealed.Keys.Seen.bare _ i) rid x.1 th') (MoulinMajority.Sealed.Keys.replied i t m (v i) rid 0
        (MoulinMajority.Sealed.Keys.joint t (everyone t.up) sp b) (MoulinMajority.Sealed.handedTo t sp b i) fun j => tagsAt (inner (oldTable o K)) 0 x.1 E b j i) =
        ((.sent (b' i), tagsAt (inner (oldTable o K)) 0 th' E' b' i), m', u i)) ∧ m'.batch.isSome ∧ MoulinMajority.Sealed.Keys.Slim (b' i) ∧ P' i m')
    (out : ∀ j ∉ everyone t.up, b' j = {} ∧ E' j = ∅) :
    ∃ x' z', runs o (roundOn W dec p t.up sp x) z = (x', z') ∧ Tidy M rid (n + 1) z' ∧ Calmly z z' ∧
      Holds p st (fun i => R i ++ if i ∈ everyone t.up then recorded (κ i) (u i) else []) z' ∧ Now o p K dec rid t (n + 1) P' v κ b' E' z' x' := by
  obtain ⟨w₀, e₀, car⟩ := h.carry
  obtain ⟨th, ws⟩ := x
  obtain rfl : ws = _ := e₀
  obtain ⟨sum, list, hl, hsum, r₁⟩ := runs_reply car t sp (fun _ v => v) z
  have : Nonempty (MoulinMajority.Sessions.Memory (Old G)) := ⟨{}⟩
  have : Nonempty (MoulinMajority.Sealed.Keys.Seat (Old G)) := ⟨⟨{ t := t, source := (0, 0), nonce := 0 }, fun _ => none, 0, 0⟩⟩
  choose! a ha sd pm sh ag rg using fun i c => h.seat i c (going i)
  choose! wt m e hb slim pm' using fun i c => step i c _ (pm i c)
  obtain ⟨w, z', a', r₂, went, off, fin⟩ := answers_run (q := p) (S := everyone t.up) (K' := fun _ => K) (b := b') (u := u) (m := m) (y := tagsAt (inner (oldTable o K)) 0 _ E' b')
    hW tidy.taken tidy.armed nb (fun i c => ⟨ha i c, sd i c, wt i c, by rw [(hs i).1, rg i c]; exact hK i c, hw i c _ (pm i c)⟩) hl (by rw [h₀]; exact hsum) (by rw [h₀])
    fun i c => ⟨by rw [sh i c]; exact e i c _, hb i c, slim i c⟩
  refine ⟨(_, fun i => (w i).up), z', (runs_then o r₁).trans ((runs_then o r₂).trans rfl), tidy.went went (Nat.le_succ _) (fun i c m e => ?_) fun i c => ⟨tidy.armed i, _, rfl, ?_⟩,
    went.calmly, fun i => ?_, fun i c v => ⟨a' i, by rw [went.held, if_pos c]; exact update_self .., (fin i c).2.2.2.2.2.2.2 v, (fin i c).2.2.2.2.2.1 ▸ pm' i c,
      (fin i c).2.2.2.1.trans (sh i c), by rw [(fin i c).2.2.2.2.2.2.1, ag i c], (fin i c).2.2.2.2.1.trans (rg i c)⟩, ⟨w, rfl, fun j => ?_⟩, fun i c => ?_⟩
  · simp only [MoulinMajority.Sealed.Keys.Said.up, (fin i c).2.1, ag i c] at e; cases e; exact ⟨hM, rfl, Nat.lt_succ_self _⟩
  · simp only [MoulinMajority.Sealed.Keys.Said.up, (fin i c).2.2.1]; cases u i <;> rfl
  · rw [went.held]; split_ifs with c
    exacts [⟨(hs i).1, by dsimp only; rw [if_pos c, ← (hs i).2.1, rg i c], fun q u => (update_of_ne u.ne' ..).trans ((hs i).2.2 q u)⟩, by dsimp only; rw [if_neg c, List.append_nil]; exact hs i]
  · split_ifs with c d
    · exact absurd d (by have := (sd j c).pos; omega)
    · have := (fin j c).1
      rwa [h₁] at this
    · exact ⟨congrArg (·.word) (off j c), (out j c).1, if_neg (by rw [(out j c).2]; exact notMem_empty _)⟩
  · simp only [MoulinMajority.Sealed.Keys.Said.up, (fin i c).2.1, ag i c]; rfl
end MoulinMajority.Adaptive.Sealed.Keys.Witness
