import MoulinMajority.Sealed.Adaptive.Moves.Witness.Rounds
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Tidy
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Keys
/-! # The turns of a key run, with the machines that the network has taken -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem} {o : Tables G} {i j : Party G} {h x : Party G → Dig} {t : Task G} {y : List Bytes} {p d n : ℕ} {rid th : Dig}
  {g : (z : Ora) → z.Ans} {A : Table G} {v u : Party G → Vals} {key : KeyInfo} {b : ℕ → Party G → Message G} {P : ℕ → Party G → Memory G → Prop}
  {mac : Party G → Party G → Dig → Tagged → Mac} {mark : Party G → Party G → Dig → Mark} {z z' : Both T K G} {M : Task G → Dig → Prop} {name : Bytes}
  {st : Party G → Store G} {κ : Party G → Ring G} {N : Party G → List (Bytes × Record G)}

theorem under_under (s : Stream) (m : Bytes) : under s (under s m) = m := by
  refine List.ext_getElem (by simp [under]) fun k _ _ => Fin.ext ?_
  simp only [under, List.getElem_mapIdx, Fin.xor_val_of_two_pow (w := 8), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
theorem runs_looks (f : α → Octets G β) {γ : Type} (e : β → γ) (l : List α) : runs o (l.mapM fun a => e <$> look T K (f a)) z = (l.map fun a => e (eval o (f a)), z) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, runs_then o (a := e (eval o (f a))) (z' := z) (by rw [runs_map, runs_look]), runs_then o ih]; rfl
theorem step_fed {e : Machine G} {s s' : Seat G} (hs : e.2.procs p = some s) (ar : e.2.armed = []) {c x w z} (rd : s.reads (gear K G) i (.reply c) = pure x)
    (tk : eval (answers T K o i e.1) (s.take (gear K G) i [] x) = some (w, s', z)) (dp : s'.proc.depth ≠ 0) :
    stepAt T K o i e (.inr (.feed p (.reply c))) = (let e' := Desk.put e.2 p { s' with proc.age := s.proc.age + 1 } z
      { word := printed i (formOf (gear K G)) (e'.face p (.reply c)) (e'.byPlace i p w), mark := some (s'.proc.t, s'.proc.rid, s.proc.age),
        stored := z.map (·.1), name := z.elim [] fun _ => List.ofFn s'.proc.th }, e.1, Desk.put e.2 p { s' with proc.age := s.proc.age + 1 } z) := by
  rw [step_feed, feed_at hs ar rd tk dp]
variable (o t) in
/-- The hashes of the private parts. -/
def rowOf (own : Party G → Bytes) : List Dig := (placed t (everyone t)).map fun i => lead o 64 (xofIn "private" [own i])
theorem row_at (hG : Ready G) (k : Kind t) (own : Party G → Bytes) : (rowOf o t own).length = #(everyone t) ∧
    ∀ i ∈ everyone t, (rowOf o t own).getD ((placed t (everyone t)).idxOf i) 0 = lead o 64 (xofIn "private" [own i]) := by
  refine ⟨(List.length_map ..).trans (places_le hG k).1, fun i m => ?_⟩
  have m' := ((places_le hG k).2.2.2 i).2 m
  rw [rowOf, List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem m'), List.getElem_map, List.getElem_idxOf]
theorem runs_replying (tk : z.Taken) {s : Finset (Party G)} {common own} {w : Words G} {e}
    (step : ∀ i ∈ s, stepAt T K o i (z.held i) (.inr (.feed p (.reply (le 4 common.length ++ common ++ own i ++ (rowOf o t own).flatMap List.ofFn)))) = (w i, e i)) (off : ∀ i ∉ s, w i = {}) :
    ∃ z', runs o (replying T K p t s th common own) z = ((lead o 64 (hashIn "view" [List.ofFn th, common, (rowOf o t own).flatMap List.ofFn]), w), z') ∧
      Went s (fun i => .feed p (.reply (le 4 common.length ++ common ++ own i ++ (rowOf o t own).flatMap List.ofFn))) w e z z' := by
  obtain ⟨z', r, went⟩ := runs_toEach (o := o) tk step off
  refine ⟨z', ?_, went⟩
  have row : (((placed t (everyone t)).map fun i => Stream.read (eval o (fn (xofIn "private" [own i]) : Octets G _)) 0 64).flatten) = (rowOf o t own).flatMap List.ofFn := by
    rw [rowOf, List.flatMap_map, List.flatMap_def]; exact congrArg _ (List.map_congr_left fun i _ => lead_read ..)
  unfold replying
  rw [runs_then o (a := (rowOf o t own).flatMap List.ofFn) (z' := z) (by rw [runs_map]; erw [runs_looks (β := Stream) (fun i => fn (xofIn "private" [own i])) (·.read 0 64)]; rw [← row]), runs_then o (runs_look ..), runs_then o r, lead_hash]; rfl

variable (T K o h x t y rid g A v key u b P mac mark name st κ N) in
/-- The premises of a run on the task t with the parts y, from the stores st, the records N and the names κ. -/
structure Scene : Prop where
  (ready : Ready G) (even : T.Even K) (apart : Apart T K o x) (parts : Parts T K o x t y name) (course : Course t rid g A v key u b P) (ora : ∀ z, o (.inl z) = g z)
  hears : ∀ i ∈ everyone t, Hears o i t rid A mac mark (ringAfter K o i h x t y (κ i)) (answers T K o i (started K o i h x t y (st i)))
  rid : rid = lead o 64 (hashIn "rid" (y ++ (placed t (everyone t)).map fun i => List.ofFn (nonceOf T K o i t y (st i))))
  store : ∀ i, (st i).2.pk = keysOf K x
  new : ∀ i, (κ i).new = t.receivers
  hold : ∀ i, ∀ key ∈ keyIn t, i ∈ t.parties → ∃ κ₀ : Ring G, (N i).lookup name = some (key, v i, κ₀) ∧ κ₀.of = (κ i).of
  bare : ∀ i, keyIn t = none ∨ i ∉ t.parties → v i = 0 ∧ (κ i).of = fun _ => none
variable (o t b mark) in
/-- The word w of party i holds its message after d replies with the tags τ. -/
def Says (d : ℕ) (th : Dig) (i : Party G) (w : Said G) (τ : Party G → Mac) : Prop := let s := tagging t d
  if d = 1 then bytesIn w = body (linkAt t 1 i) (b 1 i) [] τ else (∀ j ∈ s.erase i, block 48 (bytesIn w) (((placed t s).filter (· ≠ i)).idxOf j) = mark i j th) ∧
    (bytesIn w).drop ((if i ∈ tagging t (d + 1) then 48 else 112) * (#s - 1)) = under (o (.inr (.inl (xofIn "view stream"
      [List.ofFn (total ((others s i).map (mark · i th))), List.ofFn th, le 2 (number t.receivers i)])))) (List.replicate 48 0 ++ body (linkAt t d i) (b d i) [] τ)
variable (T K o h x t y st) in
def firstWords (name : Bytes) (i : Party G) : Said G := if i ∈ everyone t then
  { word := .nonce (nonceOf T K o i t y (st i)), cts := (placed t (mates i t)).map fun j => (capsule K t o h x y i j).1, trusts := if i ∈ t.parties then none else (keyIn t).map (name, ·) } else {}
variable (o h x t y rid v key u b P mac mark name st κ N p M) in
/-- The state before turn n, where name' is the name of the new sharing. -/
structure Stage (name' : Bytes) (n : ℕ) (z : Both T K G) (r : Round G) : Prop where
  tidy : Tidy M rid (n - 1) z
  store : ∀ i, (z.held i).1 = (if 1 ≤ n ∧ i ∈ everyone t then started K o i h x t y (st i) else st i) ∧ ∀ q, p < q → (z.held i).2.procs q = none
  named : ∀ i, (z.held i).2.named = N i ++ if lastOf t < n ∧ i ∈ tagging t (lastOf t) then [(name', key, u i, ringKept key.committee (ringAfter K o i h x t y (κ i)))] else []
  zero : n = 0 → (∀ i, (z.held i).2.procs p = none) ∧ ∀ k ∈ keyIn t, Filed z.w name k
  one : n = 1 → r.2 = firstWords T K o h x t y st name ∧ ∀ i ∈ everyone t, (z.held i).2.procs p = some (seatZero T K o i h x t y (st i) (v i) (κ i))
  now : 2 ≤ n → n ≤ lastOf t + 1 → ∃ τ : Party G → Party G → Mac, ∀ i ∈ tagging t (n - 1), (∃ s, (z.held i).2.procs p = some s ∧ Sits t rid P (v i) (ringAfter K o i h x t y (κ i)) (n - 1) r.1 i s) ∧
    Says o t b mark (n - 1) r.1 i (r.2 i) (τ i) ∧ Tags K t b mac (n - 1) r.1 i (τ i)
  stored : n = lastOf t + 1 → name' = List.ofFn r.1 ∧ ∀ i, (r.2 i).stored = if i ∈ tagging t (lastOf t) then some key else none
  began : 1 ≤ n → ∀ i ∈ t.receivers, ¬ z.w.log.Corrupt i → ∃ c w, .step i 0 c w [] ∈ z.w.log.events ∧ w.trusts = (keyIn t).map (name, ·)
  ended : n = lastOf t + 2 → ∀ i ∈ tagging t (lastOf t), ¬ z.w.log.Corrupt i → ∃ c w k, .step i 0 c w [] ∈ z.w.log.events ∧ w.word = .octets [1] ∧ w.mark = some (t, rid, k)
  gone : t matches .reshare .. → Gone t rid n z
theorem Stage.fell {name' r F} (s : Stage o h x t y p rid v u key b P mac mark M name st κ N name' n z r) (w : Fell F z z') (sub : z.w.log.events <:+ z'.w.log.events) :
    Stage o h x t y p rid v u key b P mac mark M name st κ N name' n z' r :=
  ⟨s.tidy.fell w sub, fun i => w.held i ▸ s.store i, fun i => w.held i ▸ s.named i,
    fun e => ⟨fun i => w.held i ▸ (s.zero e).1 i, fun k m => let ⟨_, _, _, _, _, a, c⟩ := (s.zero e).2 k m; ⟨_, _, _, _, _, w.step.2 a, c⟩⟩,
    fun e => ⟨(s.one e).1, fun i m => w.held i ▸ (s.one e).2 i m⟩, fun e e' => let ⟨τ, a⟩ := s.now e e'; ⟨τ, fun i m => w.held i ▸ a i m⟩, s.stored,
    fun e i m c => let ⟨_, _, a, q⟩ := s.began e i m fun v => c ((w.corrupt i).2 (.inl v)); ⟨_, _, w.step.2 a, q⟩,
    fun e i m c => let ⟨_, _, _, a, q⟩ := s.ended e i m fun v => c ((w.corrupt i).2 (.inl v)); ⟨_, _, _, w.step.2 a, q⟩, fun e => (s.gone e).fell w sub⟩
theorem last_pos (t : Task G) : 6 ≤ lastOf t := by cases t <;> simp [lastOf]
theorem tag_last (k : Kind t) : tagging t (lastOf t + 1) = tagging t (lastOf t) := by obtain rfl | ⟨_, -, rfl⟩ := k <;> rfl
theorem tag_le (k : Kind t) {d d' : ℕ} (e : d ≤ d') : tagging t d' ⊆ tagging t d := by
  induction e with
  | refl => exact subset_rfl
  | step _ ih => exact (tagging_sub k).1.trans ih
theorem apart_new (k : Kind t) (m : i ∈ t.receivers) : i ∉ t.parties := by
  obtain rfl | ⟨_, -, rfl⟩ := k
  exacts [absurd m (notMem_empty _), fun u => old_new u m]
theorem Scene.kind (S : Scene T K o h x t y rid g A v u key b P mac mark name st κ N) : Kind t := (parts_short S.ready S.parts).1

/-- Turn 0. -/
theorem Stage.start (S : Scene T K o h x t y rid g A v u key b P mac mark name st κ N) (hedge : ∀ i, (st i).1.2 = h i) {name' r} (s : Stage o h x t y p rid v u key b P mac mark M name st κ N name' 0 z r) :
    ∃ r' z', runs o (turn T K p t y 0 r) z = (r', z') ∧ Calmly z z' ∧ Stage o h x t y p rid v u key b P mac mark M name st κ N name' 1 z' r' := by
  have six := last_pos t
  have e₁ (i) : (z.held i).1 = st i := (s.store i).1.trans (if_neg fun v => by omega)
  have e₂ (i) : (z.held i).2.named = N i := (s.named i).trans (by rw [if_neg fun v => by omega, List.append_nil])
  obtain ⟨z', run, w⟩ := runs_toEach (o := o) (s := everyone t) (x := fun i => .open p (encode y) 0 0 (if i ∈ t.receivers then keyIn t else none)) (y := firstWords T K o h x t y st name)
    (d := fun i => (started K o i h x t y (st i), { (z.held i).2 with procs := update (z.held i).2.procs p (some (seatZero T K o i h x t y (st i) (v i) (κ i))) })) s.tidy.taken
    (fun i m => by
      rw [firstWords, if_pos m, ← e₁]
      exact step_open S.ready S.even S.apart S.parts m (e₁ i ▸ S.store i) (e₁ i ▸ hedge i) ((s.zero rfl).1 i) (S.new i) (e₂ i ▸ S.hold i) (S.bare i)) fun i m => if_neg m
  have sub := runs_grows run
  refine ⟨(0, firstWords T K o h x t y st name), z', by rw [turn, runs_map, run], w.calmly sub, s.tidy.went w sub le_rfl (fun i m c e => by rw [firstWords, if_pos m] at e; cases e)
    (fun i m => ⟨s.tidy.armed i, [], (List.append_nil _).symm, by rw [firstWords, if_pos m]; rfl, nofun⟩) fun i m c e => ?_, fun i => ?_, fun i => ?_, nofun,
    fun _ => ⟨rfl, fun i m => by rw [w.held, if_pos m]; exact update_self ..⟩, nofun, fun e => by omega, fun _ i m c => ?_, fun e => by omega,
    fun e => (s.gone e).went w sub (fun u => by omega) fun i m u => by rw [firstWords, if_pos m] at u; cases u⟩
  · rw [firstWords, if_pos m] at e
    dsimp only at e; split_ifs at e
    · cases e
    obtain ⟨k, a, rfl⟩ := Option.map_eq_some_iff.1 e
    exact (s.zero rfl).2 k a
  · rw [w.held]; by_cases m : i ∈ everyone t
    · rw [if_pos m, if_pos ⟨le_rfl, m⟩]; exact ⟨rfl, fun q u => (update_of_ne u.ne' ..).trans ((s.store i).2 q u)⟩
    · rw [if_neg m, if_neg fun v => m v.2]; exact ⟨e₁ i, (s.store i).2⟩
  · rw [w.held, if_neg (c := lastOf t < 1 ∧ _) fun v => by omega, List.append_nil]; split_ifs <;> exact e₂ i
  · have m' : i ∈ everyone t := mem_union_right _ m
    exact ⟨_, _, (w.events _).2 (.inr ⟨i, m', (w.corrupt i).not.1 c, rfl⟩), by rw [firstWords, if_pos m']; exact if_neg (apart_new S.kind m)⟩
theorem mates_swap' (k : Kind t) (mi : i ∈ everyone t) (m : j ∈ mates i t) : j ∈ everyone t ∧ i ∈ mates j t := by
  obtain rfl | ⟨_, -, rfl⟩ := k
  · have e : everyone (born G) = G.members 0 := union_empty _
    exact ⟨e ▸ mem_of_mem_erase m, mem_erase.2 ⟨(ne_of_mem_erase m).symm, (e ▸ mi : i ∈ G.members 0)⟩⟩
  · exact Pairs.mates_swap mi m
/-- A step of all parties of s that stores nothing new before the last reply but one. -/
theorem Stage.keeps {name' name'' r} (s : Stage o h x t y p rid v u key b P mac mark M name st κ N name' n z r) (pos : 1 ≤ n) {c w s₀} {a : Party G → Seat G} {q : Party G → Option (Record G)}
    (went : Went s₀ c w (fun i => ((z.held i).1, Desk.put (z.held i).2 p (a i) (q i))) z z') (sub : z.w.log.events <:+ z'.w.log.events) (hM : M t rid)
    (said : ∀ i ∈ s₀, (w i).mark = some (t, rid, n - 1) ∧ (w i).trusts = none ∧ (w i).stored = (q i).map (·.1) ∧ (w i).name = (q i).elim [] fun _ => List.ofFn (a i).proc.th)
    (named : ∀ i, (if lastOf t < n ∧ i ∈ tagging t (lastOf t) then [(name', key, u i, ringKept key.committee (ringAfter K o i h x t y (κ i)))] else []) ++
      (if i ∈ s₀ then ((q i).map (List.ofFn (a i).proc.th, ·)).toList else []) =
      if lastOf t < n + 1 ∧ i ∈ tagging t (lastOf t) then [(name'', key, u i, ringKept key.committee (ringAfter K o i h x t y (κ i)))] else []) :
    Tidy M rid n z' ∧ (∀ i, (z'.held i).1 = (if 1 ≤ n + 1 ∧ i ∈ everyone t then started K o i h x t y (st i) else st i) ∧ ∀ q, p < q → (z'.held i).2.procs q = none) ∧
      (∀ i, (z'.held i).2.named = N i ++ if lastOf t < n + 1 ∧ i ∈ tagging t (lastOf t) then [(name'', key, u i, ringKept key.committee (ringAfter K o i h x t y (κ i)))] else []) ∧
      ∀ i ∈ t.receivers, ¬ z'.w.log.Corrupt i → ∃ c w, .step i 0 c w [] ∈ z'.w.log.events ∧ w.trusts = (keyIn t).map (name, ·) := by
  refine ⟨s.tidy.went went sub (by omega) (fun i m c e => ?_) (fun i m => ⟨s.tidy.armed i, _, rfl, ?_, fun r e => ?_⟩) fun i m c e => ?_, fun i => ?_, fun i => ?_, fun i m c => ?_⟩
  · rw [(said i m).1] at e; cases e; exact ⟨hM, rfl, by omega⟩
  · rw [(said i m).2.2.1]; cases q i <;> rfl
  · rw [(said i m).2.2.2]; revert e; cases q i
    exacts [nofun, fun e => by rw [List.mem_singleton.1 e]; rfl]
  · rw [(said i m).2.1] at e; cases e
  · have := s.store i
    simp only [pos, true_and, Nat.le_add_left] at this ⊢
    rw [went.held]; split_ifs at this ⊢ <;> first | exact this | exact ⟨this.1, fun q u => (update_of_ne u.ne' ..).trans (this.2 q u)⟩
  · rw [← named, ← List.append_assoc, ← s.named, went.held]; split_ifs
    exacts [rfl, (List.append_nil _).symm]
  · obtain ⟨_, _, a, e⟩ := s.began pos i m ((went.corrupt i).not.1 c)
    exact ⟨_, _, (went.events _).2 (.inl a), e⟩
/-- Turn 1. -/
theorem Stage.greet (S : Scene T K o h x t y rid g A v u key b P mac mark name st κ N) (hM : M t rid) {name' r} (s : Stage o h x t y p rid v u key b P mac mark M name st κ N name' 1 z r) :
    ∃ r' z', runs o (turn T K p t y 1 r) z = (r', z') ∧ Calmly z z' ∧ Stage o h x t y p rid v u key b P mac mark M name st κ N name' 2 z' r' := by
  have six := last_pos t
  have k := S.kind
  have pl := places_le S.ready k
  obtain ⟨th₀, w₀⟩ := r
  obtain rfl : w₀ = _ := (s.one rfl).1
  let ν (i : Party G) := nonceOf T K o i t y (st i)
  let w₀ := firstWords T K o h x t y st name
  have us : ((placed t (everyone t)).map fun i => bytesIn (w₀ i)) = (placed t (everyone t)).map fun i => List.ofFn (ν i) :=
    List.map_congr_left fun i m => by simp only [w₀, firstWords, if_pos ((pl.2.2.2 i).1 m)]; rfl
  let common := ((placed t (everyone t)).map fun i => List.ofFn (ν i)).flatten
  let own (i : Party G) := (fieldsAt t 0).flatMap fun f => (f.sources t i).flatMap fun j => List.ofFn (sentTo t w₀ i j)
  let th := lead o 64 (hashIn "view" [List.ofFn rid, common, (rowOf o t own).flatMap List.ofFn])
  have step (i) (m : i ∈ everyone t) : ∃ a w, stepAt T K o i (z.held i) (.inr (.feed p (.reply (le 4 common.length ++ common ++ own i ++ (rowOf o t own).flatMap List.ofFn)))) =
      (w, (z.held i).1, Desk.put (z.held i).2 p a none) ∧ Sits t rid P (v i) (ringAfter K o i h x t y (κ i)) 1 th i a ∧ bytesIn w = body (linkAt t 1 i) (b 1 i) [] 0 ∧
      w.mark = some (t, rid, 0) ∧ w.trusts = none ∧ w.stored = none ∧ w.name = [] ∧ ∃ m, w.word = .octets m := by
    have e₁ : (z.held i).1 = started K o i h x t y (st i) := (s.store i).1.trans (if_pos ⟨le_rfl, m⟩)
    obtain ⟨l₁, l₂, ν', cts, list, rd, c₁, c₂, c₃, c₄, c₅, c₆⟩ := reads_first (K := K) S.ready k (a := seatZero T K o i h x t y (st i) (v i) (κ i)) rfl rfl m ν (sentTo t w₀ i) (row_at S.ready k own).1
    obtain ⟨a, tk, si⟩ := greet_take (T := T) (st := st i) (th := th) (ν := ν') S.ready k S.course m (hashes _) (S.hears i m) (parts_short S.ready S.parts).2
      ((context_at S.ready S.even S.parts (s := started K o i h x t y (st i)) (S.store i)).trans (by obtain rfl | ⟨_, -, rfl⟩ := k <;> rfl)) c₁
      (fun j mj => (c₃ j mj).trans (by
        obtain ⟨a, c⟩ := mates_swap' k m mj
        simp only [sentTo, w₀, firstWords, if_pos a]
        exact (zip_look ..).trans (if_pos (mem_placed.2 c)))) (c₅ ▸ c₆) (c₆.trans ((row_at S.ready k own).2 i m)) (by omega) (c₂ i m) (c₄ ▸ by omega) (c₅ ▸ (row_at S.ready k own).1.trans_le pl.2.1)
      (S.rid.trans (by rw [List.map_map]; exact congrArg (fun l => lead o 64 (hashIn "rid" (y ++ l))) (List.map_congr_left fun j mj => congrArg List.ofFn (c₂ j ((pl.2.2.2 j).1 mj)).symm)))
      (by rw [c₄, c₅])
    have dp := si.depth S.course
    obtain ⟨-, -, -, f₁, f₂, f₃, -⟩ := S.course.shows _ _ _ si.mem
    refine ⟨_, _, step_fed ((s.one rfl).2 i m) (s.tidy.armed i) rd (e₁ ▸ tk) (by rw [show a.proc.depth = 1 from dp]; decide), si, ?_, by rw [← si.task, ← si.rid]; rfl, rfl, rfl, rfl, _, rfl⟩
    simp only [Desk.put, Desk.face, update_self, Option.elim, Desk.byPlace, printed, bytesIn]
    exact dealt_body (K := K) k f₁ f₂ f₃ _
  have : Nonempty (Seat G) := ⟨⟨{ t := t, source := (0, 0), nonce := 0 }, ⟨fun _ => none, ∅⟩, 0, 0⟩⟩
  have : Nonempty (Said G) := ⟨{}⟩
  choose! a w e si wd mk tr sd nm oc using step
  obtain ⟨z', run, went⟩ := runs_replying (th := rid) (w := fun i => if i ∈ everyone t then w i else {}) (e := fun i => ((z.held i).1, Desk.put (z.held i).2 p (a i) none)) s.tidy.taken
    (fun i m => by rw [if_pos m]; exact e i m) fun i m => if_neg m
  have sub := runs_grows run
  obtain ⟨k₁, k₂, k₃, k₄⟩ := s.keeps (name'' := name') (q := fun _ => none) le_rfl went sub hM (fun i m => by rw [if_pos m]; exact ⟨mk i m, tr i m, sd i m, nm i m⟩) fun i => by
    rw [if_neg fun v => by omega, if_neg (c := lastOf t < 1 + 1 ∧ _) fun v => by omega]; split_ifs <;> rfl
  refine ⟨(th, fun i => if i ∈ everyone t then w i else {}), z', ?_, went.calmly sub, k₁, k₂, k₃, nofun, nofun, fun _ _ => ⟨0, fun i m => ?_⟩, fun e => by omega, fun _ => k₄, fun e => by omega,
    fun e => (s.gone e).went went sub (fun _ _ i m => ⟨m, by rw [if_pos m]; exact ⟨mk i m, oc i m⟩⟩) fun i m u => by rw [if_pos m, sd i m] at u; cases u⟩
  · rw [turn, greeting, runs_then o (runs_look ..)]
    dsimp only
    rw [us, show eval o (fn (hashIn "rid" (y ++ (placed t (everyone t)).map fun i => List.ofFn (ν i))) : Octets G _) = rid from (lead_hash ..).symm.trans S.rid.symm]
    exact run
  · have m' := (tagging_sub k).2.1 m
    exact ⟨⟨a i, by rw [went.held, if_pos m']; exact update_self .., si i m'⟩, by rw [Says, if_pos rfl]; dsimp only; rw [if_pos m']; exact wd i m',
      fun c => absurd ((echo_sub (d := 1) S.ready k).2 ▸ c) (notMem_empty _)⟩
/-- The network opens the words that follow d replies. -/
theorem opened_at (k : Kind t) {r : Round G} {τ : Party G → Party G → Mac} (pos : 1 ≤ d) (said : ∀ i ∈ tagging t d, Says o t b mark d r.1 i (r.2 i) (τ i)) (m : i ∈ tagging t d) :
    (d ≠ 1 → sumIn t d r.2 i = total ((others (tagging t d) i).map (mark · i r.1))) ∧ eval o (opened t d r i) = body (linkAt t d i) (b d i) [] (τ i) := by
  have sum (c : d ≠ 1) : sumIn t d r.2 i = total ((others (tagging t d) i).map (mark · i r.1)) := congrArg total (List.map_congr_left fun j mj => by
    obtain ⟨ne, mj⟩ := mem_erase.1 ((mem_sort _).1 mj)
    exact ((if_neg c).mp (said j mj)).1 i (mem_erase.2 ⟨ne.symm, m⟩))
  refine ⟨sum, ?_⟩
  unfold opened
  by_cases c : d = 1
  · rw [if_pos c]; subst c; have := said i m; rwa [Says, if_pos rfl] at this
  · rw [if_neg c, sum c, ((if_neg c).mp (said i m)).2]
    refine (eval_map ..).trans ?_
    erw [under_under]
    dsimp only
    rw [if_pos (List.take_left' List.length_replicate), List.drop_left' List.length_replicate]
/-- A later turn. -/
theorem Stage.later (S : Scene T K o h x t y rid g A v u key b P mac mark name st κ N) (hM : M t rid) {name' r} (pos : 1 ≤ d) (le' : d ≤ lastOf t)
    (s : Stage o h x t y p rid v u key b P mac mark M name st κ N name' (d + 1) z r) :
    ∃ r' z' name'', runs o (turn T K p t y (d + 1) r) z = (r', z') ∧ Calmly z z' ∧ Stage o h x t y p rid v u key b P mac mark M name st κ N name'' (d + 2) z' r' ∧ (d = lastOf t → name'' = name') := by
  have k := S.kind
  have pl := places_le S.ready k
  obtain ⟨τ, now⟩ := s.now (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at now
  let m := fun j => eval o (opened t d r j)
  have op (i) (mi : i ∈ tagging t d) := opened_at k pos (fun i u => (now i u).2.1) mi
  obtain ⟨rc, ro⟩ := routes S.ready k pos le' (m := m) (τ := τ) (fun j mj => (op j mj).2) (S.course.coded d)
  let common := commonOf t d (b d)
  let own (i : Party G) := privateOf t d (b d) τ i ++ if d = 1 then [] else List.ofFn (sumIn t d r.2 i)
  let th := lead o 64 (hashIn "view" [List.ofFn r.1, common, (rowOf o t own).flatMap List.ofFn])
  let q (i : Party G) : Option (Record G) := if d + 1 = lastOf t then some (key, u i, ringKept key.committee (ringAfter K o i h x t y (κ i))) else none
  have step (i) (mi : i ∈ tagging t (d + 1)) : ∃ a w τ', stepAt T K o i (z.held i) (.inr (.feed p (.reply (le 4 common.length ++ common ++ own i ++ (rowOf o t own).flatMap List.ofFn)))) =
      (w, (z.held i).1, Desk.put (z.held i).2 p a (q i)) ∧ (w.mark = some (t, rid, d) ∧ w.trusts = none ∧ w.stored = (q i).map (·.1) ∧ w.name = (q i).elim [] fun _ => List.ofFn a.proc.th) ∧
      (d = lastOf t → w.word = .octets [1]) ∧ (d < lastOf t → Sits t rid P (v i) (ringAfter K o i h x t y (κ i)) (d + 1) th i a ∧ Says o t b mark (d + 1) th i w τ' ∧ Tags K t b mac (d + 1) th i τ' ∧ ∃ m, w.word = .octets m) := by
    have mi' := (tagging_sub k).1 mi
    have mi'' := (tagging_sub k).2.1 mi
    have e₁ : (z.held i).1 = started K o i h x t y (st i) := (s.store i).1.trans (if_pos ⟨by omega, mi''⟩)
    obtain ⟨⟨a, ha, si⟩, -, -⟩ := now i mi'
    have dp := si.depth S.course
    obtain ⟨l₁, l₂⟩ := sizes (d := d) (b := b d) (τ := τ) (i := i) S.ready k
    obtain ⟨r', τ', list, rd, fit, tg, c₄, c₅, c₆⟩ := reads_later (K := K) (τ := τ) S.ready k pos le' si.task dp mi (S.course.shows _ _ _ si.mem).2.2.1 (sumIn t d r.2 i) (row_at S.ready k own).1
    have sm : (if d = 1 then none else some (sumIn t d r.2 i)) = if d = 1 then none else some (total ((others (tagging t d) i).map (mark · i r.1))) :=
      ite_congr rfl (fun _ => rfl) fun c => congrArg some ((op i mi').1 c)
    rw [sm] at rd
    obtain ⟨fin, go⟩ := reply_take (th' := th) (own := own i) (τ := τ') (list := list) S.ready k S.course S.ora pos le' mi (hashes _) (S.hears i mi'') si fit
      (fun j mj => (tg j mj).trans ((now j ((echo_sub S.ready k).1 (mem_of_mem_erase mj))).2.2 (mem_of_mem_erase mj) i (mem_erase.2 ⟨(ne_of_mem_erase mj).symm, mi''⟩)))
      (c₆.trans ((row_at S.ready k own).2 i mi'')) (by simp only [own, List.length_append]; split_ifs <;> simp only [List.length_nil, List.length_ofFn] <;> omega) (c₄ ▸ by omega)
      (c₅ ▸ (row_at S.ready k own).1.trans_le pl.2.1) (by rw [c₄, c₅])
    rcases le'.eq_or_lt with c | c
    · have qn : q i = none := if_neg (by omega)
      rw [qn]
      exact ⟨_, _, 0, step_fed ha (s.tidy.armed i) rd (e₁ ▸ fin c) (by rw [show ({ a with proc.live := false } : Seat G).proc.depth = d from dp]; omega),
        ⟨by rw [← si.task, ← si.rid, ← si.age], rfl, rfl, rfl⟩, fun _ => rfl, fun c' => by omega⟩
    · obtain ⟨a', τ'', hs, tk, len, tg', si'⟩ := go c
      have dp' : a'.proc.depth = d + 1 := si'.depth S.course
      refine ⟨_, _, τ'', step_fed ha (s.tidy.armed i) rd (e₁ ▸ tk) (by omega), ⟨by rw [← si'.task, ← si'.rid, ← si.age], rfl, rfl, rfl⟩, fun c' => by omega, fun _ => ?_⟩
      obtain ⟨w, pr, w₁, w₂⟩ := word_cut (K := K) (e := Desk.put (z.held i).2 p { a' with proc.age := a.proc.age + 1 } (q i)) (p := p) S.ready k (update_self ..) si'.task dp' mi (mark i · th) len _ _
      refine ⟨si.age ▸ si', ?_, tg', w, pr⟩
      refine (if_neg (by omega)).mpr ?_
      simp only [bytesIn]
      erw [pr]
      refine ⟨w₁, Eq.trans ?_ w₂⟩
      by_cases c' : i ∈ tagging t (d + 2) <;> simp [c']
  have : Nonempty (Seat G) := ⟨⟨{ t := t, source := (0, 0), nonce := 0 }, ⟨fun _ => none, ∅⟩, 0, 0⟩⟩
  have : Nonempty (Said G) := ⟨{}⟩
  choose! a w τ' e said fin go using step
  obtain ⟨z', run, went⟩ := runs_replying (th := r.1) (w := fun i => if i ∈ tagging t (d + 1) then w i else {}) (e := fun i => ((z.held i).1, Desk.put (z.held i).2 p (a i) (q i))) s.tidy.taken
    (fun i m => by rw [if_pos m]; exact e i m) fun i m => if_neg m
  have sub := runs_grows run
  obtain ⟨k₁, k₂, k₃, k₄⟩ := s.keeps (name'' := if d + 1 = lastOf t then List.ofFn th else name') (q := q) (by omega) went sub hM (fun i m => by rw [if_pos m]; exact said i m) fun i => by
    by_cases c : d + 1 = lastOf t
    · rw [if_neg fun v => by omega, if_pos c, List.nil_append, ← c]
      by_cases mi : i ∈ tagging t (d + 1)
      · rw [if_pos mi, if_pos ⟨by omega, mi⟩, ((go i mi (by omega)).1).th]; simp only [q, if_pos c]; rfl
      · rw [if_neg mi, if_neg fun v => mi v.2]
    · simp only [q, if_neg c, Option.map_none, Option.toList_none, ite_self, List.append_nil]
      exact ite_congr (propext (and_congr_left fun _ => by omega)) (fun _ => rfl) fun _ => rfl
  refine ⟨(th, fun i => if i ∈ tagging t (d + 1) then w i else {}), z', _, ?_, went.calmly sub, ⟨k₁, k₂, k₃, nofun, fun e => by omega, fun _ c => ⟨τ', fun i m => ?_⟩, fun c => ⟨if_pos (Nat.succ_injective c), fun i => ?_⟩, fun _ => k₄, fun c i m up => ?_,
    fun c => (s.gone c).went went sub (fun _ five i m => ?_) fun i m st => ?_⟩, fun c => if_neg (by omega)⟩
  · obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [turn, runs_then o (runs_look ..), eval_each]
    swap; · exact Nat.succ_ne_zero _
    simp only [m] at rc ro
    simp only [rc, ro]
    exact run
  · obtain ⟨a₁, a₂, a₃, -⟩ := go i m (by omega)
    exact ⟨⟨a i, by rw [went.held, if_pos (by exact m)]; exact update_self .., a₁⟩, by dsimp only; rw [if_pos (by exact m)]; exact a₂, a₃⟩
  · have c : d + 1 = lastOf t := by omega
    dsimp only; rw [← c]; split_ifs with mi
    exacts [(said i mi).2.2.1.trans (by simp only [q, if_pos c]; rfl), rfl]
  · have c : d = lastOf t := by omega
    have mi : i ∈ tagging t (d + 1) := by rw [c, tag_last k]; exact m
    exact ⟨_, _, d, (went.events _).2 (.inr ⟨i, mi, (went.corrupt i).not.1 up, rfl⟩), by rw [if_pos mi]; exact fin i mi c, by rw [if_pos mi]; exact (said i mi).1⟩
  · have mi : i ∈ tagging t (d + 1) := ((tagging_sub k).2.2 five).symm ▸ m
    have := last_pos t
    exact ⟨mi, by rw [if_pos mi]; exact ⟨(said i mi).1, (go i mi (by omega)).2.2.2⟩⟩
  · rw [if_pos m] at st ⊢
    rw [(said i m).2.2.1, Option.isSome_map] at st
    have six : d + 1 = lastOf t := by_contra fun v => by simp only [q, if_neg v] at st; cases st
    obtain rfl | ⟨_, -, rfl⟩ := k
    · cases c
    · exact ⟨six.ge, (said i m).1, by rw [six] at m; exact m⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
