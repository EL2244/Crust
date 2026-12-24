import MoulinMajority.Sealed.Adaptive.Keys.Witness.Stores
/-! # The first three rounds of a key generation at any table -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sealed.Seen (needsAt markAt dueAt tagsAt)
open MoulinMajority.Sealed.Keys.Seen (wishes inner Carry)
variable {G : Setup} {o : Tables G} {W : Gear G} {dec : Bytes → Inner G} {K : Party G × Party G → Dig} {h x : Party G → Dig} {i j : Party G} {z z' : Both W} {rid th th' : Dig}
  {S : Finset (Party G)}

/-! ## The messages of rounds 2 and 3 -/
def second (i : Party G) : MoulinMajority.Outgoing (Old G) (MoulinMajority.PartyState (Old G)) := { body := fun o => { deal := fun b => (born₀ G).plan.entry (born₀ G) i o b } }
def third (i : Party G) : MoulinMajority.Outgoing (Old G) (MoulinMajority.PartyState (Old G)) := { echo := (born₀ G).parties, body := fun o =>
  { sum := o.padded (born₀ G) i 3 (born₀ G).plan.signs fun n => (born₀ G).plan.eval (born₀ G) i o (MoulinMajority.cell false n) ^ 2
    toCoordinator := (born₀ G).plan.roundingMessage (born₀ G) i o } }
def engine (i : Party G) : MoulinMajority.PreCommit (Old G) (MoulinMajority.PrepResult (Old G)) := (born₀ G).plan.engine (born₀ G) i
theorem first_two (i : Party G) : ∃ K₀, (born₀ G).plan.party (born₀ G) i = .send {} K₀ ∧ K₀ {} 0 = .send (second i) fun _ _ => engine i := ⟨_, rfl, rfl⟩
theorem engine_sends (i : Party G) : ∃ k, engine i = .send (third i) k := ⟨_, rfl⟩
/-- The memory after the deal, for the streams T. -/
def dealtAt (T : MoulinMajority.Table (Old G)) (i : Party G) : MoulinMajority.Sessions.Memory (Old G) := { batch := some (MoulinMajority.Sealed.Seen.dealt (born₀ G) T i (second i) fun _ _ => engine i) }
def holding' (T : MoulinMajority.Table (Old G)) (i : Party G) (part : Bool → Party G → Vals) : MoulinMajority.PartyState (Old G) := ⟨fun j => (T i j, T j i), part, 0⟩
/-- The memory after round 3, for the values u. -/
def Thirded (i : Party G) (u : MoulinMajority.PartyState (Old G)) (m : MoulinMajority.Sessions.Memory (Old G)) : Prop :=
  ∃ a, m = { batch := some a } ∧ a.own = u ∧ a.log.head? = some (third i, (third i).body u) ∧ a.wait.isSome
theorem deal_reply (hG : Ready G) (O : MoulinMajority.Sealed.Keys.Seen.Tables (Old G)) (T) {r : MoulinMajority.Broadcast (Old G)} (hr : r.list i = 0) (part v) : let u := holding' T i part
    ∃ m, Thirded i u m ∧ MoulinMajority.Sealed.Keys.Slim ((third i).body u) ∧ eval (needsAt (inner O) i (MoulinMajority.Sealed.Keys.Seen.bare _ i) rid th th')
      (MoulinMajority.Sealed.Keys.replied i (born₀ G) (dealtAt T i) v rid 0 r part 0) = ((.sent ((third i).body u), tagsAt (inner O) 0 th' (fun _ => (born₀ G).parties) (fun _ => (third i).body u) i), m, none) := by
  intro u
  obtain ⟨k, e⟩ := engine_sends i
  have slim := MoulinMajority.Sealed.Keys.each_mono (MoulinMajority.Sealed.each_engine (born₀ G) i _ (MoulinMajority.planned _ (tie_ok.1 hG.1) _ (born_ok hG) rfl) (Nat.zero_le 64))
    fun _ => MoulinMajority.Sealed.Keys.slim_of_narrow
  have := (MoulinMajority.Sealed.Keys.Seen.early_step (o := O) (i := i) (t := born₀ G) (m := dealtAt T i) (v := v) (w := 0) (rid := rid) (th := th) (th' := th') (y := r) (handed := part) (E := fun _ => ∅)
    (b := fun _ => (second i).body (holding' T i 0)) rfl rfl ⟨rfl, rfl⟩ rfl rfl hr nofun (u := u) rfl).1 _ _ e
  rw [show (fun j => tagsAt (inner O) 0 th (fun _ => ∅) (fun _ => (second i).body (holding' T i 0)) j i) = 0 from funext fun j => congrFun (if_neg (notMem_empty _)) i] at this
  dsimp only at this
  rw [MoulinMajority.Sealed.Seen.sent (i := i) MoulinMajority.Sealed.Keys.Seen.keyed_bare false (by rfl) (E := fun _ => (born₀ G).parties) (b := fun _ => (third i).body u) rfl (by rfl)] at this
  exact ⟨_, ⟨_, rfl, rfl, rfl, rfl⟩, (show MoulinMajority.Sealed.Each _ (engine i) from slim).1 u, this⟩
theorem Thirded.sent {u p} {a : MoulinMajority.Sealed.Keys.Seat (Old G)} {w : Config (layered W)} (m : Thirded i u a.proc.memory) (e : (w.state i).2.procs p = some a.up) :
    Sent w i p ((third i).body u).up := by
  obtain ⟨b, e', -, l, -⟩ := m
  exact ⟨_, e, upBatch b, congrArg (fun m => (upMemory m).batch) e', by simp only [upBatch, MoulinMajority.Run.up, List.head?_map, l]; rfl⟩

/-! ## The rounds -/
theorem plain (t : z.Taken) (c : ∀ i, ¬ z.w.log.Corrupt i) : z = ⟨fun _ => none, z.w⟩ :=
  congrArg (Both.mk · z.w) (funext fun i => Option.not_isSome_iff_eq_none.1 fun u => c i ((t i).2 u))
theorem fell_one (t : z.Taken) (c : ¬ z.w.log.Corrupt j) : Fell (· = j) z (z.fell j) := by
  refine ⟨fun i => ?_, fun _ => held_fell fun v => c ((t j).2 v), rfl, rfl, fun _ _ => rfl, fun e => by simp only [Both.fell, Log.add, List.mem_cons, exists_eq_left]; exact or_comm⟩
  by_cases v : i = j
  · subst v; simp [Both.fell, Log.Corrupt, Log.add]
  · simpa [Both.fell, Log.Corrupt, Log.add, v] using t i
variable (o W K h x) in
abbrev ridAt : Dig := ridOf o (born₀ G) (firstStores W K h x)
variable (o W K h x) in
abbrev Only : Task G → Dig → Prop := fun t r => t = born G ∧ r = ridAt o W K h x
variable (o) in
/-- The streams that party i reads under the keys K. -/
def streamsAt (K : Party G × Party G → Dig) (rid : Dig) (i a b : Party G) : MoulinMajority.PairStreams := let p := pairOf i (if a = i then b else a)
  fun u => o (.inl (.inr (.streams (o (.inl (.inr (.keyed (K p) (.run rid p))))) a b))) u.up
variable (o) in
def firstHash (rid : Dig) (c : Party G → Party G → Ct) : Dig := o (.inl (.inr (.hash (.view rid {} (only (everyone (born G)) fun k => o (.inr (.cts (only (mates k (born G)) (c k)))))))))
variable (o) in
def nextHash (th : Dig) (T : Party G → MoulinMajority.Table (Old G)) (change : Party G → (Bool → Party G → Vals) → Bool → Party G → Vals) : Dig :=
  let b (j : Party G) : MoulinMajority.Message (Old G) := if j ∈ everyone (born G) then (second j).body (holding' (T j) j 0) else {}
  o (.inl (.inr (.hash (.view th (MoulinMajority.Sealed.Keys.joint (born₀ G) (everyone (born G)) false b).up
    (only (everyone (born G)) fun i => o (.inl (.inr (.hash (.part (change i fun k j => (b j).deal k i) 0 none)))))))))
theorem greet_born {K₁} (t : Tidy (Only o W K h x) (ridAt o W K h x) 0 z) (hs : Holds 0 (laterStores o W K h x) (fun _ => []) z)
    (seat : ∀ i ∈ everyone (born G), (z.held i).2.procs 0 = some (firstSeat o W i (firstStores W K h x i) (born₀ G) 0 fun _ => none).up) (c : Party G → Party G → Ct)
    {K' : Party G → Party G × Party G → Dig} (hK : ∀ i ∈ G.members 0, ∀ j, keyAt o W i (laterStores o W K h x i) j (upRing (names o W K h x (c i) i) j) = K' i (pairOf i j)) :
    let T i := streamsAt o (K' i) (ridAt o W K h x) i
    ∃ (y : _) (z' : _), runs o (greeting W 0 (born G) (firstWords o W (born₀ G) (firstStores W K h x)) c) z = (y, z') ∧ y.1 = firstHash o (ridAt o W K h x) c ∧
      Tidy (Only o W K h x) (ridAt o W K h x) 1 z' ∧ Calmly z z' ∧ Holds 0 (laterStores o W K h x) (fun _ => []) z' ∧
      Now o 0 K₁ dec (ridAt o W K h x) (born₀ G) 1 (fun i m => m = dealtAt (T i) i) 0 (fun i => names o W K h x (c i) i)
        (fun i => if i ∈ everyone (born G) then (second i).body (holding' (T i) i 0) else {}) (fun _ => ∅) z' y := by
  intro T
  choose K₀ e e' using first_two (G := G)
  obtain ⟨y, z', r, rest⟩ := greet_runs (K := K₁) (dec := dec) (t := born₀ G) (v := 0) (κ := fun _ _ => none) (T := T) t hs ⟨rfl, rfl⟩ rfl MoulinMajority.Sealed.Keys.Seen.not_batch seat c
    (fun i m => hK i (everyone_born ▸ m)) (fun i _ j => ⟨by dsimp only [T, streamsAt]; rw [if_pos rfl]; rfl, by
      dsimp only [T, streamsAt]; rw [show (if j = i then i else j) = j from ite_eq_right_iff.2 Eq.symm]; rfl⟩) fun i _ => ⟨e i, e' i⟩
  refine ⟨y, z', r, ?_, rest⟩
  unfold greeting at r
  rw [runs_then o (runs_each o (v := fun k => _) fun _ => rfl), runs_then o (z' := z) rfl, runs_then o (z' := z) rfl, runs_bind] at r
  refine (congrArg (·.1.1) r).symm.trans (congrArg (fun v => (o (.inl (.inr (.hash (.view (o (.inl (.inr (.hash (.rid _ v))))) {} _)))) : Dig)) (funext fun k => ite_congr rfl (fun m => ?_) fun _ => rfl))
  simp only [firstWords, if_pos m]
/-- The word y seals the message b of party i on the hash th, under the keys K, and carries the inner tags u. -/
def Seals (o : Tables G) (dec : Bytes → Inner G) (K : Party G × Party G → Dig) (th : Dig) (i : Party G) (y : MoulinMajority.Sealed.Keys.Said (Old G)) (b : MoulinMajority.Message (Old G))
    (u : Party G → MoulinMajority.Sessions.Mac) : Prop := let S := everyone (born G)
  ∃ hs c sd, y.word = .sealed ((others S i).map fun k => markAt (inner (oldTable o K)) 0 .view i k th, hs,
    under (o (.inl (.inr (.cover .view (dueAt (inner (oldTable o K)) 0 .view th S i) th i)))) (List.replicate 48 0 ++ c)) ∧ oldDec dec c = (b, sd, u)
theorem third_run (hG : Ready G) (hW : Undoes W dec) {K₁ κ y q} {z₀ : Both W} {T : Party G → MoulinMajority.Table (Old G)} (now : Now o 0 K₁ dec rid (born₀ G) 1 (fun i m => m = dealtAt (T i) i) 0 κ
      (fun i => if i ∈ everyone (born G) then (second i).body (holding' (T i) i 0) else {}) (fun _ => ∅) z₀ y) (tk : z.Taken) (ar : ∀ i, (z.held i).2.armed = [])
    (sub : S ⊆ everyone (born G)) (same : ∀ i ∈ S, (z.held i).2.procs q = (z₀.held i).2.procs 0) {K' : Party G → Party G × Party G → Dig}
    (hK : ∀ i ∈ S, ∀ j, keyAt o W i (z.held i).1 j (upRing (κ i) j) = K' i (pairOf i j)) (change) :
    let part i := change i fun b j => (if j ∈ everyone (born G) then (second j).body (holding' (T j) j 0) else {}).deal b i; let b i := (third i).body (holding' (T i) i (part i))
    ∃ (th : Dig) (r : Party G → Given G) (w : Party G → MoulinMajority.Sealed.Keys.Said (Old G)) (z' : Both W) (a : Party G → MoulinMajority.Sealed.Keys.Seat (Old G)),
      th = nextHash o y.1 T change ∧ runs o (replyOn W dec (born G) (everyone (born G)) false y change) z = ((th, r), z) ∧ runs o (toEach W S fun i => .give q (r i)) z = (fun i => (w i).up, z') ∧
      Went S (fun i => .give q (r i)) (fun i => (w i).up) (fun i => ((z.held i).1, { (z.held i).2 with procs := update (z.held i).2.procs q (some (a i).up) })) z z' ∧
      (∀ i ∉ S, w i = {}) ∧ ∀ i ∈ S, Seals o dec (K' i) th i (w i) (b i) (tagsAt (inner (oldTable o (K' i))) 0 th (fun _ => (born₀ G).parties) b i) ∧
        (w i).mark = some (born₀ G, rid, 1) ∧ (w i).stored = none ∧ (a i).ring = κ i ∧ Thirded i (holding' (T i) i (part i)) (a i).proc.memory ∧
        MoulinMajority.Sealed.Seen.Stand (born₀ G) rid th 2 (a i).proc := by
  intro part b
  obtain ⟨w₀, e₀, car⟩ := now.carry
  obtain ⟨th₀, ws⟩ := y
  obtain rfl : ws = _ := e₀
  obtain ⟨sum, list, hl, hsum, r₁⟩ := runs_reply car (born₀ G) false change z
  have : Nonempty (MoulinMajority.Sessions.Memory (Old G)) := ⟨{}⟩
  have : Nonempty (MoulinMajority.Sealed.Keys.Seat (Old G)) := ⟨⟨{ t := born₀ G, source := (0, 0), nonce := 0 }, fun _ => none, 0, 0⟩⟩
  choose! a ha sd pm sh ag rg using fun i c => now.seat i c (MoulinMajority.Sealed.Keys.Seen.not_ends _ _)
  have zero (i) : (fun j => tagsAt (inner (oldTable o K₁)) 0 th₀ (fun _ => ∅) (fun i => if i ∈ everyone (born G) then (second i).body (holding' (T i) i 0) else {}) j i) = 0 :=
    funext fun j => congrFun (if_neg (notMem_empty _)) i
  simp only [zero] at hl r₁
  choose m tm slim e using fun i => deal_reply (i := i) (rid := rid) (th := th₀) (th' := o (.inl (.inr (.hash (.view th₀ (MoulinMajority.Sealed.Keys.joint (born₀ G) (everyone (born G)) false
    fun i => if i ∈ everyone (born G) then (second i).body (holding' (T i) i 0) else {}).up (only (everyone (born G)) list)))))) hG (oldTable o (K' i)) (T i)
    (r := MoulinMajority.Sealed.Keys.joint (born₀ G) (everyone (born G)) false fun i => if i ∈ everyone (born G) then (second i).body (holding' (T i) i 0) else {})
    (by unfold MoulinMajority.Sealed.Keys.joint; dsimp only; split_ifs <;> rfl) (part i) 0
  obtain ⟨w, z', a', r₂, went, off, fin⟩ := answers_run (t := born₀ G) (n := 1) (q := q) (S := S) (K' := K') (b := b) (u := fun _ => none) (m := m) (a := a) hW tk ar
    MoulinMajority.Sealed.Keys.Seen.not_batch (fun i c => ⟨(same i c).trans (ha i (sub c)), sd i (sub c), by simp [MoulinMajority.Sealed.Proc.waits, pm i (sub c), dealtAt, MoulinMajority.Sealed.Seen.dealt],
      by rw [rg i (sub c)]; exact hK i c, by rw [pm i (sub c)]; exact nofun⟩) hl (fun i c => hsum i (sub c)) (by rw [tag_born])
    fun i c => ⟨by rw [pm i (sub c), sh i (sub c)]; exact e i, by obtain ⟨_, e, -⟩ := tm i; rw [e]; rfl, slim i⟩
  simp only [recorded, Option.map_none, Option.toList_none, List.append_nil] at went
  rw [tag_born] at fin
  exact ⟨_, _, w, z', a', congrArg (fun v => (o (.inl (.inr (.hash (.view _ _ v)))) : Dig)) (funext fun i => ite_congr rfl (fun c => by rw [hl, hsum i c]; rfl) fun _ => rfl), r₁, r₂, went, off, fun i c => ⟨(fin i c).1, by rw [(fin i c).2.1, ag i (sub c)], (fin i c).2.2.1, (fin i c).2.2.2.2.1.trans (rg i (sub c)),
    (fin i c).2.2.2.2.2.1 ▸ tm i, (fin i c).2.2.2.2.2.2.2 (MoulinMajority.Sealed.Keys.Seen.not_ends _ _)⟩⟩

/-! ## Tags and seals -/
theorem Seals.tag {y b u} {w : Words G} (s : Seals o dec K th j y b u) (e : w j = y.up) (m : i ∈ (everyone (born G)).erase j) :
    tagIn (everyone (born G)) w i j = o (.inl (.inr (.keyed (K (pairOf j i)) (.mark .view j i th)))) := by
  obtain ⟨_, _, _, s, -⟩ := s
  unfold tagIn
  rw [e, show y.up.word = _ from congrArg MoulinMajority.Sealed.Word.up s]
  exact congrArg (·.getD 0) (MoulinMajority.Sealed.Seen.lookup_zip (G := Old G) (fun k => markAt (inner (oldTable o K)) 0 .view j k th) ((mem_sort (· ≤ ·)).2 m))
theorem Seals.opens {y b u sum} (s : Seals o dec K th i y b u)
    (e : sum = total ((others (everyone (born G)) i).map fun k => o (.inl (.inr (.keyed (K (pairOf k i)) (.mark .view k i th)))))) : (openedAt o i dec th y.up sum).1 = b.up := by
  obtain ⟨_, _, _, s, d⟩ := s
  rw [e, opened_sealed (congrArg MoulinMajority.Sealed.Word.up s)]
  exact congrArg (·.1.up) d
theorem Seals.open {y b u sum} (s : Seals o dec K th i y b u)
    (e : sum = total ((others (everyone (born G)) i).map fun k => o (.inl (.inr (.keyed (K (pairOf k i)) (.mark .view k i th)))))) : ¬ Shut o th y.up i sum := fun ⟨c, w, ne⟩ => by
  obtain ⟨_, _, _, s, -⟩ := s
  cases (congrArg MoulinMajority.Sealed.Word.up s).symm.trans w
  rw [e] at ne
  exact ne ((congrArg (List.take 48) (MoulinMajority.Sealed.Seen.under_under ..)).trans (by simp))
theorem xor_twice (a b : Fin 256) : a ^^^ (a ^^^ b) = b := Fin.ext (by simp only [Fin.xor_val_of_two_pow (w := 8), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor])
theorem total_apart {l : List (Party G)} (nd : l.Nodup) (m : j ∈ l) {f g : Party G → Mark} (same : ∀ k ∈ l, k ≠ j → f k = g k) (ne : f j 0 ≠ g j 0) :
    total (l.map f) 0 ≠ total (l.map g) 0 := by
  have cancel {a b c : Fin 256} (e : a ^^^ b = a ^^^ c) : b = c := (xor_twice a b).symm.trans (e ▸ xor_twice a c)
  have comm (a b : Fin 256) : a ^^^ b = b ^^^ a := Fin.ext (congrArg (· % 256) (Nat.xor_comm ..))
  induction l with
  | nil => cases m
  | cons k l ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    show f k 0 ^^^ total (l.map f) 0 ≠ g k 0 ^^^ total (l.map g) 0
    by_cases u : k = j
    · subst u
      rw [List.map_congr_left fun a v => same a (List.mem_cons_of_mem _ v) fun e => out (e ▸ v), comm, comm (g k 0)]
      exact fun e => ne (cancel e)
    · rw [same k (List.mem_cons_self ..) u]
      exact fun e => ih nd ((List.mem_cons.1 m).resolve_left (Ne.symm u)) (fun a v => same a (List.mem_cons_of_mem _ v)) (cancel e)
theorem Seals.shut {y b u sum} (s : Seals o dec K th i y b u) (cover : ∀ v, o (.inl (.inr (.cover .view v th i))) = fun _ => v 0)
    (ne : sum 0 ≠ total ((others (everyone (born G)) i).map fun k => o (.inl (.inr (.keyed (K (pairOf k i)) (.mark .view k i th))))) 0) : Shut o th y.up i sum := by
  obtain ⟨_, c, _, s, -⟩ := s
  refine ⟨_, congrArg MoulinMajority.Sealed.Word.up s, fun e => ne ?_⟩
  have := congrArg (·[0]?) e
  simp only [cover, under, List.getElem?_take, List.getElem?_mapIdx, List.getElem?_append, List.length_replicate, List.getElem?_replicate, Nat.ofNat_pos, if_true, Option.map_some,
    Moulin.Engine.nth, Option.some.injEq, show 0 < 2 ^ 25 by norm_num, dif_pos] at this
  have all (a b : Fin 256) (e : 0 ^^^ a ^^^ b = 0) : b = a := Fin.ext (by
    simpa only [Fin.ext_iff, Fin.xor_val_of_two_pow (w := 8), Fin.val_zero, Nat.zero_xor, Nat.xor_eq_zero_iff, eq_comm] using e)
  exact all _ _ this
end MoulinMajority.Adaptive.Sealed.Keys.Witness
