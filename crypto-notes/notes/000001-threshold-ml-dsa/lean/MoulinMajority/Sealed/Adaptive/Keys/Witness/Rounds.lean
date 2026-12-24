import MoulinMajority.Sealed.Adaptive.Keys.Witness.Table
import MoulinMajority.Sealed.Adaptive.Keys.Witness.Falls
import MoulinMajority.Sealed.Adaptive.Keys.Witness.Course
/-! # Starts, replies and rounds of a key run at a fixed table -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sealed.Seen (eval_mapM needsAt markAt dueAt tagsAt under_under lookup_zip)
open MoulinMajority.Sealed.Keys.Seen (wishes inner Carry Course)
variable {G : Setup} {α : Type} {o : Tables G} {W : Gear G} {i j : Party G} {s : Store G} {d : Desk G} {p n : ℕ} {K : Party G × Party G → Dig}
  {dec : Bytes → Inner G} {z z' : Both W} {th th' rid : Dig} {t : MoulinMajority.Task (Old G)} {S : Finset (Party G)}

/-! ## The start, and the keys after it -/
variable (o W i s) in
/-- The ciphertext for j and its secret. -/
def sealedFor (t : Task G) (j : Party G) : Ct × Short := encaps W (s.2.pk j) (coinsAt o s.1.2 (0, 0) t i j)
variable (o W i s) in
def started (t : Task G) : Store G :=
  (s.1, { s.2 with made := s.2.made ++ ((mates i t).sort (· ≤ ·)).map fun j => ((j, (sealedFor o W i s t j).1), (sealedFor o W i s t j).2) })
variable (o i s) in
def nonceAt : Dig := o (.inl (.inr (.nonce (o (.inl (.inr (.draw s.1.2 (0, 0))))) i 0)))
variable (o W i s t) in
def firstSeat (v : Vals) (κ : MoulinMajority.Sealed.Keys.Ring (Old G)) : MoulinMajority.Sealed.Keys.Seat (Old G) :=
  ⟨{ t := t, source := (0, 0), nonce := nonceAt o i s }, κ, v, only (mates i t.up) fun j => (sealedFor o W i s t.up j).1⟩
theorem zip_look (f : Party G → Ct) (S : Finset (Party G)) (j) : (((S.sort (· ≤ ·)).zip ((S.sort (· ≤ ·)).map f)).lookup j).getD 0 = only S f j := by
  unfold only; split_ifs with u
  · rw [lookup_zip (G := Old G) f ((mem_sort _).2 u)]; rfl
  · rw [List.lookup_eq_none_iff.2 fun y m => by
      have := (mem_sort _).1 (List.of_mem_zip m).1; exact bne_iff_ne.2 fun e => u (e ▸ this)]; rfl
theorem start_at {v κ} (hold : d.holds i t.up = some (v, upRing κ)) (free : d.procs p = none) (ok : t.Ok) (mi : i ∈ everyone t.up) :
    stepAt W o (s, d) i (.inr (.start p t.up (0, 0))) = ({ word := .nonce (nonceAt o i s), cts := ((mates i t.up).sort (· ≤ ·)).map fun j => (sealedFor o W i s t.up j).1 },
      started o W i s t.up, { d with procs := update d.procs p (some (firstSeat o W i s t v κ).up) }) := by
  refine (stepOf_eq ..).trans ?_
  simp only [Desk.step, hold]
  rw [if_pos ⟨free, (up_ok t).2 ok, mi⟩, Hop.via_bind, usedBy_bind, show usedBy W o i ((wish (.old (upRing κ) (.nonce (0, 0)))).via (Wish.real W i s.1.1 s.1.2)) s.2 =
    (nonceAt o i s, s.2) from rfl, Hop.via_bind, usedBy_bind, usedBy_sends]
  exact congrArg (fun f => ((_ : Said G), (_ : Store G), ({ d with procs := update d.procs p (some ⟨_, _, _, f⟩) } : Desk G))) (funext (zip_look _ _))
theorem look_made {l : List (Party G)} (f : Party G → Ct × Short) (m : j ∈ l) : (l.map fun j => ((j, (f j).1), (f j).2)).lookup (j, (f j).1) = some (f j).2 := by
  induction l with
  | nil => cases m
  | cons k l ih =>
    by_cases u : j = k
    · subst u; simp
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne fun e => u (congrArg Prod.fst e)]; exact ih ((List.mem_cons.1 m).resolve_left u)
theorem from_named (ne : j ≠ i) (c c' : Ct) : (named i j c c').from i j = c ∧ (named i j c c').from j i = c' := by
  rcases lt_or_gt_of_ne ne with u | u <;> simp [named, Handle.from, u, u.not_gt]
theorem named_swap (ne : j ≠ i) (c c' : Ct) : named j i c' c = named i j c c' := by
  rcases lt_or_gt_of_ne ne with u | u <;> simp [named, u, u.not_gt]
theorem key_some (ne : j ≠ i) (e : Handle G) : keyAt o W i s j (some e) = joined (o (.inr (.half (List.ofFn ((s.2.made.lookup (j, e.from i j)).getD 0)) (W.input i j e))))
    (o (.inr (.half (List.ofFn (decaps W s.2.seed (e.from j i))) (W.input j i e)))) := by
  show joined (o (.inr (.half (List.ofFn (if j = i then _ else _)) _))) (o (.inr (.half (List.ofFn (if i = i then _ else _)) _))) = _
  rw [if_neg ne, if_pos rfl]
theorem pairKey_eq (e : Handle G) : pairKey W o i s j e = .pure (keyAt o W i s j (some e)) := by
  rw [pairKey, Hop.fixed_eval o ((still_serve (still_key ..) still_use _).map _).1, eval_map, reads_serve (reads_key ..)]; rfl
theorem own_keys (f : Party G → Dig) (i : Party G) : ∃ K : Party G × Party G → Dig, ∀ j, f j = K (pairOf i j) :=
  ⟨fun p => f (if p.1 = i then p.2 else p.1), fun j => congrArg f (by
    rcases le_total i j with u | u
    · simp [pairOf, u]
    · by_cases v : j = i <;> simp [pairOf, u, v])⟩
theorem shared_keys {f : Party G → Party G → Dig} (h : ∀ i j, f i j = f j i) : ∃ K : Party G × Party G → Dig, ∀ i j, f i j = K (pairOf i j) :=
  ⟨fun p => f p.1 p.2, fun i j => by rcases le_total i j with u | u <;> simp [pairOf, u, h i j]⟩

/-! ## The reply to round 1 -/
attribute [local irreducible] MoulinMajority.Plan.party MoulinMajority.Task.plan in
theorem greet_at {a : MoulinMajority.Sealed.Keys.Seat (Old G)} {u c list} (hK : ∀ j, keyAt o W i s j (upRing (ringAfter a i c) j) = K (pairOf i j)) (ar : d.armed = [])
    (ha : d.procs p = some a.up) (ht : a.proc.t = t) (nb : ∀ S key K, t ≠ .batch S key K) (new : a.proc.live = true ∧ a.proc.memory = {} ∧ a.proc.past = [])
    (hu : u i = a.proc.nonce) (hl : list i = o (.inr (.cts (only (mates i t.up) c)))) (hr : rid = o (.inl (.inr (.hash (.rid t.up (only (everyone t.up) u))))))
    (hv : th = o (.inl (.inr (.hash (.view rid {} (only (everyone t.up) list)))))) {T : MoulinMajority.Table (Old G)}
    (hT : ∀ j, wishes (oldTable o K) i (.flow j none rid true) = T i j ∧ wishes (oldTable o K) i (.flow j none rid false) = T j i) {K₀ x k}
    (e : t.plan.party t i = .send {} K₀) (e' : K₀ {} 0 = .send x k) :
    stepAt W o (s, d) i (.inr (.give p (.greet u c list))) = ({ word := .deal (x.body ⟨fun j => (T i j, T j i), 0, 0⟩).up [] [], mark := some (t.up, rid, a.proc.age) }, s,
      { d with procs := update d.procs p (some (MoulinMajority.Sealed.Keys.Seat.up ⟨{ a.proc with
        rid := rid, th := th, first := th, memory := { batch := some (MoulinMajority.Sealed.Seen.dealt t T i x k) }, age := a.proc.age + 1 }, ringAfter a i c, a.share, a.sent⟩)) }) := by
  subst ht
  rw [up_mates] at hl; rw [up_everyone] at hr hv
  have d₀ : a.proc.depth = 0 := by simp [MoulinMajority.Sealed.Proc.depth, new.2.1]
  have tk : a.take i (W.down ∅) [] (.greet u c list) = a.greet i u c list := if_pos ⟨new.1, d₀, by cases e : a.proc.t <;> simp_all⟩
  obtain ⟨q₁, q₂⟩ := MoulinMajority.Sealed.Keys.Seen.eval_dealt (needsAt (inner (oldTable o K)) i (MoulinMajority.Sealed.Keys.Seen.bare _ i) rid th th) (T := T) hT e e'
  have gr : eval (wishes (oldTable o K) i) (a.take i (W.down ∅) [] (.greet u c list)) = some (.deal (x.body ⟨fun j => (T i j, T j i), 0, 0⟩) [] [],
      ⟨{ a.proc with rid := rid, th := th, first := th, memory := { batch := some (MoulinMajority.Sealed.Seen.dealt a.proc.t T i x k) } }, ringAfter a i c, a.share, a.sent⟩, none) := by
    have x₁ : eval (α := Dig) (wishes (oldTable o K) i) (MoulinMajority.Sealed.Keys.old a.ring (MoulinMajority.Sealed.want (.hash (.rid a.proc.t
      (MoulinMajority.Sealed.only (MoulinMajority.Sealed.Keys.everyone a.proc.t) u))))) = rid := hr.symm
    have x₂ : eval (α := Dig) (wishes (oldTable o K) i) (MoulinMajority.Sealed.Keys.old a.ring (MoulinMajority.Sealed.want (.hash (.view rid {}
      (MoulinMajority.Sealed.only (MoulinMajority.Sealed.Keys.everyone a.proc.t) list))))) = th := hv.symm
    rw [tk, MoulinMajority.Sealed.Keys.Seat.greet, eval_bind, if_neg fun w => w.elim (· hl) (· hu), eval_bind, x₁, eval_bind, x₂, eval_bind, eval_via,
      MoulinMajority.Sealed.Keys.Seen.needs_eq, eval_pure]
    erw [q₁, q₂]; rfl
  have := give_at (w := False) hK nofun ar ha (tk ▸ uses_greet a u c list) gr (by simp [MoulinMajority.Sealed.Proc.depth])
  rwa [Option.map_none, Option.map_none, Option.toList_none, List.append_nil] at this

/-! ## Later replies -/
theorem reply_at {a : MoulinMajority.Sealed.Keys.Seat (Old G)} (hK : ∀ j, keyAt o W i s j (upRing a.ring j) = K (pairOf i j))
    (hw : MoulinMajority.Sealed.commits a.proc.memory → ∀ y, wideOf (o (.inr (.wide y))) = 0) (ar : d.armed = []) (ha : d.procs p = some a.up) (nb : ∀ S key K, t ≠ .batch S key K)
    (h : MoulinMajority.Sealed.Seen.Stand t rid th n a.proc) (wt : a.proc.waits) {r handed tags sum list} (hl : list i = o (.inl (.inr (.hash (.part handed tags sum)))))
    (hsum : sum = if n = 1 then none else some (dueAt (inner (oldTable o K)) 0 .view th (MoulinMajority.Sealed.Keys.tagging t n) i))
    (e' : th' = o (.inl (.inr (.hash (.view th r.up (only (MoulinMajority.Sealed.Keys.tagging t n) list)))))) {b y m w}
    (e : eval (needsAt (inner (oldTable o K)) i (MoulinMajority.Sealed.Keys.Seen.bare _ i) rid th th') (MoulinMajority.Sealed.Keys.replied i t a.proc.memory a.share rid 0 r handed tags) = ((.sent b, y), m, w))
    (hb : m.batch.isSome) : let q := { a.proc with th := th', past := r :: a.proc.past, memory := m }; let S := MoulinMajority.Sealed.Keys.tagging t (n + 1)
    ∃ hs l, (¬ MoulinMajority.Sealed.Keys.Seen.Ends t i (n + 1) → l = true) ∧ stepAt W o (s, d) i (.inr (.give p (.layer (.reply r.up handed tags sum list)))) =
      ({ word := .sealed ((others S i).map fun k => markAt (inner (oldTable o K)) 0 .view i k th', hs,
          under (o (.inl (.inr (.cover .view (dueAt (inner (oldTable o K)) 0 .view th' S i) th' i))))
            (List.replicate 48 0 ++ q.bytes i (MoulinMajority.Sealed.Keys.formOf (W.down ∅)) b 0 y)),
         mark := some (t.up, rid, a.proc.age), stored := w.map (·.1.up) }, s, { d with
        records := d.records ++ (w.map fun x => upRecord (x.1, x.2, fun j => if j ∈ G.members x.1.committee then a.ring j else none)).toList
        procs := update d.procs p (some (MoulinMajority.Sealed.Keys.Seat.up { a with proc := { q with live := l, age := a.proc.age + 1 } })) }) := by
  obtain rfl := h.task
  obtain rfl := h.rid
  intro q S
  obtain ⟨hs, l, hl', ev⟩ := MoulinMajority.Sealed.Keys.Seen.eval_reply_on (W := W.down ∅) h (list := list) hl hsum (old_wide K) e' e hb
  have tk : a.take i (W.down ∅) [] (.layer (.reply r handed tags sum list)) = a.reply i (W.down ∅) r handed tags sum list := by
    unfold MoulinMajority.Sealed.Keys.Seat.take; dsimp only
    rw [if_neg (by cases e : a.proc.t <;> simp_all)]; exact if_pos ⟨h.live, wt⟩
  refine ⟨hs, l, hl', (give_at (x := .layer (.reply r handed tags sum list)) (w := MoulinMajority.Sealed.commits a.proc.memory) hK hw ar ha (tk ▸ uses_reply a id ..) (tk ▸ ev)
    ((h.next th' r 0 hb).depth.trans_ne (Nat.succ_ne_zero _))).trans ?_⟩
  cases w <;> rfl

/-! ## What the network reads -/
variable (o dec th i) in
def openedAt (y : Said G) (sum : Mark) : Inner G := match y.word with
  | .deal b .. => (b, fun _ => none, 0)
  | .sealed y => let m := under (o (.inl (.inr (.cover .view sum th i)))) y.2.2; if m.take 48 = List.replicate 48 0 then dec (m.drop 48) else ({}, fun _ => none, 0)
  | _ => ({}, fun _ => none, 0)
theorem runs_openBy (y sum) : runs o (openBy W dec th y i sum) z = (openedAt o i dec th y sum, z) := by
  unfold openBy openedAt; split <;> simp only [*] <;> rfl
theorem ran_openBy (y sum) (w : Config (layered W)) : ran o (openBy W dec th y i sum) w = (openedAt o i dec th y sum, w) := by
  unfold openBy openedAt; split <;> simp only [*] <;> rfl
theorem opened_sealed {y : Said G} {a b m sum} (e : y.word = .sealed (a, b, under (o (.inl (.inr (.cover .view sum th i)))) (List.replicate 48 0 ++ m))) :
    openedAt o i dec th y sum = dec m := by
  unfold openedAt; rw [e]; dsimp only
  rw [show ∀ s m, under s (under s m) = m from under_under]; simp
/-- The decoder on the static side. -/
def oldDec (dec : Bytes → Inner G) (b : Bytes) : MoulinMajority.Sealed.Inner (Old G) := ((dec b).1.down ∅, (dec b).2)
theorem Undoes.old (h : Undoes W dec) : MoulinMajority.Sealed.Keys.Undoes (W.down ∅) (oldDec dec) := fun t i past x n s =>
  congrArg (fun y : Inner G => ((y.1.down ∅, y.2) : MoulinMajority.Sealed.Inner (Old G))) (h t.up i (past.map MoulinMajority.Broadcast.up) (x.1.up, x.2) n s)
variable {w : Party G → MoulinMajority.Sealed.Keys.Said (Old G)} {b : Party G → MoulinMajority.Message (Old G)} {y : Party G → Party G → MoulinMajority.Sessions.Mac}
theorem sumIn_up : sumIn S (fun j => (w j).up) i = MoulinMajority.Sealed.Keys.sumIn (G := Old G) S w i :=
  congrArg total (List.map_congr_left fun j _ => by unfold tagIn MoulinMajority.Sealed.Keys.Said.up; dsimp only; cases (w j).word <;> rfl)
theorem carry_opened (h : Carry (oldTable o K) (oldDec dec) S th n w b y) (j) :
    ∃ sd sd', openedAt o j dec th (w j).up (sumIn S (fun j => (w j).up) j) = ({ (b j).up with seeds := sd }, sd', y j) ∧ (n ≠ 1 → sd = fun _ => none) := by
  by_cases hj : j ∈ S
  · by_cases hd : n = 1
    · obtain ⟨⟨u, v, e⟩, e'⟩ := (if_pos hd).mp ((if_pos hj).mp (h j))
      exact ⟨(b j).seeds, fun _ => none, by simp only [openedAt, MoulinMajority.Sealed.Keys.Said.up, e, e']; rfl, fun u => (u hd).elim⟩
    · obtain ⟨hs, m, sd, e, e'⟩ := (if_neg hd).mp ((if_pos hj).mp (h j))
      refine ⟨fun _ => none, sd, ?_, fun _ => rfl⟩
      rw [sumIn_up, h.sum hd hj, opened_sealed (congrArg MoulinMajority.Sealed.Word.up e)]
      exact congrArg (fun y : MoulinMajority.Sealed.Inner (Old G) => ((y.1.up, y.2) : Inner G)) e'
  · obtain ⟨e, e₁, e₂⟩ := (if_neg hj).mp (h j)
    exact ⟨fun _ => none, fun _ => none, by simp only [openedAt, MoulinMajority.Sealed.Keys.Said.up, e, e₁, e₂]; rfl, fun _ => rfl⟩
theorem runs_reply (h : Carry (oldTable o K) (oldDec dec) S th n w b y) (t : MoulinMajority.Task (Old G)) (sp : Bool) (change) (z : Both W) :
    ∃ (sum : Party G → Option Mark) (list : Party G → Dig), let part i := change i (MoulinMajority.Sealed.handedTo t sp b i); let r := MoulinMajority.Sealed.Keys.joint t S sp b
    (∀ i, list i = o (.inl (.inr (.hash (.part (part i) (fun j => y j i) (sum i)))))) ∧
    (∀ i ∈ S, sum i = if n = 1 then none else some (dueAt (inner (oldTable o K)) 0 .view th S i)) ∧
    runs o (replyOn W dec t.up S sp (th, fun j => (w j).up) change) z = ((o (.inl (.inr (.hash (.view th r.up (only S list))))),
      fun i => .layer (.reply r.up (part i) (fun j => y j i) (sum i) list)), z) := by
  choose sd sd' op _ using carry_opened h
  refine ⟨fun i => if (w i).up.word matches .sealed _ then some (sumIn S (fun j => (w j).up) i) else none, _, fun _ => rfl, fun i hi => ?_, ?_⟩
  · by_cases hd : n = 1
    · obtain ⟨⟨u, v, e⟩, -⟩ := (if_pos hd).mp ((if_pos hi).mp (h i)); simp only [MoulinMajority.Sealed.Keys.Said.up, e, hd, if_true]; rfl
    · obtain ⟨_, _, _, e, -⟩ := (if_neg hd).mp ((if_pos hi).mp (h i))
      rw [if_neg hd, ← h.sum hd hi, ← sumIn_up]; exact if_pos (by simp only [MoulinMajority.Sealed.Keys.Said.up, e]; rfl)
  · unfold replyOn openAll
    rw [runs_then o (runs_each o fun j => (runs_openBy ..).trans (congrArg (·, z) (op j))), runs_then o (runs_each o (v := fun i => _) fun i => rfl)]
    cases t <;> rfl
end MoulinMajority.Adaptive.Sealed.Keys.Witness
