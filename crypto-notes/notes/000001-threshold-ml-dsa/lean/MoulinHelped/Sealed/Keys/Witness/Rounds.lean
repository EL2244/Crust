import MoulinHelped.Sealed.Keys.Witness.Embed
import MoulinHelped.Sealed.Witness.Late
/-! # Rounds of a key run among all machines at a fixed table -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority
open MoulinHelped.Sessions (types pairOf Need Mac Memory Out Batch Phase hear send)
open MoulinHelped.Sealed.Seen (wants needsAt Carried markAt dueAt tagsAt Stand On heard sent only_univ wants_due wants_close ev_hash ev_due ev_close wants_hash)
open MoulinHelped.Witness (servedLog EveryL Served)
variable {G : Setup} {α β : Type} {W : Wire G} {o : Tables G} {n : ℕ}

theorem via_each {k : ℕ} (f : Fin k → Sealed.Net (formOf W) α) : (each k f).via (embed W n) = each k fun i => (f i).via (embed W n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [each_succ, each_succ, via_bind]; exact congrArg _ (funext fun _ => by rw [via_bind, ih]; rfl)
theorem via_tell (i run x) : (Sealed.tell (formOf W) i run x).via (embed W n) = (·.word) <$> tell W i run (x.map id (shift n)) :=
  congrArg (Prog.ask _) (funext fun y => by cases y <;> rfl)
/-- All keys of pairs are 0. -/
abbrev bare (G : Setup) : Party G → Store G := fun _ => ([], 0, 0)
theorem wants_shut {o : Sealed.Seen.Tables G} {K st i} (h : Sealed.Seen.Keyed K st) (l v s m) : wants o i (st i) (.close l v s false m) =
    ((others s i).map fun j => markAt o K l i j v, [], under (o (.inr (.cover l (dueAt o K l v s i) v i))) (List.replicate 48 0 ++ m)) := by
  obtain ⟨hs, e⟩ := wants_close (o := o) (i := i) h l v s false m
  have : (wants o i (st i) (.close l v s false m)).2.1 = [] := by
    unfold wants Want.real; simp only [eval_bind, Bool.false_eq_true, if_false, eval_pure]
  rw [e] at this ⊢; cases this; rfl
theorem keyed_bare : Sealed.Seen.Keyed 0 (bare G) := fun _ _ => rfl
theorem needs_eq (i) (a : Seat G) (u v) : (fun x => eval (wishes o i) (a.needs i u v x)) = needsAt (inner o) i (bare G i) a.proc.rid u v := funext fun x => by
  cases x with
  | stream t j out => cases out <;> rfl
  | _ => rfl

/-- Each machine holds one process, process 0, on the task t. -/
structure At (c : Config (layered W)) (t : Task G) (rid : Dig) (a : Party G → Seat G) (rc : Party G → List (Record G)) : Prop where
  clear : Clear c
  state : ∀ i, (c.state i).2.armed = [] ∧ (c.state i).2.records = rc i ∧ (c.state i).2.procs 0 = some (a i) ∧ ∀ p ≠ 0, (c.state i).2.procs p = none
  marks : ∀ i run x y l, .step i run x y l ∈ c.log.events → x.isRight ∧ ∀ m ∈ y.mark, m.1 = t ∧ m.2.1 = rid
  line : ∀ j, (ages c.log j rid).Nodup ∧ ∀ k ∈ ages c.log j rid, k < (a j).proc.age
  stored : ∀ j, ∀ y ∈ rc j, Stored c.log y.1
variable {c : Config (layered W)} {t : Task G} {rid th : Dig} {a : Party G → Seat G} {rc : Party G → List (Record G)} {d : ℕ}
theorem At.give (f : Flat o) (h : At c t rid a rc) (x : Party G → Given G) (w : Party G → Word G) (b : Party G → Seat G) (y : Party G → Option (Record G))
    (e : ∀ i, eval (wishes o i) ((a i).take i W [] (x i)) = some (w i, b i, y i)) (ht : ∀ i, (b i).proc.t = t ∧ (b i).proc.rid = rid ∧ (b i).proc.depth ≠ 0) :
    ∃ c', ran o (each G.n fun i => (·.word) <$> tell W i 0 (.inr (.give 0 (x i)))) c = (w, c') ∧
      At c' t rid (fun i => { b i with proc.age := (a i).proc.age + 1 }) fun i => rc i ++ (y i).toList := by
  have s (i) : stepAt o c i (.inr (.give 0 (x i))) = ({ word := w i, mark := some (t, rid, (a i).proc.age), stored := (y i).map (·.1) }, { (c.state i).2 with
      records := rc i ++ (y i).toList, procs := update (c.state i).2.procs 0 (some { b i with proc.age := (a i).proc.age + 1 }) }) := by
    simp only [stepAt, Desk.step, (h.state i).1, (h.state i).2.1, (h.state i).2.2.1, eval_bind, e i, eval_pure, if_neg (ht i).2.2, (ht i).1, (ht i).2.1]
  obtain ⟨c', r, cl, -, ev, st', -⟩ := ran_tells f id injective_id 0 (fun i => .inr (.give 0 (x i))) (·.word) c h.clear nofun
  have ag := (ages_round id injective_id c.log c'.log 0 _ _ ev rid).1
  simp only [id, s] at r ev st' ag
  have mem {z} : z ∈ c'.log.events ↔ (∃ j, .step j 0 (.inr (.give 0 (x j))) { word := w j, mark := some (t, rid, (a j).proc.age), stored := (y j).map (·.1) } [] = z) ∨
      z ∈ c.log.events := by rw [ev, List.mem_append, List.mem_reverse, List.mem_ofFn]
  refine ⟨c', r, cl, fun i => by rw [st']; dsimp only; exact ⟨(h.state i).1, rfl, update_self .., fun p u => (update_of_ne u ..).trans ((h.state i).2.2.2 p u)⟩,
    fun _ _ _ _ _ m => (mem.1 m).elim (fun ⟨_, u⟩ => by cases u; exact ⟨rfl, fun _ u => by cases u; exact ⟨rfl, rfl⟩⟩) (h.marks _ _ _ _ _), fun j => ?_, fun j z m => ?_⟩
  · rw [ag]
    simp only [Option.filter_some, decide_true, if_true, Option.map_some, Option.toList_some, List.singleton_append, List.nodup_cons, List.mem_cons]
    exact ⟨⟨fun m => ((h.line j).2 _ m).false, (h.line j).1⟩, fun k m => m.elim (fun u => by omega) fun m => ((h.line j).2 k m).trans (Nat.lt_succ_self _)⟩
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨i, run, x, y, l, u, v⟩ := h.stored j z m
      exact ⟨i, run, x, y, l, mem.2 (.inr u), v⟩
    · exact ⟨j, _, _, _, _, mem.2 (.inl ⟨j, rfl⟩), by rw [Option.mem_toList.1 m]; rfl⟩
/-- A reply whose hash and sum pass, and whose inner step sends a message. -/
theorem eval_reply {ρ i} (hp : (Task.keygen ρ : Task G).parties = univ) {a : Seat G} (h : Stand (.keygen ρ) rid th d a.proc) {r handed tags sum list}
    (hl : list i = o (.inl (.inr (.hash (.part handed tags sum))))) (hsum : sum = if d = 1 then none else some (dueAt (inner o) 0 .view th univ i))
    (hw : ∀ x, wideOf (o (.inr (.wide x))) = 0) {th' : Dig} (e' : th' = o (.inl (.inr (.hash (.view th r list))))) {b y m z}
    (e : eval (needsAt (inner o) i (bare G i) rid th th') (replied i (.keygen ρ) a.proc.memory a.share rid 0 r handed tags) = ((.sent b, y), m, z)) :
    let p := { a.proc with th := th', past := r :: a.proc.past, memory := m }
    eval (wishes o i) (a.reply i W r handed tags sum list) = some (.sealed ((others univ i).map fun k => markAt (inner o) 0 .view i k th', [],
      under (o (.inl (.inr (.cover .view (dueAt (inner o) 0 .view th' univ i) th' i)))) (List.replicate 48 0 ++ p.bytes i (formOf W) b 0 y)), { a with proc := p },
      z.map fun x => (x.1, x.2, fun j => if j ∈ G.members x.1.committee then a.ring j else none)) := by
  intro p
  obtain ⟨⟨t₀, src, nn, rid₀, fst, th₀, past, age, live, mem, ph, qk⟩, ring, share, snt⟩ := a
  obtain ⟨h₁, h₂, h₃, h₄, hd, -⟩ := h
  dsimp only at h₁ h₂ h₃ h₄ e
  subst h₁ h₂ h₃ h₄
  have tg (k) : tagging (.keygen ρ : Task G) k = univ := Sealed.Seen.taggers_all hp hp k
  have old' {γ : Type} (q : Steps G γ) : eval (wishes o i) (old ring q) = eval (wants (inner o) i (bare G i)) q := eval_old _ [] _
  have ec := wants_shut (o := inner o) (i := i) keyed_bare .view th' univ (p.bytes i (formOf W) b 0 y)
  have wd (s v) : eval (α := Vals) (wishes o i) (wish (.wide s v)) = 0 := hw _
  have e₁ : eval (α := Dig) (wishes o i) (old ring (want (.hash (.part handed tags sum)))) = list i := hl.symm
  have e₂ (k y) : eval (α := Bool) (wishes o i) (old ring (want (.due th₀ (tagging (.keygen ρ) k) y))) = decide (y = dueAt (inner o) 0 .view th₀ univ i) := by
    rw [old', tg]; exact wants_due keyed_bare ..
  have e₃ (k) : eval (α := Dig) (wishes o i) (old ring (want (.hash (.view th₀ r (only (tagging (.keygen ρ) k) list))))) = th' := by
    rw [tg, only_univ, e']; rfl
  have go (a' : Seat G) (h : a'.proc.rid = rid₀) : eval (wishes o i) ((replied i (.keygen ρ) mem share rid₀ 0 r handed tags).via (a'.needs i th₀ th')) =
      ((.sent b, y), m, z) := by rw [eval_via, needs_eq, h, e]
  have e₄ (k l x) (hl : l = false) : eval (α := Closed) (wishes o i) (old ring (want (.close .view th' (tagging (.keygen ρ) k) l x))) =
      wants (inner o) i (bare G i) (.close .view th' univ false x) := by rw [tg, hl]; rfl
  rw [← ec]
  unfold Seat.reply
  rw [eval_bind, e₁, if_neg (not_not.2 rfl)]
  by_cases u : d = 1 <;> by_cases v : commits mem = true <;>
    simp only [eval_bind, eval_pure, not_true, if_false, hd, u, if_true, hsum, Option.isNone_none, Option.elim_some, e₂,
      decide_true, e₃, v, true_and, Bool.false_eq_true, wd, eval_via, needs_eq, e, false_and, decide_false, not_false_eq_true] <;> rw [e₃] <;> (try rw [wd]) <;>
    rw [go _ rfl, e₄ _ _ _ (decide_eq_false fun u => nomatch u.1.1)] <;> simp only [show ¬ Departs i (.keygen ρ) from fun u => nomatch u.1, false_and, not_false_eq_true, decide_true] <;> rfl
theorem take_reply {g ρ i ar} {a : Seat G} {r handed tags sum list} (h : a.proc.t = .keygen ρ) (l : a.proc.live = true) (v : a.proc.waits = true) :
    eval g (a.take i W ar (.layer (.reply r handed tags sum list))) = eval g (a.reply i W r handed tags sum list) := by
  unfold Seat.take; dsimp only; rw [if_neg (by rw [h]; exact Bool.false_ne_true)]; exact congrArg _ (if_pos ⟨l, v⟩)
theorem opened_via (dec th w j c c₀) : ran o ((opened (formOf W) dec th w j).via (embed W n)) c = ((Sealed.Seen.ran (inner o) (opened (formOf W) dec th w j) c₀).1, c) := by
  unfold opened; split <;> rfl
variable {dec : Bytes → Inner G} {w : Party G → Word G} {b : Party G → Message G} {y : Party G → Party G → Mac}
theorem relay_ran (f : Flat o) {ρ} (hp : (Task.keygen ρ : Task G).parties = univ) (hW : W.Undoes dec) (hw : ∀ x, wideOf (o (.inr (.wide x))) = 0)
    (h : At c (.keygen ρ) rid a rc) (sa : ∀ j, Stand (.keygen ρ) rid th d (a j).proc ∧ (a j).proc.waits) (ca : Carried (inner o) 0 dec th d w b y) (sp : Bool)
    {b' : Party G → Message G} {y' : Dig → Party G → Party G → Mac} {m : Party G → Memory G} {z : Party G → Option (KeyInfo × Vals)}
    (step : ∀ th' i, eval (needsAt (inner o) i (bare G i) rid th th') (replied i (.keygen ρ) (a i).proc.memory (a i).share rid 0
      (common (.keygen ρ) sp b {}) (handedTo (.keygen ρ) sp b i) fun j => y j i) = ((.sent (b' i), y' th' i), m i, z i))
    (hb : ∀ i, (m i).batch.isSome) (slim : ∀ i, Narrow (b' i)) :
    ∃ th' w' c' a' rc', ran o ((relay (formOf W) dec (.keygen ρ) sp {} (th, w)).via (embed W 0)) c = ((th', w'), c') ∧ At c' (.keygen ρ) rid a' rc' ∧
      (∀ j, Stand (.keygen ρ) rid th' (d + 1) (a' j).proc ∧ (a' j).proc.memory = m j ∧ (rc' j).map (fun x => (x.1, x.2.1)) = (rc j).map (fun x => (x.1, x.2.1)) ++ (z j).toList) ∧
      Carried (inner o) 0 dec th' (d + 1) w' b' (y' th') := by
  let t : Task G := .keygen ρ
  let c₀ : Config (Sealed.layered (formOf W)) := ⟨⟨([], ()), []⟩, fun i => (bare G i, {}), ()⟩
  obtain ⟨sd, sd', op⟩ := ca.opened (D := formOf W) c₀
  let sum (i : Party G) : Option Mark := if w i matches .sealed _ then some (sumFor w i) else none
  have hsum (i) : sum i = if d = 1 then none else some (dueAt (inner o) 0 .view th univ i) := by
    by_cases hd : d = 1
    · obtain ⟨⟨u, v, e⟩, -⟩ := (if_pos hd).mp (ca i); simp only [sum, e, hd, if_true]; rfl
    · obtain ⟨_, _, _, e, -⟩ := (if_neg hd).mp (ca i)
      rw [if_neg hd, ← ca.sum hd]; simp only [sum]; rw [if_pos (by rw [e])]
  let list (i : Party G) : Dig := o (.inl (.inr (.hash (.part (handedTo t sp b i) (fun j => y j i) (sum i)))))
  let th' : Dig := o (.inl (.inr (.hash (.view th (common t sp b {}) list))))
  have e := fun i => eval_reply (W := W) hp (sa i).1 (list := list) rfl (hsum i) hw (th' := th') rfl (step th' i)
  obtain ⟨c', r', at'⟩ := h.give f (fun i => .layer (.reply (common t sp b {}) (handedTo t sp b i) (fun j => y j i) (sum i) list)) _
    (fun i => { a i with proc := { (a i).proc with th := th', past := common t sp b {} :: (a i).proc.past, memory := m i } }) _
    (fun i => (take_reply (sa i).1.task (sa i).1.live (sa i).2).trans (e i))
    fun i => ⟨(sa i).1.task, (sa i).1.rid, ((sa i).1.next th' _ (a i).proc.age (hb i)).depth.trans_ne (Nat.succ_ne_zero _)⟩
  have go : ran o ((relay (formOf W) dec t sp {} (th, w)).via (embed W 0)) c = ran o ((each G.n fun i => (·.word) <$> tell W i 0 (.inr (.give 0
      (.layer (.reply (common t sp b {}) (handedTo t sp b i) (fun j => y j i) (sum i) list))))) >>= fun v => pure (th', v)) c := by
    unfold relay
    rw [via_bind, via_each, ran_then o (ran_each o fun j => (opened_via _ _ _ j c c₀).trans (by rw [op j])), via_bind, via_each,
      ran_then o (ran_each o (v := list) fun i => rfl), via_bind, ran_then o (rfl : ran o _ c = (th', c)), via_bind, toAll, via_each]
    simp only [via_tell]; rfl
  exact ⟨th', _, c', _, _, go.trans ((ran_then o r').trans rfl), at',
    fun j => ⟨(sa j).1.next th' _ _ (hb j), rfl, by rw [List.map_append]; cases z j <;> rfl⟩,
    fun j => (if_neg (by have := (sa j).1.pos; omega)).mpr ⟨_, _, _, rfl, hW _ _ _ ({ b' j with seeds := fun _ => none }, _, _) (slim j) rfl⟩⟩

/-! ## Inner steps -/
/-- The first share that the steps l store. -/
def firstStore (own : OutputShares) (l : List Ask) : Option (KeyInfo × Vals) := l.findSome? fun | .store key sh => some (key, sh own) | _ => none
theorem eval_asking (g : (x : Need G) → x.Ans) (own) {P} (p : PostCommit G β) (h : EveryL P Served p) :
    eval g ((asking own p).via fun z => call (Need.ora z)) = ((servedLog (fun z => g (.ora z)) p).2, firstStore own (servedLog (fun z => g (.ora z)) p).1) := by
  rw [eval_via]
  induction p with
  | ask x k ih =>
    cases x with
    | store key sh => rw [asking, eval_map, ih _ (h.2 _)]; rfl
    | spend | offsets => exact h.1.elim
    | _ => exact (eval_bind ..).trans (ih _ (h.2 _))
  | _ => rfl
end MoulinHelped.Sealed.Keys.Seen
