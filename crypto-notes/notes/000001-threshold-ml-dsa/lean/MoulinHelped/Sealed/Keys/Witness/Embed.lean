import MoulinHelped.Sealed.Keys.Witness.Eval
/-! # A network of Sealed/Witness runs alike on stored shares -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority
open MoulinHelped.Sessions (types pairOf)
variable {G : Setup} {α β : Type} {W : Wire G}

/-- The process is on the task t, and has an identifier other than 0 unless it has taken no reply. -/
def Sound (t : Task G) (a : Proc G) : Prop := a.t = t ∧ (a.rid ≠ 0 ∨ a.memory = {})
def Keeps (g : (x : Want G) → x.Ans) (t : Task G) (p : Steps G (Option (Word G × Proc G))) : Prop := ∀ y ∈ eval g p, Sound t y.2
section
variable {g : (x : Want G) → x.Ans} {t : Task G}
theorem Keeps.none : Keeps g t (pure none) := fun _ u => by cases u
theorem Keeps.some {w} {b : Proc G} (h : Sound t b) : Keeps g t (pure (some (w, b))) := fun _ u => by cases u; exact h
theorem Keeps.ite {c : Prop} [Decidable c] {p q} (h : c → Keeps g t p) (h' : Keeps g t q) : Keeps g t (if c then p else q) := by
  split_ifs with u
  exacts [h u, h']
theorem Keeps.bind' {p : Steps G α} {f} (h : Keeps g t (f (eval g p))) : Keeps g t (p >>= f) := fun y u => h y (by rwa [eval_bind] at u)
theorem Keeps.bind {p : Steps G α} {f} (h : ∀ a, Keeps g t (f a)) : Keeps g t (p >>= f) := .bind' (h _)
end
theorem take_sound (g : (x : Want G) → x.Ans) {t} {a : Proc G} (s : Sound t a) (named : ∀ u, g (.hash (.rid a.t u)) ≠ (0 : Dig)) (i) (D : Form G Unit) (l ar x) :
    Keeps g t (a.take i D l ar x) := by
  have busy (w : a.waits = true) : a.rid ≠ 0 := s.2.resolve_right fun e => by simp [Proc.waits, e] at w
  refine .ite (fun _ => .none) ?_
  cases x with
  | first u v => exact .ite (fun _ => .bind fun _ => .ite (fun _ => .some s) (.bind' (.bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ =>
      .some ⟨s.1, .inl (named _)⟩))) .none
  | reply r h tags sum list =>
    refine .ite (fun w => .bind fun _ => .ite (fun _ => .some s) ?_) .none
    have z := busy w
    have (c : Bool) : Keeps g t (if ¬ c ∨ r.request.1 ≠ [] then a.drop .nothing else do
        let th ← want (.hash (.view a.th r (only (taggers a.t a.depth) list)))
        let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r h tags))
        let a := { a with th := th, past := r :: a.past, memory := y.2 }
        match y.1.1 with
        | .sent b => do
          let last := i ∉ a.t.holders ∧ commits a.memory
          let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
          pure (some (.sealed z, { a with live := ¬ last }))
        | .complaint j => a.drop (.complaint j)
        | _ => a.deposit i D) := by
      refine .ite (fun _ => .some s) (.bind fun _ => .bind fun _ => .bind fun y => ?_)
      dsimp only; split
      · exact .bind fun _ => .bind fun _ => .some ⟨s.1, .inl z⟩
      · exact .some ⟨s.1, .inl z⟩
      unfold Proc.deposit; split
      exacts [.bind fun _ => .bind fun _ => .bind fun _ => .some ⟨s.1, .inl z⟩, .some ⟨s.1, .inl z⟩]
    exact .ite (fun _ => .bind this) (.bind this)
  | handed m => exact .ite (fun _ => .bind fun _ => .some s) .none
  | stop => exact .ite (fun _ => .ite (fun _ => .none) (.bind fun _ => .bind fun _ => .bind fun _ => .some s)) .none
  | sign k r =>
    refine .ite (fun w => ?_) .none
    have z : a.rid ≠ 0 := s.2.resolve_right fun e => by simp [ready, e] at w
    unfold Proc.sign; split
    · refine .bind fun _ => .bind fun y z' u => ?_
      rw [eval_pure] at u; split_ifs at u <;> cases u; exact ⟨s.1, .inl z⟩
    · exact .none
  | online k x tags =>
    refine .ite (fun _ => ?_) .none
    unfold Proc.online; split
    · rename_i e
      have z : a.rid ≠ 0 := s.2.resolve_right fun v => by rw [v] at e; cases e
      split
      exacts [.bind fun _ => .bind fun _ => .some ⟨s.1, .inl z⟩, .none]
    · exact .none
  | fast k r =>
    refine .ite (fun _ => ?_) .none
    unfold Proc.fast; split
    · rename_i e
      have z : a.rid ≠ 0 := s.2.resolve_right fun v => by rw [v] at e; cases (Prod.mk.inj e).2
      refine .ite (fun _ => .none) (.bind fun _ => .bind fun _ => ?_)
      split
      exacts [.bind fun _ => .some ⟨s.1, .inl z⟩, .none]
    · exact .none
  | sum k y =>
    show Keeps g t (a.sum i k y)
    unfold Proc.sum; split
    · rename_i e
      have z : a.rid ≠ 0 := s.2.resolve_right fun v => by rw [v] at e; cases (Prod.mk.inj e).1
      split
      · refine .bind fun _ => ?_
        split
        · exact .ite (fun _ => .bind fun _ => .ite (fun _ => .some ⟨s.1, .inl z⟩) (.bind fun _ => .bind fun _ => .some ⟨s.1, .inl z⟩))
            (.bind fun _ => .ite (fun _ => .some ⟨s.1, .inl z⟩) (.bind fun _ => .bind fun _ => .some ⟨s.1, .inl z⟩))
        · exact .some ⟨s.1, .inl z⟩
      · exact .none
    · exact .none

variable (n : ℕ) (key : KeyInfo) (K : Size) (held : Party G → Vals × Ring G)
def said (y : Sealed.Said G) : Said G := { word := y.1, mark := y.2 }
def event : Event (Sealed.layered (formOf W)) → Event (layered W)
  | .step i run x y l => .step i run (x.map id (shift n)) (said y) l
  | .corrupt i => .corrupt i
def store (i : Party G) : Store G := ([(i, key, (held i).1)], 0, 0)
/-- The machines of Sealed/Layer hold the shares that the machines here have stored, after the events base. -/
structure Alike (base : List (Event (layered W))) (c : Config (Sealed.layered (formOf W))) (c' : Config (layered W)) : Prop where
  (clear : Clear c') (clean : ∀ i, ¬ c.log.Corrupt i) (store : ∀ i, (c.state i).1 = store key held i)
  (armed : ∀ i, (c'.state i).2.armed = (c.state i).2.armed) (records : ∀ i, (c'.state i).2.records.lookup key = some (held i))
  procs : ∀ i p, (c'.state i).2.procs (n + p) = ((c.state i).2.procs p).map fun a => ⟨a, (held i).2, (held i).1, 0⟩
  task : ∀ i p, ∀ a ∈ (c.state i).2.procs p, Sound (.batch univ key K) a
  marks : ∀ i run x y l, .step i run x y l ∈ c.log.events → ∀ m ∈ y.2, m.2.1 ≠ 0
  approved : ∀ i, ∀ r ∈ (c.state i).2.armed, ∃ run, c.log.Started i run (.sign r)
  (events : c'.log.events = c.log.events.map (event n) ++ base) (mute : ∀ i run x y l, .step i run (.inl x) y l ∉ base)
/-- The inputs that the network gives. -/
def Fair : Command (types G Unit) ⊕ Sealed.Order G Unit → Prop
  | .inr (.start _ t _) => t = .batch univ key K | .inr (.copy ..) => False | _ => True
variable {n key K held} {o : Tables G} {base : List (Event (layered W))}
theorem Alike.started {c c'} (h : Alike n key K held base c c') (i run t) : c'.log.Started i run t ↔ c.log.Started i run t := by
  refine ⟨fun ⟨y, l, u⟩ => ?_, fun ⟨y, l, u⟩ => ⟨said y, l, h.events ▸ List.mem_append_left _ (List.mem_map.2 ⟨_, u, rfl⟩)⟩⟩
  rw [h.events] at u
  rcases List.mem_append.1 u with u | u
  · obtain ⟨e, m, u⟩ := List.mem_map.1 u
    rcases e with ⟨_, _, x | x, y', _⟩ | _ <;> cases u
    exact ⟨_, _, m⟩
  · exact (h.mute _ _ _ _ _ u).elim
/-- The identifiers of batches are not 0. -/
def Named (o : Tables G) : Prop := ∀ S key K u, o (.inl (.inr (.hash (.rid (.batch S key K) u)))) ≠ (0 : Dig)
theorem Alike.step {c c'} (h : Alike n key K held base c c') (named : Named o) (i) {x} (fair : Fair key K x) (run z) (p : Plain z) :
    let y := Sealed.Seen.stepAt (inner o) c i x; let y' := stepAt o c' i (x.map id (shift n))
    y'.1 = said y.1 ∧ Alike n key K held base ⟨c.log.add (.step i run x y.1 []), update c.state i ((c.state i).1, y.2), ()⟩
      ⟨c'.log.add (.step i run (x.map id (shift n)) y'.1 []), update c'.state i ((0, 0), y'.2), z⟩ := by
  intro y y'
  have main : y'.1 = said y.1 ∧ y'.2.armed = y.2.armed ∧ y'.2.records = (c'.state i).2.records ∧
      (∀ p, y'.2.procs (n + p) = (y.2.procs p).map fun a => ⟨a, (held i).2, (held i).1, 0⟩) ∧ (∀ p, ∀ a ∈ y.2.procs p, Sound (.batch univ key K) a) ∧ (∀ m ∈ y.1.2, m.2.1 ≠ 0) ∧ ∀ r ∈ y.2.armed, r ∈ (c.state i).2.armed ∨ x = .inl (.sign r) := by
    have idle (u : y = ((.nothing, none), (c.state i).2)) (v : y' = ({}, (c'.state i).2)) := (by rw [u, v]; exact ⟨rfl, h.armed i, rfl, h.procs i, h.task i, nofun, fun _ => .inl⟩ :
      y'.1 = said y.1 ∧ y'.2.armed = y.2.armed ∧ y'.2.records = (c'.state i).2.records ∧
        (∀ p, y'.2.procs (n + p) = (y.2.procs p).map fun a => ⟨a, (held i).2, (held i).1, 0⟩) ∧ (∀ p, ∀ a ∈ y.2.procs p, Sound (.batch univ key K) a) ∧ (∀ m ∈ y.1.2, m.2.1 ≠ 0) ∧ ∀ r ∈ y.2.armed, r ∈ (c.state i).2.armed ∨ x = .inl (.sign r))
    have put (q) (b : Proc G) (hb : Sound (.batch univ key K) b) :
        (∀ p, update (c'.state i).2.procs (n + q) (some ⟨b, (held i).2, (held i).1, 0⟩) (n + p) =
          (update (c.state i).2.procs q (some b) p).map fun a => ⟨a, (held i).2, (held i).1, 0⟩) ∧
        ∀ p, ∀ a ∈ update (c.state i).2.procs q (some b) p, Sound (.batch univ key K) a := by
      refine ⟨fun p => ?_, fun p a m => ?_⟩ <;> by_cases u : p = q
      · subst u; rw [update_self, update_self]; rfl
      · rw [update_of_ne u, update_of_ne (by omega)]; exact h.procs i p
      · subst u; rw [update_self] at m; cases m; exact hb
      · rw [update_of_ne u] at m; exact h.task i p a m
    rcases x with x | ⟨q, t, s⟩ | _ | ⟨q, x⟩
    · cases x
      case sign r => exact ⟨rfl, congrArg (r :: ·) (h.armed i), rfl, h.procs i, h.task i, nofun, fun _ m => (List.mem_cons.1 m).symm.imp_right fun u => by rw [u]⟩
      all_goals exact idle rfl rfl
    · obtain rfl : t = _ := fair
      have hold : (c'.state i).2.holds i (.batch univ key K) = some (held i) := (if_pos (mem_univ i)).trans (h.records i)
      have none' : (c'.state i).2.procs (n + q) = none ↔ (c.state i).2.procs q = none := by rw [h.procs]; exact Option.map_eq_none_iff
      by_cases u : (c.state i).2.procs q = none ∧ (Task.batch univ key K : Task G).Ok
      · have adm : Admits i (c.state i).1.1 (.batch univ key K) := ⟨u.2, rfl, mem_univ i, by rw [h.store]; simp [Seen.store, Sessions.share, State.share, Task.parties]⟩
        let v : Dig := eval (inner o) ((Want.nonce s).real i 0 0)
        have e : y = ((.nonce v, none), { (c.state i).2 with procs := update (c.state i).2.procs q (some { t := .batch univ key K, source := s, nonce := v }) }) := by
          simp only [y, Sealed.Seen.stepAt, Sealed.Desk.step, if_pos (And.intro u.1 adm), eval_map]; rw [h.store]; rfl
        have e' : y' = ({ word := .nonce v }, { (c'.state i).2 with procs := (update (c'.state i).2.procs (n + q)
            (some ⟨{ t := .batch univ key K, source := s, nonce := v }, (held i).2, (held i).1, 0⟩)) }) := by
          simp only [y', stepAt, Sum.map_inr, shift, Desk.step, hold]
          rw [if_pos ⟨none'.2 u.1, u.2, mem_union_left _ (mem_univ i)⟩]
          simp only [mates, sort_empty, List.mapM_nil, eval_bind, eval_pure]; rfl
        rw [e, e']; exact ⟨rfl, h.armed i, rfl, (put q _ ⟨rfl, .inr rfl⟩).1, (put q _ ⟨rfl, .inr rfl⟩).2, nofun, fun _ => .inl⟩
      · refine idle ?_ ?_
        · simp only [y, Sealed.Seen.stepAt, Sealed.Desk.step]; rw [if_neg fun v => u ⟨v.1, v.2.1⟩]; rfl
        · simp only [y', stepAt, Sum.map_inr, shift, Desk.step, hold]; rw [if_neg fun v => u ⟨none'.1 v.1, v.2.1⟩]; rfl
    · exact fair.elim
    · have pr := h.procs i q
      cases e : (c.state i).2.procs q with
      | none => exact idle (by simp only [y, Sealed.Seen.stepAt, Sealed.Desk.step, e]; rfl) (by
          rw [e] at pr; simp only [y', stepAt, Sum.map_inr, shift, Desk.step, pr]; rfl)
      | some a =>
        have sd := h.task i q a e
        have ht := sd.1
        rw [e] at pr
        have tk : eval (wishes o i) (Seat.take i W ⟨a, (held i).2, (held i).1, 0⟩ (c'.state i).2.armed (.layer x)) =
            (eval (Sealed.Seen.wants (inner o) i (c.state i).1) (a.take i (formOf W) (c.state i).1.1 (c.state i).2.armed x)).map
              fun y => (y.1, ⟨y.2, (held i).2, (held i).1, 0⟩, none) := by
          simp only [Seat.take, ht, if_true, eval_map, keyIn, h.armed, h.store]; rw [eval_old _ [(i, key, (held i).1)]]; rfl
        have tt := take_sound (Sealed.Seen.wants (inner o) i (c.state i).1) sd (fun u => ht ▸ named _ _ _ u) i (formOf W) (c.state i).1.1 (c.state i).2.armed x
        cases e' : eval (Sealed.Seen.wants (inner o) i (c.state i).1) (a.take i (formOf W) (c.state i).1.1 (c.state i).2.armed x) with
        | none => exact idle (by simp only [y, Sealed.Seen.stepAt, Sealed.Desk.step, e, eval_bind, e']; rfl) (by
            simp only [y', stepAt, Sum.map_inr, shift, Desk.step, pr, Option.map_some, eval_bind, tk, e']; rfl)
        | some b =>
          have u : y = ((b.1, if b.2.depth = 0 then none else some (b.2.t, b.2.rid, a.age)), { (c.state i).2 with
              procs := update (c.state i).2.procs q (some { b.2 with age := if b.2.depth = 0 then 0 else a.age + 1 }) }) := by
            simp only [y, Sealed.Seen.stepAt, Sealed.Desk.step, e, eval_bind, e']; rfl
          have v : y' = ({ word := b.1, mark := if b.2.depth = 0 then none else some (b.2.t, b.2.rid, a.age) }, { (c'.state i).2 with
              procs := update (c'.state i).2.procs (n + q) (some ⟨{ b.2 with age := if b.2.depth = 0 then 0 else a.age + 1 }, (held i).2, (held i).1, 0⟩) }) := by
            simp only [y', stepAt, Sum.map_inr, shift, Desk.step, pr, Option.map_some, eval_bind, tk, e', eval_pure, Option.toList_none, List.append_nil]; rfl
          rw [u, v]
          have pt := put q { b.2 with age := if b.2.depth = 0 then 0 else a.age + 1 } (tt b e')
          refine ⟨rfl, h.armed i, rfl, pt.1, pt.2, fun m w => ?_, fun _ => .inl⟩
          dsimp only at w; split_ifs at w with z <;> cases w
          exact (tt b e').2.resolve_right fun v => z (by simp [Proc.depth, v])
  obtain ⟨e, ar, rc, pr, tk, mk, ap⟩ := main
  have at' {γ : Type} (f : Party G → γ) (v : γ) (P : Party G → γ → Prop) (a : P i v) (b : ∀ j, P j (f j)) (j) : P j (update f i v j) := by
    by_cases u : j = i
    · subst u; rwa [update_self]
    · rw [update_of_ne u]; exact b j
  refine ⟨e, h.clear.step _ _ _ _ _ p, fun j u => h.clean j (by simpa [Log.Corrupt, Log.add] using u), at' c.state _ (fun j s => s.1 = Seen.store key held j) (h.store i) h.store,
    fun j => ?_, at' c'.state _ (fun j s => s.2.records.lookup key = some (held j)) (by dsimp only; rw [rc]; exact h.records i) h.records, fun j => ?_,
    at' c.state _ (fun _ s => ∀ p, ∀ a ∈ s.2.procs p, Sound (.batch univ key K) a) tk h.task,
    fun _ _ _ _ _ m => (List.mem_cons.1 m).elim (fun u => by cases u; exact mk) (h.marks _ _ _ _ _),
    at' c.state _ (fun j s => ∀ r ∈ s.2.armed, ∃ run', (c.log.add (.step i run x y.1 [])).Started j run' (.sign r))
      (fun r m => (ap r m).elim (fun m => let ⟨k, u, l, v⟩ := h.approved i r m; ⟨k, u, l, .tail _ v⟩) fun u => ⟨run, y.1, [], List.mem_cons.2 (.inl (by rw [u]))⟩)
      fun j r m => let ⟨k, u, l, v⟩ := h.approved j r m; ⟨k, u, l, .tail _ v⟩, by rw [e]; exact congrArg (_ :: ·) h.events, h.mute⟩ <;> by_cases u : j = i
  · subst u; dsimp only; rw [update_self, update_self]; exact ar
  · dsimp only; rw [update_of_ne u, update_of_ne u]; exact h.armed j
  · subst u; dsimp only; rw [update_self, update_self]; exact pr
  · dsimp only; rw [update_of_ne u, update_of_ne u]; exact h.procs j
variable (n key K held o base) in
/-- The program gives the same result on both sides. -/
def Sims (p : Sealed.Net (formOf W) α) : Prop := ∀ c c', Alike n key K held base c c' →
  (ran o (p.via (embed W n)) c').1 = (Sealed.Seen.ran (inner o) p c).1 ∧ Alike n key K held base (Sealed.Seen.ran (inner o) p c).2 (ran o (p.via (embed W n)) c').2
theorem via_bind (p : Sealed.Net (formOf W) α) (f : α → Sealed.Net (formOf W) β) : (p >>= f).via (embed W n) = p.via (embed W n) >>= fun a => (f a).via (embed W n) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (congrArg _ (funext ih)).trans (LawfulMonad.bind_assoc (embed W n x) (fun y => (k y).via (embed W n)) fun a => (f a).via (embed W n)).symm
theorem Sims.pure (a : α) : Sims n key K held o base (pure a) := fun _ _ h => ⟨rfl, h⟩
theorem Sims.bind {p : Sealed.Net (formOf W) α} {f : α → Sealed.Net (formOf W) β} (h : Sims n key K held o base p) (h' : ∀ a, Sims n key K held o base (f a)) :
    Sims n key K held o base (p >>= f) := fun c c' u => by
  rw [via_bind, ran_bind, Sealed.Seen.ran_bind, (h c c' u).1]; exact h' _ _ _ (h c c' u).2
theorem Sims.map (f : α → β) {p : Sealed.Net (formOf W) α} (h : Sims n key K held o base p) : Sims n key K held o base (f <$> p) := h.bind fun _ => .pure _
theorem Sims.each {k : ℕ} {f : Fin k → Sealed.Net (formOf W) α} (h : ∀ i, Sims n key K held o base (f i)) : Sims n key K held o base (each k f) := by
  induction k with
  | zero => exact .pure _
  | succ k ih => rw [each_succ]; exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _
theorem sims_point (x : Point G) : Sims n key K held o base (Sealed.point (formOf W) x) := fun _ _ h => ⟨rfl, h⟩
theorem sims_lift (p : Moulin.Proof.Box.X α) : Sims n key K held o base (p.via fun z => (.ask (.oracle (.inl z)) .ret : Sealed.Net (formOf W) _)) := by
  induction p with
  | ret a => exact .pure _
  | draw q k ih => exact fun c c' h => ih _ c c' h
  | ask x k ih => exact fun c c' h => ih _ c c' h
theorem sims_tell (f : Flat o ∧ Named o) (i run) {x} (fair : Fair key K x) : Sims n key K held o base (Sealed.tell (formOf W) i run x) := fun c c' h => by
  by_cases u : x.isLeft → ∀ t, ¬ c.log.Started i run t
  · obtain ⟨z, p, e⟩ := answer_step f.1 h.clear (i := i) (run := run) (x := x.map id (shift n)) fun v t w => u (by cases x <;> simp_all) t ((h.started ..).1 w)
    obtain ⟨e₁, e₂⟩ := h.step f.2 i fair run z p
    have : ran o ((Sealed.tell (formOf W) i run x).via (embed W n)) c' = ((stepAt o c' i (x.map id (shift n))).1.word, _) := (eval_bind ..).trans (by rw [e]; rfl)
    rw [this, Sealed.Seen.ran_tell (inner o) (h.clean i) u]
    exact ⟨congrArg Said.word e₁, e₂⟩
  · have a : eval (inner o) ((Sealed.model (formOf W)).answer (.step i run x) c) = (none, c) := by rw [Model.answer, if_neg fun v => u v.2.2]; rfl
    have b : eval o ((model W).answer (.step i run (x.map id (shift n))) c') = (none, c') := by
      rw [Model.answer, if_neg fun v => u fun w t y => v.2.2 (by cases x <;> simp_all) t ((h.started ..).2 y)]; rfl
    have a' : Sealed.Seen.ran (inner o) (Sealed.tell (formOf W) i run x) c = (.nothing, c) := (eval_bind ..).trans (by rw [a]; rfl)
    have b' : ran o ((Sealed.tell (formOf W) i run x).via (embed W n)) c' = (.nothing, c') := (eval_bind ..).trans (by rw [b]; rfl)
    rw [a', b']; exact ⟨rfl, h⟩
theorem sims_all (f : Flat o ∧ Named o) (p x) : Sims n key K held o base (toAll (formOf W) p x) := .each fun _ => sims_tell f _ _ trivial
theorem sims_relay (f : Flat o ∧ Named o) (dec t sp r x) : Sims n key K held o base (relay (formOf W) dec t sp r x) := by
  refine Sims.bind (.each fun i => ?_) fun _ => Sims.bind (.each fun _ => sims_point _) fun _ => (sims_point _).bind fun _ => (sims_all f _ _).bind fun _ => .pure _
  unfold opened; split
  exacts [.pure _, .map _ (sims_point _), .pure _]
theorem sims_relays (f : Flat o ∧ Named o) (dec t r) : ∀ k m x, Sims n key K held o base (relays (formOf W) dec t r k m x)
  | 0, _, _ => .pure _
  | k + 1, _, _ => (sims_relay f _ _ _ _ _).bind (sims_relays f dec t r k _)
theorem sims_onward (f : Flat o ∧ Named o) (t term x) : Sims n key K held o base (Sealed.onward (formOf W) t term x) := by
  unfold Sealed.onward; split
  exacts [(sims_lift _).bind fun _ => (sims_all f _ _).bind fun _ => .pure _, .pure _]
theorem sims_network (f : Flat o ∧ Named o) (dec) (N : ℕ) (extra j p r) : Sims n key K held o base (network (formOf W) dec key K N extra j p r none none) := by
  have op (th w i) : Sims n key K held o base (opened (formOf W) dec th w i) := by
    unfold opened; split
    exacts [.pure _, .map _ (sims_point _), .pure _]
  refine Sims.bind (Sims.bind (.each fun _ => .map _ (sims_tell f _ _ rfl)) fun _ => (sims_point _).bind fun _ => (sims_point _).bind fun _ =>
    (sims_point _).bind fun _ => .pure _) fun ⟨_, _, _⟩ => (Sims.pure ()).bind fun _ => (sims_all f _ _).bind fun _ => (sims_relays f _ _ _ _ _ _).bind fun _ =>
    ((sims_relay f _ _ _ _ _).bind fun _ => sims_relay f _ _ _ _ _).bind fun _ => Sims.bind (.each fun _ => op _ _ _) fun _ =>
    Sims.bind (.each fun _ => sims_tell f _ _ trivial) fun _ => (sims_lift _).bind fun _ => (sims_all f _ _).bind fun _ => (Sims.pure ()).bind fun _ =>
    (sims_onward f _ _ _).bind fun ⟨_, _⟩ => (sims_onward f _ _ _).bind fun ⟨_, _⟩ => (Sims.pure ()).bind fun _ => (sims_onward f _ _ _).bind fun ⟨_, _⟩ => sims_lift _
end MoulinHelped.Sealed.Keys.Seen
