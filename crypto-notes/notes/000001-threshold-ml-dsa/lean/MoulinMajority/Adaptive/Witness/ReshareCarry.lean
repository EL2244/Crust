import MoulinMajority.Adaptive.Witness.Guard
import MoulinMajority.Adaptive.Witness.Three
/-! # Static paths whose last state holds no name -/
noncomputable section
namespace MoulinMajority.Adaptive.Witness.Reshare
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Correct (Tables)
variable {G : Setup} {g : Tables} {β γ : Type}

def Says (p : State G → X (β × State G)) (Q : β → Prop) : Prop := ∀ s, Leaves (fun r => Q r.1) (p s)
theorem Says.pure {a : β} {Q : β → Prop} (h : Q a) : Says (pure a : StateT (State G) X β) Q := fun _ => h
theorem Says.any (p : State G → X (β × State G)) : Says p fun _ => True := fun _ => leaves_any _
theorem Says.bind {p : StateT (State G) X β} {f : β → StateT (State G) X γ} {P Q} (hp : Says p P) (hf : ∀ b, P b → Says (f b) Q) : Says (p >>= f) Q :=
  fun s => leaves_bind (fun _ h => hf _ h _) (hp s)
theorem Says.map {p : StateT (State G) X β} {f : β → γ} {P} {Q : γ → Prop} (hp : Says p P) (h : ∀ b, P b → Q (f b)) : Says (f <$> p) Q := by
  rw [map_eq_pure_bind]; exact hp.bind fun b u => .pure (h b u)
theorem Says.mono {p : State G → X (β × State G)} {P Q : β → Prop} (hp : Says p P) (h : ∀ b, P b → Q b) : Says p Q :=
  fun s => leaves_mono (fun _ u => h _ u) (hp s)
/-- Run c holds a name that came with its first reply. -/
def Marked (c : ℕ) (w : World G) : Prop := ∃ a ∈ w.runs[c]?, a.own.1.named ≠ (fun _ => none) ∧ a.transcript.past ≠ []
theorem Marked.set {c c' : ℕ} {w w' : World G} (h : Marked c w) {a b : PrepRun G} (ha : w.runs[c']? = some a) (e : w'.runs = w.runs.set c' b)
    (hb : a.transcript.past ≠ [] → b.own.1.named = a.own.1.named ∧ b.transcript.past ≠ []) : Marked c w' := by
  obtain ⟨x, hx, n, p⟩ := h
  by_cases u : c' = c
  · subst u
    obtain rfl : x = a := Option.some.inj ((show some x = _ from hx.symm).trans ha)
    exact ⟨b, by rw [e]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, (hb p).1 ▸ n, (hb p).2⟩
  · exact ⟨x, by rw [e, List.getElem?_set_ne u]; exact hx, n, p⟩
section
variable [Bad]
theorem says_pre (w : World G) (c) (a : PrepRun G) (p : PreCommit G (PrepResult G)) :
    Says (World.settle w real c a p) fun r => ∃ b, r.2.runs = w.runs.set c b ∧ b.own = a.own ∧ b.transcript = a.transcript := by
  cases p with
  | send s k => exact .pure ⟨_, rfl, rfl, rfl⟩
  | fail => exact .pure ⟨_, rfl, rfl, rfl⟩
  | ask x k => exact x.elim
  | done κ =>
    simp only [World.settle, World.commit]
    cases a.transcript.sid with
    | none => exact .pure ⟨_, rfl, rfl, rfl⟩
    | some I =>
      simp only [Option.elim]
      split
      · exact .bind (P := fun w' : World G => w'.runs = w.runs.set c { a with result := some κ }) (.pure rfl) fun w h => .map (.any _) fun _ _ => ⟨_, h, rfl, rfl⟩
      · exact .bind (P := fun w' : World G => w'.runs = w.runs.set c { a with result := some κ }) (.map (.any _) fun _ _ => rfl)
          fun w h => .map (.any _) fun _ _ => ⟨_, h, rfl, rfl⟩
/-- The names that run a takes from a first reply. -/
def taken (a : PrepRun G) (p : Private G) (j : Party G) : Option (PairStreams × PairStreams) :=
  if j ∈ G.corrupt ∨ a.transcript.task matches .keygen _ ∨ j ∈ a.transcript.task.receivers ∨ a.party ∈ a.transcript.task.receivers then p.named j else none
/-- What follows a reply that passes the tests. -/
def goOn (w : World G) (c : ℕ) (a : PrepRun G) (r : Broadcast G) (got : Bool → Party G → Vals) (nm : Party G → Option (PairStreams × PairStreams))
    (k : PreCommit G (PrepResult G)) : StateT (State G) X (Response G × World G) := do
  let n := a.transcript.past.length
  let d : Transcript G := ⟨a.transcript.task, r :: a.transcript.past⟩
  let w ← match d.sid with
    | some I => if (w.tables.lookup I).isSome then pure w else (fun T => { w with tables := (I, T) :: w.tables }) <$> real.table w
    | none => pure w
  let b : PrepRun G := { a with transcript := d, wait := none }
  let v ← if n = 1 ∧ a.party ∈ d.task.rounders ∧ d.task.attempts ≠ 0 then real.dither w b else pure a.own.2
  w.settle real c { b with own := (⟨nm, d.task.receives n a.own.1.received got, ∅⟩, v) } k
theorem says_goOn (w : World G) (c a r got nm k) : Says (goOn w c a r got nm k) fun y => ∃ b, y.2.runs = w.runs.set c b ∧ b.own.1.named = nm ∧ b.transcript.past ≠ [] := by
  have fin (w' : World G) (hw' : w'.runs = w.runs) (b : PrepRun G) (e : b.own.1.named = nm) (e' : b.transcript.past ≠ []) (k) :
      Says (World.settle w' real c b k) fun y => ∃ b, y.2.runs = w.runs.set c b ∧ b.own.1.named = nm ∧ b.transcript.past ≠ [] :=
    (says_pre w' c b k).mono fun _ ⟨b', u, v, x⟩ => ⟨b', hw' ▸ u, v ▸ e, x ▸ e'⟩
  simp only [goOn]
  repeat' split
  all_goals
    refine .bind (P := fun w' : World G => w'.runs = w.runs) (by first | exact .pure rfl | exact .map (.any _) fun _ _ => rfl) fun w' hw' => ?_
    exact .bind (.any _) fun _ _ => fin w' hw' _ rfl (List.cons_ne_nil _ _) _
/-- A reply ends the run whatever it names, or it goes on with the names that it takes. -/
theorem reply_cases {w : World G} {c} {a : PrepRun G} (ha : w.runs[c]? = some a) (r : Broadcast G) (p : Private G) :
    (∃ y, ∃ w' : World G, (w' = w ∨ w' = { w with runs := w.runs.set c { a with wait := none } }) ∧
      ∀ nm, answer Task.plan real (.reply c r { p with named := nm }) w = pure (y, w')) ∨
    ∃ k, ∀ nm, answer Task.plan real (.reply c r { p with named := nm }) w =
      goOn w c a r p.received (if a.transcript.past.length = 0 then taken a { p with named := nm } else a.own.1.named) k := by
  have ht (nm) (ap) : a.take w.tags ap r { p with named := nm } = a.take w.tags ap r p := rfl
  cases hy : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with
  | none => exact .inl ⟨.quiet, w, .inl rfl, fun nm => by simp only [answer, ha, ht, hy]⟩
  | some y =>
    cases hz : (if a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) then .inl .quiet else y) with
    | inl x => exact .inl ⟨_, _, .inr rfl, fun nm => by simp only [answer, ha, ht, hy, hz]; rfl⟩
    | inr k => exact .inr ⟨k, fun nm => by simp only [answer, ha, ht, hy, hz]; rfl⟩
theorem marked_host {c : ℕ} (x : Move G) (y : GameState G) (h : Marked c y.1) : Leaves (fun r => Marked c r.2.1) (host real x y) := by
  cases x with
  | look => exact h
  | online x => rw [online_does]; exact leaves_map (fun _ _ => by exact h) (leaves_any _)
  | abort c' =>
    simp only [host, answer]
    split
    · rename_i a ha; exact h.set ha rfl fun u => ⟨rfl, u⟩
    · exact h
  | start j t =>
    simp only [host, answer]
    refine leaves_map (fun _ u => by exact u) ((?_ : Says _ fun r : Response G × World G => Marked c r.2) y.2)
    refine .bind (.any _) fun b _ => ?_
    split
    · refine (says_pre _ _ _ _).mono fun r ⟨b, u, _⟩ => ?_
      obtain ⟨x, hx, n⟩ := h
      have l := (List.getElem?_eq_some_iff.1 hx).1
      exact ⟨x, by rw [u, List.getElem?_set_ne l.ne', List.getElem?_append_left l]; exact hx, n⟩
    · exact .pure h
  | reply c' r p =>
    cases ha : y.1.runs[c']? with
    | none => simp only [host, answer, ha]; exact h
    | some a =>
      simp only [host]
      obtain ⟨v, w', u, e⟩ | ⟨k, e⟩ := reply_cases ha r p <;> rw [show answer Task.plan real (.reply c' r p) y.1 = _ from e p.named]
      · obtain rfl | rfl := u
        exacts [h, h.set ha rfl fun u => ⟨rfl, u⟩]
      · exact leaves_map (fun _ ⟨b, u, v, x⟩ => h.set ha u fun q => ⟨by rw [v, if_neg (by simpa using q)], x⟩) (says_goOn _ _ _ _ _ _ _ y.2)
theorem marked_still {c : ℕ} {y y' : GameState G} {xs} (h : Still g y xs y') (m : Marked c y.1) : Marked c y'.1 := by
  induction h with
  | nil => exact m
  | cons x y r y₁ xs y₂ hx _ ih => exact ih (leaves_fixed g (marked_host x y m) _ hx)
/-- A reply has the outcomes of the reply with the names for honest parties struck, or it marks its run. -/
theorem strip (c r) (p : Private G) (y : GameState G) :
    host real (.reply c r p) y = host real (.reply c r { p with named := fun i => if i ∈ G.corrupt then p.named i else none }) y ∨
    Leaves (fun u => Marked c u.2.1) (host real (.reply c r p) y) := by
  cases ha : y.1.runs[c]? with
  | none => exact .inl (by simp only [host, answer, ha])
  | some a =>
    simp only [host]
    obtain ⟨v, w', u, e⟩ | ⟨k, e⟩ := reply_cases ha r p <;> rw [show answer Task.plan real (.reply c r p) y.1 = _ from e p.named, e]
    · exact .inl rfl
    · by_cases n : a.transcript.past.length = 0
      · rw [if_pos n, if_pos n]
        by_cases q : taken a p = fun _ => none
        · refine .inl ?_
          have : taken a { p with named := fun i => if i ∈ G.corrupt then p.named i else none } = fun _ => none := funext fun j => by
            have := congrFun q j
            simp only [taken] at this ⊢
            split_ifs at this ⊢ <;> first | rfl | exact this
          rw [this]; exact congrArg (fun nm => _ <$> StateT.run (goOn y.1 c a r p.received nm k) y.2) q
        · exact .inr (leaves_map (fun _ ⟨b, u, v, x⟩ => ⟨b, by rw [u]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, v ▸ q, x⟩)
            (says_goOn _ _ _ _ _ _ _ y.2))
      · rw [if_neg n, if_neg n]; exact .inl rfl
end
theorem cap_off [Bad] {y : GameState G} {x : Move G} (hr : ∀ c r p, x ≠ .reply c r p) (hx : ¬ Plain y x) : ∃ r, host real x y = pure (r, y) := by
  cases x with
  | look => exact absurd trivial hx
  | abort c => exact absurd trivial hx
  | reply c r p => exact absurd rfl (hr c r p)
  | start j t => exact ⟨.quiet, congrArg (_ <$> StateT.run · _) (if_neg fun u => hx u.2.2.2.2)⟩
  | online x =>
    cases x with
    | ora o => exact absurd trivial hx
    | look => exact absurd trivial hx
    | next c r p => exact absurd trivial hx
    | sign c ts msg =>
      have e : State.answer realHooks (.sign c ts msg) y.2 = pure (.quiet, y.2) := by
        simp only [State.answer]
        split
        · rename_i a ha
          split
          · exact if_neg fun u => hx fun b hb => by rw [ha] at hb; cases hb; exact u.2.2.2
          · rfl
        · rfl
      exact ⟨.quiet, by rw [online_does, e]; rfl⟩
/-- The task comes from a valid task that has passed its commit point. -/
def Past (t : Task G) : Prop := ∃ t₀ : Task G, t₀.Ok ∧ t = t₀.afterCommit
def Sourced (z : Stand G) : Prop := (∀ y ∈ z.opened, Past y.2.1) ∧ ∀ y ∈ (tops z.s).1, Past y.2
theorem tops_from [Bad] (x : Move G) (y : GameState G) (h : Fair y) (ok : ∀ a ∈ y.1.runs, a.transcript.task.Ok) (o : ∀ b ∈ (tops y.2).1, Past b.2) :
    Leaves (fun r => ∀ b ∈ (tops r.2.2).1, Past b.2) (host real x y) := by
  cases x with
  | look => exact o
  | abort c => simp only [host, answer]; split <;> exact o
  | start j t => obtain ⟨r, w, e, -⟩ := start_does j t y; rw [e]; exact o
  | reply c r p =>
    refine leaves_mono (fun u v => ?_) (heads_reply c r p y h)
    obtain k | ⟨a, ha, k⟩ := v.2.2 <;> rw [k]
    · exact o
    · exact fun b m => (List.mem_append.1 m).elim (o b) fun e => ⟨_, ok a (List.mem_of_getElem? ha), by rw [List.mem_singleton.1 e]⟩
  | online x =>
    rw [online_does]
    cases x with
    | ora _ => exact fun _ => o
    | look => exact o
    | next c r p => exact leaves_map (fun _ u => by rw [u]; exact o) (tops_next c r p _)
    | sign c ts msg =>
      refine leaves_map (fun _ u => ?_) (tops_sign c ts msg _)
      obtain k | ⟨a, ha, k⟩ := u.1 <;> rw [k]
      · exact o
      · exact fun b m => (List.mem_append.1 m).elim (o b) fun e => o b (List.mem_singleton.1 e ▸ List.mem_map_of_mem (List.mem_of_getElem? ha))
theorem sourced_move {z z' : Stand G} {x : Move G} {r} (hz : Calm z) (hx : @Plain G (Bad.of z.fallen) (static z) x) (h : Sourced z)
    (m : (r, z') ∈ (fixed g (z.answer (.move x))).support) : Sourced z' := by
  let _ := Bad.of z.fallen
  have fair : Fair (static z) := ⟨fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; rw [corrupt_eq]; exact (hz.prep b hb).1, hz.good⟩
  have l := tops_from x (static z) fair (fun a ha => (hz.prep a ha).2) h.2
  rw [← same_move G z x hx] at l
  refine ⟨?_, leaves_fixed g (leaves_of_map l) _ m⟩
  by_cases s : ∃ c ts msg, x = .online (.sign c ts msg)
  · obtain ⟨c, ts, msg, rfl⟩ := s
    refine leaves_fixed g (P := fun u : _ × Stand G => ∀ y ∈ u.2.opened, Past y.2.1) (leaves_map (fun u v y hy => ?_) (kept_open c ts msg _ hz.good)) _ m
    refine (List.mem_append.1 hy).elim (h.1 y) fun hy => ?_
    obtain e | ⟨a, ha, e⟩ := v.2 <;> rw [e] at hy
    · cases hy
    · rw [List.mem_singleton.1 hy]; exact h.2 _ (List.mem_map_of_mem (List.mem_of_getElem? ha))
  · rw [move_opened (fun c ts msg e => s ⟨c, ts, msg, e⟩) m]; exact h.1
/-- A static path whose last state holds no name is a path of the game with falls. -/
theorem path_unnamed {z : Stand G} (hz : Calm z) (ho : Sourced z) {xs y} (h : @Still G (Bad.of z.fallen) g (static z) xs y)
    (hn : ∀ a ∈ y.1.runs, a.own.1.named = fun _ => none) :
    ∃ (ys : List (Act G)) (z' : Stand G), Path g z ys z' ∧ z'.falls = z.falls ∧ static z' = y ∧ Calm z' ∧ Sourced z' := by
  generalize hB : Bad.of z.fallen = B at h
  generalize hy : static z = y₀ at h
  induction h generalizing z with
  | nil => exact ⟨[], z, .nil z, rfl, hy, hz, ho⟩
  | cons x y₀ r y' xs y'' hx rest ih =>
    subst hB hy
    let _ := Bad.of z.fallen
    have go (x : Move G) (r : x.Reply) (p : Plain (static z) x) (hx : (r, y') ∈ (fixed g (host real x (static z))).support) :
        ∃ (ys : List (Act G)) (z' : Stand G), Path g z ys z' ∧ z'.falls = z.falls ∧ static z' = y'' ∧ Calm z' ∧ Sourced z' := by
      rw [← same_move G z x p, Up.fixed_map] at hx
      obtain ⟨⟨r', z₁⟩, m, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
      obtain ⟨c, f⟩ := leaves_fixed g (calm_move z x hz p) _ m
      obtain ⟨ys, z', q, f', e'⟩ := ih c (sourced_move hz p ho m) hn (by unfold Stand.fallen; rw [f]) (congrArg Prod.snd e)
      exact ⟨_, z', .cons _ _ r' z₁ _ _ m q, f'.trans f, e'⟩
    by_cases p : Plain (static z) x
    · exact go x r p hx
    by_cases k : ∃ c u v, x = .reply c u v
    · obtain ⟨c, u, v, rfl⟩ := k
      obtain e | e := strip c u v (static z)
      · rw [e] at hx
        exact go (.reply c u { v with named := fun i => if i ∈ G.corrupt then v.named i else none }) r (fun _ _ _ i hi => if_neg hi) hx
      · obtain ⟨a, ha, n, -⟩ := marked_still rest (leaves_fixed g e _ hx)
        exact absurd (hn a (List.mem_of_getElem? ha)) n
    · obtain ⟨r', e⟩ := cap_off (fun c u v e => k ⟨c, u, v, e⟩) p
      rw [e] at hx
      exact ih hz ho hn rfl (congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 hx)).symm
end MoulinMajority.Adaptive.Witness.Reshare
