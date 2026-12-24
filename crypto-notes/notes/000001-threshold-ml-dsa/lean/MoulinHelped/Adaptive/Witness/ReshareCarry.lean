import MoulinHelped.Adaptive.Witness.Guard
import MoulinHelped.Adaptive.Witness.Three
/-! # Static paths whose last state holds no name -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness.Reshare
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables)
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
theorem cap_off [Bad] {y : GameState G} {x : Move G} (six : Six x) (hr : ∀ c r p, x ≠ .reply c r p) (hx : ¬ Plain y x) : ∃ r, host real x y = pure (r, y) := by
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
    | peek c r => exact absurd trivial hx
    | fastSign => exact six.elim
    | fastNext => exact six.elim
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
/-- A static path with no opening whose last state holds no name is a path of the game with falls. -/
theorem path_unnamed {z : Stand G} (hz : Calm z) (hw : z.s.fast.waits = []) {xs y}
    (hx : ∀ x ∈ xs, ∀ c ts m, x ≠ .online (.sign c ts m) ∧ ∀ v, x ≠ .online (.fastSign c ts m v)) (h : @Still G (Bad.of z.fallen) g (static z) xs y)
    (hn : ∀ a ∈ y.1.runs, a.own.1.named = fun _ => none) :
    ∃ (ys : List (Act G)) (z' : Stand G), Path g z ys z' ∧ z'.falls = z.falls ∧ static z' = y ∧ Calm z' ∧
      z'.links = z.links ∧ z'.s.fast = z.s.fast ∧ z'.opened = z.opened := by
  generalize hB : Bad.of z.fallen = B at h
  generalize hy : static z = y₀ at h
  induction h generalizing z with
  | nil => exact ⟨[], z, .nil z, rfl, hy, hz, rfl, rfl, rfl⟩
  | cons x y₀ r y' xs y'' hm rest ih =>
    subst hB hy
    let _ := Bad.of z.fallen
    replace ih := fun {z} a b => @ih z a b (fun x m => hx x (List.mem_cons_of_mem _ m)) hn
    have go (x : Move G) (r : x.Reply) (p : Plain (static z) x) (six : Six x) (no : ∀ c ts m, x ≠ .online (.sign c ts m))
        (hm : (r, y') ∈ (fixed g (host real x (static z))).support) : ∃ (ys : List (Act G)) (z' : Stand G), Path g z ys z' ∧ z'.falls = z.falls ∧
          static z' = y'' ∧ Calm z' ∧ z'.links = z.links ∧ z'.s.fast = z.s.fast ∧ z'.opened = z.opened := by
      rw [← same_six z x p six, Up.fixed_map] at hm
      obtain ⟨⟨r', z₁⟩, m, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
      obtain ⟨c, f⟩ := leaves_fixed g (calm_move z x hz p) _ m
      obtain ⟨l₁, l₂, l₃⟩ := leaves_fixed g (six_side z six) _ m
      obtain ⟨ys, z', q, f', e', c', k₁, k₂, k₃⟩ := ih c (l₂ ▸ hw) (by unfold Stand.fallen; rw [f]) (congrArg Prod.snd e)
      exact ⟨_, z', .cons _ _ r' z₁ _ _ m q, f'.trans f, e', c', k₁.trans l₁, k₂.trans l₂, k₃.trans (l₃ no)⟩
    have skip {r'} (e : host real x (static z) = pure (r', static z)) : ∃ (ys : List (Act G)) (z' : Stand G), Path g z ys z' ∧ z'.falls = z.falls ∧
        static z' = y'' ∧ Calm z' ∧ z'.links = z.links ∧ z'.s.fast = z.s.fast ∧ z'.opened = z.opened := by
      rw [e] at hm
      exact ih hz hw rfl (congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 hm)).symm
    by_cases six : Six x
    swap
    · rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | ⟨c, ts, msg, x⟩ | ⟨c, r, x⟩ | _)
      all_goals first | exact (six trivial).elim | skip
      · exact absurd rfl ((hx _ List.mem_cons_self c ts msg).2 x)
      · refine skip (r' := .quiet) ?_
        rw [online_with]
        simp only [State.answer, show (static z).2.fast.waits = [] from hw, List.lookup_nil]
        cases (static z).2.runs[c]? <;> rfl
    by_cases p : Plain (static z) x
    · exact go x r p six (fun c ts m => (hx _ List.mem_cons_self c ts m).1) hm
    by_cases k : ∃ c u v, x = .reply c u v
    · obtain ⟨c, u, v, rfl⟩ := k
      obtain e | e := strip c u v (static z)
      · rw [e] at hm
        exact go (.reply c u { v with named := fun i => if i ∈ G.corrupt then v.named i else none }) r (fun _ _ _ i hi => if_neg hi) trivial (fun _ _ _ => nofun) hm
      · obtain ⟨a, ha, n, -⟩ := marked_still rest (leaves_fixed g e _ hm)
        exact absurd (hn a (List.mem_of_getElem? ha)) n
    · obtain ⟨r', e⟩ := cap_off six (fun c u v e => k ⟨c, u, v, e⟩) p
      exact skip e
end MoulinHelped.Adaptive.Witness.Reshare
