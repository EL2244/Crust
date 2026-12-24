import Refine.MoulinHelped.Join.MsgRun
import Refine.MoulinHelped.Join.StartEval
import Refine.MoulinHelped.Join.TakeNext
import Refine.MoulinHelped.Join.TakeSplit
open MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Refine.Helped.Msg
variable {G : Setup} {β γ : Type}

def wTests (l : Link G) (c : ℕ) (common private' : Bytes) (κ : Wires G → Cut G → Finset (Party G) → W G β) : W G β := do
  let s ← get
  need' l.isOpen
  modify fun s => { s with links := s.links.set c { l with isOpen := false } }
  let some x := l.cut common private' | failure
  if let some y := x.listed l.party then need' (y.2 = (← l.entry l.last y.1))
  let bad ← l.spoiled x
  κ s x bad
def wRest (k : Kit G) (l : Link G) (common : Bytes) (κ : MoulinHelped.Task G → Link G → Cut G → Broadcast G → Finset (Party G) → W G β)
    (s : Wires G) (x : Cut G) (bad : Finset (Party G)) : W G β := do
  let t := l.task
  let sid ← if l.n = 0 then Hash "rid" (l.parts ++ (t.partyList ++ t.receiverList).map x.bytes) else pure l.sid
  let m ← l.facts x s common
  let v := viewed (if l.n = 0 then sid else l.digest) common m
  let l := { l with sid := sid, n := l.n + 1, digest := ← Hash v.1 v.2 }
  let l ← if l.n = 1 then l.keyed k x s else pure l
  let a ← if l.n = 3 ∧ t.attempts ≠ 0 then MoulinHelped.down (.sec (.ask (.g (label "audit") (encode [sid, x.word])))) else pure 0
  let r := l.common x s a common
  let l := { l with ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited
                    masked := if l.n = 19 ∧ l.attempts = 0 ∧ l.task.attempts ≠ 0 then decoded l.task r.list else l.masked }
  κ t l x (marked m r) bad
theorem replyPre_eq (k : Kit G) (l : Link G) (c : ℕ) (common private' : Bytes)
    (κ : MoulinHelped.Task G → Link G → Cut G → Broadcast G → Finset (Party G) → W G β) :
    replyPre k l c common private' κ = wTests l c common private' (wRest k l common κ) := rfl
theorem wRest_eq (k : Kit G) (l : Link G) (common : Bytes) (κ : MoulinHelped.Task G → Link G → Cut G → Broadcast G → Finset (Party G) → W G β) (w x bad) :
    wRest k l common κ w x bad = (if l.n = 0 then Hash "rid" (l.parts ++ (l.task.partyList ++ l.task.receiverList).map x.bytes) else pure l.sid) >>= fun sid =>
      l.facts x w common >>= fun m =>
      Hash (viewed (if l.n = 0 then sid else l.digest) common m).1 (viewed (if l.n = 0 then sid else l.digest) common m).2 >>= fun dg =>
      (if l.n + 1 = 1 then Link.keyed k { l with sid := sid, n := l.n + 1, digest := dg } x w else pure { l with sid := sid, n := l.n + 1, digest := dg }) >>= fun l₁ =>
      (if l₁.n = 3 ∧ l.task.attempts ≠ 0 then MoulinHelped.down (.sec (.ask (.g (label "audit") (encode [sid, x.word])))) else pure 0) >>= fun a =>
      κ l.task { l₁ with
          ditherSalt := if l₁.n = 2 then x.word else l₁.ditherSalt, audited := if l₁.n = 3 then (l₁.common x w a common).audited else l₁.audited
          masked := if l₁.n = 19 ∧ l₁.attempts = 0 ∧ l₁.task.attempts ≠ 0 then decoded l₁.task (l₁.common x w a common).list else l₁.masked }
        x (marked m (l₁.common x w a common)) bad := by
  unfold wRest; dsimp only
  have ib {γ δ : Type} (p : Prop) [Decidable p] (a b : W G γ) (g : γ → W G δ) : (if p then a else b) >>= g = if p then a >>= g else b >>= g := by
    split <;> rfl
  simp only [ib]

def lTests (common private' : Bytes) (κ : Here G → Cut G → Finset (Party G) → Run G γ) : Run G γ := do
  let H ← get; let l := H.l
  let some x := l.cut common private' | lift (halt .malformed)
  if let some y := x.listed l.party then lift (need (y.2 = (← lift (H.entry l.last y.1))) .changed)
  let bad ← lift (H.spoiled x)
  κ H x bad
def lRest (K : Kem) (common : Bytes) (κ : ℕ → Cut G → Broadcast G → Finset (Party G) → Here G → Run G γ)
    (H : Here G) (x : Cut G) (bad : Finset (Party G)) : Run G γ := do
  let l := H.l; let t := l.task
  let sid ← lift (if l.n = 0 then hashAt "rid" (l.parts ++ (t.partyList ++ t.receiverList).map x.bytes) else pure l.sid)
  let dg ← lift (hashAt "view" [if l.n = 0 then sid else l.digest, common])
  let n := l.n
  let l := { l with sid := sid, n := n + 1, digest := dg }
  let H ← lift (if n = 0 then { H with l := l }.keyed K x else pure { H with l := l })
  let a ← lift (if n = 2 ∧ t.attempts ≠ 0 then gAt "audit" [sid, x.word] else pure 0)
  let r := l.common x { pk := fun _ => [] } a common
  let l := { l with ditherSalt := (if n = 1 then x.word else l.ditherSalt), audited := (if n = 2 then r.audited else l.audited) }
  let H := { H with l := l }
  κ n x r bad H
theorem takePre_eq (K : Kem) (common private' : Bytes) (κ : ℕ → Cut G → Broadcast G → Finset (Party G) → Here G → Run G γ) :
    takePre K common private' κ = lTests common private' (lRest K common κ) := rfl
variable (k : Kit G) (X : Tables) (ch : Pick)
theorem runW_get (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (get : W G (Wires G)) w b f = ((some w, w), b, f) := rfl
theorem runW_modify (g : Wires G → Wires G) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (modify g : W G PUnit) w b f = ((some ⟨⟩, g w), b, f) := rfl
theorem runW_failure (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (failure : W G β) w b f = ((none, w), b, f) := rfl
theorem runW_need (p : Prop) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (need' p : W G Unit) w b f = ((if p then some () else none, w), b, f) := by
  unfold need'; split_ifs <;> rfl
theorem runW_map (p : W G β) (g : β → γ) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    runW k X ch (g <$> p) w b f = match runW k X ch p w b f with
      | ((some a, w'), b', f') => ((some (g a), w'), b', f') | ((none, w'), b', f') => ((none, w'), b', f') := by
  rw [map_eq_pure_bind, runW_bind]
  rcases runW k X ch p w b f with ⟨⟨_ | a, w'⟩, b', f'⟩ <;> rfl
theorem runW_filterM_still {δ : Type} (p : δ → W G Bool) (g : δ → Bool) (xs : List δ) (w : Wires G)
    (b : GameState G × Safe G × KemState G) (f : Feed) (hp : ∀ y ∈ xs, runW k X ch (p y) w b f = ((some (g y), w), b, f)) :
    runW k X ch (xs.filterM p) w b f = ((some (xs.filter g), w), b, f) := by
  have aux : ∀ (ys : List δ) (accept : List δ), (∀ y ∈ ys, runW k X ch (p y) w b f = ((some (g y), w), b, f)) →
      runW k X ch (List.filterAuxM p ys accept) w b f = ((some ((ys.filter g).reverse ++ accept), w), b, f) := by
    intro ys
    induction ys with
    | nil => intro accept _; rfl
    | cons y ys ih =>
      intro accept hy
      have e : ((y :: ys).filter g).reverse ++ accept = (ys.filter g).reverse ++ cond (g y) (y :: accept) accept := by
        cases hg : g y <;> simp [hg]
      rw [e, List.filterAuxM, runW_bind, hy y List.mem_cons_self]
      exact ih _ fun z hz => hy z (List.mem_cons_of_mem _ hz)
  unfold List.filterM
  rw [runW_bind, aux xs [] hp]
  simp only [List.append_nil, List.reverse_reverse]; rfl

theorem cut_same {l l' : Link G} (hS : Same l l') (common private' : Bytes) : l.cut common private' = l'.cut common private' := by
  unfold Link.cut; rw [hS.fields, hS.t, hS.party]
theorem tagged_same {l l' : Link G} (hS : Same l l') (nm : String) (i j : Party G) (x : Bytes) :
    l.tagged nm i j x = l'.tagged nm i j x := by
  unfold Link.tagged; rw [hS.t, hS.dg, hS.picks]
def TagsIn : MoulinHelped.Field G → Prop | .echo .. => True | .batched .. => True | _ => False
def tagFails (l : Link G) (H : Here G) (x : Cut G) : (MoulinHelped.Field G × Party G) × Bytes → Bool
  | ((f, j), y) => match f with
    | .echo nm .. => !decide (y = (X.fn (.prf (H.keys j) (label "echo") (encode (l.tagged nm j l.party (x.bytes j))))).read 0 32)
    | .batched nm _ => !decide (y.drop (y.length - 32) =
        (X.fn (.prf (H.keys j) (label "echo") (encode (l.tagged nm j l.party (y.take (y.length - 32)))))).read 0 32)
    | _ => false
theorem runW_spoiled (l : Link G) (H : Here G) (x : Cut G) (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed)
    (hk : ∀ y ∈ x.ps, TagsIn y.1.1 → b.2.1.pairs.getD (l.keys y.1.2) [] = H.keys y.1.2) :
    runW k X ch (l.spoiled x) w b f = ((some (((x.ps.filter (tagFails X l H x)).map (·.1.2)).toFinset), w), b, f) := by
  unfold Link.spoiled
  rw [runW_map, runW_filterM_still k X ch _ (tagFails X l H x) x.ps w b f]
  rintro ⟨⟨fd, j⟩, y⟩ hy
  cases fd with
  | echo nm by' to' f' more =>
    simp only [tagFails]; rw [← hk _ hy trivial]; rfl
  | batched nm x' =>
    simp only [tagFails]; rw [← hk _ hy trivial]; rfl
  | _ => rfl
theorem spoiled_ends (l : Link G) (H : Here G) (x : Cut G) (hS : Same l H.l) (L : Line) :
    EndsP X (H.spoiled x) L (.ok (((x.ps.filter (tagFails X l H x)).map (·.1.2)).toFinset)) L := by
  unfold Here.spoiled
  refine endsP_map (endsP_filterM _ (tagFails X l H x) x.ps L fun y _ L' => ?_) _
  rcases y with ⟨⟨fd, j⟩, y⟩
  cases fd with
  | echo nm by' to' f' more =>
    rw [show tagFails X l H x ((.echo nm by' to' f' more, j), y) = (fun u => !decide (y = u))
      ((X.call (.prf (H.keys j) (label "echo") (encode (H.l.tagged nm j H.l.party (x.bytes j))))).read 0 32) from by
        show (!decide (y = (X.fn (.prf (H.keys j) (label "echo") (encode (l.tagged nm j l.party (x.bytes j))))).read 0 32)) = _
        rw [tagged_same hS, hS.party]; rfl]
    exact endsP_map (endsP_map (endsP_query (ends_fn _ _)) _) _
  | batched nm x' =>
    rw [show tagFails X l H x ((.batched nm x', j), y) = (fun u => !decide (y.drop (y.length - 32) = u))
      ((X.call (.prf (H.keys j) (label "echo") (encode (H.l.tagged nm j H.l.party (y.take (y.length - 32)))))).read 0 32) from by
        show (!decide (y.drop (y.length - 32) = (X.fn (.prf (H.keys j) (label "echo") (encode (l.tagged nm j l.party (y.take (y.length - 32)))))).read 0 32)) = _
        rw [tagged_same hS, hS.party]; rfl]
    exact endsP_map (endsP_map (endsP_query (ends_fn _ _)) _) _
  | _ => exact endsP_pure _ _
theorem next_run_bind_ok {α : Type} {x : Run G α} {g : α → Run G γ} {H H₁ : Here G} {L L₁ : Line} {a : α}
    (h : EndsR X x H L (.ok (a, H₁)) L₁) : next X (Run.prog (x >>= g) H) L = next X (Run.prog (g a) H₁) L₁ := by
  rw [next_run_bind, h.2]
theorem next_run_bind_err {α : Type} {x : Run G α} {g : α → Run G γ} {H : Here G} {L L₁ : Line} {e : Halt}
    (h : EndsR X x H L (.error e) L₁) : next X (Run.prog (x >>= g) H) L = .done (.error e) L₁ := by
  rw [next_run_bind, h.2]

/-- The program ends with one value on every line. -/
def GivesP {α : Type} (p : Prg α) : Prop := ∃ a, ∀ L, EndsP X p L (.ok a) L
theorem gives_pure {α : Type} (a : α) : GivesP X (pure a : Prg α) := ⟨a, endsP_pure a⟩
theorem gives_map {α : Type} {p : Prg α} (g : α → β) (h : GivesP X p) : GivesP X (g <$> p) := let ⟨a, e⟩ := h; ⟨g a, fun L => endsP_map (e L) g⟩
theorem gives_mapM {α : Type} {l : List α} {g : α → Prg β} (hg : ∀ a, GivesP X (g a)) : GivesP X (l.mapM g) :=
  let ⟨v, e⟩ := Classical.axiomOfChoice hg; ⟨l.map v, fun L => endsP_mapM_quiet g v l L fun a _ => e a⟩
theorem gives_fn (f : Fun) : GivesP X (query (.fn f)) := ⟨_, fun L => endsP_query (ends_fn f L)⟩
theorem gives_entry (H : Here G) (b : Message G) (f : MoulinHelped.Field G) : GivesP X (H.entry b f) := by
  cases f <;> try exact gives_pure X _
  simp only [Here.entry]
  split
  exacts [gives_map X _ (gives_mapM X fun _ => gives_map X _ (gives_fn X _)),
    gives_map X _ (gives_mapM X fun _ => gives_map X _ (gives_fn X _)), gives_pure X _]

theorem cut_cs {l : Link G} {common private' : Bytes} {x : Cut G} (hx : l.cut common private' = some x) :
    ∀ y ∈ x.cs, y.1.1 ∈ l.fields ∧ ∀ j, y.1.2 = some j → j ∈ y.1.1.senders l.task := by
  unfold Link.cut at hx
  simp only [Option.bind_eq_bind, Option.pure_def] at hx
  rcases h1 : cutBy _ common with _ | p1 <;> rw [h1] at hx <;> simp only [Option.bind_none, Option.bind_some] at hx
  · exact absurd hx (by simp)
  rcases h2 : cutBy _ private' with _ | p2 <;> rw [h2] at hx <;> simp only [Option.bind_none, Option.bind_some] at hx
  · exact absurd hx (by simp)
  cases hx
  intro y hy
  obtain ⟨hy1, -⟩ := List.of_mem_zip hy
  obtain ⟨z, hz, hzy⟩ := List.mem_map.1 hy1
  obtain ⟨f, hf, hz'⟩ := List.mem_flatMap.1 hz
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz'
  obtain ⟨hq1, -⟩ := List.of_mem_zip hq
  rw [← hzy]
  refine ⟨hf, fun j hj => ?_⟩
  simp only at hj
  rcases List.mem_append.1 hq1 with h | h
  · obtain ⟨j', hj', e⟩ := List.mem_map.1 h
    rw [hj] at e; cases e; exact hj'
  · simp only [List.mem_singleton] at h; rw [h] at hj; cases hj
theorem listed_sends {l : Link G} {common private' : Bytes} {x : Cut G} (hx : l.cut common private' = some x)
    {y : MoulinHelped.Field G × Bytes} (hy : x.listed l.party = some y) : y.1 ∈ l.fields ∧ l.party ∈ y.1.senders l.task := by
  unfold Cut.listed at hy
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
  have hm := List.mem_of_find?_eq_some hz
  have hp := List.find?_some hz
  simp only [decide_eq_true_eq] at hp
  obtain ⟨h1, h2⟩ := cut_cs hx z hm
  exact ⟨h1, h2 _ hp.1⟩

/-- The halts on the form of a reply and on the own entry, after which the party shows nothing. -/
def Mute (e : Halt) : Prop := e = .malformed ∨ e = .changed
variable {k X ch} in
/-- The tests on bytes fail on both sides, or pass on both with the same false tags. -/
theorem tests_join (l : Link G) (H : Here G) (c : ℕ) (common private' : Bytes)
    (κ : Wires G → Cut G → Finset (Party G) → W G β) (κ' : Here G → Cut G → Finset (Party G) → Run G γ)
    (w : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) (L : Line) (hL : L.past = [])
    (hopen : l.isOpen = true) (hS : Same l H.l) (hbare : H.bare = false)
    (hent : ∀ fd ∈ l.fields, l.party ∈ fd.senders l.task →
      Helped.Msg.Alike k X ch { w with links := w.links.set c { l with isOpen := false } } b f L (l.entry l.last fd) (H.entry l.last fd))
    (hk : ∀ x, l.cut common private' = some x → ∀ y ∈ x.ps, TagsIn y.1.1 → b.2.1.pairs.getD (l.keys y.1.2) [] = H.keys y.1.2) :
    (runW k X ch (wTests l c common private' κ) w b f = ((none, { w with links := w.links.set c { l with isOpen := false } }), b, f) ∧
      ∃ e, Mute e ∧ next X (Run.prog (lTests common private' κ') H) L = .done (.error e) L) ∨
    ∃ x, l.cut common private' = some x ∧
      runW k X ch (wTests l c common private' κ) w b f =
        runW k X ch (κ w x (((x.ps.filter (tagFails X l H x)).map (·.1.2)).toFinset))
          { w with links := w.links.set c { l with isOpen := false } } b f ∧
      next X (Run.prog (lTests common private' κ') H) L =
        next X (Run.prog (κ' H x (((x.ps.filter (tagFails X l H x)).map (·.1.2)).toFinset)) H) L := by
  unfold wTests lTests
  rw [runW_bind, runW_get]; try dsimp only
  rw [runW_bind, runW_need, if_pos hopen]; try dsimp only
  rw [runW_bind, runW_modify]; try dsimp only
  rw [next_run_bind, run_get, show next X (pure (Except.ok (H, H)) : Prog Query Query.Ans _) L = .done (.ok (H, H)) L from rfl]
  dsimp only
  rw [← cut_same hS common private', ← hS.party, ← hS.last]
  rcases hx : l.cut common private' with _ | x
  · left
    refine ⟨runW_failure k X ch _ b f, .malformed, .inl rfl, (endsR_lift_err (endsP_halt .malformed L)).2⟩
  · rcases hy : x.listed l.party with _ | y <;> simp only [hy]
    · right
      refine ⟨x, rfl, ?_, ?_⟩
      · try dsimp only
        rw [runW_bind, runW_spoiled k X ch l H x _ b f (hk x hx)]
      · try dsimp only
        exact next_run_bind_ok X (endsR_lift (spoiled_ends X l H x hS L))
    · obtain ⟨e, he1, he2⟩ := hent y.1 (listed_sends hx hy).1 (listed_sends hx hy).2
      have he3 : EndsP X (H.entry l.last y.1) L (.ok e) L := ends_of_exec X hL he2
      by_cases hye : y.2 = e
      · right
        refine ⟨x, rfl, ?_, ?_⟩
        · try dsimp only
          rw [runW_bind, he1]; try dsimp only
          rw [runW_bind, runW_need, if_pos hye]; try dsimp only
          rw [runW_bind, runW_spoiled k X ch l H x _ b f (hk x hx)]
        · try dsimp only
          rw [next_run_bind_ok X (endsR_lift he3), next_run_bind_ok X (endsR_lift (by
            have := endsP_need (X := X) (y.2 = e) .changed L; rwa [if_pos hye] at this))]
          exact next_run_bind_ok X (endsR_lift (spoiled_ends X l H x hS L))
      · left
        refine ⟨?_, .changed, .inr rfl, ?_⟩
        · try dsimp only
          rw [runW_bind, he1]; try dsimp only
          rw [runW_bind, runW_need, if_neg hye]
        · try dsimp only
          rw [next_run_bind_ok X (endsR_lift he3)]
          exact next_run_bind_err X (endsR_lift_err (by
            have := endsP_need (X := X) (y.2 = e) .changed L; rwa [if_neg hye] at this))
end Refine.Helped
