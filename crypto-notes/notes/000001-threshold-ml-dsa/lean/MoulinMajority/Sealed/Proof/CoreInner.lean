import MoulinMajority.Sealed.Proof.CoreSteps
noncomputable section
namespace MoulinMajority.Sealed.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {g : Fix G} {K : Keys G} {recs : Shares G} {t : Task G} {x : Sown G} {H : Hist G} {i : Party G}

/-! ## The inner steps on both sides -/
/-- The run in slot k that waits, its last step and message, whatever its kind. -/
def lastOf (m : Memory G) (k : ℕ) : Option (Finset (Party G) × Bool × Bool × Message G) := match m.phases k, m.batch with
  | some a, _ => a.log.head?.map fun y => (y.1.echo, y.1.lists, y.1.spread, y.2)
  | none, some a => if k = 0 then a.log.head?.map fun y => (y.1.echo, y.1.lists, y.1.spread, y.2) else none
  | none, none => none
def echoIn (m : Memory G) (k : ℕ) : Finset (Party G) := (lastOf m k).elim ∅ (·.1)
/-- The tags that an answer y makes on the hash v. -/
def madeBy (i : Party G) (v : Dig) (k : ℕ) (y : Out G × Memory G) : List (Party G × Party G × Dig × Vals) := match y.1.1 with
  | .sent b => if i ∈ echoIn y.2 k then ((List.finRange G.n).map fun j => (i, j, v, b.entry j)).reverse else []
  | _ => []
/-- All runs in m belong to party i, and phases come after a batch. -/
def Owned (i : Party G) (m : Memory G) : Prop :=
  (∀ a ∈ m.batch, a.party = i) ∧ (∀ k, ∀ a ∈ m.phases k, a.party = i) ∧ (m.batch = none → ∀ k, m.phases k = none)
section Left
variable (g i) (rid old new : Dig)
def leftAns (s : Mid G) : (x : Need G) → x.Ans := answers (ora g) (streams g s.keys i rid) (fun j e => echo g s.keys i j new e)
  fun j e y => decide ((j ∈ G.corrupt ∨ (j, i, old, e) ∈ s.made) ∧ y = echo g s.keys j i old e)
def L (p : Code G α) (s : Mid G) : α × Mid G := lefts g i (p.via (needs i rid old new)) s
variable {g i rid old new}
theorem echoAt_eq (s : Mid G) (a b v e) : s.echoAt g a b v e = echo g s.keys a b v e := by unfold Mid.echoAt Mid.echo echo; split <;> rfl
theorem L_bind (p : Code G α) (f : α → Code G β) (s) : L g i rid old new (p >>= f) s = L g i rid old new (f (L g i rid old new p s).1) (L g i rid old new p s).2 := by
  unfold L; rw [Hop.via_bind]; exact runs_bind ..
def isTag : Need G → Bool | .tag .. => true | _ => false
theorem L_still {p : Code G α} (h : Still p) (n : Law.Calls isTag p 0) (s : Mid G) : L g i rid old new p s = (Hop.eval (leftAns g i rid old new s) p, s) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact h.1.elim
  | ask x k ih =>
    have one : runs g true true i (needs i rid old new x) s = (leftAns g i rid old new s x, s) := by
      cases x with
      | ora z => rfl
      | stream t j out =>
        have key : runs (α := Dig) g true true i (want (.runKey j rid)) s = (runKey g s.keys i j rid, s) := (runs_want ..).trans (does_runKey ..)
        cases out <;> exact (runs_bind ..).trans (by rw [key]; exact (runs_want ..).trans (does_pub ..))
      | tag => cases n.1
      | check t j late past e y => exact (runs_want ..).trans ((does_check ..).trans (by rw [echoAt_eq]; rfl))
    refine (runs_bind g true true i s (needs i rid old new x) _).trans ?_
    rw [one]; exact ih _ ⟨h.1 _⟩ (by simpa using n.2 _)
theorem via_each {Z Z' : Type} {W : Z → Type} {W' : Z' → Type} {n : ℕ} (f : Fin n → Prog Z W α) (r : (z : Z) → Prog Z' W' (W z)) :
    (each n f).via r = each n fun j => (f j).via r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, Hop.via_bind, ih]; rfl
def sentBy {O Q : Type} {R : Q → Type} (i : Party G) (v : Dig) (own : O) : PartySteps G O Q R β → List (Party G × Party G × Dig × Vals)
  | .send s _ => if i ∈ s.echo then ((List.finRange G.n).map fun j => (i, j, v, (s.body own).entry j)).reverse else []
  | _ => []
theorem L_send {O Q : Type} {R : Q → Type} (t late) (a : Run G O O Q R β) (e : a.party = i) (p) (s : Mid G) : L g i rid old new (send t late a p) s =
    (sendP (fun j e => echo g s.keys i j new e) a p, { s with made := sentBy i new a.own p ++ s.made }) := by
  cases p with
  | send o k =>
    subst e; unfold send sendP tagsOf sentBy; dsimp only; split_ifs
    · have := runs_tags (g := g) (guard := true) (ideal := true) (i := a.party) (s := s) id new fun j => (o.body a.own).entry j
      simp only [echoAt_eq] at this
      have e : L g a.party rid old new (each G.n fun j => call (Need.tag t j late a.transcript.past ((o.body a.own).entry j))) s = _ :=
        (congrArg (lefts g a.party · s) (via_each ..)).trans this
      rw [L_bind, e]; rfl
    · rfl
  | _ => rfl
/-- The run at a fixed table is the value under the answers, and the tags made are those of the answer. -/
def Ends (g : Fix G) (i : Party G) (rid old new : Dig) (k : ℕ) (p : Code G (Out G × Memory G)) : Prop := ∀ s, L g i rid old new p s =
  (Hop.eval (leftAns g i rid old new s) p, { s with made := madeBy i new k (Hop.eval (leftAns g i rid old new s) p) ++ s.made })
variable {k : ℕ}
theorem Ends.pre {q : Code G α} {f : α → Code G (Out G × Memory G)} (h : Still q) (n : Law.Calls isTag q 0) (h' : ∀ s, Ends g i rid old new k (f (Hop.eval (leftAns g i rid old new s) q))) :
    Ends g i rid old new k (q >>= f) := fun s => by rw [L_bind, L_still h n, eval_bind]; exact h' s s
theorem Ends.quiet {y : Out G × Memory G} (h : ∀ b, y.1.1 ≠ .sent b) : Ends g i rid old new k (pure y) := fun s => by
  have : madeBy i new k y = [] := by unfold madeBy; split; exacts [(h _ ‹_›).elim, rfl]
  rw [eval_pure, this]; rfl
theorem Ends.send {O Q : Type} {R : Q → Type} {t late} {a : Run G O O Q R β} (e : a.party = i) {p} {f : Run G O O Q R β → Memory G}
    (h : ∀ s κ, p = .send s κ → echoIn (f (Sessions.next a a.own p)) k = s.echo) :
    Ends g i rid old new k (send t late a p >>= fun y => pure (y.1, f y.2)) := fun s => by
  rw [L_bind, L_send _ _ _ e, eval_bind, leftAns, eval_send]
  refine Prod.ext rfl (congrArg (fun l => { s with made := l ++ s.made }) ?_)
  cases p with
  | send o κ => simp only [sentBy, madeBy, sendP, Sessions.word, eval_pure, h o κ rfl]
  | _ => rfl
theorem tagless_bind {p : Code G α} {f : α → Code G β} (h : Law.Calls isTag p 0) (h' : ∀ a, Law.Calls isTag (f a) 0) : Law.Calls isTag (p >>= f) 0 := by
  show Law.Calls isTag (p.bind f) 0
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r => by simpa using ih r (by simpa using h.2 r)⟩
theorem tagless_each {n : ℕ} {f : Fin n → Code G α} (h : ∀ j, Law.Calls isTag (f j) 0) : Law.Calls isTag (each n f) 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact tagless_bind (h 0) fun _ => tagless_bind (ih fun j => h j.succ) fun _ => trivial
theorem took_word {O Q : Type} {R : Q → Type} {a : Run G O O Q R β} {r h ok y} (e : Sessions.took a r h ok = some (.inl y)) : y = .quiet ∨ ∃ j, y = .complaint j := by
  unfold Sessions.took at e
  split at e
  swap; · cases e
  dsimp only at e
  generalize Finset.min (α := Party G) _ = n at e
  split_ifs at e <;> cases n <;> cases e <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
theorem untagged {p : X α} : Law.Calls isTag (p.via (R' := Need.Ans) fun z => call (Need.ora (G := G) z)) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem Ends.proceed {t} {a : Phase G} (e : a.party = i) {p} {f : Phase G → Memory G} (h : ∀ b, (f b).phases k = some b) :
    Ends g i rid old new k (proceed t a p >>= fun y => pure (y.1, f y.2)) := by
  rw [Sessions.proceed, LawfulMonad.bind_assoc]
  exact .pre ((still_asked p).via fun z => .call (Need.ora z)) untagged fun _ => .send e fun s κ u => by simp [echoIn, lastOf, h, u, Sessions.next]
theorem hear_untagged {O Q : Type} {R : Q → Type} (t late) (a : Run G O O Q R β) (r h tags) : Law.Calls isTag (hear t late a r h tags) 0 := by
  unfold hear; split
  · exact tagless_bind (tagless_each fun j => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial
  · trivial
theorem ends_step (level) {m : Memory G} (own : Owned i m) (l c) (y : Command (types G V) ⊕ In G) : Ends g i rid old new k (Sessions.step level i l c m k y) := by
  have idle' : Ends g i rid old new k (idle m) := .quiet nofun
  rcases step_cases i level k y with e | ⟨t, rfl, e⟩ | ⟨r, h, tags, rfl⟩ | ⟨n, r, ts, rfl, e⟩ | e
  · rw [e]; exact idle'
  · rw [e]; unfold Sessions.begin; split_ifs with u
    swap; · exact idle'
    refine .pre (Still.each fun j => Still.bind (.call (Need.stream _ j true)) fun _ => Still.bind (.call (Need.stream _ j false)) fun _ => .ret _)
      (tagless_each fun j => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) fun _ => ?_
    dsimp only
    refine Ends.send (f := fun b => { m with batch := some b }) (by rfl) fun s κ v => ?_
    simp [echoIn, lastOf, own.2.2 u.1 0, v, Sessions.next]
  · rcases e : m.batch with _ | a
    · have : Sessions.step (V := V) level i l c m k (.inr (.reply r h tags)) = idle m := by cases k <;> simp only [Sessions.step, e]
      rw [this]; exact idle'
    by_cases q : r.request.1 ≠ []
    · simp only [Sessions.step, e, if_pos q]; exact idle'
    rcases e' : m.phases k with _ | b
    · by_cases z : k = 0
      swap; · simp only [Sessions.step, e, if_neg q, e', if_neg z]; exact idle'
      simp only [Sessions.step, e, if_neg q, e', if_pos z]
      subst z
      refine .pre (still_hear ..) (hear_untagged ..) fun s => ?_
      rw [leftAns, eval_hear]
      rcases u : Sessions.took _ _ _ _ with _ | y | p
      · exact idle'
      · exact .quiet fun b v => by rcases took_word u with rfl | ⟨_, rfl⟩ <;> cases v
      cases p with
      | done κ =>
        show Ends _ _ _ _ _ _ (commit ..); unfold commit; dsimp only; split
        · exact Ends.proceed (f := fun b => ⟨some (tookEarly i c a r h), update m.phases 0 (some b)⟩) (by rfl) fun _ => by simp
        · exact idle'
      | send o κ =>
        refine Ends.send (p := .send o κ) (a := tookEarly i c a r h) (f := fun b => { m with batch := some b }) (own.1 a e) fun s κ v => ?_
        cases v; simp [echoIn, lastOf, e', Sessions.next]
      | fail => exact .quiet nofun
      | ask x => exact x.elim
    · simp only [Sessions.step, e, if_neg q, e']
      refine .pre (still_hear ..) (hear_untagged ..) fun s => ?_
      rw [leftAns, eval_hear]
      rcases u : Sessions.took _ _ _ _ with _ | y | p
      · exact idle'
      · exact .quiet fun b v => by rcases took_word u with rfl | ⟨_, rfl⟩ <;> cases v
      · exact Ends.proceed (a := tookLate b r) (f := fun b => { m with phases := update m.phases k (some b) }) (own.2.1 k b e') fun _ => by simp
  · rw [e]; rcases m.batch with _ | a
    · exact idle'
    rcases m.phases 0 with _ | b
    · exact idle'
    show Ends _ _ _ _ _ _ (Sessions.sign ..); unfold Sessions.sign; split
    · split_ifs
      · refine Ends.proceed (f := fun b => { m with phases := update _ (n + 1) (some b) }) (by rfl) fun _ => by simp
      · exact idle'
    · exact idle'
  · rw [e]; rcases m.batch with _ | a
    · exact idle'
    · exact .quiet fun b => by dsimp only; split_ifs <;> nofun
end Left
theorem lefts_inner (a : Proc G) (own : Owned i a.memory) (l c old new k y) (s : Mid G) :
    let r := Hop.eval (answers (ora g) (streams g s.keys i a.rid)
      (fun j e => echo g s.keys i j new e) fun j e y => decide ((j ∈ G.corrupt ∨ (j, i, old, e) ∈ s.made) ∧ y = echo g s.keys j i old e))
      (Sessions.step (V := V) D.level i l c a.memory k y)
    lefts g i (a.inner i D l c old new k y) s = (r, { s with made := madeBy i new k r ++ s.made }) := ends_step D.level own l c y s
theorem rights_next {p : Calls G α} {a σ σ'} (f : α → Calls G β) (h : rights g p σ = .pure (a, σ')) : rights g (p >>= f) σ = rights g (f a) σ' := by
  rw [rights, serve_bind', fixed_bind]; exact (congrArg (PMF.bind · _) h).trans (PMF.pure_bind ..)
theorem rights_still {r : (x : Need G) → Calls G x.Ans} {ans : (x : Need G) → x.Ans} {σ} (h : ∀ x, rights g (r x) σ = .pure (ans x, σ)) {p : Code G α} (s : Still p) :
    rights g (p.via r) σ = .pure (Hop.eval ans p, σ) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact s.1.elim
  | ask x k ih => exact (rights_next (p := r x) _ (h x)).trans (ih _ ⟨s.1 _⟩)
theorem via_via {Z Z' Z'' : Type} {W : Z → Type} {W' : Z' → Type} {W'' : Z'' → Type} (p : Prog Z W α) (r : (z : Z) → Prog Z' W' (W z))
    (r' : (z : Z') → Prog Z'' W'' (W' z)) : (p.via r).via r' = p.via fun z => (r z).via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact (Hop.via_bind ..).trans (congrArg (r x |>.via r').bind (funext ih))
theorem rights_inner (_ : i ∉ G.corrupt) (b : Books D) (shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → b.key i j = K.1 (pairOf i j))
    (a : Proc G) (l c old new k y) (σ : Under G) : rights g ((a.inner i D l c old new k y).via (b.mock i)) σ =
      .pure (Hop.eval (answers (ora g) 0 (fun _ _ => 0) fun j e y => decide ((j ∈ G.corrupt ∨ (j, i, old, e) ∈ b.made) ∧ y = echo g K j i old e))
        (Sessions.step (V := V) D.level i l c a.memory k y), σ) := by
  rw [Proc.inner, via_via]
  refine rights_still (fun x => ?_) (still_step ..)
  cases x with
  | ora z => rfl
  | stream t j out => cases out <;> rfl
  | tag => rfl
  | check t j late past e y =>
    have key : rights g (b.echo j i old e) σ = .pure (echo g K j i old e, σ) := by
      unfold Books.echo echo; split_ifs with u
      · rw [shown j i u]; rfl
      · rfl
    refine (congrArg (rights g · σ) (show _ = b.mock i (.check j old e y) from bind_pure _)).trans ?_
    simp only [Books.mock, answers]
    split_ifs with u
    · exact (rights_next _ key).trans (congrArg (fun v => PMF.pure (v, σ)) (decide_eq_decide.2 (and_iff_right u).symm))
    · exact congrArg (fun v => PMF.pure (v, σ)) (decide_eq_false fun v => u v.1).symm
/-- The tests on a reply in slot k pass: the own entry is listed, and each tag of the echo passes. -/
def Passes' (m : Memory G) (k : ℕ) (i : Party G) (r : Broadcast G) (h : Bool → Party G → Vals) (tags : Party G → Mac) (ok : Party G → Vals → Mac → Bool) : Prop :=
  ∀ y ∈ lastOf m k, let l := if y.2.2.1 then h false else r.list
    (y.2.1 → l i = y.2.2.2.entry i) ∧ ∀ j ∈ y.1.erase i, ok j (l j) (tags j)
variable {o : Oracles} {κ τ ok} {l : Shares G} {c : Sessions.Coins G} {m m' : Memory G}

section Took
variable {O Q : Type} {R : Q → Type} {a : Run G O O Q R β} {r : Broadcast G} {h : Bool → Party G → Vals} {f : Party G → Vals → Bool}
/-- The tests of the run a pass. -/
def Clears (a : Run G O O Q R β) (r : Broadcast G) (h : Bool → Party G → Vals) (f : Party G → Vals → Bool) : Prop :=
  ∀ y ∈ a.log.head?, let l := if y.1.spread then h false else r.list
    (y.1.lists → l a.party = y.2.entry a.party) ∧ ∀ j ∈ y.1.echo.erase a.party, f j (l j)
theorem took_clear (u : Clears a r h f) : Sessions.took a r h f =
    a.wait.bind fun k => a.log.head?.map fun y => .inr (k r (if y.1.spread then h false else r.list)) := by
  unfold Sessions.took
  rcases a.wait with _ | k
  · rfl
  rcases e : a.log.head? with _ | ⟨s, b⟩
  · rfl
  obtain ⟨u₁, u₂⟩ := u _ e
  dsimp only at u₁ u₂ ⊢
  rw [if_neg fun v => v.2 (u₁ v.1), filter_false_of_mem fun j v => by simp [u₂ j v]]; rfl
theorem took_stop (u : ¬ Clears a r h f) : Sessions.took a r h f = none ∧ a.wait = none ∨ ∃ y, Sessions.took a r h f = some (.inl y) := by
  unfold Sessions.took
  rcases a.wait with _ | k
  · exact .inl ⟨rfl, rfl⟩
  rcases e : a.log.head? with _ | ⟨s, b⟩
  · exact (u fun y v => by rw [e] at v; cases v).elim
  refine .inr ?_
  dsimp only
  generalize hl : (if s.spread then h false else r.list) = l
  split_ifs with v
  · exact ⟨_, rfl⟩
  rcases w : Finset.min (α := Party G) _ with _ | j
  · refine (u fun y z => ?_).elim
    cases e.symm.trans z
    rw [hl]
    exact ⟨fun z => by_contra fun z' => v ⟨z, z'⟩, fun j z => by_contra fun z' => by
      have := min_eq_top.1 w; rw [filter_eq_empty_iff] at this; exact this z (by simpa using z')⟩
  · exact ⟨_, rfl⟩
end Took
theorem clears_late {k b r h tags} (own : Owned i m) (e : m.phases k = some b) : Passes' m k i r h tags ok ↔ Clears b r h fun j e => ok j e (tags j) := by
  simp only [Passes', Clears, lastOf, e, own.2.1 k b e, Option.mem_def, Option.map_eq_some_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
theorem clears_early {a r h tags} (own : Owned i m) (e' : m.phases 0 = none) (e : m.batch = some a) : Passes' m 0 i r h tags ok ↔ Clears a r h fun j e => ok j e (tags j) := by
  simp only [Passes', Clears, lastOf, e, e', own.1 a e, if_true, Option.mem_def, Option.map_eq_some_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
theorem sent_tags {O Q : Type} {R : Q → Type} (a : Run G O O Q R β) (e : a.party = i) (p) {E : Finset (Party G)} (u : ∀ s k, p = .send s k → E = s.echo) (b)
    (v : (sendP τ a p).1.1 = .sent b) : (sendP τ a p).1.2 = if i ∈ E then fun j => τ j (b.entry j) else 0 := by
  cases p with
  | send s k => cases v; rw [u s k rfl, ← e]; rfl
  | _ => cases v
/-- A reply that passes acts as under tests that all pass, but for the tags. -/
theorem reply_pass {k r h tags} (own : Owned i m) (p : Passes' m k i r h tags ok) :
    let y := Hop.eval (answers o κ τ ok) (Sessions.step (V := V) D.level i l c m k (.inr (.reply r h tags)))
    let y' := Hop.eval (answers o κ (fun _ _ => 0) fun _ _ _ => true) (Sessions.step (V := V) D.level i l c m k (.inr (.reply r h 0)))
    y.1.1 = y'.1.1 ∧ y.2 = y'.2 ∧ ∀ b, y.1.1 = .sent b → y.1.2 = if i ∈ echoIn y.2 k then fun j => τ j (b.entry j) else 0 := by
  intro y y'
  simp only [y, y', eval_reply]
  rcases e : m.batch with _ | a
  · exact ⟨rfl, rfl, nofun⟩
  by_cases q : r.request.1 ≠ []
  · simp only [if_pos q]; exact ⟨trivial, trivial, nofun⟩
  simp only [if_neg q]
  rcases e' : m.phases k with _ | b
  swap
  · have u := (clears_late own e').1 p
    simp only [eval_after, took_clear u, took_clear (f := fun _ _ => true) fun y v => ⟨(u y v).1, fun _ _ => rfl⟩]
    rcases b.wait with _ | κ'
    · exact ⟨rfl, rfl, nofun⟩
    rcases b.log.head? with _ | y
    · exact ⟨rfl, rfl, nofun⟩
    simp only [Option.bind_some, Option.map_some]
    exact ⟨rfl, rfl, sent_tags (tookLate b r) (own.2.1 k b e') _ fun s k v => by simp [echoIn, lastOf, sendP, v, Sessions.next]⟩
  by_cases z : k = 0
  swap; · simp only [if_neg z]; exact ⟨trivial, trivial, nofun⟩
  simp only [if_pos z]
  subst k
  have u := (clears_early own e' e).1 p
  simp only [eval_before, took_clear u, took_clear (f := fun _ _ => true) fun y v => ⟨(u y v).1, fun _ _ => rfl⟩]
  rcases a.wait with _ | κ'
  · exact ⟨rfl, rfl, nofun⟩
  rcases a.log.head? with _ | y
  · exact ⟨rfl, rfl, nofun⟩
  simp only [Option.bind_some, Option.map_some]
  generalize κ' r _ = q
  cases q with
  | done z =>
    by_cases w : Batched (tookEarly i c a r h).transcript.afterCommit.task
    · obtain ⟨S, key, n, w⟩ := w
      simp only [onEarly, commit_batch w]
      exact ⟨rfl, rfl, sent_tags _ rfl _ fun s k v => by simp [echoIn, lastOf, sendP, v, Sessions.next]⟩
    · simp only [onEarly, commit_idle w]; exact ⟨trivial, trivial, nofun⟩
  | send s k => exact ⟨rfl, rfl, sent_tags (tookEarly i c a r h) (own.1 a e) _ fun s k v => by cases v; simp [echoIn, lastOf, sendP, e', onEarly, Sessions.next]⟩
  | fail => exact ⟨rfl, rfl, nofun⟩
  | ask x => exact x.elim
theorem reply_commits {r h tags} (ns : ∀ b, (Hop.eval (answers o κ τ ok) (Sessions.step (V := V) D.level i l c m 0 (.inr (.reply r h tags)))).1.1 ≠ .sent b) :
    commits (Hop.eval (answers o κ τ ok) (Sessions.step (V := V) D.level i l c m 0 (.inr (.reply r h tags)))).2 → commits m := by
  rw [eval_reply] at ns ⊢
  rcases e : m.batch with _ | a
  · exact id
  rw [e] at ns
  dsimp only at ns ⊢
  by_cases q : r.request.1 ≠ []
  · rw [if_pos q]; exact id
  rw [if_neg q] at ns ⊢
  rcases e' : m.phases 0 with _ | b
  · rw [e'] at ns
    simp only [if_true, eval_before] at ns ⊢
    generalize Sessions.took a r h _ = y at ns ⊢
    rcases y with _ | y | p
    · exact id
    · simp only [commits, e', e, Option.any_some]; exact id
    cases p with
    | done y =>
      simp only [onEarly, commitP]
      split
      · simp [commits]
      · exact id
    | send s k => exact (ns _ rfl).elim
    | fail => simp only [onEarly, commits, e', e, Option.any_some]; exact id
    | ask x k => exact x.elim
  · simp only [eval_after]
    split
    · exact id
    all_goals simp [commits]
/-- A reply that fails sends nothing, and ends the run of its slot alone. -/
theorem reply_fail {k r h tags} (own : Owned i m) (p : ¬ Passes' m k i r h tags ok) :
    let y := Hop.eval (answers o κ τ ok) (Sessions.step (V := V) D.level i l c m k (.inr (.reply r h tags)))
    (y.1.1 = .quiet ∨ ∃ j, y.1.1 = .complaint j) ∧ ready y.2 = ready m ∧ (k ≠ 0 → y.2.batch = m.batch) ∧ (∀ k' ≠ k, y.2.phases k' = m.phases k') ∧
      (r.request.1 = [] → ∀ a ∈ y.2.phases k, a.wait = none) := by
  intro y
  simp only [y, eval_reply]
  have bad (u : lastOf m k = none) : False := p fun y v => by rw [u] at v; cases v
  rcases e : m.batch with _ | a
  · exact ⟨.inl rfl, rfl, fun _ => e, fun _ _ => rfl, fun _ b v => by cases (own.2.2 e k).symm.trans v⟩
  by_cases q : r.request.1 ≠ []
  · dsimp only; rw [if_pos q]; exact ⟨.inl rfl, rfl, fun _ => e, fun _ _ => rfl, fun u => (q u).elim⟩
  simp only [if_neg q]
  rcases e' : m.phases k with _ | b
  · by_cases z : k = 0
    swap; · exact (bad (by simp [lastOf, e, e', z])).elim
    subst z
    simp only [if_true, eval_before]
    rcases took_stop (mt (clears_early own e' e).2 p) with ⟨u, -⟩ | ⟨y, u⟩ <;> rw [u]
    · exact ⟨.inl rfl, rfl, fun _ => e, fun _ _ => rfl, fun _ b v => by cases e'.symm.trans v⟩
    · exact ⟨took_word u, rfl, fun v => (v rfl).elim, fun _ _ => rfl, fun _ b v => by cases e'.symm.trans v⟩
  · simp only [eval_after]
    rcases took_stop (mt (clears_late own e').2 p) with ⟨u, w⟩ | ⟨y, u⟩ <;> rw [u]
    · exact ⟨.inl rfl, rfl, fun _ => e, fun _ _ => rfl, fun _ b v => by cases e'.symm.trans v; exact w⟩
    refine ⟨took_word u, ?_, fun _ => e, fun k' v => update_of_ne v .., fun _ b v => by cases (update_self ..).symm.trans v; rfl⟩
    by_cases z : k = 0
    · subst z; simp [ready, e', tookLate]
    · simp [ready, update_of_ne (Ne.symm z)]
theorem next_party {O Q : Type} {R : Q → Type} (a : Run G O O Q R β) (own p) : (Sessions.next a own p).party = a.party := by cases p <;> rfl
theorem Owned.late (own : Owned i m) (b : m.batch.isSome) {k a} (e : a.party = i) : Owned i { m with phases := update m.phases k (some a) } :=
  ⟨own.1, fun n c v => by
    by_cases z : n = k
    · subst z; cases (update_self ..).symm.trans v; exact e
    · exact own.2.1 n c ((update_of_ne z ..).symm.trans v), fun u => by rw [show m.batch = none from u] at b; cases b⟩
theorem Owned.early (own : Owned i m) {a} (e : a.party = i) : Owned i { m with batch := some a } := ⟨fun _ v => by cases v; exact e, own.2.1, nofun⟩
/-- Each step keeps the runs with their party. -/
theorem owned_step {k y} (own : Owned i m) : Owned i (Hop.eval (answers o κ τ ok) (Sessions.step (V := V) D.level i l c m k y)).2 := by
  rcases step_cases i D.level k y with e | ⟨t, rfl, e⟩ | ⟨r, h, tags, rfl⟩ | ⟨n, r, ts, rfl, e⟩ | e
  · rw [e]; exact own
  · rw [e, eval_begin]; split_ifs
    exacts [own.early (next_party ..), own]
  · rw [eval_reply]
    rcases e : m.batch with _ | a
    · exact own
    dsimp only
    by_cases q : r.request.1 ≠ []
    · rw [if_pos q]; exact own
    rw [if_neg q]
    rcases e' : m.phases k with _ | b <;> dsimp only
    · split_ifs
      swap; · exact own
      rw [eval_before]
      rcases Sessions.took _ _ _ _ with _ | y | p
      · exact own
      · exact own.early (own.1 a e)
      cases p with
      | done y =>
        by_cases w : Batched (tookEarly i c a r h).transcript.afterCommit.task
        swap; · simp only [onEarly, commit_idle w]; exact own
        obtain ⟨S, key, n, w⟩ := w
        simp only [onEarly, commit_batch w]
        exact (own.early (a := tookEarly i c a r h) (own.1 a e)).late rfl (next_party ..)
      | ask x => exact x.elim
      | send s k => exact own.early (own.1 a e)
      | fail => exact own.early (own.1 a e)
    · rw [eval_after]
      rcases Sessions.took _ _ _ _ with _ | y | p
      · exact own
      · exact own.late (by rw [e]; rfl) (own.2.1 k b e')
      · exact own.late (by rw [e]; rfl) ((next_party ..).trans (own.2.1 k b e'))
  · rw [e]
    rcases u : m.batch with _ | a
    · exact own
    rcases v : m.phases 0 with _ | b
    · exact own
    simp only [Option.elim_some]
    by_cases w : ∃ S key n pool, b.transcript.task = .batch S key n ∧ b.result = some (some pool)
    swap; · rw [sign_idle w]; exact own
    obtain ⟨S, key, n', pool, w₁, w₂⟩ := w
    rw [eval_sign w₁ w₂]; split_ifs
    swap; · exact own
    exact (own.late (k := 0) (a := { b with result := some (some (less pool ts)) }) (by rw [u]; rfl) (own.2.1 0 b v)).late (by rw [show _ = m.batch from rfl, u]; rfl) (next_party ..)
  · rw [e]
    rcases u : m.batch with _ | a
    exacts [own, own.early (own.1 a u)]
/-- Answers of one kind. -/
def Kin (y y' : Response G) : Prop := y = y' ∧ (y = .quiet ∨ ∃ j, y = .complaint j) ∨ (∃ b b', y = .sent b ∧ y' = .sent b') ∨
  ∃ a b a' b', y = .disclosed a b ∧ y' = .disclosed a' b'
theorem Kin.quiet : Kin (.quiet : Response G) .quiet := .inl ⟨rfl, .inl rfl⟩
section Like
variable {O Q : Type} {R : Q → Type} {a a' : Run G O O Q R β}
theorem Like.send (h : Like a a') (τ τ') (p) : Kin (sendP τ a p).1.1 (sendP τ' a' p).1.1 ∧ Like (sendP τ a p).2 (sendP τ' a' p).2 ∧
    (sendP τ a p).2.own = a.own ∧ (sendP τ' a' p).2.own = a'.own := by
  cases p with
  | send s k => exact ⟨.inr (.inl ⟨_, _, rfl, rfl⟩), ⟨h.1, h.2, rfl, h.4, rfl⟩, rfl, rfl⟩
  | done b => exact ⟨.quiet, ⟨h.1, h.2, h.3, rfl, h.5⟩, rfl, rfl⟩
  | _ => exact ⟨.quiet, h, rfl, rfl⟩
theorem Like.symm (h : Like a a') : Like a' a := ⟨h.1.symm, h.2.symm, h.3.symm, h.4.symm, h.5.symm⟩
theorem Like.heads (h : Like a a') : a.log.head? = none ∧ a'.log.head? = none ∨ ∃ s b b', a.log.head? = some (s, b) ∧ a'.log.head? = some (s, b') := by
  have := h.5
  rcases u : a.log.head? with _ | ⟨s, b⟩ <;> rcases u' : a'.log.head? with _ | ⟨s', b'⟩ <;> rw [u, u'] at this <;> cases this
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨_, _, _, rfl, rfl⟩]
theorem Like.took (h : Like a a') {r x f f'} (hd : a'.log.head?.map (·.2) = a.log.head?.map (·.2))
    (u : ∀ y ∈ a.log.head?, ∀ j ∈ y.1.echo.erase a.party, ∀ e, f' j e = f j e) : Sessions.took a' r x f' = Sessions.took a r x f := by
  have e : a'.log.head? = a.log.head? := by
    have := h.head
    rcases e : a.log.head? with _ | y <;> rcases e' : a'.log.head? with _ | y' <;> simp_all [Prod.ext_iff]
  unfold Sessions.took
  rw [h.wait, e, h.party]
  rcases a.wait with _ | k
  · rfl
  rcases v : a.log.head? with _ | ⟨s, b⟩
  · rfl
  dsimp only
  rw [filter_congr fun j w => by rw [u _ v j w]]
end Like
theorem Shade.late (sh : Shade m m') {k a a'} (h : Like a a') : Shade { m with phases := update m.phases k (some a) } { m' with phases := update m'.phases k (some a') } :=
  ⟨sh.1, fun n => by
    by_cases c : n = k
    · subst c; exact .inr ⟨a, a', update_self .., update_self .., h⟩
    · simp only [update_of_ne c]; exact sh.2 n⟩
theorem share_pub {l l' : Shares G} (pub : l'.map (fun z => (z.1, z.2.1)) = l.map fun z => (z.1, z.2.1)) (t : Task G) (i) :
    (share l' t i).isSome = (share l t i).isSome := by
  have (key : KeyInfo) (l : Shares G) : (l.find? fun y => y.1 = i ∧ y.2.1 = key).isSome = ((l.map fun z => (z.1, z.2.1)).any fun y => y.1 = i ∧ y.2 = key) := by
    rw [List.any_map, Bool.eq_iff_iff, List.find?_isSome, List.any_eq_true]; rfl
  cases t <;> simp only [share, State.share] <;> split_ifs <;> first | rfl | simp only [Option.isSome_map, this, pub]
/-- Steps read replies alone: Lemma 4. The last message in the slot of the input must be the same, and the tests on the echo alike. -/
theorem shade_step {κ' τ' ok' l' c' k y} (sh : Shade m m') (pub : l'.map (fun z => (z.1, z.2.1)) = l.map fun z => (z.1, z.2.1))
    (last : ∀ r h tags, y = .inr (.reply r h tags) → lastOf m' k = lastOf m k ∧ ∀ j ∈ (echoIn m k).erase i, ∀ e, ok' j e (tags j) = ok j e (tags j)) (own : Owned i m) :
    let r := Hop.eval (answers o κ τ ok) (Sessions.step (V := V) D.level i l c m k y)
    let r' := Hop.eval (answers o κ' τ' ok') (Sessions.step (V := V) D.level i l' c' m' k y)
    Kin r.1.1 r'.1.1 ∧ Shade r.2 r'.2 := by
  intro z z'
  have idle' : Kin (.quiet : Response G) .quiet ∧ Shade m m' := ⟨.quiet, sh⟩
  simp only [z, z']
  rcases step_cases i D.level k y with e | ⟨t, rfl, e⟩ | ⟨r, h, tags, rfl⟩ | ⟨n, r, ts, rfl, e⟩ | e
  · rw [e, e]; exact idle'
  · have nb : m'.batch = none ↔ m.batch = none := by rcases sh.1 with ⟨u, v⟩ | ⟨_, _, u, v, _⟩ <;> simp [u, v]
    rw [e, e, eval_begin, eval_begin]
    simp only [share_pub pub, nb]
    split_ifs
    swap; · exact idle'
    obtain ⟨u₁, u₂, u₃, u₄⟩ := Like.send (a := begun κ t i) (a' := begun κ' t i) ⟨rfl, rfl, rfl, rfl, rfl⟩ τ τ' (second t i)
    exact ⟨u₁, .inr ⟨_, _, rfl, rfl, u₂, by rw [u₃, u₄]; rfl⟩, sh.2⟩
  · obtain ⟨lst, oks⟩ := last r h tags rfl
    rw [eval_reply, eval_reply]
    obtain ⟨e, e'⟩ | ⟨a, a', e, e', lk, rc⟩ := sh.1 <;> simp only [e, e']
    · exact idle'
    by_cases q : r.request.1 ≠ []
    · simp only [if_pos q]; exact idle'
    simp only [if_neg q]
    obtain ⟨v, v'⟩ | ⟨b, b', v, v', lb⟩ := sh.2 k <;> simp only [v, v']
    · by_cases z : k = 0
      swap; · simp only [if_neg z]; exact idle'
      subst z
      simp only [if_true, eval_before]
      simp only [lastOf, echoIn, v, v', e, e', if_true] at lst oks
      rw [lk.took (by simpa [Option.map_map, comp_def] using congrArg (Option.map (·.2.2.2)) lst) fun y w j u x => oks j (by rw [w, ← own.1 a e]; exact u) x]
      rcases u : Sessions.took _ _ _ _ with _ | y | p
      · exact idle'
      · exact ⟨.inl ⟨rfl, took_word u⟩, .inr ⟨_, _, rfl, rfl, ⟨lk.1, lk.2, rfl, lk.4, lk.5⟩, rc⟩, sh.2⟩
      have lt : Like (tookEarly i c a r h) (tookEarly i c' a' r h) := ⟨lk.1, by simp only [tookEarly, lk.2], rfl, lk.4, lk.5⟩
      have rt : (tookEarly i c' a' r h).own.received = (tookEarly i c a r h).own.received := by simp only [tookEarly, lk.2, rc]
      cases p with
      | done y =>
        by_cases w : Batched (tookEarly i c a r h).transcript.afterCommit.task
        swap; · simp only [onEarly]; rw [commit_idle w, commit_idle (lt.2 ▸ w)]; exact idle'
        obtain ⟨S, key, n, w⟩ := w
        simp only [onEarly]
        rw [commit_batch w, commit_batch (lt.2 ▸ w), lt.2]
        obtain ⟨u₁, u₂, -⟩ := Like.send (a := entered i l (tookEarly i c a r h) y) (a' := entered i l' (tookEarly i c' a' r h) y)
          ⟨rfl, by simp only [entered, lt.2], rfl, rfl, rfl⟩ τ τ' (loading o i (tookEarly i c a r h).transcript.afterCommit key y)
        exact ⟨u₁, .inr ⟨_, _, rfl, rfl, lt, rt⟩, (sh.late u₂).2⟩
      | ask x => exact x.elim
      | send s k =>
        obtain ⟨u₁, u₂, u₃, u₄⟩ := lt.send τ τ' (.send s k)
        exact ⟨u₁, .inr ⟨_, _, rfl, rfl, u₂, rt⟩, sh.2⟩
      | fail => exact ⟨.quiet, .inr ⟨_, _, rfl, rfl, lt, rt⟩, sh.2⟩
    · simp only [eval_after]
      simp only [lastOf, echoIn, v, v'] at lst oks
      rw [lb.took (by simpa [Option.map_map, comp_def] using congrArg (Option.map (·.2.2.2)) lst) fun y w j u x => oks j (by rw [w, ← own.2.1 k b v]; exact u) x]
      have lt : Like (tookLate b r) (tookLate b' r) := ⟨lb.1, by simp only [tookLate, lb.2], rfl, lb.4, lb.5⟩
      rcases u : Sessions.took _ _ _ _ with _ | y | p
      · exact idle'
      · exact ⟨.inl ⟨rfl, took_word u⟩, sh.late lt⟩
      · obtain ⟨u₁, u₂, -⟩ := lt.send τ τ' (Hop.eval o (Sessions.asked p)); exact ⟨u₁, sh.late u₂⟩
  · rw [e, e]
    obtain ⟨u, u'⟩ | ⟨a, a', u, u', lk, rc⟩ := sh.1 <;> rw [u, u']
    · exact idle'
    obtain ⟨v, v'⟩ | ⟨b, b', v, v', lb⟩ := sh.2 0 <;> rw [v, v']
    · exact idle'
    simp only [Option.elim_some]
    by_cases w : ∃ S key n pool, b.transcript.task = .batch S key n ∧ b.result = some (some pool)
    swap; · rw [sign_idle w, sign_idle (by rwa [lb.2, lb.4])]; exact idle'
    obtain ⟨S, key, n', pool, w₁, w₂⟩ := w
    have np : m'.phases (n + 1) = none ↔ m.phases (n + 1) = none := by rcases sh.2 (n + 1) with ⟨u, v⟩ | ⟨_, _, u, v, _⟩ <;> simp [u, v]
    have pb : l'.map (·.2.1) = l.map (·.2.1) := by simpa [List.map_map, comp_def] using congrArg (List.map Prod.snd) pub
    rw [eval_sign w₁ w₂, eval_sign (lb.2 ▸ w₁) (lb.4.trans w₂)]
    simp only [np, pb, lb.2]
    split_ifs
    swap; · exact idle'
    obtain ⟨u₁, u₂, -⟩ := Like.send (a := opened i b ts r.msg) (a' := opened i b' ts r.msg) ⟨rfl, by simp only [opened, lb.2], rfl, rfl, rfl⟩ τ τ'
      (Hop.eval o (Sessions.asked ((fun _ => none) <$> signing b.transcript.task i pool ts r.msg)))
    exact ⟨u₁, (sh.late (k := 0) (a := { b with result := some (some (less pool ts)) }) (a' := { b' with transcript := b.transcript, result := some (some (less pool ts)) })
      ⟨lb.1, rfl, lb.3, rfl, lb.5⟩).late u₂⟩
  · rw [e, e]
    obtain ⟨u, u'⟩ | ⟨a, a', u, u', lk, rc⟩ := sh.1 <;> rw [u, u']
    · exact idle'
    refine ⟨?_, .inr ⟨_, _, rfl, rfl, ⟨lk.1, lk.2, rfl, lk.4, lk.5⟩, rc⟩, sh.2⟩
    obtain ⟨w, w'⟩ | ⟨s, y, y', w, w'⟩ := lk.heads <;>
      simp only [Option.elim_some, Sessions.stop, eval_pure, lk.2, lk.3, w, w', Option.mem_def, Option.some.injEq, forall_eq'] <;> split_ifs <;>
      first | exact .inr (.inr ⟨_, _, _, _, rfl, rfl⟩) | exact .quiet
/-- What a shadow keeps of the tests on a process. -/
theorem Shadow.public {a a' : Proc G} (h : Shadow a a') : a'.depth = a.depth ∧ a'.waits = a.waits ∧ ready a'.memory = ready a.memory ∧
    commits a'.memory = commits a.memory ∧ echoOf a'.memory = echoOf a.memory ∧ (a'.memory.phases 0).isSome = (a.memory.phases 0).isSome := by
  obtain ⟨e, sb, sp⟩ := h
  have pa : a'.past = a.past := by rw [e]
  obtain ⟨u, u'⟩ | ⟨b, b', u, u', lk, -⟩ := sb <;> obtain ⟨v, v'⟩ | ⟨c, c', v, v', lc⟩ := sp 0
  · simp [Proc.depth, Proc.waits, ready, commits, echoOf, u, u', v, v']
  · obtain ⟨w, w'⟩ | ⟨s, y, y', w, w'⟩ := lc.heads <;> simp [Proc.depth, Proc.waits, ready, commits, echoOf, u, u', v, v', w, w', lc.3, lc.4]
  · obtain ⟨w, w'⟩ | ⟨s, y, y', w, w'⟩ := lk.heads <;> simp [Proc.depth, Proc.waits, ready, commits, echoOf, u, u', v, v', w, w', lk.3, pa]
  · obtain ⟨w, w'⟩ | ⟨s, y, y', w, w'⟩ := lc.heads <;> simp [Proc.depth, Proc.waits, ready, commits, echoOf, u, u', v, v', w, w', lc.3, lc.4, pa]
theorem Shadow.mended {a a' : Proc G} (h : Shadow a a') (b : Books D) : Shadow a (b.mended i a') := by
  have told' {O Q γ : Type} {R : Q → Type} {c c' : Run G O O Q R γ} (l : Like c c') (y) : Like c (told y c') ∧ (told y c').own = c'.own :=
    ⟨⟨l.1, l.2, l.3, l.4, Eq.trans (by unfold told; dsimp only; split <;> simp_all) l.5⟩, rfl⟩
  obtain ⟨e, sb, sp⟩ := h
  refine ⟨by rw [e]; rfl, ?_, fun k => ?_⟩
  · obtain ⟨u, u'⟩ | ⟨c, c', u, u', lk, rc⟩ := sb
    · exact .inl ⟨u, by simp [Books.mended, u']⟩
    · exact .inr ⟨c, _, u, by simp only [Books.mended, u']; rfl, (told' lk _).1, rc⟩
  · obtain ⟨u, u'⟩ | ⟨c, c', u, u', lk⟩ := sp k
    · exact .inl ⟨u, by simp [Books.mended, u']⟩
    · exact .inr ⟨c, _, u, by simp only [Books.mended, u']; rfl, (told' lk _).1⟩

/-! ## The true states of a batch -/
/-- The number of replies after which the echo committed is formed. -/
def lockAt (t : Task G) : ℕ := if t.slots = 0 then 16 else 17
section Stage
variable {O Q : Type} {R : Q → Type}
theorem _root_.MoulinMajority.Sealed.Along.and {P P' : ℕ → Outgoing G O → Prop} {E E' : ℕ → α → Prop} {p : PartySteps G O Q R α} {n} (h : Along P E n p) (h' : Along P' E' n p) :
    Along (fun n s => P n s ∧ P' n s) (fun n a => E n a ∧ E' n a) n p := by
  induction p generalizing n with
  | done a => exact ⟨h, h'⟩
  | fail => trivial
  | send s k ih => exact ⟨⟨h.1, h'.1⟩, fun r l => ih r l (h.2 r l) (h'.2 r l)⟩
  | ask x k ih => exact fun y => ih y (h y) (h' y)
theorem _root_.MoulinMajority.Sealed.Along.asked {P : ℕ → Outgoing G OutputShares → Prop} {E : ℕ → α → Prop} {p : PostCommit G α} {n} (h : Along P E n p) (o : Oracles) :
    Along P E n (Hop.eval o (Sessions.asked p)) ∧ ∀ x k, Hop.eval o (Sessions.asked p) ≠ .ask x k := by
  induction p with
  | ask x k ih => rw [eval_asked]; exact ih _ (h _)
  | _ => exact ⟨h, nofun⟩
def Pre (t : Task G) (i : Party G) (n : ℕ) (s : Outgoing G (PartyState G)) : Prop := (Early t n s ∧ Locked t n s) ∧ Dry t i s.body
def Past (t : Task G) (i : Party G) (n : ℕ) (_ : PrepResult G) : Prop := n = lockAt t + 1 ∧ i ∈ t.signers
def Load (S : Finset (Party G)) (n : ℕ) (s : Outgoing G OutputShares) : Prop :=
  n < 2 ∧ s.echo = S ∧ (s.spread ↔ n = 0) ∧ ∀ o c, (s.body o).seeds c = none
def Done (n : ℕ) (b : Option ReadyBatch) : Prop := n = 2 ∧ b.isSome
theorem along_pre (ad : Admits i l t) : Along (Pre t i) (Past t i) 0 (t.plan.party t i) :=
  (((along_party ad.2.1 ad.2.2.1).and (along_lock ad.2.1 ad.1 ad.2.2.1)).and (along_dry ad.2.1 0)).imp (fun _ _ u => u) fun _ _ u => ⟨u.1.2, u.1.1.2.1⟩
theorem along_loading (t : Task G) (i key word told) : Along (Load t.parties) Done 0 (some <$> openMaskedKey t i key word told) := by
  refine Along.bind (E := fun n _ => n = 2) (Along.bind (E := fun n _ => n = 2) ?_ fun _ _ e _ => e) fun _ _ e => ⟨e, rfl⟩
  exact (along_exchange ⟨by omega, rfl, by simp, fun _ _ => rfl⟩).bind fun _ _ e₁ => (along_fitted ..).bind fun _ _ e₂ =>
    Along.bind (E := fun n _ => n = 2) (Along.bind (E := fun n _ => n = 2) ⟨⟨by omega, rfl, by simp; omega, fun _ _ => rfl⟩, fun _ _ => by show _ = _; omega⟩
      fun _ _ e => e) fun _ _ e₃ => (along_fitted ..).bind fun _ _ e₄ => by show _ = _; omega
/-- The transcript of the present run after the common parts rs. -/
def script (t : Task G) (rs : List (Broadcast G)) : Transcript G := if rs.length < lockAt t then ⟨t, rs ++ [({} : Broadcast G)]⟩ else
  let d := (⟨t, rs.drop (rs.length - lockAt t) ++ [({} : Broadcast G)]⟩ : Transcript G).afterCommit; ⟨d.task, rs.take (rs.length - lockAt t) ++ d.past⟩
theorem script_cons {rs : List (Broadcast G)} (h : lockAt t ≤ rs.length) (r) : script t (r :: rs) = ⟨(script t rs).task, r :: (script t rs).past⟩ := by
  simp only [script, List.length_cons, if_neg (not_lt.2 h), if_neg (not_lt.2 (h.trans (Nat.le_succ _))), Nat.succ_sub h, List.drop_succ_cons, List.take_succ_cons,
    List.cons_append]
theorem script_late {rs : List (Broadcast G)} (h : lockAt t ≤ rs.length) : (script t rs).task = t.afterCommit ∧ Sessions.Rooted (script t rs).past := by
  rw [script, if_neg (not_lt.2 h)]
  obtain ⟨p, e⟩ := (up_after (root := fun _ => .inr 0) (d := ⟨t, rs.drop (rs.length - lockAt t) ++ [({} : Broadcast G)]⟩) ⟨_, rfl⟩).2.1
  exact ⟨Transcript.after_t .., rs.take (rs.length - lockAt t) ++ p, by dsimp only; rw [e, ← List.append_assoc]⟩
variable (g K t x)
def dith (H : Hist G) : ℕ → Pair := if H ≠ [] ∧ x.i ∈ t.rounders then nth (dithers g x ((H.map Prod.fst).getLastD {}).sid) else 0
def InEarly (H : Hist G) (y : Out G × Memory G) : Prop := H.length < lockAt t ∧ y.2.phases 0 = none ∧ ∃ a s k, y.2.batch = some a ∧
  a.transcript = ⟨t, H.map Prod.fst ++ [({} : Broadcast G)]⟩ ∧ a.wait = some k ∧ a.log.head? = some (s, s.body a.own) ∧ y.1.1 = .sent (s.body a.own) ∧
  Along (Pre t x.i) (Past t x.i) (H.length + 1) (.send s k) ∧ a.own.streams = streams g K x.i x.rid ∧ a.own.dither = dith g t x H
def InLoad (H : Hist G) (y : Out G × Memory G) : Prop := lockAt t ≤ H.length ∧ x.i ∈ t.signers ∧ y.2.batch.isSome ∧ ∃ c s k, y.2.phases 0 = some c ∧
  c.transcript = script t (H.map Prod.fst) ∧ c.result = none ∧ c.wait = some k ∧ c.log.head? = some (s, s.body c.own) ∧ y.1.1 = .sent (s.body c.own) ∧
  Along (Load t.signers) Done (H.length - lockAt t) (.send s k)
def InReady (H : Hist G) (y : Out G × Memory G) : Prop := lockAt t + 2 ≤ H.length ∧ y.2.batch.isSome ∧ y.1.1 = .quiet ∧ ∃ c pool, y.2.phases 0 = some c ∧
  c.transcript = script t ((H.map Prod.fst).drop (H.length - (lockAt t + 2))) ∧ c.result = some (some pool) ∧ c.wait = none
def InDead (y : Out G × Memory G) : Prop := (∀ b, y.1.1 ≠ .sent b) ∧ (∀ c ∈ y.2.phases 0, c.wait = none ∧ c.result = none) ∧
  (y.2.phases 0 = none → ∀ a ∈ y.2.batch, a.wait = none)
/-- The four stages of a batch. -/
def Stage (H : Hist G) (y : Out G × Memory G) : Prop := ((∀ a ∈ y.2.batch, a.transcript.task = t) ∧ ∀ k, y.2.phases (k + 1) = none) ∧
  (InEarly g K t x H y ∨ InLoad t x H y ∨ InReady t H y ∨ InDead y)
variable {g K t x}
theorem took_none {a : Run G O O Q R β} (h : a.wait = none) (r e f) : Sessions.took a r e f = none := by simp only [Sessions.took, h]
/-- A batch that is ready or dead stays as it is. -/
theorem rests {y : Out G × Memory G} (h : InReady t H y ∨ InDead y) {r e tags} :
    Hop.eval (answers o κ τ ok) (Sessions.step (V := V) D.level i l c y.2 0 (.inr (.reply r e tags))) = ((.quiet, 0), y.2) := by
  rw [eval_reply]
  rcases u : y.2.batch with _ | a
  · rfl
  dsimp only
  by_cases q : r.request.1 ≠ []
  · rw [if_pos q]
  rw [if_neg q]
  rcases v : y.2.phases 0 with _ | b <;> dsimp only
  · rw [if_pos rfl, eval_before, took_none]
    rcases h with ⟨-, -, -, _, _, w, -⟩ | h
    exacts [(by cases v.symm.trans w), h.2.2 v a u]
  · rw [eval_after, took_none]
    rcases h with ⟨-, -, -, _, _, w, -, -, w'⟩ | h
    exacts [(by cases v.symm.trans w; exact w'), (h.2.1 b v).1]
theorem stage_at (ad : Admits x.i (mine recs x.i) t) (H : Hist G) : Stage g K t x H (batchAt D g K recs t x H) := by
  obtain ⟨ok, ⟨S, key, n, bt⟩, mem, sh⟩ := admits_iff.1 ad
  have lock₁ : 16 ≤ lockAt t := by unfold lockAt; split <;> omega
  induction H with
  | nil =>
    have e : batchAt D g K recs t x [] = _ := (eval_begin (m := {})).trans (if_pos ⟨rfl, ok, ⟨S, key, n, bt⟩, mem, sh⟩)
    have al : Along (Pre t x.i) (Past t x.i) 1 (second t x.i) := (along_pre ad).2 {} 0
    obtain ⟨s, k, u⟩ : ∃ s k, second t x.i = .send s k := by
      subst bt
      by_cases c : (Task.batch S key n).slots ≠ 0
      · exact ⟨_, _, if_pos c⟩
      · exact ⟨_, _, if_neg c⟩
    rw [e, u]; rw [u] at al
    exact ⟨⟨fun _ v => by cases v; rfl, fun _ => rfl⟩, .inl ⟨by simp; omega, rfl, _, s, k, rfl, rfl, rfl, rfl, rfl, al, rfl, by simp [dith]; rfl⟩⟩
  | cons e H ih =>
    obtain ⟨r, h⟩ := e
    by_cases q : r.request.1 ≠ []
    · rw [show batchAt D g K recs t x ((r, h) :: H) = _ from if_pos q]
      exact ⟨⟨nofun, fun _ => rfl⟩, .inr (.inr (.inr ⟨nofun, nofun, nofun⟩))⟩
    rw [show batchAt D g K recs t x ((r, h) :: H) = _ from if_neg q]
    generalize batchAt D g K recs t x H = y at ih
    obtain ⟨⟨task, none'⟩, st⟩ := ih
    have up {c} (k : ℕ) : update y.2.phases 0 c (k + 1) = none := (update_of_ne k.succ_ne_zero ..).trans (none' k)
    rcases st with ⟨len, p₀, a, s, k, ba, tr, w, hd, -, al, str, di⟩ | ⟨len, sg, bs, c, s, k, p₀, tr, res, w, hd, -, al⟩ | st
    · simp only [calm, eval_reply, ba, if_neg q, p₀, if_true, eval_before]
      rcases took_cases w hd r h (fun _ _ => true) with ⟨z, u, -⟩ | u <;> rw [u]
      · exact ⟨⟨fun _ v => by cases v; exact task a ba, none'⟩, .inr (.inr (.inr ⟨fun b v => (by rcases took_word u with rfl | ⟨_, rfl⟩ <;> cases v),
          fun _ v => (by cases p₀.symm.trans v), fun _ _ v => by cases v; rfl⟩))⟩
      have al' := al.2 r (if s.spread then h false else r.list)
      generalize k r _ = p at al'
      let a' := tookEarly x.i (coinsAt g t x H r) a r h
      have tr' : a'.transcript = ⟨t, ((r, h) :: H).map Prod.fst ++ [({} : Broadcast G)]⟩ := by simp only [a', tookEarly, tr]; rfl
      have di' : a'.own.dither = dith g t x ((r, h) :: H) := by
        have at' : t.attempts ≠ 0 := by subst bt; obtain ⟨n, _, _⟩ := n; have := ok.2.2.2.1; show n ≠ 0; omega
        simp only [a', tookEarly, tr, di, dith, coinsAt, List.length_append, List.length_map, List.length_singleton]
        rcases H with _ | ⟨e, H⟩ <;> by_cases c : x.i ∈ t.rounders <;> simp [c, at']
      cases p with
      | ask z => exact z.elim
      | fail => exact ⟨⟨fun _ v => by cases v; exact congrArg (·.task) tr', none'⟩, .inr (.inr (.inr ⟨nofun, fun _ v => (by cases p₀.symm.trans v), fun _ _ v => by cases v; rfl⟩))⟩
      | send s' k' => exact ⟨⟨fun _ v => by cases v; exact congrArg (·.task) tr', none'⟩,
          .inl ⟨al'.1.1.2.1, p₀, _, s', k', rfl, tr', rfl, rfl, rfl, al', str, di'⟩⟩
      | done z =>
        have len' : H.length + 1 = lockAt t := by have := al'.1; omega
        obtain ⟨S', n', af⟩ : ∃ S' n', t.afterCommit = .batch S' key n' := by subst bt; rcases n with ⟨_, _ | _, _⟩ <;> exact ⟨_, _, rfl⟩
        have af' : a'.transcript.afterCommit.task = .batch S' key n' := by rw [Transcript.after_t, tr', af]
        have sc : a'.transcript.afterCommit = script t (((r, h) :: H).map Prod.fst) := by
          simp only [script, List.length_map, List.length_cons, len', lt_irrefl, if_false, Nat.sub_self, List.drop_zero, List.take_zero, List.nil_append, tr']
        have ld := (along_loading a'.transcript.afterCommit.task x.i key (a'.transcript.afterCommit.reply 4).word z.revealed).asked (ora g)
        rw [show a'.transcript.afterCommit.task.parties = t.signers by rw [Transcript.after_t, tr', after_parties ad.2.1]] at ld
        simp only [onEarly]
        rw [commit_batch af', loading]
        generalize Hop.eval (ora g) _ = p at ld
        refine ⟨⟨fun _ v => by cases v; exact congrArg (·.task) tr', fun k => by dsimp only; exact up k⟩, ?_⟩
        cases p with
        | ask z k => exact (ld.2 _ _ rfl).elim
        | done b => cases ld.1.1
        | fail => exact .inr (.inr (.inr ⟨nofun, fun _ v => by cases v; exact ⟨rfl, rfl⟩, nofun⟩))
        | send s' k' => exact .inr (.inl ⟨len'.ge, al'.2, rfl, _, s', k', rfl, sc, rfl, rfl, rfl, rfl, by rw [List.length_cons, len', Nat.sub_self]; exact ld.1⟩)
    · obtain ⟨a, ba⟩ := Option.isSome_iff_exists.1 bs
      simp only [calm, eval_reply, ba, if_neg q, p₀, eval_after]
      have task' : ∀ b ∈ some a, b.transcript.task = t := ba ▸ task
      rcases took_cases w hd r h (fun _ _ => true) with ⟨z, u, -⟩ | u <;> rw [u]
      · exact ⟨⟨task', fun k => by dsimp only; exact up k⟩, .inr (.inr (.inr ⟨fun b v => (by rcases took_word u with rfl | ⟨_, rfl⟩ <;> cases v),
          fun _ v => by cases v; exact ⟨rfl, res⟩, nofun⟩))⟩
      have al' := (al.2 r (if s.spread then h false else r.list)).asked (ora g)
      have tr' : (tookLate c r).transcript = script t (((r, h) :: H).map Prod.fst) := by
        rw [List.map_cons, script_cons (by simpa using len), ← tr]; rfl
      dsimp only
      generalize Hop.eval (ora g) _ = p at al'
      refine ⟨⟨task', fun k => by dsimp only; exact up k⟩, ?_⟩
      cases p with
      | ask z k => exact (al'.2 _ _ rfl).elim
      | fail => exact .inr (.inr (.inr ⟨nofun, fun _ v => by cases v; exact ⟨rfl, res⟩, nofun⟩))
      | send s' k' => exact .inr (.inl ⟨len.trans (Nat.le_succ _), sg, rfl, _, s', k', rfl, tr', res, rfl, rfl, rfl, by rw [List.length_cons, Nat.succ_sub len]; exact al'.1⟩)
      | done b =>
        obtain ⟨e₁, e₂⟩ := al'.1
        obtain ⟨pool, rfl⟩ := Option.isSome_iff_exists.1 e₂
        have : ((r, h) :: H).length = lockAt t + 2 := by rw [List.length_cons]; omega
        exact .inr (.inr (.inl ⟨this.ge, rfl, rfl, _, pool, rfl, by rw [this, Nat.sub_self, List.drop_zero]; exact tr', rfl, rfl⟩))
    · rw [calm, rests st]
      refine ⟨⟨task, none'⟩, .inr (.inr (st.imp (fun ⟨len, bs, _, c, pool, p₀, tr, res⟩ => ⟨len.trans (Nat.le_succ _), bs, rfl, c, pool, p₀, ?_, res⟩) fun d => ⟨nofun, d.2⟩))⟩
      rw [List.length_cons, Nat.succ_sub len, List.map_cons, List.drop_succ_cons]; exact tr
end Stage
variable (ad : Admits x.i (mine recs x.i) t)
include ad
/-- A batch that has sent is before its commit point or in its load. -/
theorem Sent.cases (h : Sent D g K recs t x H) : InEarly g K t x H (batchAt D g K recs t x H) ∨ InLoad t x H (batchAt D g K recs t x H) := by
  obtain ⟨b, h⟩ := h
  rcases (stage_at (D := D) (g := g) (K := K) ad H).2 with u | u | u | u
  exacts [.inl u, .inr u, (by rw [u.2.2.1] at h; cases h), (u.1 b h).elim]
theorem ready_cases (h : ready (batchAt D g K recs t x H).2) : InReady t H (batchAt D g K recs t x H) := by
  rcases (stage_at (D := D) (g := g) (K := K) ad H).2 with u | ⟨-, -, -, c, s, k, p, -, r, -⟩ | u | u
  · simp [ready, u.2.1] at h
  · simp [ready, p, r] at h
  · exact u
  · rcases p : (batchAt D g K recs t x H).2.phases 0 with _ | c
    · simp [ready, p] at h
    · simp [ready, p, (u.2.1 c p).2] at h
theorem Sent.short (h : Sent D g K recs t x H) : H.length < lockAt t + 2 := by
  rcases h.cases ad with u | ⟨len, -, -, c, s, k, -, -, -, -, -, -, al⟩
  · have := u.1; omega
  · have := al.1.1; omega
omit ad in
theorem batch_cons {e} (q : e.1.request.1 = []) : batchAt D g K recs t x (e :: H) = Hop.eval (calm g K x.i x.rid) (Sessions.step (V := V) D.level x.i
    (mine recs x.i) (coinsAt g t x H e.1) (batchAt D g K recs t x H).2 0 (.inr (.reply e.1 e.2 0))) := if_neg (not_not.2 q)
omit ad in
theorem Sent.plain' {e} (h : Sent D g K recs t x (e :: H)) : e.1.request.1 = [] := by_contra fun q => by
  obtain ⟨b, h⟩ := h
  rw [show batchAt D g K recs t x (e :: H) = _ from if_pos q] at h; cases h
theorem Sent.plain {e} (h : Sent D g K recs t x (e :: H)) : e.1.request.1 = [] := by_contra fun q => by
  obtain ⟨b, h⟩ := h
  rw [show batchAt D g K recs t x (e :: H) = _ from if_pos q] at h; cases h
theorem late_echo (h : Sent D g K recs t x H) (u : lockAt t < H.length + 1) : echoOf (batchAt D g K recs t x H).2 = t.signers := by
  rcases h.cases ad with v | ⟨-, -, -, c, s, k, p, -, -, -, hd, -, al⟩
  · have := v.1; omega
  · simp only [echoOf, p, hd, Option.elim_some, al.1.2.1]
theorem batch_task : ∀ a ∈ (batchAt D g K recs t x H).2.batch, a.transcript.task = t := (stage_at (D := D) (g := g) (K := K) ad H).1.1
theorem ready_flat {e} (s : Sent D g K recs t x H) (h : ready (batchAt D g K recs t x (e :: H)).2) :
    ∀ y ∈ lastOf (batchAt D g K recs t x H).2 0, y.2.2.1 = false := by
  have := (ready_cases ad h).1
  rcases s.cases ad with v | ⟨len, -, -, c, s, k, p, -, -, -, hd, -, al⟩
  · have := v.1; rw [List.length_cons] at *; omega
  · intro y u
    simp only [lastOf, p, hd, Option.map_some, Option.mem_def, Option.some.injEq] at u
    subst u
    exact Bool.eq_false_iff.2 fun v => by have := al.1.2.2.1.1 v; rw [List.length_cons] at *; omega
theorem sent_nil : Sent D g K recs t x [] := by
  have lock₁ : 16 ≤ lockAt t := by unfold lockAt; split <;> omega
  obtain ⟨ok, ⟨S, key, n, bt⟩, mem, sh⟩ := admits_iff.1 ad
  have e : batchAt D g K recs t x [] = _ := (eval_begin (m := {})).trans (if_pos ⟨rfl, ok, ⟨S, key, n, bt⟩, mem, sh⟩)
  obtain ⟨s, k, u⟩ : ∃ s k, second t x.i = .send s k := by
    subst bt
    by_cases c : (Task.batch S key n).slots ≠ 0
    · exact ⟨_, _, if_pos c⟩
    · exact ⟨_, _, if_neg c⟩
  exact ⟨_, by rw [e, u]; rfl⟩
theorem batch_nil {x' : Sown G} (e : x'.i = x.i) (e' : x'.rid = x.rid) : batchAt D g K recs t x' [] = batchAt D g K recs t x [] := by
  simp only [batchAt, e, e']
theorem Sent.tail {e} (h : Sent D g K recs t x (e :: H)) : Sent D g K recs t x H := by
  have q := h.plain'
  obtain ⟨b, h⟩ := h
  rcases (stage_at (D := D) (g := g) (K := K) ad H).2 with ⟨-, -, a, s, k, -, -, -, -, u, -⟩ | ⟨-, -, -, c, s, k, -, -, -, -, -, u, -⟩ | u
  · exact ⟨_, u⟩
  · exact ⟨_, u⟩
  · rw [batch_cons q, calm, rests u] at h; cases h
theorem owned_at : Owned x.i (batchAt D g K recs t x H).2 := by
  have nil : Owned x.i ({} : Memory G) := ⟨nofun, nofun, fun _ _ => rfl⟩
  induction H with
  | nil => exact owned_step nil
  | cons e H ih =>
    by_cases q : e.1.request.1 = []
    · rw [batch_cons q]; exact owned_step ih
    · rw [show batchAt D g K recs t x (e :: H) = _ from if_pos q]; exact nil
/-- The stage follows from the depth. -/
theorem Sent.stage (h : Sent D g K recs t x H) : let m := (batchAt D g K recs t x H).2
    ((m.phases 0).isSome ↔ lockAt t < H.length + 1) ∧ (commits m ↔ H.length + 1 = lockAt t) ∧ H.length + 1 ≤ lockAt t + 2 ∧ ¬ ready m ∧
    m.batch.isSome ∧ (∀ k, m.phases (k + 1) = none) ∧ ({ t := t, source := x.s, nonce := x.nonce, memory := m } : Proc G).waits ∧
    echoOf m ⊆ taggers t (H.length + 1) ∧ echoIn m 0 = echoOf m ∧ (∃ y ∈ lastOf m 0, y.2.2.2 = msgAt D g K recs t x H) ∧
    (H = [] → echoOf m = ∅) ∧ (lockAt t < H.length + 1 → x.i ∈ t.signers) := by
  have none' := (stage_at (D := D) (g := g) (K := K) ad H).1.2
  have lock₁ : 16 ≤ lockAt t := by unfold lockAt; split <;> omega
  intro m
  rcases h.cases ad with ⟨len, p, a, s, k, ba, -, w, hd, sent, al, -⟩ | ⟨len, sg, bs, c, s, k, p, -, res, w, hd, sent, al⟩
  · obtain ⟨⟨er, lk⟩, -⟩ := al.1
    have ec : echoOf m = s.echo := by simp only [m, echoOf, p, ba, hd, Option.elim_some]
    refine ⟨by simp only [m, p]; simp; omega, ?_, by omega, by simp [m, ready, p], by simp [m, ba], none', by simp [m, Proc.waits, p, ba, w], ?_,
      by simp only [m, echoIn, lastOf, echoOf, p, ba, hd, if_true, Option.map_some, Option.elim_some],
      ⟨_, by simp only [m, lastOf, p, ba, hd, if_true, Option.map_some]; rfl, by simp only [msgAt, sent]; rfl⟩, fun e => by rw [ec]; exact (er.2.1 (by simp [e])).1,
      fun u => by omega⟩
    · refine Iff.trans ?_ lk.2
      simp only [m, commits, p, ba, hd, Option.isNone_none, Option.any_some, Bool.true_and]
      cases s.step <;> rfl
    · rw [ec, taggers, if_neg (by unfold lockAt at len; split at len <;> omega)]; exact er.1
  · obtain ⟨n2, ec', -⟩ := al.1
    have ec : echoOf m = t.signers := by simp only [m, echoOf, p, hd, Option.elim_some, ec']
    refine ⟨by simp only [m, p]; simp; omega, by simp [m, commits, p]; omega, by omega, by simp [m, ready, p, res], bs, none', by simp [m, Proc.waits, p, w], ?_,
      by simp only [m, echoIn, lastOf, echoOf, p, hd, Option.map_some, Option.elim_some],
      ⟨_, by simp only [m, lastOf, p, hd, Option.map_some]; rfl, by simp only [msgAt, sent]; rfl⟩, fun e => by subst e; simp at len; omega, fun _ => sg⟩
    rw [ec, taggers]; split
    exacts [Subset.refl _, signers_sub]
/-- A batch is ready after its last reply, whose private part nothing reads, and sends nothing there. -/
theorem ready_stage {e} (s : Sent D g K recs t x H) (h : ready (batchAt D g K recs t x (e :: H)).2) : H.length + 1 = lockAt t + 2 ∧
    (∀ e', ¬ Sent D g K recs t x (e' :: H)) ∧ batchAt D g K recs t x ((e.1, 0) :: H) = batchAt D g K recs t x (e :: H) ∧
    (batchAt D g K recs t x (e :: H)).1.1 = .quiet ∧ (∀ k, (batchAt D g K recs t x (e :: H)).2.phases (k + 1) = none) ∧
    ∃ a pool S key k, (batchAt D g K recs t x (e :: H)).2.phases 0 = some a ∧ a.result = some (some pool) ∧ a.wait = none ∧ a.party = x.i ∧
      a.transcript.task = .batch S key k ∧ t.afterCommit = .batch S key k ∧ S = t.signers ∧ Sessions.Rooted a.transcript.past := by
  obtain ⟨len, -, qt, c, pool, p, tr, res, w⟩ := ready_cases ad h
  have sh := s.short ad
  rw [List.length_cons] at len
  have q : e.1.request.1 = [] := by_contra fun q => by rw [show batchAt D g K recs t x (e :: H) = _ from if_pos q] at p; cases p
  obtain ⟨ok, ⟨S, key, n, bt⟩, -⟩ := admits_iff.1 ad
  obtain ⟨S', n', af⟩ : ∃ S' n', t.afterCommit = .batch S' key n' := by subst bt; rcases n with ⟨_, _ | _, _⟩ <;> exact ⟨_, _, rfl⟩
  have sc := script_late (t := t) (rs := ((e :: H).map Prod.fst).drop ((e :: H).length - (lockAt t + 2))) (by simp; omega)
  refine ⟨by omega, fun e' u => by have := u.short ad; rw [List.length_cons] at this; omega, ?_, qt, (stage_at (D := D) (g := g) (K := K) ad _).1.2,
    c, pool, S', key, n', p, res, w, (owned_at ad).2.1 0 c p, by rw [tr, sc.1, af], af, by rw [← after_parties ad.2.1, af]; rfl, tr ▸ sc.2⟩
  rcases s.cases ad with v | ⟨-, -, bs, b, s', k, p', -, -, w', hd, -, al⟩
  · have := v.1; omega
  obtain ⟨a, ba⟩ := Option.isSome_iff_exists.1 bs
  have flat : s'.spread = false := Bool.eq_false_iff.2 fun v => by have := al.1.2.2.1.1 v; omega
  rw [batch_cons (e := (e.1, 0)) q, batch_cons q]
  simp only [calm, eval_reply, ba, p', eval_after, Sessions.took, w', hd, flat, Bool.false_eq_true, if_false]
/-- The transcript of the present run follows from the task and the common parts. -/
def scriptOf (m : Memory G) : Option (Transcript G) := match m.phases 0, m.batch with
  | some a, _ => some a.transcript | none, some a => some a.transcript | none, none => none
theorem script_eq {x' : Sown G} {H' : Hist G} (ad' : Admits x'.i (mine recs x'.i) t) (e : H'.map Prod.fst = H.map Prod.fst)
    (s : Sent D g K recs t x H ∨ ready (batchAt D g K recs t x H).2) (s' : Sent D g K recs t x' H' ∨ ready (batchAt D g K recs t x' H').2) :
    scriptOf (batchAt D g K recs t x' H').2 = scriptOf (batchAt D g K recs t x H).2 := by
  have len : H'.length = H.length := by simpa using congrArg List.length e
  have sent {x : Sown G} {H : Hist G} (ad : Admits x.i (mine recs x.i) t) (s : Sent D g K recs t x H) :
      scriptOf (batchAt D g K recs t x H).2 = some (script t (H.map Prod.fst)) := by
    rcases s.cases ad with ⟨len, p, a, s, k, ba, tr, -⟩ | ⟨-, -, -, c, s, k, p, tr, -⟩
    · simp only [scriptOf, p, ba, tr, script, List.length_map, if_pos len]
    · simp only [scriptOf, p, tr]
  have rdy {x : Sown G} {H : Hist G} (ad : Admits x.i (mine recs x.i) t) (s : ready (batchAt D g K recs t x H).2) :
      scriptOf (batchAt D g K recs t x H).2 = some (script t ((H.map Prod.fst).drop (H.length - (lockAt t + 2)))) := by
    obtain ⟨-, -, -, c, pool, p, tr, -⟩ := ready_cases ad s
    simp only [scriptOf, p, tr]
  rcases s with s | s <;> rcases s' with s' | s'
  · rw [sent ad s, sent ad' s', e]
  · have := s.short ad; have := (ready_cases ad' s').1; omega
  · have := s'.short ad'; have := (ready_cases ad s).1; omega
  · rw [rdy ad s, rdy ad' s', e, len]
/-- Before the commit point the message follows from the streams, the private parts and the dithers. -/
theorem early_body (s : Sent D g K recs t x H) (ne : H ≠ []) (early : (batchAt D g K recs t x H).2.phases 0 = none) :
    ∃ a ∈ (batchAt D g K recs t x H).2.batch, ∃ y ∈ a.log.head?, msgAt D g K recs t x H = y.1.body ⟨streams g K x.i x.rid, a.own.received,
      if x.i ∈ t.rounders then nth (dithers g x ((H.map Prod.fst).getLastD {}).sid) else 0⟩ := by
  rcases s.cases ad with ⟨-, -, a, o, k, ba, -, -, hd, sent, -, str, di⟩ | ⟨-, -, -, c, -, -, p, -⟩
  swap; · cases early.symm.trans p
  refine ⟨a, ba, _, hd, ?_⟩
  simp only [msgAt, sent, bodyOf, ← str]
  congr 1
  rw [show (if x.i ∈ t.rounders then nth (dithers g x ((H.map Prod.fst).getLastD {}).sid) else 0) = a.own.dither by simp [di, dith, ne]]
theorem seeds_shown (s : Sent D g K recs t x H) {c : ℕ} {d} (h : (msgAt D g K recs t x H).seeds c = some d) :
    x.i ∈ t.rounders ∧ H ≠ [] ∧ (batchAt D g K recs t x H).2.phases 0 = none := by
  rcases s.cases ad with ⟨-, p, a, o, k, ba, -, -, hd, sent, al, str, di⟩ | ⟨-, -, -, b, o, k, -, -, -, -, -, sent, al⟩
  · simp only [msgAt, sent, bodyOf] at h
    refine ⟨(al.1.2.1 _ _ _ h).2.1, fun e => ?_, p⟩
    subst e
    obtain ⟨ok, ⟨S, key, n, bt⟩, mem, sh⟩ := admits_iff.1 ad
    have e : batchAt D g K recs t x [] = _ := (eval_begin (m := {})).trans (if_pos ⟨rfl, ok, ⟨S, key, n, bt⟩, mem, sh⟩)
    obtain ⟨s, k, u, v⟩ : ∃ s k, second t x.i = .send s k ∧ ∀ o c, (s.body o).seeds c = none := by
      subst bt
      by_cases c : (Task.batch S key n).slots ≠ 0
      · exact ⟨_, _, if_pos c, fun _ _ => rfl⟩
      · exact ⟨_, _, if_neg c, fun _ _ => rfl⟩
    rw [e, u] at sent
    rw [← Response.sent.inj sent, v] at h; cases h
  · simp only [msgAt, sent, bodyOf, al.1.2.2.2] at h; cases h
end MoulinMajority.Sealed.Core
