import MoulinMajority.Sessions.Proof.World
open Common.Hop MoulinMajority.Lineage
noncomputable section
namespace MoulinMajority.Sessions
open Classical Finset Function Moulin.Proof
open Shared.Games
open Common hiding put put_self put_ne
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {V α β O H Q : Type} {R : Q → Type} {Y : Type} {D : Form G V Y}

abbrev Fix (G : Setup) := (z : Cell G ⊕ Ora) → Cells G z
variable (g : Fix G)
abbrev ora : Oracles := fun z => g (.inr z)
def val (x : Use G) : x.Ans := g (.inl (.own x.pair x))
def lefts (i : Party G) (n : ℕ) (p : Code G α) (s : Ideal G) : PMF (α × Ideal G) := fixed g ((p.via (Need.sys i n)).serve ideal s)
def rights (p : Both G α) (z : GameState G) : PMF (α × GameState G) := fixed g (p.serve (Hop.under _ core) z)
variable {g} {i : Party G} {n : ℕ} {s s' : Ideal G} {z z' : GameState G} {t : Task G} {late : Bool}
theorem lefts_bind (p : Code G α) (f : α → Code G β) : lefts g i n (p >>= f) s = (lefts g i n p s).bind fun r => lefts g i n (f r.1) r.2 := by
  rw [lefts, Hop.via_bind, serve_bind', fixed_bind]; rfl
theorem lefts_then {p : Code G α} {a} (f : α → Code G β) (h : lefts g i n p s = .pure (a, s')) :
    lefts g i n (p >>= f) s = lefts g i n (f a) s' := by rw [lefts_bind, h, PMF.pure_bind]
theorem rights_bind (p : Both G α) (f : α → Both G β) : rights g (p >>= f) z = (rights g p z).bind fun r => rights g (f r.1) r.2 := by
  rw [rights, serve_bind', fixed_bind]; rfl
theorem rights_then {p : Both G α} {a} (f : α → Both G β) (h : rights g p z = .pure (a, z')) :
    rights g (p >>= f) z = rights g (f a) z' := by rw [rights_bind, h, PMF.pure_bind]
theorem rights_pure (a : α) : rights g (pure a) z = .pure (a, z) := rfl
theorem rights_move (x : Move G) : rights g (move x) z = fixed (ora g) (core x z) :=
  (congrArg _ (bind_pure _)).trans (OneKey.fixed_second' ..)
theorem rights_each {k : ℕ} {f : Fin k → Both G α} {v : Fin k → α} (h : ∀ j, rights g (f j) z = .pure (v j, z)) :
    rights g (each k f) z = .pure (v, z) := by
  induction k with
  | zero => exact congrArg (fun v => PMF.pure (v, z)) (funext fun j => j.elim0)
  | succ k ih =>
    exact (rights_then _ (h 0)).trans ((rights_then _ (ih fun j => h j.succ)).trans (congrArg (fun v => PMF.pure (v, z)) (Fin.cons_self_tail v)))
theorem lefts_each {k : ℕ} {f : Fin k → Code G α} {v : Fin k → α} (h : ∀ j, lefts g i n (f j) s = .pure (v j, s)) :
    lefts g i n (each k f) s = .pure (v, s) := by
  induction k with
  | zero => exact congrArg (fun v => PMF.pure (v, s)) (funext fun j => j.elim0)
  | succ k ih =>
    exact (lefts_then _ (h 0)).trans ((lefts_then _ (ih fun j => h j.succ)).trans (congrArg (fun v => PMF.pure (v, s)) (Fin.cons_self_tail v)))
def countsOf (z : GameState G) : Counts := ⟨z.1.runs.length, z.2.runs.length, z.1.tags.length + z.2.tags.length⟩
theorem rights_counts : rights g counts z = .pure (countsOf z, z) := by
  show PMF.pure (Counts.mk _ (List.map _ _).length _, z) = _
  rw [List.length_map]; rfl
theorem lefts_up {p : X α} (h : Still p) : lefts g i n (p.via fun z => call (Need.ora z)) s = .pure (Hop.eval (ora g) p, s) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact h.1.elim
  | ask x k ih => exact ih _ ⟨h.1 _⟩
theorem lefts_tags {k : ℕ} (tw : Fin k → Party G) (past) (e : Fin k → Vals) :
    lefts g i n (each k fun j => call (Need.tag t (tw j) late past (e j))) s = .pure (fun j => val g (.tag ⟨n, t, i, tw j⟩ late past (e j)),
      { s with made := ((List.finRange k).map fun j => .tag ⟨n, t, i, tw j⟩ late past (e j)).reverse ++ s.made }) := by
  induction k generalizing s with
  | zero => exact congrArg (fun v => PMF.pure (v, s)) (funext fun j => j.elim0)
  | succ k ih =>
    refine (lefts_then (s' := { s with made := _ :: s.made }) _ rfl).trans ((lefts_then _ (ih (fun j => tw j.succ) fun j => e j.succ)).trans ?_)
    refine congrArg PMF.pure (Prod.ext (funext fun j => by cases j using Fin.cases <;> rfl) ?_)
    simp [List.finRange_succ, comp_def]

def passes (g : Fix G) (made : List (Use G)) (x : Link G) (late : Bool) (past : List (Broadcast G)) (e : Vals) (y : Mac) : Bool :=
  decide (y = val g (.tag x late past e) ∧ (x.a ∈ G.corrupt ∨ .tag x late past e ∈ made))
def took (a : Run G O O Q R β) (r : Broadcast G) (handed : Bool → Party G → Vals) (ok : Party G → Vals → Bool) :
    Option (Response G ⊕ PartySteps G O Q R β) := match a.wait, a.log.head? with
  | some k, some (s, b) => let l := if s.spread then handed false else r.list
    some (if s.lists ∧ l a.party ≠ b.entry a.party then .inl .quiet else
      ((s.echo.erase a.party).filter fun j => ok j (l j) = false).min.elim (.inr (k r l)) (.inl <| .complaint ·))
  | _, _ => none
theorem open_pair (hi : i ∉ G.corrupt) (j : Party G) : Open (pairOf j i) ↔ j ∈ G.corrupt := by
  rcases le_total j i with u | u <;> simp [Open, pairOf, u, hi]
theorem lefts_hear (hi : i ∉ G.corrupt) (a : Run G O O Q R β) (r handed tags) : lefts g i n (hear t late a r handed tags) s =
    .pure (took a r handed fun j e => passes g s.made ⟨n, t, j, i⟩ late a.transcript.past e (tags j), s) := by
  unfold hear took
  rcases a.wait with _ | k
  · rfl
  rcases a.log.head? with _ | ⟨m, b⟩
  · rfl
  refine (lefts_then _ (lefts_each (v := fun j => passes g s.made ⟨n, t, j, i⟩ late a.transcript.past
    ((if m.spread then handed false else r.list) j) (tags j)) fun j => ?_)).trans rfl
  show fixed g (ideal (.check ..) s >>= _) = _
  generalize (if m.spread then handed false else r.list) j = e
  simp only [ideal, open_pair hi, passes]
  split_ifs with c
  · exact congrArg (fun v => PMF.pure (v, s)) (decide_eq_decide.2 (and_iff_left c).symm)
  · exact congrArg (fun v => PMF.pure (v, s)) (decide_eq_false fun u => c u.2).symm
theorem rights_failing (b : Books D) (past l tags) : rights g (failing b i n t late past l tags) z =
    .pure (univ.filter fun j => passes g b.made ⟨n, t, j, i⟩ late past (l j) (tags j) = false, z) :=
  rights_then _ (rights_each fun _ => rfl)
theorem take_eq {a : Run G O O Q R β} {a' : Run G H O Q R β} {tags apart r named handed} {ok : Party G → Vals → Bool} {k m b}
    (w : a.wait = some k) (hd : a.log.head? = some (m, b)) (e₁ : a'.wait = a.wait) (e₂ : a'.log.head? = a.log.head?) (e₃ : a'.party = a.party)
    (u : ∀ j ∉ G.corrupt, ∀ e, ok j e = true → ¬ apart j ∧ ∃ τ ∈ tags, τ.1 = j ∧ τ.2.1 = a'.transcript ∧ τ.2.2 a.party = e) :
    a'.take tags apart r ⟨named, handed, univ.filter fun j => ok j ((if m.spread then handed false else r.list) j) = false⟩ =
      took a r handed ok := by
  simp only [Run.take, took, e₁, e₂, e₃, w, hd, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  congr 4
  refine filter_congr_decidable .. |>.trans (filter_congr fun j _ => ?_)
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun c => c.elim id fun c => by_contra fun v => ?_, .inl⟩
  obtain ⟨x, τ, mτ, y⟩ := u j c.1 _ (by simpa using v)
  exact c.2.elim x fun c => c τ mτ y

def point (n : ℕ) (t : Task G) (i : Party G) (late : Bool) (past : List (Broadcast G)) (b : Message G) (j : Party G) : Use G :=
  .tag ⟨n, t, i, j⟩ late past (b.entry j)
def Tagged (g : Fix G) (n : ℕ) (t : Task G) (i : Party G) (late : Bool) (past : List (Broadcast G)) (d : Transcript G) (old new : List (Tag G))
    (y : Out G) (made : List (Use G)) : Prop := new = old ∧ y.2 = 0 ∧ made = [] ∨ ∃ b, y.1 = .sent b ∧ new = (i, d, b.entry) :: old ∧
  y.2 = (fun j => val g (point n t i late past b j)) ∧ made = ((List.finRange G.n).map (point n t i late past b)).reverse
def playRest (i : Party G) (n : ℕ) (t : Task G) (at' : Counts → Counts → Bool × List (Broadcast G)) (c : Counts) (y : Response G) :
    Both G (Out G × List (Use G) × Counts × Counts) := do
  let c' ← counts
  let point (body : Message G) (j : Party G) := Use.tag ⟨n, t, i, j⟩ (at' c c').1 (at' c c').2 (body.entry j)
  match y with
  | .sent body => if c'.tags ≤ c.tags then pure ((y, 0), [], c, c') else
      (fun tags => ((y, tags), ((List.finRange G.n).map (point body)).reverse, c, c')) <$> each G.n fun j => cell (point body j)
  | _ => pure ((y, 0), [], c, c')
theorem play_split (x : Move G) (said at') : rights g (play i n t x said at') z =
    (fixed (ora g) (core x z)).bind fun r => rights g (playRest i n t at' (countsOf z) (said r.1)) r.2 := by
  refine (rights_then _ rights_counts).trans ((rights_bind ..).trans ?_)
  rw [show ∀ f : x.Reply → Response G, f <$> move x = move x >>= fun y => pure (f y) from fun _ => rfl, rights_bind, rights_move, PMF.bind_bind]
  exact congrArg _ (funext fun r => PMF.pure_bind ..)
theorem play_rest {at'} {y : Out G} {made past d old new}
    (ha : at' (countsOf z) (countsOf z') = (late, past)) (T : Tagged g n t i late past d old new y made)
    (c : (countsOf z').tags + old.length = (countsOf z).tags + new.length) :
    rights g (playRest i n t at' (countsOf z) y.1) z' = .pure ((y, made, countsOf z, countsOf z'), z') := by
  refine (rights_then _ rights_counts).trans ?_
  obtain ⟨y, tags⟩ := y
  rcases T with ⟨rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl⟩
  · cases y <;> dsimp only
    · rfl
    · rw [if_pos (by omega)]; rfl
    all_goals rfl
  · dsimp only
    rw [if_neg (by rw [List.length_cons] at c; omega), ha]
    exact rights_then _ (rights_each fun _ => rfl)
theorem rights_play {x : Move G} {said at'} {y₀} {y : Out G} {made past d old new} (h : fixed (ora g) (core x z) = .pure (y₀, z'))
    (e : said y₀ = y.1) (ha : at' (countsOf z) (countsOf z') = (late, past)) (T : Tagged g n t i late past d old new y made)
    (c : (countsOf z').tags + old.length = (countsOf z).tags + new.length) :
    rights g (play i n t x said at') z = .pure ((y, made, countsOf z, countsOf z'), z') := by
  rw [play_split, h, PMF.pure_bind, e]; exact play_rest ha T c
def next (a : Run G H O Q R β) (own : O) : PartySteps G O Q R β → Run G H O Q R β
  | .send m k => { a with wait := some k, log := (m, m.body own) :: a.log } | .done y => { a with result := some y } | _ => a
def word (own : O) : PartySteps G O Q R β → Response G | .send m _ => .sent (m.body own) | _ => .quiet
def logged (i : Party G) (d : Transcript G) (own : O) (old : List (Tag G)) : PartySteps G O Q R β → List (Tag G)
  | .send m _ => if i ∈ m.echo then (i, d, (m.body own).entry) :: old else old | _ => old
theorem lefts_send (a : Run G O O Q R β) (e : a.party = i) (p : PartySteps G O Q R β) (d old) : ∃ tags made,
    lefts g i n (send t late a p) s = .pure (((word a.own p, tags), next a a.own p), { s with made := made ++ s.made }) ∧
    Tagged g n t i late a.transcript.past d old (logged i d a.own old p) (word a.own p, tags) made := by
  cases p with
  | send m k =>
    subst e; unfold send logged; dsimp only; split_ifs
    · exact ⟨_, _, lefts_then _ (lefts_tags id _ _), .inr ⟨_, rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨0, [], rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | _ => exact ⟨0, [], rfl, .inl ⟨rfl, rfl, rfl⟩⟩

def Spreads (d : ℕ) : ℕ → PostCommit G β → Prop
  | m, .send s k => s.spread = decide (m = d) ∧ ∀ r l, Spreads d (m + 1) (k r l)
  | m, .ask _ k => ∀ y, Spreads d m (k y)
  | _, _ => True
def Flat : PostCommit G β → Prop | .send s k => s.spread = false ∧ ∀ r l, Flat (k r l) | .ask _ k => ∀ y, Flat (k y) | _ => True
theorem Flat.bind {p : PostCommit G α} {f : α → PostCommit G β} (h : Flat p) (h' : ∀ a, Flat (f a)) : Flat (p >>= f) := by
  induction p with
  | done a => exact h' a
  | fail => trivial
  | send m k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => exact fun y => ih y (h y)
theorem Flat.spreads {p : PostCommit G β} (h : Flat p) {d m} (u : d < m) : Spreads d m p := by
  induction p generalizing m with
  | send s k ih => exact ⟨h.1.trans (decide_eq_false u.ne').symm, fun r l => ih r l (h.2 r l) (by omega)⟩
  | ask x k ih => exact fun y => ih y (h y) u
  | _ => trivial
theorem flat_fitted (S f l) : Flat (fitted S f l : PostCommit G _) := by unfold fitted; cases fit G.point S f l <;> trivial
theorem flat_require (p : Prop) : Flat (require p : PostCommit G _) := by unfold require; split <;> trivial
theorem flat_listing (S E x step) : Flat (listing i S E x step : PostCommit G _) := ⟨rfl, fun _ _ => trivial⟩
theorem flat_opened (x step) : Flat (openChecked t i x step) :=
  (flat_listing ..).bind fun _ => (flat_fitted ..).bind fun _ => trivial
def First : PostCommit G β → Prop | .send s k => s.spread = true ∧ ∀ r l, Flat (k r l) | _ => False
theorem First.bind {p : PostCommit G α} {f : α → PostCommit G β} (h : First p) (h' : ∀ a, Flat (f a)) : First (p >>= f) := by
  cases p with
  | send m k => exact ⟨h.1, fun r l => (h.2 r l).bind h'⟩
  | _ => exact h.elim
theorem First.spreads {p : PostCommit G β} (h : First p) (d) : Spreads d d p := by
  cases p with
  | send m k => exact ⟨h.1.trans (decide_eq_true rfl).symm, fun r l => (h.2 r l).spreads (Nat.lt_succ_self _)⟩
  | _ => exact h.elim
theorem first_spread (n x more step) : First (openBatched t i n x more step) :=
  ⟨rfl, fun _ _ => (flat_fitted ..).bind fun _ => (flat_listing ..).bind fun _ => (flat_fitted ..).bind fun _ => trivial⟩
def Calm (d m : ℕ) (p : PostCommit G β) : Prop := Names (fun _ => False) p ∧ Spreads d m p
theorem calm_loading (key word told) : Calm 0 0 (some <$> openMaskedKey t i key word told) := by
  have : First (openMaskedKey t i key word told) := (first_spread ..).bind fun _ _ => trivial
  exact ⟨names_map names_loading, (this.bind fun _ => by trivial).spreads 0⟩
theorem calm_signing (pool ts m) : Calm 1 0 ((fun _ => none) <$> signing t i pool ts m : PostCommit G (Option ReadyBatch)) := by
  refine ⟨names_map names_signing, fun mu => ⟨rfl, fun r l => First.spreads ?_ 1⟩⟩
  refine First.bind (p := openBatched t i _ _ _ _ >>= _) (First.bind (first_spread ..) fun w => ?_) fun _ => True.intro
  intro pick
  exact (flat_require _).bind fun _ => (flat_opened ..).bind fun _ => (flat_opened ..).bind fun _ => (flat_require _).bind fun _ =>
    And.intro rfl fun _ _ => trivial
theorem eval_asked (o : Oracles) (x : Ask) (k : x.Ans → PostCommit G β) : Hop.eval o (asked (.ask x k)) = Hop.eval o (asked (k (Hop.eval o (answered x)))) :=
  eval_bind ..
theorem Calm.asked {d m} {p : PostCommit G β} (h : Calm d m p) (o : Oracles) : Calm d m (Hop.eval o (Sessions.asked p)) := by
  induction p with
  | ask x k ih => rw [eval_asked]; exact ih _ ⟨h.1.2 _, h.2 _⟩
  | _ => exact h
theorem settle_eq (o : Oracles) {c : ℕ} {p : PostCommit G (Option ReadyBatch)} (h : Names (fun _ => False) p) {u : State G} {a : OnlineRun G}
    (ha : u.runs[c]? = some a) : let q := Hop.eval o (asked p); ∃ kept waves reports, kept.join = (next a a.own.2 q).result.join ∧
      fixed o (State.settle realHooks c p u) = .pure (word a.own.2 q, ⟨u.runs.set c { next a a.own.2 q with result := kept },
        logged a.party a.transcript a.own.2 u.tags q, u.stored, reports, waves, u.attemptsSpent⟩) := by
  have same : u.runs.set c a = u.runs := by
    obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 ha; exact List.set_getElem_self ..
  induction p generalizing u with
  | ask x k ih =>
    have : ∃ w r, fixed o (u.serve a x) = .pure (Hop.eval o (answered x), { u with sessions := w, reports := r }) := by
      cases x with
      | store key sh => exact (h.1 key sh rfl).elim
      | matrix | weights | report => exact ⟨_, _, rfl⟩
      | spend key A msg =>
        have := fixed_eval o (still_answered (.spend key A msg)).1
        exact ⟨_, _, by rw [State.serve, fixed_map, ← answered, this, PMF.pure_map]⟩
      | offsets r A mu wt =>
        refine ⟨_, _, Eq.trans ?_ ((congrArg (PMF.map (·, u)) (fixed_eval o (still_answered (.offsets r A mu wt)).1)).trans (PMF.pure_map ..))⟩
        rw [State.serve, answered, fixed_map, fixed_map, PMF.map_comp]; rfl
    obtain ⟨w, r, e⟩ := this
    obtain ⟨kp, w', r', ek, e'⟩ := ih (Hop.eval o (answered x)) (h.2 _) (u := { u with sessions := w, reports := r }) ha same
    refine ⟨kp, w', r', by rwa [eval_asked], ?_⟩
    rw [eval_asked, ← e', State.settle, ha]
    exact (fixed_bind ..).trans ((congrArg (PMF.bind · _) e).trans (PMF.pure_bind ..))
  | send m k =>
    refine ⟨a.result, u.sessions, u.reports, rfl, ?_⟩
    rw [State.settle, ha]
    show PMF.pure _ = PMF.pure _
    simp only [ha, Option.getD_some, Run.send]; rfl
  | done b =>
    refine ⟨b.map some, u.sessions, u.reports, by cases b <;> rfl, congrArg (fun l => PMF.pure (Response.quiet, ({ u with runs := l } : State G))) ?_⟩
    rw [List.modify_eq_set_getElem?, ha]; cases b <;> rfl
  | fail => exact ⟨a.result, u.sessions, u.reports, rfl, congrArg (fun l => PMF.pure (Response.quiet, ({ u with runs := l } : State G))) same.symm⟩
end MoulinMajority.Sessions
