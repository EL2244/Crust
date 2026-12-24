import MoulinHelped.Sealed.Proof.Inner.World
open Common.Hop MoulinMajority MoulinHelped.Lineage
noncomputable section
namespace MoulinHelped.Sessions
open Classical Finset Function Moulin.Proof
open Shared.Games
open Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {V α β O H Q : Type} {R : Q → Type} {t : Task G} {i : Party G}

def took (a : Run G O O Q R β) (r : Broadcast G) (handed : Bool → Party G → Vals) (ok : Party G → Vals → Bool) :
    Option (Response G ⊕ PartySteps G O Q R β) := match a.wait, a.log.head? with
  | some k, some (s, b) => let l := if s.spread then handed false else r.list
    some (if s.lists ∧ l a.party ≠ b.entry a.party then .inl .quiet else
      ((s.echo.erase a.party).filter fun j => ok j (l j) = false).min.elim (.inr (k r l)) (.inl <| .complaint ·))
  | _, _ => none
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

def next (a : Run G H O Q R β) (own : O) : PartySteps G O Q R β → Run G H O Q R β
  | .send m k => { a with wait := some k, log := (m, m.body own) :: a.log } | .done y => { a with result := some y } | _ => a
def word (own : O) : PartySteps G O Q R β → Response G | .send m _ => .sent (m.body own) | _ => .quiet
def logged (i : Party G) (d : Transcript G) (own : O) (old : List (Tag G)) : PartySteps G O Q R β → List (Tag G)
  | .send m _ => if i ∈ m.echo then (i, d, (m.body own).entry) :: old else old | _ => old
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
theorem took_cases {x : Run G O O Q R β} {k m b} (w : x.wait = some k) (hd : x.log.head? = some (m, b)) (r handed ok) :
    (∃ y, took x r handed ok = some (.inl y) ∧ ¬ y matches .sent _) ∨
      took x r handed ok = some (.inr (k r (if m.spread then handed false else r.list))) := by
  simp only [took, w, hd]
  generalize (if m.spread then handed false else r.list) = l
  split_ifs
  · exact .inl ⟨_, rfl, nofun⟩
  cases ((m.echo.erase x.party).filter fun j => ok j (l j) = false).min
  exacts [.inr rfl, .inl ⟨_, rfl, nofun⟩]
theorem avg_each_succ {k : ℕ} (κ : Fin (k + 1) → PMF β) (F : (Fin (k + 1) → β) → ℝ≥0∞) :
    avg (each (k + 1) κ) F = avg (κ 0) fun a => avg (each k fun i => κ i.succ) fun v => F (Fin.cons a v) := by
  show avg ((κ 0).bind fun a => (each k fun i => κ i.succ).bind fun v => PMF.pure (Fin.cons a v)) F = _
  simp only [avg_bind, avg_pure]; rfl
theorem avg_each {k : ℕ} (κ : Fin k → PMF β) (j : Fin k) (F : β → ℝ≥0∞) : avg (each k κ) (fun v => F (v j)) = avg (κ j) F := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    rw [avg_each_succ]
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero, avg_const]
    | succ j => simp only [Fin.cons_succ, ih, avg_const]
theorem share_mine {recs : Shares G} (t : Task G) : share (mine recs i) t i = share (recs.filter (·.1 = i)) t i := by
  cases t with
  | keygen => rfl
  | batch S key K | reshare S key K =>
    simp only [share, State.share]; split_ifs
    any_goals rfl
    induction recs with
    | nil => rfl
    | cons y l ih =>
      by_cases u : y.1 = i
      · by_cases v : y.2.1 = key <;> simp_all [mine, List.find?_cons]
      · simp_all [mine, List.find?_cons]
theorem rid_task {d : Transcript G} {J : SessionId G} (h : d.sid = some J) : d.task = J.1 := by
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
def fetch (t : Task G) (j : Party G) : Code G (PairStreams × PairStreams) := do pure (← call (Need.stream t j true), ← call (Need.stream t j false))
abbrev Root (G : Setup) := Party G → ℕ ⊕ ℕ
def up (root : Root G) (d : Transcript G) : Transcript G := ⟨d.task, d.past.dropLast ++ [{ nonces := root }]⟩
def Rooted (l : List (Broadcast G)) : Prop := ∃ p, l = p ++ [({} : Broadcast G)]
def ridOf (t : Task G) (root : Root G) : SessionId G := (t, fun j => if j ∈ t.parties ∪ t.receivers then some (root j) else none, 0)
variable {root : Root G} {d : Transcript G} {r : Broadcast G}
theorem up_rid : (up root d).sid = some (ridOf d.task root) := by simp [up, Transcript.sid, ridOf]
theorem Rooted.cons {l : List (Broadcast G)} (h : Rooted l) : Rooted (r :: l) := let ⟨p, e⟩ := h; ⟨r :: p, by rw [e]; rfl⟩
theorem up_cons (h : Rooted d.past) : up root ⟨d.task, r :: d.past⟩ = ⟨(up root d).task, r :: (up root d).past⟩ := by
  obtain ⟨p, e⟩ := h; simp [up, e, List.dropLast_cons_of_ne_nil]
theorem up_length (h : Rooted d.past) : (up root d).past.length = d.past.length := by obtain ⟨p, e⟩ := h; simp [up, e]
theorem up_after (h : Rooted d.past) : up root d.afterCommit = (up root d).afterCommit ∧ Rooted d.afterCommit.past ∧
    (up root d.afterCommit).reply 4 = d.afterCommit.reply 4 := by
  obtain ⟨t, past⟩ := d
  obtain ⟨p, rfl⟩ : ∃ p, past = p ++ [({} : Broadcast G)] := h
  have (t : Task G) (q : List (Broadcast G)) : (up root ⟨t, q ++ [({} : Broadcast G)]⟩).reply 4 = (⟨t, q ++ [({} : Broadcast G)]⟩ : Transcript G).reply 4 := by
    simp [up, Transcript.reply]
  by_cases k : t.slots = 0
  · simp only [Transcript.afterCommit, up, if_pos k]; exact ⟨(if_pos k).symm, ⟨p, rfl⟩, this t p⟩
  have e (x : Broadcast G) : (⟨t, p ++ [x]⟩ : Transcript G).afterCommit =
      ⟨t.afterCommit, (p.reverse.take 2 ++ p.reverse.getD 5 {} :: p.reverse.drop 4).reverse ++ [x]⟩ := by
    simp [Transcript.afterCommit, k, Transcript.reply]
  rw [e]
  exact ⟨by simp only [up, List.dropLast_concat, e], ⟨_, rfl⟩, this ..⟩
def ownWith (T : Table G) (a : PrepRun G) : PartyState G :=
  ⟨fun j => (a.own.1.named j).getD (if j ∈ G.corrupt then 0 else (T a.party j, T j a.party)), a.own.1.received, a.own.2⟩
theorem own_eq {w : World G} {a : PrepRun G} {I T} (e : a.transcript.sid = some I) (h : w.tables.lookup I = some T) :
    w.own a = ownWith T a := by simp only [World.own, e, Option.bind_some, h, Option.getD_some]; rfl

def freshRun (j : Party G) (t : Task G) : PrepRun G := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], (t.plan.party t j).cont, none⟩
/-- The run and the answer of the game after the steps q. A batch that becomes ready keeps its term, and a helper sends it. -/
def settled (a : OnlineRun G) : PostCommit G (Option ReadyBatch) → Response G × OnlineRun G
  | .done b => (a.deposit b, a.ready b)
  | q => (word a.own.2 q, next a a.own.2 q)
theorem serve_eq (o : Oracles) (u : State G) (a : OnlineRun G) (x : Ask) (h : ∀ key sh, x ≠ .store key sh) :
    ∃ w r, fixed o (u.serve a x) = .pure (Hop.eval o (answered x), { u with sessions := w, reports := r }) := by
  cases x with
  | store key sh => exact (h key sh rfl).elim
  | matrix | weights | report => exact ⟨_, _, rfl⟩
  | spend key A msg =>
    have := fixed_eval o (still_answered (.spend key A msg)).1
    exact ⟨_, _, by rw [State.serve, fixed_map, ← answered, this, PMF.pure_map]⟩
  | offsets r A mu wt =>
    refine ⟨_, _, Eq.trans ?_ ((congrArg (PMF.map (·, u)) (fixed_eval o (still_answered (.offsets r A mu wt)).1)).trans (PMF.pure_map ..))⟩
    rw [State.serve, answered, fixed_map, fixed_map, PMF.map_comp]; rfl
theorem settle_eq (o : Oracles) {c : ℕ} {p : PostCommit G (Option ReadyBatch)} (h : Names (fun _ => False) p) {u : State G} {a : OnlineRun G}
    (ha : u.runs[c]? = some a) : let q := Hop.eval o (asked p); ∃ waves reports,
      fixed o (State.settle realHooks c p u) = .pure ((settled a q).1, ⟨u.runs.set c (settled a q).2,
        logged a.party a.transcript a.own.2 u.tags q, u.stored, reports, waves, u.attemptsSpent, u.fast⟩) := by
  have same : u.runs.set c a = u.runs := by
    obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 ha; exact List.set_getElem_self ..
  induction p generalizing u with
  | ask x k ih =>
    obtain ⟨w, r, e⟩ := serve_eq o u a x fun key sh e => h.1 key sh e
    obtain ⟨w', r', e'⟩ := ih (Hop.eval o (answered x)) (h.2 _) (u := { u with sessions := w, reports := r }) ha same
    refine ⟨w', r', ?_⟩
    rw [eval_asked, ← e', State.settle, ha]
    exact (fixed_bind ..).trans ((congrArg (PMF.bind · _) e).trans (PMF.pure_bind ..))
  | send m k =>
    refine ⟨u.sessions, u.reports, ?_⟩
    rw [State.settle, ha]
    show PMF.pure _ = PMF.pure _
    simp only [ha, Option.getD_some, Run.send]; rfl
  | done b =>
    refine ⟨u.sessions, u.reports, ?_⟩
    rw [State.settle, ha, List.modify_eq_set_getElem?, ha]; rfl
  | fail => exact ⟨u.sessions, u.reports, congrArg (fun l => PMF.pure (Response.quiet, ({ u with runs := l } : State G))) same.symm⟩
end MoulinHelped.Sessions
