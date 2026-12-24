import Sylvanite.Proof.Impl.Tokens.DeskRealRel
/-! An action of the engine gets its result. -/
open Aeneas Aeneas.Std sylvanite_tokens machine
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind Impl.Tok.Shape

theorem plan_congr (c : Clerk) (a : Action) {d d' : Bool} (h : counts a → d = d') (now) :
    c.plan (Ind.shown a) d now = c.plan (Ind.shown a) d' now := by
  simp only [Clerk.plan, shown_counts]
  by_cases e : counts a <;> simp [e, h]

theorem plan_facts (c : Clerk) {a : Action} (w : inward a = false) (d now t) : let c' := c.plan (Ind.shown a) d now
    (c'.stage = .idle ∨ c'.stage = .pass → inward a = false ∧ a ≠ .List) ∧ c'.stage ≠ .take ∧
    (∃ o, c'.emit t = some o ∧ (o.ends ↔ c'.stage = .idle)) ∧ (c'.stage ≠ .idle → Suits c'.stage a) ∧
    (ended a → c'.stage = .idle ∨ c'.stage = .release) ∧ (c'.stage ≠ .idle → c'.stage ≠ .release → ended a = false) := by
  dsimp only [Clerk.plan, Clerk.emit]
  generalize (if counts (Ind.shown a) = true ∧ d = false then _ else _ : ℕ) - t.val = z
  cases a <;> (try rw [shown_swap]) <;> dsimp only [Ind.shown, redact]
  case Swap r _ _ => by_cases x : r = 0#u8 <;> by_cases y : r = 2#u8 ∧ c.op = 1#u8 <;> simp [inward, passed, Suits, ended, Out.ends, x, y]
  case Header | Count | Fail => cases c.holds <;> simp [inward, passed, Suits, ended, Out.ends]
  case List => simp [Suits, ended]; rfl
  case Read | Get | Post => simp [inward, passed, Suits, ended, Out.ends]
  all_goals cases w

variable {T K St Sk E Q : Type} {R : Q → Type} {M : Model Q R} {l : Limits} {D P : ℕ} {k : Kind}
  {I : sylvanite_core.scheme.Scheme T K St Sk E} {code : U8} [Secrets] {N : ℕ} {Λ : Keys.Lists}

omit [Secrets] in
theorem seats_shelf (u : Ind.User K St) (h) {x} (e : x < 3) : seats u h x = u.tabs true (3 * h + x) := by
  rw [seats, Nat.mod_eq_of_lt e]

/-- The object after the engine's next action. -/
theorem settled {s : accept.Config} {lead no c₀ now u h a io dr} {d d' : desk.Desk K St} {c : Clerk} {t : Tab K St}
    (mk : made I code k s (secret s no) = some c₀) (so : Sound (completed s))
    (en : Entered d c now u (3 * h + c.shelf) a io d') (kp : d.site = c.site ∧ d.client.config = completed s)
    (sm : c.shelf < 3 ∧ c.began < 2 ^ 63 ∧ c.version ≤ N) (ot : ∀ x < 3, x ≠ c.shelf → ∀ y ∈ seats u h x, Base c₀ y.now)
    (st : c.started = true) (fr : c.op = 0#u8 → d'.client.memory.shown ∨ Base c₀ d'.client ∧ ended a)
    (sh : ended a = false → d.clerk.shelf.val = c.shelf) (hd : counts a → dr = d'.client.engine.drawn) (o : t.owner = c.owner) :
    let c' := c.plan (Ind.shown a) dr now.val
    seen now io = c'.emit now ∧ TRel k I code N (some (s, lead, no)) (seats u h)
      { t with d := d', todo := if (seen now io).all (·.ends) then none else some io, dead := (seen now io).isNone }
      { c' with dead := (c'.emit now).isNone } := by
  intro c'
  have e : c' = c.plan (Ind.shown a) d'.client.engine.drawn now.val := plan_congr c a hd _
  obtain ⟨f₁, f₂, ⟨ou, f₃, f₄⟩, f₅, f₆, f₇⟩ := plan_facts c en.out dr now.val now
  have io' : io = ioOf (completed s) d'.clerk a c'.stage := by rw [e, en.io, kp.2]
  have se : seen now io = c'.emit now := io' ▸ seen_ioOf now so rfl (e ▸ en.last) f₁
  obtain ⟨x, tx, x₁, x₂, x₃, x₄⟩ := en.tab
  have tx' : seats u h c.shelf = some x := (seats_shelf u h sm.1).trans tx
  refine ⟨se, o, by rw [se], fun z => by simp [se, f₃, f₄.2 z, c'], by simp [f₃, c'], s, lead, no, c₀, rfl, mk, fun _ => ⟨?_, fun z => ?_⟩⟩
  · exact ⟨⟨en.kept.1.trans kp.1, en.cfg.trans kp.2⟩, ⟨en.same.1, en.same.2, en.same.3, en.same.4, en.same.5⟩,
      sm, ot, by change (seats u h c.shelf).elim _ _; rw [tx']; exact x₁,
      fun y => (fr y).imp_right (·.1), fun y => by cases st.symm.trans y⟩
  · have z : c'.stage ≠ .idle := z
    refine ⟨io, a, by simp [se, f₃, mt f₄.1 z, c'], io', ⟨rfl, fun y => en.todo (e ▸ z) (e ▸ y)⟩, ⟨e ▸ en.stage, e ▸ en.last⟩, en.pair, f₅ z,
      ⟨st, fun y => (fr y).imp_right fun q => (f₆ q.2).resolve_left z⟩, fun y => ?_, fun y => (f₂ y).elim⟩
    have ne := f₇ z y
    refine ⟨en.kept.2 ▸ sh ne, x, tx', by simp [x₂, ne], x₄, fun p q => ?_⟩
    change c'.last ≤ _
    simp [e, Clerk.plan, shown_counts, p, ← x₄, q, x₃]

theorem lost {s : accept.Config} {lead no c₀ tb} {d : desk.Desk K St} {c : Clerk} {t : Tab K St}
    (mk : made I code k s (secret s no) = some c₀) (o : t.owner = c.owner) (e : c.stage = .idle) :
    TRel k I code N (some (s, lead, no)) tb { t with d, todo := none, dead := true } { c with dead := true } :=
  ⟨o, rfl, fun _ => rfl, fun _ => e, s, lead, no, c₀, rfl, mk, nofun⟩

/-- The key that a list selects. -/
def news (P : ℕ) : At → At → Option (ℕ × Bytes)
  | .List .., .DueSwap p => p.key.map fun e => (p.now.val / P + 1, vV e.key)
  | _, _ => none

def rekey (pos : At) (a : Action) (cur : Bytes) (fault : Option Bool) (key : Option Bytes) : Option Bytes :=
  match pos, a with
  | .KeySwap _ e, .Swap _ old _ => if cur = vV old ∧ fault ≠ some false then vV e.key else key
  | _, _ => key

omit [Secrets] in
theorem enter_some (w : World Λ K St) (h t now io d) : w.enter P h t now (some (io, d)) = (seen now io, { w with
    issued := (news P t.d.client.at d.client.at).elim w.issued fun x => Function.update w.issued x.1 x.2
    newest := (news P t.d.client.at d.client.at).elim w.newest fun x => x.2
    tabs := Function.update w.tabs h (some { t with
      d, todo := if (seen now io).all (·.ends) then none else some io, dead := (seen now io).isNone }) }) := by
  simp only [World.enter, news]
  split
  · rename_i p x y; simp only [x, y]; cases p.key <;> rfl
  · split <;> simp_all

omit [Secrets] in
theorem news_none {a b} (h : ∀ p, b ≠ .DueSwap p) : news P a b = none := by
  unfold news; split
  · exact (h _ rfl).elim
  · rfl

noncomputable def posOf (p : At) : Pos := hollow ((atV p).map (fun _ => ()) fun _ => ())

omit [Secrets] in
theorem ghost (g : Hall Λ) (n : ℕ) (p : At) (a : Action) (pr : Pair p a) (cur fault) (o : Option At) {b} (e : b = Ind.shown a) :
    (match (generalizing := false) some (posOf p), o.map posOf with
      | some (.list ..), some (.dueSwap p) => p.key.elim g fun e =>
          { g with issued := Function.update g.issued (p.now / P + 1) e.key, newest := e.key }
      | some (.keySwap _ e), _ => match (generalizing := false) b with
        | .Swap _ old _ => if cur = vV old ∧ fault ≠ some false then g.store n { g.users n with key := e.key } else g
        | _ => g
      | _, _ => g) = { g with
        issued := (o.bind (news P p)).elim g.issued fun x => Function.update g.issued x.1 x.2
        newest := (o.bind (news P p)).elim g.newest fun x => x.2
        users := Function.update g.users n { g.users n with key := rekey p a cur fault (g.users n).key } } := by
  subst e
  cases p
  case List =>
    rcases o with _ | o
    · simp [posOf, hollow, atV, Client.At.map, rekey]
    cases o <;> simp [posOf, hollow, atV, Client.At.map, rekey, news, planV]
    rename_i p; cases p.key <;> simp [entryV]
  case KeySwap =>
    have : o.bind (news P (.KeySwap ‹_› ‹_›)) = none := by cases o <;> rfl
    cases a <;> simp [Pair, keyed] at pr
    rename_i old _
    obtain ⟨-, -, rfl⟩ := pr
    by_cases q : cur = vV old ∧ fault ≠ some false
    · simp only [rekey, this, if_pos q]; exact if_pos q
    · simp only [rekey, this, if_neg q, Function.update_eq_self]; exact if_neg q
  all_goals
    cases o <;> simp [posOf, hollow, atV, Client.At.map, rekey, news]

variable [sylvanite_core.Hasher] {w : World Λ K St} {g g₀ : Hall Λ} {s : Below K St}

/-- `d` and `c` are the object and its clerk after `heard`; `wu` is the store after the step. -/
theorem give_bis (r : Bound D P k I code N w g₀ s) {h t cf lead no c₀ a x ev fault broken now N'} {c : Clerk} {d : desk.Desk K St} {wu : User}
    (le : N ≤ N') (hN : N' < 2 ^ 63 + 64) (o : t.owner = c.owner) (cl : d.client = t.d.client)
    (hg : g = { g₀ with users := Function.update g₀.users c.owner (g.users c.owner) })
    (c₁ : (w.users c.owner).cfg = some (cf, lead, no)) (c₂ : wu.cfg = some (cf, lead, no)) (c₃ : (s.1 c.owner).cfg = some (cf, lead.val))
    (mk : made I code k cf (secret cf no) = some c₀) (so : Sound (completed cf))
    (st : Still N' cf c₀ d c (seats (s.1 c.owner) h)) (sd : c.started = true ∧ (c.op = 0#u8 → d.client.memory.shown))
    (sh : d.clerk.shelf.val = c.shelf) (tx : seats (s.1 c.owner) h c.shelf = some x) (x₁ : x.todo = some a) (x₂ : x.drawn = d.client.engine.drawn)
    (td : c.todo = Ind.shown a) (pr : Pair d.client.at a) (co : engine.coins I d.client a = .ok none) (na : asks a = false) (dw : draws a = false)
    (rd : Ind.Reads 300 s.2.time lead now) (nb : now.val < 2 ^ 63) (nl : ¬ Late 300 x.asked x.drawn a now)
    (U : let u := s.1 c.owner; let y := outer (Function.update u.records 2#u8 (u.shelves c.shelf)) ev fault a
      URel D P k I code N' wu { g.users c.owner with key := rekey d.client.at a (u.records 1#u8) fault (g.users c.owner).key }
        { u with records := y.2, shelves := Function.update u.shelves c.shelf (y.2 2#u8) }) :
    Bis (fun o o' => o.1 = o'.1.1 ∧ Bound D P k I code N' o.2 o'.1.2 o'.2)
      ({ w with users := Function.update w.users c.owner wu }.enter P h t now <$> work (M := M) I broken now 17
        (engine.resume d.client (outer (Function.update (s.1 c.owner).records 2#u8 ((s.1 c.owner).shelves c.shelf)) ev fault a).1 now >>=
          fun y => desk.enter I { d with client := y.2 } y.1 now))
      (below l k I code (give P g h c ev fault broken now) s) := by
  have s3 := st.small.1
  have tx' := (seats_shelf _ h s3).symm.trans tx
  have xn : x.now = d.client := by have := st.cur; rwa [tx] at this
  have m3 : (3 * h + c.shelf) % 3 = c.shelf := by omega
  set u := s.1 c.owner with hu
  set y := outer (Function.update u.records 2#u8 (u.shelves c.shelf)) ev fault a with hy
  let u₁ : Ind.User K St := { u with
    cfg := some (cf, lead.val), records := y.2, shelves := Function.update u.shelves c.shelf (y.2 2#u8) }
  replace U : URel D P k I code N' wu { g.users c.owner with
    key := rekey d.client.at a (u.records 1#u8) fault (g.users c.owner).key } u₁ := by simpa only [c₃] using U
  have := drive_bis (M := M) l k I code (broken := broken) (n := c.owner) (i := 3 * h + c.shelf) st.small.2.1 (st.small.2.2.trans_lt hN) nb 17
    (s := (s.1, { s.2 with starts := (sessions x s.2.starts a).2 })) (u := u₁) (t := { x with now := d.client, todo := some a, drawn := x.drawn || asks a, opened := (sessions x s.2.starts a).1 })
    (r := engine.resume d.client y.1 now) st.same (st.kept.2 ▸ so) (by simpa [na, x₂] using resume_kept d.client y.1 now) rfl rfl rfl rd
  simp only [give, below_bind, below_whole, pure_bind, below_send, bind_map_left, below_pure, bind_assoc, ← hu, client, c₃, tx', x₁,
    rd, nl, not_true, or_self, if_false, xn, co, Impl.Tok.Engine.val_ok, m3, ← hy, dw, Bool.false_eq_true, and_false]
  rw [← bind_pure_comp]
  refine this.bind ?_
  rintro z ⟨nx, us, sh'⟩ ⟨z₁, z₂, z₃, z₄, z₅⟩
  simp only [Function.update_self] at z₁ z₂ z₃ z₄ z₅ ⊢
  have p₀ : ((u.whole.seats true (3 * h + c.shelf)).busy.map (·.pos)) = some (posOf d.client.at) := by
    simp [User.whole, tx', Tab.seat, x₁, xn, posOf]
  let o' : Option At := ((us c.owner).tabs true (3 * h + c.shelf)).bind fun z => z.todo.map fun _ => z.now.at
  have p₁ : (((us c.owner).whole.seats true (3 * h + c.shelf)).busy.map (·.pos)) = o'.map posOf := by
    simp only [User.whole, o']
    rcases (us c.owner).tabs true (3 * h + c.shelf) with _ | z
    · rfl
    simp only [Option.elim_some, Tab.seat, Option.bind_some]; cases z.todo <;> rfl
  rw [p₀, p₁]
  refine Eq.mp (congrArg (fun G => Bis _ _ (pure ((_, Hall.set G h _), _))) (ghost (P := P) g c.owner _ a pr u.whole.key fault o' td).symm) ?_
  have fin {t' c' is nw} (Tb : TRel k I code N' (some (cf, lead, no)) (seats (us c.owner) h) t' c') (e : t'.owner = c.owner)
      (ks : is = (o'.bind (news P d.client.at)).elim w.issued (fun x => Function.update w.issued x.1 x.2) ∧
        nw = (o'.bind (news P d.client.at)).elim w.newest fun x => x.2) :
      Bound D P k I code N' { w with
        users := Function.update w.users c.owner wu, tabs := Function.update w.tabs h (some t'), issued := is, newest := nw }
      (Hall.set { g with
        issued := (o'.bind (news P d.client.at)).elim g.issued fun x => Function.update g.issued x.1 x.2
        newest := (o'.bind (news P d.client.at)).elim g.newest fun x => x.2
        users := Function.update g.users c.owner { g.users c.owner with
          key := rekey d.client.at a u.whole.key fault (g.users c.owner).key } } h c') (us, sh') := by
    refine r.put le rfl (by rw [hg]; rfl) e (fun j q => ?_) (by simp [c₁, c₂]) (fun j q => z₂.tabs j (by omega))
      ⟨rfl, by rw [hg]; rfl, z₃⟩ ⟨rfl, by rw [hg]; rfl, z₄⟩ ?_ (by simp only [Hall.set, Function.update_self]; exact U.alone z₂) (c₁ ▸ Tb)
    · refine ⟨Function.update_of_ne q .., ?_, by simpa [Function.update_of_ne q] using z₁ j q⟩
      rw [hg]; simp [Hall.set, Function.update_of_ne q]
    · rw [hg, ks.1, ks.2, r.keys.1, r.keys.2]; exact ⟨rfl, rfl⟩
  rcases z₅ with ⟨y₁, y₂, y₃⟩ | ⟨b, io, d', rfl, rfl, en, sw⟩
  · have nn : o'.bind (news P d.client.at) = none := Option.bind_eq_none_iff.2 fun p e => news_none fun q e' => by
      obtain ⟨z, a₁, a₂⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨_, a₃, a₄⟩ := Option.map_eq_some_iff.1 a₂
      exact y₃ ⟨z, a₁, by simp [a₃], q, a₄.trans e'⟩
    have id : ∀ dr, let c' := nx.elim { c with stage := .idle } fun x => c.plan x dr now.val
        (nx.bind fun _ => c'.emit now) = none ∧ c'.stage = .idle ∧ c'.owner = c.owner := fun dr => by
      rcases nx with _ | b
      · exact ⟨rfl, rfl, rfl⟩
      · have := y₂ b rfl
        cases b <;> first | exact ⟨rfl, rfl, rfl⟩ | cases this
    obtain ⟨i₁, i₂, i₃⟩ := id (((us c.owner).whole.seats true (3 * h + c.shelf)).busy.any (·.drawn))
    rw [i₁]
    rcases z with _ | ⟨io, d'⟩
    · exact .pure ⟨rfl, fin (lost mk (o.trans i₃.symm) i₂) o (by simp [nn])⟩
    · obtain ⟨⟨m, rfl⟩, y₄⟩ := y₁ _ rfl
      rw [enter_some]
      exact .pure ⟨rfl, fin (lost mk (o.trans i₃.symm) i₂) o (by simp [nn, news_none y₄])⟩
  · obtain ⟨v, v₀, v₁, v₂, v₃, v₄⟩ := en.tab
    have := settled (t := t) (lead := lead) (dr := ((us c.owner).whole.seats true (3 * h + c.shelf)).busy.any (·.drawn)) mk so en st.kept st.small
      (fun j lt ne => by
        have := st.others j lt ne
        rwa [seats_shelf _ _ lt, z₂.tabs _ (by omega), ← seats_shelf u₁ _ lt])
      sd.1 (fun e => .inl (sw ▸ sd.2 e)) (fun _ => sh) (fun e => by
        have : ended b = false := by cases b <;> first | rfl | cases e
        simp [User.whole, Option.mem_def.1 v₀, Tab.seat, v₂, this, v₄]) o
    rw [enter_some]
    refine .pure ⟨this.1, fin this.2 o ?_⟩
    have : o'.bind (news P d.client.at) = news P t.d.client.at d'.client.at := by
      simp only [o', Option.mem_def.1 v₀, Option.bind_some, v₂, v₁, cl]
      split
      · rw [news_none (by rw [en.pair.1 ‹_›]; nofun)]; rfl
      · rfl
    rw [this]; exact ⟨rfl, rfl⟩

end Sylvanite.Tok.Desk
