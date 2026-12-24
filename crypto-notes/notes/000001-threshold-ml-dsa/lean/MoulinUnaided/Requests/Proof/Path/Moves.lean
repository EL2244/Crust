import MoulinUnaided.Requests.Proof.Path.Plan
/-! # Steps of two honest parties beside a corrupt one on real messages, along one path

On the path, each opening is the default one, `G` answers one fixed pair, and the keys with party 2 are the default key. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Played
open MoulinUnaided.Lists (τ' rounds' State wide)
open OneKey.Played
set_option linter.unusedSectionVars false
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Suite MoulinUnaided.Joined MoulinUnaided.Played
open Moulin.Engine (Crs Tossed)
open IdealSigner (Oracle)
open Middle (Table)
open MoulinUnaided.Witness (mem_pure mem_unif)
open _root_.MoulinUnaided.Joined.Path (fixed_map')
attribute [local irreducible] layout handed Engine.crs
variable {T : Tools G₃} (σ : Streams T) {α β : Type}

abbrev Said := List (Act rounds' rounds'.V F)
def bump (k : ℕ → ℕ) (i : ℕ) (x : Command τ' ⊕ In ⊕ Lists.Reply) : ℕ → ℕ := if x.isLeft then update k i (k i + 1) else k
/-- All requests are on one batch. -/
def One (cmd : ℕ → Command τ') : Prop := ∃ s, ∀ n h S msg s' l, cmd n = .sign ⟨h, S, msg, .inr (s', l)⟩ → s' = s
abbrev P₃ (T : Tools G₃) := Bare.opened caps T limits 4
abbrev Goes (p : Prog (Opened T) (Opened.Ans T) α) (a : α) : Prop := Walk (rel σ) p () a ()
variable {σ}
theorem Goes.bind {p : Prog (Opened T) (Opened.Ans T) α} {f : α → Prog (Opened T) (Opened.Ans T) β} {a b} (h : Goes σ p a) (h' : Goes σ (f a) b) :
    Goes σ (p >>= f) b := Walk.bind h h'
theorem on_goes {p : Prog Oracle Oracle.Answer α} {a} (h : On σ.tab p a) : Goes σ ((OneKey.inner p).via fun x => .ask (.inl x) .ret) a :=
  Walk.via (Walk.via ((walk_fixed.2 h).mono fun _ _ _ _ e => Walk.call (Walk.call (h := rel σ) e)))

/-! ## Channel code -/
variable (σ) in
def flow (i j : ℕ) (x : T.suite.Input) : T.suite.Stream := if j = 2 then known x else σ.fl (T.suite.handle i j x, x)
variable (σ) in
def chan (i : ℕ) : Host (Prim.Ans T.suite) Unit
  | .stream j x, _, r, _ => r = flow σ i j x ∧ (j ≠ 2 → σ.ok' (T.suite.handle i j x))
  | .G .., _, r, _ => r = (default, 0)
  | .key .., _, _, _ => False
variable (σ) in
abbrev Cx (i : ℕ) (p : T.suite.Code α) (a : α) : Prop := Walk (chan σ i) p () a ()
def Tame (N : T.suite.Net) : Prop := (∀ x y, N.G x = some y → y = (default, 0)) ∧ N.named = fun _ _ _ => default
theorem lookup_goes {X Y : Type} [Fintype Y] [Nonempty Y] {U : X → Option Y} {y₀ : Y} (h : ∀ x y, U x = some y → y = y₀) (x : X) :
    ∃ U', (∀ x y, U' x = some y → y = y₀) ∧ Goes σ (lookup U x) (y₀, U') := by
  unfold lookup
  split
  · rename_i y e; obtain rfl := h _ _ e; exact ⟨U, h, .ret _ _⟩
  · refine ⟨update U x (some y₀), fun x' y e => ?_, .draw y₀ (mem_unif _) (.ret _ _)⟩
    by_cases c : x' = x
    · subst c; rw [update_self] at e; exact (Option.some.inj e).symm
    · rw [update_of_ne c] at e; exact h _ _ e
abbrev src (T : Tools G₃) : T.suite.Source (Opened T) (Opened.Ans T) := ⟨Unit, (), fun h x _ => .ask (.inr (h, x)) fun y => .ret (y, ())⟩
theorem hash_goes (c) (a j r) {N : T.suite.Net} (h : Tame N) :
    ∃ N', Tame N' ∧ Goes σ (Suite.serve (src T) bad c (.G a j r) (N, ())) ((default, 0), N', ()) := by
  obtain ⟨U, hU, o⟩ := lookup_goes (σ := σ) h.1 (a, j, r)
  exact ⟨{ N with G := U }, ⟨hU, h.2⟩, o.map _⟩
theorem code_on {i : ℕ} (hi : i ≠ 2) {p : T.suite.Code α} {a} (h : Cx σ i p a) (z) {N} (t : Tame N) :
    ∃ N', Tame N' ∧ Goes σ (((P₃ T).code T.suite p).serve ((Wired T).link bad i) (z, N, ())) (a, z, N', ()) := by
  induction p generalizing N with
  | ret b => cases h; exact ⟨N, t, .ret _ _⟩
  | draw d k ih =>
    cases h with | draw b hb h => obtain ⟨N', t', o⟩ := ih b h t; exact ⟨N', t', .draw b hb o⟩
  | ask y k ih =>
    cases h with | ask r _ hy h =>
    obtain ⟨N₁, t₁, o₁⟩ : ∃ N₁, Tame N₁ ∧ Goes σ (Suite.serve (src T) bad (some i) y (N, ())) (r, N₁, ()) := by
      cases y with
      | stream j x =>
        obtain ⟨rfl, ok⟩ := hy
        refine ⟨N, t, ?_⟩
        simp only [Suite.serve, if_neg hi, flow, t.2]
        split_ifs with q
        exacts [.ret _ _, .ask _ () ⟨ok q, rfl⟩ (.ret _ _)]
      | G a j r' => cases hy; exact hash_goes _ _ _ _ t
      | key => exact hy.elim
    obtain ⟨N', t', o⟩ := ih _ h t₁
    exact ⟨N', t', Goes.bind (a := (r, z, N₁, ())) (o₁.map fun r : y.Ans × T.suite.Net × Unit => (r.1, z, r.2)) o⟩

/-! ## The party's own code -/
def own (i : ℕ) (ok : Prop) (e : T.suite.Proof) : (y : (Oracle ⊕ Ask) ⊕ Act rounds' rounds'.V F) → Prep × Said →
    Prog Oracle Oracle.Answer (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds') y × Prep × Said)
  | .inl (.inl z), s => (·, s) <$> call z
  | .inl (.inr (.fetch sid t new)), s => (fun r => (r.1, r.2.1, s.2)) <$> (protocol caps).ideal bad (some i) (.fetch sid t new) (s.1, 0)
  | .inl (.inr (.name ..)), s => pure ((), s)
  | .inr y, s => pure ((Suite.answer ok e y s.2).1, s.1, (Suite.answer ok e y s.2).2)
abbrev Runs (ω : Table) (i : ℕ) (ok : Prop) (e : T.suite.Proof) (p : Lists.Party' α) (b : Prep) (t : Said) (r : α × Prep × Said) : Prop :=
  On ω (p.serve (own i ok e) (b, t)) r
theorem party_on {i ok} {e : T.suite.Proof} {g} (g₁ : ∀ z, g (.inl (.inl z)) = .ask (.inl (.inl (.inl z))) .ret)
    (g₂ : ∀ y, g (.inl (.inr y)) = .ask (.inl (.inr y)) .ret) (g₃ : ∀ y, g (.inr y) = .ask (.inr y) .ret) {p : Lists.Party' α} {b t r}
    (h : Runs σ.tab i ok e p b t r) (o live coins N) :
    Goes σ ((((p.via (pass caps T.engine)).via g).serve ((P₃ T).inStep T.suite (fun x => .ask (.inl x) .ret) ok e) t).serve
      ((Wired T).link bad i) ((o, (b, live), coins), N)) ((r.1, r.2.2), (o, (r.2.1, live), coins), N) := by
  induction p generalizing b t with
  | ret a => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact .ret _ _
  | draw d k ih => obtain ⟨a, ha, h⟩ := On.draw.1 h; exact .draw a ha (ih a h)
  | ask y k ih =>
    rcases y with (y | _ | ⟨sid, u, new⟩) | y <;> simp only [Prog.via, pass, Prog.bind, g₁, g₂, g₃]
    · exact .ask (σ.tab y) () rfl (ih _ h)
    · exact ih _ h
    · obtain ⟨a, ha, h⟩ := On.split (p := own i ok e (.inl (.inr (.fetch sid u new))) (b, t)) h
      rw [own, map_eq_pure_bind] at ha
      obtain ⟨c, hc, ha⟩ := ha.split
      obtain rfl := (PMF.mem_support_pure_iff ..).1 ha
      refine Walk.bind (a := (c.1, (o, (c.2.1, live), coins), N)) ?_ (ih _ h)
      show Goes σ (_ <$> Prog.via _ (_ <$> _)) _
      rw [via_map]
      exact ((on_goes hc).map _).map _
    · exact ih _ h
def narrow (i : ℕ) (ok : Prop) (e : T.suite.Proof) : (y : (Oracle ⊕ Ask) ⊕ Act rounds Val F) → Prep × Said →
    Prog Oracle Oracle.Answer (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds) y × Prep × Said)
  | .inl (.inl z), s => (·, s) <$> call z
  | .inl (.inr (.fetch sid t new)), s => (fun r => (r.1, r.2.1, s.2)) <$> (protocol caps).ideal bad (some i) (.fetch sid t new) (s.1, 0)
  | .inl (.inr (.name ..)), s => pure ((), s)
  | .inr (.send a x), s => pure ((), s.1, s.2 ++ [.send (.inl a.1, a.2) (x, 0)])
  | .inr (.commit a x), s => pure ((), s.1, s.2 ++ [.commit (.inl a.1, a.2) x])
  | .inr (.follow n), s => pure ((), s.1, s.2 ++ [.follow n])
  | .inr (.release a), s => pure ((Suite.answer ok e (.release (.inl a.1, a.2)) s.2).1, s.1, (Suite.answer ok e (.release (.inl a.1, a.2)) s.2).2)
  | .inr (.passes a), s => pure ((Suite.answer ok e (.passes (.inl a.1, a.2)) s.2).1, s.1, (Suite.answer ok e (.passes (.inl a.1, a.2)) s.2).2)
theorem narrow_eq {i ok} {e : T.suite.Proof} : (fun y s => (wide y).serve (own i ok e) s) = narrow i ok e := funext₂ fun y s => by
  rcases y with (_ | _ | ⟨sid, t, new⟩) | _ | _ | _ | _ | _
  case inl.inr.fetch => exact serve_call (own i ok e) (.inl (.inr (.fetch sid t new))) s
  all_goals rfl
/-- The same for a step outside the requests. -/
abbrev Does (ω : Table) (i : ℕ) (ok : Prop) (e : T.suite.Proof) (p : Party α) (b : Prep) (t : Said) (r : α × Prep × Said) : Prop :=
  On ω (p.serve (narrow i ok e) (b, t)) r
theorem does_law {ω i ok} {e : T.suite.Proof} {p : Party α} {b t r} : Does ω i ok e p b t r ↔
    r ∈ (lawWith (fun y s => fixed ω (narrow i ok e y s)) p (b, t)).support := by rw [Does, OneKey.Played.On, Middle.fixed_serve]
theorem Does.aside {ω i ok n} {e : T.suite.Proof} {M : Machine} {w y b o nt M' b' acts}
    (h : Does ω i ok e (M.step i (33 * n) y) b [] (((o, nt), M'), b', acts)) :
    Runs ω i ok e (Lists.aside i n (M, w) y) b [] (((o, nt.filterMap Lists.note), M', w), b', acts) := by
  rw [Runs, Lists.aside, serve_map, serve_via, narrow_eq]; exact h.map _
theorem reply (n k) (hk : 33 * n = k) {ω i ok} {e : T.suite.Proof} {M : Machine} {w y b o nt nt' M' b' acts}
    (h : Does ω i ok e (M.step i k (.inr y)) b [] (((o, nt), M'), b', acts)) (hn : nt.filterMap Lists.note = nt' := by rfl) :
    Runs ω i ok e (Lists.step i n (M, w) (.inr (.inl y))) b [] (((o, nt'), M', w), b', acts) := hn ▸ Does.aside (hk ▸ h)
theorem command (n k) (hk : 33 * n = k) {ω i ok} {e : T.suite.Proof} {M : Machine} {w c c₀ b o M' b' acts}
    (h : Does ω i ok e (M.step i k (.inl c₀)) b [] (((o, []), M'), b', acts)) (hc : Lists.step i n (M, w) (.inl c) = Lists.aside i n (M, w) (.inl c₀)) :
    Runs ω i ok e (Lists.step i n (M, w) (.inl c)) b [] (((o, []), M', w), b', acts) := hc ▸ Does.aside (nt := []) (hk ▸ h)
theorem step_on {i n ok} (hi : i ≠ 2) {e : T.suite.Proof} {x m R b r} (hx : x.isRight → n ∈ R) (o) {live : Lives} (coins N)
    (ho : (asked x).elim True fun y => (∀ a ∈ y.2, live y.1 a)) (h : Runs σ.tab i ok e (Lists.step i n m x) b [] r) :
    Goes σ ((((P₃ T).step i n x () (m, R)).serve ((P₃ T).inStep T.suite (fun x => .ask (.inl x) .ret) ok e) []).serve ((Wired T).link bad i)
      ((o, (b, live), coins), N)) (((r.1.1, r.1.2, insert n R), r.2.2), (o, (r.2.1, live), coins), N) := by
  show Goes σ (Prog.serve _ (Prog.serve _ (Prog.via ?g ((closed caps T limits 4).step i n x () (m, R))) _) _) _
  have go := (party_on (σ := σ) (g := ?g) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h o live coins N).map
    fun u => (((u.1.1.1, u.1.1.2, insert n R), u.1.2), u.2)
  rw [← serve_map ((Wired T).link bad i) _ (fun u : (_ × State) × Said => ((u.1.1, u.1.2, insert n R), u.2)),
    ← serve_map _ _ (fun u : _ × State => (u.1, u.2, insert n R)), ← via_map] at go
  rw [show (closed caps T limits 4).step i n x () (m, R) = _ from if_neg fun h => h.2 (hx h.1)]
  cases e' : asked x with
  | none => exact (congrArg (fun p => Goes σ (Prog.serve _ (Prog.serve _ (Prog.via _ p) _) _) _) (if_pos trivial)).mpr go
  | some y =>
    rw [e'] at ho
    refine Walk.bind (a := ((∃ j ∈ some i, ¬ bad j) ∧ (∀ a ∈ y.2, live y.1 a), (o, (b, live), coins), N)) (.ret _ _) ?_
    exact (congrArg (fun p => Goes σ (Prog.serve _ (Prog.serve _ (Prog.via _ p) _) _) _) (if_pos ⟨⟨i, rfl, hi⟩, ho⟩)).mpr go

/-! ## Moves of the relay -/
variable {c : Cfg T}
theorem Can.then {p : Moves T α} {k : α → Moves T β} {P P'} (h : Can σ p c P) (i : ∀ a c, P a c → Can σ (k a) c P') : Can σ (p >>= k) c P' := by
  obtain ⟨a, c', hr, h⟩ := h
  obtain ⟨a', c'', hr', h⟩ := i _ _ h
  exact ⟨a', c'', by rw [serve_seq]; exact hr.bind hr', h⟩
theorem Can.pure {a : α} {P} (h : P a c) : Can σ (pure a) c P := ⟨a, c, .ret _ _, h⟩
theorem Can.mono {p : Moves T α} {P P' : α → _ → Prop} (h : Can σ p c P) (i : ∀ a c, P a c → P' a c) : Can σ p c P' :=
  let ⟨a, c', hr, h⟩ := h; ⟨a, c', hr, i _ _ h⟩
theorem Gets.then {p : Net T α} {k : α → Net T β} {P P'} (h : Gets σ p c P) (i : ∀ a c, P a c → Gets σ (k a) c P') : Gets σ (p >>= k) c P' :=
  Can.then (p := p.run) h fun _ c ⟨a, e, q⟩ => by subst e; exact i a c q
theorem Gets.pure {a : α} {P} (h : P a c) : Gets σ (pure a) c P := Can.pure ⟨a, rfl, h⟩
theorem Gets.mono {p : Net T α} {P P' : α → _ → Prop} (h : Gets σ p c P) (i : ∀ a c, P a c → P' a c) : Gets σ p c P' :=
  Can.mono h fun _ c ⟨a, e, q⟩ => ⟨a, e, i a c q⟩
theorem Gets.need {x : Option α} {a} {k : α → Net T β} {P} (e : x = some a) (h : Gets σ (k a) c P) : Gets σ (need x >>= k) c P := by
  subst e; exact h
theorem Can.lift {p : Moves T α} {P} (h : Can σ p c P) : Gets σ (OptionT.lift p) c P := h.then fun a _ q => .pure ⟨a, rfl, q⟩
theorem can_oracle (z : Oracle) (c : Cfg T) : Can σ (oracle z) c fun r c' => r = σ.tab z ∧ c' = c :=
  ⟨σ.tab z, c, .ask (σ.tab z) () rfl (.ret _ _), rfl, rfl⟩
theorem can_resource {y r z'} (h : Goes σ ((Wired T).ideal c.log.Corrupt none y c.shared) (r, z')) :
    Can σ (resource y) c fun a c' => a = some r ∧ c' = { c with shared := z' } := by
  refine ⟨_, _, ?_, rfl, rfl⟩
  rw [resource, serve_call]
  show Goes σ (((model T).answer (.ideal none y) c).bind fun r => .ret (r.1, r.2)) _
  rw [Model.answer, if_pos nofun]
  exact Walk.bind (h.map _) (.ret _ _)
abbrev Rest (T : Tools G₃) := (Crs G₃ × EngineWire.Whole T.engine) × Lives × Tossed G₃
structure At (cmd : ℕ → Command τ') (u : Rest T) (c : Cfg T) (k : ℕ → ℕ) (notes) (m : ℕ → State) (l : ℕ → T.suite.Local) (b : Prep) : Prop where
  told : Told cmd c.log k notes
  state : ∀ i, (c.state i).1.1 = m i ∧ (c.state i).2 = l i ∧ ∀ n < k i, n ∈ (c.state i).1.2
  shared : c.shared.1 = (u.1, (b, u.2.1), u.2.2)
  tame : Tame c.shared.2.1
theorem plain_started {w : Log (Wired T)} {i n t} : (plain w).Started i n t ↔ w.Started i n t := by
  simp only [Log.Started, plain, List.mem_map]
  constructor
  · rintro ⟨_, _, ⟨_, _, x | x, o, l⟩ | _, h, e⟩ <;> cases e; exact ⟨_, _, h⟩
  · rintro ⟨o, l, h⟩; exact ⟨_, _, _, h, rfl⟩
variable {cmd u k notes m l b}
theorem can_hash (A : At cmd u c k notes m l b) (a j r) :
    Gets σ (.mk (resource (.inr (.G a j r)))) c fun y c' => y = (default, 0) ∧ At cmd u c' k notes m l b := by
  obtain ⟨N, t, o⟩ := hash_goes (σ := σ) none a j r A.tame
  refine (can_resource (r := (default, 0)) (z' := (c.shared.1, N, ())) ?_).mono fun _ _ ⟨e, e'⟩ => ⟨_, e, rfl, e' ▸ ⟨A.told, A.state, A.shared, t⟩⟩
  rw [A.told.corrupt]; exact o.map fun r => (r.1, c.shared.1, r.2)
theorem can_go {i n x} (hi : i ≠ 2) {e : T.suite.Proof} {ok l₁ o nt m' b' acts ms l₂} (A : At cmd u c k notes m l b) (one : One cmd)
    (hx : x = .inl (cmd n) ∧ n = k i ∧ e = .none ∨ x.isRight ∧ n < k i) (ho : (asked x).elim True fun y => ∀ a ∈ y.2, u.2.1 y.1 a)
    (h₁ : Cx σ i (hear i (l i) e) (ok, l₁)) (h₂ : Runs σ.tab i ok e (Lists.step i n (m i) x) b [] (((o, nt), m'), b', acts))
    (h₃ : Cx σ i (emitAll (emit i n e) acts l₁) (ms, l₂)) : Gets σ (go i n x e) c fun r c' => r = (o, ms) ∧
      c'.log = c.log.add (.step i n (x.map id (·, e)) (o, ms) nt) ∧
      At cmd u c' (bump k i x) (nt.map (i, n, ·) ++ notes) (update m i m') (update l i l₂) b' := by
  obtain ⟨w, st, z, N, ⟨⟩⟩ := c
  obtain ⟨W, S, rfl, t⟩ := A
  have ok' : ¬ w.Corrupt i ∧ (model T).allows w i n (x.map id (·, e)) ∧ ((x.map id (·, e)).isLeft → ∀ t, ¬ w.Started i n t) := by
    refine ⟨W.corrupt ▸ hi, ?_, fun q t s => ?_⟩
    · obtain ⟨s, hs⟩ := one
      refine (Set.encard_le_encard (t := (s, ·) '' (Set.univ : Set Slot)) fun y hy => ⟨y.2, trivial, Prod.ext (Eq.symm ?_) rfl⟩).trans
        ((Set.encard_image_le ..).trans (by simp [caps]))
      obtain ⟨h', S, msg, l', -, hy | ⟨j, n', q⟩⟩ := hy
      · rcases hx with ⟨rfl, -⟩ | ⟨q, -⟩
        exacts [hs _ _ _ _ _ _ (Sum.inl.inj hy), by cases x <;> cases q; cases hy]
      · exact hs _ _ _ _ _ _ ((W.started ..).1 (plain_started.1 q)).2.symm
    · rcases hx with ⟨-, q', -⟩ | ⟨q', -⟩
      · have := ((W.started ..).1 s).1; omega
      · cases x
        exacts [(nomatch q'), nomatch q]
  have e₁ : (x.map id (·, e)).elim (fun _ => .none) (·.2) = e := by
    rcases hx with ⟨rfl, -, q⟩ | ⟨q, -⟩
    exacts [q.symm, by cases x <;> cases q; rfl]
  have e₂ : (x.map id (·, e)).map id (·.1) = x := by cases x <;> rfl
  have es : st i = ((m i, (st i).1.2), l i) := Prod.ext (Prod.ext (S i).1 rfl) (S i).2.1
  obtain ⟨N₁, t₁, o₁⟩ := code_on hi h₁ (u.1, (b, u.2.1), u.2.2) t
  obtain ⟨N₂, t₂, o₂⟩ := code_on hi h₃ (u.1, (b', u.2.1), u.2.2) t₁
  have run : Goes σ (((Wired T).step i n (x.map id (·, e)) () (st i)).serve ((Wired T).link bad i) ((u.1, (b, u.2.1), u.2.2), N, ()))
      ((((o, ms), nt), (m', insert n (st i).1.2), l₂), (u.1, (b', u.2.1), u.2.2), N₂, ()) := by
    rw [es]
    simp only [e₁, e₂]
    erw [serve_seq]
    refine Walk.bind o₁ ?_
    erw [serve_seq]
    refine Goes.bind (a := (((((o, nt), m', insert n (st i).1.2), acts), (u.1, (b', u.2.1), u.2.2), N₁, ()))) ?_ ?_
    · show Goes σ (Prog.serve _ (Prog.serve _ ((P₃ T).step i n x () (m i, (st i).1.2)) _) _) _
      refine step_on (r := (((o, nt), m'), b', acts)) hi (fun q => ?_) u.1 u.2.2 (N₁, ()) ho h₂
      rcases hx with ⟨rfl, -⟩ | ⟨-, q'⟩
      exacts [(nomatch q), (S i).2.2 _ q']
    erw [serve_seq]
    exact Walk.bind o₂ (.ret _ _)
  refine ⟨some (o, ms), ⟨w.add (.step i n (x.map id (·, e)) (o, ms) nt), update st i ((m', insert n (st i).1.2), l₂), (u.1, (b', u.2.1), u.2.2), N₂, ()⟩,
    ?_, _, rfl, rfl, rfl, ⟨?_, fun j n' t => ?_, fun j n' y => ?_⟩, fun j => ?_, rfl, t₂⟩
  · rw [go, OptionT.run_mk, serve_map, serve_call]
    refine Walk.map (a := (some ((o, ms), nt), _)) _ ?_
    show Goes σ (((model T).answer (.step i n (x.map id (·, e))) _).bind fun r => .ret (r.1, r.2)) _
    rw [Model.answer, if_pos ok']
    refine Goes.bind (a := (some ((o, ms), nt), _)) (Goes.bind (a := ()) (.draw () (mem_pure _) (.ret _ _)) ?_) (.ret _ _)
    dsimp only
    rw [W.corrupt]
    exact Walk.bind run (by convert Walk.pure _ _)
  · exact (funext fun j => propext ⟨fun h => (List.mem_cons.1 h).resolve_left fun e => (by cases e), List.mem_cons_of_mem _⟩).trans W.corrupt
  · have := W.started j n' t
    simp only [Log.Started, Log.add, List.mem_cons, exists_or, Event.step.injEq] at this ⊢
    rw [this]
    rcases hx with ⟨rfl, rfl, -⟩ | ⟨q, q'⟩
    · simp only [show bump k i (.inl (cmd (k i))) = update k i (k i + 1) from if_pos rfl, Sum.map_inl, id, Sum.inl.injEq]
      by_cases e : j = i
      · subst e; rw [update_self]
        constructor
        · rintro (⟨_, _, -, rfl, e, -⟩ | ⟨h, rfl⟩); exacts [⟨by omega, e⟩, ⟨by omega, rfl⟩]
        · rintro ⟨h, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl; exacts [.inr ⟨h, rfl⟩, .inl ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩]
      · simp [e]
    · cases x <;> cases q
      simp [bump]
  · have := W.noted j n' y
    simp only [Log.Noted, Log.add, List.mem_cons, or_and_right, exists_or, Event.step.injEq, List.mem_append, List.mem_map,
      Prod.mk.injEq] at this ⊢
    rw [this]
    constructor
    · rintro (⟨_, _, _, ⟨rfl, rfl, -, -, e⟩, h'⟩ | h'); exacts [.inl ⟨y, e ▸ h', rfl, rfl, rfl⟩, .inr h']
    · rintro (⟨y', h', rfl, rfl, e⟩ | h'); exacts [.inl ⟨_, _, _, ⟨rfl, rfl, rfl, rfl, rfl⟩, e ▸ h'⟩, .inr h']
  · by_cases q : j = i
    · subst q
      refine ⟨by simp, by simp, fun n' hn => ?_⟩
      simp only [update_self, Set.mem_insert_iff]
      by_cases en : n' = n
      · exact .inl en
      refine .inr ((S j).2.2 _ ?_)
      rcases hx with ⟨rfl, rfl, -⟩ | ⟨q, -⟩
      · rw [show bump k j (.inl (cmd (k j))) = update k j (k j + 1) from if_pos rfl, update_self] at hn; omega
      · cases x <;> cases q; exact hn
    · have : bump k i x j = k j := by unfold bump; split_ifs; exacts [update_of_ne q .., rfl]
      simp only [update_of_ne q, this]; exact S j
end MoulinUnaided.Requests.Played
