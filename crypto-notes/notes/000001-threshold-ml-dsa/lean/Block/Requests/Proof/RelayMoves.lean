import Block.Requests.Proof.RelayParty
/-! # The relay's moves in the game with lists, at a fixed table -/
noncomputable section
namespace Block.Requests.Relay
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle
open Controls (Mixes bad Good good0 named0 Acts RunOn hostOn edit Owns rankOf Shown ideal_eq)
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]

variable (g : Table) {α β Ω Ω' : Type}
abbrev Cfg := Config (lists caps)
def law (p : Net α) (c : Cfg) : PMF (Option α × Cfg) := fixed g (p.run.serve (model' caps).answer c)
def Must (p : Net α) (c : Cfg) (P : Option α → Cfg → Prop) : Prop := ∀ r ∈ (law g p c).support, P r.1 r.2
def Mix (μ : PMF Ω) (p : Net α) (c : Cfg) (P : Ω → Option α → Cfg → Prop) : Prop :=
  Mixes (law g p c) μ fun ω r => P ω r.1 r.2
/-- The relay gets `a`, and the game ends in a state that meets `Q`. -/
def Yields (p : Net α) (c : Cfg) (a : Option α) (Q : Cfg → Prop) : Prop := Must g p c fun o c' => o = a ∧ Q c'
variable {g} {c : Cfg} {p : Net α} {f : α → Net β} {μ : PMF Ω}
theorem law_bind : law g (p >>= f) c = (law g p c).bind fun r => r.1.elim (.pure (none, r.2)) fun a => law g (f a) r.2 := by
  refine (congrArg (fixed g) (serve_seq ..)).trans ((fixed_bind' ..).trans (congrArg _ (funext fun r => ?_)))
  rcases r with ⟨_ | _, _⟩ <;> rfl
theorem Must.pure {a : α} {P} (h : P (some a) c) : Must g (pure a : Net α) c P := fun _ m => by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
theorem Must.mono {P P' : Option α → Cfg → Prop} (h : Must g p c P) (i : ∀ a c, P a c → P' a c) : Must g p c P' :=
  fun r m => i _ _ (h r m)
theorem Yields.mono {a Q Q'} (h : Yields g p c a Q) (i : ∀ c, Q c → Q' c) : Yields g p c a Q' :=
  Must.mono h fun _ _ x => ⟨x.1, i _ x.2⟩
theorem Yields.bind {a Q P} (h : Yields g p c (some a) Q) (i : ∀ c', Q c' → Must g (f a) c' P) : Must g (p >>= f) c P := fun r m => by
  rw [law_bind] at m
  obtain ⟨⟨_, c'⟩, m', m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨rfl, x⟩ := h _ m'
  exact i c' x r m
theorem Yields.stop {Q P} (h : Yields g p c none Q) (i : ∀ c', Q c' → P none c') : Must g (p >>= f) c P := fun r m => by
  rw [law_bind] at m
  obtain ⟨⟨_, c'⟩, m', m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨rfl, x⟩ := h _ m'
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  exact i c' x
theorem Yields.mix {a Q P} (h : Yields g p c (some a) Q) (i : ∀ c', Q c' → Mix g μ (f a) c' P) : Mix g μ (p >>= f) c P := by
  rw [Mix, law_bind]
  refine .later fun ⟨_, c'⟩ m => ?_
  obtain ⟨rfl, x⟩ := h _ m
  exact i c' x
theorem Must.mix {P : Ω → Option α → Cfg → Prop} (h : Must g p c fun o c' => ∀ ω ∈ μ.support, P ω o c') : Mix g μ p c P := .const h
theorem Mix.mono {P P' : Ω → Option α → Cfg → Prop} (h : Mix g μ p c P) (i : ∀ ω ∈ μ.support, ∀ a c, P ω a c → P' ω a c) :
    Mix g μ p c P' := Mixes.mono h fun ω m _ => i ω m _ _
theorem Mix.must {P} (h : Mix g μ p c fun ω o c' => o.elim (P ω none c') fun a => Must g (f a) c' (P ω)) : Mix g μ (p >>= f) c P := by
  rw [Mix, law_bind]
  refine .then (Mixes.mono h fun ω _ ⟨o, c'⟩ x r m => ?_)
  cases o
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact x
  · exact x r m
theorem Mix.bind {ν : Ω → PMF Ω'} {P} (h : Mix g μ p c fun ω o c' => ∃ a, o = some a ∧ Mix g (ν ω) (f a) c' fun ω' => P (ω, ω')) :
    Mix g (μ.bind fun ω => (ν ω).map (ω, ·)) (p >>= f) c P := by
  rw [Mix, law_bind]
  refine Mixes.bind (Mixes.mono h fun ω _ ⟨o, c'⟩ ⟨a, x, y⟩ => ?_)
  obtain rfl : o = some a := x
  exact y

/-! ## The board -/
variable {B B₀ : Board rounds'} {j n : ℕ}
def rank' : Place ⊕ Round → ℕ | .inl p => rankOf p | .inr r => 41 + r.order.view.length
def Quiet : Place ⊕ Round → Prop | .inl p => p.attempt = none | .inr _ => False
def Fresh (B : Board rounds') (k : ℕ) : Prop := ∀ a : rounds'.At, k ≤ rank' a.1 →
  B.sent a 0 = none ∧ B.vowed a 0 = none ∧ B.counted a 0 = none ∧ (Quiet a.1 → ¬ B.used 0 (rounds'.ctx a.1))
theorem Fresh.mono {j j'} (F : Fresh B j) (h : j ≤ j') : Fresh B j' := fun a e => F a (h.trans e)
def Mine (a : rounds'.At) : Prop := a.2 = {0, 1} ∧ rounds'.watchers a.1 ⊆ {0, 1}
theorem Mine.member {a} (h : Mine a) : rounds'.Member 0 a := by
  refine ⟨h.1 ▸ mem_insert_self .., (card_le_card (t := {0, 1}) fun x hx => ?_).trans (show _ ≤ 256 by decide)⟩
  rw [@mem_union _ (_)] at hx; exact hx.elim (fun e => h.1 ▸ e) (h.2 ·)
theorem put_ne {A M : Type} {f : A → ℕ → Option M} {a b : A} {i x k} (h : b ≠ a) : put f a i x b k = f b k := by simp [put, h]
theorem put_self {A M : Type} {f : A → ℕ → Option M} {a : A} {i x} : put f a i x a i = some x := by simp [put]
theorem sent_sum {a} (h : Mine a) (F : Fresh B j) (r : rank' a.1 = j) (x) :
    ((B.act bad 0 (.send a x)).2.look bad (.sum a)).1 = some x ∧ Fresh (B.act bad 0 (.send a x)).2 (j + 1) := by
  have e : (B.act bad 0 (.send a x)).2.sent = put B.sent a 0 x := if_pos ⟨h.member, (F _ r.ge).1⟩
  refine ⟨?_, fun b hb => ⟨?_, (F b (by omega)).2⟩⟩
  · simp only [Board.look, Channels.total, e, h.1, show honest bad {0, 1} = {0} from good0.honest, mem_singleton, forall_eq, put_self,
      Option.isSome_some, if_true, sum_singleton, Option.getD_some]
  · have : b ≠ a := fun e => by rw [e] at hb; omega
    rw [e, put_ne this]; exact (F b (by omega)).1
def up (p : Place) : rounds'.At := (Sum.inl p, p.task.S)
def vowed (B : Board rounds') (a : rounds'.At) : Board rounds' :=
  ((((B.act bad 0 (.commit a 0)).2.look bad .heads).2.look bad (.offer 0 (some (a, 0)) (some a))).2.act bad 0 (.release a)).2
theorem vowed_facts {p : Place} (h : Mine (up p)) (F : Fresh B j) (r : rankOf p = j) (q : p.attempt = none) :
    ((((B.act bad 0 (.commit (up p) 0)).2.look bad .heads).2.look bad (.offer 0 (some (up p, 0)) (some (up p)))).2.act bad 0
      (.release (up p))).1 ∧ ((vowed B (up p)).act bad 0 (.passes (up p))).1 ∧ Fresh ((vowed B (up p)).act bad 0 (.passes (up p))).2 (j + 1) := by
  obtain ⟨-, f₂, f₃, f₄⟩ := F (up p) r.ge
  have ok : rounds'.Member 0 (up p) ∧ ¬ B.used 0 (rounds'.ctx (up p).1) := ⟨h.member, f₄ q⟩
  simp only [vowed, Board.act, Board.look, if_pos ok, update_self, put_self, f₃, and_self, if_true, Option.isSome_some, Board.Passes,
    Board.check, Channels.total, h.1, show honest bad {0, 1} = {0} from good0.honest, mem_singleton, forall_eq, sum_singleton, Option.getD_some,
    Option.mem_def, Option.some.injEq, exists_eq_left', add_zero, true_and]
  intro a ha
  obtain ⟨g₁, g₂, g₃, g₄⟩ := F a (by omega)
  have ne : a ≠ up p := fun e => by rw [e] at ha; exact absurd (show j + 1 ≤ rankOf p from ha) (by omega)
  refine ⟨g₁, (put_ne ne).trans g₂, (put_ne ne).trans g₃, fun e u => ?_⟩
  rcases u with u | ⟨-, -, u⟩
  · exact g₄ e u
  · obtain ⟨a | a, _⟩ := a
    · have h₁ : a.sid = p.sid := congrArg Prod.fst u
      have h₂ : a.view.length = p.view.length := congrArg Prod.snd u
      simp only [rank', rankOf, show a.attempt = none from e, q] at ha r; omega
    · exact e
/-- An act outside the requests, on the larger board. -/
def wideActs : Acts (Board rounds')
  | .send a x, B => B.act bad 0 (widen (·, 0) (.send a x))
  | .commit a x, B => B.act bad 0 (widen (·, 0) (.commit a x))
  | .release a, B => B.act bad 0 (widen (V := Val) (·, 0) (.release a))
  | .passes a, B => B.act bad 0 (widen (V := Val) (·, 0) (.passes a))
  | .follow n, B => B.act bad 0 (.follow n)

/-! ## Steps -/
structure At (c : Cfg) (cmds : List (ℕ × Command τ')) (notes : List (ℕ × Note τ')) (s : State) (z : (Prep × Pair) × Board rounds') : Prop where
  corrupt : c.log.Corrupt = bad
  started : ∀ i n t, c.log.Started i n t ↔ i = 0 ∧ (n, t) ∈ cmds
  noted : ∀ i n y, c.log.Noted i n y ↔ i = 0 ∧ (n, y) ∈ notes
  one : ∀ n h S msg sid l, (n, .sign ⟨h, S, msg, .inr (sid, l)⟩) ∈ cmds → sid = 2
  state : c.state 0 = s
  shared : c.shared = z
variable {cmds notes} {s s' : State} {z z' : Prep × Pair} {x : Command τ' ⊕ In ⊕ Reply} {B' : Board rounds'}
def May (cmds : List (ℕ × Command τ')) (n : ℕ) : Command τ' ⊕ In ⊕ Reply → Prop
  | .inl t => (∀ t', (n, t') ∉ cmds) ∧ ∀ h S msg sid l, t = .sign ⟨h, S, msg, .inr (sid, l)⟩ → sid = 2
  | .inr _ => True
theorem May.inr {y} : May cmds n (.inr y) := trivial
theorem May.inl {t} (h : ∀ t', (n, t') ∉ cmds) (h' : ∀ h S msg sid l, t = .sign ⟨h, S, msg, .inr (sid, l)⟩ → sid = 2) : May cmds n (.inl t) := ⟨h, h'⟩
def begun (cmds : List (ℕ × Command τ')) (n : ℕ) : Command τ' ⊕ In ⊕ Reply → List (ℕ × Command τ') | .inl t => (n, t) :: cmds | .inr _ => cmds
variable (g) in
/-- The step of party 0 in the game. -/
def played (p : Result') (z : (Prep × Pair) × Board rounds') := fixed g ((p.via (protocol' caps).route).serve ((lists caps).link bad 0) z)
def next (c : Cfg) (n : ℕ) (x : Command τ' ⊕ In ⊕ Reply) (r : ((Shown × List (Note τ')) × State) × (Prep × Pair) × Board rounds') : Cfg :=
  ⟨c.log.add (.step 0 n x r.1.1.1 r.1.1.2), update c.state 0 r.1.2, r.2⟩
theorem answer_step' {O : Type} {R : O → Type} {S : Scheme τ' O R} (M : Model S) (g : (z : O) → R z) (c : Config S) (i n x coin)
    (hc : S.coins = .pure coin) (h : ¬ c.log.Corrupt i ∧ M.allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t)) :
    fixed g (M.answer (.step i n x) c) = (fixed g ((S.step i n x coin (c.state i)).serve (S.link c.log.Corrupt i) c.shared)).map
      fun r => (some r.1.1, ⟨c.log.add (.step i n x r.1.1.1 r.1.1.2), update c.state i r.1.2, r.2⟩) := by
  refine (congrArg (fixed g) (if_pos h)).trans ?_
  show S.coins.bind _ = _
  rw [hc, PMF.pure_bind]
  exact (fixed_bind' g ((S.step i n x coin (c.state i)).serve (S.link c.log.Corrupt i) c.shared) _).trans
    (congrArg (PMF.bind _) (funext fun ⟨⟨_, _⟩, _⟩ => by show PMF.pure _ = PMF.pure _; congr!))
theorem law_go {z} (A : At c cmds notes s z) (h : May cmds n x) : law g (go n x) c =
    (played g (step 0 n s x) z).map fun r => (some ((r.1.1.1.map (·.2.2)).getD 0), next c n x r) := by
  have ok : ¬ c.log.Corrupt 0 ∧ (model' caps).allows c.log 0 n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started 0 n t) := by
    refine ⟨A.corrupt ▸ good0.hon, ?_, fun l t s => ?_⟩
    · refine (Set.encard_le_encard (t := (fun a : Slot => (2, a)) '' Set.univ) fun y hy => ⟨y.2, trivial, Prod.ext ?_ rfl⟩).trans
        ((Set.encard_image_le ..).trans (by simp [Set.encard_univ, caps]))
      obtain ⟨h', S, msg, l, _, hy⟩ := hy
      rcases hy with rfl | ⟨i, n', s⟩
      exacts [(h.2 _ _ _ _ _ rfl).symm, (A.one _ _ _ _ _ _ ((A.started ..).1 s).2).symm]
    · cases x; exacts [h.1 _ ((A.started ..).1 s).2, nomatch l]
  have l : law g (move (.step 0 n x)) c = (played g (step 0 n s x) z).map fun r => (some (some r.1.1), next c n x r) := by
    have : law g (move (.step 0 n x)) c = (fixed g ((model' caps).answer (.step 0 n x) c)).map fun r => (some r.1, r.2) := fixed_bind' ..
    rw [this, answer_step' _ g c 0 n x () rfl ok, A.corrupt, A.state, A.shared, PMF.map_comp]; rfl
  rw [go, law_bind, l, PMF.bind_map]; rfl
theorem At.next {z} (A : At c cmds notes s z) (h : May cmds n x) (r) :
    At (next c n x r) (begun cmds n x) (r.1.1.2.map (n, ·) ++ notes) r.1.2 r.2 := by
  refine ⟨?_, fun i n' t => ?_, fun i n' y => ?_, ?_, by simp only [Relay.next, update_self], rfl⟩
  · exact (funext fun j => propext ⟨fun h => (List.mem_cons.1 h).resolve_left fun e => (by cases e), List.mem_cons_of_mem _⟩).trans A.corrupt
  · have := A.started i n' t
    simp only [Log.Started, Log.add, Relay.next, List.mem_cons, exists_or, Event.step.injEq] at this ⊢
    rw [this]
    cases x
    · simp only [begun, List.mem_cons, Prod.mk.injEq, Sum.inl.injEq]
      constructor
      · rintro (⟨_, _, rfl, rfl, rfl, -⟩ | ⟨rfl, h⟩); exacts [⟨rfl, .inl ⟨rfl, rfl⟩⟩, ⟨rfl, .inr h⟩]
      · rintro ⟨rfl, ⟨rfl, rfl⟩ | h⟩; exacts [.inl ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩, .inr ⟨rfl, h⟩]
    · simp [begun]
  · have := A.noted i n' y
    simp only [Log.Noted, Log.add, Relay.next, List.mem_cons, or_and_right, exists_or, Event.step.injEq, List.mem_append, List.mem_map,
      Prod.mk.injEq] at this ⊢
    rw [this]
    constructor
    · rintro (⟨_, _, _, ⟨rfl, rfl, -, -, e⟩, h'⟩ | ⟨rfl, h'⟩); exacts [⟨rfl, .inl ⟨y, e ▸ h', rfl, rfl⟩⟩, ⟨rfl, .inr h'⟩]
    · rintro ⟨rfl, ⟨y', h', rfl, e⟩ | h'⟩; exacts [.inl ⟨_, _, _, ⟨rfl, rfl, rfl, rfl, rfl⟩, e ▸ h'⟩, .inr ⟨rfl, h'⟩]
  · intro n' h' S msg sid a i
    cases x
    · rcases List.mem_cons.1 i with i | i
      · exact h.2 _ _ _ _ _ (Prod.mk.inj i).2.symm
      · exact A.one _ _ _ _ _ _ i
    · exact A.one _ _ _ _ _ _ i
theorem wide_played {γ : Type} (p : Party γ) (z B) : fixed g (((p.via wide).via (protocol' caps).route).serve ((lists caps).link bad 0) (z, B)) =
    RunOn (edit true true) g 0 wideActs p z B := by
  rw [via_via]
  refine (congrArg (fixed g) (serve_via ..)).trans ((fixed_serve ..).trans ?_)
  congr 1; funext c s
  have no : ¬ bad 0 := good0.hon
  rcases c with (y | y) | y
  · rfl
  · refine (fixed_bind' ..).trans ((PMF.bind_pure _).trans ((fixed_map ..).trans ?_))
    rw [hostOn, ← ideal_eq]; rfl
  · cases y <;> exact congrArg PMF.pure (if_neg no)
theorem played_aside (y : Command τ ⊕ In) : played g (aside 0 n s y) (z, B) = (RunOn (edit true true) g 0 wideActs (s.1.step 0 (run n none) y) z B).map
    fun r => (((r.1.1.1, r.1.1.2.filterMap note), r.1.2, s.2), r.2) := by
  rw [played, aside, via_map, serve_map, fixed_map, wide_played]
theorem yields_go {o l} (A : At c cmds notes s (z, B)) (h : May cmds n x) (r : played g (step 0 n s x) (z, B) = .pure (((o, l), s'), z', B')) :
    Yields g (go n x) c (some ((o.map (·.2.2)).getD 0)) fun c' => At c' (begun cmds n x) (l.map (n, ·) ++ notes) s' (z', B') := fun _ i => by
  rw [law_go A h, r, PMF.pure_map] at i
  obtain rfl := (PMF.mem_support_pure_iff ..).1 i
  exact ⟨rfl, A.next h _⟩
theorem law_ideal (y) : law g (move (.ideal none y)) c =
    (fixed g ((lists caps).ideal c.log.Corrupt none y c.shared)).map fun r => (some (some r.1), { c with shared := r.2 }) := by
  have : law g (move (.ideal none y)) c = (fixed g ((model' caps).answer (.ideal none y) c)).map fun r => (some r.1, r.2) := fixed_bind' ..
  rw [this]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true, fixed_map, PMF.map_comp]; rfl
theorem At.shared' {z} (A : At c cmds notes s z) (y) : At ({ c with shared := y } : Cfg) cmds notes s y :=
  ⟨A.corrupt, A.started, A.noted, A.one, A.state, rfl⟩
theorem yields_look (A : At c cmds notes s (z, B)) (y) : Yields g (move (.ideal none (.inr (.inr y)))) c (some (some (B.look bad y).1))
    fun c' => At c' cmds notes s (z, (B.look bad y).2) := fun _ i => by
  rw [law_ideal, A.corrupt, A.shared] at i
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ((PMF.pure_map ..) ▸ i)
  exact ⟨rfl, A.shared' _⟩
theorem yields_name {b t'} (A : At c cmds notes s ((b, t'), B)) (sid t) :
    Yields g (name sid t) c (some ()) fun c' => At c' cmds notes s ((b.name Controls.caps bad sid t named0, t'), B) := by
  refine Yields.bind (a := some ()) (Q := fun c' => At c' cmds notes s ((b.name Controls.caps bad sid t named0, t'), B)) (fun _ i => ?_)
    fun _ A => .pure ⟨rfl, A⟩
  rw [law_ideal, A.corrupt, A.shared] at i
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ((PMF.pure_map ..) ▸ i)
  exact ⟨rfl, A.shared' _⟩
theorem law_coin {b t'} (A : At c cmds notes s ((b, t'), B)) (h : b.Tosses caps 2) : law g (move (.ideal none (.inl (.coin 2)))) c =
    (unif kit.Pub).map fun κ => (some (some (some κ)), { c with shared := ((b.toss 2 κ, t'), B) }) := by
  rw [law_ideal, A.shared]
  have : fixed g ((lists caps).ideal c.log.Corrupt none (.inl (.coin 2)) ((b, t'), B)) = (unif kit.Pub).map fun κ => (some κ, (b.toss 2 κ, t'), B) := by
    refine (fixed_map ..).trans ?_
    simp only [Prep.answer, if_pos h, fixed_map, PMF.map_comp]; exact congrArg (PMF.map _) (PMF.bind_pure _)
  rw [this, PMF.map_comp]; rfl
theorem yields_mk (o : Option α) : Yields g (OptionT.mk (pure o) : Net α) c o (· = c) := fun _ i => by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 i; exact ⟨rfl, rfl⟩
theorem yields_last {y} (A : At c cmds notes s (z, B)) (h : B.heads.getLast? = some y) :
    Yields g last c (some y) fun c' => At c' cmds notes s (z, (B.look bad .heads).2) :=
  (yields_look A _).bind fun _ A => Must.mono (yields_mk _) fun _ _ e => ⟨e.1.trans h, e.2 ▸ A⟩
theorem yields_read {a v} (A : At c cmds notes s (z, (B₀.act bad 0 (.send a v)).2)) (ha : Mine a) (F : Fresh B₀ j) (r : rank' a.1 = j) :
    Yields g read c (some v) fun c' => ∃ B', Fresh B' (j + 1) ∧ At c' cmds notes s (z, B') :=
  (yields_last (y := .send a ()) A (by simp [Board.act])).bind fun _ A => (yields_look A _).bind fun _ A =>
    Must.mono (yields_mk _) fun _ _ e => ⟨e.1.trans (sent_sum ha F r v).1, _, by exact (sent_sum ha F r v).2, e.2 ▸ A⟩
theorem yields_round {o l a v} (A : At c cmds notes s (z, B)) (h : May cmds n x) (ha : Mine a) (F : Fresh B₀ j) (rk : rank' a.1 = j)
    (r : played g (step 0 n s x) (z, B) = .pure (((o, l), s'), z', (B₀.act bad 0 (.send a v)).2)) :
    Yields g (round n x) c (some ((o.map (·.2.2)).getD 0, v)) fun c' => ∃ B', Fresh B' (j + 1) ∧ At c' (begun cmds n x) (l.map (n, ·) ++ notes) s' (z', B') :=
  (yields_go A h r).bind fun _ A => (yields_read A ha F rk).bind fun _ h => .pure ⟨rfl, h⟩
theorem mix_round {a} {m' : Ω → Machine} {Q : Ω → Prep × Pair → Prop} {v : Ω → Val} {y} (A : At c cmds notes s (z, B)) (h : May cmds n x)
    (ha : Mine (up a)) (F : Fresh B j) (rk : rankOf a = j) (e : step 0 n s x = aside 0 n s y)
    (r : Mixes (RunOn (edit true true) g 0 wideActs (s.1.step 0 (run n none) y) z B) μ fun ω r =>
      ∃ z', Q ω z' ∧ r = (((none, []), m' ω), z', (wideActs (.send a.at (v ω)) B).2)) :
    Mix g μ (round n x) c fun ω o c' => o = some (0, v ω, 0) ∧ ∃ B' z', Fresh B' (j + 1) ∧ Q ω z' ∧ At c' (begun cmds n x) notes (m' ω, s.2) (z', B') := by
  refine Mix.must ?_
  rw [Mix, law_go A h, e, played_aside, PMF.map_comp]
  refine Controls.Mixes.then (r.mono fun ω _ _ ⟨z', q, i⟩ _ i' => ?_)
  obtain rfl := (PMF.mem_support_pure_iff ..).1 i'
  subst i
  simp only [comp_apply, Option.elim_some]
  exact (yields_read (v := (v ω, 0)) (A.next h (((none, []), m' ω, s.2), z', _)) ha F rk).bind fun _ ⟨B', F, A⟩ => .pure ⟨rfl, B', z', F, q, A⟩
theorem aside_pure {y o l m'} (r : RunOn (edit true true) g 0 wideActs (s.1.step 0 (run n none) y) z B = .pure (((o, l), m'), z', B')) :
    played g (aside 0 n s y) (z, B) = .pure (((o, l.filterMap note), m', s.2), z', B') := by rw [played_aside, r, PMF.pure_map]
theorem yields_vow {m m' m'' : Machine} {w y} {p : Place} (A : At c cmds notes (m, w) (z, B)) (hp : Mine (up p)) (F : Fresh B j)
    (r : rankOf p = j) (q : p.attempt = none) (h : RunOn (edit true true) g 0 wideActs (m.step 0 (run n none) (.inr y)) z B =
      RunOn (edit true true) g 0 wideActs m'.quiet z (wideActs (.commit p.at 0) B).2)
    (h' : m'.step 0 (run n none) (.inr .committed) = m'.given (act (.release p.at)) m''.quiet) :
    Yields g (vow n y) c (some ()) fun c' => ∃ B', (wideActs (.passes p.at) B').1 ∧ Fresh (wideActs (.passes p.at) B').2 (j + 1) ∧
      At c' cmds notes (m'', w) (z, B') := by
  obtain ⟨f₁, f₂, f₃⟩ := vowed_facts hp F r q
  refine (yields_go (x := .inr (.inl y)) A .inr (aside_pure h)).bind fun _ A =>
    (yields_last (y := .commit (up p) ()) A (by simp [wideActs, widen, Board.act, Place.at, up])).bind fun _ A =>
    (yields_look A _).bind fun _ A => (yields_go (x := .inr (.inl .committed)) A .inr (aside_pure (o := none) (l := []) (m' := m'')
      (B' := vowed B (up p)) ?_)).bind fun _ A => .pure ⟨rfl, _, f₂, f₃, A⟩
  rw [h']; exact Controls.run_release f₁
theorem yields_plain {p : Prog Oracle Oracle.Answer (Option α)} (h : NoDraw p) :
    Yields g (OptionT.mk (p.via fun z => call (Move.oracle (S := lists caps) z)) : Net α) c (Hop.eval g p) (· = c) := by
  have : law g (OptionT.mk (p.via fun z => call (Move.oracle (S := lists caps) z)) : Net α) c = .pure (Hop.eval g p, c) := by
    induction p with
    | ret => rfl
    | draw => exact h.elim
    | ask z k ih => exact ih _ (h _)
  intro _ i
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (this ▸ i); exact ⟨rfl, rfl⟩
end Block.Requests.Relay
