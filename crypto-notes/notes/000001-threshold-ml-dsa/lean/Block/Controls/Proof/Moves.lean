import Block.Controls.Proof.Base
/-! # Steps, sums and checks of the relay -/
noncomputable section
namespace Block.Controls
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)

variable {e : Fetched → Fetched} {g : Table} {α β γ Ω : Type} {c : Cfg e} {cmds : List (ℕ × ℕ × Command τ)} {notes : List (ℕ × ℕ × Note τ)}
  {m m' m'' w : Machine} {z z' : Prep × Pair} {B B' B₀ : Board rounds} {i n j : ℕ} {x : Command τ ⊕ In} {μ : PMF Ω}
/-! ## The board -/
def rankOf (p : Place) : ℕ := 16 * p.sid + p.view.length + if p.attempt.isSome then 8 else 0
def Fresh (B : Board rounds) (k : ℕ) : Prop := ∀ a : rounds.At, k ≤ rankOf a.1 → ∀ i,
  B.sent a i = none ∧ B.vowed a i = none ∧ B.counted a i = none ∧ (a.1.attempt = none → ¬ B.used i (rounds.ctx a.1))
theorem Fresh.mono {j j'} (F : Fresh B j) (h : j ≤ j') : Fresh B j' := fun a e => F a (h.trans e)
/-- The place belongs to the honest party `i` and the corrupt party `i + 1`. -/
def Owns (i : ℕ) (p : Place) : Prop := Good i ∧ p.task.S = {i, i + 1} ∧ rounds.watchers p ⊆ {0, 1, 2, 3}
theorem Owns.member {p : Place} (h : Owns i p) : rounds.Member i p.at := by
  refine ⟨show i ∈ p.task.S from h.2.1 ▸ mem_insert_self .., (card_le_card (t := {0, 1, 2, 3}) fun x hx => ?_).trans (show _ ≤ 256 by decide)⟩
  rw [@mem_union _ (_)] at hx
  refine hx.elim (fun e => ?_) (h.2.2 ·)
  have e : x ∈ ({i, i + 1} : Finset ℕ) := h.2.1 ▸ e
  have := h.1; unfold Good at this; simp at e ⊢; omega
theorem Good.honest (h : Good i) : Channels.honest bad {i, i + 1} = {i} := by
  unfold Channels.honest; ext x; rw [@mem_filter _ _ (_)]; unfold Good at h; simp [bad]; omega
theorem Good.lead (h : Good i) {t : Task} (e : t.S = {i, i + 1}) : t.lead bad = i := by
  have : {j | j ∈ t.S ∧ ¬ bad j} = {i} := by ext x; unfold Good at h; simp [e, bad]; omega
  rw [Task.lead, this]; exact csInf_singleton i
theorem sent_sum {p : Place} (h : Owns i p) (F : Fresh B j) (r : rankOf p = j) (x) :
    ((B.act bad i (.send p.at x)).2.look bad (.sum p.at)).1 = some x ∧ Fresh (B.act bad i (.send p.at x)).2 (j + 1) := by
  have e : (B.act bad i (.send p.at x)).2.sent = put B.sent p.at i x := if_pos ⟨h.member, (F _ r.ge i).1⟩
  refine ⟨?_, fun a ha k => ⟨?_, (F a (by omega) k).2⟩⟩
  · simp only [Board.look, Channels.total, e, show p.at.2 = {i, i + 1} from h.2.1, h.1.honest, mem_singleton, forall_eq, put_apply, and_self,
      if_true, Option.isSome_some, sum_singleton, Option.getD_some]
  · rw [e, put_apply, if_neg fun e' => by rw [e'.1] at ha; exact absurd (r ▸ ha : rankOf p + 1 ≤ rankOf p) (by omega)]
    exact (F a (by omega) k).1

/-! ## Steps -/
section
variable {σ : Type} {A : Acts σ} {B : σ}
variable (e g i A) in
abbrev RunOn (p : Party γ) (z : Prep × Pair) (B : σ) := lawWith (hostOn e g A i) p (z, B)
theorem run_act (y) (k : y.Ans → Party γ) : RunOn e g i A (act y >>= k) z B = RunOn e g i A (k (A y B).1) z (A y B).2 :=
  law_then (H := hostOn e g A i) (p := act y) (s := (z, B)) (PMF.bind_pure _) k
theorem run_send {a x} (v) (h : x = v) (k : Unit → Party γ) :
    RunOn e g i A (act (.send a x) >>= k) z B = RunOn e g i A (k ()) z (A (.send a v) B).2 := h ▸ run_act ..
theorem run_commit {a x} (v) (h : x = v) (k : Unit → Party γ) :
    RunOn e g i A (act (.commit a x) >>= k) z B = RunOn e g i A (k ()) z (A (.commit a v) B).2 := h ▸ run_act ..
theorem run_ora (y) (k : y.Answer → Party γ) : RunOn e g i A (ora y >>= k) z B = RunOn e g i A (k (g y)) z B :=
  law_then (law_ora (fun _ _ => rfl) ..) k
theorem run_release {a k} (h : (A (.release a) B).1) :
    RunOn e g i A (m.given (act (.release a)) k) z B = RunOn e g i A k z (A (.release a) B).2 :=
  (run_act ..).trans (congrArg (RunOn e g i A · z _) (if_pos h))
theorem run_passes {a k} (h : (A (.passes a) B).1) :
    RunOn e g i A (m.given (act (.passes a)) k) z B = RunOn e g i A k z (A (.passes a) B).2 :=
  (run_act ..).trans (congrArg (RunOn e g i A · z _) (if_pos h))
/-- The first fetch of a session draws its totals. -/
theorem run_fetch {b : Prep} {s sid t} {k : Option Machine → Party γ} (may : b.may bad i sid t false = some named0) (new : b.drawn sid = none) :
    RunOn e g i A (m.fetch sid t false >>= k) (b, s) B = (totals s t).bind fun x => Extra.law.bind fun u =>
      RunOn e g i A (k (some (fetched m sid false (e (deliver bad t named0 x u i))))) (b.give i sid false (deliver bad t named0 x u), s) B := by
  have e₁ : fixed g (Prep.answer caps bad (realDraw bad) (fun _ => sample (unif kit.Pub)) (some i) (.fetch sid t false) (b, s)) = (totals s t).bind fun x =>
      Extra.law.bind fun u => .pure (some (deliver bad t named0 x u i), b.give i sid false (deliver bad t named0 x u), s) := by
    simp only [Prep.answer, may, new, Option.elim]; rfl
  have e₂ : hostOn e g A i (.inl (.inr (.fetch sid t false))) ((b, s), B) = ((fixed g (Prep.answer caps bad (realDraw bad) (fun _ => sample (unif kit.Pub)) (some i)
      (.fetch sid t false) (b, s))).map fun r => (r.1.map e, r.2)).map fun r => (r.1, r.2, B) :=
    congrArg (PMF.map _) (fixed_map ..)
  refine (lawWith_ask ..).trans ?_
  rw [e₂, e₁, PMF.map_comp, PMF.bind_map, PMF.bind_bind]; refine congrArg _ (funext fun x => ?_)
  rw [PMF.bind_bind]; refine congrArg _ (funext fun u => ?_)
  exact PMF.pure_bind ..
/-- A join marks the session. -/
theorem run_enter {b : Prep} {s sid} (h : ¬ bad i) (k : Unit → Party γ) :
    RunOn e g i A (Machine.enter sid >>= k) (b, s) B = RunOn e g i A (k ()) (b.join sid, s) B := by
  have e₁ : hostOn e g A i (.inl (.inr (.join sid))) ((b, s), B) = .pure ((), (b.join sid, s), B) := by
    refine (congrArg (PMF.map _) (show _ = PMF.pure ((), b.join sid, s) from ?_)).trans (PMF.pure_map ..)
    exact congrArg (fun x => PMF.pure ((), x, s)) (if_pos ⟨i, rfl, h⟩)
  refine (lawWith_ask ..).trans ?_
  rw [e₁]; exact PMF.pure_bind ..
/-- A fetch followed by steps with no draw. -/
theorem mixes_fetch {b : Prep} {s sid t} {k : Option Machine → Machine.Result} (may : b.may bad i sid t false = some named0)
    (new : b.drawn sid = none) {f : Ω → Totals} (hf : totals s t = μ.map f) {Q : Ω → Prep × Pair → Prop} {m' : Ω → Machine} {B' : Ω → σ}
    (hQ : ∀ ω ∈ μ.support, ∀ u, Q ω (b.give i sid false (deliver bad t named0 (f ω) u), s))
    (h : ∀ ω ∈ μ.support, ∀ u z, RunOn e g i A (k (some (fetched m sid false (e (deliver bad t named0 (f ω) u i))))) z B =
      .pure (((none, []), m' ω), z, B' ω)) :
    Mixes (RunOn e g i A (m.fetch sid t false >>= k) (b, s) B) μ fun ω r => ∃ z', Q ω z' ∧ r = (((none, []), m' ω), z', B' ω) := by
  rw [run_fetch may new, hf, PMF.bind_map]
  refine ⟨_, rfl, fun ω hω r j => ?_⟩
  obtain ⟨u, -, j⟩ := (PMF.mem_support_bind_iff ..).1 j
  exact ⟨_, hQ ω hω u, (PMF.mem_support_pure_iff ..).1 (h ω hω u _ ▸ j)⟩
/-- A later fetch draws nothing. -/
theorem run_refetch {b : Prep} {s sid t f N} {k : Option Machine → Party γ} (may : b.may bad i sid t true = some N) (old : b.drawn sid = some f) :
    RunOn e g i A (m.fetch sid t true >>= k) (b, s) B = RunOn e g i A (k (some (fetched m sid true (e (f i))))) (b.give i sid true f, s) B := by
  have e₁ : fixed g (Prep.answer caps bad (realDraw bad) (fun _ => sample (unif kit.Pub)) (some i) (.fetch sid t true) (b, s)) = .pure (some (f i), b.give i sid true f, s) := by
    simp only [Prep.answer, may, old, Option.elim]; rfl
  have e₂ : hostOn e g A i (.inl (.inr (.fetch sid t true))) ((b, s), B) = ((fixed g (Prep.answer caps bad (realDraw bad) (fun _ => sample (unif kit.Pub)) (some i)
      (.fetch sid t true) (b, s))).map fun r => (r.1.map e, r.2)).map fun r => (r.1, r.2, B) :=
    congrArg (PMF.map _) (fixed_map ..)
  refine (lawWith_ask ..).trans ?_
  rw [e₂, e₁, PMF.pure_map, PMF.pure_map]; exact PMF.pure_bind ..
end
variable (e g i) in
abbrev Run0 (p : Party γ) (z : Prep × Pair) (B : Board rounds) := RunOn e g i (onBoard i) p z B
theorem run_fails {a k} (h : ¬ (B.act bad i (.passes a)).1) :
    Run0 e g i (m.given (act (.passes a)) k) z B = .pure (((none, []), m), z, B) := by
  refine (run_act ..).trans ((congrArg (Run0 e g i · z _) (if_neg h)).trans ?_)
  have : (B.act bad i (.passes a)).2 = B := by
    simp only [Board.act] at h ⊢; split_ifs at h ⊢ with p
    · exact absurd trivial h
    · rfl
  simp only [onBoard, this]; rfl

theorem yields_go (A : At c cmds notes i m w (z, B)) (h : May cmds i n x) {o l} (r : Run0 e g i (m.step i n x) z B = .pure (((o, l), m'), z', B')) :
    Yields g (go i n x) c (some ((o.map (·.2.2)).getD 0)) fun c' => At c' (begun cmds i n x) (l.map (i, n, ·) ++ notes) i m' w (z', B') := fun _ i => by
  rw [law_go A h, show lawWith _ _ _ = _ from r, PMF.pure_map] at i
  obtain rfl := (PMF.mem_support_pure_iff ..).1 i
  exact ⟨rfl, A.next h _⟩
theorem law_ideal (y) : law g (move (.ideal none y)) c =
    (fixed g ((upon caps (edited caps e)).ideal c.log.Corrupt none y c.shared)).map fun r => (some (some r.1), { c with shared := r.2 }) := by
  have : law g (move (.ideal none y)) c = (fixed g ((capped _ caps).answer (.ideal none y) c)).map fun r => (some r.1, r.2) := fixed_bind' ..
  rw [this]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true, fixed_map, PMF.map_comp]; rfl
theorem At.shared' (A : At c cmds notes i m w (z, B)) (y) : At ({ c with shared := y } : Cfg e) cmds notes i m w y :=
  ⟨A.good, A.corrupt, A.started, A.noted, A.one, A.state, A.other, rfl⟩
theorem yields_look (A : At c cmds notes i m w (z, B)) (y) : Yields g (move (.ideal none (.inr (.inr y)))) c (some (some (B.look bad y).1))
    fun c' => At c' cmds notes i m w (z, (B.look bad y).2) := fun _ i => by
  rw [law_ideal, A.corrupt, A.shared] at i
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ((PMF.pure_map ..) ▸ i)
  exact ⟨rfl, A.shared' _⟩
theorem yields_name {b s} (A : At c cmds notes i m w ((b, s), B)) (sid t) :
    Yields g (name sid t) c (some ()) fun c' => At c' cmds notes i m w ((b.name caps bad sid t named0, s), B) := by
  refine Yields.bind (a := some ()) (Q := fun c' => At c' cmds notes i m w ((b.name caps bad sid t named0, s), B)) (fun _ i => ?_)
    fun _ A => .pure ⟨rfl, A⟩
  rw [law_ideal, A.corrupt, A.shared] at i
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ((PMF.pure_map ..) ▸ i)
  exact ⟨rfl, A.shared' _⟩
theorem yields_mk (o : Option α) : Yields g (OptionT.mk (pure o) : Relay e α) c o (· = c) := fun _ i => by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 i; exact ⟨rfl, rfl⟩
/-- The rest of a round after its step. -/
theorem yields_sum (A : At c cmds notes i m w (z, B)) (l : Fin 21 → Fq) {p : Place} {o} (h : (B.look bad (.sum p.at)).1 = o) :
    Yields g (do let v ← move (.ideal none (.inr (.inr (.sum p.at)))); (l, ·) <$> OptionT.mk (pure v.join) : Relay e _) c
      (o.map (l, ·)) fun c' => At c' cmds notes i m w (z, B) := by
  refine (yields_look A _).bind fun c' A' => ?_
  rw [map_eq_pure_bind, h]
  cases o
  · exact (yields_mk _).stop fun _ i => ⟨rfl, i ▸ A'⟩
  · exact (yields_mk _).bind fun _ i => .pure ⟨rfl, i ▸ A'⟩
theorem yields_round (A : At c cmds notes i m w (z, B)) (h : May cmds i n x) {o l p v} (hp : Owns i p) (F : Fresh B₀ j) (rk : rankOf p = j)
    (r : Run0 e g i (m.step i n x) z B = .pure (((o, l), m'), z', (B₀.act bad i (.send p.at v)).2)) :
    Yields g (round i n x p) c (some ((o.map (·.2.2)).getD 0, v)) fun c' =>
      ∃ B', Fresh B' (j + 1) ∧ At c' (begun cmds i n x) (l.map (i, n, ·) ++ notes) i m' w (z', B') :=
  (yields_go A h r).bind fun _ A => (yields_sum A _ (sent_sum hp F rk v).1).mono fun _ A => ⟨_, (sent_sum hp F rk v).2, A⟩
/-- A step that sends nothing ends the relay. -/
theorem yields_silent (A : At c cmds notes i m w (z, B)) (h : May cmds i n x) {p} (hp : Owns i p) (F : Fresh B j) (rk : j ≤ rankOf p)
    (r : Run0 e g i (m.step i n x) z B = .pure (((none, []), m'), z, B)) :
    Yields g (round i n x p) c none fun c' => At c' (begun cmds i n x) notes i m' w (z, B) := by
  have s : (B.look bad (.sum p.at)).1 = none := by
    simp only [Board.look, Channels.total, show p.at.2 = {i, i + 1} from hp.2.1, hp.1.honest, mem_singleton, forall_eq, (F p.at rk i).1,
      Option.isSome_none, Bool.false_eq_true, if_false]
  exact (yields_go A h r).bind fun _ A => yields_sum A _ s
/-- The first round of a session, whose step draws. -/
theorem mix_round (A : At c cmds notes i m w (z, B)) (h : May cmds i n x) {p} {m' : Ω → Machine} {Q : Ω → Prep × Pair → Prop} {v : Ω → Val}
    (hp : Owns i p) (F : Fresh B j) (rk : rankOf p = j) (r : Mixes (Run0 e g i (m.step i n x) z B) μ fun ω r =>
      ∃ z', Q ω z' ∧ r = (((none, []), m' ω), z', (B.act bad i (.send p.at (v ω))).2)) :
    Mix g μ (round i n x p) c fun ω o c' => o = some (0, v ω) ∧
      ∃ B' z', Fresh B' (j + 1) ∧ Q ω z' ∧ At c' (begun cmds i n x) notes i (m' ω) w (z', B') := by
  refine Mix.must ?_
  rw [Mix, law_go A h]
  refine Mixes.then (r.mono fun ω _ _ ⟨z', q, i⟩ _ i' => ?_)
  obtain rfl := (PMF.mem_support_pure_iff ..).1 i'
  subst i
  exact (yields_sum (A.next h (((none, []), m' ω), z', _)) 0 (sent_sum hp F rk (v ω)).1).mono fun _ A =>
    ⟨_, _, (sent_sum hp F rk _).2, q, A⟩
/-- The board after a commitment to `δ`, the offer of 0 and the release. -/
def vowed (i : ℕ) (B : Board rounds) (p : Place) (δ : F) : Board rounds :=
  (((B.act bad i (.commit p.at δ)).2.look bad (.offer i (some (p.at, 0)) (some p.at))).2.act bad i (.release p.at)).2
theorem vowed_facts {p : Place} (h : Owns i p) (F : Fresh B j) (r : rankOf p = j) (a : p.attempt = none) (δ) :
    (((B.act bad i (.commit p.at δ)).2.look bad (.offer i (some (p.at, 0)) (some p.at))).2.act bad i (.release p.at)).1 ∧
    (vowed i B p δ).leave i = some p.at ∧ ((vowed i B p δ).Passes bad p.at ↔ δ = 0) ∧ Fresh (vowed i B p δ) (j + 1) := by
  obtain ⟨-, f₂, f₃, f₄⟩ := F p.at r.ge i
  have ok : rounds.Member i p.at ∧ ¬ B.used i (rounds.ctx p.at.1) := ⟨h.member, f₄ a⟩
  have ne {a : rounds.At} (ha : j + 1 ≤ rankOf a.1) (k) : ¬ (a = p.at ∧ k = i) := fun e => by
    rw [e.1] at ha; exact absurd (r ▸ ha : rankOf p + 1 ≤ rankOf p) (by omega)
  simp only [vowed, Board.act, Board.look, if_pos ok, update_self, put_apply, f₃, and_self, if_true, Option.isSome_some, Board.Passes,
    Board.check, Channels.total, show p.at.2 = {i, i + 1} from h.2.1, h.1.honest, mem_singleton, forall_eq, sum_singleton, Option.getD_some,
    Option.mem_def, Option.some.injEq, exists_eq_left', zero_add, true_and]
  intro a ha k
  obtain ⟨g₁, g₂, g₃, g₄⟩ := F a (by omega) k
  refine ⟨g₁, (put_apply ..).trans ((if_neg (ne ha k)).trans g₂), (put_apply ..).trans ((if_neg (ne ha k)).trans g₃), fun e u => ?_⟩
  rcases u with u | ⟨-, -, u⟩
  · exact g₄ e u
  · have h₁ := congrArg Prod.fst u; have h₂ := congrArg Prod.snd u
    simp only [rankOf, e, ‹p.attempt = none›, Place.at] at ha r h₁ h₂; omega
/-- The board after party `i` learned that a check passed. -/
def seen (B : Board rounds) (a : rounds.At) : Board rounds := { B with heads := B.heads ++ [.passes a] }
theorem act_passes {a} (h : B.leave i = some a ∧ B.Passes bad a) : B.act bad i (.passes a) = (True, seen B a) := if_pos h
theorem seen_of {a} (h : B.leave i = some a ∧ B.Passes bad a) : (onBoard i (.passes a) B).1 ∧ (onBoard i (.passes a) B).2 = seen B a := by
  simp only [onBoard, act_passes h, and_self]
theorem run_seen {a k} (h : B.leave i = some a ∧ B.Passes bad a) :
    Run0 e g i (m.given (act (.passes a)) k) z B = Run0 e g i k z (seen B a) := (seen_of h).2 ▸ run_passes (seen_of h).1
theorem run_unseen {a k} (h : ¬ B.Passes bad a) : Run0 e g i (m.given (act (.passes a)) k) z B = .pure (((none, []), m), z, B) :=
  run_fails (by simp only [Board.act]; rw [if_neg fun x => h x.2]; exact id)
theorem yields_offer (A : At c cmds notes i m w (z, B)) (k) (p : Place) : Yields g (offer k p) c (some ()) fun c' =>
    At c' cmds notes i m w (z, (B.look bad (.offer k (some (p.at, 0)) (some p.at))).2) :=
  (yields_look A _).bind fun _ A => .pure ⟨rfl, A⟩
theorem yields_vow (A : At c cmds notes i m w (z, B)) {x p δ} (hp : Owns i p) (F : Fresh B j) (r : rankOf p = j) (a : p.attempt = none)
    (h : Run0 e g i (m.step i n (.inr x)) z B = Run0 e g i m'.quiet z (B.act bad i (.commit p.at δ)).2)
    (h' : m'.step i n (.inr .committed) = m'.given (act (.release p.at)) m''.quiet) :
    Yields g (vow i n x p) c (some ()) fun c' => ∃ B', B'.leave i = some p.at ∧ (B'.Passes bad p.at ↔ δ = 0) ∧ Fresh B' (j + 1) ∧
      At c' cmds notes i m'' w (z, B') := by
  obtain ⟨f₁, f₂, f₃, f₄⟩ := vowed_facts hp F r a δ
  refine (yields_go (x := .inr x) (o := none) (l := []) A trivial h).bind fun _ A => (yields_offer A _ _).bind fun _ A =>
    (yields_go (x := .inr .committed) (o := none) (l := []) (m' := m'') (B' := vowed i B p δ) A trivial ?_).bind
      fun _ A => .pure ⟨rfl, _, f₂, f₃, f₄, A⟩
  rw [h']; exact run_release f₁
theorem yields_plain {p : Prog Oracle Oracle.Answer (Option α)} (h : NoDraw p) :
    Yields g (OptionT.mk (p.via fun z => call (Move.oracle (S := upon caps (edited caps e)) z)) : Relay e α) c (Hop.eval g p) (· = c) := by
  have : law g (OptionT.mk (p.via fun z => call (Move.oracle (S := upon caps (edited caps e)) z)) : Relay e α) c = .pure (Hop.eval g p, c) := by
    induction p with
    | ret => rfl
    | draw => exact h.elim
    | ask z k ih => exact ih _ (h _)
  intro _ i
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (this ▸ i); exact ⟨rfl, rfl⟩
end Block.Controls
