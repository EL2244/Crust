import MoulinUnaided.Statement.Forged
import MoulinUnaided.Proof.Controls.Often
/-! # The relay's moves against a scheme with or without memory, at a fixed table. The steps are those of `Base`, `Moves` and `Keying`. -/
noncomputable section
namespace MoulinUnaided.Controls.Forged
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle
open IdealSigner (Oracle)
open scoped ENNReal

variable (keeps : Bool) (e : Fetched → Fetched) (g : Table)
abbrev Cfg := Config (varied keeps (edited caps e))
variable {keeps e} {α β Ω Ω' : Type}
def reply : (x : Move (upon caps (edited caps e))) → Cfg keeps e → Prog Oracle Oracle.Answer (x.Reply × Cfg keeps e)
  | .oracle z => (capped (varied keeps (edited caps e)) caps).answer (.oracle z) | .step i n x => (capped (varied keeps (edited caps e)) caps).answer (.step i n x)
  | .corrupt i => (capped (varied keeps (edited caps e)) caps).answer (.corrupt i) | .ideal c x => (capped (varied keeps (edited caps e)) caps).answer (.ideal c x)
theorem serve_carry (p : Prog (Move (upon caps (edited caps e))) Move.Reply α) (c : Cfg keeps e) :
    (p.via carry).serve (capped _ caps).answer c = p.serve reply c := by
  induction p generalizing c with
  | ret => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b c)
  | ask x k ih => cases x <;> exact congrArg (Prog.bind _) (funext fun r => ih (Prod.fst r) (Prod.snd r))
def law (p : Relay e α) (c : Cfg keeps e) : PMF (Option α × Cfg keeps e) := fixed g (p.run.serve reply c)
def Must (p : Relay e α) (c : Cfg keeps e) (P : Option α → Cfg keeps e → Prop) : Prop := ∀ r ∈ (law g p c).support, P r.1 r.2
def Mix (μ : PMF Ω) (p : Relay e α) (c : Cfg keeps e) (P : Ω → Option α → Cfg keeps e → Prop) : Prop :=
  Mixes (law g p c) μ fun ω r => P ω r.1 r.2
/-- The relay gets `a`, and the game ends in a state that meets `Q`. -/
def Yields (p : Relay e α) (c : Cfg keeps e) (a : Option α) (Q : Cfg keeps e → Prop) : Prop := Must g p c fun o c' => o = a ∧ Q c'
variable {g} {c : Cfg keeps e} {p : Relay e α} {f : α → Relay e β} {μ : PMF Ω}
theorem law_bind : law g (p >>= f) c = (law g p c).bind fun r => r.1.elim (.pure (none, r.2)) fun a => law g (f a) r.2 := by
  refine (congrArg (fixed g) (serve_seq ..)).trans ((fixed_bind' ..).trans (congrArg _ (funext fun r => ?_)))
  rcases r with ⟨_ | _, _⟩ <;> rfl
theorem Must.pure {a : α} {P} (h : P (some a) c) : Must g (pure a : Relay e α) c P := fun _ m => by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
theorem Must.mono {P P' : Option α → Cfg keeps e → Prop} (h : Must g p c P) (i : ∀ a c, P a c → P' a c) : Must g p c P' :=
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
theorem Must.mix {P : Ω → Option α → Cfg keeps e → Prop} (h : Must g p c fun o c' => ∀ ω ∈ μ.support, P ω o c') : Mix g μ p c P := .const h
theorem Mix.mono {P P' : Ω → Option α → Cfg keeps e → Prop} (h : Mix g μ p c P) (i : ∀ ω ∈ μ.support, ∀ a c, P ω a c → P' ω a c) :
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
/-- The runs `cmds` were started and `notes` were noted. Party `i` is in the state `m`, and the other honest party in `o`. -/
structure At (c : Cfg keeps e) (cmds : List (ℕ × ℕ × Command τ)) (notes : List (ℕ × ℕ × Note τ)) (i : ℕ) (m o : Machine) (z : Middle.Real) : Prop where
  good : Good i
  corrupt : c.log.Corrupt = bad
  started : ∀ i n t, c.log.Started i n t ↔ (i, n, t) ∈ cmds
  noted : ∀ i n y, c.log.Noted i n y ↔ (i, n, y) ∈ notes
  one : ∀ i n h S msg sid a, (i, n, .sign ⟨h, S, msg, .attempt sid a⟩) ∈ cmds → (sid, a) = (2, 0)
  state : c.state i = m
  other : c.state (2 - i) = o
  shared : c.shared = z
theorem host_step {i} (h : Good i) (n x m z) :
    fixed g (((varied keeps (edited caps e)).step i n x () m).serve ((varied keeps (edited caps e)).link bad i) z) =
    lawWith (host e g i) ((memory keeps x m).step i n x) z := by
  refine (congrArg (fixed g) (serve_via ..)).trans ((fixed_serve ..).trans ?_)
  congr 1; funext c s
  rcases c with (y | y) | y
  · rfl
  · exact (fixed_bind' ..).trans ((PMF.bind_pure _).trans (fixed_map ..))
  · show PMF.pure (if bad i then _ else _) = _
    rw [if_neg h.hon]; rfl
section
variable {cmds notes} {m o : Machine} {z : Middle.Real} {i n : ℕ} {x : Command τ ⊕ In}
theorem At.swap (A : At c cmds notes i m o z) : At c cmds notes (2 - i) o m z := by
  have := A.good; unfold Good at this
  exact ⟨by unfold Good; omega, A.corrupt, A.started, A.noted, A.one, A.other, (congrArg c.state (show 2 - (2 - i) = i by omega)).trans A.state, A.shared⟩
theorem At.up (A : At c cmds notes 0 m o z) : At c cmds notes 2 o m z := A.swap
theorem At.down (A : At c cmds notes 2 m o z) : At c cmds notes 0 o m z := A.swap
def next (c : Cfg keeps e) (i n : ℕ) (x : Command τ ⊕ In) (r : ((Shown × List (Note τ)) × Machine) × Middle.Real) : Cfg keeps e :=
  ⟨c.log.add (.step i n x r.1.1.1 r.1.1.2), update c.state i r.1.2, r.2⟩
theorem law_go (A : At c cmds notes i m o z) (h : May cmds i n x) : law g (go i n x) c =
    (lawWith (host e g i) ((memory keeps x m).step i n x) z).map fun r => (some ((r.1.1.1.map (·.2.2)).getD 0), next c i n x r) := by
  have ok : ¬ c.log.Corrupt i ∧ (capped _ caps).allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t) := by
    refine ⟨A.corrupt ▸ A.good.hon, ?_, fun l t s => ?_⟩
    · refine (Set.encard_le_encard (t := {(2, 0)}) fun y hy => ?_).trans (Set.encard_singleton _).le
      obtain ⟨h', S, msg, rfl | ⟨i, n', s⟩⟩ := hy
      · exact h.2 _ _ _ _ _ rfl
      · exact A.one _ _ _ _ _ _ _ ((A.started ..).1 s)
    · cases x
      · exact h.1 _ ((A.started ..).1 s)
      · cases l
  have l : law g (move (.step i n x)) c = (lawWith (host e g i) ((memory keeps x m).step i n x) z).map fun r => (some (some r.1.1), next c i n x r) := by
    have : law g (move (.step i n x)) c = (fixed g ((capped _ caps).answer (.step i n x) c)).map fun r => (some r.1, r.2) :=
      fixed_bind' ..
    rw [this, answer_step _ g c i n x () rfl ok, A.corrupt, host_step A.good, A.state, A.shared, PMF.map_comp]; rfl
  rw [go, law_bind, l, PMF.bind_map]; rfl
theorem At.next (A : At c cmds notes i m o z) (h : May cmds i n x) (r) :
    At (next c i n x r) (begun cmds i n x) (r.1.1.2.map (i, n, ·) ++ notes) i r.1.2 o r.2 := by
  refine ⟨A.good, ?_, fun i' n' t => ?_, fun i' n' y => ?_, ?_, by simp only [Forged.next, update_self], ?_, rfl⟩
  · exact (funext fun j => propext ⟨fun h => (List.mem_cons.1 h).resolve_left fun e => (by cases e), List.mem_cons_of_mem _⟩).trans A.corrupt
  · have := A.started i' n' t
    simp only [Log.Started, Log.add, Forged.next, List.mem_cons, exists_or, Event.step.injEq] at this ⊢
    rw [this]
    cases x
    · simp only [begun, List.mem_cons, Prod.mk.injEq, Sum.inl.injEq]
      exact or_congr_left ⟨fun ⟨_, _, a, b, c, _⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨_, _, a, b, c, rfl, rfl⟩⟩
    · simp [begun]
  · have := A.noted i' n' y
    simp only [Log.Noted, Log.add, Forged.next, List.mem_cons, or_and_right, exists_or, Event.step.injEq, List.mem_append, List.mem_map,
      Prod.mk.injEq] at this ⊢
    rw [this]
    exact or_congr_left ⟨fun ⟨_, _, _, ⟨a, b, _, _, e⟩, h'⟩ => ⟨y, e ▸ h', a.symm, b.symm, rfl⟩,
      fun ⟨_, h', a, b, e⟩ => ⟨_, _, _, ⟨a.symm, b.symm, rfl, rfl, rfl⟩, e ▸ h'⟩⟩
  · intro i' n' h' S msg sid a j
    cases x
    · rcases List.mem_cons.1 j with j | j
      · exact h.2 _ _ _ _ _ (Prod.mk.inj (Prod.mk.inj j).2).2.symm
      · exact A.one _ _ _ _ _ _ _ j
    · exact A.one _ _ _ _ _ _ _ j
  · have := A.good; unfold Good at this
    simp only [Forged.next]; rw [update_of_ne (by omega)]; exact A.other
end
section
variable {γ : Type} {cmds : List (ℕ × ℕ × Command τ)} {notes : List (ℕ × ℕ × Note τ)}
  {m m' m'' w : Machine} {z z' : Prep × Pair} {B B' B₀ : Board rounds} {i n j : ℕ} {x : Command τ ⊕ In} {μ : PMF Ω}
theorem yields_go (A : At c cmds notes i m w (z, B)) (h : May cmds i n x) {o l} (r : Run0 e g i ((memory keeps x m).step i n x) z B = .pure (((o, l), m'), z', B')) :
    Yields g (go i n x) c (some ((o.map (·.2.2)).getD 0)) fun c' => At c' (begun cmds i n x) (l.map (i, n, ·) ++ notes) i m' w (z', B') := fun _ i => by
  rw [law_go A h, show lawWith _ _ _ = _ from r, PMF.pure_map] at i
  obtain rfl := (PMF.mem_support_pure_iff ..).1 i
  exact ⟨rfl, A.next h _⟩
theorem law_ideal (y) : law g (move (.ideal none y)) c =
    (fixed g ((varied keeps (edited caps e)).ideal c.log.Corrupt none y c.shared)).map fun r => (some (some r.1), { c with shared := r.2 }) := by
  have : law g (move (.ideal none y)) c = (fixed g ((capped (varied keeps (edited caps e)) caps).answer (.ideal none y) c)).map fun r => (some r.1, r.2) := fixed_bind' ..
  rw [this]
  simp only [Model.answer, Option.not_mem_none, false_imp_iff, implies_true, if_true, fixed_map, PMF.map_comp]; rfl
theorem At.shared' (A : At c cmds notes i m w (z, B)) (y) : At ({ c with shared := y } : Cfg keeps e) cmds notes i m w y :=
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
    (r : Run0 e g i ((memory keeps x m).step i n x) z B = .pure (((o, l), m'), z', (B₀.act bad i (.send p.at v)).2)) :
    Yields g (round i n x p) c (some ((o.map (·.2.2)).getD 0, v)) fun c' =>
      ∃ B', Fresh B' (j + 1) ∧ At c' (begun cmds i n x) (l.map (i, n, ·) ++ notes) i m' w (z', B') :=
  (yields_go A h r).bind fun _ A => (yields_sum A _ (sent_sum hp F rk v).1).mono fun _ A => ⟨_, (sent_sum hp F rk v).2, A⟩
/-- A step that sends nothing ends the relay. -/
theorem yields_silent (A : At c cmds notes i m w (z, B)) (h : May cmds i n x) {p} (hp : Owns i p) (F : Fresh B j) (rk : j ≤ rankOf p)
    (r : Run0 e g i ((memory keeps x m).step i n x) z B = .pure (((none, []), m'), z, B)) :
    Yields g (round i n x p) c none fun c' => At c' (begun cmds i n x) notes i m' w (z, B) := by
  have s : (B.look bad (.sum p.at)).1 = none := by
    simp only [Board.look, Channels.total, show p.at.2 = {i, i + 1} from hp.2.1, hp.1.honest, mem_singleton, forall_eq, (F p.at rk i).1,
      Option.isSome_none, Bool.false_eq_true, if_false]
  exact (yields_go A h r).bind fun _ A => yields_sum A _ s
/-- The first round of a session, whose step draws. -/
theorem mix_round (A : At c cmds notes i m w (z, B)) (h : May cmds i n x) {p} {m' : Ω → Machine} {Q : Ω → Prep × Pair → Prop} {v : Ω → Val}
    (hp : Owns i p) (F : Fresh B j) (rk : rankOf p = j) (r : Mixes (Run0 e g i ((memory keeps x m).step i n x) z B) μ fun ω r =>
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
  exact (congrArg (Run0 e g i · z _) h').trans (run_release f₁)
theorem yields_plain {p : Prog Oracle Oracle.Answer (Option α)} (h : NoDraw p) :
    Yields g (OptionT.mk (p.via fun z => call (Move.oracle (S := upon caps (edited caps e)) z)) : Relay e α) c (Hop.eval g p) (· = c) := by
  have : law g (OptionT.mk (p.via fun z => call (Move.oracle (S := upon caps (edited caps e)) z)) : Relay e α) c = .pure (Hop.eval g p, c) := by
    induction p with
    | ret => rfl
    | draw => exact h.elim
    | ask z k ih => exact ih _ (h _)
  intro _ i
  obtain rfl := (PMF.mem_support_pure_iff ..).1 (this ▸ i); exact ⟨rfl, rfl⟩
end
variable {sid : ℕ} {t : Task} {s : Pair} {x : Keying} {D : Auth} {m₀ : Machine}
variable {cmds notes} {w w' m' : Machine} {z z' : Prep × Pair} {B : Board rounds}
theorem yields_keying (H : Holds sid t s x D m₀) {list : List In → Relay e (Fin 21 → Fq)} {l nt}
    {P : Option (List In × Auth × Vec 5 ℤ × Key) → Cfg keeps e → Prop}
    (A : At c cmds notes 0 (km sid t m₀ []) w (z, B)) (F : Fresh B (16 * sid + 1))
    (hl : ∀ (c : Cfg keeps e) m B j, At c cmds notes 0 m w (z, B) → B.leave 0 = some (place sid t (view₂ x D)).at → B.Passes bad (place sid t (view₂ x D)).at →
      Fresh B j → Yields g (list (view₂ x D)) c (some l) fun c' => ∃ B', B'.leave 0 = some (place sid t (view₂ x D)).at ∧
        B'.Passes bad (place sid t (view₂ x D)).at ∧ Fresh B' j ∧ At c' cmds notes 0 m w' (z', B'))
    (last : ∀ B, B.leave 0 = some (place sid t (view₅ g sid t s x D)).at ∧ B.Passes bad (place sid t (view₅ g sid t s x D)).at →
      Run0 e g 0 ((km sid t m₀ (.committed :: view₅ g sid t s x D)).keying 0 sid sid t
        (.listed (fun j => if j = 0 then l + own g sid t x m₀ else 0) :: .committed :: view₅ g sid t s x D)) z' B =
      .pure (((none, nt), m'), z', seen B (place sid t (view₅ g sid t s x D)).at))
    (fin : ∀ c' B', B'.Passes bad (place sid t (view₅ g sid t s x D)).at → Fresh B' (16 * sid + 16) →
      At c' cmds (nt.map (0, sid, ·) ++ notes) 0 m' w' (z', B') →
      P (some (.listed (fun j => if j = 0 then l + own g sid t x m₀ else 0) :: view₅ g sid t s x D, D, dqOf D (conv x).1,
        keyOf x.sd (tt g t s x))) c') :
    Must g (rest sid t list (Field.load.of D + Field.conv.of (conv x))) c P := by
  have e₁ : (Field.load.of D + Field.conv.of (conv x)) .load = D := by
    rw [Pi.add_apply, Field.of_self, show Field.conv.of (conv x) .load = 0 from Pi.single_eq_of_ne (by decide) _, add_zero]
  have e₂ : (Field.load.of D + Field.conv.of (conv x)) .conv = conv x := by
    rw [Pi.add_apply, Field.of_self, show Field.load.of D .conv = 0 from Pi.single_eq_of_ne (by decide) _, zero_add]
  simp only [rest, e₁, e₂]
  refine (yields_round A .inr (H.owns _) F rfl (k₁ H ..)).bind ?_
  rintro _ ⟨B, F, A⟩
  simp only [Field.of_self, ungroup_group (n := 4) (m := 12) le_rfl]
  refine (yields_vow A (H.owns _) F rfl rfl (k₂ H ..) (k₃ _)).bind ?_
  rintro _ ⟨B, p, p', F, A⟩
  refine (hl _ _ _ _ A p (p'.2 rfl) F).bind ?_
  rintro _ ⟨B, p, p', F, A⟩
  refine (yields_round A .inr (H.owns _) (B₀ := seen B _) (F.mono (j' := 16 * sid + 4) (by omega)) rfl
    ((seen_of ⟨p, p'⟩).2 ▸ k₄ H _ _ (seen_of ⟨p, p'⟩).1)).bind ?_
  rintro _ ⟨B, F, A⟩
  have o : ((if t.gen then some (sid, x.sd, own g sid t x m₀) else none).map (·.2.2)).getD 0 = own g sid t x m₀ := by
    unfold own; split_ifs <;> rfl
  simp only [Field.of_self, ungroup_group (n := 7) (m := 21) le_rfl, leftInverse_invFun slotsAt_injective _, o]
  refine (yields_vow A (H.owns _) F rfl rfl (k₅ H ..) (k₃ _)).bind ?_
  rintro _ ⟨B, p, p', F, A⟩
  refine (yields_go A .inr ((congrArg (Run0 e g 0 · _ _) (km_step ..)).trans (last _ ⟨p, p'.2 rfl⟩))).bind fun _ A => .pure ?_
  exact fin _ (seen B _) (p'.2 rfl) (F.mono (by omega)) A
end MoulinUnaided.Controls.Forged
