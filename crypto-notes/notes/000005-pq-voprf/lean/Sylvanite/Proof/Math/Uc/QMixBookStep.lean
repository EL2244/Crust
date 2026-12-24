import Sylvanite.Proof.Math.Uc.QMixBookBase
/-! One call in the middle game and in the ideal world. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Mix
open Quantum Model
open Sylvanite.Comp hiding pure
variable {Q O : Type} {R : Q → Type} {Leak α β γ δ : Type} [DecidableEq Q] {S : Scheme Q R Leak}
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {W : World Q R O} {D : Dummy S}
  {Y : Engine M W Leak} {τ : Type} {h h' : Handler W τ} {Nm : Point → Prop}
  {Len : D.St → ℕ → Prop} {Used : D.St → Prop} {made : List (Scheme.Given Leak)} {u : ℕ}

variable (Len Used made) in
def Match (l : Mid D × Low Y) (r : (Booted D × Y.σ) × Fn) : Prop :=
  r.1.1.1 = some made ∧ l.2.1 = r.1.2 ∧ Rel Len Used made l.1 l.2.2 r.1.1.2 r.2

variable (Len Used made) in
abbrev After (o : β × Mid D × Low Y) (o' : β × (Booted D × Y.σ) × Fn) (w w' : τ) : Prop :=
  o.2.1.flags.Any ∨ (o.1 = o'.1 ∧ Match Len Used made o.2 o'.2 ∧ w = w')

variable {s : Mid D} {a : Fn} {b : State D} {f : Fn} {t : Y.σ}

theorem done {x : β} (r : Rel Len Used made s a b f) : Joint h h' Eq (pure (x, s, t, a))
    (pure (x, ((some made, b), t), f)) (After Len Used made) :=
  .pure fun _ _ e => .inr ⟨rfl, ⟨rfl, rfl, r⟩, e⟩

theorem forall₂_right {ι κ : Type} {p : ι → κ → Prop} {l l'} (h : List.Forall₂ p l l') {y} (m : y ∈ l') :
    ∃ x ∈ l, p x y := by
  induction h with
  | nil => cases m
  | cons e _ ih =>
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨_, .head _, e⟩
    · exact (ih m).imp fun _ p => ⟨.tail _ p.1, p.2⟩

theorem getElem?_snoc {ι : Type} {l : List ι} {x y : ι} {i : ℕ} (e : (l ++ [x])[i]? = some y) :
    l[i]? = some y ∨ (i = l.length ∧ y = x) := by
  rcases lt_trichotomy i l.length with c | rfl | c
  · exact .inl (List.getElem?_append_left c ▸ e)
  · exact .inr ⟨rfl, by simpa using e.symm⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at e; cases e

theorem HeldRel.mono {live live' ah ah'} {x : Option (ℕ ⊕ S.CK)} {y} (l : ∀ r, Live live r → Live live' r)
    (e : ∀ (i : ℕ) r, ah[i]? = some r → ah'[i]? = some r) (p : HeldRel made live ah x y) :
    HeldRel made live' ah' x y := by
  rcases x with _ | i | ck
  exacts [p, p.imp fun _ p => ⟨p.1, e _ _ p.2.1, l _ p.2.2⟩, p]

theorem SessRel.mono {live live' as as' bs bs' j x y} (p : SessRel Len Used made live as bs j x y)
    (l : ∀ r, Live live r → Live live' r)
    (e : ∀ i, x = some (.inl i) → as[i]? = some y → as'[i]? = some y) (k : bs'.lookup j = bs.lookup j) :
    SessRel Len Used made live' as' bs' j x y := by
  rcases x with _ | i | ⟨x, st⟩
  exacts [p, p.imp fun _ p => ⟨p.1, e _ rfl p.2.1, l _ p.2.2.1, k ▸ p.2.2.2⟩,
    p.imp fun _ p => ⟨p.1, p.2.1, k ▸ p.2.2.1, p.2.2.2⟩]

theorem _root_.Sylvanite.Joint.map_left {X X' τ τ' α β γ : Type} {RX : X → Type} {RX' : X' → Type}
    {h : ∀ x, τ → PMF (RX x × τ)} {h' : ∀ x, τ' → PMF (RX' x × τ')} {P c c'} {g : α → γ}
    {Θ : γ → β → τ → τ' → Prop} (e : Joint h h' P c c' fun a => Θ (g a)) : Joint h h' P (g <$> c) c' Θ := by
  simpa using e.map (k := g) (k' := id) (Θ := Θ) fun _ _ _ _ p => p

variable (Len Used made) in
abbrev Under (s : Mid D) (o : β × Low Y) : β × (Booted D × Y.σ) × Fn → τ → τ → Prop :=
  After Len Used made (o.1, s, o.2)

theorem done' {x : β} (r : Rel Len Used made s a b f) : Joint h h' Eq (pure (x, t, a))
    (pure (x, ((some made, b), t), f)) (Under Len Used made s) :=
  .pure fun _ _ e => .inr ⟨rfl, ⟨rfl, rfl, r⟩, e⟩

theorem filter_self {ι : Type} {o : Option ι} {p : ι → Bool} (h : ∀ x ∈ o, p x) : o.filter p = o := by
  cases o with
  | none => rfl
  | some x => exact if_pos (h x rfl)

theorem call_bind (q : SimQ) (k : _ → W.M.Prog γ) :
    sim (simulator D Y u) (.inr q) (((some made, b), t), f) >>= k =
      low Y (front D made (.inr q) b) t f >>= fun o => k (o.1.1, ((some made, o.1.2), o.2.1), o.2.2) :=
  (congrArg (· >>= k) (sim_call ..)).trans (bind_map_left ..)

/-- Calls that the front passes on. -/
def Passed : SimQ → Prop
  | .key _ | .load _ | .start .. | .finish .. => False
  | _ => True

theorem sim_passed {q : SimQ} (hq : Passed q) : sim (simulator D Y u) (.inr q) (((some made, b), t), f) =
    (fun o => (o.1, ((some made, b), o.2.1), o.2.2)) <$> low Y (inner q) t f := by
  rw [sim_call]
  cases q <;> first | exact hq.elim | simp only [front, low_map, Functor.map_map]

variable (A : Apart Y Nm h h')
include A

theorem pass_joint {q : SimQ} (hq : Passed q) (e₁ : a.corrupt = f.corrupt) (e₂ : a.tickets = f.tickets)
    {k : _ → W.M.Prog γ} {k' : _ → W.M.Prog δ} {Θ}
    (e : ∀ x t tk, Joint h h' Eq (k (x, t, { a with tickets := tk }))
      (k' (x, ((some made, b), t), { f with tickets := tk })) Θ) :
    Joint h h' Eq (sim Y.toSimulator (.inr q) (t, a) >>= k)
      (sim (simulator D Y u) (.inr q) (((some made, b), t), f) >>= k') Θ := by
  rw [(congrArg (· >>= k') (sim_passed hq)).trans (bind_map_left ..), ← low_inner]
  exact A.low (Ends.triv _) t e₁ e₂ fun x t tk _ => e x t tk

theorem same {c : W.M.Prog β} (hc : c.Cost (wNm Nm) 0) {k : β → W.M.Prog γ} {k' : β → W.M.Prog δ} {Θ}
    (e : ∀ x, Joint h h' Eq (k x) (k' x) Θ) : Joint h h' Eq (c >>= k) (c >>= k') Θ :=
  .common A.agree (Ends.triv _) hc fun x _ => e x

variable (r : Rel Len Used made s a b f) {v : Bool} {lim : ℕ∞} {out}
include r

theorem pass_end (q : SimQ) (hq : Passed q) :
    Joint h h' Eq (sim Y.toSimulator (.inr q) (t, a))
      (sim (simulator D Y u) (.inr q) (((some made, b), t), f)) (Under Len Used made s) := by
  simpa only [bind_pure] using pass_joint A (u := u) (t := t) hq r.corrupt r.tickets (k := pure) (k' := pure)
    fun _ _ tk => done' (r.tk tk)

theorem step_live {q : Call fun _ : Q => False} {i d}
    (dead : f.keys[i]?.join = none →
      functionality S (simulator D Y u) v lim q (((some made, b), t), f) = pure (d, ((some made, b), t), f))
    (live : ∀ x, f.keys[i]? = some (some x) → a.keys[i]? = some (some x) →
      Joint h h' Eq (functionality S Y.toSimulator v ⊤ q (t, a))
        (functionality S (simulator D Y u) v lim q (((some made, b), t), f)) (Under Len Used made s)) :
    Joint h h' Eq (onLive D Y v q i d (s, t, a))
      (functionality S (simulator D Y u) v lim q (((some made, b), t), f)) (After Len Used made) := by
  unfold onLive; split
  · obtain ⟨x, e, e'⟩ := r.key_some ‹_›
    exact .map_left (live x e e')
  · rw [dead (r.key_none ‹_›)]; exact done r

theorem step_server (q : Call fun _ : Q => False) (hq : ∀ c, q ≠ .cli c) (hk : ∀ c, q ≠ .key c) :
    Joint h h' Eq (answer D Y v out made lim q (s, t, a))
      (functionality S (simulator D Y u) v lim q (((some made, b), t), f)) (After Len Used made) := by
  have ne : ∀ {l : List (Option Bytes)} {i : ℕ} {x}, l[i]? = some (some x) → ¬ l[i]?.join = none :=
    fun e => by simp [e]
  cases q with
  | hash _ e => exact e.elim
  | key c => exact absurd rfl (hk c)
  | cli c => exact absurd rfl (hq c)
  | corrupt i =>
    refine step_live A r (fun e => if_pos e) fun x e e' => ?_
    dsimp only [functionality]; rw [if_neg (ne e), if_neg (ne e')]
    exact pass_end A (a := { a with corrupt := i :: a.corrupt }) (f := { f with corrupt := i :: f.corrupt })
      { r with corrupt := congrArg (i :: ·) r.corrupt } _ trivial
  | upkeep i =>
    refine step_live A r (fun e => if_pos e) fun x e e' => ?_
    dsimp only [functionality]; rw [if_neg (ne e), if_neg (ne e')]
    exact pass_end A r _ trivial
  | eval i tag req =>
    refine step_live A r (fun e => if_pos e) fun x e e' => ?_
    dsimp only [functionality]; rw [if_neg (ne e), if_neg (ne e')]
    refine pass_joint A (q := .accept i tag req) trivial r.corrupt r.tickets fun ⟨l, ok⟩ t tk => ?_
    have r := r.tk tk
    cases ok
    · exact done' r
    have g : ∀ {a f : Fn}, Rel Len Used made s a b f → a.keys[i]? = some (some x) → f.keys[i]? = some (some x) →
        Rel Len Used made s (a.grant S.reqId S.nOut i tag req) b (f.grant S.reqId S.nOut i tag req) := by
      intro a f r eA eF
      have st := r.started S.reqId (r.mem_refs.2 (List.mem_of_getElem? eA)) tag (S.reqId req)
      have sv : f.served S.reqId i tag (S.reqId req) = a.served S.reqId i tag (S.reqId req) := by
        simp only [Fn.served, r.answers]
      simp only [Fn.grant, eA, eF, Option.join_some, Option.any_some, st, sv]
      split
      · exact r
      · exact { r with tickets := by rw [r.tickets] }
    have g := g r e' e
    refine pass_joint A (q := .respond i tag req) trivial g.corrupt g.tickets fun x t tk => ?_
    have g := g.tk tk
    exact done' { g with answers := congrArg (((i, tag, req), x) :: ·) g.answers }
  | value i tag x =>
    refine step_live A r (fun e => if_pos e) fun _ e e' => ?_
    dsimp only [functionality]; rw [if_neg (ne e), if_neg (ne e')]
    refine pass_joint A (q := .permit i tag x.length) trivial r.corrupt r.tickets fun ⟨l, ok⟩ t tk => ?_
    cases ok
    · exact done' (r.tk tk)
    · exact same A (A.own ..) fun _ => done' (r.tk tk)
  | check i tag x y =>
    refine step_live A r (fun e => if_pos e) fun _ e e' => ?_
    dsimp only [functionality]; rw [if_neg (ne e), if_neg (ne e')]
    refine pass_joint A (q := .permit i tag x.length) trivial r.corrupt r.tickets fun ⟨l, ok⟩ t tk => ?_
    cases ok
    · exact pass_joint A (q := .verdict i tag x.length y.length false) trivial
        (r.tk tk).corrupt (r.tk tk).tickets fun _ _ tk => done' (r.tk tk)
    · exact same A ((A.own ..).map _) fun c => pass_joint A (q := .verdict i tag x.length y.length c) trivial
        (r.tk tk).corrupt (r.tk tk).tickets fun _ _ tk => done' (r.tk tk)

omit A in
theorem step_key (src) : Joint h h' Eq (answer D Y v out made lim (.key src) (s, t, a))
      (functionality S (simulator D Y u) v lim (.key src : Call fun _ => False) (((some made, b), t), f))
      (After Len Used made) := by
  dsimp only [answer, functionality]
  rw [call_bind]
  simp only [front, low_pure, pure_bind, r.live, r.labels]
  generalize hg : (if src.any (· ∈ s.labels) then (([], none) : Scheme.Given Leak) else
    made.getD s.live.length ([], none)) = g
  refine .pure fun _ _ e => ?_
  by_cases n : ∃ k ∈ g.2, s.named.lookup k.1 ≠ none
  · exact .inl (.inr (.inl (.inr n)))
  have len : f.keys.length = s.live.length := by simp [r.fkeys]
  have new : ∀ k ∈ g.2, a.keys[s.live.length]? = some (some k.2) := fun k hk => by
    subst hg
    split_ifs at hk
    · cases hk
    rw [List.getD_eq_getElem?_getD] at hk
    rw [r.akeys, List.getElem?_map]
    cases e' : made[s.live.length]? with
    | none => simp [e'] at hk
    | some x => simp only [e', Option.getD_some] at hk; simp [Option.mem_def.1 hk]
  have old : ∀ k ∈ g.2, some k.2 ∉ f.keys := fun k hk m => by
    obtain ⟨i, ei⟩ := List.getElem?_of_mem m
    have := r.distinct _ _ _ (r.sub _ _ ei) (new k hk)
    have := (List.getElem?_eq_some_iff.1 ei).1
    omega
  have keep : g.2.filter (fun k => some k.2 ∉ f.keys ∧ some k.2 ∉ f.held ∧ f.named.lookup k.1 = none) = g.2 := by
    refine filter_self fun k hk => ?_
    refine decide_eq_true ⟨old k hk, fun m => ?_, by rw [r.named]; exact not_not.1 fun e => n ⟨k, hk, e⟩⟩
    obtain ⟨x, -, hx⟩ := forall₂_right r.fheld m
    rcases x with _ | i | ck
    · cases hx
    · obtain ⟨_, ⟨⟩, -, l⟩ := hx
      obtain ⟨i, ei⟩ := r.live_idx l
      exact old k hk (List.mem_of_getElem? ei)
    · exact hx.2 (Option.some.inj hx.1 ▸ r.mem_refs.2 (List.mem_of_getElem? (new k hk)))
  rw [keep]
  have up : ∀ x, Live s.live x → Live (s.live ++ [g.2]) x := fun x ⟨pk, l⟩ => ⟨pk, List.mem_append_left _ l⟩
  refine .inr ⟨rfl, ⟨rfl, rfl, { r with
    fkeys := by simp [r.fkeys], sub := fun i x ei => ?_, live := rfl, labels := rfl
    named := by simp only [r.named], fheld := r.fheld.imp fun x y => HeldRel.mono up (fun _ _ => id)
    sess := fun j x ej => (r.sess j x ej).imp fun _ p => ⟨p.1, p.2.mono up (fun _ _ => id) rfl⟩ }⟩, e⟩
  rcases getElem?_snoc ei with e' | ⟨rfl, e'⟩
  · exact r.sub _ _ e'
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 e'.symm
    exact len ▸ new k hk

omit A in
theorem Rel.shape : ∃ bs bn, b = ⟨s.live, s.labels, s.held, bs, s.loads, s.starts, s.valid, bn, s.patch⟩ :=
  ⟨b.sessions, b.named, by
    rw [← r.live, ← r.labels, ← r.held, ← r.loads.1, ← r.starts.1, ← r.valid, ← r.patch]⟩

omit A in
/-- A load that adds no key of the engine's. -/
theorem Rel.hold {x y nm va fl ld} (hx : HeldRel made s.live a.held x y) :
    Rel Len Used made { s with held := s.held ++ [x], named := nm ++ s.named, valid := va, flags := fl, loaded := ld } a
      { b with held := b.held ++ [x], valid := va } { f with held := f.held ++ [y], named := nm ++ f.named } :=
  { r with
    held := by simp only [r.held], valid := rfl, named := by simp only [r.named]
    fheld := List.rel_append r.fheld (.cons hx .nil) }

theorem step_pass (l l' : Load) (ref) : Joint h h' Eq (passOn D Y v l l' ref (s, t, a))
    (low Y (pass D made l' b) t f >>= fun o =>
      let k := o.1.1.2.filter fun k => (o.2.2.wanted l).all (· = k)
      pure ((o.1.1.1, k), ((some made, o.1.2), o.2.1),
        { o.2.2 with held := o.2.2.held ++ [k], named := naming l k ++ o.2.2.named }))
    (After Len Used made) := by
  simp only [passOn, fn, functionality, pass, low_map, ← low_inner, map_bind, bind_map_left, map_pure]
  refine A.low (Ends.triv _) t r.corrupt r.tickets fun ⟨lk, x⟩ t tk _ => .pure fun _ _ e => ?_
  have w : Fn.wanted { named := b.named ++ (made.filterMap Prod.snd).reverse } l' =
      Fn.wanted { a with tickets := tk } l' := by cases l' <;> simp only [Fn.wanted, r.anamed]
  simp only [w]
  generalize x.filter (fun k => (Fn.wanted { a with tickets := tk } l').all (· = k)) = k
  by_cases n : ∃ x ∈ k, x ≠ ref ∨ ¬ s.live.any (·.any (·.2 = x)) ∨
      ∃ w ∈ Fn.wanted { named := s.named } l, w ≠ x
  · exact .inl (.inr (.inl (.inr n)))
  push Not at n
  have keep : k.filter (fun k => (Fn.wanted { f with tickets := tk } l).all (· = k)) = k := by
    refine filter_self fun x hx => ?_
    have := (n x hx).2.2
    cases l <;> simpa only [Fn.wanted, r.named, List.all_eq_true, decide_eq_true_eq] using this
  rw [keep]
  have r := r.tk tk
  refine .inr ⟨rfl, ⟨rfl, rfl, { r with
    held := by simp only [r.held, r.loads.1], loads := ⟨by simp only [r.loads.1], by simp [r.loads.2]⟩
    named := by simp only [← r.named], anamed := by simp only [List.append_assoc, ← r.anamed]
    fheld := List.rel_append (r.fheld.imp fun x y => HeldRel.mono (fun _ => id) fun i x e =>
      List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1 ▸ e) (.cons ?_ .nil) }⟩, e⟩
  cases k with
  | none => rfl
  | some x =>
    refine ⟨x, rfl, by simp [r.loads.2], ?_⟩
    obtain ⟨o, m, e⟩ := List.any_eq_true.1 (n x rfl).2.1
    obtain ⟨⟨pk, _⟩, rfl, e⟩ := (Option.any_eq_true ..).1 e
    cases of_decide_eq_true e
    exact ⟨pk, m⟩

omit A in
theorem keep_after {l ck va w} {lk : List Leak} (n : S.cref ck ∉ Inside.refs made) :
    After Len Used made ((lk, some (S.cref ck)), { keep D s l ck with valid := va }, t, a)
      ((lk, (some (S.cref ck)).filter fun k => (f.wanted l).all (· = k)),
        ((some made, { b with held := b.held ++ [some (.inr ck)], valid := va }), t),
        { f with
          held := f.held ++ [(some (S.cref ck)).filter fun k => (f.wanted l).all (· = k)]
          named := naming l ((some (S.cref ck)).filter fun k => (f.wanted l).all (· = k)) ++ f.named })
      (w : τ) w := by
  by_cases o : ∃ w ∈ Fn.wanted { named := s.named } l, w ≠ S.cref ck
  · exact .inl (.inr (.inl (.inr o)))
  push Not at o
  have : (f.wanted l).all (· = S.cref ck) := by
    cases l <;> simpa only [Fn.wanted, r.named, List.all_eq_true, decide_eq_true_eq] using o
  simp only [Option.filter_some, this, if_true]
  exact .inr ⟨rfl, ⟨rfl, rfl, r.hold ⟨rfl, n⟩⟩, rfl⟩

omit A in
theorem none_after {l w} {lk : List Leak} :
    After Len Used made ((lk, (none : Option Bytes)), { s with held := s.held ++ [none] }, t, a)
      ((lk, none), ((some made, { b with held := b.held ++ [none] }), t),
        { f with held := f.held ++ [none], named := naming l none ++ f.named }) (w : τ) w := by
  obtain ⟨bs, bn, rfl⟩ := r.shape
  cases l <;> exact .inr ⟨rfl, ⟨rfl, rfl, r.hold (x := none) (nm := []) rfl⟩, rfl⟩

theorem step_load (l : Load) : Joint h h' Eq (answer D Y v out made lim (.cli (.load l)) (s, t, a))
      (functionality S (simulator D Y u) v lim (.cli (.load l) : Call fun _ => False)
        (((some made, b), t), f)) (After Len Used made) := by
  obtain ⟨bs, bn, rfl⟩ := r.shape
  dsimp only [functionality]
  rw [call_bind]
  cases l with
  | full pk ref =>
    dsimp only [answer, front]
    rw [low_bind, bind_assoc, ← low_hashed]
    refine A.low (Ends.triv _) t r.corrupt r.tickets fun ⟨lk, ck⟩ t tk _ => ?_
    have r := r.tk tk
    cases ck with
    | none => exact .pure fun _ _ e => e ▸ none_after r
    | some ck =>
      dsimp only
      by_cases n : S.cref ck ∉ Inside.refs made
      · have e : ∀ g : Low Y → (List Leak × Option Bytes) × Mid D × Low Y,
            g <$> tell Y (.accepted pk) (t, { a with tickets := tk }) =
            low Y (note (.accepted pk)) t { a with tickets := tk } >>= fun o => pure (g o.2) := fun g => by
          rw [low_note, bind_map_left, map_eq_pure_bind]
        rw [if_pos n, if_pos n, e, low_map, bind_map_left]
        exact A.low (Ends.triv _) t r.corrupt rfl fun _ t tk _ => .pure fun _ _ e => e ▸ keep_after (r.tk tk) n
      rw [if_neg n, if_neg n]
      split
      · exact step_pass A r _ _ _
      · exact .pure fun _ _ _ => .inl (.inl trivial)
  | short sh ref =>
    dsimp only [answer, front]
    split
    · exact step_pass A r _ _ _
    split
    · exact .pure fun _ _ e => e ▸ none_after r
    · rw [← low_hashed, low_map, bind_map_left, map_eq_pure_bind]
      refine A.low (Ends.triv _) t r.corrupt r.tickets fun ⟨lk, ck⟩ t tk _ => .pure fun _ _ e => ?_
      subst e
      cases ck with
      | none => exact none_after (r.tk tk)
      | some ck =>
        by_cases c : S.cref ck = ref
        · exact keep_after (va := s.valid) (r.tk tk) (c ▸ ‹_›)
        · exact .inl (.inr (.inl (.inr ⟨ref, by simp [Fn.wanted], Ne.symm c⟩)))

end Sylvanite.Final.Uc.Mix
