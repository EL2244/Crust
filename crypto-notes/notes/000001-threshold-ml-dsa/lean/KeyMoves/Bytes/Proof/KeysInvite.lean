import KeyMoves.Bytes.Proof.KeysSign
import KeyMoves.Bytes.Proof.BasicKit

/-! # Bytes and symbols: the invitation and round 0 -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T}
namespace Case
variable {X : Case F} {S : Term T → Prop} {u : Store F} {p n m : ℕ} {v v' : Invite (On T)} {me l : Role} {K : Com (On T)}
/-- The leaf of round 0 on symbols, for the encapsulation number `m`, and the same leaf in the memory on bytes. -/
def leafT (X : Case F) (p n : ℕ) (v' : Invite (On T)) (me l : Role) (m : ℕ) : Leaf (On T) :=
  let ct : Ct (On T) := ⟨(((v'.side l.new).line l.index).getD (0, 0)).1, .kept p (v'.side l.new) l.index m⟩
  let h := KeyMoves.halves X.G.D ct.secret v' (p, n) me l ct
  ⟨me, l, ct.target, ct, h.1, h.2⟩
def leafB (X : Case F) (a : Leaf (On T)) (m : ℕ) : Leaf (On T) := ⟨a.src, a.dst, m, ⟨0, .own (X.str (.cap a.ct.secret))⟩, X.own a.half, X.own a.tagKey⟩
def Made' (a : Leaf (On T)) (b : Book F) : Prop := b.Has (.cap a.ct.secret) ∧ b.Has (.key a.half) ∧ b.Has (.key a.tagKey)
theorem Made'.up {a} : Up (F := F) (Made' a) := fun _ _ l h => ⟨h.1.up l, h.2.1.up l, h.2.2.up l⟩
theorem leaf_made [Easy S] (hp : p < F.n) (hm : m < F.cap) (hv : X.Stays u.book (·.invite X.G v) v') (hn : u.book.Has (.nonce p n))
    (line : ((v'.side l.new).line l.index).isSome) (aim : X.Aimed S u p K (v.side l.new) l.index m) :
    X.Gives S u (encaps X.G.P p K (v.side l.new) l.index m >>= fun y => halves y.2 v (0, X.str (.nonce p n)) me l y.1 >>= fun h =>
      Pure.pure (l, (⟨me, l, m, y.1, h.1, h.2⟩ : Leaf (On T)))) (l, X.leafB (X.leafT p n v' me l m) m) (Made' (X.leafT p n v' me l m)) := .intro fun _ f => by
  have side := (stays_invite_side hv f).1 l.new
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 line
  refine (encaps_gives hp hm aim).bind fun u₁ n₁ q₁ => ?_
  rw [← side] at q₁ ⊢
  have aims : X.G.recv (v'.side l.new) l.index (X.leafT p n v' me l m).ct = .kept p (v'.side l.new) l.index m := X.G.recv_own ⟨x, hx, by simp [leafT, hx]⟩
  refine Gives.bind (Q := fun b => b.Has (.key (X.leafT p n v' me l m).half) ∧ b.Has (.key (X.leafT p n v' me l m).tagKey))
    (a := (X.own (X.leafT p n v' me l m).half, X.own (X.leafT p n v' me l m).tagKey)) ?_ fun u₂ n₂ q₂ => .pure ⟨q₁.up n₂.le, q₂⟩
  refine (prf_gives (w' := .half v' (p, n) me l (X.leafT p n v' me l m).ct) (fun c le g => ?_) (under_base (stays_base q₁ n₁.wf.fit) ?_)).bind fun u₂ n₂ q₂ =>
    (prf_gives (w' := .tagKey v' (p, n) me l (X.leafT p n v' me l m).ct) (fun c le g => ?_) (under_base ((stays_base q₁ n₁.wf.fit).up n₂.le) ?_)).bind
      fun u₃ n₃ q₃ => .pure ⟨q₂.1.up n₃.le, q₃.1⟩
  · simp only [Book.word, hv c (n₁.le.trans le) g, stays_nonce (hn.up n₁.le) n₁.wf.fit c le g, stays_ct q₁ n₁.wf.fit c le g, leafT]
  · simp only [Scene.aim, Scene.word_H, aims]
  · simp only [Book.word, hv c (n₁.le.trans (n₂.le.trans le)) g, stays_nonce (hn.up n₁.le) n₁.wf.fit c (n₂.le.trans le) g,
      stays_ct q₁ n₁.wf.fit c (n₂.le.trans le) g, leafT]
  · simp only [Scene.aim, Scene.word_H, aims]
theorem made_own {b : Book F} (h : Made' (X.leafT p n v' me l m) b) (f : X.Fit b) :
    X.Stays b (·.own X.G (X.leafB (X.leafT p n v' me l m) m)) (X.leafT p n v' me l m) := fun c le g => by
  have := stays_ct h.1 f c le g
  simp only [Book.own, leafB, Bytes.bits, stays_key h.2.1 f c le g, stays_key h.2.2 f c le g] at this ⊢
  simp only [leafT] at this ⊢
  rw [this]
theorem lookup_map {A B : Type} [BEq A] [LawfulBEq A] (l : List A) (g : A → B) (a : A) : (l.map fun x => (x, g x)).lookup a = if a ∈ l then some (g a) else none := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases c : a = x <;> simp [List.lookup_cons, c, ih, beq_false_of_ne]
theorem weave_eq {A : Type} (l : List A) (a b c : A → ℕ) (σ : List ℕ) (h : σ.length = l.length) :
    Tr.weave (l.map fun x => [a x, b x, c x]).flatten σ = (List.zipWith (fun x s => [a x, b x, c x, s]) l σ).flatten := by
  induction l generalizing σ with
  | nil => simp [Tr.weave]
  | cons x l ih =>
    obtain _ | ⟨s, τ⟩ := σ
    · cases h
    · simp only [List.map_cons, List.flatten_cons, List.zipWith_cons_cons, ← ih τ (Nat.succ.inj h)]; rfl
end Case

/-- The invitation after its tests, on bytes and on symbols. -/
def inviteTail (P : Public) (s : State (On T)) (p : Place) (v : Invite (On T)) (K : Com (On T)) (me : Role) (nc : Nonce) (point : T.V) : Step F := do
  let x := s.place p
  let leaves ← (v.peers me).mapM fun l => encaps P p K (v.side l.new) l.index ((x.kept (v.side l.new) l.index).getD x.count) >>= fun y =>
    halves y.2 v nc me l y.1 >>= fun h => pure (l, (⟨me, l, (x.kept (v.side l.new) l.index).getD x.count, y.1, h.1, h.2⟩ : Leaf (On T)))
  let sent ← leaves.mapM fun y => do
    let a ← sentLeaf v nc y.2; pure [bits a.ct.secret, bits a.half, bits a.tagKey, ← sign p (.leaf v nc a)]
  pure ([], nc.2 :: sent.flatten, (s.put p (x.keep ((v.peers me).map fun l => (v.side l.new, l.index)))).putRun p x.count
    (some { invite := v, me, point, rid := 0, th := 0, got := fun _ => none, out := (leaves.lookup ·) }))
def inviteEnd (X : Case F) (s : State (On T)) (p : Place) (v : Invite (On T)) (me : Role) (point : T.V) : List (Val (On T)) × State (On T) :=
  let x := s.place p; let leaf (l : Role) := X.leafT p x.count v me l ((x.kept (v.side l.new) l.index).getD x.count)
  ([], ((s.put p (x.keep ((v.peers me).map fun l => (v.side l.new, l.index)))).putRun p x.count (some
    { invite := v, me, point, rid := X.G.H .none, th := X.G.H .none, got := fun _ => none, out := fun l => if l ∈ v.peers me then some (leaf l) else none })).sign X.G.D p
    ((v.peers me).map fun l => .leaf v (p, x.count) (leaf l)))
def Newly (s : State (On T)) (p : Place) (v : Invite (On T)) (new : Bool) (σ : Term T) : Prop := ∃ l ∈ v.peers ⟨new, ((s.place p).seat.map (·.2)).getD 0⟩,
  let k := KeyMoves.Key.kept p (v.side l.new) l.index (((s.place p).kept (v.side l.new) l.index).getD (s.place p).count); σ = .cap k ∨ σ = .sec k

theorem invite_tail {X : Case F} {C i k u₁ u s s' tr p v v' new K j} (point) (b : X.Base C k u₁ s s' tr) (md : u₁.mode.toward = towardOf X.G s p (v.side !new))
    (hv : X.Stays u₁.book (·.invite X.G v) v') (sits : X.Sits s s' p K j) (own : v.side new = K) (ok : ∀ β, Admissible X.G.P F (v.side β))
    (lines : ∀ l ∈ v'.invited, ((v'.side l.new).line l.index).isSome) (n : X.Next (X.Calm s' tr) u₁ u) (q : u.book.Has (.nonce p (s.place p).count)) :
    X.Done (X.Calm s' tr) (fun _ => Newly s' p v' new) u (inviteTail X.G.P s p v K ⟨new, j⟩ (0, X.str (.nonce p (s.place p).count)) point)
      (if ¬ Tr.Capped (F := F) s'.veil (.invite p v' new) then some (inviteEnd X s' p v' ⟨new, j⟩ point) else none)
      (X.Post C i u₁ s' tr (.invite p v' new) fun _ => Newly s' p v' new) := by
  have L := b.rel.place p
  obtain ⟨side, invited, peers⟩ := stays_invite_side hv b.fine
  obtain ⟨m, hm⟩ : ∃ m : Role → ℕ, m = fun l => ((s.place p).kept (v.side l.new) l.index).getD (s.place p).count := ⟨_, rfl⟩
  have hm₁ (l) : ((s.place p).kept (v.side l.new) l.index).getD (s.place p).count = m l := by rw [hm]
  have hm₂ (l) : ((s'.place p).kept (v'.side l.new) l.index).getD (s.place p).count = m l := by rw [side, L.kept, hm]
  have sides (β) : v.side β = K ∨ v.side β = v.side !new := by rw [← own]; cases β <;> cases new <;> simp
  have inv {l} (h : l ∈ v.peers ⟨new, j⟩) : l ∈ v'.invited := invited ▸ (mem_peers.1 h).1
  have small (l) : m l = (s.place p).count ∨ m l < (s.place p).count ∧ u₁.book.Has (.cap (.kept p (X.G.com (v.side l.new)) l.index (m l))) := by
    rw [← hm₁]
    rcases d : (s.place p).kept (v.side l.new) l.index with _ | a
    · exact .inl rfl
    · have := L.caps _ _ _ ((L.kept _ _).trans d); exact .inr ⟨L.count ▸ (b.sound _ this _ _ _ _ rfl).1, this⟩
  have capped : Tr.Capped (F := F) s'.veil (.invite p v' new) ↔ ∃ l ∈ v.peers ⟨new, j⟩, F.cap ≤ m l := by
    simp [Tr.Capped, sits.seat', peers, L.count, hm₂]
  simp only [inviteTail, inviteEnd, hm₁, hm₂, L.count, peers]
  by_cases cap : ∃ l ∈ v.peers ⟨new, j⟩, F.cap ≤ m l
  · rw [if_neg (not_not.2 (capped.2 cap))]
    have none : ((v.peers ⟨new, j⟩).mapM fun l => if F.cap ≤ m l then none else some ()) = none := by
      obtain ⟨l, a, c⟩ := cap
      generalize v.peers ⟨new, j⟩ = y at a
      induction y with
      | nil => cases a
      | cons z y ih => rw [List.mapM_cons]; rcases List.mem_cons.1 a with rfl | a; exacts [by simp [c], by simp [ih a]]
    refine .of (.bind (g := fun _ => Option.none) (R := fun _ _ _ => True) (none ▸ (Sim.mapM (R := fun _ _ _ => True) (List.forall₂_same.2 fun _ _ => rfl)
      (fun _ _ => Up.true) ?_).mono fun _ _ _ _ _ _ => trivial) nofun)
    rintro u' n' l a _ - rfl
    split
    · exact Ends.bind (o := (Option.none : Option Unit)) (g := fun _ => Option.none) (R := fun _ _ _ => True) (encaps_capped ‹_›) nofun
    obtain ⟨l', -, c⟩ := cap
    have has := ((small l).resolve_left (by have := small l'; omega)).2
    have n' := n.trans n'
    exact Sim.mono (leaf_made sits.lt (by omega) (hv.up n'.le) (q.up ‹X.Next _ u u'›.le) (lines l (inv a)) ⟨.inl (has.up n'.le), fun x e =>
      .inl ⟨has.up n'.le, slot_now b sits md n'.toGrows n'.wf n'.fine sits.seat' e (has.up n'.le)⟩⟩) fun _ _ _ _ _ _ => trivial
  rw [if_pos (mt capped.1 cap)]
  replace cap (l) (a : l ∈ v.peers ⟨new, j⟩) : m l < F.cap := not_le.1 fun c => cap ⟨l, a, c⟩
  have g₀ : X.Grows (fun σ => X.Calm s' tr σ ∨ Newly s' p v' new σ) u₁ u := n.toGrows.mono fun _ => .inl
  generalize hl : (fun l => X.leafT p (s.place p).count v' ⟨new, j⟩ l (m l)) = leaf
  replace hl (l) : X.leafT p (s.place p).count v' ⟨new, j⟩ l (m l) = leaf l := congrFun hl l
  have mine (l) : l ∈ v'.peers ⟨new, ((s'.place p).seat.map (·.2)).getD 0⟩ ↔ l ∈ v.peers ⟨new, j⟩ := by rw [sits.seat', peers]; rfl
  have newly {l} (a : l ∈ v.peers ⟨new, j⟩) : Newly s' p v' new (.cap (.kept p (X.G.com (v.side l.new)) l.index (m l))) ∧
      Newly s' p v' new (.sec (.kept p (X.G.com (v.side l.new)) l.index (m l))) := 
    ⟨⟨l, (mine l).2 a, .inl (by rw [L.count, hm₂, side])⟩, l, (mine l).2 a, .inr (by rw [L.count, hm₂, side])⟩
  refine .sure (.given (Gives.mapM (fun _ => Made'.up) fun u' n' l a => leaf_made sits.lt (cap l a) (hv.up (n.le.trans n'.le)) (q.up n'.le) (lines l (inv a))
    (aimed_of b sits md (g₀.trans n'.toGrows) n'.wf n'.fine (sides _) (ok _).1 (hm₁ l).symm ⟨.inr (newly a).1, .inr (newly a).2⟩)) fun u₅ n₅ q₅ => ?_)
  simp only [hl] at q₅ ⊢
  rw [List.mapM_map]
  have g₅ := g₀.trans n₅.toGrows
  have q := q.up n₅.le
  have form (l) : (leaf l).src = ⟨new, j⟩ ∧ (leaf l).dst = l ∧ (leaf l).ct.secret = .kept p (v'.side l.new) l.index (m l) ∧
      (leaf l).ct.target = (((v'.side l.new).line l.index).getD (0, 0)).1 := by rw [← hl]; exact ⟨rfl, rfl, rfl, rfl⟩
  have owns {l} (a : l ∈ v.peers ⟨new, j⟩) : X.Stays u₅.book (·.own X.G (X.leafB (leaf l) (m l))) (leaf l) := hl l ▸ made_own (hl l ▸ q₅ l a) n₅.wf.fit
  refine (Ends.signing (p := p) (w := fun l => .leaf v' (p, (s.place p).count) (leaf l)) (j := fun l σ => [X.str (.cap (leaf l).ct.secret),
    X.str (.half false (leaf l).half (p, (s.place p).count) ⟨new, j⟩ l), X.str (.half true (leaf l).tagKey (p, (s.place p).count) ⟨new, j⟩ l), σ])
    (Q := fun l b => (b.Has (.half false (leaf l).half (p, (s.place p).count) ⟨new, j⟩ l) ∧ b.Has (.half true (leaf l).tagKey (p, (s.place p).count) ⟨new, j⟩ l)) ∧
      b.Has (.hash (.leaf v' (p, (s.place p).count) (leaf l)))) (fun _ => ((Up.has _).and (.has _)).and (.has _)) fun u' le l a => ?_).after
    fun u₆ sent w₆ f₆ g₆ ⟨es, sg, q₆⟩ => .pure ?_
  · have nc := (stays_nonce q n₅.wf.fit).up le
    have o := (owns a).up le
    refine .given (sentLeaf_gives nc (own_parts o).2.1 (own_parts o).2.2) fun u₆ n₆ q₆ => ?_
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (lines l (inv a))
    refine (sign_ends (leaf_word (hv.up (g₅.le.trans (le.trans n₆.le))) (nc.up n₆.le) (stays_own_sent (v' := v') (o.up n₆.le) n₆.fine (side _)
      ⟨x, by rw [(form l).2.1]; exact hx, by simp [(form l).2.2.2, hx]⟩ q₆)).1).after fun u₇ σ _ _ g₇ r => .pure ⟨σ, ?_, n₆.signed ▸ r.1, ?_, r.2⟩
    · simp only [sentOf, leafB, (form l).1, (form l).2.1]; rfl
    · simp only [leafB, (form l).1, (form l).2.1] at q₆; exact ⟨q₆.1.up g₇.le, q₆.2.up g₇.le⟩
  have g := g₅.trans g₆
  have L' := L.up f₆ g.le
  have lt (l) : m l < (s.place p).count + 1 := by have := small l; omega
  have sg₅ : u₅.signed = u₁.signed := n₅.signed.trans n.signed
  have drop {A : Type} (x y : List A) : (x ++ y).drop x.length = y := List.drop_left
  refine ⟨rfl, Rel.logs (((b.rel.up f₆ g.le).put (x := (s.place p).keep _) (x' := (s'.place p).keep _) { L' with count := congrArg (· + 1) L.count, kept := fun K' j' => ?_, caps := fun K' j' a e => ?_ }).putRun
    (.some ⟨fun c le h => ?_, fun _ _ _ _ h => absurd (show 0 = 4 from h) (by decide), fun l a a' ea ea' => ?_⟩)) _, fun z a => g.le.2 ((b.sealed z).2 a), ?_,
    .inr (linked_after b sits md g w₆ f₆ (fun r => ?_) (fun r => ?_) ?_), ?_, ?_, X.str (.nonce p (s.place p).count) :: ((v.peers ⟨new, j⟩).map fun l =>
      [X.str (.cap (leaf l).ct.secret), X.str (.half false (leaf l).half (p, (s.place p).count) ⟨new, j⟩ l),
        X.str (.half true (leaf l).tagKey (p, (s.place p).count) ⟨new, j⟩ l)]).flatten, ?_, fun e _ => ?_⟩
  · simp only [Local.keep, List.mem_map, Prod.mk.injEq, side, X.G.com_inj.eq_iff, L.kept, L.count]
  · simp only [Local.keep, List.mem_map, Prod.mk.injEq] at e
    split at e
    · next c => obtain ⟨l, a, rfl, rfl⟩ := c; rw [L.count, hm₂] at e; cases e; exact (form l).2.2.1 ▸ (q₅ l a).1.up g₆.le
    · exact L'.caps _ _ _ e
  · simp only [Book.run, hv c (g.le.trans le) h, lookup_map, Book.heard, Book.seals, List.map_nil, Option.map_none, Nat.ofNat_pos, if_true]
    congr 1; funext l
    split
    exacts [congrArg some (owns ‹_› c (g₆.le.trans le) h), rfl]
  · simp only [lookup_map] at ea ea'
    split at ea
    · rw [if_pos ‹_›] at ea'; cases ea; cases ea'; exact (form l).2.2.1
    · cases ea
  · rintro σ ⟨l, a, rfl | rfl⟩ <;> rintro _ _ _ _ ⟨⟩ <;> exact ⟨by simpa [State.sign, State.putRun, Local.keep, L.count, hm₂] using lt l,
      side _ ▸ X.G.com_ok.2 (ok _).1, by simp [State.sign, State.putRun, Local.keep, sits.seat'], lines l (inv ((mine l).1 a))⟩
  · simp only [State.sign, State.putRun, State.put_place]; split
    · next c => simp [c, Local.keep]
    · rfl
  · simp only [State.sign, State.putRun, State.put_place]; split
    · next c => simp [c, Local.keep]
    · rfl
  · rintro r K' j' a (e | ⟨l, _, e | e⟩)
    · exact (e.2.1 trivial).elim
    · cases e; simpa [State.sign, State.putRun, Local.keep, L.count, hm₂] using lt l
    · cases e
  · simp only [State.sign, State.putRun, State.put, drop, List.mem_map]
    rintro _ ⟨_, ⟨l, a, rfl⟩, rfl⟩; exact ⟨_, rfl, (q₆ l a).2⟩
  · simp only [State.sign, State.putRun, State.put, drop, List.map_map, sg, sg₅]; rfl
  · simp only [State.sign, State.putRun, State.put, drop, List.map_map, es, sg₅, Tr.join, List.take_succ_cons, List.take_zero, List.tail_cons]
    rw [weave_eq _ _ _ _ _ (by rw [signs_length, List.length_map])]; rfl
  simp only [Tr.form, veil_count, veil_runs, L.count, State.sign, State.putRun, State.put_self, update_self, Option.map_some, Option.elim_some, Run.veil, peers]
  refine (Says.mapM (j := fun l => [X.str (.cap (leaf l).ct.secret), X.str (.half false (leaf l).half (p, (s.place p).count) ⟨new, j⟩ l),
    X.str (.half true (leaf l).tagKey (p, (s.place p).count) ⟨new, j⟩ l)]) (Q := fun l b => b.Has (.cap (leaf l).ct.secret)) (fun _ => .has _)
    fun e₁ _ l a => ?_).bind fun _ e₂ _ r => (Says.get f₆ (q.up g₆.le) (by simp [Open, Local.keep, L.count]) nofun).bind fun _ e₃ l₃ r' => .pure fun e₄ l₄ => ⟨by rw [r.1, r'.1], ?_⟩
  · rw [if_pos a, Option.elim_some]
    exact (Says.get f₆ ((q₅ l a).1.up g₆.le) trivial nofun).bind fun _ _ _ r₁ => (Says.get f₆ (q₆ l a).1.1 trivial nofun).bind fun _ _ l₂ r₂ =>
      (Says.get f₆ (q₆ l a).1.2 trivial nofun).bind fun _ _ l₃ r₃ => .pure fun _ l₄ => ⟨by rw [r₁.1, r₂.1, r₃.1], r₁.2.up (l₂.trans (l₃.trans l₄))⟩
  · rintro _ ⟨l, a, rfl | rfl⟩ _ pr
    exacts [by rw [L.count, hm₂, ← (form l).2.2.1]; exact (r.2 l ((mine l).1 a)).up (l₃.trans l₄), pr.elim]

variable (X : Case F) (C : Picks (On T)) (i : Bool)
theorem step_invite' (p v new) : X.StepOk C i (.invite p v new) := .untested rfl fun k u u₁ s s' tr b₀ ev st b le md => by
  have f := b.fine
  have L := b.rel.place p
  have hv : X.Stays u₁.book (·.invite X.G v) (b₀.invite X.G v) := (st.kept.mono (by simp [Act.strings])).invite.up le
  obtain ⟨side, invited, peers⟩ := stays_invite_side hv f
  refine ⟨fun _ => Newly s' p (b₀.invite X.G v) new, ?_⟩
  simp only [Book.act, step, KeyMoves.step, invite, KeyMoves.invite, val_bind, val_guard, ite_bind']
  refine .bind (seat_sim b.rel) fun u₂ ⟨K, j⟩ c _ n₂ ⟨e₁, sits⟩ => ?_
  subst e₁
  dsimp only at sits ⊢
  refine .given (nonce_gives sits.lt) fun u₃ n₃ q₃ => .bind (Sim.guard ?_) fun u₄ _ _ _ n₄ ⟨⟨own, _, a₁, a₂, _⟩, _, _, _, _, lines⟩ => ?_
  · simp only [side, invited, X.G.com_inj.eq_iff, X.G.com_admissible, Scene.com_line, Option.isSome_map]
  have n := (n₂.trans n₃).trans n₄
  have main (point u') (n' : X.Next (X.Calm s' tr) u₄ u') := invite_tail (C := C) (i := i) point b (by rw [md]; rfl) hv sits own (fun β => by cases β <;> assumption) lines
    (n.trans n') (q₃.up (n₄.le.trans n'.le))
  have here := Next.refl n₄.wf n₄.fine.toGood (S := X.Calm s' tr)
  rcases v with _ | ⟨old, S, R, K', S', t⟩
  · exact main 0 _ here
  simp only [Book.invite, val_bind, val_some?, val_ite, val_map, ite_bind']
  refine .bind (Sim.need L.gen) fun u₅ _ _ _ n₅ _ => ?_
  cases new
  · simp only [Bool.false_eq_true, if_false, ite_bind']
    refine .bind (R := fun _ => Eq) ((Sim.need (lookup_rel L.rows f ((st.kept.mono (by simp [Act.strings, Invite.strings])).name.up le))).map
      fun _ _ _ _ _ r => r.1.symm) fun u₆ a _ _ n₆ e => ?_
    subst e
    exact main a _ (n₅.trans n₆)
  · exact main 0 _ n₅

end KeyMoves.Bytes
