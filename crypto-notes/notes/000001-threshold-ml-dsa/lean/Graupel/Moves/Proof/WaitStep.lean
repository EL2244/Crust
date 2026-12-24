import Graupel.Moves.Proof.WaitInv
/-! # Across resharing: the hop Waits, request by request -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Wait
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Falls.Wide (via_lateHost via_digestUp via_streams via_steer)
variable {E : Evaluator} {L : Line} {α β ρ : Type} {g g' : (z : Table' L) → z.Ans} {P : Setting E} {κ : Dealt L}

/-! ## Shared routines -/
section
variable {Q τ : Type} {R : Q → Type} {H : (x : Q) → τ → PMF (R x × τ)} {r : (z : Table' L) → Prog Q R z.Ans} (h : ∀ z, Gives H (r z) (g z))
abbrev tp (z : Top) : Prog (Table' L) Table'.Ans (z.Ans engine) := call (Table'.top z)
abbrev rd (z : Place L) : Prog (Table' L) Table'.Ans z.Ans := call (Table'.place z)
include h
theorem d_digest (pk m) : Draws H (digest (Up.hashing fun z => r (.top z)) pk m) (fixed g (digest (Up.hashing tp) pk m)) := by
  simpa only [via_digestUp, via_call] using Draws.via h (digest (Up.hashing tp) pk m)
theorem d_streams (c n) : Draws H (Up.streams (fun z => r (.top z)) c n) (fixed g (Up.streams tp c n)) := by
  simpa only [via_streams, via_call] using Draws.via h (Up.streams tp c n)
theorem d_steer (A μ w) : Draws H (Up.steer (fun z => r (.top z)) A μ w) (fixed g (Up.steer tp A μ w)) := by
  simpa only [via_steer, via_call] using Draws.via h (Up.steer tp A μ w)
theorem d_value (y : Live E L) (v) : Draws H (y.value P (fun z => r (.place z)) v) (fixed g (y.value P rd v)) := by
  simpa only [via_value, via_call] using Draws.via h (y.value P rd v)
theorem d_lock (y : Live E L) (v v' l') : Draws H (y.lock P (fun z => r (.place z)) (fun z => r (.top z)) v v' l') (fixed g (y.lock P rd tp v v' l')) := by
  simpa only [via_lock, via_call] using Draws.via h (y.lock P rd tp v v' l')
theorem d_response (y : Live E L) (v v' l') :
    Draws H (y.response P (fun z => r (.place z)) (fun z => r (.top z)) v v' l') (fixed g (y.response P rd tp v v' l')) := by
  simpa only [via_response, via_call] using Draws.via h (y.response P rd tp v v' l')
theorem d_gate (x s) : Draws H (Gate.lateHost (fun z => r (.gate z)) x s) (fixed g (Gate.lateHost (fun z => call (Table'.gate z)) x s)) := by
  simpa only [via_lateHost, via_call] using Draws.via h (Gate.lateHost (fun z => call (Table'.gate z)) x s)
end

variable (g P κ) in
/-- Equal replies and memories with related states, or a lost game. -/
def Post (a : (ρ × Memory E L × Left L) × Late) (b : (ρ × Memory E L × Right E L) × Rec) : Prop :=
  Dead a.1.2.1 a.2 ∨ a.1.1 = b.1.1 ∧ a.1.2.1 = b.1.2.1 ∧ Rel g P κ a.1.2.2.2 a.1.2.1 a.1.2.2.1 a.2 b.1.2.2 b.2
variable (g g' P κ) in
abbrev J (t : Late) (r : Rec) (p : Prog _ (Two Sealed (Table'.Ans (L := L))) (ρ × Memory E L × Left L))
    (q : Prog _ (Two TossReply (Table'.Ans (L := L))) (ρ × Memory E L × Right E L)) : Prop :=
  Sim (Post g P κ) (lawWith (HL g g') p t) (lawWith (HR g g') q r)
variable {W : Given L} {m : Memory E L} {a : Gate.State} {t : Late} {b : Right E L} {r : Rec}
theorem done (k : Rel g P κ W m a t b r) (v : ρ) : J g g' P κ t r (pure (v, m, a, W)) (pure (v, m, b)) := .pure (.inr ⟨rfl, rfl, k⟩)
theorem draws {p q} {d : PMF α} (h : Draws (HL g g') p d) (h' : Draws (HR g g') q d) {f f'} (k : ∀ v, J (ρ := ρ) g g' P κ t r (f v) (f' v)) :
    J g g' P κ t r (p >>= f) (q >>= f') := by unfold J; rw [h.seq, h'.seq]; exact .draw _ fun v _ => k v
theorem drawsMap {p q} {d : PMF α} (h : Draws (HL g g') p d) (h' : Draws (HR g g') q d) {f f'}
    (k : ∀ v, J (ρ := ρ) g g' P κ t r (pure (f v)) (pure (f' v))) : J g g' P κ t r (f <$> p) (f' <$> q) := draws h h' k
theorem Rel.same (k : Rel g P κ W m a t b r) {m'} (st : Step P m m') (e0 : m'.slot = m.slot) (at' : ∀ j B a, m'.at' j B a = m.at' j B a)
    (e1 : m'.opened = m.opened) (e2 : m'.opener = m.opener) (e3 : m'.settled = m.settled) (e4 : m'.listed = m.listed) (a') :
    Rel g P κ W m' a' t { b with gate := a', pads := (m'.book, W) } r :=
  k.calm st (fun _ _ y h => ⟨y, e0 ▸ h⟩) (fun _ _ _ _ h => at' .. ▸ h) e1 e2 e3 e4
theorem Rel.regate (k : Rel g P κ W m a t b r) (a') : Rel g P κ W m a' t { b with gate := a' } r := { k with gate := rfl }

theorem moves {γ : Type} {p : Prog _ _ α} {q : Prog _ _ β} {d : PMF γ} {u : γ → α} {v : γ → β} {t' : γ → Late} {r' : γ → Rec} (h : lawWith (HL g g') p t = d.bind fun x => .pure (u x, t' x))
    (h' : lawWith (HR g g') q r = d.bind fun x => .pure (v x, r' x)) {f f'} (k : ∀ x, J (ρ := ρ) g g' P κ (t' x) (r' x) (f (u x)) (f' (v x))) :
    J g g' P κ t r (p >>= f) (q >>= f') := by
  unfold J; rw [lawWith_seq, lawWith_seq, h, h', PMF.bind_bind, PMF.bind_bind]
  exact .draw _ fun x _ => by rw [PMF.pure_bind, PMF.pure_bind]; exact k x
theorem move {p : Prog _ _ α} {q : Prog _ _ β} {u v t' r'} (h : lawWith (HL g g') p t = .pure (u, t')) (h' : lawWith (HR g g') q r = .pure (v, r'))
    {f f'} (k : J (ρ := ρ) g g' P κ t' r' (f u) (f' v)) : J g g' P κ t r (p >>= f) (q >>= f') := by
  unfold J; rw [lawWith_seq, lawWith_seq, h, h', PMF.pure_bind, PMF.pure_bind]; exact k
theorem at_ {Q τ : Type} {R : Q → Type} {H : (x : Q) → τ → PMF (R x × τ)} {p : Prog Q R α} {v} (h : Gives H p v) (t) :
    lawWith H p t = .pure (v, t) := (h t).trans (PMF.pure_map ..)
theorem coin_step (k : Rel g P κ W m a t b r) (live : ¬ Dead m t) (tid l' pieces) {f f'} (next : ∀ b' r', Rel g P κ W m a t b' r' →
      J (ρ := ρ) g g' P κ t r' (f (g (.coin (tid, l', pieces)), a, W)) (f' (g (.coin (tid, l', pieces)), b'))) :
    J g g' P κ t r ((sealing P κ).coin m tid l' pieces (a, W) >>= f) ((codeR P κ).coin m tid l' pieces b >>= f') := by
  have d := gives_due (P := P) (fun z => givesR g g' (.own (.inr z))) b.seals m b.kept tid l' pieces
  have w := k.tossed.ask k.sealing k.good (fun c => live (.inl c)) tid l' pieces
  have l := at_ ((givesL g g' (.coin (tid, l', pieces))).map (·, a, W)) t
  have ask (due) (u : Digest × Unit → Digest × Right E L) : lawWith (HR g g') (u <$> (·, ()) <$> call (Sum.inl (Toss.Call.ask (tid, l', pieces) due))) r =
      .pure (u (g (.coin (tid, l', pieces)), ()), r.ask (tid, l', pieces) due) := by
    rw [lawWith_map, lawWith_map, toss_ask, PMF.pure_map, PMF.pure_map]
  rw [k.seals] at d
  split at w <;> rename_i e <;> rw [e, ← k.seals] at d
  · exact move l ((d.give _ r).trans (ask false _)) (next _ _ { k with tossed := w })
  · subst w; exact move l (d.give _ r) (next _ _ k)
  · refine move l ((d.give _ r).trans (ask true _)) (next _ _ ?_)
    exact ⟨k.seals, k.gate, k.pads, k.good, w.2, w.1, k.hidden, k.coin⟩
theorem read_step (k : Rel g P κ W m a t b r) (st o) (f : Digest × Digest × Rounded → ρ) :
    J g g' P κ t r ((fun y => (f y, m, a, W)) <$> (sealing P κ).commit st o (a, W)) ((fun y => (f y, m, b)) <$> (codeR P κ).commit st o b) := by
  have d := owned g g' (noDraw_read b.seals st o)
  rw [Commit.read_via] at d
  exact move (box_read g g' t st o) (at_ d r) (k.seals ▸ done k _)
theorem gate_step (k : b.gate = a) (x : Gate.Call) {p} (u : x.Reply × Gate.State → α) (v : x.Reply × Gate.State → β) {f f'}
    (e : p = u <$> Gate.lateHost (fun z => table (.gate z)) x a) (next : ∀ y, J (ρ := ρ) g g' P κ t r (f (u y)) (f' (v y))) :
    J g g' P κ t r (p >>= f) ((v <$> Gate.lateHost (fun z => table (.gate z)) x b.gate) >>= f') :=
  e ▸ moves ((d_gate (givesL g g') x a).seqMap u t) (k ▸ (d_gate (givesR g g') x b.gate).seqMap v r) next
theorem one (k : Rel g P κ W m a t b r) (z : Table' L) : J g g' P κ t r ((·, m, a, W) <$> rL g z) ((·, m, b) <$> rR g z) :=
  drawsMap (givesL g g' z) (givesR g g' z) fun _ => done k _
theorem ora_step (k : Rel g P κ W m a t b r) (live : ¬ Dead m t) (z : Oracle) :
    J g g' P κ t r ((sealing P κ).oracle m (a, W) z) ((codeR P κ).oracle m b z) := by
  rcases z with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨d, i, key, n⟩ | _ | _
  any_goals exact one k (.top _)
  · exact read_step k _ _ fun y => (y.1, y.2.1)
  · exact coin_step k live _ _ _ fun _ _ k' => done k' _
  · exact read_step k _ _ fun y => (y.1, y.2.2)
  · exact gate_step k.gate (.ask d i key n) _ _ (Functor.map_map ..) fun _ => done k _
theorem Rel.still (k : Rel g P κ W m a t b r) {m'} (st : Step P m m') (e0 : m'.slot = m.slot) (at' : ∀ j B a, m'.at' j B a = m.at' j B a)
    (e1 : m'.opened = m.opened) (e2 : m'.opener = m.opener) (e3 : m'.settled = m.settled) (e4 : m'.listed = m.listed)
    (e5 : m'.book = m.book) : Rel g P κ W m' a t b r := by
  have := k.same st e0 at' e1 e2 e3 e4 a; rw [e5, ← k.pads] at this; rw [← k.gate] at this ⊢; exact this
/-- A step that changes the records on pads. -/
theorem Rel.booked (k : Rel g P κ W m a t b r) {m'} (st : Step P m m') (e0 : m'.slot = m.slot) (at' : ∀ j B a, m'.at' j B a = m.at' j B a)
    (e1 : m'.opened = m.opened) (e2 : m'.opener = m.opener) (e3 : m'.settled = m.settled) (e4 : m'.listed = m.listed) :
    Rel g P κ W m' a t { b with pads := (m'.book, W) } r := by
  have := k.same st e0 at' e1 e2 e3 e4 a; rw [← k.gate] at this ⊢; exact this
theorem shown_step (k : Rel g P κ W m a t b r) (c x) :
    J g g' P κ t r ((sealing P κ).shown P m (a, W) c x) ((codeR P κ).shown P m b c x) := by
  rcases x with ⟨i, j, n, x⟩ | ⟨i, j, d, n⟩ | ⟨i, s, u, x⟩
  · refine move (at_ ((cell_left g g' W c _).map _) t) (at_ ((k.pads ▸ edge_right g g' P W c m.book (n, x) i j).map _) r) ?_
    exact done (k.booked (.edge c (n, x) i j) rfl (fun _ _ _ => rfl) rfl rfl rfl rfl) _
  · have := gate_step (g' := g') k.gate (.edge ((i, j), d, n)) (fun y => (y.1, y.2, W)) (fun y => (y.1, { b with gate := y.2 }))
      (f := fun y => pure (y.1, m, y.2)) (f' := fun y => pure (y.1, m, y.2)) rfl fun y => done (k.regate y.2) _
    exact this
  · have k' := k.still (.look c i) rfl (fun _ _ _ => rfl) rfl rfl rfl rfl rfl
    cases u <;> first | exact one k' (.place _) | (simp only [Code.shown]; cases m.owner P _; exacts [one k' (.place _), done k' _])
theorem given_step (k : Rel g P κ W m a t b r) (c x v) :
    J g g' P κ t r (((), ·) <$> (sealing P κ).given P m (a, W) c x v) (((), ·) <$> (codeR P κ).given P m b c x v) := by
  rcases x with ⟨i, j, n, x⟩ | ⟨i, j, d, n⟩ | ⟨i, s, u, x⟩
  · refine move rfl (at_ (((k.pads ▸ give_right g g' P W c m.book _ _).map _).map _) r) ?_
    by_cases u : m.Uses P c (n, x) i ∨ m.Uses P c (n, x) j
    · exact .pure (.inl (.inl (by simp [u])))
    · refine done ((k.booked (.give c (n, x) i j) rfl (fun _ _ _ => rfl) rfl rfl rfl rfl).shift fun {j' B a' y} e o => wOf_give fun q => u ?_) _
      obtain ⟨a1, a2, a3, -⟩ := at'_data e
      rw [a1, a2, a3] at q
      have : m.Uses P c (n, x) j' := ⟨B, a', y, e, q.1, q.2.1, o⟩
      exact q.2.2.imp (fun d : i = j' => d ▸ this) fun d : j = j' => d ▸ this
  · exact k.gate ▸ done (k.regate _) _
  · exact done k _

/-! ## Commitments -/
theorem opens_right {h : Handle} {st c} (e : b.seals.stage h = .sealed st c) (x) (u : Option Seed × Seals' → α) :
    lawWith (HR g g') (u <$> b.seals.opens h x) r = (unif Seed).bind fun n => .pure (u (some n, b.seals.openAt h st (c, x) n), r) := by
  rw [Commit.opens_sealed e, Functor.map_map]; exact (Draws.sample _).seqMap _ r
theorem opens_left {a : Left L} {h : Handle} {st c} (e : t.1.stage h = .sealed st c) : lawWith (HL g g') ((fun y => (y.getD 0, a)) <$> box (.opens h)) t =
    ((t.2 h).elim (unif Stream) .pure).bind fun x => (unif Seed).bind fun n => .pure ((n, a), t.1.openAt h st (c, x) n, t.2) := by
  rw [lawWith_map, box_opens g g' e]; simp only [PMF.map_bind, PMF.pure_map]; rfl
/-- A commitment to a piece of the coin is opened. -/
theorem bare_step {h : Handle} {st c} (e : t.1.stage h = .sealed st c) (kind : t.2 h = none) (sl : b.seals = t.1) (j s tid) {f f'}
    (next : ∀ u x n, J (ρ := ρ) g g' P κ (t.1.openAt h st (c, (u, x)) n, t.2) (r.draw u) (f (n, a, W))
      (f' (n, { b with seals := t.1.openAt h st (c, (u, x)) n }))) :
    J g g' P κ t r ((sealing P κ).bare h j s tid (a, W) >>= f) ((codeR P κ).bare h j s tid b >>= f') := by
  refine moves (d := (unif Digest).bind fun u => (unif Rounded).bind fun x => (unif Seed).map fun n => (u, x, n))
    (u := fun y => (y.2.2, a, W)) (t' := fun y => (t.1.openAt h st (c, (y.1, y.2.1)) y.2.2, t.2))
    (v := fun y => (y.2.2, { b with seals := t.1.openAt h st (c, (y.1, y.2.1)) y.2.2 })) (r' := fun y => r.draw y.1) ?_ ?_ fun y => next _ _ _
  · refine (opens_left e).trans ?_
    rw [kind, Option.elim_none, Reprogram.unif_prod]; simp only [PMF.bind_bind, PMF.bind_map]; rfl
  · refine (lawWith_seq ..).trans ?_
    erw [lawWith_map, toss_draw]
    simp only [PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
    refine congrArg _ (funext fun u => ((Draws.sample _).seq _ _).trans (congrArg _ (funext fun x => ?_)))
    exact (opens_right (sl ▸ e) _ _).trans (by rw [sl]; rfl)
theorem Rel.bare (k : Rel g P κ W m a t b r) {m'} (st : Step P m m') {j s y} {h : Handle} (e : m.slot j s = some y) (q : handle none y.no = some h)
    (no : ¬ m.opened h) {s' : Seals'} (w : More t.1 s') {u x n} (slot : ∀ j t y', m'.slot j t = some y' → ∃ y, m.slot j t = some y)
    (at' : ∀ j B a u, m'.at' j B a = some u → m.at' j B a = some u) (e1 : m'.opened = update m.opened h true)
    (e2 : m'.opener = update m.opener h (some n)) (e3 : m'.settled = m.settled) (e4 : m'.book = m.book)
    (new : ∀ z ∈ m'.listed, z ∈ m.listed ∨ (z.1 = y.t ∧ z.2 j = some y.c ∧ ∀ i ∈ z.1.signers, (Up.Stem.coin (P.tid z.1) i, (z.2 i).getD 0) ∈ s'.named)) :
    Rel g P κ W m' a (s'.openAt h (.coin (P.tid y.t) j) (y.c, (u, x)) n, t.2) { b with seals := s'.openAt h (.coin (P.tid y.t) j) (y.c, (u, x)) n }
      (r.draw u) := by
  have k' := k.more w
  have sealed : s'.stage h = _ := (if_neg no).mp (k'.sealing.coin e q)
  refine ⟨rfl, k.gate, e4 ▸ k.pads, k.good.step st, k'.sealing.opens (k.good.grows st) sealed (.inl ⟨j, s, y, e, q⟩) slot at' e1 e2 e3
    (fun _ d => nomatch (k.sealing.plain h (handle_eq q).1).symm.trans d) no fun z l => (new z l).elim (k'.sealing.named z) (·.2.2),
    k'.tossed.draw k'.sealing.apart sealed (handle_eq q).1 no e1 fun z l => (new z l).elim .inl fun c => .inr ?_,
    fun d n => k.hidden (at' _ _ _ _ d) fun o => n (e1 ▸ opened_up o), k.coin⟩
  exact ⟨j, c.1 ▸ (k.good.slots.fit e).1, c.1 ▸ rfl, by rw [c.2.1]; rfl⟩
end Graupel.Reshare.Moves.Wide.Wait
