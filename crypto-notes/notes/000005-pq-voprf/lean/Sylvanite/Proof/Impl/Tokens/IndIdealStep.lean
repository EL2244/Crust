import Sylvanite.Proof.Impl.Tokens.IndIdealSide
import Sylvanite.Proof.Impl.Tokens.IndIdealDid
/-! One input, behind `top` and in the simulator. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model Final.Scheme Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind
open Client (Keys)
variable {Q : Type} {R : Q → Type} {Leak : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {X : S.ClientSim} {H : ∀ q, R q} {k : Kind} {l : Limits} {slack : ℕ} {code : U8}
  {r : ℕ∞} {secret : accept.Config → ℕ → Array U8 32#usize} {mac : Bytes → Bytes → Comp Q R Bytes}
  {short : Bytes → Comp Q R (Option Bytes)} {ok : accept.Config → Prop}
  {Ho : Host} {v : List Note} {w : World} {N : Tok.Notes} {bk : Back X} {σ : Notes} {h : Tally} {s : Side} [Secrets]

theorem of_gives {α β γ} {Φ : α → β → Prop} {c'} {d : Comp Q R γ} {y} (e : Gives H d y) {f : γ → Comp Q R α}
    (k : Lf H Φ (d >>= f) c') : Lf H Φ (f y) c' := by
  unfold Lf at *; rwa [Comp.eval_bind, e, PMF.pure_bind] at k

theorem supply_gives (F : Fine X mac short H) (key ev a) : ∃ y, Gives H (supply mac short key ev a) y := by
  have m : ∀ {α β} {c : Comp Q R α} (f : α → β), (∃ y, Gives H c y) → ∃ y, Gives H (f <$> c) y := fun f ⟨y, e⟩ =>
    ⟨f y, by rw [Final.Gives, Comp.eval_map, e, PMF.pure_map]⟩
  unfold supply
  split
  exacts [m _ (F.mac ..), m _ (F.mac ..), m _ (F.short _), ⟨_, rfl⟩]

open Client in
theorem blind_from {c : Config L} {m} {pos : BPos} {E : Hide.Ev} {p e ns reqs}
    (h : (Client.step c m pos E).2.1 = .blind p e ns reqs) :
    reqs = [] ∨ ∃ rq s, pos = .blind p e ns rq ∧ E = .bytes s ∧ reqs = rq ++ [request c p e s] := by
  have fin : ∀ {x}, (finish m x : BNext).2.1 ≠ .blind p e ns reqs := fun {x} h => by cases x <;> cases h
  cases pos <;> simp only [Client.step, orStop, orRefund, retry, refund, keyGet, haveKey, blinded, listed, needKey] at h
  case blind =>
    split at h
    · cases h
    rename_i s q
    obtain rfl : E = .bytes s := by
      cases E <;> simp only [Event.toBytes, reduceCtorEq] at q
      split at q <;> cases q; rfl
    split at h <;> cases h
    exact .inr ⟨_, _, rfl, rfl, rfl⟩
  case takeRead =>
    split at h
    · cases h
    · generalize (Client.pick c.kind.value _ _).1 = y at h; cases y <;> cases h
  case addRead => generalize add = f at h; split at h <;> cases h
  all_goals
    repeat' split at h
    all_goals first | (simp only [stop, reduceCtorEq] at h; done) | exact (fin h).elim |
      (cases h; exact .inl rfl)

open Client in
theorem seal_from {c : Config L} {m} {pos : BPos} {E : Hide.Ev} {p e u v}
    (h : (Client.step c m pos E).2.1 = .keySeal p e u v) : ∃ pk, pos = .keyNew p e u pk ∧ E = .bytes v ∧ c.sealed = true := by
  have fin : ∀ {x}, (finish m x : BNext).2.1 ≠ .keySeal p e u v := fun {x} h => by cases x <;> cases h
  cases pos <;> simp only [Client.step, orStop, orRefund, retry, refund, keyGet, haveKey, blinded, listed, needKey] at h
  case keyNew =>
    split at h
    · cases h
    rename_i s q
    obtain rfl : E = .bytes s := by
      cases E <;> simp only [Event.toBytes, reduceCtorEq] at q
      split at q <;> cases q; rfl
    split at h <;> cases h
    exact ⟨_, rfl, rfl, ‹_›⟩
  case takeRead =>
    split at h
    · cases h
    · generalize (Client.pick c.kind.value _ _).1 = y at h; cases y <;> cases h
  case addRead => generalize add = f at h; split at h <;> cases h
  all_goals
    repeat' split at h
    all_goals first | (simp only [stop, reduceCtorEq] at h; done) | exact (fin h).elim

theorem start_seal {c : Client.Config L} {m op f o now p e u v} : (Client.start c m op f o now : BNext).2.1 ≠ .keySeal p e u v := fun h => by
  simp only [Client.start, Client.stop] at h
  repeat' split at h
  all_goals cases h

theorem secret_completed (c n) : Ind.secret (completed c) n = Ind.secret c n := by
  unfold completed; cases (val (kind.kind c.kind.value)).join <;> rfl

theorem keep_eq (σ : Notes) (y s a e) : ∃ f, σ.keep y s a e = { σ with shorts := f } ∧ (∀ z ≠ y, f z = σ.shorts z) ∧
    ∀ r pk v, s = true → a = .Validate r pk → e = .bytes v → f y = v := by
  unfold Notes.keep; split
  · exact ⟨_, rfl, fun _ n => by split; exacts [Function.update_of_ne n .., rfl],
      by rintro _ _ _ rfl - ⟨⟩; exact Function.update_self ..⟩
  · rename_i h; exact ⟨_, rfl, fun _ _ => rfl, fun _ _ _ _ x y => (h _ _ _ x y).elim⟩

def hdr : machine.Action → List (Option Bytes) | .Header h => [some (bytesV h.val)] | _ => []

theorem enter_eq {res pos a m} (e : val res = some ((pos, a), m)) (w : World) (n) (o : Obj) : w.enter n o res =
    (some (redact a), { w with
      objs := w.objs.set n { o with mem := m, pos, todo := if ended a then none else some a
                                    opened := if ended a then [] else o.opened }
      headers := w.headers ++ hdr a }) := by
  simp only [World.enter, e]; cases a <;> rfl

theorem cl_start (n op f og now) : cl k r X (.start n op f og now) ((w, N), bk) = pure
    (match w.objs[n]? with
      | some o => let e := w.enter n { o with opened := [] } (machine.start o.cfg o.mem op f og now); (e.1, (e.2, N), bk)
      | none => (none, (w, N), bk)) := by
  simp only [cl, stack, idealClients, tokenClients]
  split <;> simp only [Comp.pure_def, wrap_pure, renewAll, *] <;> rfl

theorem cl_step {n o ra} (e₁ : w.objs[n]? = some o) (e₂ : o.todo = some ra) (ev f) :
    cl k r X (.step n ev f) ((w, N), bk) = (fun y =>
      let e := y.1.2.2.1.enter n y.1.2.2.2 (machine.step y.1.2.2.2.cfg y.1.2.2.2.mem y.1.2.2.2.pos y.1.2.1)
      ((y.1.1, e.1), (e.2, y.2.1), y.2.2)) <$> flat (bl r X) (Tok.perform r w o ev f ra) (N, bk) := by
  simp only [cl, stack, idealClients, tokenClients, e₁, e₂, wrap_map, renewAll, bind_map_left]
  erw [Ind.flat_bind, flat_wrap, bind_map_left, map_bind, map_eq_pure_bind]
  rfl

theorem ho_reveal (j now) : ho k r l slack code secret mac short X (.reveal j, now) (Ho, v, (w, N), bk) =
    (·, Ho, v, ({ w with headers := w.headers.set j none }, N), bk) <$> renewAll S N (.reveal j) w.headers[j]?.join := by
  simp only [ho, stack, host]
  erw [Ind.flat_map, Ind.flat_call]
  simp only [sh, stack, shim]
  erw [Ind.flat_map, Ind.flat_call]
  simp only [cl, stack, idealClients, tokenClients, Comp.pure_def, wrap_pure, Comp.pure_bind']
  erw [Ind.flat_map, Ind.flat_hon]
  simp only [Functor.map_map]

omit [Secrets] in
theorem lookup_chosen {c : List (ℕ × Bytes)} {t r} (n : ¬ Split c) (m : (t, r) ∈ c) : (c.lookup t).getD [] = r := by
  rcases e : c.lookup t with _ | z
  · simpa using List.lookup_eq_none_iff.1 e _ m
  · obtain ⟨u, v, q, -⟩ := List.lookup_eq_some_iff.1 e
    by_contra x
    exact n ⟨t, z, r, by simp [q], m, x⟩

set_option maxHeartbeats 800000 in
theorem show_rel (F : Fine X mac short H) (hb : Base X H w N bk σ) (nc : ¬ Split σ.chosen) (sm : σ.starts < 2 ^ num(digestBits))
    {ra am hs key} (view : actionV ra = Client.Action.bytes am) (hh : w.headers = hs ++ hdr ra) (len : hs.length = h.headers)
    (cr : (keyset k N σ.valid σ.chosen key).Act am) (wf : ∀ x, am = .header x → (x.inp.token x.auth).WF) (now) :
    Lf H (fun x y => x.1.1 = [y.1] ∧ y.2 = bk.2 ∧ ∃ hd : List _, x.1.2 = { h with headers := hd.length } ∧
        x.2 = (Ho, v, ({ w with headers := hd }, N), bk))
      (flat (ho k r l slack code secret mac short X) (show' h now (redact ra)) (Ho, v, (w, N), bk))
      (flat (core X false r) (match erA am with | .header x => .Header <$> text X.one σ x | x => pure (rust x)) bk.2) := by
  have rv := rust_view view
  by_cases q : ∃ x, am = .header x
  swap
  · have : show' (M := rom Q R) (Leak := Leak) h now (redact ra) = pure ([redact ra], h) ∧ hdr ra = [] := by
      cases ra <;> first | exact ⟨rfl, rfl⟩ | (cases am <;> first | exact (q ⟨_, rfl⟩).elim | cases view) | skip
      simp only [redact]; split <;> exact ⟨rfl, rfl⟩
    rw [this.1, ← rv]
    rw [this.2, List.append_nil] at hh
    cases am <;> first | exact (q ⟨_, rfl⟩).elim | exact .pure ⟨rfl, rfl, w.headers, by rw [hh, len], rfl⟩
  obtain ⟨x, rfl⟩ := q
  cases ra <;> simp only [actionV, Client.Action.bytes, reduceCtorEq, Client.BAction.header.injEq, vV_eq] at view
  obtain ⟨j, ref, au, ⟨sj, mem⟩, id⟩ := cr
  have wf := wf _ rfl
  have ex : ∃ p : Token × Bytes, p.1.WF ∧ x.header = headerOf p.1 p.2 := ⟨(_, _), wf, rfl⟩
  obtain ⟨a, b⟩ := Pub.headerOf_inj wf ex.choose_spec.1 ex.choose_spec.2
  have hj : j < 2 ^ num(digestBits) := by have := (List.getElem?_eq_some_iff.1 sj).1; have := hb.starts.2; omega
  obtain ⟨pk, ck, l₁, l₂, -, lk, mv⟩ := lookup_keys (fun _ _ x => x.1) hb.keys (hb.valid ▸ mem)
  have fd : (σ.chosen.lookup x.ends).getD [] = ref := lookup_chosen nc id
  simp only [redact, show', Ind.flat_map, Ind.flat_call, ho_reveal, hh, hdr, ← len, List.getElem?_concat_length, Option.join_some,
    view, renewAll, renew, dif_pos ex, ← a, ← b, fresh, Functor.map_map, erA, Client.Action.map, text, mint, Ind.flat_bind, Ind.flat_coin,
    Ind.flat_pure', map_bind, bind_map_left, map_pure, Client.Inp.token, Client.Cred.pair, au, Vault.fold_be hj,
    List.getD_eq_getElem?_getD, sj, Option.getD_some, l₁, Option.elim, Client.Cred.map, Client.Inp.map, fd, core, l₂]
  refine .same _ fun ν _ => ?_
  obtain ⟨y, hy⟩ := F.sim.det ck X.one x.ext (Client.Inp.bytes { x.inp with nonce := List.ofFn ν })
  have hy' := (F.names.full _ _ _ _ mv x.ext _).symm.trans hy
  rw [F.ref _ _ _ _ mv] at hy'
  refine .givesL hy' ?_
  refine .givesR hy (.pure ?_)
  exact ⟨rfl, rfl, _, by simp, rfl⟩

def Touched (s : Side) (m : ℕ) : Prop := ∃ lane i, s.obj lane i = some m

variable (H k l slack code) in
def Post (s : Side) (x : Lo X) (σ : Notes) (a : (List machine.Action × Side × Tally) × Lo X)
    (b : (List machine.Action × Whole × Notes) × Blinded S.CK X.St) : Prop :=
  Split b.1.2.2.chosen ∨ a.1.1 = b.1.1 ∧ a.1.2.1.whole = b.1.2.1 ∧ a.1.2.1.no = s.no ∧ b.1.2.1.cfg = s.whole.cfg ∧
    Glob H a.1.2.2 a.2 b.1.2.2 b.2 ∧ SideOk k l slack code a.1.2.1 a.2 b.1.2.2 ∧
    Frame s.no (Touched s) x a.2 σ b.1.2.2 1 ∧ ∀ m, Touched a.1.2.1 m → Touched s m ∨ x.w.objs.length ≤ m

theorem post_same {x : Lo X} {c} (g : Glob H h x σ c) (so : SideOk k l slack code s x σ) (o) :
    Post H k l slack code s x σ ((o, s, h), x) ((o, s.whole, σ), c) :=
  .inr ⟨rfl, rfl, rfl, rfl, g, so, .refl, fun _ => .inl⟩

theorem land (F : Fine X mac short H) {x : Lo X} {σ₀} (so : SideOk k l slack code s x σ₀) {c ah lane i m t s'}
    (e : s.whole.cfg = some (c, ah)) (f : Frame s.no (· = m) x (Ho, v, (w, N), bk) σ₀ σ 1)
    (hm : s.obj lane i = some m ∨ x.w.objs.length ≤ m) (sm : σ₀.starts < 2 ^ 64) {a : Whole}
    (e₀ : s'.whole = { a with seats := put a.seats lane i t }) (e₁ : a.cfg = some (c, ah) ∧ a.seats = s.whole.seats)
    (e₂ : s'.no = s.no) (e₃ : s'.obj = put s.obj lane i (some m))
    (st : Store k l slack code c ah s.no a (Ho, v, (w, N), bk) σ)
    (ha : Has k (completed c) (3 * s.no + i % 3) m t (Ho, v, (w, N), bk) σ) {hs}
    (g : Glob H h (Ho, v, ({ w with headers := hs }, N), bk) σ bk.2)
    {ra am key} (view : actionV ra = Client.Action.bytes am) (hh : w.headers = hs ++ hdr ra)
    (cr : (keyset k N σ.valid σ.chosen key).Act am) (wf : ∀ x, am = .header x → (x.inp.token x.auth).WF) (now)
    (sh : ∀ y ≠ (s.no, lane, i), σ.shorts y = σ₀.shorts y)
    (hd : ∀ o p e u v, w.objs[m]? = some o → atV o.pos = .keySeal p e u v → σ.shorts (s.no, lane, i) = v) :
    Lf H (Post H k l slack code s x σ₀)
      (flat (ho k r l slack code secret mac short X) ((fun o => (o.1, s', o.2)) <$> show' h now (redact ra))
        (Ho, v, (w, N), bk))
      (flat (core X false r) ((fun o => ([o], { a with seats := put a.seats lane i t }, σ)) <$>
        match erA am with | .header x => .Header <$> text X.one σ x | x => pure (rust x)) bk.2) := by
  rw [Ind.flat_map, Ind.flat_map]
  by_cases nc : Split σ.chosen
  · refine .map (.all fun _ _ _ => .inl nc)
  refine .map ((show_rel (w := w) F ⟨g.base.1, g.base.2, g.base.3, g.base.4, g.base.5⟩ nc (by have := f.same; omega) view hh g.headers cr wf now).mono ?_)
  rintro ⟨⟨o, _⟩, _⟩ ⟨o', _⟩ ⟨rfl, rfl, hd', rfl, rfl⟩
  refine .inr ⟨rfl, e₀, e₂, e₁.1.trans e.symm, { g with base := ⟨g.base.1, g.base.2, g.base.3, g.base.4, g.base.5⟩, headers := rfl },
    so.put (x' := (Ho, v, ({ w with headers := hd' }, N), bk)) e { f with } hm (e₀ ▸ e₁.1) e₂ e₃ (by rw [e₀, e₁.2])
      (by rw [e₀]; exact { st with }) ha sh hd, { f with objs := fun n a b => f.objs n ?_ b }, ?_⟩
  · rintro rfl; exact hm.elim (fun z => a ⟨_, _, z⟩) b.not_ge
  · rintro n ⟨a, j, y⟩
    rw [e₃] at y
    by_cases q : a = lane ∧ j = i
    · rw [q.1, q.2, put_same] at y; cases y; exact hm.imp_left fun z => ⟨_, _, z⟩
    · rw [put_ne _ _ q] at y; exact .inl ⟨_, _, y⟩

theorem set_ne {α} {L : List α} {n m y} (h : ¬ m = n) : (L.set n y)[m]? = L[m]? := List.getElem?_set_ne (Ne.symm h)
theorem set_eq {α} {L : List α} {n y z} (h : L[n]? = some z) : (L.set n y)[n]? = some y := by
  simp [(List.getElem?_eq_some_iff.1 h).1]
theorem modify_set {α} {L : List α} {n z} (h : L[n]? = some z) (f) : L.modify n f = L.set n (f z) := by
  rw [List.modify_eq_set_getElem?, h]; rfl

theorem abandon_eq (c : accept.Config) (hc : Client.ConfigOk (cfgV c)) (m now) :
    ∃ e m', val (machine.start c m 1#u8 (.new _) (.new _) now) = some ((.Idle, .Fail e), m') ∧ memV m' = memV m := by
  obtain ⟨⟨⟨p, a⟩, m'⟩, e, h₁, h₂, h₃, -⟩ := Un.val_of_spec (start_spec c hc m 1#u8 (.new _) (.new _) now)
  have : Client.start (N := Bytes) (A := Bytes) (W := Bytes) (cfgV c) (memV m) (1#u8 : U8).val (bytesV (Slice.new U8).val)
      (bytesV (Slice.new U8).val) now.val = Client.stop (memV m) .malformed := by
    simp [Client.start, bytesV]
  rw [this] at h₁ h₂ h₃
  cases p <;> try cases h₂
  cases a <;> try cases h₃
  exact ⟨_, _, e, h₁⟩

theorem seated_of {c no cur o g z t} {yb : BNext} {ra} (cf : o.cfg = c ∧ o.wallet = no ∧ g.user = no / 3)
    (zk : z.key = bytesV (Ind.secret c g.user).val) (m : memV o.mem = yb.1) (td : o.todo = if ended ra then none else some ra)
    (view : actionV ra = yb.2.2.bytes) (hk : (keyset k N σ.valid σ.chosen o.key).Holds yb.1)
    (go : ended ra = false → atV o.pos = yb.2.1 ∧ yb.2.1.Inv (cfgV c) ∧ Sane (cfgV c) cur yb.2.1 yb.2.2 ∧
      (keyset k N σ.valid σ.chosen o.key).Ok (cfgV c) o.opened yb ∧ Filled c σ o ∧
      Client.Sel (fun t r => (t, r) ∈ σ.chosen) yb.2.1 ∧ g.last = some (redact ra) ∧
      z.last = some (redact ra) ∧ z.drawn = g.drawn)
    (ht : t = ⟨yb.1, if ended (redact ra) then none else some (busyOf o ra yb.2.2 z.began g.asked g.drawn)⟩) :
    Seated k c no cur N σ o g z t := by
  obtain ⟨rfl, rfl, u⟩ := cf
  have ev := ended_view view
  refine ⟨rfl, ⟨rfl, u⟩, zk, ht ▸ m.symm, m ▸ hk, fun e => ?_, fun x e => ?_⟩ <;> rw [td] at e <;> split at e
  · rw [ht, ev.1, ← ev.2, if_pos ‹_›]
  · cases e
  · cases e
  · cases e
    have n : ended ra = false := by simpa using ‹¬ ended ra = true›
    obtain ⟨p, a, b, d, e, u, f⟩ := go n
    exact ⟨_, ⟨view, ev.2 ▸ n, p ▸ a, p ▸ b, by rw [m, p]; exact d, e, p ▸ u⟩, f.1, f.2.1, f.2.2, by
      rw [ht, ev.1, ← ev.2, n]; rfl⟩

theorem seated_eq (a lane i b now) (yb : BNext) {ra} (view : actionV ra = yb.2.2.bytes) :
    seated (M := rom Q R) (Leak := Leak) X.one a lane i b now σ (erN yb) =
      let z : BNext := if Stale b.began now ∧ timed b.drawn (redact ra) then Client.stop yb.1 .network else yb
      (fun o => ([o], { a with seats := put a.seats lane i ⟨z.1, if ended (rust (erA z.2.2)) then none else
        some { b with pos := hollow (erP z.2.1), todo := rust (erA z.2.2), swap := writes (erA z.2.2), asked := now.val }⟩ }, σ)) <$>
        match erA z.2.2 with | .header x => .Header <$> text X.one σ x | x => pure (rust x) := by
  have : rust (erN yb).2.2 = redact ra := rust_view view
  simp only [seated, this]
  split <;> rfl

theorem filled_step {cur o ra am} (go : Going k cur N σ o ra am) {E : Hide.Ev} {op : List ℕ} {σ' : Notes}
    (req : ∀ xs t s, am = .blind xs t → E = .bytes s → op = o.opened ++ [N.sess.length] ∧ σ'.reqs N.sess.length = s)
    (old : ∀ j < N.sess.length, σ'.reqs j = σ.reqs j)
    (nil : ∀ p e ns, (Client.step (cfgV o.cfg) (memV o.mem) (atV o.pos) E).2.1 = .blind p e ns [] → op = []) (p e ns reqs)
    (q : (Client.step (cfgV o.cfg) (memV o.mem) (atV o.pos) E).2.1 = .blind p e ns reqs) :
    reqs = op.map fun j => Client.request (cfgV o.cfg) p e (σ'.reqs j) := by
  rcases blind_from q with rfl | ⟨rq, s, x, rfl, rfl⟩
  · rw [nil _ _ _ q]; rfl
  · have := go.keyed.2.2
    rw [x] at this
    obtain ⟨rfl, a⟩ := req _ _ s this.1 rfl
    rw [go.filled _ _ _ _ x, List.map_append, List.map_singleton, a]
    congr 1
    exact List.map_congr_left fun j hj => by rw [old j (List.getElem?_eq_some_iff.1 (this.2.2.2.2 j hj).1).1]

variable (F : Fine X mac short H) (hsec : ∀ c j, secret c j = Ind.secret c (j / 3))
  {c : Blinded S.CK X.St} (g : Glob H h (Ho, v, (w, N), bk) σ c) (so : SideOk k l slack code s (Ho, v, (w, N), bk) σ)
  (sm : σ.starts < 2 ^ 64)

variable (H k l slack code r secret mac short ok) in
abbrev Both' (i : In) (s : Side) (h : Tally) (x : Lo X) (σ : Notes) (c : Blinded S.CK X.St) : Prop :=
  Lf H (Post H k l slack code s x σ)
    (flat (ho k r l slack code secret mac short X) (relay1 l slack ok code k i s h) x)
    (flat (core X false r) (simulate l slack ok code k X.one short (macOf mac) i s.whole σ) c)

include F g so sm in
set_option maxHeartbeats 1600000 in
theorem step_rel (lane i ev fault now) :
    Both' H k l slack code r secret mac short ok (.step lane i ev fault now) s h (Ho, v, (w, N), bk) σ c := by
  obtain rfl : bk.2 = c := g.core'
  have tm : h.time = σ.time ∧ h.starts = σ.starts := ⟨congrArg (·.time) g.shared, congrArg (·.starts) g.shared⟩
  simp only [Both', relay1, simulate]
  rcases e : s.whole.cfg with _ | ⟨c, ah⟩
  · exact .pure (post_same g so _)
  rcases eb : (s.whole.seats lane i).busy with _ | b
  · exact .pure (post_same g so _)
  rcases em : s.obj lane i with _ | m
  · rw [so.empty _ _ em] at eb; cases eb
  obtain ⟨_, _, e', o, ⟨gu, gl, ga, gd⟩, z, e₁, e₂, e₃, se⟩ := so.tabs _ _ _ em
  cases e.symm.trans e'
  have st := so.store _ _ e
  rcases et : o.todo with _ | ra
  · rw [se.idle et] at eb; cases eb
  obtain ⟨am, go, rfl, zl, zd, eb'⟩ := se.busy ra et
  obtain rfl := Option.some.inj (eb.symm.trans eb')
  obtain ⟨ow, gu'⟩ := se.no
  obtain rfl : s.no = gu := by dsimp only at gu'; omega
  have sf : o.wallet % 3 = i % 3 := by omega
  have sw := st.wallet _ (Nat.mod_lt i (by decide : 0 < 3))
  have hs : Setting k o.cfg := se.cfg ▸ (setting st.cfg.2).2.1
  dsimp only at zd ⊢
  rw [tm.1]
  split
  · exact .pure (post_same g so _)
  rename_i ty
  have ty' := ty
  have ty : ¬ ended (redact ra) ∧ Timely slack (Ho.latest s.no) ga now.val gd (redact ra) := by
    have := st.latest
    simp only [Reads, Late, busyOf, not_or, not_not, not_and, not_lt] at ty
    exact ⟨by simp [(ended_view go.view).1, go.live], by change Ho.latest _ ≤ _ at this; omega, ty.2⟩
  have fl : filled (cfgV o.cfg) σ (busyOf o ra am z.began ga gd) (s.whole.no, lane, i) = erP (atV o.pos) := by
    have hd := fun p e u v => so.held lane i m o p e u v em e₁
    rw [st.cfg.2.1]
    have := go.filled
    unfold Filled at this
    simp only [filled, busyOf]
    have kp := go.keyed.2.2
    generalize atV o.pos = p at this hd kp
    cases p <;> first | rfl | (rw [this _ _ _ _ rfl]; rfl) | (rw [← hd _ _ _ _ rfl]; simp only [erP, Client.At.map, hollow, if_pos kp.1.1])
  simp only [Ind.flat_bind, Ind.flat_call, ho, stack, host, e₂, if_pos ty, ← se.cfg, fl, se.mem, tm.2]
  erw [Ind.flat_map, Ind.flat_call]
  rw [sh, stack]
  have ct : Ho.count s.no = s.whole.count := st.count.symm
  simp only [shim, show v[m]? = _ from e₃, zl, Ind.flat_bind, Ind.flat_hon, Ind.flat_call, cl_step e₁ et, bind_map_left,
    map_bind, bind_assoc, ct]
  have dd := did (r := r) (ev := ev) (fault := fault) (t := z.began) (u := ga) (d := gd) F g.base hs (ow ▸ go)
    (ow ▸ sw.1) (by rw [sf, ow, ← sw.2, Function.update_eq_self]) rfl (key := z.key)
    ⟨_, e, se.cfg.symm⟩ fun q => by
      rw [se.key, st.cfg.2.1, Ind.secret, if_pos (se.cfg ▸ q)]
  rw [Goal, sf] at dd
  obtain ⟨e₀, he₀⟩ := supply_gives F z.key (Engine.stored s.whole.count (handed s.whole ev fault (redact ra)) fault
    (redact ra)).1 (some (redact ra))
  refine .givesL he₀ ((of_gives he₀ dd).bind ?_)
  clear dd
  rintro ⟨⟨lk, ev', w', o'⟩, N', bk'⟩ ⟨⟨e', a', b', σ₁⟩, c'⟩ d
  replace d : Did k H w N σ s.whole (busyOf o ra am z.began ga gd) o ra am ev fault ev' w' o' N' bk' e' a' b' σ₁ c' := d
  obtain ⟨f, ek, k₁, k₂⟩ := keep_eq σ₁ (s.whole.no, lane, i) c.sealed (redact ra) e'
  rw [st.cfg.2.1] at k₁ k₂
  rw [d.more.2.1] at k₁
  have mo := d.more.1
  have su : Client.Sel (fun t r => (t, r) ∈ ({ σ₁ with shorts := f } : Notes).chosen)
      (Client.step (cfgV o.cfg) (memV o.mem) (atV o.pos) ((eventV ev').typed (atV o.pos))).2.1 := by
    by_cases q : ∃ p x y, atV o.pos = .list p x y
    · obtain ⟨p, x, y, z⟩ := q
      have := go.keyed.2.2
      rw [z] at this
      exact d.more.2.2 this.2.2 p x y z
    exact Client.sel_step (go.sel.mono fun _ _ x => d.grows.valid.2 x) fun p x y z => q ⟨p, x, y, z⟩
  replace d : Did' k H w N σ s.whole (busyOf o ra am z.began ga gd) o ra am ev fault ev' w' o' N' bk' e' a' b' { σ₁ with shorts := f } c' :=
    { d with base := { d.base with }, grows := { d.grows with } }
  dsimp only [busyOf]
  rw [ek]
  have k₃ : ∀ y, ({ σ₁ with shorts := f } : Notes).shorts y = f y := fun _ => rfl
  generalize ({ σ₁ with shorts := f } : Notes) = σ' at d k₃ su ⊢
  obtain ⟨⟨⟨pos, ra'⟩, m'⟩, ex, h₁, h₂, h₃, h₄⟩ := Un.val_of_spec (step_spec o.cfg hs.ok o.mem o.pos ev' go.inv)
  have ob := d.obj
  have f₁ : o'.cfg = o.cfg ∧ o'.mem = o.mem ∧ o'.pos = o.pos ∧ o'.wallet = o.wallet := by rw [ob]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain rfl : bk'.2 = c' := d.core'
  obtain rfl := d.evt
  obtain rfl := d.busy
  have kd := Keys.ok_step key_ne go.keyed go.sel d.fed
  have sn := d.keeps _ _ _ (sane_step (m := memV o.mem) hs.ok (ow ▸ go.sane) d.due)
  have gs := d.gs ra'
  rw [sf] at gs
  have fd : ∀ p e ns reqs, (Client.step (cfgV o.cfg) (memV o.mem) (atV o.pos) ((eventV ev').typed (atV o.pos))).2.1 =
      .blind p e ns reqs → reqs = o'.opened.map fun j => Client.request (cfgV o.cfg) p e (σ'.reqs j) :=
    filled_step go d.req d.grows.reqs (by have := kd.2.2; intro p e ns q; rw [q] at this; simpa using this.2.2.2.1)
  have sl : ∀ p e u v, (Client.step (cfgV o.cfg) (memV o.mem) (atV o.pos) ((eventV ev').typed (atV o.pos))).2.1 =
      .keySeal p e u v → σ'.shorts (s.no, lane, i) = v := fun p e u v q => by
    obtain ⟨pk, x, y, sd⟩ := seal_from q
    replace sd : c.sealed = true := by
      rw [se.cfg] at sd; revert sd; unfold completed; cases (val (kind.kind c.kind.value)).join <;> exact id
    have sa := go.sane
    have vw := go.view
    rw [x] at sa
    cases sa
    cases ra <;> cases vw
    exact (k₃ _).trans (k₂ _ _ _ sd rfl (by rw [y]; rfl))
  have wf := fun x => header_wf (c := cfgV o.cfg) (m := memV o.mem) (pos := o.pos) (ev := (eventV ev').typed (atV o.pos)) (x := x)
  dsimp only [busyOf] at h₁ h₂ h₃ h₄ gs ⊢
  rw [f₁.1, f₁.2.1, f₁.2.2.1, enter_eq ex, er_step, seated_eq _ _ _ _ _ _ h₃]
  rw [er_step] at gs
  generalize Client.step (cfgV o.cfg) (memV o.mem) (atV o.pos) ((eventV ev').typed (atV o.pos)) = yb at *
  simp only [Option.any_some, Option.isSome_some, if_true, zd, saw, Option.elim]
  generalize hd : (gd || asks (some (redact ra))) = dF at *
  have lv : m < v.length := (List.getElem?_eq_some_iff.1 e₃).1
  have lw : w'.objs[m]? = some o := d.objs.1 ▸ e₁
  have fin : ∀ raF (yF : BNext) (oF : Obj) (zF : Note), actionV raF = yF.2.2.bytes → yF.1 = yb.1 →
      (raF = ra' ∧ yF = yb ∨ raF = .Fail .Network ∧ timed dF (redact ra') = true) →
      oF.cfg = o.cfg ∧ oF.wallet = o.wallet ∧ oF.key = o'.key ∧ memV oF.mem = yb.1 ∧
        (oF.todo = if ended raF then none else some raF) ∧ (oF.pos = pos ∨ oF.pos = .Idle) → zF.key = z.key →
      (ended raF = false → oF.pos = pos ∧ oF.opened = o'.opened ∧ zF = { z with last := some (redact raF), drawn := dF }) →
      Lf H (Post H k l slack code s (Ho, v, (w, N), bk) σ)
        (let x := guess k (i % 3) s.whole (busyOf o ra am z.began ga gd) ev fault σ.starts (redact raF) (redact ra);
          flat (ho k r l slack code secret mac short X) ((fun y => (y.1, { s with
              whole := seat x.2.1 lane i { x.2.2.1 with drawn := dF } now
                (Client.step (cfgV o.cfg) (memV o.mem) (hollow (erP (atV o.pos))) x.1) (redact raF) }, y.2)) <$>
            show' ⟨⟨σ.time, h.users, x.2.2.2⟩, h.objs, h.headers⟩ now (redact raF))
          ({ Ho.saw m s.no (some (redact raF)) now.val dF with count := Function.update Ho.count s.no a'.count },
            v.set m zF, ({ w' with objs := w'.objs.set m oF, headers := w'.headers ++ hdr raF }, N'), bk'))
        (flat (core X false r) ((fun y => ([y], { a' with seats := put a'.seats lane i ⟨yF.1,
            if ended (rust (erA yF.2.2)) then none else some ⟨hollow (erP yF.2.1), rust (erA yF.2.2), writes (erA yF.2.2),
              z.began, now.val, dF, o'.opened⟩⟩ }, σ')) <$>
          match erA yF.2.2 with | .header x => .Header <$> text X.one σ' x | x => pure (rust x)) bk'.2) := by
    intro raF yF oF zF vw ym cs ⟨o₁, o₂, o₃, o₄, o₅, o₆⟩ zk lv'
    obtain ⟨g', hg, lk⟩ := gs (redact raF) h₃ (by
      rcases cs with ⟨rfl, -⟩ | ⟨rfl, x⟩; exacts [.inl rfl, .inr ⟨rfl, _, x⟩])
    have en := ended_view vw
    have yy : ended raF = false → raF = ra' ∧ yF = yb := fun n => cs.resolve_right fun x => by rw [x.1] at n; cases n
    have us : h.users = σ'.users := (congrArg (·.users) g.shared).trans d.grows.same.2.1.symm
    have ne : ∀ j, σ'.users ≤ j → j ≠ s.no := fun j a b => by have := st.num.1; have := d.grows.same.2.1; omega
    dsimp only [busyOf]
    rw [hg]
    refine (land F so e (key := o'.key) (hs := w.headers) (m := m) ?_ (.inl em) sm ?_ ⟨d.whole.1.trans e, d.whole.2.1⟩ (by rfl) ?_ ?_ ?_ ?_ vw
      ?_ ?_ ?_ now (fun y n => (k₃ y).trans (k₁ y n)) fun o' p e u v a b => ?_)
    rotate_right
    · cases (set_eq lw).symm.trans a
      rcases o₆ with q | q <;> rw [q] at b
      exacts [sl _ _ _ _ (h₂ ▸ b), nomatch b]
    · refine ⟨d.grows.keys, d.grows.sess, d.grows.valid, d.grows.reqs, d.grows.same, by simp [d.objs.1],
        fun n a _ => ⟨(set_ne a).trans (by rw [d.objs.1]), set_ne a, set_ne a⟩, fun j a =>
          ⟨fun y hy => d.others y (by omega), Function.update_of_ne a .., Function.update_of_ne a ..⟩, fun j => ?_,
        fun y n => (k₃ y).trans (k₁ y (by rintro rfl; exact n rfl))⟩
      by_cases q : j = o.wallet
      · exact q ▸ d.keeps
      · exact fun _ _ _ y => (d.others j q).symm ▸ y
    · simp only [seat, rust_view vw, ym, lk.1, en.1, ← en.2]
      rcases q : ended raF
      · obtain ⟨rfl, rfl⟩ := yy q
        have := lk.2 (en.1.trans (en.2 ▸ q))
        simp only [this.1, this.2]; rfl
      · rfl
    · funext a j; by_cases q : a = lane ∧ j = i
      · rw [q.1, q.2, put_same, em]
      · rw [put_ne _ _ q]
    · refine ⟨d.grows.same.2.1 ▸ st.num, ⟨st.cfg.1, mo.trans st.cfg.2.1, st.cfg.2.2⟩, by simp, ?_, fun y hy => ?_⟩
      swap
      · by_cases q : y = i % 3
        · subst q; rw [d.wallet.2, sf, Function.update_self, ← ow]; exact ⟨d.wallet.1, rfl⟩
        · rw [d.wallet.2, sf, Function.update_of_ne q]
          dsimp only [Lo.w]
          rw [d.others _ (by omega)]
          exact ⟨((st.wallet y hy).1.grow d.grows :), (st.wallet y hy).2⟩
      have := st.latest
      simp only [Reads, not_or, not_not] at ty'
      simp only [Host.saw, Function.update_self, d.grows.same.1, Lo.host] at this ⊢
      omega
    · refine ⟨oF, _, zF, set_eq lw, set_eq e₂, set_eq e₃, seated_of (yb := yF) ⟨o₁.trans se.cfg, o₂.trans ow, gu'⟩
        (zk.trans se.key) (o₄.trans ym.symm) o₅ vw (by rw [o₃, ym]; exact kd.1) (fun n => ?_) ?_⟩
      · obtain ⟨rfl, rfl⟩ := yy n
        obtain ⟨p₁, p₂, rfl⟩ := lv' n
        rw [← se.cfg, o₃, p₂, ← ow]
        exact ⟨p₁ ▸ h₂, h₄, sn, kd, fun p e ns q x => p₂ ▸ fd p e ns q (h₂ ▸ p₁ ▸ x), su, rfl, rfl, rfl⟩
      · rw [rust_view vw, en.1, ← en.2]
        rcases q : ended raF
        · obtain ⟨rfl, rfl⟩ := yy q
          obtain ⟨p₁, p₂, rfl⟩ := lv' q
          simp only [busyOf, p₁, p₂, h₂]
        · rfl
    · refine ⟨rfl, ⟨d.base.1, d.base.2, d.base.3, d.base.4, d.base.5⟩, ?_, ?_, g.headers, fun j a => ?_⟩
      · rcases σ' with ⟨⟨_, _, _⟩, _, _, _, _⟩; rw [← d.grows.same.1, us]
      · simpa [Host.saw, d.objs.1, Lo.host, Lo.notes, Lo.w] using g.len
      · have := g.unused j (d.grows.same.2.1 ▸ a)
        have n := ne j a
        refine ⟨fun y hy => (d.others y (by omega)).trans (this.1 y hy), ?_⟩
        simpa only [Host.saw, Function.update_of_ne n] using this.2
    · exact congrArg (· ++ hdr raF) d.objs.2
    · rcases cs with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · exact kd.2.1
      · generalize yF.2.2 = a at vw; cases a <;> first | trivial | cases vw
    · rcases cs with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · exact wf
      · intro x q; rw [q] at vw; cases vw
  rw [← d.whole.2.2]
  split
  · rename_i P
    have lv' : ended ra' = false ∧ hdr ra' = [] := by cases ra' <;> first | exact ⟨rfl, rfl⟩ | cases P.2
    obtain ⟨x, m'', ea, em'⟩ := abandon_eq o.cfg hs.ok m' z.began
    erw [Ind.flat_map, Ind.flat_call, cl_start]
    simp only [set_eq lw, f₁.1, enter_eq ea, map_pure, pure_bind, lv'.2, List.append_nil, List.set_set, Option.elim,
      modify_set e₃, modify_set (set_eq e₃), Option.getD_some, Option.isSome_some, if_true]
    exact fin (.Fail .Network) (Client.stop yb.1 .network) _ _ rfl rfl (.inr ⟨rfl, P.2⟩)
      ⟨rfl, f₁.2.2.2, rfl, em'.trans h₁, rfl, .inr rfl⟩ rfl nofun
  · simp only [Ind.flat_pure', pure_bind, modify_set e₃, modify_set (set_eq e₃), List.set_set, Option.getD_some,
      Option.isSome_some, if_true]
    exact fin ra' yb _ _ h₃ rfl (.inl ⟨rfl, rfl⟩) ⟨f₁.1, f₁.2.2.2, rfl, h₁, rfl, .inl rfl⟩ rfl fun n => ⟨rfl, by simp [n], rfl⟩

/-- An object, new or old, before an operation starts. -/
theorem started (F : Fine X mac short H) {x : Lo X} (so : SideOk k l slack code s x σ) (sm : σ.starts < 2 ^ 64)
    {c ah lane i m} (e : s.whole.cfg = some (c, ah)) (f : Frame s.no (· = m) x (Ho, v, (w, N), bk) σ σ 0)
    (hm : s.obj lane i = some m ∨ x.w.objs.length ≤ m) (g : Glob H h (Ho, v, (w, N), bk) σ bk.2)
    (st : Store k l slack code c ah s.no s.whole (Ho, v, (w, N), bk) σ)
    (ha : Has k (completed c) (3 * s.no + i % 3) m (s.whole.seats lane i) (Ho, v, (w, N), bk) σ) {op field origin now}
    (t : Reads slack σ.time ah now ∧ Starts l now) {K : Option machine.Action → Up (rom Q R) Leak _}
    (hK : ∀ next, K (some next) = (fun o => (o.1, { s with
            obj := put s.obj lane i m
            whole := seat s.whole lane i ⟨.idle, .List, none, now, 0, false, []⟩ now
              (Client.start (cfgV (completed c)) (s.whole.seats lane i).mem op.val (bytesV field.val)
                (bytesV origin.val) now.val) next }, o.2)) <$> show' h now next) :
    Lf H (Post H k l slack code s x σ)
      (flat (ho k r l slack code secret mac short X)
        (call (RG := Timed.Ans Leak) (.start m op field origin now, now) >>= K) (Ho, v, (w, N), bk))
      (flat (core X false r) (seated X.one s.whole lane i ⟨.idle, .List, none, now, 0, false, []⟩ now σ
        (Client.start (cfgV (completed c)) (s.whole.seats lane i).mem op.val (bytesV field.val)
          (bytesV origin.val) now.val)) bk.2) := by
  obtain ⟨o, gu, z, e₁, e₂, e₃, se⟩ := ha
  have hs : Setting k o.cfg := se.cfg ▸ (setting st.cfg.2).2.1
  have us : gu.user = s.no := by have := se.no.2; omega
  obtain ⟨⟨⟨pos, ra⟩, m'⟩, ex, h₁, h₂, h₃, h₄⟩ := Un.val_of_spec (start_spec o.cfg hs.ok o.mem op field origin now)
  have kd := Keys.ok_start (N := Bytes) (W := Bytes) (c := cfgV o.cfg) se.holds op.val (bytesV field.val)
    (bytesV origin.val) now.val
  have sn := sane_start (m := memV o.mem) (cur := w.wallets (3 * s.no + i % 3)) hs.ok op.val (bytesV field.val) (bytesV origin.val) now.val
  have nh := fun x => start_ne (c := cfgV o.cfg) (m := memV o.mem) (op := op.val) (f := bytesV field.val)
    (o := bytesV origin.val) (now := now.val) (x := x)
  have ns' := fun p e u v => start_seal (c := cfgV o.cfg) (m := memV o.mem) (op := op.val) (f := bytesV field.val)
    (o := bytesV origin.val) (now := now.val) (p := p) (e := e) (u := u) (v := v)
  have su := Client.sel_start (N := Bytes) (A := Bytes) (W := Bytes) (U := fun t r => (t, r) ∈ σ.chosen) (c := cfgV o.cfg) (m := memV o.mem)
    (op := op.val) (f := bytesV field.val) (og := bytesV origin.val) (now := now.val)
  have lt : Ho.latest gu.user ≤ now.val + slack := by
    have := st.latest; have := t.1.1; rw [us]; change Ho.latest _ ≤ _ at *; omega
  have ns : ¬ (Stale now now ∧ timed false (redact ra) = true) := by unfold Stale; omega
  dsimp only at h₁ h₂ h₃ h₄
  simp only [← se.cfg, se.mem] at hK
  erw [Ind.flat_bind, Ind.flat_call]
  simp only [ho, stack, host, show Ho.objs[m]? = _ from e₂, if_pos (And.intro (show _ ≤ _ ∧ _ < _ from t.2) lt),
    ← se.cfg, se.mem]
  erw [Ind.flat_map, Ind.flat_call]
  rw [sh, stack, er_start, seated_eq _ _ _ _ _ _ h₃]
  simp only [shim]
  erw [Ind.flat_map, Ind.flat_call, cl_start]
  simp only [show w.objs[m]? = _ from e₁, enter_eq ex, map_pure, pure_bind, Option.isSome_some, if_true, saw, Option.elim,
    modify_set e₃, modify_set (set_eq e₃), List.set_set, if_neg ns, hK]
  rw [er_start]
  generalize Client.start (cfgV o.cfg) (memV o.mem) op.val (bytesV field.val) (bytesV origin.val) now.val = yb at *
  have en := ended_view h₃
  have ne : ∀ j, σ.users ≤ j → j ≠ s.no := fun j a b => by have := st.num.1; omega
  refine land F so e (key := o.key) (hs := w.headers) (m := m) ?_ hm sm ?_ ⟨e, rfl⟩ (by rfl) (by rfl) ?_ ?_ ?_ h₃ (by rfl) kd.2.1
    (fun x q => (nh x q).elim) now (fun _ _ => rfl) fun o' p e u v a b => by
      cases (set_eq e₁).symm.trans a; exact (ns' _ _ _ _ (h₂ ▸ b)).elim
  · refine f.trans (T' := (· = m)) (n' := 1) ⟨List.prefix_rfl, List.prefix_rfl, ⟨.refl _, .refl _⟩, fun _ _ => rfl,
      ⟨rfl, rfl, by omega⟩, by simp, fun n a _ => ⟨set_ne a, set_ne a, set_ne a⟩,
      fun j a => ⟨fun _ _ => rfl, rfl, Function.update_of_ne (us ▸ a) ..⟩, fun _ _ _ _ x => x, fun _ _ => rfl⟩ fun _ => .inl
  · simp only [seat, rust_view h₃]; rfl
  · refine ⟨st.num, st.cfg, st.count, ?_, st.wallet⟩
    have := st.latest; have := t.1.2
    simp only [Host.saw, us, Function.update_self, Lo.host] at *
    omega
  · refine ⟨_, _, _, set_eq e₁, set_eq e₂, set_eq e₃, seated_of (yb := yb) ⟨se.cfg, se.no⟩ se.key h₁ rfl h₃ kd.1
      (fun n => ?_) ?_⟩
    · rw [← se.cfg]
      refine ⟨h₂, h₂ ▸ h₄, sn, by simpa [n] using kd, fun p e ns q x => ?_, su, rfl, rfl, rfl⟩
      have := kd.2.2
      rw [← h₂, x] at this
      simpa [n] using List.length_eq_zero_iff.1 this.2.2.2.1.symm
    · rw [rust_view h₃, en.1, ← en.2]
      rcases q : ended ra
      · simp only [busyOf, h₂, q]; rfl
      · rfl
  · refine ⟨rfl, ⟨g.base.1, g.base.2, g.base.3, g.base.4, g.base.5⟩, g.shared, by simpa [Host.saw, Lo.host, Lo.notes, Lo.w] using g.len, g.headers,
      fun j a => ?_⟩
    simpa only [Host.saw, us, Function.update_of_ne (ne j a)] using g.unused j a

theorem get_snoc {α} {L : List α} {y m} (h : m < L.length) : (L ++ [y])[m]? = L[m]? := List.getElem?_append_left h

include F hsec g so sm in
set_option maxHeartbeats 800000 in
theorem begin_rel (lane i op field origin now) : Both' H k l slack code r secret mac short ok
    (.begin lane i op field origin now) s h (Ho, v, (w, N), bk) σ c := by
  obtain rfl : bk.2 = c := g.core'
  have tm : h.time = σ.time := congrArg (·.time) g.shared
  simp only [Both', relay1, simulate]
  rcases e : s.whole.cfg with _ | ⟨c, ah⟩
  · exact .pure (post_same g so _)
  dsimp only
  rw [tm]
  split
  swap; · exact .pure (post_same g so _)
  rename_i t
  have st := so.store _ _ e
  rcases em : s.obj lane i with _ | m
  swap
  · obtain ⟨_, _, e', ha⟩ := so.tabs _ _ _ em
    cases e.symm.trans e'
    simp only [Option.elim, pure_bind]
    exact started F so sm e .refl (.inl em) g st ha t fun _ => rfl
  obtain ⟨ad, hs, cv⟩ := setting st.cfg.2
  have ok₁ : (3 * s.no + i % 3) / 3 < l.stores ∧ c.failures.val ≤ l.failures := ⟨by have := st.num.2; omega, st.cfg.1⟩
  have mm : val machine.memory = some ⟨false, .new _⟩ := rfl
  obtain ⟨l₁, l₂, l₃⟩ := g.len
  dsimp only [Lo.host, Lo.notes, Lo.w] at l₁ l₂ l₃
  simp only [Option.elim, bind_map_left]
  rw [Ind.flat_bind, Ind.flat_call]
  have : ho k r l slack code secret mac short X (.new c (3 * s.no + i % 3), now) (Ho, v, (w, N), bk) = pure (true,
      { Ho with objs := Ho.objs ++ [⟨(3 * s.no + i % 3) / 3, none, 0, false⟩] }, v ++ [⟨bytesV (secret c (3 * s.no + i % 3)).val, none, 0#u64, false⟩],
      ({ w with objs := w.objs ++ [⟨completed c, ⟨false, .new _⟩, ⟨false, .new _⟩, .Idle, none,
        3 * s.no + i % 3, none, []⟩] }, N), bk) := by
    simp only [ho, stack, host, if_pos ok₁]
    erw [Ind.flat_map, Ind.flat_call]
    simp only [sh, stack, shim, ad, Option.elim]
    erw [Ind.flat_map, Ind.flat_call]
    simp only [cl, stack, idealClients, tokenClients, cv, mm, if_pos hs.kind, Comp.pure_def, wrap_pure, renewAll,
      Comp.pure_bind']
    rfl
  rw [this, pure_bind]
  refine started (h := { h with objs := h.objs + 1 }) F so sm e ?_ (.inr l₃.le) ?_ ?_ ?_ t fun _ => rfl
  · exact ⟨List.prefix_rfl, List.prefix_rfl, ⟨.refl _, .refl _⟩,
    fun _ _ => rfl, ⟨rfl, rfl, le_rfl⟩, by simp, fun n _ b => ⟨get_snoc b, get_snoc (l₁ ▸ l₃ ▸ b), get_snoc (l₂ ▸ l₃ ▸ b)⟩,
    fun _ _ => ⟨fun _ _ => rfl, rfl, rfl⟩, fun _ _ _ _ x => x, fun _ _ => rfl⟩
  · exact ⟨rfl, ⟨g.base.1, g.base.2, g.base.3, g.base.4, g.base.5⟩, g.shared, by simp [l₁, l₂, l₃, Lo.host, Lo.notes, Lo.w], g.headers, g.unused⟩
  · exact { st with }
  · exact ⟨_, _, _, by rw [← l₃]; exact List.getElem?_concat_length, by rw [← l₁]; exact List.getElem?_concat_length,
      by rw [← l₂]; exact List.getElem?_concat_length, rfl, ⟨rfl, rfl⟩, by rw [hsec, secret_completed],
      by rw [so.empty _ _ em]; rfl, fun x => absurd rfl x, fun _ => by rw [so.empty _ _ em], fun _ e => by cases e⟩

end Sylvanite.Tok.Ind
