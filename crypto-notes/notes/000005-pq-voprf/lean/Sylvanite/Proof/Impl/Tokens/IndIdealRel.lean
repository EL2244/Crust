import Sylvanite.Proof.Impl.Tokens.IndIdealLow
import Sylvanite.Proof.Impl.Tokens.IndStep
import Sylvanite.Proof.Math.Tokens.Keyed
/-! The relation between the ideal tokens and the simulator. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model Final.Scheme Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind
open Client (Keys)
variable {Q : Type} {R : Q → Type} {Leak α β α' β' γ : Type} {H : ∀ q, R q}

/-- Under `H` the results can be coupled. -/
def Lf (H : ∀ q, R q) (Φ : α → β → Prop) (c : Comp Q R α) (c' : Comp Q R β) : Prop := Lift Φ 0 (c.eval H) (c'.eval H)

namespace Lf
variable {Φ : α → β → Prop} {Ψ : α' → β' → Prop} {c : Comp Q R α} {c' : Comp Q R β}
theorem pure {a b} (h : Φ a b) : Lf H Φ (pure a) (pure b) := Lift.pure h
theorem bind {f : α → Comp Q R α'} {g : β → Comp Q R β'} (h : Lf H Φ c c') (k : ∀ a b, Φ a b → Lf H Ψ (f a) (g b)) :
    Lf H Ψ (c >>= f) (c' >>= g) := by
  unfold Lf; rw [Comp.eval_bind, Comp.eval_bind]; exact Lift.bind0 h fun a _ b x => k a b x
theorem map {f : α → α'} {g : β → β'} (h : Lf H (fun a b => Ψ (f a) (g b)) c c') : Lf H Ψ (f <$> c) (g <$> c') := by
  unfold Lf; rw [Comp.eval_map, Comp.eval_map]; exact Lift.map_iff h
theorem mono {Ψ : α → β → Prop} (h : Lf H Φ c c') (k : ∀ a b, Φ a b → Ψ a b) : Lf H Ψ c c' := Lift.mono h k le_rfl
theorem same (d : Comp Q R γ) {f : γ → Comp Q R α} {g : γ → Comp Q R β} (k : ∀ x, May H d x → Lf H Φ (f x) (g x)) :
    Lf H Φ (d >>= f) (d >>= g) := by unfold Lf; rw [Comp.eval_bind, Comp.eval_bind]; exact Lift.bind_same _ k
theorem left (d : Comp Q R γ) {f : γ → Comp Q R α} (k : ∀ x, May H d x → Lf H Φ (f x) c') : Lf H Φ (d >>= f) c' := by
  unfold Lf; rw [Comp.eval_bind]; exact Lift.bind_left k
theorem right (d : Comp Q R γ) {g : γ → Comp Q R β} (k : ∀ x, May H d x → Lf H Φ c (g x)) : Lf H Φ c (d >>= g) := by
  unfold Lf; rw [Comp.eval_bind]; exact Lift.bind_right k
theorem givesL {d : Comp Q R γ} {y} (e : Gives H d y) {f : γ → Comp Q R α} (k : Lf H Φ (f y) c') : Lf H Φ (d >>= f) c' :=
  left d fun x m => by rw [May, e] at m; exact (PMF.mem_support_pure_iff ..).1 m ▸ k
theorem givesR {d : Comp Q R γ} {y} (e : Gives H d y) {g : γ → Comp Q R β} (k : Lf H Φ c (g y)) : Lf H Φ c (d >>= g) :=
  right d fun x m => by rw [May, e] at m; exact (PMF.mem_support_pure_iff ..).1 m ▸ k
theorem all (h : ∀ b, May H c' b → ∀ a, Φ a b) : Lf H Φ c c' := Lift.of_forall fun a _ b m => h b m a
end Lf

variable {S : Scheme Q R Leak} (X : S.ClientSim) (k : Kind) (mac : Bytes → Bytes → Comp Q R Bytes)
  (short : Bytes → Comp Q R (Option Bytes))

/-- What the proof needs under `H`. -/
structure Fine (H : ∀ q, R q) : Prop where
  sim : SimLaws X H
  names : X.Names H
  ref : ∀ pk r l ck, May H (S.validate pk (some r)) (l, some ck) → S.cref ck = r
  mac : ∀ k m, ∃ y, Gives H (mac k m) y
  short : ∀ pk, ∃ y, Gives H (short pk) y

def ses (N : Tok.Notes) (valid : List Bytes) (j : ℕ) (r : Bytes) : Prop := N.sess[j]? = some (r, k.outputs) ∧ r ∈ valid

def keyset (N : Tok.Notes) (valid : List Bytes) (chosen : List (ℕ × Bytes)) (key : Option ℕ) : Keys Bytes where
  K r := ∃ i, key = some i ∧ N.keys[i]? = some (some r) ∧ r ∈ valid
  ses := ses k N valid
  U t r := (t, r) ∈ chosen
  Pa t y := ∃ j r, y = be num(digestBytes) j ∧ ses k N valid j r ∧ (t, r) ∈ chosen

/-- The counters, and the keys. -/
structure Base (H : ∀ q, R q) (w : World) (N : Tok.Notes) (b : Back X) (σ : Notes) : Prop where
  loads : w.loads = N.keys.length
  refs : b.1.1 = N.keys
  starts : w.starts = σ.starts ∧ N.sess.length = σ.starts
  valid : σ.valid = N.valid.map Prod.fst
  keys : List.Forall₂ (fun x y => x.1 = y.1 ∧ ∃ l, May H (S.validate x.2 (some x.1)) (l, some y.2)) N.valid b.2.keys

/-- Later notes. -/
structure Grows (N N' : Tok.Notes) (σ σ' : Notes) : Prop where
  keys : N.keys <+: N'.keys
  sess : N.sess <+: N'.sess
  valid : σ.valid ⊆ σ'.valid ∧ σ.chosen ⊆ σ'.chosen
  reqs : ∀ j < N.sess.length, σ'.reqs j = σ.reqs j
  same : σ'.time = σ.time ∧ σ'.users = σ.users ∧ σ'.starts ≤ σ.starts + 1

def Filled (c : accept.Config) (σ : Notes) (o : Obj) : Prop :=
  ∀ p e ns reqs, atV o.pos = .blind p e ns reqs → reqs = o.opened.map fun j => Client.request (cfgV c) p e (σ.reqs j)

/-- An object with the action `ra` under way. -/
structure Going (cur : Bytes) (N : Tok.Notes) (σ : Notes) (o : Obj) (ra : machine.Action) (a : Hide.Act) : Prop where
  view : actionV ra = a.bytes
  live : a.ends = false
  inv : (atV o.pos).Inv (cfgV o.cfg)
  sane : Sane (cfgV o.cfg) cur (atV o.pos) a
  keyed : (keyset k N σ.valid σ.chosen o.key).Ok (cfgV o.cfg) o.opened (memV o.mem, atV o.pos, a)
  filled : Filled o.cfg σ o
  sel : Client.Sel (fun t r => (t, r) ∈ σ.chosen) (atV o.pos)

noncomputable def busyOf (o : Obj) (ra : machine.Action) (a : Hide.Act) (began : U64) (asked : ℕ) (drawn : Bool) : Busy :=
  ⟨hollow (erP (atV o.pos)), redact ra, writes (erA a), began, asked, drawn, o.opened⟩

structure Seated [Secrets] (c : accept.Config) (no : ℕ) (cur : Bytes) (N : Tok.Notes) (σ : Notes) (o : Obj) (g : Guest) (z : Note)
    (s : Seat) : Prop where
  cfg : o.cfg = c
  no : o.wallet = no ∧ g.user = no / 3
  key : z.key = bytesV (secret c g.user).val
  mem : s.mem = memV o.mem
  holds : (keyset k N σ.valid σ.chosen o.key).Holds (memV o.mem)
  idle : o.todo = none → s.busy = none
  busy : ∀ ra, o.todo = some ra → ∃ a, Going k cur N σ o ra a ∧ g.last = some (redact ra) ∧ z.last = some (redact ra) ∧
    z.drawn = g.drawn ∧ s.busy = some (busyOf o ra a z.began g.asked g.drawn)

/-- The wallet is readable, and its tokens come from sessions under keys selected for their ends. -/
def Wallet (N : Tok.Notes) (σ : Notes) (cur : Bytes) : Prop :=
  Stocked cur ∧ ∀ w, Client.decWallet cur = some w → ∀ x ∈ w.held, (keyset k N σ.valid σ.chosen none).Cr x

structure Setting (c : accept.Config) : Prop where
  ok : Client.ConfigOk (cfgV c)
  kind : kindV c.kind = k

variable {X k} {N N' : Tok.Notes} {σ σ' : Notes}

theorem Grows.refl : Grows N N σ σ := ⟨List.prefix_rfl, List.prefix_rfl, ⟨.refl _, .refl _⟩, fun _ _ => rfl, rfl, rfl, by omega⟩

theorem get_prefix {l l' : List α} (h : l <+: l') {i : ℕ} {x} (e : l[i]? = some x) : l'[i]? = some x := by
  obtain ⟨t, rfl⟩ := h; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]

theorem Grows.ses (g : Grows N N' σ σ') (j r) (h : ses k N σ.valid j r) : ses k N' σ'.valid j r :=
  ⟨get_prefix g.sess h.1, g.valid.1 h.2⟩
theorem Grows.pa (g : Grows N N' σ σ') {x y} (i z) (h : (keyset k N σ.valid σ.chosen x).Pa i z) : (keyset k N' σ'.valid σ'.chosen y).Pa i z :=
  let ⟨j, r, a, b, c⟩ := h; ⟨j, r, a, g.ses j r b, g.valid.2 c⟩
theorem Grows.key (g : Grows N N' σ σ') {x} (r) (h : (keyset k N σ.valid σ.chosen x).K r) : (keyset k N' σ'.valid σ'.chosen x).K r :=
  let ⟨i, a, b, c⟩ := h; ⟨i, a, get_prefix g.keys b, g.valid.1 c⟩

theorem Wallet.grow {cur} (h : Wallet k N σ cur) (g : Grows N N' σ σ') : Wallet k N' σ' cur :=
  ⟨h.1, fun w e x m => g.pa _ _ (h.2 w e x m)⟩

theorem Seated.grow [Secrets] {c no cur cur' o g z s} (h : Seated k c no cur N σ o g z s) (gr : Grows N N' σ σ')
    (hc : ∀ c p a, Sane c cur p a → Sane c cur' p a) : Seated k c no cur' N' σ' o g z s :=
  { h with
    holds := fun n => gr.key _ (h.holds n)
    busy := fun ra e => by
      obtain ⟨a, go, r⟩ := h.busy ra e
      refine ⟨a, { go with sane := hc _ _ _ go.sane, keyed := go.keyed.mono (fun _ => gr.key _) gr.ses gr.pa
                           filled := fun p e ns reqs q => ?_, sel := go.sel.mono fun _ _ x => gr.valid.2 x }, r⟩
      rw [go.filled p e ns reqs q]
      refine List.map_congr_left fun j hj => ?_
      have := go.keyed.2.2
      rw [q] at this
      rw [gr.reqs j (List.getElem?_eq_some_iff.1 (this.2.2.2.2 j hj).1).1] }

/-! ### The model -/
section model
open Client
variable {c : Config L} {m : Memory} {cur : Bytes} {p : BPos} {a : Hide.Act}

theorem key_ne (e : Entry) (h : L.entryOk e = true) : e.key ≠ [] := by
  intro n
  simp only [lib, Dir.entryOk, n] at h
  split at h <;> simp at h

theorem typed_eq (h : Sane c cur p a) (e : a.ends = false) (ev : BEvent) : ev.typed p =
    match (generalizing := false) a with | .readW => ev.wallet | .random _ => ev.nonces | _ => ev.plain := by
  cases h <;> first | rfl | (exfalso; simp_all; done) | (cases a <;> first | rfl | (exfalso; simp_all [Pub.Ext]))

theorem header_from {N A W} {p : At L N A} {ev : Event N A W} {x} (h : (step c m p ev).2.2 = .header x) :
    p = .takeSwap x ∨ ∃ t n, p = .refundRead t (.show x) n ∨ p = .refundSwap t (.show x) n := by
  have fin : ∀ {e : End N A}, (finish m e : Next L N A W).2.2 = .header x → e = .show x := fun {e} h => by
    cases e <;> cases h; rfl
  cases p <;> simp only [Client.step, orStop, orRefund, retry, refund, keyGet, haveKey, blinded, listed, needKey] at h
  case takeSwap =>
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; exact .inl rfl)
  case takeRead =>
    split at h
    · cases h
    · generalize (Client.pick c.kind.value _ _).1 = y at h; cases y <;> cases h
  case refundRead => split at h; exacts [.inr ⟨_, _, .inl (by rw [fin h])⟩, nomatch h]
  case refundSwap =>
    repeat' split at h
    all_goals first | exact .inr ⟨_, _, .inr (by rw [fin h])⟩ | cases h
  case addRead => generalize add = f at h; split at h <;> cases h
  all_goals
    repeat' split at h
    all_goals simp only [stop, reduceCtorEq] at h

theorem start_ne {op f o now x} : (start c m op f o now : BNext).2.2 ≠ .header x := fun h => by
  simp only [start, stop] at h
  repeat' split at h
  all_goals cases h

theorem cred_wf (y : record.Held) : ((credV y).inp.token (credV y).auth).WF :=
  ⟨y.token.kind.hBounds, by simp [Cl.credV, credOf, tokenV, Inp.token], by simp [Cl.credV, credOf, tokenV, Inp.token],
    by simp [Cl.credV, credOf, tokenV, Inp.token], by simp [Cl.credV, credOf, tokenV, Inp.token]⟩

theorem header_wf {pos : machine.At} {ev : Hide.Ev} {x} (h : (step c m (atV pos) ev).2.2 = .header x) :
    (x.inp.token x.auth).WF := by
  rcases header_from h with e | ⟨t, n, e | e⟩ <;> cases pos <;> simp only [atV, reduceCtorEq] at e
  · exact At.takeSwap.inj e ▸ cred_wf _
  all_goals
    rename_i z _
    cases z <;> simp only [endV, At.refundRead.injEq, At.refundSwap.injEq, reduceCtorEq, End.show.injEq, false_and,
      and_false] at e
    exact e.2.1 ▸ cred_wf _

theorem ended_view {r : machine.Action} (h : actionV r = a.bytes) : ended (redact r) = a.ends ∧ ended r = a.ends := by
  cases r <;> cases a <;> first | exact ⟨rfl, rfl⟩ | cases h | skip
  all_goals simp only [redact]; split <;> exact ⟨rfl, rfl⟩

/-- The steps differ in nothing that a seat keeps, if the next action is `next`. -/
def Like (next : machine.Action) (y y' : Next L Unit Unit Stock) : Prop :=
  y'.1 = y.1 ∧ (ended next = false → hollow y'.2.1 = hollow y.2.1 ∧ writes y'.2.2 = writes y.2.2)

theorem like_same (next) (e : Ev) : Like next (step c m (erP p) e) (step c m (hollow (erP p)) e) :=
  ⟨(hollow_step ..).1, fun _ => (hollow_step ..).2⟩

/-- The guess from the next action is as good as `e`, if `g` is wherever the step neither fails nor fetches. -/
theorem like_veiled (v : Veiled p) {e : Hide.Ev} {g : Ev} {r next : machine.Action}
    (hr : actionV r = (step c m p e).2.2.bytes)
    (hn : next = redact r ∨ next = .Fail .Network ∧ ∃ d, timed d (redact r) = true)
    (hg : (∀ x, (step c m p e).2.2 ≠ .fail x) → (∀ u l, (step c m p e).2.2 ≠ .get u l) →
      ∀ n, Like n (step c m (erP p) (erE e)) (step c m (erP p) g)) :
    Like next (step c m (erP p) (erE e)) (step c m (hollow (erP p)) (orNext next g)) := by
  have tr : ∀ {e'}, Like next (step c m (erP p) (erE e)) (step c m (erP p) e') →
      Like next (step c m (erP p) (erE e)) (step c m (hollow (erP p)) e') := fun {e'} x =>
    have y := hollow_step (c := c) (m := m) (erP p) e'
    ⟨y.1.trans x.1, fun n => ⟨y.2.1.trans (x.2 n).1, y.2.2.trans (x.2 n).2⟩⟩
  have re : ∀ {x}, step c m p e = step c m p (.failed x) → Like next (step c m (erP p) (erE e)) (step c m (erP p) (.failed x)) :=
    fun {x} q => by rw [er_step, q, ← er_step]; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  have vs := veiled_step (c := c) (m := m) (e := e) v
  refine tr ?_
  rcases hn with rfl | ⟨rfl, d, t⟩
  · generalize q : (step c m p e).2.2 = a at hr hg
    cases r <;> cases a <;> first | cases hr | skip
    case Fail.fail.refl => exact re (vs.1 _ q)
    case Get.get.refl => exact re (vs.2 _ _ q)
    all_goals first | exact hg nofun nofun _ | (simp only [redact]; split <;> exact hg nofun nofun _)
  · refine ⟨?_, nofun⟩
    rw [er_step, orNext]
    have t' : ∀ x, x = (step c m p e).2.2 → (∃ o n, x = .swap 3 o n) ∨ ∃ u f b l, x = .post u f b l := by
      rintro a rfl
      generalize (step c m p e).2.2 = a at hr
      cases r <;> cases a <;> first | cases hr | skip
      all_goals first | exact .inr ⟨_, _, _, _, rfl⟩ | (cases t; done) | skip
      all_goals
        simp only [redact] at t
        split at t <;> simp only [timed, decide_eq_true_eq] at t
      all_goals first | exact .inl ⟨_, _, by rw [t.1]; rfl⟩ | (obtain ⟨rfl, -⟩ := t; first | contradiction | cases hr)
    have t := t' _ rfl
    have : (step c m p e).1 = m := by
      revert t
      cases p <;> try exact v.elim
      all_goals
        simp only [Client.step, orStop, haveKey, keyGet, blinded, stop]
        repeat' split
        all_goals first | exact fun _ => rfl | simp
    refine .trans ?_ this.symm
    cases p <;> first | rfl | exact v.elim
end model

end Sylvanite.Tok.Ind
