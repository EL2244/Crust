import Gyre.Party.Many.Proof.DeliverDefs
import Gyre.Records.Proof.TypedTools
import Gyre.Party.Bridge.Proof.DeliverLaws
/-! # The translator on fixed tables and fixed coins of signatures, and the claims on single messages -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest)
open Gyre.Records (Seeds Service Book Public)
open Gyre.Records.Typed (In Node Code Record Duty Held Mark Sent drive numbers everyone)
open Gyre.Party.Bridge (Width wd su Seed32 bitsOf bytesOf digestOf digestBytes kept mat Sizes Pub)
open Gyre.Party.Drawn (Wallet)
export Gyre.Party.Bridge (coinsOf Same)
variable [Width] {p : Setup} {κ : Fixed} {K : ℕ} {α β : Type} (gt : (x : In p (primitives p κ K)) → x.Out) (gp : Table) (z : Ring p (primitives p κ K))
  (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (sign : Seed → Seed32)
abbrev TS (p : Setup) (κ : Fixed) (K : ℕ) := Records.Typed.State p (primitives p κ K)
/-- A desk, a typed state, a book, and the coins of signatures, which stay. -/
structure World (p : Setup) (κ : Fixed) (K : ℕ) where
  (d : Desk p) (s : TS p κ K) (b : Book p.N (primitives p κ K)) (R : Book p.N (primitives p κ K) → Bytes → Bytes)
/-- The coins are those of the member on bytes. -/
def World.Fits (w : World p κ K) : Prop := w.R = fun _ => coinsOf sign
/-- The law of translator code. -/
def lawT (_sign : Seed → Seed32) (m : Tr p κ K α) (w : World p κ K) : PMF (((α × Desk p) × TS p κ K) × Book p.N (primitives p κ K)) :=
  lawWith (fixedN gt (detSvc z w.R)) (((m.run w.d).via (onTable κ gp)).serve (Records.Typed.answer enc (mat E) su H E z.public) w.s) w.b
/-- The code gives `a` and leads to `w'`, with no draw. -/
def Gives (m : Tr p κ K α) (w : World p κ K) (a : α) (w' : World p κ K) : Prop :=
  lawT gt gp z H E sign m w = .pure (((a, w'.d), w'.s), w'.b) ∧ w'.R = w.R
variable {gt gp z H E sign} {w w' w'' : World p κ K}
theorem lawT_bind (m : Tr p κ K α) (f : α → Tr p κ K β) (w) : lawT gt gp z H E sign (m >>= f) w =
    (lawT gt gp z H E sign m w).bind fun r => lawT gt gp z H E sign (f r.1.1.1) ⟨r.1.1.2, r.1.2, r.2, w.R⟩ := by
  unfold lawT; rw [st_bind, via_bind, serve_seq, lawWith_seq]
namespace Gives
theorem bind {m : Tr p κ K α} {f : α → Tr p κ K β} {a b} (h : Gives gt gp z H E sign m w a w') (k : Gives gt gp z H E sign (f a) w' b w'') :
    Gives gt gp z H E sign (m >>= f) w b w'' := ⟨by rw [lawT_bind, h.1, PMF.pure_bind, ← h.2]; exact k.1, k.2.trans h.2⟩
theorem pure (a : α) : Gives gt gp z H E sign (Pure.pure a) w a w := ⟨rfl, rfl⟩
theorem map {m : Tr p κ K α} {a} (f : α → β) (h : Gives gt gp z H E sign m w a w') : Gives gt gp z H E sign (f <$> m) w (f a) w' :=
  h.bind (f := fun a => Pure.pure (f a)) (pure (f a))
theorem get : Gives gt gp z H E sign get w w.d w := ⟨rfl, rfl⟩
theorem modify (f) : Gives gt gp z H E sign (modify f) w () { w with d := f w.d } := ⟨rfl, rfl⟩
theorem setShade (y) : Gives gt gp z H E sign (setShade κ K y) w () { w with d := { w.d with shades := w.d.shades.set y.n y } } := ⟨rfl, rfl⟩
theorem move {mv o s' b'} (h : lawC gt z w.R (drive enc (mat E) su H E z.public mv w.s) w.b = .pure ((o, s'), b')) :
    Gives gt gp z H E sign (moveT κ K mv) w o { w with s := s', b := b' } :=
  ⟨(lawWith_seq _ _ _ _).trans ((congrArg (PMF.bind · _) h).trans (PMF.pure_bind _ _)), rfl⟩
theorem ask {y : In p (primitives p κ K)} (h : ∀ n i j e, y ≠ .nonce n i j e) : Gives gt gp z H E sign (askT κ K y) w (gt y) w := by
  refine ⟨(lawWith_seq _ _ _ _).trans ?_, rfl⟩
  have : Records.Typed.answer enc (mat E) su H E z.public (.inl y) w.s = (·, w.s) <$> Records.Typed.ask y := by
    cases y <;> first | rfl | exact absurd rfl (h _ _ _ _)
  rw [this, ← lawC, lawC_calm (o := false) (.map _ (Records.Typed.calm_ask h)), PMF.pure_bind]; rfl
theorem mapM {γ : Type} {f : γ → Tr p κ K α} {v : γ → α} {l : List γ} (h : ∀ a ∈ l, Gives gt gp z H E sign (f a) w (v a) w) :
    Gives gt gp z H E sign (l.mapM f) w (l.map v) w := by
  induction l with
  | nil => exact pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a List.mem_cons_self).bind ((ih fun b hb => h b (List.mem_cons_of_mem _ hb)).bind (pure _))
theorem fresh (x : Label × Bytes) : Gives gt gp z H E sign (fresh κ K x) w (gp.at x.1 x.2) w := by
  unfold Many.fresh Table.at; split_ifs <;> exact ⟨rfl, rfl⟩
theorem hashB {l : Label} (h : l ≠ .dealtKey ∧ l ≠ .spareCoins) (b : Bytes) :
    Gives gt gp z H E sign (hashB κ K wd (l, b)) w ((glued κ wd gt gp).at l b) w := by
  refine (fresh _).bind (get.bind ?_)
  rw [show disclosed w.d l b = none by simp [disclosed, h.1, h.2]]
  dsimp only
  rcases e : decode (p := p) κ K wd (l, b) with _ | y
  · refine (show gp.at l b = _ from ?_) ▸ pure _
    unfold Table.at; split_ifs
    · simp only [glued, e]
    · rfl
  · have he := decode_some e
    have hb : b.length < 2 ^ 64 := by simp only [encode, Option.filter_eq_some_iff, decide_eq_true_eq] at he; exact he.2.2
    rw [show (glued κ wd gt gp).at l b = lift κ K y l (gt y) (gp.at l b) by simp only [Table.at, dif_pos hb, glued, e]]
    exact (ask (by rintro _ _ _ _ rfl; simp [encode, raw] at he)).map fun v => lift κ K y l v (gp.at l b)
theorem dig (k b) : Gives gt gp z H E sign (dig κ K wd k b) w ((seen κ gt gp).digest k b) w := (hashB (by simp) _).map _
end Gives

variable (gt gp z H E sign)
/-- The shade of a member. -/
structure Shaded (fit : Prop) (n : ℕ) (x : Member) (wl : Wallet p) (y : Shade p) (t : TProc p κ K) : Prop where
  who : y.n = n ∧ y.me = x.me ∧ y.party = t.party ∧ y.task = x.task ∧ y.name = digestBytes t.duty.task ∧ y.hello = x.hello.take helloHead ∧
    y.com = t.com ∧ y.next = t.duty.next.com ∧ y.slot = t.slot.val
  same : y.seen = x.seen ∧ y.approved = x.approved ∧
    (y.stored.map fun a => (a.1, a.2.1, a.2.2.1)) = (x.stored.map fun a => (a.1.sharing.name, a.1.sharing.rho, a.1.sharing.t)) ∧
    (fit → y.stored.map (·.2.2.2) = x.stored.map (·.2))
  phase : match x.phase with
    | .hello _ => y.phase = .hello
    | .dealt h .. => y.phase = .dealt h ∧ y.batch = x.batch ∧ y.seed = List.ofFn wl.seed
    | .objected _ _ missing _ test => y.phase = .objected missing test ∧ y.batch = x.batch ∧ y.seed = List.ofFn wl.seed
    | .running r => y.batch = x.batch ∧ y.seed = List.ofFn wl.seed ∧ ∃ u, y.phase = .running u ∧ u.D = r.members ∧ u.locked = r.locked ∧
        u.shown = r.shown ∧ u.vote = r.vote ∧ u.stated = x.stated ∧ u.earlier = x.earlier ∧ u.halted = t.halted ∧
        (∀ a ∈ u.stated, a = (seen κ gt gp).digest 17 u.text ∧ u.text.length = 193) ∧
        (∀ a ∈ u.earlier, a = (seen κ gt gp).digest 17 u.earlierText ∧ u.earlierText.length = 193) ∧
        (t.halted = false → u.view = r.view ∧ (∀ V ∈ t.seen, u.events = V.rest) ∧ ∀ v note k, r.plan = .show v note k → u.own = v)
/-- The texts that were signed in this move are of earlier phases, and their digests are those at the end of the new entries of the log. -/
structure Noted (l₀ : List (Party p × Bytes)) (x : Member) (w : World p κ K) : Prop where
  past : ∀ e ∈ w.d.signed, e.2 = (seen κ gt gp).digest (e.1.headD 0).val e.1.tail ∧ match x.phase with
    | .hello _ => False
    | .dealt .. => e.1.head? = some 14
    | .objected .. => e.1.head? = some 14 ∨ e.1.head? = some 11
    | .running r => e.1.head? = some 14 ∨ e.1.head? = some 11 ∨ ((e.1.head? = some 6 ∨ e.1.head? = some 22) ∧ r.locked ∧ r.plan = .stop)
  apart : w.d.twin = false → (w.d.signed.map (·.2)).Nodup
  log : ∃ l, w.b.signed = l ++ l₀ ∧ (l.map fun e => e.2.drop (e.2.length - 64)).Perm (w.d.signed.map (·.2))
variable (v : Locks p K) (c : Committee) (a : ℕ)
/-- Process `n` in both worlds. -/
structure Here (l₀ : List (Party p × Bytes)) (n : ℕ) (x : Member) (wl : Wallet p) (w : World p κ K) (y : Shade p) (t : TProc p κ K) : Prop where
  ground : Ground gt gp z v w.s.seeds
  slot : Sits z w.s.seeds a t
  shade : w.d.shades[n]? = some y
  proc : w.s.procs[n]? = some t
  base : Base gt gp z.public c a x t
  phased : Phased gt H E (ora κ gt gp v c a wl sign) x wl t
  shaded : Shaded gt gp (w.Fits sign) n x wl y t
  noted : Noted gt gp l₀ x w
/-- The share that a typed process stores at the end of a key generation. -/
def stock (t : TProc p κ K) (name : Digest) (rho : Rho) (u : Vec 6 Fq) (s1 : Vec 5 Fq) : Held p (primitives p κ K) × Vec 5 Fq :=
  (⟨t.party, name, rho, u, t.duty.who, t.duty.purpose, t.duty.committee, name, t.com.Fit⟩, s1)
/-- The duty sends shares from a fit committee to an unfit one. -/
def Breaks (d : Duty p (primitives p κ K)) : Prop := (d.job matches .reshare ..) ∧ d.fit ∧ ¬ d.next.com.Fit
/-- What a message changes beside process `n`. -/
structure Effect (n : ℕ) (x x' : Member) (t : TProc p κ K) (w w' : World p κ K) : Prop where
  desk : w'.d.seeds = w.d.seeds ∧ w'.d.disk = w.d.disk ∧ w'.d.gone = w.d.gone ∧ (w.d.twin → w'.d.twin) ∧
    ∃ y', w'.d.shades = w.d.shades.set n y'
  state : w'.s.seeds = w.s.seeds ∧ w'.s.approved = w.s.approved ∧ ∃ t', w'.s.procs = w.s.procs.set n t' ∧ t'.duty = t.duty
  book : w'.b.shown = w.b.shown
  fixed : x'.task = x.task ∧ x'.me = x.me ∧ x'.link = x.link ∧ x'.seen = x.seen ∧ x'.calls = x.calls ∧ ∀ e ∈ x.log, e ∈ x'.log
  first : w'.s.first = w.s.first ∨ ∃ sid V k, w'.s.first = ⟨t.duty.job, sid, V, k, t.duty.root, Breaks t.duty⟩ :: w.s.first ∧
    x'.batch.sid = digestBytes sid ∧ (if x.task.kind = .reshare then k = 0 ∧ gifted x' ≠ [] else (digestBytes V, k) ∈ x'.log) ∧
    ¬ ∃ m ∈ w.s.first, m.job = t.duty.job ∧ m.sid = sid ∧ m.V = V
  disk : (w'.s.disk = w.s.disk ∧ w'.d.kept = w.d.kept ∧ x'.stored = x.stored) ∨ ∃ name rho u s1, ∃ text : Bytes,
    w'.s.disk = w.s.disk ++ [stock t name rho u s1] ∧ ¬ Stopped x ∧
    w'.d.kept = (5 :: text ++ keyName (seen κ gt gp) rho u, digestBytes name) ::
      (4 :: (List.ofFn rho ++ pack (List.ofFn u)), keyName (seen κ gt gp) rho u) :: w.d.kept ∧ text.length = 128 ∧
    (w'.d.twin = false → ∀ e ∈ w'.d.kept, ∀ e' ∈ w'.d.kept, e.2 = e'.2 → e.1 = e'.1 ∨ (e ∈ w.d.kept ∧ e' ∈ w.d.kept)) ∧
    if Ends rho then ∃ cert, x'.stored = some (⟨⟨rho, u, digestBytes name⟩, x.task.who.name (seen κ gt gp), x.me, wd, s1, x.link⟩, cert)
    else x'.stored = x.stored
  opened : (w'.d.opened = w.d.opened ∧ ∀ r', x'.phase = .running r' → r'.vote = .disclosed → x'.phase = x.phase) ∨
    ∃ r r' y, x.phase = .running r ∧ r.vote = .cast ∧ x'.phase = .running r' ∧ r'.vote = .disclosed ∧ w.d.shades[n]? = some y ∧
      w'.d.opened = (y.seed, x.batch.sid, x.me, (everyone t.com).map fun l => bytesOf (t.out l),
        (everyone t.com).map fun l => bytesOf (t.coins l)) :: w.d.opened
/-- The identity of a member in a delivery. -/
def Owns (id : Identity) (t : TProc p κ K) : Prop := id.sk = (z.id t.party).2
/-- The translator's code gives what the member gives, and the worlds stay related. -/
def Follows (l₀ : List (Party p × Bytes)) (n : ℕ) (x : Member) (wl : Wallet p) (w : World p κ K) (t : TProc p κ K) (left : Reply)
    (m : Tr p κ K (Except Abort Bytes)) : Prop :=
  ∃ o w', Gives gt gp z H E sign m w o w' ∧ (w.Fits sign → Same wl (left.map (·.1)) o) ∧ (o.isOk = left.isOk) ∧
    let x' := match left with | .ok y => y.2 | .error _ => x
    Effect gt gp Ends n x x' t w w' ∧ ∃ y' t', Here gt gp z H E sign v c a l₀ n x' wl w' y' t'
/-- One message to a member that has dealt. -/
def Handles (kind : ℕ) (phase : Phase → Prop) : Prop := ∀ (p : Setup) κ K (gt : (x : In p (primitives p κ K)) → x.Out) gp z H E Ends sign v c a l₀ n x wl w y t id b,
  Coded wd p → Sizes κ → Here gt gp z H E sign v c a l₀ n x wl w y t → Owns z id t → phase x.phase → b.length < 2 ^ 62 →
  Follows gt gp z H E Ends sign v c a l₀ n x wl w t
    (x.handle (ora κ gt gp v c a wl sign) H E Ends (some id) kind b) (handleT κ K wd H E Ends y x.last kind b)
def Tests : Prop := Handles 2 (· matches .dealt ..)
def Answered : Prop := Handles 12 (· matches .objected ..)
def Answers : Prop := Handles 11 (· matches .objected ..)
def Runs : Prop := ∀ kind, Handles kind (· matches .running _)
/-- The share that an opening stores, if any. -/
def storing (t : TProc p κ K) (sid V : Digest) : Plan Fq → List (Held p (primitives p κ K) × Vec 5 Fq)
  | .store rho u s1 => [stock t (gt (.hash (.name sid V (gt (.hash (.key rho u)))))) rho u s1]
  | _ => []
/-- A member that has passed its test, or failed it, or taken an event, enters the node `k`. The typed process has taken the event. -/
def Enters : Prop := ∀ (p : Setup) κ K (gt : (x : In p (primitives p κ K)) → x.Out) gp z H E Ends sign v c a l₀ n (x : Member) wl (w : World p κ K)
  (y : Shade p) t id B D (r : Run) (u : Pub p) k req b i disk₀, Coded wd p → Sizes κ →
  Ground gt gp z v w.s.seeds → Sits z w.s.seeds a t → n < w.d.shades.length → w.s.procs[n]? = some t →
  Base gt gp z.public c a x t → Dealt gt x wl t B → Owns z id t → ¬ Stopped x → Noted gt gp l₀ (x.at' { r with plan := .ask fun _ => .stop }) w →
  Shaded gt gp (w.Fits sign) n (x.at' { r with plan := .stop }) wl { y with phase := .running { u with
    halted := t.halted, view := r.view, events := (t.seen.map (·.rest)).getD [] } } t →
  (req = ⟨[], []⟩ ∨ request b i r.members t.com.f = some req) →
  Holds r t B D → (∀ y, y ∈ x.stated ∨ y ∈ x.earlier → ∃ e ∈ t.said, y = digestBytes e) → r.view.length = 64 → r.vote = .none →
  ((t.halted = true ∧ k = .stop ∧ r.locked = false ∧ (Records.Typed.place su H E t).2 = false) ∨
    ∃ rest V, At H E r t B D rest V ∧ (∀ l ∈ D, l ≠ t.party → (t.keys l).isSome) ∧ Tame k ∧
      marks (code su H E t B ⟨D, rest, V⟩) rest = arrive k r.locked r.shown) →
  (k.settle.1.front.1 = 7 → k.front.1 = 7 ∧ r.locked = true) →
  w.s.disk = disk₀ ++ (t.seen.elim [] fun V => storing gt t B.sid V.V k) →
  let left := x.enter (ora κ gt gp v c a wl sign) E Ends (some id) req r k
  ∃ o w', Gives gt gp z H E sign (enterT κ K wd H E Ends y x.last req 64 u) w o w' ∧ (w.Fits sign → o = left.1) ∧ left.1.head? ≠ some 6 ∧
    Effect gt gp Ends n x left.2 t { w with s := { w.s with disk := disk₀ } } w' ∧ ∃ y' t', Here gt gp z H E sign v c a l₀ n left.2 wl w' y' t'
/-- A signature on one of the last two statements. It ends the delivery, so only the log of signatures is followed. -/
def Attests : Prop := ∀ (p : Setup) κ K (gt : (x : In p (primitives p κ K)) → x.Out) gp z H E sign v c a l₀ n x wl w y t id b,
  Sizes κ → Here gt gp z H E sign v c a l₀ n x wl w y t → Owns z id t →
  ∃ o d' b', Gives gt gp z H E sign (attestT κ K wd y b) w o ⟨d', w.s, b', w.R⟩ ∧
    (w.Fits sign → o = x.attest (ora κ gt gp v c a wl sign) (some id) b) ∧
    d' = { w.d with signed := d'.signed, twin := d'.twin } ∧ (w.d.twin → d'.twin) ∧ b'.shown = w.b.shown ∧
    (d'.twin = false → ∃ l, b'.signed = l ++ l₀ ∧ (l.map fun e => e.2.drop (e.2.length - 64)).Nodup ∧
      ∀ e ∈ l, (e.2.drop (e.2.length - 64)).length = 64)
/-- The first message. The typed process draws keys and coins, and the translator the seed. -/
def Deals : Prop := ∀ (p : Setup) κ K (gt : (x : In p (primitives p κ K)) → x.Out) gp z H E Ends sign v c a l₀ n x wl w y t id b seed,
  Coded wd p → Sizes κ → Here gt gp z H E sign v c a l₀ n x wl w y t → Owns z id t → x.phase = .hello seed → b.length < 2 ^ 62 →
  let left (k : (Fin p.N → Seed32) × (Fin p.N → Seed32) × Seed32) := x.start (ora κ gt gp v c a
    { wl with keys := k.1, coins := k.2.1, seed := k.2.2 } sign) (some id) seed b
  (∃ e, (∀ k, left k = .error e) ∧ Gives gt gp z H E sign (handleT κ K wd H E Ends y x.last 1 b) w (.error e) w) ∨
  ∃ (reply : _ → Bytes) (out : _ → Bytes × Member × World p κ K), lawT gt gp z H E sign (handleT κ K wd H E Ends y x.last 1 b) w =
      (unif _).map (fun k => (((.ok (reply k), (out k).2.2.d), (out k).2.2.s), (out k).2.2.b)) ∧
    ∀ k, left k = .ok ((out k).1, (out k).2.1) ∧ (w.Fits sign → reply k = (out k).1) ∧ (out k).2.2.R = w.R ∧ Effect gt gp Ends n x (out k).2.1 t w (out k).2.2 ∧
      ∃ y' t', Here gt gp z H E sign v c a l₀ n (out k).2.1 { wl with keys := k.1, coins := k.2.1, seed := k.2.2 } (out k).2.2 y' t'
end Gyre.Party.Many
