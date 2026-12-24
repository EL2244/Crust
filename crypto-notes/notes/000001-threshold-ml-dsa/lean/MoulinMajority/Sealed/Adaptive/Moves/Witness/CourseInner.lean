import MoulinMajority.Sealed.Adaptive.Moves.Witness.Script
import MoulinMajority.Sealed.Witness.Late
/-! # The inner steps of a key run along its script, on the static types -/
noncomputable section
namespace MoulinMajority.Witness.KeyRuns
open Classical Finset Common Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Sessions (Mac Memory Need Batch Phase hear send)
open MoulinMajority.Linking (passAt Follows Fields Picks Tidy)
open MoulinMajority.Sealed.OnBytes (Proc faceOf faceAt lastEntry)
open MoulinMajority.Sealed.OnBytes.Moves (entered onward asking dealt replied confirmed)
open MoulinMajority.Sealed.Seen (eval_send)
variable {G : Setup} {α β : Type}

theorem eval_hear {O Q : Type} {R : Q → Type} (n : (x : Need G) → x.Ans) (t late) (a : Run G O O Q R β) {r handed tags k s b} (hw : a.wait = some k)
    (hl : a.log.head? = some (s, b)) (l) (e : l = if s.spread then handed false else r.list) (own : s.lists → l a.party = b.entry a.party)
    (ok : ∀ j ∈ s.echo.erase a.party, n (.check t j late a.transcript.past (l j) (tags j)) = true) : eval n (hear t late a r handed tags) = some (.inr (k r l)) := by
  unfold hear; rw [hw, hl]; dsimp only
  rw [eval_bind, eval_each, eval_pure, ← e, if_neg (fun u => u.2 (own u.1)), filter_eq_empty_iff.2 fun j m u => by
    have := ok j m; simp only [eval_call] at u; rw [this] at u; cases u]
  rfl
/-- The first share that the steps l store. -/
def firstOf (own : OutputShares) (l : List Ask) : Option (KeyInfo × Vals) := (stores l).head?.map fun y => (y.1, y.2 own)
theorem eval_asking (n : (x : Need G) → x.Ans) (own) (p : PostCommit G β) {A s k} (h : servedLog (fun z => n (.ora z)) p = (A, .send s k)) :
    eval n ((asking own p).via fun z => call (Need.ora z)) = (.send s k, firstOf own A) := by
  rw [eval_via]
  induction p generalizing A with
  | ask x f ih =>
    cases x with
    | store key sh =>
      obtain ⟨rfl, e⟩ := Prod.mk.inj h
      rw [asking, eval_map, ih _ (Prod.ext rfl e)]; rfl
    | spend => cases (Prod.mk.inj h).2
    | offsets => cases (Prod.mk.inj h).2
    | matrix => obtain ⟨rfl, e⟩ := Prod.mk.inj h; exact (eval_bind ..).trans (ih _ (A := (servedLog _ (f _)).1) (Prod.ext rfl e))
    | weights => obtain ⟨rfl, e⟩ := Prod.mk.inj h; exact (eval_bind ..).trans (ih _ (A := (servedLog _ (f _)).1) (Prod.ext rfl e))
    | report => obtain ⟨rfl, e⟩ := Prod.mk.inj h; exact (eval_bind ..).trans (ih _ (A := (servedLog _ (f _)).1) (Prod.ext rfl e))
  | send => cases h; rfl
  | done => cases (Prod.mk.inj h).2
  | fail => cases (Prod.mk.inj h).2
theorem eval_onward (n : (x : Need G) → x.Ans) (t) (m : Memory G) (a : Phase G) {p A s k} (h : servedLog (fun z => n (.ora z)) p = (A, .send s k)) :
    ∃ y, eval n (onward t m a p) = ((.sent (s.body a.own), y),
      { m with phases := update m.phases 0 (some { a with wait := some k, log := (s, s.body a.own) :: a.log }) }, firstOf a.own A) := by
  rw [onward, eval_bind, eval_asking n _ _ h, eval_bind]
  dsimp only
  rw [eval_send]; exact ⟨_, rfl⟩
theorem follows_served {ok call fin g} {p : PostCommit G β} {past live A s k} (h : Follows ok call Picks fin p past live) (e : servedLog g p = (A, .send s k)) :
    Follows ok call Picks fin (.send s k) past live := by
  induction p generalizing A with
  | ask x f ih =>
    cases x with
    | spend => cases (Prod.mk.inj e).2
    | offsets => cases (Prod.mk.inj e).2
    | _ => exact ih _ (h.2 _ trivial) (Prod.ext rfl (Prod.mk.inj e).2)
  | send => cases e; exact h
  | done => cases (Prod.mk.inj e).2
  | fail => cases (Prod.mk.inj e).2

/-! ## The fields with tags -/
def echoAt (t : Task G) (d : ℕ) : Finset (Party G) := ((at' t d).find? Linking.Field.Tags).elim ∅ fun f => (f.senders t).toFinset
def entryOf (t : Task G) (d : ℕ) (b : Party G → Message G) (i j : Party G) : Vals :=
  if (at' t d).any (· matches .batched ..) then handOf t (at' t d) b i false j else listOf t (at' t d) b j
/-- A round has no field with tags, an echo, or a batched opening alone. -/
def Simple (t : Task G) (F : List (Field G)) : Prop := F.find? Linking.Field.Tags = none ∨ (∃ n a b x y, F = [.echo n a b x y] ∨ ∃ s z, F = [.sum s z, .echo n a b x y]) ∨
  t.receivers = ∅ ∧ ∃ n x, F = [.batched n x]
theorem simple_keygen (ρ d) : Simple (G := G) (.keygen ρ) (at' (.keygen ρ) d) := by
  by_cases h : d < 28
  · interval_cases d <;> first | exact .inl rfl | exact .inr (.inl ⟨_, _, _, _, _, .inl rfl⟩) | exact .inr (.inl ⟨_, _, _, _, _, .inr ⟨_, _, rfl⟩⟩) | exact .inr (.inr ⟨rfl, _, _, rfl⟩)
  · rw [at', List.getD_eq_default _ _ (show 28 ≤ d by omega)]; exact .inl rfl
theorem simple_reshare (S key ρ d) : Simple (G := G) (.reshare S key ρ) (at' (.reshare S key ρ) d) := by
  by_cases h : d < 7
  · interval_cases d <;> first | exact .inl rfl | exact .inr (.inl ⟨_, _, _, _, _, .inl rfl⟩)
  · rw [at', List.getD_eq_default _ _ (show 7 ≤ d by omega)]; exact .inl rfl
theorem shaped_echo {O : Type} {t : Task G} {j d tidy} {s : Outgoing G O} (hk : t.slots = 0) (sm : Simple t (at' t d)) (h : Linking.Shaped t j tidy (at' t d) s) :
    s.echo = echoAt t d ∧ (s.echo ≠ ∅ → s.spread = (at' t d).any (· matches .batched ..)) := by
  unfold echoAt
  rcases sm with e | ⟨n, a, b, x, y, e | ⟨_, _, e⟩⟩ | ⟨-, n, x, e⟩
  · unfold Linking.Shaped at h; rw [e] at h ⊢; exact ⟨h, fun u => (u h).elim⟩
  all_goals rw [e] at h ⊢; exact ⟨h.1.trans (Linking.echoOf_plain hk ..), fun _ => h.2.1⟩
theorem shaped_entry {O : Type} {t : Task G} {i j d tidy} {s : Outgoing G O} {o} {b : Party G → Message G} (sm : Simple t (at' t d)) (h : Linking.Shaped t j tidy (at' t d) s) (ho : tidy o)
    (hb : b j = s.body o) (mj : j ∈ echoAt t d) (mi : i ∈ act t) (ne : i ≠ j) : entryOf t d b i j = (b j).entry i := by
  unfold echoAt at mj; unfold entryOf
  rcases sm with e | ⟨n, a, c, x, y, e⟩ | ⟨r, n, x, e⟩
  · rw [e] at mj; cases mj
  · have fd : (at' t d).find? Linking.Field.Tags = some (.echo n a c x y) := by rcases e with e | ⟨_, _, e⟩ <;> rw [e] <;> rfl
    rw [fd] at mj
    have mj : j ∈ a := List.mem_toFinset.1 mj
    have ls : listed t (at' t d) j = some (.echo n a c x y) := by rcases e with e | ⟨_, _, e⟩ <;> rw [e] <;> simp [listed, Field.senders, mj]
    unfold Linking.Shaped at h; rw [fd] at h
    have v := h.2.2 o i ho mj
    rw [h.2.1, if_neg (by simp)] at v
    rw [if_neg (by rcases e with e | ⟨_, _, e⟩ <;> rw [e] <;> simp), listOf, ls, hb, v]; rfl
  · rw [e] at mj h ⊢
    have mj : j ∈ t.partyList := List.mem_toFinset.1 mj
    have v := h.2.2 o i ho mj
    rw [h.2.1, if_pos (by simp)] at v
    have mi : i ∈ t.partyList := by rw [act, r, union_empty] at mi; exact (mem_sort _).2 mi
    rw [if_pos (by simp), handOf, if_neg ne.symm, List.find?_cons_of_pos (by simp [Field.sources, Field.senders, Field.targets, mj, List.mem_erase_of_ne ne, mi]), hb, v]
    simp [← v]

/-! ## The memory along a script -/
structure Sc (G : Setup) where
  (t : Task G) (T : Table G) (B : ℕ → Party G → Message G) (rid : Dig) (g : Oracles) (v : Party G → Vals) (key : KeyInfo) (u : Party G → Vals) (κ : Party G → PrepResult G)
  (p : ℕ → Party G → PreCommit G (PrepResult G)) (own : Party G → OutputShares) (A : ℕ → Party G → List Ask) (q : ℕ → Party G → PostCommit G (Option ReadyBatch)) (N : Party G → ℕ) (sto : ℕ)
variable (S : Sc G)
structure Sc.Ok : Prop where
  (script : Script S.t S.T S.B S.rid S.g S.v S.key S.u S.κ S.p S.own S.A S.q S.N S.sto) (ok : S.t.Ok) (slots : S.t.slots = 0) (long : 3 ≤ passAt S.t) (zero : S.sto ≠ 0)
  (simple : ∀ d, Simple S.t (at' S.t d)) (blank : Fits S.t (at' S.t 0) (S.B 0) {})
/-- The run b of party j has taken n replies and has sent its next message. -/
structure Flying {H O Q : Type} {R : Q → Type} (n : ℕ) (j : Party G) (b : Run G H O Q R β) (s : Outgoing G O) (k) : Prop where
  (party : b.party = j) (task : b.transcript.task = S.t) (len : b.transcript.past.length = n) (quiet : ∀ r ∈ b.transcript.past, r.request.1 = [])
  (wait : b.wait = some k) (head : b.log.head? = some (s, S.B n j))
def Shapes (j : Party G) (p : PreCommit G (PrepResult G)) (past : List (Broadcast G)) : Prop :=
  ∃ fin live, Follows (MoulinMajority.Linking.Keep.okEarly S.t j) (fun _ => True) (fun _ _ => True) fin p past live
def Early (n : ℕ) (j : Party G) (m : Memory G) : Prop := ∃ b s k, m = { batch := some b } ∧ Flying S n j b s k ∧ S.p n j = .send s k ∧
  Has S.t S.T S.B n j b.own ∧ b.own.dither = 0 ∧ s.body b.own = S.B n j ∧ Shapes S j (.send s k) b.transcript.past
def Late (n : ℕ) (j : Party G) (m : Memory G) : Prop := ∃ b s k live, m.batch.isSome ∧ m.phases 0 = some b ∧ Flying S (passAt S.t + n) j b s k ∧ S.q n j = .send s k ∧ b.own = S.own j ∧
  s.body (S.own j) = S.B (passAt S.t + n) j ∧ Follows (Fields S.t j) (fun _ => True) Picks (fun _ _ => True) (.send s k) b.transcript.past live
/-- The memory after n replies. -/
def Holds (n : ℕ) (j : Party G) (m : Memory G) : Prop := j ∈ act S.t ∧ if n < passAt S.t then Early S n j m else Late S (n - passAt S.t) j m
variable {S} {j : Party G} {n : ℕ} {m : Memory G} {g : (x : Need G) → x.Ans}
theorem Shapes.next {s k past} (h : Shapes S j (.send s k) past) (r l) : Shapes S j (k r l) (r :: past) := let ⟨f, _, h⟩ := h; ⟨f, _, h.2 r l⟩
theorem Holds.shows (ok : S.Ok) (h : Holds S n j m) : m.batch.isSome ∧ (∀ p : Proc G, p.memory = m → p.waits) ∧ lastEntry j m = (S.B n j).entry j ∧
    (faceOf m 0).task = S.t ∧ (faceOf m 0).past.length = n ∧ (∀ r ∈ (faceOf m 0).past, r.request.1 = []) ∧ (faceOf m 0).echo = echoAt S.t n ∧
    ∀ i ∈ act S.t, j ∈ echoAt S.t n → i ≠ j → entryOf S.t n (S.B n) i j = (S.B n j).entry i := by
  obtain ⟨hj, h⟩ := h
  split_ifs at h with c
  · obtain ⟨b, s, k, rfl, fl, -, -, -, bd, _, _, w⟩ := h
    have sh : Linking.Shaped S.t j (fun _ => True) (at' S.t n) s := fl.len ▸ w.1.2.1
    refine ⟨rfl, fun p e => by simp [Proc.waits, e, fl.wait], by simp [lastEntry, fl.head], ?_⟩
    simp only [faceOf, if_true, faceAt, fl.head]
    exact ⟨fl.task, fl.len, fl.quiet, (shaped_echo ok.slots (ok.simple n) sh).1, fun i mi mj ne => shaped_entry (ok.simple n) sh trivial bd.symm mj mi ne⟩
  · obtain ⟨b, s, k, _, bt, ph, fl, -, -, bd, w⟩ := h
    rw [show passAt S.t + (n - passAt S.t) = n by omega] at fl bd
    have sh : Linking.Shaped S.t j Tidy (at' S.t n) s := fl.len ▸ w.1
    refine ⟨bt, fun p e => by simp [Proc.waits, e, ph, fl.wait], by simp [lastEntry, ph, fl.head], ?_⟩
    simp only [faceOf, ph, faceAt, fl.head]
    exact ⟨fl.task, fl.len, fl.quiet, (shaped_echo ok.slots (ok.simple n) sh).1, fun i mi mj ne => shaped_entry (ok.simple n) sh (ok.script.tidy j hj) bd.symm mj mi ne⟩
/-- Round 2. -/
theorem dealt_at (ok : S.Ok) (hj : j ∈ act S.t) (hT : ∀ i out, g (.stream S.t i out) = if out then S.T j i else S.T i j) :
    ∃ y m, eval g (dealt j S.t) = ((.sent (S.B 1 j), y), m) ∧ Holds S 1 j m := by
  have long := ok.long
  obtain ⟨s₀, k₀, e₀, -, -, -, nx⟩ := ok.script.early 0 (by omega) j hj
  obtain ⟨s, k, e, -, bd, -⟩ := ok.script.early 1 (by omega) j hj
  have one : k₀ {} 0 = .send s k := (nx {} ok.blank).trans e
  have sh : Shapes S j (.send s k) [{}] := by
    have : Shapes S j (S.t.plan.party S.t j) [] := ⟨_, 0, (MoulinMajority.Linking.Core.member_shape ok.ok hj).follows⟩
    rw [← ok.script.first, e₀] at this; exact one ▸ this.next {} 0
  have has : Has S.t S.T S.B 1 j ⟨fun i => (S.T j i, S.T i j), 0, 0⟩ := ⟨fun _ => rfl, fun u => by omega⟩
  unfold dealt
  rw [eval_bind, ← ok.script.first, e₀]
  dsimp only
  generalize hk : eval g (each G.n _) = ks
  obtain rfl : ks = fun i => (S.T j i, S.T i j) := by
    rw [← hk, eval_each]; funext i; rw [eval_bind, eval_bind, eval_pure, eval_call, eval_call, hT, hT]; rfl
  rw [one, eval_bind, eval_send, eval_pure]
  dsimp only
  rw [bd _ has]
  exact ⟨_, _, rfl, hj, (if_pos (by omega)).mpr ⟨_, s, k, rfl, ⟨rfl, rfl, rfl, by simp, rfl, rfl⟩, e, has, rfl, bd _ has, sh⟩⟩
theorem first_of {A : List Ask} {c : Prop} [Decidable c] {key own w} (h : if c then ∃ sh, stores A = [(key, sh)] ∧ sh own = w else stores A = []) :
    firstOf own A = if c then some (key, w) else none := by
  unfold firstOf; split_ifs at h ⊢
  · obtain ⟨sh, e, rfl⟩ := h; rw [e]; rfl
  · rw [h]; rfl
theorem passes {O : Type} {s : Outgoing G O} {tidy late past} {τ : Party G → Mac} {r : Broadcast G} (ok : S.Ok) (sh : Linking.Shaped S.t j tidy (at' S.t n) s) (fit : Fits S.t (at' S.t n) (S.B n) r)
    (check : ∀ i ∈ (echoAt S.t n).erase j, ∀ late past, g (.check S.t i late past (entryOf S.t n (S.B n) j i) (τ i)) = true) :
    ∀ i ∈ s.echo.erase j, g (.check S.t i late past ((if s.spread then handOf S.t (at' S.t n) (S.B n) j false else r.list) i) (τ i)) = true := fun i u => by
  obtain ⟨a, b⟩ := shaped_echo ok.slots (ok.simple n) sh
  have := check i (a ▸ u) late past
  rwa [entryOf, ← b (ne_empty_of_mem (mem_of_mem_erase u)), ← fit.2.1, ← ite_apply] at this
/-- A later reply, whose tags pass. -/
theorem replied_at (ok : S.Ok) (ora : ∀ z, g (.ora z) = S.g z) (h1 : 1 ≤ n) (hn : n < passAt S.t + S.N j) (h : Holds S n j m) {r : Broadcast G} {τ}
    (fit : Fits S.t (at' S.t n) (S.B n) r) (rq : r.request.1 = [])
    (check : ∀ i ∈ (echoAt S.t n).erase j, ∀ late past, g (.check S.t i late past (entryOf S.t n (S.B n) j i) (τ i)) = true) :
    ∃ y m', eval g (replied j S.t m (S.v j) S.rid 0 r (handOf S.t (at' S.t n) (S.B n) j) τ) =
      ((.sent (S.B (n + 1) j), y), m', if n + 1 = passAt S.t + S.sto then some (S.key, S.u j) else none) ∧ Holds S (n + 1) j m' := by
  have go : (fun z => g (.ora z)) = S.g := funext ora
  have more {past : List (Broadcast G)} (q : ∀ x ∈ past, x.request.1 = []) : ∀ x ∈ r :: past, x.request.1 = [] := fun x u =>
    (List.mem_cons.1 u).elim (fun e => by rw [e, rq]) (q x)
  have sto := ok.zero
  obtain ⟨hj, h⟩ := h
  split_ifs at h with c
  · obtain ⟨b, s, k, rfl, fl, e, has, d0, -, sh⟩ := h
    obtain ⟨s', k', e', sp, -, ls, nx⟩ := ok.script.early n c j hj
    cases e.symm.trans e'
    replace nx := nx r fit
    have hr := eval_hear g S.t false b (r := r) (handed := handOf S.t (at' S.t n) (S.B n) j) (tags := τ) fl.wait fl.head r.list (by rw [sp]; rfl)
      (fun u => by rw [fl.party, fit.2.1, ls u]) fun i u => by
        rw [fl.party] at u
        obtain ⟨_, _, w⟩ := sh
        have := passes (late := false) (past := b.transcript.past) ok (fl.len ▸ w.1.2.1) fit check i u
        rwa [sp, if_neg (by simp)] at this
    let b' : Batch G := { b with transcript := ⟨S.t, r :: b.transcript.past⟩, wait := none,
                                 own := ⟨b.own.streams, S.t.receives b.transcript.past.length b.own.received (handOf S.t (at' S.t n) (S.B n) j), b.own.dither⟩ }
    have own : b'.own = ownOf S.t S.T S.B j := by
      show PartyState.mk _ (if S.t.slots = 0 then _ else _) _ = _
      rw [if_pos ok.slots, fl.len, has.1 h1, d0]
      split_ifs with u
      · subst u; rfl
      · rw [has.2 (by omega)]; rfl
    have z : eval g (replied j S.t { batch := some b } (S.v j) S.rid 0 r (handOf S.t (at' S.t n) (S.B n) j) τ) = eval g (match k r r.list with
        | .done κ => entered j S.t { batch := some b } (S.v j) S.rid 0 b' κ
        | p => (fun y => (y.1, { batch := some y.2 }, none)) <$> send S.t false b' p) := by
      simp only [replied]; rw [eval_bind, hr]; dsimp only; generalize k r r.list = p; cases p <;> rfl
    rw [z, nx, if_neg (by omega)]
    by_cases last : n + 1 < passAt S.t
    · obtain ⟨s₂, k₂, e₂, -, bd, -⟩ := ok.script.early (n + 1) last j hj
      have has' : Has S.t S.T S.B (n + 1) j b'.own := ⟨fun _ => by rw [own], fun _ => own⟩
      rw [e₂]; dsimp only
      rw [eval_map, eval_send, bd _ has']
      exact ⟨_, _, rfl, hj, (if_pos last).mpr ⟨_, s₂, k₂, rfl, ⟨fl.party, rfl, congrArg (· + 1) fl.len, more fl.quiet, rfl, rfl⟩, e₂, has', d0, bd _ has', e₂ ▸ nx ▸ sh.next _ _⟩⟩
    · have en : n + 1 = passAt S.t := by omega
      obtain ⟨s₂, k₂, e₂, bd, -⟩ := ok.script.late j hj 0 (Nat.zero_le _)
      obtain ⟨q, q₁, q₂, q₃⟩ := ok.script.enter j hj { batch := some b } b' own
      rw [en, ok.script.done j hj]; dsimp only
      rw [q₁]
      have sv := q₂.trans (congrArg (Prod.mk _) e₂)
      obtain ⟨y, ey⟩ := eval_onward g S.t { batch := some b' } ⟨j, b'.transcript, S.own j, [], none, none⟩ (go ▸ sv)
      have st := first_of (ok.script.stores j hj 0 (Nat.zero_le _))
      rw [if_neg sto.symm] at st
      refine ⟨y, _, ey.trans (by rw [st]; dsimp only; rw [bd]; rfl), hj, ?_⟩
      have ln : b'.transcript.past.length = passAt S.t := (congrArg (· + 1) fl.len).trans en
      rw [if_neg (lt_irrefl _), Nat.sub_self]
      refine ⟨_, s₂, k₂, 0, rfl, MoulinMajority.Sealed.Seen.put_at .., ?_, e₂, ?_, bd, ?_⟩
      exacts [⟨rfl, rfl, ln, more fl.quiet, rfl, rfl⟩, rfl, follows_served (q₃ _ ln) sv]
  · obtain ⟨n, rfl⟩ : ∃ x, n = passAt S.t + x := ⟨n - passAt S.t, by omega⟩
    rw [Nat.add_sub_cancel_left] at h
    obtain ⟨b, s, k, live, bt, ph, fl, e, own, -, fo⟩ := h
    obtain ⟨s', k', e', -, w⟩ := ok.script.late j hj n (by omega)
    cases e.symm.trans e'
    obtain ⟨ls, nx⟩ := w (by omega)
    replace nx := nx r fit
    rw [← fit.2.1] at ls nx
    obtain ⟨s₂, k₂, e₂, bd, -⟩ := ok.script.late j hj (n + 1) (by omega)
    have hr := eval_hear g S.t true b (r := r) (handed := handOf S.t (at' S.t (passAt S.t + n)) (S.B (passAt S.t + n)) j) (tags := τ) fl.wait fl.head _ rfl
      (fun u => by rw [fl.party]; exact ls u) fun i u => by
        rw [fl.party] at u
        exact passes (tidy := Tidy) ok (by rw [← fl.len]; exact fo.1) fit check i u
    have sv := nx.trans (congrArg (Prod.mk _) e₂)
    obtain ⟨y, ey⟩ := eval_onward g S.t m { b with transcript := ⟨S.t, r :: b.transcript.past⟩, wait := none } (go ▸ sv)
    have st := first_of (ok.script.stores j hj (n + 1) (by omega))
    refine ⟨y, _, by
      simp only [replied, ph]; rw [eval_bind, hr]
      exact ey.trans (by dsimp only; rw [own, st, bd, if_congr (show n + 1 = S.sto ↔ passAt S.t + n + 1 = passAt S.t + S.sto by omega) rfl rfl]; rfl), hj, ?_⟩
    rw [if_neg (by omega), show passAt S.t + n + 1 - passAt S.t = n + 1 by omega]
    refine ⟨_, s₂, k₂, Linking.liveAt s live, bt, MoulinMajority.Sealed.Seen.put_at .., ?_, e₂, ?_, bd, ?_⟩
    exacts [⟨fl.party, rfl, congrArg (· + 1) fl.len, more fl.quiet, rfl, rfl⟩, rfl, follows_served (fo.2 _ _) sv]
/-- The last reply. -/
theorem ended_at (ok : S.Ok) (hN : S.N j = S.sto) (h : Holds S (passAt S.t + S.sto) j m) {r : Broadcast G} {τ} (fit : Fits S.t (at' S.t (passAt S.t + S.sto)) (S.B (passAt S.t + S.sto)) r)
    (check : ∀ i ∈ (echoAt S.t (passAt S.t + S.sto)).erase j, ∀ late past, g (.check S.t i late past (entryOf S.t (passAt S.t + S.sto) (S.B (passAt S.t + S.sto)) j i) (τ i)) = true) :
    ∃ y m' z, eval g (replied j S.t m (S.v j) S.rid 0 r (handOf S.t (at' S.t (passAt S.t + S.sto)) (S.B (passAt S.t + S.sto)) j) τ) = ((.quiet, y), m', z) ∧ confirmed m' = .octets [1] := by
  obtain ⟨hj, h⟩ := h
  rw [if_neg (by omega), Nat.add_sub_cancel_left] at h
  obtain ⟨b, s, k, live, -, ph, fl, e, -, -, fo⟩ := h
  obtain ⟨s', x, e'⟩ := ok.script.last j hj hN
  cases e.symm.trans e'
  have hr := eval_hear g S.t true b (r := r) (handed := handOf S.t (at' S.t (passAt S.t + S.sto)) (S.B (passAt S.t + S.sto)) j) (tags := τ) fl.wait fl.head _ rfl nofun fun i u => by
    rw [fl.party] at u
    exact passes (tidy := Tidy) ok (by rw [← fl.len]; exact fo.1) fit check i u
  refine ⟨_, _, _, by simp only [replied, ph]; rw [eval_bind, hr]; rfl, ?_⟩
  simp [confirmed]
/-- Some memory stands at each round that a party reaches. -/
theorem holds_some (ok : S.Ok) (hj : j ∈ act S.t) : ∀ n, 1 ≤ n → n ≤ passAt S.t + S.N j → ∃ m, Holds S n j m
  | 1, _, _ => let ⟨_, m, _, h⟩ := dealt_at (g := fun | .ora z => S.g z | .stream _ i out => if out then S.T j i else S.T i j | .tag .. => 0 | .check .. => true) ok hj fun _ _ => rfl; ⟨m, h⟩
  | n + 2, _, u => by
    obtain ⟨m, h⟩ := holds_some ok hj (n + 1) (by omega) (by omega)
    obtain ⟨_, m', -, h'⟩ := replied_at (g := fun | .ora z => S.g z | .stream .. => 0 | .tag .. => 0 | .check .. => true) (τ := 0)
      (r := { sum := sumOf (at' S.t (n + 1)) (S.B (n + 1)), list := listOf S.t (at' S.t (n + 1)) (S.B (n + 1)) }) ok (fun _ => rfl) (by omega) (by omega) h ⟨rfl, rfl, rfl⟩ rfl fun _ _ _ _ => rfl
    exact ⟨m', h'⟩
end MoulinMajority.Witness.KeyRuns
