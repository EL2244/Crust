import Graupel.Proof.Resharing.HandLogic
import Graupel.Proof.Resharing.HandTies
import Graupel.Proof.Resharing.LiveStep
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: rounds 2 to 7 in both games -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under host_on val_call)
open Graupel.Proof.Whole (code number under)
open Graupel.Reshare.Out (hashed drawn Hid)
open Graupel.Reshare.Runs
open Graupel.Mirror (Outside Under)
open scoped ENNReal
open Graupel.Proof.Two.Whole.Wide.Wait (Grows)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {α β γ : Type}
theorem own_bind (p : Steps E L kem.CT α) (f : α → Steps E L kem.CT β) : own (C := C) (p >>= f) = own p >>= fun x => own (f x) :=
  Hop.via_bind ..
theorem own_map (p : Steps E L kem.CT α) (f : α → β) : own (C := C) (f <$> p) = f <$> own p := Hop.via_map ..
theorem plain_hash {f : Flags L} {x : RunInput L} : Plain f (digestOf x : Steps E L kem.CT _) := plain_call trivial
/-- Holders of one name belong to one committee, and stored their keys in one run. -/
theorem same_site {P core l v table Begun} (B : Book F C P core l v table Begun) (ap : Apart F l) {s s' : Seat L} (hs : s ∉ C)
    (hs' : s' ∉ C) {st st' : State E} (a : st ∈ (core s).held) (b : st' ∈ (core s').held)
    (e : st.secrets.handle = st'.secrets.handle) : s.1 = s'.1 ∧ (v.ring s).rid = (v.ring s').rid := by
  have cross {x} (h : Listed F l x (first F table)) : False :=
    nomatch ap _ (mem_hashed' B.sharing) _ (mem_hashed h.1) h.2
  obtain ⟨-, -, -, -, -, x | ⟨r, o, w, h, ls, j, me, vw, -, l₁, l₂, -⟩⟩ := B.held s hs st a <;>
    obtain ⟨-, -, -, -, -, y | ⟨r', o', w', h', ls', j', me', vw', -, m₁, m₂, -⟩⟩ := B.held s' hs' st' b
  · exact ⟨x.1.trans y.1.symm, x.2.2.1.trans y.2.2.1.symm⟩
  · exact (cross (x.2.1 ▸ e ▸ m₂)).elim
  · exact (cross (y.2.1 ▸ e ▸ l₂)).elim
  obtain rfl : h = h' := (RunInput.group.inj (l₂.inj ap (e ▸ m₂))).2.2.2
  obtain rfl : w = w' := (RunInput.handle.inj (l₁.inj ap m₁)).1
  obtain ⟨_, _, _, i, -, z⟩ := B.view _ _ _ vw; obtain ⟨_, _, _, i', -, z'⟩ := B.view _ _ _ vw'
  cases i.symm.trans j; cases i'.symm.trans j'
  have rid := (RunInput.view.inj (z.inj ap z')).1
  refine ⟨?_, rid⟩
  rw [(B.joined _ _ _ _ j).1.2.2.1, (B.joined _ _ _ _ j').1.2.2.1, seat_new _ (me ▸ new_ge _), seat_new _ (me' ▸ new_ge _),
    B.request ap j (rid ▸ j')]
namespace Tables
variable {g : Tables F C} {κ : Up.Keys engine} {k : Setting L kem} {f f' : Flags L} {φ : Reply kem.CT × Core E L → Flags L} {P : Past L} {core : Seat L → Core E L} {l l' : Trace E L}
  {v v' : Vault L kem.CT} {u u' : Ghost L} {d d' : Deep E C} {n n' : ℕ} {s : Seat L} {r : ℕ} {o : Role L} {rid : Digest}
  {Begun Begun' : Seat L → ℕ → Prop} {site : Digest → ℕ × Digest × ℕ} {w : Under E (L.t 0) (L.n 0) (bad C 0)}
section
variable {a : Steps E L kem.CT α} {b : Mixed (E := E) L kem C β}
theorem Sim.both (hs : s ∉ C) (hid : Hid C v) (h : Plain k.2 a) {Q} (q : Paths F C s a ⟨l, v, []⟩ Q) :
    g.Sim κ k s a (own a) l v d w fun x l' v' y d' => (x = y ∧ d = d') ∧ Q x ⟨l', v', []⟩ ∧ Hid C v' :=
  ((Sim.same h).mono fun _ _ _ _ _ _ e => ⟨e.1.symm, e.2.symm⟩).paths hs hid q
theorem Sim.mapRight {f : β → γ} {Q} (h : g.Sim κ k s a b l v d w fun x l' v' y d' => Q x l' v' (f y) d') :
    g.Sim κ k s a (f <$> b) l v d w Q := fun X Y z e => (h X _ z fun _ _ _ _ _ u => e _ _ _ _ _ u).trans_eq (val_map ..).symm
theorem Sim.after {f : β → Mixed (E := E) L kem C γ} {Q₀ Q} (h : g.Sim κ k s a b l v d w Q₀) (h' : ∀ x l' v' y d', Both F l' →
    Q₀ x l' v' y d' → ∃ z d'', (∀ Y, Hop.val (g.rightAsk κ k s) Y (f y) (v', g.up κ d' w) = Y z (v', g.up κ d'' w)) ∧ Q x l' v' z d'') :
    g.Sim κ k s a (b >>= f) l v d w Q := fun X Y z e => ((h.mono h') X _ z fun _ _ _ _ _ ⟨_, _, i, j⟩ =>
  (e _ _ _ _ _ j).trans_eq (i Y).symm).trans_eq (val_bind ..).symm
theorem Sim.ite {c : Prop} {i j : Decidable c} {a' b' Q} (h : c → g.Sim κ k s a b l v d w Q) (h' : ¬ c → g.Sim κ k s a' b' l v d w Q) :
    g.Sim κ k s (@_root_.ite _ c i a a') (@_root_.ite _ c j b b') l v d w Q := by
  by_cases u : c
  · rw [if_pos u, if_pos u]; exact h u
  · rw [if_neg u, if_neg u]; exact h' u
end
variable (g κ f f' P core l v d site s r Begun') in
/-- What the book gives after a step that ends with the state c. -/
structure Then (c : Core E L) (l' : Trace E L) (v' : Vault L kem.CT) (P' : Past L) : Prop where
  (book : Book F C P' (update core s c) l' v' (g.at' κ d site).table Begun') (after : After P core v P' (update core s c) v')
  (near : Runs.Near s r P P') (nonce : (P.nonce s r).isSome → P'.nonce s r = P.nonce s r)
  (same : c.runs r = (core s).runs r ∨ c.runs r = .idle → P' = P) (grown : Grown l l') (both : Both F l')
  (alive : Alive F C f' P' (update core s c) l' v') (steady : Steady f P core f')
variable (g κ f φ P core l v d site w s r Begun Begun' n') in
def Done (y : Reply kem.CT × Core E L) (l' : Trace E L) (v' : Vault L kem.CT) (y' : Reply kem.CT × Core E L × Ghost L)
    (d' : Deep E C) : Prop := y'.1 = y.1 ∧ (∀ t, y.1 = .stored t → Begun s r) ∧ d'.store.1.e = d.store.1.e ∧
  ∀ P', g.Then κ f (φ y) P core l v d s r Begun' site y.2 l' v' P' → y'.2.1 = y.2.veil (φ y) ∧ ∃ site',
    g.Ties κ (φ y) P' (update core s y.2) l' v' y'.2.2 d' site' w Begun' n' ∧ ∀ h t, .task h t ∈ l.base → site' h = site h
theorem left_weights (z X) : Hop.val (g.leftAsk κ k s) X (call (Ask.oracle (.inr z))) (l, v) = X (g.side (.inl (.inr z))) (l, v) :=
  (val_call (g.leftAsk κ k s) (Ask.oracle _) ..).trans (avg_pure ..)
theorem right_weights (z t Y) : Hop.val (g.rightAsk κ k s) Y (own (call (Ask.oracle (.inr z)))) t = Y (g.side (.inl (.inr z))) t :=
  (val_ask ..).trans ((avg_pure ..).trans (val_pure ..))
theorem Done.out {a b c c'} (h : g.Done κ f φ P core l v d n' s r Begun Begun' site w (a, c) l' v' (a, c') d') (e : b = a) :
    g.Done κ f φ P core l v d n' s r Begun Begun' site w (a, c) l' v' (b, c') d' := e ▸ h
namespace Ties
variable (h : g.Ties κ f P core l v u d site w Begun n) (le : n ≤ n')
include h le
/-- A round that writes no record. -/
theorem round {out} {x x' : Stage L} (no : ∀ t, out ≠ .stored t) (live : P.nonce s r ≠ none) (e : d'.store.1.e = d.store.1.e)
    (next : d'.store.2.next = d.store.2.next) (disk : d'.store.2.disk = d.store.2.disk) (named) (hu : u' = { u with
      named := update u.named s (update (u.named s) r named) }) (proc : ∀ p ≠ u.process s r, d'.store.2.proc p = d.store.2.proc p)
    (lists : d'.store.1.lists + #{p ∈ range d.store.2.next | Waiting (d'.store.2.proc p)} ≤ d.store.2.next)
    (rest : ∀ P' f', g.Then κ f f' P core l v d s r Begun' site ((core s).put r x) l' v' P' → x' = x.veil f'.lives ∧
      (P'.joined s r = P.joined s r ∧ named = u.named s r ∨ P.joined s r = none ∧ ∀ o rid, P'.joined s r = some (o, rid) →
        ∀ y, Ran F l' o.q rid y → named = fun k => u.code (y k)) ∧
      g.Process s (g.at' κ d site).table f' (update core s ((core s).put r x)) l' u' d' r x ∧
      (∀ ρ W, d'.store.2.echo ρ = some W → d.store.2.echo ρ = some W ∨ ∃ o rid view b, P'.joined s r = some (o, rid) ∧
        P'.view s r = some view ∧ Listed F l' (.view rid b) view ∧ ρ = boxName F s (g.at' κ d site).table u' r o.q ∧
        W = (rosters E C).weights (g.at' κ d 0).low.T (g.weights rid b)) ∧
      ∀ e ∈ d'.reads, e ∈ d.reads ∨ ∃ o rid near j i, P'.joined s r = some (o, rid) ∧ e = ((), Whole.under
        ⟨keyNumber rid, near, boxName F s (g.at' κ d site).table u' r o.q, j, i⟩,
        ⟨keyNumber rid, near, boxName F s (g.at' κ d site).table u' r o.q, j, i⟩)) :
    g.Done κ f φ P core l v d n' s r Begun Begun' site w (out, (core s).put r x) l' v' (out, ((core s).veil f).put r x', u') d' := by
  refine ⟨rfl, fun t z => (no t z).elim, e, fun P' t => ?_⟩
  obtain ⟨veil, mine, stage, echo, reads⟩ := rest P' _ t
  refine ⟨by rw [veil_put, veil_steady h.book t.steady, veil], site, ?_⟩
  have at' : u'.named s r = named := by simp [hu]
  refine h.turn t.grown t.book t.after t.alive t.steady e (fun _ _ _ _ => by rw [disk]) (by rw [hu]) (fun _ _ _ _ => rfl) (.inl rfl)
    (h.handed.turn h.book t.both t.grown t.after t.near t.steady (t.nonce (Option.isSome_iff_ne_none.2 live)) (fun _ n => update_of_ne n ..)
      le e next (by rw [hu]) (by rw [hu]) (fun s' r' n => by rw [hu]; exact set_ne _ _ n) (at' ▸ mine) (fun p n => proc p (n live))
      (by rwa [show ((core s).put r x).runs r = x from update_self ..]) echo lists reads fun s' hs held name => ?_)
  rw [disk]
  refine h.handed.disk s' hs ?_ name
  by_cases i : s' = s
  · subst i; rwa [update_self] at held
  · rwa [update_of_ne i] at held
omit h le in
theorem keep : u = { u with named := update u.named s (update (u.named s) r (u.named s r)) } := by simp
/-- The run ends, and nothing changes below. -/
theorem stop (live : P.nonce s r ≠ none) {named} (ok : named = u.named s r ∨ P.joined s r = none) : g.Done κ f φ P core l v d n' s r
    Begun Begun' site w (.dropped, (core s).put r .idle) l' v' (.dropped, ((core s).veil f).put r .idle,
      { u with named := update u.named s (update (u.named s) r named) }) d :=
  h.round le (x := .idle) nofun live rfl rfl rfl named rfl (fun _ _ => rfl) h.handed.lists fun P' _ t => by
    obtain rfl := t.same (.inr (update_self ..))
    exact ⟨(if_neg id).symm, ok.imp (⟨rfl, ·⟩) fun z => ⟨z, fun _ _ j => absurd (z.symm.trans j) nofun⟩, trivial, fun _ _ => .inl, fun _ => .inl⟩
theorem stop' (live : P.nonce s r ≠ none) : g.Done κ f φ P core l v d n' s r Begun Begun' site w (.dropped, (core s).put r .idle) l' v'
    (.dropped, ((core s).veil f).put r .idle, u) d := keep (u := u) (s := s) (r := r) ▸ h.stop le live (.inl rfl)
theorem refuse : g.Done κ f φ P core l v d n' s r Begun Begun' site w (.refused, core s) l' v' (.refused, (core s).veil f, u) d := by
  refine ⟨rfl, nofun, rfl, fun P' t => ⟨(veil_steady h.book t.steady s).symm, site, ?_⟩⟩
  obtain rfl := t.same (.inl rfl)
  refine h.turn t.grown t.book t.after t.alive t.steady rfl .rfl rfl (fun _ _ _ _ => rfl) (.inl rfl)
    (h.handed.turn h.book t.both t.grown t.after t.near t.steady rfl (fun _ _ => rfl) le rfl rfl rfl rfl (fun _ _ _ => rfl) (.inl ⟨rfl, rfl⟩)
      (fun _ _ => rfl) (Handed.other (h.book.stage s r) (h.handed.process s r) t.steady t.after.stay t.grown.2.subset rfl fun _ => rfl)
      (fun _ _ => .inl) h.handed.lists (fun _ => .inl) ?_)
  rw [update_eq_self]; exact h.handed.disk
omit le in
/-- A stream of the ideal game is the stream that the process reads. -/
theorem flow_eq (j : P.joined s r = some (o, rid)) {peer : Number} (keyed : o.q.Keyed o.me peer) {a b : Party}
    (lo : min o.me peer = oldNo a) (hi : max o.me peer = newNo b) {near hid : Prop} (inst : Decidable (¬ near))
    (good : hid ↔ o.q.seat peer ∉ C) (ρ) : g.flow κ s v r o.me peer rid (decide (¬ near)) = if hid then
      g.stream ((), .inl (Whole.under ⟨keyNumber rid, near, ρ, a, b⟩)) else known F (v.ring s) r o.me peer rid (decide (¬ near)) := by
  have := ((h.book.joined _ _ _ _ j).2.2 peer keyed).trans good.symm
  unfold flow known
  cases e : (v.ring s).made r peer <;> rw [e] at this
  · rw [if_neg fun z => by simpa using this.2 z]; rfl
  · rw [if_pos (this.1 rfl), Sum.elim_inr, lo, hi, ← g.cells_stream κ]
    congr
omit le in
/-- Holders of one name have one status. -/
theorem same_holds (ap : Apart F l) {s s' : Seat L} (hs : s ∉ C) (hs' : s' ∉ C) {st st' : State E} (a : st ∈ (core s).held)
    (b : st' ∈ (core s').held) (e : st.secrets.handle = st'.secrets.handle) (holds : f.Holds s) : f.Holds s' := by
  obtain ⟨x, y⟩ := same_site h.book ap hs hs' a b e
  by_cases z : s'.1 = 0
  · exact .inl z
  · exact .inr ((h.alive.holders s').2 ⟨hs', z, Option.isSome_iff_exists.2 ⟨_, b⟩,
      y ▸ ((h.alive.holders s).1 (holds.resolve_left (x ▸ z))).2.2.2⟩)
omit le in
/-- A stored key with an honest party is hidden. -/
theorem held_named (hs : s ∉ C) {st} (m : st ∈ (core s).held) {j : Party} (lt : j.val < L.n s.1) (good : (s.1, j) ∉ C) :
    ((v.ring s).held j).isRight := by
  obtain ⟨-, -, -, -, -, ⟨z, -, -, all⟩ | ⟨r, o, _, _, _, jn, me, -, -, -, -, st⟩⟩ := h.book.held s hs _ m
  · have := all j
    rw [if_neg (z ▸ good)] at this
    rw [this]; rfl
  by_cases e : j = s.2
  · rw [e, st.1]; rfl
  obtain ⟨valid, -, made⟩ := h.book.joined _ _ _ _ jn
  have seat : o.q.new = s.1 := by rw [valid.2.2.1, seat_new _ (me ▸ new_ge _)]
  obtain ⟨n, q⟩ := Sum.isRight_iff.1 ((made (newNo j) ⟨fun u => e (new_inj (u.trans me)),
    .inl ⟨new_ge _, by rwa [party_new, seat]⟩⟩).2 (by rwa [seat_new _ (new_ge _), party_new, seat]))
  rw [(st.2 j e).1 n q]; rfl
omit le in
/-- A holder of a live share does not hear all tags of a run that is not live. -/
theorem absent (fits : Fits C) (safe : ∀ q y, q.Admits → Tolerated C q.old → f.Present C q y → Tolerated C q.new) (ap : Apart F l)
    (j : P.joined s r = some (o, rid)) (lt : o.me.val < 128) (holds : f.Holds s) (dead : rid ∉ f.lives)
    (heard : ∀ k, o.q.Old k ∨ o.q.New k → k ≠ o.me → ∀ n, (v.ring s).key (o.ref r k) = .inr n →
      (n, o.tagIn rid .joined rid k k) ∈ v.sent) : False := by
  obtain ⟨⟨hs, ok, seat, -⟩, ⟨y, ran, mine⟩, -⟩ := h.book.joined _ _ _ _ j
  rw [seat_old _ lt] at seat
  have old : s.1 = o.q.old := by rw [seat]
  have tol := old ▸ h.alive.tolerated h.book fits holds
  have present : f.Present C o.q y := fun i mem good => by
    obtain ⟨owns, own⟩ := h.alive.dealer _ _ _ _ j lt
    by_cases e : oldNo i = o.me
    · obtain ⟨x, a, b⟩ := own holds
      exact ⟨x, by rw [e, mine]; exact a, by rwa [show s.2 = i by rw [seat, ← e, party_old]] at b⟩
    obtain ⟨st, m, name⟩ := owns lt
    obtain ⟨n, key⟩ := Sum.isRight_iff.1 (h.held_named hs m (old ▸ ok.1 i mem) (old ▸ good))
    have ref : o.ref r (oldNo i) = .held i := by
      rw [Role.ref, if_neg, party_old]
      rintro ⟨-, z | z⟩
      exacts [absurd z.1 (Nat.not_le.2 (old_lt i)), absurd z.2 (Nat.not_le.2 lt)]
    obtain ⟨s', r', o', j', me⟩ := h.book.senders _ (heard _ (.inl ⟨old_lt i, by rwa [party_old]⟩) e n (ref ▸ key))
    dsimp only [Role.tagIn] at j' me
    obtain ⟨⟨hs', -, seat', -⟩, ⟨y', ran', mine'⟩, -⟩ := h.book.joined _ _ _ _ j'
    obtain ⟨q, rfl⟩ := ran.inj ap ran'
    obtain ⟨owns', own'⟩ := h.alive.dealer _ _ _ _ j' (me ▸ old_lt i)
    obtain ⟨st', m', name'⟩ := owns' (me ▸ old_lt i)
    obtain ⟨x, a, b⟩ := own' (h.same_holds ap hs hs' m m' (by rw [name, name', q]) holds)
    exact ⟨x, by rw [← me, mine']; exact a, by rwa [← q, seat', me, seat_old _ (old_lt i), party_old] at b⟩
  exact dead ((h.alive.lives _ _ _ _ y j ran).2 ⟨tol, present, safe _ _ ok tol present⟩)
end Ties
end Tables
end Graupel.Reshare.Mirror
