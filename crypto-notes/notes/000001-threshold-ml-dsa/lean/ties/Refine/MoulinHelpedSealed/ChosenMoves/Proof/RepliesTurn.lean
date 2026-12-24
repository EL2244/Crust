import Refine.MoulinHelpedSealed.ChosenMoves.Proof.RepliesBase
/-! # Key generation in helped Moulin: one reply after the first -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here afterFirst keyIn Sound RoundOk)
open Refine.Helped.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Helped.Key (keepAt moveSent passed after24 after25 after26 after27 after28)
open MoulinHelped.Sealed.OnBytes (taggers unframe Face tagIn Listing lastEntry commits faceAt)
open MoulinHelped.ByteBlame.Road.Sight (Alike)
open MoulinHelped.Sessions (Memory Mac)
open Refine.MoulinHelpedSealed.Keys (restep renum Rests keying_renum follows_next done_at rounding_key tests_key bytes_key knows_key early_key late_key tidy_keep Fit xor_bytes first_fields first_own first_common pointsOf)
open Refine.MoulinHelpedSealed.Keys.Machine (key_later sending_facts sending_quiet sending_restep)
open Refine.MoulinHelpedSealed.Ev (sendP tookLate)
variable {G : Setup} {α : Type}
namespace Machine
variable {M : Machine G} {b : Wallet G} {a : Held G} {H : Here G} {pl : Place G} {y inner : Bytes} {row : List Dig} {seed : Dig}
theorem Standing.parties (s : M.Standing b a H) : a.proc.t.parties = G.members M.home := by rw [s.task]; rfl
theorem Standing.keys (s : M.Standing b a H) (d0 : a.proc.depth ≠ 0) :
    ∀ j ∈ a.proc.t.parties, j ≠ (M.beneath b a).i → H.keys j = List.ofFn ((M.beneath b a).key j) := fun j m => (s.begun d0).2.2 j (s.parties ▸ m)
theorem Standing.home (s : M.Standing b a H) : ∀ j ∈ a.proc.t.parties, (M.beneath b a).In j := fun _ m => by rw [s.parties] at m; exact m
/-- The run c waits in the round at which H stands. -/
structure Waiting {O Q β : Type} {R : Q → Type} (M : Machine G) (b : Wallet G) (a : Held G) (H : Here G) (c : MoulinHelped.Run G O O Q R β) (k) (lock : Bool) : Prop where
  (standing : M.Standing b a H) (task : H.l.task = a.proc.t) (sound : Sound a.proc.t) (zero : H.l.attempts = 0) (face : faceOf a.proc.memory 0 = faceAt c)
  (entry : lastEntry M.i a.proc.memory = H.l.last.entry M.i) (wait : c.wait = some k) (last : (M.beneath b a).Last c H lock)
  (run : c.transcript.task = a.proc.t) (count : c.transcript.past.length = H.l.n) (quiet : ∀ r ∈ c.transcript.past, r.request.1 = []) (n0 : H.l.n ≠ 0)
section
variable {O Q β : Type} {R : Q → Type} {c : MoulinHelped.Run G O O Q R β} {k lock} {x : Cut G}
theorem Waiting.d0 (w : M.Waiting b a H c k lock) : a.proc.depth ≠ 0 := w.standing.depth ▸ w.n0
theorem Waiting.round (w : M.Waiting b a H c k lock) : Rounding a.proc.t a.proc.depth H := rounding_key w.standing.task w.task w.standing.depth.symm w.zero
theorem Waiting.audit (w : M.Waiting b a H c k lock) (x : Cut G) : 0 = H.auditAt M.X x := by
  rw [Here.auditAt, if_neg fun u => u.2 (by rw [w.task, w.standing.task]; rfl)]
/-- The common part as the process reads it, and its next hash. -/
abbrev heard (M : Machine G) (b : Wallet G) (a : Held G) (H : Here G) (x : Cut G) (inner : Bytes) : Broadcast G := (M.beneath b a).heardAt a.proc H x (unframe inner).1
abbrev after (M : Machine G) (b : Wallet G) (a : Held G) (inner : Bytes) (row : List Dig) : Dig := (M.beneath b a).nextHash a.proc inner row
/-- The inner step on a reply with the pieces x. -/
abbrev onCut (M : Machine G) (b : Wallet G) (a : Held G) (H : Here G) (x : Cut G) (inner : Bytes) (row : List Dig) : Moved G :=
  M.stepped b a (M.after b a inner row) (M.heard b a H x inner) ((H.linkAt M.X x (unframe inner).1).received x) (tagIn x)
theorem Waiting.heard_same (w : M.Waiting b a H c k lock) (n1 : H.l.n ≠ 1) : M.heard b a H x inner = (H.landingAt M.X x (unframe inner).1).r :=
  Fixed.heard_same w.n0 (w.standing.begun w.d0).1 (w.standing.depth ▸ n1) fun _ => by rw [w.standing.task]; trivial
theorem Waiting.uncut (w : M.Waiting b a H c k lock) (h : (M.beneath b a).Passes a.proc y inner row) (hx : H.l.cut (unframe inner).1 (unframe inner).2 = none) (armed) :
    Drops a (M.takes b armed a (.reply y)) := by
  have e : Hop.eval (M.asks b) (a.reads M.i M.W (.reply y)) = .layer .drop := by
    rw [reads_passes w.standing.task h]; dsimp only; rw [if_neg w.d0]
    rcases read_none (N := (M.beneath b a).N) (rid := a.proc.rid) (u := 0) (e := lastEntry M.i a.proc.memory) w.round w.standing.party hx with u | u
    · rw [show M.W.common = (M.beneath b a).N.wire.common from rfl, u]
    · rw [show M.W.own = (M.beneath b a).N.wire.own from rfl, u]; split <;> first | rfl | simp_all
  rw [takes, e]
  exact take_drop w.standing.task w.standing.live w.standing.waits armed
theorem Waiting.reply_eq (w : M.Waiting b a H c k lock) (h : (M.beneath b a).Passes a.proc y inner row)
    (hx : H.l.cut (unframe inner).1 (unframe inner).2 = some x) (armed) :
    let F := M.beneath b a; let th := M.after b a inner row; let z := M.onCut b a H x inner row; let u := moved a th (M.heard b a H x inner) z.2.1
    M.takes b armed a (.reply y) = match z.1.1 with
    | .sent m => some (.sealed (F.asks (.close .view th (taggers u.proc.t u.proc.depth) false
        (u.proc.bytes M.i F.D m 0 (F.tagsFor th (faceOf z.2.1 0) (.sent m))))), { u with proc.live := true },
        z.2.2.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then a.ring j else none, ∅⟩))
    | _ => some (confirmed z.2.1, { a with proc.live := false }, none) := by
  intro F th z u
  rw [takes, reads_passes w.standing.task h]; dsimp only
  rw [if_neg w.d0, show M.W.common = F.N.wire.common from rfl, show M.W.own = F.N.wire.own from rfl, common_at w.round w.n0 hx (w.audit x),
    own_at (X := M.X) w.round w.standing.party w.entry hx, w.audit x]
  dsimp only
  rw [take_reply w.standing.task w.standing.live (w.standing.waits w.d0)]
  exact eval_reply w.standing.suits w.standing.listed w.standing.plain w.standing.task h w.d0 _ _ _
theorem Waiting.dead (w : M.Waiting b a H c k lock) (h : (M.beneath b a).Passes a.proc y inner row)
    (hx : H.l.cut (unframe inner).1 (unframe inner).2 = some x) (armed) {wd} (e : (M.onCut b a H x inner row).1.1 = .quiet ∧ confirmed (M.onCut b a H x inner row).2.1 = wd) : Ends wd a (M.takes b armed a (.reply y)) := by
  have := w.reply_eq h hx armed
  dsimp only at this
  rw [this, e.1, e.2]; exact ⟨_, rfl, rfl, rfl, Iff.rfl, fun _ => rfl⟩
/-- The tests, and then the inner step. -/
theorem Waiting.split (w : M.Waiting b a H c k lock) (bk : H.ReadsBack M.X) (hp : (M.beneath b a).Passes a.proc y inner row) (armed)
    (bad : ∀ th r u tags z, (Sessions.took c r u fun j e => (M.beneath b a).tests a.proc.th (faceOf a.proc.memory 0) j e (tags j)) = some (.inl z) →
      (M.stepped b a th r u tags).1.1 = .quiet ∧ confirmed (M.stepped b a th r u tags).2.1 = .nothing)
    (good : ∀ x, H.l.cut (unframe inner).1 (unframe inner).2 = some x →
      (Sessions.took c (M.heard b a H x inner) ((H.linkAt M.X x (unframe inner).1).received x) fun j e =>
        (M.beneath b a).tests a.proc.th (faceOf a.proc.memory 0) j e (tagIn x j)) = some (.inr (k (M.heard b a H x inner) (H.landingAt M.X x (unframe inner).1).lst)) →
      M.Goes b M.Beside a (keyAfter M.X H (M.seeds M.i) seed x (unframe inner).1 (row.flatMap List.ofFn)) (H.landingAt M.X x (unframe inner).1).r
        (H.landingAt M.X x (unframe inner).1).lst (M.takes b armed a (.reply y)) pl) : M.RepliesAt b a H pl armed y inner row seed := by
  unfold RepliesAt
  dsimp only
  cases hx : H.l.cut (unframe inner).1 (unframe inner).2 with
  | none => rw [test_none hx]; exact w.uncut hp hx armed
  | some x =>
    have s := w.standing
    have T := tests_key (F := M.beneath b a) (r := M.heard b a H x inner) s.task w.sound w.task w.zero s.party s.member s.home (s.keys w.d0) w.last w.run w.count w.quiet
      w.n0 (s.begun w.d0).2.1 w.wait bk hx rfl
    dsimp only at T
    rw [← w.face] at T
    change match H.testAt M.X _ _ with | .ok x' => _ | .error _ => _ at T
    generalize H.testAt M.X _ _ = o at T
    rcases o with _ | x'
    · obtain ⟨z, e⟩ := T
      exact w.dead hp hx armed (bad _ _ _ _ z e)
    · obtain ⟨rfl, e⟩ := T
      exact good _ hx e
/-- The state after the reply has the next hash. -/
theorem Waiting.digest (w : M.Waiting b a H c k lock) (hG : Laid G) (h : (M.beneath b a).Passes a.proc y inner row) (hy : y.length < 2 ^ 60) :
    List.ofFn (M.X.hashOf "view" [H.l.digest, (unframe inner).1, row.flatMap List.ofFn]) = List.ofFn (M.after b a inner row) := by
  have := Fixed.inner_short h hy
  have few : row.length ≤ 128 := by
    rw [h.count]
    refine (card_le_card (fun j m => w.standing.home j ?_)).trans (hG.card_le M.home)
    unfold taggers at m; split at m
    exacts [Fixed.holders_sub m, m]
  rw [(w.standing.begun w.d0).2.1]; exact congrArg _ (Fixed.point_view (F := M.beneath b a) (by omega) (by omega)).symm
/-- The inner step sends the last message of H₂, and the run is then c₂. -/
theorem Waiting.sends (w : M.Waiting b a H c k lock) (h : (M.beneath b a).Passes a.proc y inner row)
    (hx : H.l.cut (unframe inner).1 (unframe inner).2 = some x) (armed) {O' Q' β' : Type} {R' : Q' → Type} {c₂ : MoulinHelped.Run G O' O' Q' R' β'} {lock₂ m τ st}
    {H₂ : Here G} (e : M.onCut b a H x inner row = ((.sent H₂.l.last, τ), m, st)) (bs : m.batch.isSome) (pn : a.proc.past.length + 1 = H.l.n)
    (wt : (moved a (M.after b a inner row) (M.heard b a H x inner) m).proc.waits = true)
    (tk : H₂.l.task = H.l.task) (hz : H₂.l.attempts = 0) (pa : H₂.l.party = M.i) (hn : H₂.l.n = H.l.n + 1) (sid : H₂.l.sid = H.l.sid)
    (dg : H₂.l.digest = List.ofFn (M.after b a inner row)) (ks : H₂.keys = H.keys) (fc : faceOf m 0 = faceAt c₂) (la : (M.beneath b a).Last c₂ H₂ lock₂)
    (rn : c₂.transcript.task = a.proc.t) (ct : c₂.transcript.past.length = H₂.l.n) (q : ∀ r ∈ c₂.transcript.past, r.request.1 = []) (cn : Canon H₂.l H₂.l.last) :
    let u : Held G := { moved a (M.after b a inner row) (M.heard b a H x inner) m with proc.live := true }
    M.Sends b a u (H₂.messageAt M.X H₂.l.last) (st.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then a.ring j else none, ∅⟩))
      (M.takes b armed a (.reply y)) ∧ M.Standing b u H₂ := by
  intro u
  have s := w.standing
  have o := w.reply_eq h hx armed
  dsimp only at o
  rw [e] at o
  have dp : u.proc.depth = a.proc.past.length + 1 + 1 := if_pos bs
  obtain ⟨e₁, e₂⟩ := bytes_key (F := M.beneath b a) (a := u.proc) (H := H₂) s.task w.sound (tk.trans w.task) hz pa s.member s.home (ks ▸ s.keys w.d0) la rn ct q
    (by rw [hn, ← pn]; rfl) (List.cons_ne_nil _ _) dg cn 0
  refine ⟨⟨by rw [dp, s.depth, pn], rfl, rfl, fun _ => ⟨rfl, rfl, e₁ ▸ e₂⟩, _, o, ?_⟩, s.suits, s.task, s.member, rfl, by rw [dp, hn, pn], fun _ => wt, pa, s.owns, s.plain, ks ▸ s.self,
    s.listed, s.parts, s.knows, fun _ => ⟨sid.trans (s.begun w.d0).1, dg, ks ▸ (s.begun w.d0).2.2⟩⟩
  rw [if_neg w.d0, ← show _ = H₂.messageAt M.X H₂.l.last from e₁, ← fc]; rfl
end
end Machine
end Refine.MoulinHelpedSealed.ChosenMoves
