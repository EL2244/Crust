import RimeCapped.Levers.Witness.Any.Base
import Common.Tools.Verify
/-! # The steps of a signer on given answers -/
noncomputable section
namespace RimeCapped.Levers.Any.Wit
open Classical Finset Function Common Levers.Row RimeCapped.Wit
open RimeCapped.Any (nearest Tag Masked)
variable {G : Sharing} {α β : Type} {D : Draws G} (O : Ora D)

namespace Ora
def mu (k : PK) (msg : Bytes) : Bytes := take 64 (O.H (take 64 (O.H k.encode) ++ msg))
def ct (mu : Bytes) (w : Vec 6 (ZMod 16)) : Bytes := take 48 (O.H (mu ++ w1Encode w))
def ch (mu : Bytes) (w : Vec 6 (ZMod 16)) : Challenge := sampleInBall (O.H (O.ct mu w))
variable (i : Party G) (A : Mat) (gid : Dig)
def commit (tk : Dig) : Option ((Dig × Dig × (Fin G.ρ.K → G.ρ.Index)) × Committed G.ρ) :=
  let sd := O.C (.seeds tk); let lo := O.C (.low gid i sd.1); let hi := O.C (.high gid i sd.2)
  (every fun j => D.nonce A (O.C (.draw tk 0 j))).bind fun y => lo.2.bind fun p => hi.2.bind fun p' =>
    some ((lo.1, hi.1, fun j => index (image A (y j)) + pad (p j) (p' j).1), ⟨tk, sd.1, sd.2, lo.1, hi.1, fun j => (p' j).2, y⟩)
/-- The pads of all signers, if each seed gives its digest. -/
def lows (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (sds : Fin G.ρ.T → Seed) : Option (Fin G.ρ.T → LowPads G.ρ) :=
  every fun n => (if (O.C (.low gid (S.at n) (sds n))).1 = (list n).1 then some () else none).bind fun _ => (O.C (.low gid (S.at n) (sds n))).2
def highs (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (sds : Fin G.ρ.T → Seed) : Option (Fin G.ρ.T → HighPads G.ρ) :=
  every fun n => (if (O.C (.high gid (S.at n) (sds n))).1 = (list n).2 then some () else none).bind fun _ => (O.C (.high gid (S.at n) (sds n))).2
def kept (u : Opened G) (sds : Fin G.ρ.T → Seed) (es : Fin G.ρ.K → Option (Fin G.ρ.J)) (lows : Fin G.ρ.T → LowPads G.ρ) (j : Fin G.ρ.K) :
    Option (G.ρ.Fine × Kept G.ρ) :=
  (es j).bind fun e => (offer (G.ρ.offsets u.pk u.file) (low (u.sums j) - ∑ n, lows n j) (O.C (.order u.vw sds j)) e).bind fun v =>
    (D.finer A (u.y j) v.2 (O.C (.draw u.tk 1 j))).bind fun r => some (steps v.2 r + u.fine j, ⟨v.1, v.2, (u.y j).1, (u.y j).2 + r⟩)
/-- The tag from i to l on a view, and all tags that i sends. -/
def tagOf (vw : Dig) (i l : Party G) : Tag := O.tag (min i l) (max i l) (O.C (.tag vw i l))
def sent (S : Signers G) (vw : Dig) (l : Party G) : Tag := if l ∈ S.honest.erase i then O.tagOf vw i l else 0
/-- The challenges of all candidates. -/
def chs (mu : Bytes) (I : G.ρ.Places) (a : Vec 6 ℤ) (n : Fin G.ρ.G) : Challenge := O.ch mu (candidate I a n)
def ready (key : Key G) (u : Revealed G) (pads : Fin G.ρ.T → HighPads G.ρ) (sds : Fin G.ρ.T → Seed) (j : Fin G.ρ.K) : Option (Ready G.ρ × Bytes) :=
  (u.live j).bind fun S' => (u.kept j).bind fun b =>
    let a := position b.o b.I (u.sums j - ∑ n, pad (u.lows n j) (pads n j).1) (S' - ∑ n, (pads n j).2)
    (pick (O.chs u.mu b.I a) (G.ρ.rate u.pk b.I a (O.chs u.mu b.I a)) (O.C (.rank u.vw sds j))).bind fun n =>
      (if G.ρ.admits b.I (O.chs u.mu b.I a n - G.ρ.fixed) ∧ D.accept (theta b.I (O.chs u.mu b.I a n - G.ρ.fixed) (key.rest i u.S) b.y) (O.C (.draw u.tk 2 j))
        then some () else none).bind fun _ =>
        some (⟨b.I, b.y, u.mu ++ w1Encode (candidate b.I a n), O.chs u.mu b.I a n - G.ρ.fixed⟩, O.ct u.mu (candidate b.I a n))
/-- The sum of the masks of i on a label. -/
def masks (S : Signers G) (label : Dig) : Masked := ∑ l, if i < l then (if l ∈ S.honest.erase i then O.mask (min i l) (max i l) label else 0)
  else -(if l ∈ S.honest.erase i then O.mask (min i l) (max i l) label else 0)
end Ora
theorem is_digest (k : PK) (msg : Bytes) : Is O.rel (digest (Code.hash D) k msg) (O.mu k msg) :=
  (is_hash O _).bind ((is_hash O _).bind (.pure _))
theorem is_challengeOf (mu : Bytes) (w) : Is O.rel (challengeOf (Code.hash D) mu w) (O.ct mu w, O.ch mu w) :=
  (is_hash O _).bind ((is_hash O _).bind (.pure _))
theorem is_forged (k : PK) (o : Forgery) (new) : Is O.rel (forged (Code.hash D) k o new)
    ((size (centred o.2.z) < 524288 - 196 ∧ o.2.ct = O.ct (O.mu k o.1) (w1At k o.2 (O.H o.2.ct))) ∧
      new (O.mu k o.1) (O.mu k o.1 ++ w1Encode (w1At k o.2 (O.H o.2.ct)))) := by
  have r : Is O.rel (recompute (Code.hash D) k o.1 o.2) (O.mu k o.1, w1At k o.2 (O.H o.2.ct), sampleInBall (O.H o.2.ct)) :=
    (is_digest O _ _).bind ((is_hash O _).bind (.pure _))
  refine r.bind (Is.bind (r.bind ((is_hash O _).bind ?_)) (.pure _))
  exact .pure _
theorem is_codeTag (vw i l) : Is O.rel (Code.tag D vw i l) (O.tagOf vw i l) := (is_ask O _).bind (is_tag O ..)
variable {O} in
theorem can_commit {l A gid o} (h : Can O.rel (commit D l A gid).run o) : ∃ tk, o = O.commit l A gid tk := by
  obtain ⟨fresh, -, h⟩ := can_lbind.1 h
  obtain ⟨_, -, h⟩ := can_lbind.1 h
  obtain ⟨tk, -, h⟩ := can_lbind.1 h
  refine ⟨tk, Is.eq ?_ _ h⟩
  exact Is.lbind (.each fun _ => (is_ask O _).map _) (.obind (.need _) fun _ _ => (is_ask O _).lbind ((is_ask O _).lbind ((is_ask O _).lbind
    (.obind (.need _) fun _ _ => .obind (.need _) fun _ _ => .opure _))))

/-! ## The moves of a session -/
/-- What a move writes: the session, the books, and new approvals and flags. -/
structure Next (G : Sharing) where (u : Session G) (b : Books G.ρ) (ap : List Bytes) (fl : List (Flag G))
def _root_.RimeCapped.Levers.Any.State.moved (s : State G) (h : ℕ) (i : Party G) (x : Next G) : State G :=
  { s.put h i x.u x.b with approved := x.ap ++ s.approved, flags := x.fl ++ s.flags }
/-- The state holds t, the identifier, the session u of i at the number h, and the books b of i. -/
structure Has (s : State G) (t : Vec 6 Fq) (gid : Dig) (h : ℕ) (i : Party G) (u : Session G) (b : Books G.ρ) : Prop where
  (key : s.key = some t) (gid : s.gid = some gid) (session : s.sessions[h]? = some (i, u)) (books : s.books i = b)
variable {s : State G} {t : Vec 6 Fq} {gid : Dig} {h : ℕ} {i : Party G} {b : Books G.ρ}
theorem Has.moved_self {u} (H : Has s t gid h i u b) : s.moved h i ⟨u, b, [], []⟩ = s := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 H.session
  simp only [State.moved, State.put, ← e, ← H.books, update_eq_self, List.set_getElem_self, List.nil_append]
theorem is_take {step : Party G → Session G → Step D (β × State G)} {u v s'} (H : Has s t gid h i u b) (k : Is O.rel (step i u).run (some (v, s'))) :
    Is O.rel (s.take D h step) (some v, s') := by rw [State.take, H.session]; exact k.map _
theorem is_gone {step : Party G → Session G → Step D (β × State G)} {u} (H : Has s t gid h i u b) (k : Is O.rel (step i u).run none) :
    Is O.rel (s.take D h step) (none, s.moved h i ⟨.gone, b.closed u.slots, [], []⟩) := by rw [State.take, H.session, ← H.books]; exact k.map _
variable (a : Rho × Mat) (key : Key G)
/-- The books have room for one more session. -/
def Room (b : Books G.ρ) : Prop := b.att + G.ρ.K ≤ G.ρ.Qa ∧ b.Holds G.ρ.ns
theorem is_open {u} (H : Has s t gid h i (.committed u) b) {S list} (F sums) (own : ∃ n, Signers.at S n = i ∧ list n = (u.cm, u.cm')) :
    Is O.rel (answer D a key (.open h F S list sums) s) (if Room b then some u.sd else none, s.moved h i (if Room b then
      ⟨.opened ⟨u, b.next, S, list, sums, O.C (.view gid (O.C (.file gid F)) S list sums), (a, t), F⟩, (b.opened G.ρ.ns).drawn G.ρ.K, [], []⟩
      else ⟨.gone, b.closed ∅, [], []⟩)) := by
  obtain rfl := H.books
  rw [answer]
  split_ifs with r <;> [refine is_take O H ?_; refine is_gone O H ?_] <;>
    refine .sbind H.gid (.sbind H.key (.congr (.obind (.obind (.test _) fun _ _ => (is_ask O _).lbind ((is_ask O _).lbind (.opure _))) fun _ _ => .opure _) ?_))
  · rw [if_pos ⟨own, r⟩]; rfl
  · rw [if_neg fun c => r c.2]; rfl
theorem is_refine {u} (H : Has s t gid h i (.opened u) b) {sds lows} (es) (e : O.lows gid u.S u.list sds = some lows) :
    Is O.rel (answer D a key (.refine h sds es) s) (some fun j => (O.kept a.2 u sds es lows j).map (·.1), s.moved h i
      ⟨.refined ⟨{ u with vw := O.C (.view2 u.vw sds es) }, lows, fun j => (O.kept a.2 u sds es lows j).map (·.2)⟩, b, [], []⟩) := by
  obtain rfl := H.books
  rw [answer]
  refine is_take O H ?_
  refine (.sbind H.gid (.congr (.obind (.obind (.oeach fun _ => (is_ask O _).lbind (.obind (.test _) fun _ _ => .need _)) fun _ _ =>
    Is.lbind (.each fun _ => .obind (.need _) fun _ _ => (is_ask O _).lbind (.obind (.need _) fun _ _ =>
      (is_ask O _).lbind (.obind (.need _) fun _ _ => .opure _))) ((is_ask O _).lbind (.opure _))) fun _ _ => .opure _) ?_))
  rw [Ora.lows] at e
  rw [e]; rfl
theorem is_reveal {u} (H : Has s t gid h i (.refined u) b) (msg) {live} (e : ∀ j, (live j).isSome → (u.kept j).isSome) :
    let mu := O.mu (.of a t) msg; let vw := O.C (.view3 u.vw mu live)
    Is O.rel (answer D a key (.reveal h msg live) s) (some (u.sd', O.sent i u.S vw), s.moved h i
      ⟨.revealed ⟨{ u with vw := vw }, mu, live⟩, b, [msg], []⟩) := by
  intro mu vw
  obtain rfl := H.books
  rw [answer]
  refine is_take O H ?_
  refine (.sbind H.key (.congr (.obind (.obind (.test _) fun _ _ => (is_digest O _ _).lbind ((is_ask O _).lbind
    (Is.lbind (.each (v := O.sent i u.S vw) fun l => ?_) (.opure _)))) fun _ _ => .opure _) ?_))
  · unfold Ora.sent; split_ifs
    exacts [is_codeTag O .., .pure _]
  · rw [if_pos e]; rfl
/-- The flags that a Sign sends set. -/
def flagsOf (i : Party G) (u : Revealed G) (r : Fin G.ρ.K → Option (Ready G.ρ × Bytes)) : List (Flag G) :=
  (List.finRange _).filterMap fun j => (r j).map fun x => (i, u.S, u.vw, j, x.1.input)
attribute [local irreducible] Ora.ch Ora.ct in
theorem is_sign {u} (H : Has s t gid h i (.revealed u) b) {sds tags pads} (e : O.highs gid u.S u.list sds = some pads)
    (e' : ∀ l ∈ u.S.honest.erase i, tags l = O.tagOf u.vw l i) : let r := O.ready i key u pads sds
    Is O.rel (answer D a key (.sign h sds tags) s) (some fun j => (r j).isSome, s.moved h i ⟨.flagged u.toOpened r, b, [], flagsOf i u r⟩) := by
  obtain rfl := H.books
  intro r
  rw [answer]
  have tagged : Is O.rel (discard (each _ fun l => if l ∈ u.S.honest.erase i then do test (tags l = (← Code.tag D u.vw l i)) else pure ()) :
      Step D Unit).run (some ()) := by
    refine .congr (.obind (f := fun _ => pure ()) (u := fun _ => some ()) (.oeach (v := fun _ => some ()) fun l => ?_) fun _ _ => .opure _) ?_
    · split_ifs with c
      exacts [(is_codeTag O ..).lbind ((Is.test _).congr (if_pos (e' l c))), .opure _]
    · rw [every_some fun _ => ()]; rfl
  refine is_take O H ?_
  refine (.sbind H.gid (.congr (.obind (.obind (.oeach fun _ => (is_ask O _).lbind (.obind (.test _) fun _ _ => .need _)) fun _ _ =>
    .obind tagged fun _ _ => Is.lift (.each fun _ => .obind (.need _) fun _ _ => .obind (.need _) fun _ _ => (Is.each fun _ => is_challengeOf O _ _).lbind
      ((is_ask O _).lbind (.obind (.need _) fun _ _ => (is_ask O _).lbind (.obind (.test _) fun _ _ => .opure _))))) fun _ _ => .opure _) ?_))
  rw [Ora.highs] at e
  rw [e]; rfl
/-- The response with no mask. -/
def plain (key : Key G) (i : Party G) (S : Signers G) (r : Ready G.ρ) : Masked := fun p => Int.cast ((r.y.1 + scale r.c (key.answering i S)) p)
theorem is_respond {u ready} (H : Has s t gid h i (.flagged u ready) b) {j r} (e : ready j = some r) : let ℓ := u.first + j % G.ρ.ns
    Is O.rel (answer D a key (.respond h j) s) (if b.MayAnswer ℓ then some (plain key i u.S r.1 + O.masks i u.S (O.C (.mask u.vw j r.2 r.1.c))) else none,
      s.moved h i (if b.MayAnswer ℓ then ⟨.flagged u ready, b.answered ℓ r.1.I r.1.c, [], []⟩ else
        ⟨.gone, b.closed (Ico u.first (u.first + G.ρ.ns)), [], []⟩)) := by
  intro ℓ
  rw [answer]
  have z : Is O.rel (respond D i key u j r) (plain key i u.S r.1 + O.masks i u.S (O.C (.mask u.vw j r.2 r.1.c))) := by
    refine (is_ask O _).bind (Is.bind (.each (v := fun l => if l ∈ u.S.honest.erase i then O.mask (min i l) (max i l) _ else 0) fun l => ?_) (.pure _))
    split_ifs
    exacts [is_mask O .., .pure _]
  obtain rfl := H.books
  split_ifs with r <;> [refine is_take O H ?_; refine is_gone O H ?_] <;>
    refine .sbind e (.congr (.obind (.test _) fun _ _ => z.lbind (.opure _)) ?_)
  · rw [if_pos r]; rfl
  · rw [if_neg r]; rfl
/-- Respond on an attempt with no flag ends the state. -/
theorem is_unready {u ready} (H : Has s t gid h i (.flagged u ready) b) {j} (e : ready j = none) :
    Is O.rel (answer D a key (.respond h j) s) (none, s.moved h i ⟨.gone, b.closed (Ico u.first (u.first + G.ρ.ns)), [], []⟩) := by
  rw [answer]
  refine is_gone O H ⟨fun o c => ?_⟩
  simp only [e] at c
  exact c
end RimeCapped.Levers.Any.Wit
