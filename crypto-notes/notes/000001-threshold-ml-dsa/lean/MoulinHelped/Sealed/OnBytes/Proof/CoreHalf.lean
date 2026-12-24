import MoulinHelped.Sealed.OnBytes.Proof.CoreGive
import MoulinHelped.Sealed.OnBytes.Proof.CoreMark
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i j : Party G} {t : Task G} {x : Sown G} {v : Dig} {r : Broadcast G} {H : Hist G} {f : Formed G} {E : Party G → Prop}

/-! # The relation while a round opens

Between the last tags on a hash v and the end of the step, the parties that E names have not yet given their reply to the game,
the streams are not set, and party i has not sent its string. -/
namespace Both
variable (w)
def ViewHalf (v₀ : Dig) (i : Party G) (E : Party G → Prop) (v : Dig) (j : Party G) (f : Formed G) : Prop := ∃ t x r H,
  let H' := (r, f.2) :: H; let S := taggers t (H'.length + 1); let m := bytesAt D w.g w.K w.S.recs t x H' v; let y := w.word t x H'
  w.At j t x v H' ∧ w.Passed j t x v H' ∧ w.Known t x ∧ w.Says t x H' ∧ j ∈ S ∧ w.Aged j x.rid (H'.length + 1) ∧
  f.1.t = t ∧ f.1.sown j = x ∧ f.1.th = v ∧ f.1.past = H'.map (·.1) ∧ Shade (w.A t x H').2 f.1.memory ∧ w.Held .view v j S m ∧
  ((v, j) ≠ (v₀, i) → w.B.sent.lookup (v, j) = some (under (w.pad .view v j S) (List.replicate 48 0 ++ m))) ∧
  (w.B.Whole .view v S → ¬ (v = v₀ ∧ E j) → w.Spoke v j y ∧ (j ∈ echoAt (w.A t x H').2 → ∀ k, (j, k, v, D.wire.said (faceOf (w.A t x H').2 0) j (y.entry k)) ∈ w.B.made)) ∧
  (w.B.Whole .view v S → v = v₀ → E j → w.B.said.lookup (v, j) = none ∧ ((w.B.failed.lookup (x.rid, j)).isSome → H'.length + 1 < lockAt t) ∧
    (w.B.failed.lookup (x.rid, j) = none → w.Sent t x H' → ∀ p, w.B.base.lookup (x.rid, j) = some p → ∃ root, w.B.roots.lookup x.rid = some (t, root) ∧
      p.ready = false ∧ Mirror w.z (firstReply root x.rid) t (lined w.g w.K j x.rid) (fun _ => False) p (w.A t x H).2 ∧
      ∀ v' t' x' H'', v' ≠ v → w.At j t' x' v' H'' → x'.rid = x.rid → H'' ≠ [] → j ∈ taggers t' (H''.length + 1) →
        w.B.Whole .view v' (taggers t' (H''.length + 1)) → x' = x ∧ H'' <:+ H))
def BaseHalf (v₀ : Dig) (E : Party G → Prop) (rid : Dig) (j : Party G) (p : Base G) : Prop := ∃ t root x v H,
  w.B.roots.lookup rid = some (t, root) ∧ root j = .inl p.no ∧
  w.At j t x v H ∧ x.rid = rid ∧ w.B.dealt.lookup (rid, j) = some (w.msg t x []) ∧ (w.B.failed.lookup (rid, j) = none →
    w.Open t v H ∧ w.Sent t x H ∧ (∀ v' t' x' H', ¬ (v' = v₀ ∧ E j) → w.At j t' x' v' H' → x'.rid = rid → H' ≠ [] → j ∈ taggers t' (H'.length + 1) →
      w.B.Whole .view v' (taggers t' (H'.length + 1)) → x' = x ∧ (H' <:+ H ∨ p.ready ∧ H'.tail = H)) ∧
    if p.ready then ∃ r list th, (.inl (.view v r list), th) ∈ w.s.seen ∧ ready (w.A t x ((r, 0) :: H)).2 ∧
        (∀ k ∈ t.signers \ G.corrupt, w.B.Gave .view th k) ∧
        (∀ f v₀ t' x' th' H' a ts m, w.Began j f v₀ t' x' th' H' a ts m → w.Begun v₀ j → x'.rid = rid → th' = th) ∧
        Mirror w.z (firstReply root rid) t (lined w.g w.K j rid) (fun τ => ∃ f v₀ ts m, w.Begun v₀ j ∧ (.inl (.opening th f ts m), v₀) ∈ w.s.seen ∧ τ ∈ ts) p
          (w.A t x ((r, 0) :: H)).2
    else (∀ f v₀ t' x' th' H' a ts m, w.Began j f v₀ t' x' th' H' a ts m → w.Begun v₀ j → x'.rid ≠ rid) ∧
      Mirror w.z (firstReply root rid) t (lined w.g w.K j rid) (fun _ => False) p (w.A t x H).2)
structure Half (m : ℕ) (v₀ : Dig) (i : Party G) (E : Party G → Prop) : Prop where
  (static : w.Static m) (tags : w.Tags) (phases : w.Phases) (pads : w.Pads) (apart : Apart w.s.seen)
  /-- The seals are right once the streams are. -/
  seals : ∀ pads, (∀ l y v i P, pads.lookup (l, y, v, i) = some P ↔
    ∃ S, w.s.formed.lookup (l, v, i) = some S ∧ w.s.held.lookup (l, v, i) = some (y, P) ∧ w.s.Whole l v S) →
    Seals { w with B := { w.B with pads := pads } }
  gave : ∀ l v j, w.s.Gave l v j ↔ w.B.Gave l v j
  view : ∀ v j f, w.B.formed.lookup (.view, v, j) = some f → w.ViewHalf v₀ i E v j f
  fail : ∀ rid j f, w.B.formed.lookup (.failed, rid, j) = some f → w.FailRec rid j f
  line : ∀ j v t x H v' t' x' H', w.Line j x.rid → w.B.Gave .view v j → w.B.Gave .view v' j → w.At j t x v H → w.At j t' x' v' H' →
    x'.rid = x.rid → H'.length = H.length → v' = v
  failed : ∀ rid j κ, w.B.failed.lookup (rid, j) = some κ → κ = lined w.g w.K j rid ∧
    ∃ t nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen ∧ t.Ok ∧ Batched t ∧ j ∈ t.parties ∧ w.B.Whole .failed rid t.parties
  base : ∀ rid j p, w.B.base.lookup (rid, j) = some p → w.BaseHalf v₀ E rid j p
  dealt : ∀ c, (w.B.dealt.lookup c).isSome ↔ (w.B.base.lookup c).isSome
  roots : ∀ rid t root, w.B.roots.lookup rid = some (t, root) → (∃ nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen) ∧ t.Ok ∧ Batched t ∧
    (∀ j c, root j = .inl c → c < w.z.1.runs.length) ∧
    (∀ j ∈ t.parties \ G.corrupt, (w.z.2.share t j).isSome → ∃ c, root j = .inl c ∧ (w.B.dealt.lookup (rid, j) = none → w.z.1.runs[c]? = some (freshRun j t))) ∧
    ∀ T ∈ w.z.1.tables.lookup (sidOf t root rid), ∀ a b, Shut (pairOf a b) → 
      let y := Core.base w.g (.streams (w.g (.inl (.key rid (pairOf a b)))) a b)
      T a b = if a < b then update y .online (w.g (.inl (.lane rid (a, b)))) else y
  once : ∀ rid t root j rid' t' root' j' c, w.B.roots.lookup rid = some (t, root) → w.B.roots.lookup rid' = some (t', root') →
    root j = .inl c → root' j' = .inl c → rid = rid' ∧ j = j'
  procs : ∀ i ∉ G.corrupt, ∀ p, (w.S.desk i).procs p = none ∧ (w.B.desk i).procs p = none ∨
    ∃ a a', (w.S.desk i).procs p = some a ∧ (w.B.desk i).procs p = some a' ∧ w.ProcOk i a a'
/-- Party i is about to send for the first time on v, after H with the reply r. -/
structure Sending (i : Party G) (t : Task G) (x : Sown G) (v : Dig) (r : Broadcast G) (H : Hist G) (f : Formed G) : Prop where
  (at' : w.At i t x v ((r, f.2) :: H)) (passed : w.Passed i t x v ((r, f.2) :: H)) (known : w.Known t x) (sent : w.Says t x ((r, f.2) :: H))
  (mem : i ∈ taggers t (H.length + 2)) (aged : w.Aged i x.rid (H.length + 2)) (task : f.1.t = t) (sown : f.1.sown i = x) (th : f.1.th = v)
  (past : f.1.past = ((r, f.2) :: H).map (·.1)) (shade : Shade (w.A t x ((r, f.2) :: H)).2 f.1.memory) (new : ¬ w.B.Gave .view v i)
  top : w.Line i x.rid → ¬ w.B.Gave .failed x.rid i ∧ ∀ v' t' x' H', w.B.Gave .view v' i → w.At i t' x' v' H' → x'.rid = x.rid → H'.length ≤ H.length
  good : ∃ g ∈ t.signers \ G.corrupt, w.Line g x.rid
/-- The state after the tags of i on v. -/
def tagged' (i : Party G) (t : Task G) (x : Sown G) (v : Dig) (r : Broadcast G) (H : Hist G) (f : Formed G) : Both D :=
  let y := w.A t x ((r, f.2) :: H)
  { w with
    s := Mid.closed w.g true i { w.s with made := madeBy D i v 0 y ++ w.s.made } .view v (taggers t (H.length + 2)) (bytesAt D w.g w.K w.S.recs t x ((r, f.2) :: H) v)
    B := marks w.B w.g w.K i .view v (taggers t (H.length + 2)) f }
variable {w}
theorem At.admits (a : w.At j t x v H) : Admits x.i (mine w.S.recs x.i) t := by rw [a.1]; exact a.2.2.1
theorem At.tail {e} (a : w.At j t x v (e :: H)) : ∃ u, w.At j t x u H ∧ Before w.s.seen u v :=
  let ⟨u, list, p, q⟩ := a.2.2.2.tail; ⟨u, ⟨a.1, a.2.1, a.2.2.1, p⟩, _, list, q⟩
/-- A phase that was opened has its record. -/
theorem began_from (tg : w.Tags) (pd : w.Pads) (A : Apart w.s.seen) {k v₀ th a ts msg} (s : w.Opened k v₀ j) (a₁ : w.At j t x th H)
    (o₁ : (.inl (.opening th k ts msg), v₀) ∈ w.s.seen) (ea : ((w.A t x H).2.phases 0).map (armed w.g w.K t j x.rid) = some a) :
    w.Began j k v₀ t x th H a ts msg := by
  have back {k' t₀ x₀ th₀ H₀ a₀ ts₀ m₀} (b₀ : w.Began j k' v₀ t₀ x₀ th₀ H₀ a₀ ts₀ m₀) : w.Began j k v₀ t x th H a ts msg := by
    cases Heard.Apart.eq A b₀.seen o₁
    obtain ⟨rfl, rfl, rfl⟩ := At.same A b₀.1 a₁
    cases b₀.2.2.2.2.1.symm.trans ea
    exact b₀
  cases k
  · obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (show (w.B.said.lookup (v₀, j)).isSome from s)
    rcases tg.true v₀ j y u with ⟨t₀, x₀, H₀, a₀, -⟩ | ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
    · exact (Led.ne_tied A o₁ .first a₀.2.2.2).elim
    obtain ⟨rfl, -⟩ := Led.unique A b₀.seen o₁ ld .first
    exact back b₀
  · obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (show (w.B.spoke.lookup (v₀, j)).isSome from s)
    obtain ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, Y, c, b₀, -, sm, -⟩ := pd.record v₀ j y u
    obtain ⟨rfl, -⟩ := Summed.one A b₀.seen o₁ sm .first
    exact back b₀
theorem begun_opened (ph : w.Phases) {v₀} (b : w.Begun v₀ j) : ∃ k t x th H a ts msg, w.Began j k v₀ t x th H a ts msg ∧ w.Opened k v₀ j := by
  obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 b
  obtain ⟨-, k, t, x, th, H, a, ts, msg, root, bg, -, all, -⟩ := ph.begun v₀ j n u
  refine ⟨k, t, x, th, H, a, ts, msg, bg, (all j (mem_sdiff.2 ⟨?_, bg.1.2.1⟩)).2⟩
  split
  exacts [bg.2.2.2.2.2.2.2.1 ‹_›, bg.2.2.1]
/-- The same for a phase that has begun in the game. -/
theorem began_begun (ph : w.Phases) (A : Apart w.s.seen) {k v₀ th a ts msg} (s : w.Begun v₀ j) (a₁ : w.At j t x th H)
    (o₁ : (.inl (.opening th k ts msg), v₀) ∈ w.s.seen) (ea : ((w.A t x H).2.phases 0).map (armed w.g w.K t j x.rid) = some a) :
    w.Began j k v₀ t x th H a ts msg := by
  obtain ⟨_, _, _, _, _, _, _, _, b₀, -⟩ := begun_opened ph s
  cases Heard.Apart.eq A b₀.seen o₁
  obtain ⟨rfl, rfl, rfl⟩ := At.same A b₀.1 a₁
  cases b₀.2.2.2.2.1.symm.trans ea
  exact b₀
theorem Half.gave_at (h : w.Half m v i E) {g u} (a : w.At j t x u H) (q : w.B.Gave .view u g) :
    ∃ x' H', w.At g t x' u H' ∧ x'.rid = x.rid ∧ H'.length = H.length := by
  obtain ⟨f, q⟩ := Option.isSome_iff_exists.1 q
  obtain ⟨t₀, x₀, r, H₀, a₀, -⟩ := h.view u g f q
  obtain ⟨rfl, e₂, -, e₄⟩ := a₀.2.2.2.across h.apart a.2.2.2
  exact ⟨x₀, _, a₀, e₂, by simpa using congrArg List.length e₄⟩
/-- The relation is the case in which no round opens. -/
theorem Inv.half (h : w.Inv m) (A : Apart w.s.seen) : w.Half m v i fun _ => False := by
  obtain ⟨st, sl, rc, tg, ph, rn, pd, pr⟩ := h
  refine ⟨st, tg, ph, pd, A, fun pads hp => { sl with pads := hp }, sl.gave, fun v' j f u => ?_, rc.fail, rc.line, rc.failed, fun rid j p u => ?_, rn.dealt, rn.roots, rn.once, pr⟩
  · obtain ⟨t', x', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅⟩ := rc.view v' j f u
    exact ⟨t', x', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, fun _ => q₄, fun o _ => q₅ o, fun _ _ e => e.elim⟩
  · obtain ⟨t', root, x', v', H', p₁, p₂, p₃, p₄, p₅, p₆⟩ := rn.base rid j p u
    exact ⟨t', root, x', v', H', p₁, p₂, p₃, p₄, p₅, fun nf => let ⟨q₁, q₂, q₃, q₄⟩ := p₆ nf; ⟨q₁, q₂, fun v₂ t₂ x₂ H₂ _ => q₃ v₂ t₂ x₂ H₂, q₄⟩⟩
theorem Half.inv (h : w.Half m v i fun _ => False) (sl : w.Seals) (new : ¬ w.B.Gave .view v i) : w.Inv m := by
  refine ⟨h.static, sl, ⟨fun v' j f u => ?_, h.fail, h.line, h.failed⟩, h.tags, h.phases, ⟨fun rid j p u => ?_, h.dealt, h.roots, h.once⟩, h.pads, h.procs⟩
  · obtain ⟨t', x', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, -⟩ := h.view v' j f u
    exact ⟨t', x', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄ fun e => new (by cases e; rw [Books.Gave, u]; rfl), fun o => q₅ o fun e => e.2⟩
  · obtain ⟨t', root, x', v', H', p₁, p₂, p₃, p₄, p₅, p₆⟩ := h.base rid j p u
    exact ⟨t', root, x', v', H', p₁, p₂, p₃, p₄, p₅, fun nf => let ⟨q₁, q₂, q₃, q₄⟩ := p₆ nf; ⟨q₁, q₂, fun v₂ t₂ x₂ H₂ => q₃ v₂ t₂ x₂ H₂ fun e => e.2, q₄⟩⟩
end Both
end MoulinHelped.Sealed.OnBytes.Core
