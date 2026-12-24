import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreCloseNextA
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreTied
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Next
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf echoAt quickAt stepOf bodyAt Same ownOf Brief quick_brief
  lookup_at lookup_ne lookup_mem)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Sealed.OnBytes.Core (lockAt script ready_stage ready_cases gap_own)
open MoulinHelped.Sealed.OnBytes.Core.Next (size_after share_congr stage_step accept_iff release_iff)
variable {w : Both W} {m : ℕ} {i j g : Party G} {v v₀ th th' prev : Dig} {o o' : Origin G} {H H' : Path G} {a a' b : Phase G} {ts ts' : List ℕ}
  {msg msg' : Bytes} {y : Vals} {Y : List Vals} {f f' : Bool}
theorem _root_.MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Both.At.unmoved {u} (a : w.At j o u H) (b : isBatch o.t) : o.ring.new = ∅ :=
  a.new.trans (by generalize o.t = t at b; cases t <;> first | rfl | cases b)
theorem admits' (b : isBatch o.t) (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) : Admits o.x.i (mine o.recs o.x.i) o.t := by
  have e : mine o.recs o.x.i = o.recs := by unfold mine Origin.recs; cases keyIn o.t <;> simp
  rw [e]
  rcases o with ⟨t, x, _, sh, _⟩
  cases t <;> first | cases b | skip
  rw [show everyone _ = _ from union_empty _] at mem
  refine ⟨ok, rfl, mem, ?_⟩
  simp only [share, State.share, Origin.recs, keyIn] at mem ⊢
  rw [if_pos mem]; simp
theorem began_form (b : w.Began j f v₀ o th H a ts msg) : a.party = j ∧ a.transcript.task = o.t.afterCommit ∧ Sessions.Rooted a.transcript.past ∧
    a.transcript = script o.t ((H.map (·.1)).drop (H.length - (lockAt o.t + 2))) := by
  obtain ⟨⟨rfl, -, ok, mem, -⟩, ps, bt, -, -, ph, rd, -⟩ := b
  have ad := admits' bt ok mem
  have run (H) : w.A o H = batchAt (formOf W) (narrow w.g) (keysOf w.g w.K o.x.i o.ring) o.recs o.t o.x (flat H) := if_pos (isBatch_iff.symm.trans bt)
  rw [run] at ph rd
  rcases H with _ | ⟨e, H⟩
  · exact ((OnBytes.Core.Sent.stage ad (OnBytes.Core.sent_nil ad)).2.2.2.1 rd).elim
  obtain ⟨y, sn⟩ := (ps e H rfl).2.2.1
  obtain ⟨-, -, -, -, -, c, pool, S, key, k, e₁, -, -, e₄, e₅, e₆, -, e₈⟩ := ready_stage ad (e := (e.1, e.2.1)) ⟨y, run H ▸ sn⟩ rd
  obtain ⟨-, -, -, c', -, p, tr, -⟩ := ready_cases ad rd
  cases e₁.symm.trans p
  rw [show (batchAt _ _ _ _ _ _ (flat (e :: H))).2.phases 0 = _ from p] at ph; cases ph
  exact ⟨e₄, e₅.trans e₆.symm, e₈, tr.trans (by simp [flat, comp_def])⟩
theorem began_same (A : w.s.seen.Apart) (T : True' w.g w.s.seen w.s.sends) (b : w.Began i f v₀ o th H a ts msg) (b' : w.Began j f' v₀ o' th' H' a' ts' msg') :
    f' = f ∧ th' = th ∧ ts' = ts ∧ msg' = msg ∧ o'.t = o.t ∧ o'.x.rid = o.x.rid ∧ a'.transcript = a.transcript ∧ (j = i → o' = o ∧ H' = H ∧ a' = a) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := opening_eq A b'.2.2.2.2.2.2.2.2.2 b.2.2.2.2.2.2.2.2.2
  obtain ⟨e₁, e₂, -, e₄, e₅, -⟩ := b'.1.across A b.1
  refine ⟨rfl, rfl, rfl, rfl, e₁, e₂, by rw [(began_form b').2.2.2, (began_form b).2.2.2, e₁, e₄, e₅], fun e => ?_⟩
  subst e
  obtain ⟨rfl, rfl⟩ := b'.1.same A T b.1
  exact ⟨rfl, rfl, Option.some.inj (b'.2.2.2.2.2.1.symm.trans b.2.2.2.2.2.1)⟩
theorem owed_eq (u S j) : w.s.owed u S j = ∑ k ∈ (S \ G.corrupt).erase j, ((w.first u k).1 - (w.first u k).2) :=
  sum_congr rfl fun k _ => by unfold Both.first; cases w.s.spoke.lookup (u, k) <;> simp
/-- A record on a context of the phase from v₀ has the data of this phase. -/
theorem record_of (h : w.Pre v m) (A : w.s.seen.Apart) (bg : w.Began i true v₀ o th H a ts msg) {u Z} (su : Summed w.s.seen v₀ u Z) {r}
    (e : w.B.spoke.lookup (u, j) = some r) : ∃ o' H' a', w.Began j true v₀ o' th H' a' ts msg ∧ o'.t = o.t ∧ o'.x.rid = o.x.rid ∧ w.Opened true v₀ j ∧
      r.1.proc.t = o.t ∧ (r.1.proc.phase r.2.1).1 = v₀ ∧
      (w.Line j o.x.rid → ∀ u' Z', Summed w.s.seen v₀ u' Z' → (w.B.spoke.lookup (u', j)).isSome → Z'.length = Z.length → u' = u) := by
  obtain ⟨v₁, o₁, th₁, H₁, a₁, ts₁, m₁, Y₁, b₁, p₁, p₂, p₃, -, -, -, -, p₇, -, p₉, -, -, -, -, ln⟩ := h.record u j r e
  obtain ⟨rfl, -, -, -, rfl⟩ := Summed.unique A p₁.2.2.2.2.2.2.2.2.2 bg.2.2.2.2.2.2.2.2.2 p₃ su
  obtain ⟨-, rfl, rfl, rfl, e₅, e₆, -⟩ := began_same A h.static.seen bg p₁
  exact ⟨o₁, H₁, a₁, p₁, e₅, e₆, p₂, p₇.1.trans e₅, by rw [p₉], fun l => (ln (e₆ ▸ l)).2⟩
theorem spoke_of (h : w.Pre v m) {u S} (c : w.s.Closed u S) (hj : j ∈ S \ G.corrupt) : ∃ r, w.B.spoke.lookup (u, j) = some r :=
  Option.isSome_iff_exists.1 ((h.spoke _).1 (c j hj))
/-- The game waits on the context before v. -/
theorem ahead (h : w.Pre v m) (A : w.s.seen.Apart) (c : w.Closing i g v v₀ o th H a ts msg (y :: Y) b) : ∃ prev, Summed w.s.seen v₀ prev Y ∧ prev ≠ v ∧
    w.s.Closed prev o.t.signers ∧ w.fedY v₀ = Y ∧ (∀ u, Summed w.s.seen v₀ u Y → w.s.Closed u o.t.signers → u = prev) ∧
    (∃ s k z, (.inl (.context prev s k y z), v) ∈ w.s.seen) ∧ ∀ j ∈ o.t.signers \ G.corrupt, w.Begun v₀ j := by
  have op := c.began.2.2.2.2.2.2.2.2.2
  obtain ⟨prev, s, k, su, z₀, cx⟩ := c.summed.tail
  have ne : prev ≠ v := fun e => by have := (Summed.unique A op op (e ▸ su) c.summed).2.2.2.2; simpa using congrArg List.length this
  have sp (j) (hj : j ∈ o.t.signers \ G.corrupt) : (w.B.spoke.lookup (prev, j)).isSome := by
    obtain ⟨r, e⟩ := spoke_of h c.closed hj
    obtain ⟨v₁, o₁, th₁, H₁, a₁, ts₁, m₁, Y₁, b₁, p₁, -, p₃, -, -, -, -, -, -, -, -, -, q, -⟩ := h.record v j r e
    obtain ⟨rfl, -, -, -, rfl⟩ := Summed.unique A p₁.2.2.2.2.2.2.2.2.2 op p₃ c.summed
    obtain ⟨q₁, q₂, -⟩ := q y Y rfl
    exact (context_eq A q₁ cx).1 ▸ q₂
  have cl : w.s.Closed prev o.t.signers := fun j hj => (h.spoke _).2 (sp j hj)
  have bn (j) (hj : j ∈ o.t.signers \ G.corrupt) : w.Begun v₀ j := by
    obtain ⟨r, e⟩ := spoke_of h cl hj
    obtain ⟨_, _, _, -, -, -, -, e₁, e₂, -⟩ := record_of h A c.began su e
    exact e₂ ▸ h.closed prev ne j r e (e₁ ▸ cl)
  have one {u Z} (su : Summed w.s.seen v₀ u Z) (cu : w.s.Closed u o.t.signers) {u' Z'} (su' : Summed w.s.seen v₀ u' Z') (cu' : w.s.Closed u' o.t.signers)
      (l : Z'.length = Z.length) : u' = u := by
    obtain ⟨r, e⟩ := spoke_of h cu c.good
    obtain ⟨_, _, _, -, -, -, -, -, -, ln⟩ := record_of h A c.began su e
    exact ln c.line u' Z' su' ((h.spoke _).1 (cu' g c.good)) l
  refine ⟨prev, su, ne, cl, ?_, fun u su' cu => one su cl su' cu rfl, ⟨s, k, z₀, cx⟩, bn⟩
  obtain ⟨n, e⟩ := Option.isSome_iff_exists.1 (bn g c.good)
  obtain ⟨-, f₁, o₁, th₁, H₁, a₁, ts₁, m₁, root, p₁, -, -, q⟩ := h.begun v₀ g n e
  obtain ⟨rfl, -, -, -, et, -⟩ := began_same A h.static.seen c.began p₁
  obtain ⟨⟨u, _, q₁, q₂, -, q₃, -⟩, q₄, q₅⟩ := (if_pos rfl).mp q
  rw [et] at q₃ q₄ q₅
  obtain ⟨P, e⟩ := q₅ prev Y ne su cl
  rcases P.eq_nil_or_concat with rfl | ⟨P, y', rfl⟩
  · exact e.symm
  rw [List.concat_eq_append, List.append_assoc] at e
  rcases P.eq_nil_or_concat with rfl | ⟨P, y'', rfl⟩
  · exact (q₁ (one c.summed c.closed q₂ q₃ (by rw [← e]; rfl))).elim
  · obtain ⟨u', r₁, r₂, r₃, -⟩ := q₄ y'' (y' :: Y) ⟨P, by rw [← e]; simp⟩
    exact (r₁ (one c.summed c.closed r₂ r₃ rfl)).elim
/-- What the relation keeps of signer j. -/
def Kept (w : Both W) (v v₀ : Dig) (o : Origin G) (th : Dig) (ts : List ℕ) (msg : Bytes) (b : Phase G) (j : Party G) (s : Stand G) : Prop :=
  w.B.phases.lookup (v₀, j) = some s.n ∧ (w.first v j).1 = bodyAt s.b + s.κ ∧ stepOf s.b = stepOf b ∧
    ∃ o' H', w.Began j true v₀ o' th H' s.a ts msg ∧ o'.x.rid = o.x.rid ∧ s.d = owedAt w.g w.K o' s.a
theorem seat_of (h : w.Pre v m) (A : w.s.seen.Apart) (c : w.Closing i g v v₀ o th H a ts msg (y :: Y) b) (su : Summed w.s.seen v₀ prev Y)
    (fed : w.fedY v₀ = Y) (one : ∀ u, Summed w.s.seen v₀ u Y → w.s.Closed u o.t.signers → u = prev) {s k z₀} (cx : (.inl (.context prev s k y z₀), v) ∈ w.s.seen)
    {root δ b₀} (rt : w.B.roots.lookup o.x.rid = some (o.t, root)) (gp : w.B.gap.lookup prev = some δ) (q₀ : w.Q a ts msg Y = some b₀)
    (hj : j ∈ o.t.signers \ G.corrupt) (bn : w.Begun v₀ j) {B : Books W} (e₁ : B.phases = w.B.phases) (e₂ : B.gap = w.B.gap) (e₃ : B.shown = w.B.shown)
    {lk : Seat G × ℕ × Dig × Vals} (hl : ∃ f ∈ w.B.spoke.lookup (v, j), lk.1 = f.1 ∧ lk.2.1 = f.2.1 ∧ lk.2.2.1 = f.2.2.1) :
    ((∀ c, (δ c).1 = 0) ∧ (Y.length ≠ 2 → δ = 0)) ∧ ∃ st : Stand G, Fit' w.g w.z (firstOf root o.x.rid) o.t.afterCommit (rooted (firstOf root o.x.rid) b₀.transcript)
      v v₀ prev ts msg Y y δ (sizeOf o.t ts (stepOf b)) (ownOf b) j lk st ∧ Booked w.g B v v₀ prev δ j lk st ∧ Kept w v v₀ o th ts msg b j st := by
  have op := c.began.2.2.2.2.2.2.2.2.2
  have T := h.static.seen
  have step {j r} (e : w.B.spoke.lookup (v, j) = some r) := h.record v j r e
  obtain ⟨r, er, l₁, l₂, l₃⟩ := hl
  obtain ⟨v₁, o₁, th₁, H₁, a₁, ts₁, m₁, Y₁, b₁, p₁, -, p₃, p₄, p₅, -, -, ⟨p₇, p₈, pr⟩, -, p₉, ⟨b', hb', lk', -⟩, ⟨pl, hp, pp, hpp, u₁, u₂, u₃⟩, q, -⟩ := step er
  obtain ⟨rfl, -, -, -, rfl⟩ := Summed.unique A p₁.2.2.2.2.2.2.2.2.2 op p₃ c.summed
  obtain ⟨-, rfl, rfl, rfl, et, e₆, e₇, -⟩ := began_same A T c.began p₁
  obtain ⟨q₁, -, q₃⟩ := q y Y rfl
  obtain ⟨ep, es, -⟩ := context_eq A q₁ cx
  have es' : stepOf b₁ = stepOf b := by
    obtain ⟨r', er'⟩ := Option.isSome_iff_exists.1 c.spoke
    obtain ⟨v₂, o₂, th₂, H₂, a₂, ts₂, m₂, Y₂, b₂, s₁, -, s₃, s₄, -, -, -, -, -, -, -, -, s₅, -⟩ := step er'
    obtain ⟨rfl, -, -, -, rfl⟩ := Summed.unique A s₁.2.2.2.2.2.2.2.2.2 op s₃ c.summed
    obtain ⟨-, -, rfl, rfl, -, -, -, e⟩ := began_same A T c.began s₁
    obtain ⟨-, -, rfl⟩ := e rfl
    cases s₄.symm.trans c.quick
    exact es.trans (context_eq A (s₅ y Y rfl).1 cx).2.1.symm
  obtain ⟨n, en⟩ := Option.isSome_iff_exists.1 bn
  obtain ⟨-, f₂, o₂, th₂, H₂, a₂, ts₂, m₂, root₂, s₁, s₂, -, s₄⟩ := h.begun _ j n en
  obtain ⟨rfl, -, rfl, rfl, -, -, -, e⟩ := began_same A T p₁ s₁
  obtain ⟨rfl, -, rfl⟩ := e rfl
  obtain rfl : root₂ = root := by rw [e₆, rt] at s₂; exact (Prod.mk.inj (Option.some.inj s₂)).2.symm
  rw [← et] at one hj ⊢
  rw [← e₆]
  obtain ⟨⟨u, c₀, -, z₂, z₃, z₄, -, -, z₇⟩, -⟩ := (if_pos rfl).mp s₄
  rw [fed] at z₂ z₃ z₇
  obtain rfl := one u z₂ z₄
  have le := (stage_step p₄).2
  obtain ⟨π, y₁, y₂, y₃, y₄⟩ := z₇ (by simp at le; omega)
  obtain ⟨fm₁, fm₂, -, -⟩ := began_form p₁
  have sh : Shows B w.K := fun i j u => by rw [e₃]; exact h.static.shown i j u
  have ej : o₂.x.i = j := p₁.1.1
  have kn (u S σ) : rights w.g (B.known j r.1.ring u S) σ = .pure (known w.g w.K o₂ u S, σ) := by rw [pr, ← ej]; exact known_eq sh ..
  refine ⟨⟨(y₄ δ gp).1, fun l => (y₄ δ gp).2 fun u => l ((stage_step z₃).1.symm.trans ((accept_iff _).1 u))⟩,
    ⟨a₂, c₀, b₁, n, owedAt w.g w.K o₂ a₂, (w.first u j).1 + π j, known w.g w.K o₂ v o₂.t.signers⟩,
    ⟨z₃, p₄, y₂, fm₁, fm₂, ?_, by rw [size_after, es'], by rw [ownOf, ownOf, es'], fun l k ow => ?_, ⟨b', by rw [l₁, l₂]; exact hb', lk'⟩,
      by rw [l₁, l₂, p₉], l₃.trans ep⟩, ⟨by rw [e₁]; exact en, by rw [e₂]; exact gp, fun σ => by rw [l₁, p₇]; exact kn .., fun σ => ?_⟩,
    en, p₅, es', o₂, H₁, p₁, e₆, rfl⟩
  · obtain ⟨_, _, B₁⟩ := quick_brief z₃; obtain ⟨_, _, B₂⟩ := quick_brief q₀
    show rooted _ c₀.transcript = _
    rw [B₁.script, B₂.script, e₇]
  · rw [after_signers, size_after] at ow
    obtain ⟨tv, et⟩ : ∃ tv, stepOf c₀ = .accept tv := by
      have := (stage_step z₃).1.trans l
      cases e : stepOf c₀ <;> rw [e] at this <;> first | exact ⟨_, rfl⟩ | cases this
    have v₁ := ((q₃ c₀ z₃).2 ((release_iff _).2 ((stage_step p₄).1.trans (by simp [l])))).2 k ow
    rw [et] at ow y₃
    have v₂ := gap_own sdiff_subset hj (fun k => (w.first u k).1) π (fun k => (w.first u k).2) y₁ ow
    rw [gp] at y₃
    rw [ep, owed_eq] at v₁
    rw [← show δ = _ from Option.some.inj y₃] at v₂
    show ((y + δ) k).2 + (((w.first u j).1 + π j) k).2 = 0
    rw [Pi.add_apply, Prod.snd_add, add_assoc, v₂]; exact v₁
  · have rid : r.1.proc.rid = o₂.x.rid := congrArg (·.rid) p₈
    simp only [Books.owed, l₁, Option.mem_def.1 hp, Option.elim_some, p₇, owedAt, OnBytes.Core.owedAt, Option.mem_def.1 hpp, u₁]
    refine (rights_then _ (rights_cell ..)).trans ((rights_then _ (kn ..)).trans ?_)
    rw [rights_pure, share_congr _ _ u₂ u₃, ej, l₁, rid, u₂, known, ej]; rfl
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Next
