import MoulinHelped.Sealed.OnBytes.Proof.CoreCloseNextA
import MoulinHelped.Sealed.OnBytes.Proof.CoreInner
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core.Next
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i j g : Party G} {v v₀ th th' prev : Dig} {t t' : Task G} {x x' : Sown G} {H H' : Hist G} {a a' b : Phase G} {ts ts' : List ℕ}
  {msg msg' : Bytes} {y : Vals} {Y : List Vals} {f f' : Bool}

theorem look_out {A C : Type} [BEq A] [LawfulBEq A] {M l : List (A × C)} {k} (h : ∀ x ∈ M, x.1 ≠ k) : (M ++ l).lookup k = l.lookup k := by
  induction M with
  | nil => rfl
  | cons x M ih => rw [List.cons_append, List.lookup_cons, beq_false_of_ne (h x (.head _)).symm]; exact ih fun x u => h x (.tail _ u)
theorem look_in {A C : Type} [BEq A] [LawfulBEq A] {M l : List (A × C)} {k c} (h : ∀ x ∈ M, x.1 = k → x.2 = c) (u : ∃ x ∈ M, x.1 = k) : (M ++ l).lookup k = some c := by
  induction M with
  | nil => obtain ⟨_, u, -⟩ := u; cases u
  | cons x M ih =>
    by_cases e : x.1 = k
    · rw [List.cons_append, List.lookup_cons, ← e, beq_self_eq_true, h x (.head _) e]
    · rw [List.cons_append, List.lookup_cons, beq_false_of_ne (Ne.symm e)]
      exact ih (fun x u => h x (.tail _ u)) (u.imp fun z u => ⟨(List.mem_cons.1 u.1).resolve_left fun (e' : z = x) => e (by rw [← e']; exact u.2), u.2⟩)
theorem script_inj {Y Y' : List Vals} {q q' : Broadcast G} {R R'} (n : q.request.1 ≠ []) (n' : q'.request.1 ≠ [])
    (e : Y.map (fun y => ({ sum := y } : Broadcast G)) ++ q :: R = Y'.map (fun y => ({ sum := y } : Broadcast G)) ++ q' :: R') : q = q' ∧ R = R' := by
  induction Y generalizing Y' with
  | nil => cases Y' with
    | nil => exact List.cons.inj e
    | cons => exact (n (by rw [(List.cons.inj e).1])).elim
  | cons y Y ih => cases Y' with
    | nil => exact (n' (by rw [← (List.cons.inj e).1])).elim
    | cons => exact ih (List.cons.inj e).2
theorem size_after (t : Task G) (ts s) : sizeOf t.afterCommit ts s = sizeOf t ts s := by cases s <;> simp only [sizeOf, after_signers]
theorem share_congr (t : Task G) (i) {p p' : ReadyBatch} (e : p.maskedKey = p'.maskedKey) (e' : p.A = p'.A) (o) : depositShare t i p o = depositShare t i p' o := by
  simp only [depositShare, depositProducts, attemptProducts, e, e']
theorem began_form (b : w.Began j f v₀ t x th H a ts msg) : a.party = j ∧ a.transcript.task = t.afterCommit ∧ Sessions.Rooted a.transcript.past ∧
    scriptOf (w.A t x H).2 = some a.transcript := by
  obtain ⟨⟨rfl, -, ad, -⟩, ps, -, -, ph, rd, -⟩ := b
  rcases H with _ | ⟨e, H⟩
  · exact ((Core.Sent.stage ad (sent_nil ad)).2.2.2.1 rd).elim
  obtain ⟨-, -, -, -, -, c, pool, S, key, k, e₁, -, -, e₄, e₅, e₆, -, e₈⟩ := ready_stage ad (ps e H rfl).2.2.1 rd
  rw [e₁] at ph; cases ph
  exact ⟨e₄, e₅.trans e₆.symm, e₈, by simp only [scriptOf, e₁]; rfl⟩
theorem began_same (A : Apart w.s.seen) (b : w.Began i f v₀ t x th H a ts msg) (b' : w.Began j f' v₀ t' x' th' H' a' ts' msg') :
    f' = f ∧ th' = th ∧ ts' = ts ∧ msg' = msg ∧ t' = t ∧ x'.rid = x.rid ∧ a'.transcript = a.transcript ∧ (j = i → x' = x ∧ H' = H ∧ a' = a) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := opening_eq A b'.2.2.2.2.2.2.2.2 b.2.2.2.2.2.2.2.2
  obtain ⟨rfl, e₂, -, e₄⟩ := b'.1.2.2.2.across A b.1.2.2.2
  refine ⟨rfl, rfl, rfl, rfl, rfl, e₂, ?_, fun e => ?_⟩
  · have := script_eq (b.1.1.symm ▸ b.1.2.2.1) (b'.1.1.symm ▸ b'.1.2.2.1) e₄ (.inr b.2.2.2.2.2.1) (.inr b'.2.2.2.2.2.1)
    exact Option.some.inj ((began_form b').2.2.2.symm.trans (this.trans (began_form b).2.2.2))
  · subst e
    obtain ⟨-, rfl, rfl⟩ := b'.1.2.2.2.same A b.1.2.2.2 (b'.1.1.trans b.1.1.symm)
    exact ⟨rfl, rfl, Option.some.inj (b'.2.2.2.2.1.symm.trans b.2.2.2.2.1)⟩
theorem stage_step {o a b ts msg Y} (h : quickAt (G := G) o a ts msg Y = some b) : stageOf (stepOf b) = Y.length ∧ Y.length ≤ 3 := by
  obtain ⟨f, k, B⟩ := quick_brief h
  exact ⟨by simp only [stepOf, B.head, Option.elim_some, B.stage], B.le⟩
theorem accept_iff (s : Step) : (s matches .accept _ : Bool) = true ↔ stageOf s = 2 := by cases s <;> simp [stageOf]
theorem release_iff (s : Step) : (s matches .release _ : Bool) = true ↔ stageOf s = 3 := by cases s <;> simp [stageOf]
theorem owed_eq (u S j) : w.s.owed u S j = ∑ k ∈ (S \ G.corrupt).erase j, ((w.first u k).1 - (w.first u k).2) :=
  sum_congr rfl fun k _ => by unfold Both.first; cases w.s.spoke.lookup (u, k) <;> simp
/-- A record on a context of the phase from v₀ has the data of this phase. -/
theorem record_of (h : w.Pre v m) (A : Apart w.s.seen) (bg : w.Began i true v₀ t x th H a ts msg) {u Z} (su : Summed w.s.seen v₀ u Z) {r}
    (e : w.B.spoke.lookup (u, j) = some r) : ∃ x' H' a', w.Began j true v₀ t x' th H' a' ts msg ∧ x'.rid = x.rid ∧ w.Opened true v₀ j ∧ r.1.t = t ∧
      (r.1.phase r.2.1).1 = v₀ ∧ (w.Line j x.rid → ∀ u' Z', Summed w.s.seen v₀ u' Z' → (w.B.spoke.lookup (u', j)).isSome → Z'.length = Z.length → u' = u) := by
  obtain ⟨v₁, t₁, x₁, th₁, H₁, a₁, ts₁, m₁, Y₁, b₁, p₁, p₂, p₃, -, -, -, -, p₇, -, -, p₉, -, -, -, -, ln⟩ := h.record u j r e
  obtain ⟨rfl, -, -, -, rfl⟩ := Summed.unique A p₁.2.2.2.2.2.2.2.2 bg.2.2.2.2.2.2.2.2 p₃ su
  obtain ⟨-, rfl, rfl, rfl, rfl, e₆, -⟩ := began_same A bg p₁
  exact ⟨x₁, H₁, a₁, p₁, e₆, p₂, p₇, by rw [p₉], fun l => (ln (e₆ ▸ l)).2⟩
theorem spoke_of (h : w.Pre v m) {u S} (c : w.s.Closed u S) (hj : j ∈ S \ G.corrupt) : ∃ r, w.B.spoke.lookup (u, j) = some r :=
  Option.isSome_iff_exists.1 ((h.spoke _).1 (c j hj))
/-- The game waits on the context before v. -/
theorem ahead (h : w.Pre v m) (A : Apart w.s.seen) (c : w.Closing i g v v₀ t x th H a ts msg (y :: Y) b) : ∃ prev, Summed w.s.seen v₀ prev Y ∧ prev ≠ v ∧
    w.s.Closed prev t.signers ∧ w.fedY v₀ = Y ∧ (∀ u, Summed w.s.seen v₀ u Y → w.s.Closed u t.signers → u = prev) ∧
    (∃ s k z, (.inl (.context prev s k y z), v) ∈ w.s.seen) ∧ ∀ j ∈ t.signers \ G.corrupt, w.Begun v₀ j := by
  have o := c.began.2.2.2.2.2.2.2.2
  obtain ⟨prev, s, k, su, z₀, cx⟩ := c.summed.tail
  have ne : prev ≠ v := fun e => by have := (Summed.unique A o o (e ▸ su) c.summed).2.2.2.2; simpa using congrArg List.length this
  have sp (j) (hj : j ∈ t.signers \ G.corrupt) : (w.B.spoke.lookup (prev, j)).isSome := by
    obtain ⟨r, e⟩ := spoke_of h c.closed hj
    obtain ⟨v₁, t₁, x₁, th₁, H₁, a₁, ts₁, m₁, Y₁, b₁, p₁, -, p₃, -, -, -, -, -, -, -, -, -, -, q, -⟩ := h.record v j r e
    obtain ⟨rfl, -, -, -, rfl⟩ := Summed.unique A p₁.2.2.2.2.2.2.2.2 o p₃ c.summed
    obtain ⟨q₁, q₂, -⟩ := q y Y rfl
    exact (context_eq A q₁ cx).1 ▸ q₂
  have cl : w.s.Closed prev t.signers := fun j hj => (h.spoke _).2 (sp j hj)
  have bn (j) (hj : j ∈ t.signers \ G.corrupt) : w.Begun v₀ j := by
    obtain ⟨r, e⟩ := spoke_of h cl hj
    obtain ⟨_, _, _, -, -, -, e₁, e₂, -⟩ := record_of h A c.began su e
    exact e₂ ▸ h.closed prev ne j r e (e₁ ▸ cl)
  have one {u Z} (su : Summed w.s.seen v₀ u Z) (cu : w.s.Closed u t.signers) {u' Z'} (su' : Summed w.s.seen v₀ u' Z') (cu' : w.s.Closed u' t.signers)
      (l : Z'.length = Z.length) : u' = u := by
    obtain ⟨r, e⟩ := spoke_of h cu c.good
    obtain ⟨_, _, _, -, -, -, -, -, ln⟩ := record_of h A c.began su e
    exact ln c.line u' Z' su' ((h.spoke _).1 (cu' g c.good)) l
  refine ⟨prev, su, ne, cl, ?_, fun u su' cu => one su cl su' cu rfl, ⟨s, k, z₀, cx⟩, bn⟩
  obtain ⟨n, e⟩ := Option.isSome_iff_exists.1 (bn g c.good)
  obtain ⟨-, f₁, t₁, x₁, th₁, H₁, a₁, ts₁, m₁, root, p₁, -, -, q⟩ := h.begun v₀ g n e
  obtain ⟨rfl, -, -, -, rfl, -⟩ := began_same A c.began p₁
  obtain ⟨⟨u, _, q₁, q₂, -, q₃, -⟩, q₄, q₅⟩ := (if_pos rfl).mp q
  obtain ⟨P, e⟩ := q₅ prev Y ne su cl
  rcases P.eq_nil_or_concat with rfl | ⟨P, y', rfl⟩
  · exact e.symm
  rw [List.concat_eq_append, List.append_assoc] at e
  rcases P.eq_nil_or_concat with rfl | ⟨P, y'', rfl⟩
  · exact (q₁ (one c.summed c.closed q₂ q₃ (by rw [← e]; rfl))).elim
  · obtain ⟨u', r₁, r₂, r₃, -⟩ := q₄ y'' (y' :: Y) ⟨P, by rw [← e]; simp⟩
    exact (r₁ (one c.summed c.closed r₂ r₃ rfl)).elim
/-- What the relation keeps of signer j. -/
def Kept (w : Both D) (v v₀ : Dig) (t : Task G) (x : Sown G) (th : Dig) (ts : List ℕ) (msg : Bytes) (root : Root G) (b : Phase G) (j : Party G) (s : Seat G) : Prop :=
  w.B.phases.lookup (v₀, j) = some s.n ∧ (w.first v j).1 = bodyAt s.b + s.κ ∧ stepOf s.b = stepOf b ∧
    ∃ x' H', w.Began j true v₀ t x' th H' s.a ts msg ∧ x'.rid = x.rid ∧ s.d = owedAt w.g w.K t j x.rid s.a
theorem seat_of (h : w.Pre v m) (A : Apart w.s.seen) (c : w.Closing i g v v₀ t x th H a ts msg (y :: Y) b) (su : Summed w.s.seen v₀ prev Y)
    (fed : w.fedY v₀ = Y) (one : ∀ u, Summed w.s.seen v₀ u Y → w.s.Closed u t.signers → u = prev) {s k z₀} (cx : (.inl (.context prev s k y z₀), v) ∈ w.s.seen)
    {root δ b₀} (rt : w.B.roots.lookup x.rid = some (t, root)) (gp : w.B.gap.lookup prev = some δ) (q₀ : w.Q a ts msg Y = some b₀)
    (hj : j ∈ t.signers \ G.corrupt) (bn : w.Begun v₀ j) {B : Books D} (e₁ : B.phases = w.B.phases) (e₂ : B.gap = w.B.gap) (e₃ : B.shown = w.B.shown)
    {lk : Proc G × ℕ × Dig × Vals} (hl : ∃ f ∈ w.B.spoke.lookup (v, j), lk.1 = f.1 ∧ lk.2.1 = f.2.1 ∧ lk.2.2.1 = f.2.2.1) :
    ((∀ c, (δ c).1 = 0) ∧ (Y.length ≠ 2 → δ = 0)) ∧ ∃ st : Seat G, Fit' w.g w.z (firstReply root x.rid) t.afterCommit (rooted (firstReply root x.rid) b₀.transcript)
      v v₀ prev ts msg Y y δ (sizeOf t ts (stepOf b)) (ownOf b) j lk st ∧ Booked w.g B v v₀ prev δ j lk st ∧ Kept w v v₀ t x th ts msg root b j st := by
  have o := c.began.2.2.2.2.2.2.2.2
  have step {j r} (e : w.B.spoke.lookup (v, j) = some r) := h.record v j r e
  obtain ⟨r, er, l₁, l₂, l₃⟩ := hl
  obtain ⟨v₁, t₁, x₁, th₁, H₁, a₁, ts₁, m₁, Y₁, b₁, p₁, -, p₃, p₄, p₅, -, -, p₇, p₈, -, p₉, ⟨b', hb', lk', -⟩, ⟨pl, hp, pp, hpp, u₁, u₂, u₃⟩, q, -⟩ := step er
  obtain ⟨rfl, -, -, -, rfl⟩ := Summed.unique A p₁.2.2.2.2.2.2.2.2 o p₃ c.summed
  obtain ⟨-, rfl, rfl, rfl, rfl, e₆, e₇, -⟩ := began_same A c.began p₁
  obtain ⟨q₁, -, q₃⟩ := q y Y rfl
  obtain ⟨ep, es, -⟩ := context_eq A q₁ cx
  have es' : stepOf b₁ = stepOf b := by
    obtain ⟨r', er'⟩ := Option.isSome_iff_exists.1 c.spoke
    obtain ⟨v₂, t₂, x₂, th₂, H₂, a₂, ts₂, m₂, Y₂, b₂, s₁, -, s₃, s₄, -, -, -, -, -, -, -, -, -, s₅, -⟩ := step er'
    obtain ⟨rfl, -, -, -, rfl⟩ := Summed.unique A s₁.2.2.2.2.2.2.2.2 o s₃ c.summed
    obtain ⟨-, -, rfl, rfl, -, -, -, e⟩ := began_same A c.began s₁
    obtain ⟨-, -, rfl⟩ := e rfl
    cases s₄.symm.trans c.quick
    exact es.trans (context_eq A (s₅ y Y rfl).1 cx).2.1.symm
  obtain ⟨n, en⟩ := Option.isSome_iff_exists.1 bn
  obtain ⟨-, f₂, t₂, x₂, th₂, H₂, a₂, ts₂, m₂, root₂, s₁, s₂, -, s₄⟩ := h.begun _ j n en
  obtain ⟨rfl, -, rfl, rfl, rfl, -, -, e⟩ := began_same A p₁ s₁
  obtain ⟨rfl, -, rfl⟩ := e rfl
  obtain rfl : root₂ = root := by rw [e₆, rt] at s₂; cases s₂; rfl
  obtain ⟨⟨u, c₀, -, z₂, z₃, z₄, -, -, z₇⟩, -⟩ := (if_pos rfl).mp s₄
  rw [fed] at z₂ z₃ z₇
  obtain rfl := one u z₂ z₄
  have le := (stage_step p₄).2
  obtain ⟨π, y₁, y₂, y₃, y₄⟩ := z₇ (by simp at le; omega)
  obtain ⟨fm₁, fm₂, -, -⟩ := began_form p₁
  have sh (i j) (u : i ∈ G.corrupt ∨ j ∈ G.corrupt) : B.key i j = w.K.1 (pairOf i j) := by rw [← h.static.shown i j u, Books.key, Books.key, e₃]
  refine ⟨⟨(y₄ δ gp).1, fun l => (y₄ δ gp).2 fun u => l ((stage_step z₃).1.symm.trans ((accept_iff _).1 u))⟩,
    ⟨a₂, c₀, b₁, n, owedAt w.g w.K t₂ j x.rid a₂, (w.first u j).1 + π j, known w.g w.K j v t₂.signers⟩,
    ⟨z₃, p₄, e₆ ▸ y₂, fm₁, fm₂, ?_, by rw [size_after, es'], by rw [ownOf, ownOf, es'], fun l k ow => ?_, ⟨b', by rw [l₁, l₂]; exact hb', lk'⟩,
      by rw [l₁, l₂, p₉], l₃.trans ep⟩, ⟨by rw [e₁]; exact en, by rw [e₂]; exact gp, fun σ => by rw [l₁, p₇]; exact known_eq sh .., fun σ => ?_⟩,
    en, p₅, es', x₂, H₁, p₁, e₆, rfl⟩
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
  · simp only [Books.owed, l₁, Option.mem_def.1 hp, Option.elim_some, p₇, p₈, owedAt, Option.mem_def.1 hpp, u₁, u₂, e₆]
    refine (rights_then _ (rights_cell ..)).trans ((rights_then _ (known_eq sh ..)).trans ?_)
    rw [rights_pure, share_congr _ _ u₂ u₃, l₁, p₈, e₆, u₂]
end MoulinHelped.Sealed.OnBytes.Core.Next
