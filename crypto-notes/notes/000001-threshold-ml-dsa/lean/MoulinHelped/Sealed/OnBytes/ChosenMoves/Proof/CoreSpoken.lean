import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreSpeak
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreTied
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf echoAt quickAt stepOf bodyAt Same ownOf Brief quick_brief
  lookup_at lookup_ne lookup_mem)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m n k : ℕ} {i j : Party G} {v v₀ th prev u : Dig} {o : Origin G} {H : Path G} {a b : Phase G} {ts : List ℕ} {msg : Bytes}
  {Y : List Vals} {c : Seat G}
theorem Summed.sole {l : Seen G} (A : l.Apart) {v₀' th' f f' ts' m' Y'} (p : (.inl (.opening th f ts msg), v₀) ∈ l) (p' : (.inl (.opening th' f' ts' m'), v₀') ∈ l)
    (h : Summed l v₀ v Y) (h' : Summed l v₀' v Y') : v₀' = v₀ ∧ Y' = Y := by
  induction h' generalizing Y with
  | first => cases h with
    | first => exact ⟨rfl, rfl⟩
    | next _ _ _ _ _ u => cases A.eq u p'
  | next s k y v' h₁ u ih => cases h with
    | first => cases A.eq u p
    | next s' k' y' _ h₂ u' => obtain ⟨rfl, -, -, rfl⟩ := context_eq A u u'; obtain ⟨rfl, rfl⟩ := ih h₂; exact ⟨rfl, rfl⟩
namespace Both
theorem Began.opening {f} (h : w.Began j f v₀ o th H a ts msg) : (.inl (.opening th f ts msg), v₀) ∈ w.s.seen := h.2.2.2.2.2.2.2.2.2
/-- All that holds when a process of i, whose shadow is now c, speaks on v at the age n. -/
structure Speaks (w : Both W) (i : Party G) (v v₀ : Dig) (o : Origin G) (th : Dig) (H : Path G) (a : Phase G) (ts : List ℕ) (msg : Bytes) (Y : List Vals)
    (b : Phase G) (c : Seat G) (k : ℕ) (prev : Dig) (n : ℕ) : Prop where
  (began : w.Began i true v₀ o th H a ts msg) (summed : Summed w.s.seen v₀ v Y) (quick : w.Q a ts msg Y = some b)
  (follows : Follows i o c) (past : c.proc.past = H.map (·.1)) (phase : c.proc.phase k = (v₀, v))
  run : ∃ b' ∈ c.proc.memory.phases (k + 1), Like b b' ∧ b'.log.length = Y.length + 1
  pool : ∃ y ∈ pool c.proc.memory, ∃ p ∈ a.result.join, y.1.transcript.task = a.transcript.task ∧ y.2.maskedKey = p.maskedKey ∧ y.2.A = p.A
  before : ∀ y Y', Y = y :: Y' → (.inl (.context prev (stepOf b) (maskedOf a) y (w.toldAt o.t a ts msg Y' b y)), v) ∈ w.s.seen ∧ (w.B.spoke.lookup (prev, i)).isSome ∧
    ∀ b₀ ∈ w.Q a ts msg Y', y = cut (sizeOf o.t ts (stepOf b₀)) y ∧ (stepOf b matches .release _ → w.s.Closed prev o.t.signers ∧
      ∀ k, Owns o.t.signers (sizeOf o.t ts (stepOf b₀)) i k → (y k).2 + (((w.first prev i).1 + w.s.owed prev o.t.signers i : Vals) k).2 = 0)
  aged : w.Aged i o.x.rid (n + 1)
  start : Y = [] → (∀ S key k, o.t.afterCommit = .batch S key k → w.Did i (asks (W := W) key o.t.signers msg ts)) ∧
    ts.length ≤ 32 ∧ ts.Pairwise (· < ·) ∧ ∀ pool ∈ a.result.join, ∀ τ ∈ ts, pool.image τ ≠ none
  ne : ts ≠ []
  opened : Y ≠ [] → w.Opened true v₀ i
  far : w.Line i o.x.rid → ∀ q c, (w.S.desk i).procs q = some c → c.proc.live → c.proc.depth ≠ 0 → c.proc.rid = o.x.rid → ¬ n < c.proc.age
  pair : w.Line i o.x.rid → Y = [] → ∀ f' v' o' th' H' a' ts' m', w.Began i f' v' o' th' H' a' ts' m' → w.Opened f' v' i → o'.x.rid = o.x.rid →
    th' = th ∧ ts.Disjoint ts'
  once : w.Line i o.x.rid → ∀ v' Y', Summed w.s.seen v₀ v' Y' → (w.B.spoke.lookup (v', i)).isSome → Y'.length ≠ Y.length
/-- Two accounts of one context agree. -/
theorem agree (A : w.s.seen.Apart) (T : True' w.g w.s.seen w.s.sends) {f v₁ o' th' H' a' ts' m' Y'} (bg : w.Began i true v₀ o th H a ts msg) (sm : Summed w.s.seen v₀ v Y)
    (bg' : w.Began j f v₁ o' th' H' a' ts' m') (sm' : Summed w.s.seen v₁ v Y') : v₁ = v₀ ∧ Y' = Y ∧ f = true ∧ th' = th ∧ ts' = ts ∧ m' = msg ∧ o'.t = o.t ∧
      o'.x.rid = o.x.rid ∧ (j = i → o' = o ∧ H' = H ∧ a' = a) := by
  obtain ⟨rfl, rfl⟩ := Summed.sole A bg.opening bg'.opening sm sm'
  cases A.eq bg.opening bg'.opening
  obtain ⟨e₁, e₂, -⟩ := bg'.1.across A bg.1
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, e₁, e₂, fun e => ?_⟩
  subst e
  obtain ⟨rfl, rfl⟩ := At.same A T bg'.1 bg.1
  exact ⟨rfl, rfl, Option.some.inj (bg'.2.2.2.2.2.1.symm.trans bg.2.2.2.2.2.1)⟩
theorem Began.signer (bg : w.Began i true v₀ o th H a ts msg) : i ∈ o.t.signers \ G.corrupt := mem_sdiff.2 ⟨bg.2.2.2.2.2.2.2.2.1 rfl, bg.1.2.1⟩
theorem Inv.serves (h : w.Inv m) (A : w.s.seen.Apart) (bg : w.Began i true v₀ o th H a ts msg) (sm : Summed w.s.seen v₀ v Y) (q : w.Q a ts msg Y = some b)
    (ne : ts ≠ []) (cx : ∀ y Y', Y = y :: Y' → ∃ u z z', (.inl (.context u (stepOf b) z y z'), v) ∈ w.s.seen) :
    w.s.Serves v (.inr (o.t.signers, sizeOf o.t ts (stepOf b), ownOf b)) := by
  rintro ⟨v', y⟩ my rfl
  obtain ⟨rid, z, -, u⟩ | ⟨j, f, S, n, own, e, u, rfl, b', hb, rfl, rfl⟩ := h.pads.uses _ my
  · exact (Summed.ne_deposit A bg.opening sm u).elim
  obtain ⟨v₁, o₁, th₁, H₁, a₁, ts₁, m₁, Y₁, b₁, bg₁, -, sm₁, q₁, -, -, -, ⟨e₁, -⟩, -, -, ⟨b₂, hb₂, lk, -⟩, -, bf, -⟩ := h.pads.record _ j f u
  obtain ⟨rfl, rfl, -, rfl, rfl, rfl, et, -⟩ := agree A h.static.seen bg sm bg₁ sm₁
  cases (Option.mem_def.1 hb).symm.trans hb₂
  obtain ⟨f₁, k₁, B₁⟩ := quick_brief q₁
  obtain ⟨f₀, k₀, B₀⟩ := quick_brief q
  have st : sizeOf o.t ts₁ (stepOf b₁) = sizeOf o.t ts₁ (stepOf b) ∧ ownOf b₁ = ownOf b := by
    rcases Y₁ with _ | ⟨y, Y'⟩
    · have s₁ := B₁.stage; have s₀ := B₀.stage
      simp only [ownOf, stepOf, B₁.head, B₀.head, Option.elim_some]
      cases e₁ : f₁.step <;> cases e₀ : f₀.step <;> simp_all [stageOf, sizeOf]
    · obtain ⟨_, _, _, cx⟩ := cx y Y' rfl
      have := A.eq (bf y Y' rfl).1 cx
      simp only [Hashed.context.injEq] at this
      rw [ownOf, ownOf, this.2.1]; exact ⟨rfl, rfl⟩
  rw [e, e₁, et, OnBytes.Core.Both.step_like lk, OnBytes.Core.Both.att_like lk, B₁.attempts ne, st.1]
  exact congrArg (fun z => Sum.inr (o.t.signers, sizeOf o.t ts₁ (stepOf b), z)) st.2
section
variable {f : Seat G × ℕ × Dig × Vals} {μ ω : Vals} {use : Finset (Party G) × (ℕ × ℕ) × Bool}
theorem spoken_B {y : Dig × Party G} (d : y ≠ (v, i)) : (w.spoken i v f μ ω use n).B.spoke.lookup y = w.B.spoke.lookup y := lookup_ne d
theorem spoken_s {y : Dig × Party G} (d : y ≠ (v, i)) : (w.spoken i v f μ ω use n).s.spoke.lookup y = w.s.spoke.lookup y := lookup_ne d
theorem spoken_up {y : Dig × Party G} (h : (w.B.spoke.lookup y).isSome) : ((w.spoken i v f μ ω use n).B.spoke.lookup y).isSome := by
  by_cases d : y = (v, i)
  · subst d; exact congrArg Option.isSome lookup_at
  · rwa [spoken_B d]
theorem spoken_first (d : (u, j) ≠ (v, i)) : (w.spoken i v f μ ω use n).first u j = w.first u j := by unfold first; rw [spoken_s d]
theorem spoken_closed {S} (h : w.s.Closed u S) : (w.spoken i v f μ ω use n).s.Closed u S := fun j hj => by
  by_cases d : (u, j) = (v, i)
  · rw [d]; exact congrArg Option.isSome lookup_at
  · rw [spoken_s d]; exact h j hj
theorem closed_back {S} (d : u ≠ v) (h : (w.spoken i v f μ ω use n).s.Closed u S) : w.s.Closed u S := fun j hj => by
  rw [← spoken_s (w := w) (f := f) (μ := μ) (ω := ω) (use := use) (n := n) (fun e => d (Prod.mk.inj e).1)]; exact h j hj
theorem off_closed {S} (new : w.s.spoke.lookup (v, i) = none) (h : w.s.Closed u S) (hj : j ∈ S \ G.corrupt) : (u, j) ≠ (v, i) := fun e => by
  have := h j hj; rw [e, new] at this; cases this
theorem spoken_owed {S} (new : w.s.spoke.lookup (v, i) = none) (h : w.s.Closed u S) : (w.spoken i v f μ ω use n).s.owed u S j = w.s.owed u S j :=
  sum_congr rfl fun k hk => by rw [spoken_s (off_closed new h (mem_of_mem_erase hk))]
theorem Opened.spoken {g} (h : w.Opened g u j) : (w.spoken i v f μ ω use n).Opened g u j := by
  cases g
  exacts [h, spoken_up h]
theorem ProcOk.spoken {c c'} (h : w.ProcOk j c c') : (w.spoken i v f μ ω use n).ProcOk j c c' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun l => (h.2.2.2.2.2 l).imp_right fun ⟨o, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉⟩ =>
    ⟨o, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉.imp_right
    fun ⟨q, q₁, q₂, q₀, q₃, b, spent, q₄, q₅, q₆⟩ => ⟨q, q₁, q₂, q₀, q₃, b, spent, q₄, q₅, fun k => (q₆ k).imp_right
      fun ⟨c, f, ts, msg, r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈⟩ => ⟨c, f, ts, msg, r₁, r₂, r₃.spoken, r₄, r₅, r₆, r₇,
        r₈.imp_right (Or.imp_left fun ⟨u, Y, s₁, s₂, s₃, s₄⟩ => ⟨u, Y, s₁, s₂, s₃, spoken_up s₄⟩)⟩⟩⟩⟩
end
/-- The first message of i on v. -/
theorem Inv.spoken (h : w.Inv m) (A : w.s.seen.Apart) (sp : w.Speaks i v v₀ o th H a ts msg Y b c k prev n) (new : w.B.spoke.lookup (v, i) = none) (ω : Vals) :
    (w.spoken i v (c, k, prev, leaves o.t.signers (sizeOf o.t ts (stepOf b)) (ownOf b) i ω) (bodyAt b + known w.g w.K o v o.t.signers) ω
      (o.t.signers, sizeOf o.t ts (stepOf b), ownOf b) n).Pre v m := by
  obtain ⟨st, nm, so, sl, rc, tg, ph, rn, pd, pr⟩ := id h
  have T := st.seen
  have new' : w.s.spoke.lookup (v, i) = none := by
    rw [← Option.not_isSome_iff_eq_none, pd.spoke, new]; exact Bool.false_ne_true
  have hi := sp.began.signer
  have off {u o' f v₁ th' H' a' ts' m' Y'} {j : Party G} (bg : w.Began j f v₁ o' th' H' a' ts' m') (sm : Summed w.s.seen v₁ u Y')
      (cl : w.s.Closed u o'.t.signers) : u ≠ v := by
    rintro rfl
    obtain ⟨-, -, -, -, -, -, e, -⟩ := agree A T sp.began sp.summed bg sm
    exact off_closed new' cl (e ▸ hi) rfl
  have here {f v₁ o' th' H' a' ts' m'} (bg : w.Began i f v₁ o' th' H' a' ts' m') (e : v₁ = v) :
      v₀ = v ∧ Y = [] ∧ f = true ∧ th' = th ∧ ts' = ts ∧ m' = msg ∧ o' = o ∧ H' = H ∧ a' = a := by
    subst e
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, -, -, e₈⟩ := agree A T sp.began sp.summed bg .first
    exact ⟨e₁.symm, e₂.symm, e₃, e₄, e₅, e₆, e₈ rfl⟩
  generalize ef : (c, k, prev, leaves o.t.signers (sizeOf o.t ts (stepOf b)) (ownOf b) i ω) = f
  generalize eμ : bodyAt b + known w.g w.K o v o.t.signers = μ
  generalize eu : (o.t.signers, sizeOf o.t ts (stepOf b), ownOf b) = use
  have phase : (f.1.proc.phase f.2.1).1 = v₀ := by rw [← ef]; exact congrArg Prod.fst sp.phase
  have back {g u j} (op : (w.spoken i v f μ ω use n).Opened g u j) (d : (u, j) ≠ (v, i)) : w.Opened g u j := by
    cases g
    exacts [op, (congrArg Option.isSome (spoken_B d)).symm.trans op]
  have ghost {u j} (d : (u, j) ≠ (v, i)) : (w.spoken i v f μ ω use n).opened (u, j) = w.opened (u, j) := by
    simp only [Both.spoken]; split
    exacts [update_of_ne d .., rfl]
  have at' : (w.spoken i v f μ ω use n).B.spoke.lookup (v, i) = some f := lookup_at
  refine ⟨{ st with }, { nm with }, { so with }, { sl with }, { rc with }, { tg with }, { rn with }, fun j hj q => (pr j hj q).imp_right fun ⟨c, c', p₁, p₂, p₃⟩ => ⟨c, c', p₁, p₂, p₃.spoken⟩,
    fun j g v₁ o' th' H' a' ts' m' bg op => ?_, fun v₁ j e u => ?_, ph.tagged, ph.apart, ph.loads, fun y => ?_, fun u j f' e => ?_, fun u d => ?_, ?_, fun u d j f' e cl => ?_,
    pd.passed, fun y my => ?_, pd.named⟩
  · by_cases d : (v₁, j) = (v, i)
    · cases d
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := here bg rfl
      have og : (w.spoken i v₀ f μ ω use n).opened (v₀, i) = n := by simp only [Both.spoken, if_pos phase, update_self]
      obtain ⟨s₁, s₂, s₃, s₄⟩ := sp.start rfl
      refine ⟨fun _ => s₁, sp.ne, s₂, s₃, s₄, fun u => (u rfl).elim, by rw [og]; exact sp.aged, fun l => ⟨fun q c e₁ e₂ e₃ e₄ e₅ => (sp.far l q c e₁ e₂ e₃ e₄ (by rwa [og] at e₅)).elim,
        fun f' v' o₂ th₂ H₂ a₂ ts₂ m₂ b₂ p₂ e => ?_⟩⟩
      by_cases d : v' = v₀
      · exact ⟨(here b₂ d).2.2.2.1, .inl d⟩
      · exact (sp.pair l rfl _ _ _ _ _ _ _ _ b₂ (back p₂ fun e => d (Prod.mk.inj e).1) e).imp_right .inr
    obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened j g v₁ o' th' H' a' ts' m' bg (back op d)
    refine ⟨p₁, p₂, p₃, p₄, p₅, p₆, by rw [ghost d]; exact p₇, fun l => ⟨by rw [ghost d]; exact (p₈ l).1, fun f' v' o₂ th₂ H₂ a₂ ts₂ m₂ b₂ p₂ e => ?_⟩⟩
    by_cases d' : (v', j) = (v, i)
    · cases d'
      obtain ⟨-, y₀, -, rfl, rfl, -, rfl, -⟩ := here b₂ rfl
      have := sp.pair (e ▸ l) y₀ _ _ _ _ _ _ _ _ bg (back op d) e.symm
      exact ⟨this.1.symm, .inr this.2.symm⟩
    · exact (p₈ l).2 _ _ _ _ _ _ _ _ b₂ (back p₂ d') e
  · obtain ⟨lt, g, o', th', H', a', ts', m', root, bg, rt, all, q⟩ := ph.begun v₁ j e u
    refine ⟨lt, g, o', th', H', a', ts', m', root, bg, rt, fun k hk => ⟨(all k hk).1, (all k hk).2.spoken⟩, ?_⟩
    cases g
    · exact q
    obtain ⟨⟨u, b', s₁, s₂, s₃, s₄, s₅, s₆⟩, q₂, q₃⟩ := q
    have d := off bg s₁ s₃
    have fs (k) : (w.spoken i v f μ ω use n).first u k = w.first u k := spoken_first fun e => d (Prod.mk.inj e).1
    refine ⟨⟨u, b', d, s₁, s₂, spoken_closed s₃, s₄, s₅, fun l => ?_⟩, fun y Y s => ?_, fun u Y d s cl => q₃ u Y s (closed_back d cl)⟩
    · simp only [fs]; exact s₆ l
    · obtain ⟨u, r₁, r₂, r₃⟩ := q₂ y Y s; exact ⟨u, off bg r₁ r₂, r₁, spoken_closed r₂, r₃⟩
  · by_cases d : y = (v, i)
    · subst d; rw [at']; exact iff_of_true (congrArg Option.isSome lookup_at) rfl
    · rw [spoken_B d, spoken_s d]; exact pd.spoke y
  · have keep {j : Party G} {o' : Origin G} {ts' : List ℕ} {u : Dig} {b' b₀ : Phase G} {y : Vals} (hj : j ∈ o'.t.signers \ G.corrupt)
        (r : stepOf b' matches .release _ → w.s.Closed u o'.t.signers ∧ ∀ k, Owns o'.t.signers (sizeOf o'.t ts' (stepOf b₀)) j k →
          (y k).2 + (((w.first u j).1 + w.s.owed u o'.t.signers j : Vals) k).2 = 0) (e : stepOf b' matches .release _) :
        (w.spoken i v f μ ω use n).s.Closed u o'.t.signers ∧ ∀ k, Owns o'.t.signers (sizeOf o'.t ts' (stepOf b₀)) j k →
          (y k).2 + ((((w.spoken i v f μ ω use n).first u j).1 + (w.spoken i v f μ ω use n).s.owed u o'.t.signers j : Vals) k).2 = 0 := by
      rw [spoken_first (off_closed new' (r e).1 hj), spoken_owed new' (r e).1]; exact ⟨spoken_closed (r e).1, (r e).2⟩
    by_cases d : (u, j) = (v, i)
    · cases d; cases at'.symm.trans e
      have fs : (w.spoken i v f μ ω use n).first v i = (μ, ω) := congrArg (Option.getD · 0) lookup_at
      have tl : (w.spoken i v f μ ω use n).told (v, i) = n := update_self ..
      subst ef
      refine ⟨v₀, o, th, H, a, ts, msg, Y, b, sp.began, ?_, sp.summed, sp.quick, by rw [fs]; exact eμ.symm, by rw [fs]; rfl, eu ▸ .head _, sp.follows, sp.past, sp.phase,
        sp.run, sp.pool, fun y Y' e => let ⟨r₁, r₂, r₃⟩ := sp.before y Y' e; ⟨r₁, spoken_up r₂, fun b₀ q => ⟨(r₃ b₀ q).1, keep hi (r₃ b₀ q).2⟩⟩, by rw [tl]; exact sp.aged,
        fun l => ⟨fun q c e₁ e₂ e₃ e₄ e₅ => (sp.far l q c e₁ e₂ e₃ e₄ (by rwa [tl] at e₅)).elim, fun v' Y' s op e => by_contra fun d =>
          sp.once l v' Y' s ((congrArg Option.isSome (spoken_B fun e => d (Prod.mk.inj e).1)).symm.trans op) e⟩⟩
      by_cases y₀ : Y = []
      · subst y₀; cases sp.summed.nil; exact congrArg Option.isSome at'
      · exact (sp.opened y₀).spoken
    obtain ⟨v₁, o', th', H', a', ts', m', Y', b', bg, op, sm, q, r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, bf, ag, ln⟩ := pd.record u j f' ((spoken_B d).symm.trans e)
    have tl : (w.spoken i v f μ ω use n).told (u, j) = w.told (u, j) := update_of_ne d ..
    refine ⟨v₁, o', th', H', a', ts', m', Y', b', bg, op.spoken, sm, q, by rw [spoken_first d]; exact r₁, by rw [spoken_first d]; exact r₂, .tail _ r₃, r₄, r₅, r₆, r₇, r₈,
      fun y Y e => let ⟨s₁, s₂, s₃⟩ := bf y Y e; ⟨s₁, spoken_up s₂, fun b₀ q => ⟨(s₃ b₀ q).1, keep bg.signer (s₃ b₀ q).2⟩⟩, by rw [tl]; exact ag,
      fun l => ⟨by rw [tl]; exact (ln l).1, fun v' Y₂ s op e => ?_⟩⟩
    by_cases d' : (v', j) = (v, i)
    · cases d'
      obtain ⟨rfl, rfl, -, -, -, -, -, e', -⟩ := agree A T sp.began sp.summed bg s
      exact (sp.once (e' ▸ l) u Y' sm (congrArg Option.isSome ((spoken_B d).symm.trans e)) ‹_ = _›.symm).elim
    · exact (ln l).2 v' Y₂ s ((congrArg Option.isSome (spoken_B d')).symm.trans op) e
  · have d' (j) : (u, j) ≠ (v, i) := fun e => d (Prod.mk.inj e).1
    exact (pd.gap u).trans ⟨fun ⟨j, f', e, cl⟩ => ⟨j, f', (spoken_B (d' j)).trans e, spoken_closed cl⟩,
      fun ⟨j, f', e, cl⟩ => ⟨j, f', (spoken_B (d' j)).symm.trans e, closed_back d cl⟩⟩
  · refine Option.not_isSome_iff_eq_none.1 fun u => ?_
    obtain ⟨j, f', e, cl⟩ := (pd.gap v).1 u
    obtain ⟨v₁, o', th', H', a', ts', m', Y', b', bg, -, sm, -, -, -, -, r₄, -⟩ := pd.record v j f' e
    exact off bg sm (r₄.1 ▸ cl) rfl
  · exact pd.closed u j f' ((spoken_B fun e => d (Prod.mk.inj e).1).symm.trans e) (closed_back d cl)
  · rcases List.mem_cons.1 my with rfl | my
    · obtain ⟨b', hb, lk, -⟩ := sp.run
      obtain ⟨f₀, k₀, B₀⟩ := quick_brief sp.quick
      subst ef eu
      exact .inr ⟨i, _, _, _, _, rfl, at', sp.follows.1 ▸ rfl, b', hb, by rw [OnBytes.Core.Both.step_like lk, OnBytes.Core.Both.att_like lk, B₀.attempts sp.ne, sp.follows.1], by rw [OnBytes.Core.Both.step_like lk]; rfl⟩
    · refine (pd.uses y my).imp_right fun ⟨j, f', S, n', own, e₁, e₂, e₃⟩ => ⟨j, f', S, n', own, e₁, (spoken_B fun e => ?_).trans e₂, e₃⟩
      rw [e, new] at e₂; cases e₂
/-- If v is not closed, nothing is left to do. -/
theorem Pre.inv (h : w.Pre v m) (A : w.s.seen.Apart) (bg : w.Began i true v₀ o th H a ts msg) (sm : Summed w.s.seen v₀ v Y) (op : ¬ w.s.Closed v o.t.signers) : w.Inv m := by
  have off {j f} (e : w.B.spoke.lookup (v, j) = some f) : ¬ w.s.Closed v f.1.proc.t.signers := by
    obtain ⟨v₁, o', th', H', a', ts', m', Y', b', bg', -, sm', -, -, -, -, r₄, -⟩ := h.record v j f e
    obtain ⟨-, -, -, -, -, -, e, -⟩ := agree A h.static.seen bg sm bg' sm'
    exact r₄.1 ▸ e ▸ op
  refine ⟨h.static, h.names, h.stores, h.seals, h.records, h.tags, ⟨h.opened, fun v₁ j n e => ?_, h.tagged, h.apart, h.loads⟩, h.runs,
    ⟨h.spoke, h.record, fun u => ?_, fun u j f e cl => ?_, h.passed, h.uses, h.named⟩, h.procs⟩
  · obtain ⟨lt, g, o', th', H', a', ts', m', root, bg', rt, all, q⟩ := h.begun v₁ j n e
    refine ⟨lt, g, o', th', H', a', ts', m', root, bg', rt, all, ?_⟩
    cases g
    · exact q
    obtain ⟨⟨u, b', -, s⟩, q₂, q₃⟩ := q
    refine ⟨⟨u, b', s⟩, fun y Y s => let ⟨u, _, r⟩ := q₂ y Y s; ⟨u, r⟩, fun u Y' s cl => q₃ u Y' ?_ s cl⟩
    rintro rfl
    obtain ⟨-, -, -, -, -, -, e, -⟩ := agree A h.static.seen bg sm bg' s
    exact op (e ▸ cl)
  · by_cases d : u = v
    · subst d; rw [h.fresh]; exact iff_of_false Bool.false_ne_true fun ⟨j, f, e, cl⟩ => off e cl
    · exact h.gap u d
  · exact h.closed u (by rintro rfl; exact off e cl) j f e cl
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
