import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreCloseAhead
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreCloseLoop
import MoulinHelped.Sealed.OnBytes.Proof.CoreCloseFirst
import MoulinHelped.Sealed.OnBytes.Proof.CoreOnlineBegin
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf echoAt quickAt stepOf bodyAt Same ownOf Brief quick_brief
  lookup_at lookup_ne lookup_mem scriptOf first_size rooted_head rooted_sid)
variable {G : Setup} {α β : Type} {W : Wire G}
open First
variable {w : Both W} {m : ℕ} {i j g : Party G} {v v₀ th : Dig} {o : Origin G} {H : Path G} {a b : Phase G} {ts : List ℕ} {msg : Bytes}
/-- What the books hold of signer j before four rounds begin. -/
def Both.Before' (w : Both W) (t : Task G) (root : Root G) (rid v th : Dig) (r : Broadcast G) (ts : List ℕ) (msg : Bytes) (d : Transcript G) (j : Party G)
    (s : First.Spot G) : Prop := w.Ahead true t root rid v th r ts msg j s.o s.p s.c s.a s.spent ∧ Poised W w.g w.K t root rid v r ts msg d w.z j s ∧
  (w.first v j).1 = said₀ w.g w.K t v s
theorem Both.Pre.spot (h : w.Pre v m) (A : w.s.seen.Apart) (b : w.Began i true v o th H a ts msg) (all : ∀ k ∈ o.t.signers \ G.corrupt, w.Opened true v k)
    (hg : g ∈ o.t.signers \ G.corrupt) (ln : w.Line g o.x.rid) {root} (rt : w.B.roots.lookup o.x.rid = some (o.t, root)) (hj : j ∈ o.t.signers \ G.corrupt)
    {look : Seat G × ℕ × Dig × Vals} (lk : ∃ f ∈ w.B.spoke.lookup (v, j), look.1 = f.1 ∧ look.2.1 = f.2.1 ∧ look.2.2.1 = f.2.2.1) : ∃ s : First.Spot G, s.look = look ∧
    w.Before' o.t root o.x.rid v th ((H.map (·.1)).headD {}) ts msg
      (rooted (firstOf root o.x.rid) ⟨o.t.afterCommit, { request := (ts, msg), fast := true } :: a.transcript.past⟩) j s := by
  have T := h.static.seen
  obtain ⟨o₁, p, c, a₀, spent, ah⟩ := h.ahead A b all hg ln (h.unbegun A b) rt hj
  obtain ⟨-, st, -, hd, H₀, u, list, b₀, et, er, -⟩ := id ah
  obtain ⟨y, hy, l₁, l₂, -⟩ := lk
  obtain ⟨v₁, o₂, th₁, H₁, a₁, ts₁, m₁, Y, b₁, bj, -, sm, qk, fst, -, -, ⟨c₁, c₂, c₀⟩, c₃, c₄, ⟨b', hb', like, -⟩, ⟨y₀, hy₀, p₀, hp₀, c₅, c₆, -⟩, -⟩ := h.record v j y hy
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Summed.unique A bj.op b.op sm .first
  obtain ⟨rfl, rfl, rfl⟩ := (b₀.alike A T bj).2.2.2.2.2.2 rfl
  obtain ⟨pool, res⟩ := st.loaded.2.2.2.2.2
  obtain rfl : pool = p₀ := by rw [res] at hp₀; exact Option.some.inj hp₀
  have task : a₀.transcript.task = o.t.afterCommit := st.loaded.2.1
  have past : a.transcript.past = a₀.transcript.past := by
    obtain ⟨ai, ei, rfl⟩ := Option.map_eq_some_iff.1 b.arm
    obtain ⟨aj, ej, ej'⟩ := Option.map_eq_some_iff.1 b₀.arm
    have := script_batch b.batch b₀.batch et (b.alike A T b₀).2.2.2.2.2.1 (.inr b.rd) (.inr b₀.rd)
    simp only [scriptOf, show (runAt W w.g w.K o H).2.phases 0 = _ from ei, show (runAt W w.g w.K o₂ _).2.phases 0 = _ from ej, Option.some.injEq] at this
    exact (congrArg Transcript.past this).symm.trans (congrArg (·.transcript.past) ej')
  have brf := (quick_brief qk).choose_spec.choose_spec
  exact ⟨⟨o₂, p, c, a₀, pool, spent, b₁, look⟩, rfl, ah, ⟨st, res, (mem_sdiff.1 hj).1, qk, by rw [brf.script, past, ← task]; rfl,
    l₁ ▸ c₁.trans et, by rw [l₁, ← er, ← c₂]; rfl, by rw [l₁, c₃]; rfl, by rw [l₁, l₂]; exact c₄, l₁ ▸ c₀, ⟨b', by rw [l₁, l₂]; exact hb', like⟩,
    y₀, l₁ ▸ hy₀, c₅.trans task, c₆⟩, by rw [fst, ← et]; rfl⟩
theorem feeds_first (hG : G.Ok) (sd : Sound w.g) (h : w.Pre v (m + 1)) (A : w.s.seen.Apart) (c : w.Closing i g v v₀ o th H a ts msg [] b) :
    w.Feeds v o.t (sizeOf o.t ts (stepOf b)) (ownOf b) m := by
  obtain ⟨bg, sm, qk, sp, cl, hg, ln, low⟩ := c
  obtain rfl := sm.nil
  intro B look e₁ e₂ e₃ e₄ e₅ e₆ lk y my
  have op := bg.op
  have T := h.static.seen
  have all (k) (hk : k ∈ o.t.signers \ G.corrupt) : w.Opened true v k := (h.spoke _).1 (cl k hk)
  have hi : i ∈ o.t.signers \ G.corrupt := bg.seat
  have hon {k} : k ∈ honest o.t.signers ↔ k ∈ o.t.signers \ G.corrupt := mem_sort _
  obtain ⟨root, rt⟩ : ∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) := by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (bg.1.1 ▸ bg.2.2.2.2.1.1 (bg.1.1.symm ▸ holders_sub bg.2.2.2.1)))
    obtain ⟨o₂, root, v₂, H₂, r₁, -, r₃, r₄, -⟩ := h.runs.base _ i p hp
    exact ⟨root, by rw [r₁, (r₃.rid A bg.1 r₄).1]⟩
  have filled {k f u x t' H' a' ts' m'} (b' : w.Began k f u x t' H' a' ts' m') : a'.transcript.past ≠ [] := by
    obtain ⟨p, e⟩ := b'.loaded.2.1; rw [e]; simp
  have nonempty := filled bg
  generalize er : (H.map (·.1)).headD {} = r
  generalize ed : rooted (firstOf root o.x.rid) ⟨o.t.afterCommit, { request := (ts, msg), fast := true } :: a.transcript.past⟩ = d
  have ah (k) (hk : k ∈ honest o.t.signers) : ∃ s : First.Spot G, s.look = look k ∧ w.Before' o.t root o.x.rid v th r ts msg d k s :=
    er ▸ ed ▸ h.spot A bg all hg ln rt (hon.1 hk) (lk k (hon.1 hk))
  obtain ⟨s₀, -⟩ := ah i (hon.2 hi)
  let f (k : Party G) : First.Spot G := if hk : k ∈ honest o.t.signers then (ah k hk).choose else { s₀ with look := look k }
  have fl (k) : (f k).look = look k := by
    simp only [f]; split
    exacts [(ah k ‹_›).choose_spec.1, rfl]
  have hf (k) (hk : k ∈ honest o.t.signers) : w.Before' o.t root o.x.rid v th r ts msg d k (f k) := by
    simp only [f, dif_pos hk]; exact (ah k hk).choose_spec.2
  clear_value f
  obtain ⟨-, ne, le, up, -⟩ := h.opened i true v _ _ _ _ _ _ bg (all i hi)
  have rq : r.request.1 = [] := by
    obtain ⟨⟨-, -, -, hd, H₁, -, -, b₁, -⟩, -⟩ := hf i (hon.2 hi)
    exact (b₁.2.1 _ H₁ rfl).2.1 b₁.2.2.1
  have st := h.static; have rn := h.runs; have tg := h.tags; have so := h.stores
  have ldk (k) (hk : k ∈ honest o.t.signers) := h.loads _ _ _ (hf k hk).1.1 (hf k hk).2.1.set.load
  have dt : d.task = o.t.afterCommit := by rw [← ed]; rfl
  simp only [← fl] at my
  obtain ⟨π, bs, ps, wt, z, sum0, -, r₁, r₂, r₃, lp⟩ := feed_all (W := W) (u := w.u) (us := w.used) (B := B) (s := f) hG rq ne up (honest o.t.signers) (sort_nodup ..)
    (fun k hk k' hk' e => (Prod.mk.inj ((ldk k' hk').2.2 _ _ (hf k hk).1.1 (by rw [← e]; exact (hf k hk).2.1.set.load))).2) st.tidy
    (fun i j c => by rw [e₆]; exact st.shown i j c) (fun k hk => ⟨e₁ ▸ (hf k hk).1.1, (hf k hk).2.1⟩)
    (by have := st.room.2.2; split_ifs <;> omega) (fun π e => by have := st.pads _ (lookup_mem e); rwa [show (d, π).1.task = _ from dt, after_signers] at this) y my
  rw [e₁, e₂, e₃] at lp
  have sz (k) (hk : k ∈ honest o.t.signers) : sizeOf o.t ts (stepOf (f k).b) = sizeOf o.t ts (stepOf b) ∧ ownOf (f k).b = ownOf b :=
    ⟨(first_size (hf k hk).2.1.first).1.trans (first_size qk).1.symm, (first_size (t := o.t) (hf k hk).2.1.first).2.trans (first_size (t := o.t) qk).2.symm⟩
  refine ⟨π, bs, ps, wt, w.B.passed, w.d, z, update w.fedY v [], sum0, ?_, by rw [r₃, ← e₄], r₁, ?_⟩
  · rw [r₂, honest, ← List.sum_toFinset _ (sort_nodup ..), sort_toFinset]
    exact sum_congr rfl fun k hk => by rw [(sz k (hon.2 hk)).1, (sz k (hon.2 hk)).2, (hf k (hon.2 hk)).2.2]
  generalize eg : ∑ k ∈ o.t.signers \ G.corrupt, (leaves o.t.signers (sizeOf o.t ts (stepOf b)) (ownOf b) k ((w.first v k).1 + π k) -
    leaves o.t.signers (sizeOf o.t ts (stepOf b)) (ownOf b) k (w.first v k).2) = gp
  intro w'
  have nb := h.unbegun A bg
  have pold {c : Dig × Party G} (n : c.1 ≠ v) : ps.lookup c = w.B.phases.lookup c ∧ wt.lookup c = w.B.waiting.lookup c := lp.phase' c fun k _ e => n (by rw [e])
  have pnew {c n} (u : ps.lookup c = some n) : w.B.phases.lookup c = some n ∧ c.1 ≠ v ∨ ∃ k ∈ honest o.t.signers, c = (v, k) ∧ w.z.2.runs.length ≤ n := by
    by_cases e : ∃ k ∈ honest o.t.signers, c = (v, k)
    · obtain ⟨k, hk, rfl⟩ := e
      obtain ⟨n', u', -, le, -⟩ := lp.phase k hk
      cases u.symm.trans u'; exact .inr ⟨k, hk, rfl, le⟩
    · have u' := (lp.phase' c fun k hk e' => e ⟨k, hk, e'⟩).1.symm.trans u
      exact .inl ⟨u', fun e' => nb c.2 (by rw [Both.Begun, ← e', u']; rfl)⟩
  have bold {v₁ k} (u : w.Begun v₁ k) : w'.Begun v₁ k := (congrArg Option.isSome (pold (c := (v₁, k)) fun e => nb k (e ▸ u)).1).trans u
  have bnew {v₁ k} (u : w'.Begun v₁ k) : w.Begun v₁ k ∨ v₁ = v ∧ k ∈ honest o.t.signers := by
    obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 u
    rcases pnew u with ⟨u, -⟩ | ⟨k', hk, e, -⟩
    · exact .inl (by rw [Both.Begun, u]; rfl)
    · cases e; exact .inr ⟨rfl, hk⟩
  have here (k) (hk : k ∈ honest o.t.signers) : w'.Begun v k := let ⟨n, u, _⟩ := lp.phase k hk; by rw [Both.Begun]; exact u ▸ rfl
  have back {c p} (u : bs.lookup c = some p) : w.B.base.lookup c = some p ∧ (∀ k ∈ honest o.t.signers, c ≠ (o.x.rid, k)) ∨ ∃ k ∈ honest o.t.signers, c = (o.x.rid, k) := by
    by_cases e : ∃ k ∈ honest o.t.signers, c = (o.x.rid, k)
    exacts [.inr e, .inl ⟨(lp.base' c fun k hk e' => e ⟨k, hk, e'⟩).symm.trans u, fun k hk e' => e ⟨k, hk, e'⟩⟩]
  have back' {c p} (u : bs.lookup c = some p) : ∃ p₀, w.B.base.lookup c = some p₀ ∧ p₀.load = p.load := (back u).elim (fun u => ⟨p, u.1, rfl⟩) fun ⟨k, hk, e⟩ => by
    obtain ⟨τ, u', -⟩ := lp.base k hk
    cases (e ▸ u : bs.lookup (o.x.rid, k) = some p).symm.trans u'
    exact ⟨(f k).p, e ▸ (hf k hk).1.1, rfl⟩
  have lt {c n} (u : w.B.phases.lookup c = some n) : n < w.z.2.runs.length := (h.begun c.1 c.2 n u).1
  have gold {u} (n : u ≠ v) : w'.B.gap.lookup u = w.B.gap.lookup u := lookup_ne n
  have rec' {u j f' Y} (sm : Summed w.s.seen v u Y) (e : w.B.spoke.lookup (u, j) = some f') :
      f'.1.proc.t = o.t ∧ (f'.1.proc.phase f'.2.1).1 = v ∧ j ∈ honest o.t.signers := by
    obtain ⟨v₁, o₁, th₁, H₁, a₁, ts₁, m₁, Y₁, b₁, bj, -, sm₁, -, -, -, -, ⟨c₁, -⟩, -, c₄, -⟩ := h.record u j f' e
    obtain ⟨rfl, -⟩ := Summed.unique A bj.op op sm₁ sm
    obtain ⟨-, -, -, et, -⟩ := bg.alike A T bj
    exact ⟨c₁.trans et, by rw [c₄], hon.2 (et ▸ bj.seat)⟩
  have proc (j c c') : w.ProcOk j c c' → w'.ProcOk j c c' := fun ⟨p₃, p₄, p₄', p₅, p₅', p₆⟩ => ⟨p₃, p₄, p₄', p₅, p₅', fun l => (p₆ l).imp_right
    fun ⟨x, H, q₀, q₀', q₀'', q₁, q₂, q₃, q₄, q₅, q₆⟩ => ⟨x, H, q₀, q₀', q₀'', q₁, q₂, q₃, q₄, q₅, q₆.imp_right fun ⟨r₀, r₁, r₂, r₂', r₃, b, spent, r₄, r₅, r₆⟩ =>
      ⟨r₀, r₁, r₂, r₂', r₃, b, spent, r₄, r₅, fun k => (r₆ k).imp_right
      fun ⟨c, f, ts, msg, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈⟩ => ⟨c, f, ts, msg, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈.imp_right (·.imp_right fun ⟨n, X, y, u₁, u₂, u₃, u₄, u₅⟩ =>
        ⟨n, X, y, u₁, u₂, u₃, u₄, fun e => ⟨bold (u₅ e).1, (u₅ e).2⟩⟩)⟩⟩⟩⟩
  have ez : w'.z = z := rfl
  refine ⟨⟨{ st with tidy := lp.good, room := ?_, caps := ?_, signed := fun τ mτ S key k ts' m' fs past e ne' => ?_
                     pads := fun y my => (lp.pads y my).elim (st.pads y) ?_, waits := fun y my => (lp.below y my).elim (fun u => (st.waits y u).trans_le lp.grow) id },
    { h.names with }, { so with game := ?_, once := ?_ }, { h.seals with }, { h.records with }, { tg with true := fun v j y u => ?_ },
    ⟨h.opened, fun v₁ j n u => ?_, h.tagged, fun c c' n u u' => ?_, fun c p n u ld => ?_⟩,
    ⟨fun rid j p u => ?_, fun c => ?_, fun rid t root u => ?_, rn.sids, rn.once⟩,
    ⟨h.spoke, h.record, fun u => ?_, fun u j f' e cu => ?_, fun u j e => ?_, h.uses, h.named⟩,
    fun j hj q => (h.procs j hj q).imp_right fun ⟨c, c', p₁, p₂, p₃⟩ => ⟨c, c', p₁, p₂, proc j c c' p₃⟩⟩, proc⟩
  · have := st.room; have := lp.met; have : min G.n 256 * m ≤ min G.n 256 * (m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ m)
    show z.1.runs.length + _ ≤ _ ∧ leaders z.1 1 + _ ≤ _ ∧ z.2.attemptsSpent + _ ≤ _
    rw [lp.early]; split_ifs at * <;> omega
  · show leaders z.1 0 ≤ _ ∧ leaders z.1 2 ≤ _
    rw [lp.early]; exact st.caps
  · rcases lp.new τ mτ with u | u | ⟨k', hk, rfl⟩
    · exact st.signed τ u S key k ts' m' fs past e ne'
    · exact (ne' (u ⟨S, key, k, by rw [e]⟩ _ (by rw [e]; rfl))).elim
    · obtain ⟨⟨-, -, -, hd, Hk, -, -, bk, et, -⟩, -⟩ := hf k' hk
      have e₀ : o.t.afterCommit = .batch S key k := dt.symm.trans (congrArg Transcript.task e)
      have hd' := rooted_head (t := o.t.afterCommit) (r₁ := firstOf root o.x.rid) (e := { request := (ts, msg), fast := true }) nonempty
      rw [ed, show d = _ from e] at hd'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Broadcast.request (Option.some.inj hd'))
      refine ⟨h.stored_at bk.1 bk.2.2.1 (holders_sub bk.2.2.2.1) (et ▸ e₀), fun _ => ?_⟩
      rw [show (k', d).2.task = _ from dt, after_signers, ← et]
      exact (h.opened k' true v _ _ _ _ _ _ bk (all k' (hon.1 hk))).1 (et ▸ (mem_sdiff.1 (hon.1 hk)).1) _ _ _ (et ▸ e₀)
  · rintro rfl
    rw [show (d, π).1.task = _ from dt, after_signers]; exact sum0
  · have := so.game
    rw [ez, lp.stored]; exact this
  · have := so.once
    rw [ez, lp.stored]; exact this
  · exact (tg.true v j y u).imp (fun ⟨x, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨x, H, p₁, p₂, p₃, p₄, fun a b c => let ⟨root, q₁, q₂⟩ := p₅ a b c
      ⟨root, q₁, OnBytes.Core.tagAt.mono q₂ (by rewrite [ez, lp.early]; exact List.Subset.refl _) lp.tags⟩⟩) fun ⟨v₁, x, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄, p₅⟩ =>
      ⟨v₁, x, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄, fun e => ⟨bold (p₅ e).1, (p₅ e).2⟩⟩
  · rcases pnew u with ⟨u', n'⟩ | ⟨k, hk, e', -⟩
    · obtain ⟨p₀, fs, x₁, th₁, H₁, a₁, ts₁, m₁, root₁, p₁, p₂, p₃, p₄⟩ := h.begun v₁ j n u'
      have run : z.2.runs[n]? = w.z.2.runs[n]? := lp.late n p₀ fun k hk e => (ldk k hk).2.1 _ (e ▸ u')
      refine ⟨p₀.trans_le lp.grow, fs, x₁, th₁, H₁, a₁, ts₁, m₁, root₁, p₁, p₂, fun k hk => ⟨bold (p₃ k hk).1, (p₃ k hk).2⟩, ?_⟩
      cases fs
      · obtain ⟨⟨a', q₁, q₂⟩, q₃⟩ := p₄
        refine ⟨⟨a', run.trans q₁, q₂⟩, fun X s => ?_⟩
        obtain ⟨v', y, q₁, q₂, q₃, q₄, q₅⟩ := q₃ X s
        exact ⟨v', y, q₁, q₂, q₃, fun s ms e => lp.tags (q₄ s ms e), q₅⟩
      obtain ⟨⟨u₁, b₁, n₁, q₁, q₂, q₃, q₄, q₅, q₆⟩, q₇, q₈⟩ := p₄
      have ef : w'.fedY v₁ = w.fedY v₁ := update_of_ne n' ..
      show w'.Quick v₁ j x₁ a₁ ts₁ m₁ root₁ n
      unfold Both.Quick
      rw [ef]
      refine ⟨⟨u₁, b₁, q₁, q₂, q₃, q₄, (pold (c := (u₁, j)) n₁).2.trans q₅, fun l => ?_⟩, fun y Y s => let ⟨u, _, r⟩ := q₇ y Y s; ⟨u, r⟩,
        fun u Y s cu => q₈ u Y (fun e => n' (Summed.unique A p₁.op op (e ▸ s) .first).1) s cu⟩
      obtain ⟨π₁, z₁, ⟨a', w₁, w₂, w₃, w₄, w₅, ⟨k₁, w₆, w₇⟩, w₈⟩, g₁⟩ := q₆ l
      refine ⟨π₁, z₁, ⟨a', run.trans w₁, w₂, w₃, w₄, w₅, ⟨k₁, (lp.waits n p₀).trans w₆, w₇⟩, (lp.marks _ fun k hk e => ?_).trans w₈⟩, by rw [gold n₁]; exact g₁⟩
      have e := (Prod.mk.inj e).2
      obtain ⟨f₁, k₂, br⟩ := quick_brief q₂
      rw [w₃, ← ed] at e
      have er : x₁.x.rid = o.x.rid := by
        have := congrArg Transcript.sid e
        simp only [firstOf] at this
        erw [rooted_sid, rooted_sid] at this
        exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj this)).2).2
      have dj := (h.older A bg all hg ln p₁ (by rw [Both.Begun, u']; rfl) er).2
      have e' := congrArg (·.past.head?) e
      rw [br.script] at e'
      rcases ey : w.fedY v₁ with _ | ⟨y, Y⟩ <;> rw [ey] at e'
      · simp only [List.map_nil, List.nil_append, rooted_head (filled p₁), rooted_head nonempty, Option.some.injEq] at e'
        obtain ⟨rfl, -⟩ := Prod.mk.inj (congrArg Broadcast.request e')
        obtain ⟨τ, l', rfl⟩ := List.exists_cons_of_ne_nil ne
        exact dj (.head _) (.head _)
      · rw [List.map_cons, List.cons_append] at e'
        simp only [rooted_head (show _ ++ _ :: _ ≠ [] by simp), rooted_head nonempty, Option.some.injEq] at e'
        exact ne (congrArg (·.request.1) e').symm
    · cases e'
      obtain ⟨⟨-, -, -, hd, Hk, -, -, bk, et, ek, -⟩, ps', fst⟩ := hf j hk
      obtain ⟨n', u', wt', -, wa⟩ := lp.phase j hk
      cases u.symm.trans u'
      have ef : w'.fedY v = [] := update_self ..
      refine ⟨(List.getElem?_eq_some_iff.1 wa.choose_spec.1).1, true, _, th, _, _, ts, msg, root, bk, by rw [ek, et]; exact rt,
        fun k hk => ⟨here k (hon.2 (et ▸ hk)), all k (et ▸ hk)⟩, ?_⟩
      show w'.Quick v j (f j).o _ ts msg root n
      unfold Both.Quick
      rw [ef, et]
      refine ⟨⟨v, (f j).b, .first, ps'.first, cl, Option.not_isSome_iff_eq_none.1 fun c => ?_, wt', fun _ => ⟨π, sum0, by
        rw [ek, show (w'.first v j).1 = _ from fst]; exact wa, ?_⟩⟩, fun y Y s => by simp at s, fun u Y s cu => ?_⟩
      · have := h.passed _ _ c; rw [h.fresh] at this; cases this
      · have e₃ : w'.B.gap.lookup v = some gp := lookup_at
        show w'.B.gap.lookup v = some (∑ k ∈ o.t.signers \ G.corrupt, (leaves o.t.signers (sizeOf o.t ts (stepOf (f j).b)) (ownOf (f j).b) k ((w.first v k).1 + π k) -
          leaves o.t.signers (sizeOf o.t ts (stepOf (f j).b)) (ownOf (f j).b) k (w.first v k).2)) ∧ ∀ d ∈ w'.B.gap.lookup v, (∀ c, (d c).1 = 0) ∧ (¬ ownOf (f j).b → d = 0)
        rw [(sz j hk).1, (sz j hk).2, e₃]
        exact ⟨congrArg some eg.symm, fun d e => by cases e; exact eg ▸ low π sum0⟩
      · rcases Y with _ | ⟨y, Y⟩
        · exact List.suffix_refl _
        obtain ⟨f', e⟩ := Option.isSome_iff_exists.1 ((h.spoke _).1 (cu g hg))
        obtain ⟨e₁, e₂, -⟩ := rec' s e
        exact (nb g (e₂ ▸ h.closed u (fun e => by subst e; exact List.cons_ne_nil _ _ (Summed.unique A op op s .first).2.2.2.2) g f' e (e₁ ▸ cu))).elim
  · rcases pnew u with ⟨v, -⟩ | ⟨k, hk, rfl, le⟩ <;> rcases pnew u' with ⟨v', -⟩ | ⟨k', hk', rfl, le'⟩
    exacts [h.apart _ _ _ v v', ((lt v).not_ge le').elim, ((lt v').not_ge le).elim, by rw [lp.apart k hk k' hk' (u.trans u'.symm)]]
  · obtain ⟨p₀, u₀, e₀⟩ := back' u
    obtain ⟨l₁, l₂, l₃⟩ := h.loads c p₀ n u₀ (e₀.trans ld)
    refine ⟨l₁.trans_le lp.grow, fun c' v => (pnew v).elim (fun v => l₂ c' v.1) fun ⟨_, _, _, le⟩ => l₁.not_ge le, fun c' p' v v' => ?_⟩
    obtain ⟨p₁, u₁, e₁⟩ := back' v
    exact l₃ c' p₁ u₁ (e₁.trans v')
  · rcases back u with ⟨u', off⟩ | ⟨k, hk, e'⟩
    · obtain ⟨x', root', v', H', p₁, p₂, p₃, p₄, p₅, p₅', p₆⟩ := rn.base rid j p u'
      refine ⟨x', root', v', H', p₁, p₂, p₃, p₄, p₅, p₅', fun f => ?_⟩
      obtain ⟨q₁, q₂, q₂', q₃, q₄⟩ := p₆ f
      have other {f₁ v₁ x₁ th₁ H₁ a₁ ts₁ m₁} (b₁ : w.Began j f₁ v₁ x₁ th₁ H₁ a₁ ts₁ m₁) (bn : w'.Begun v₁ j) (e : x₁.x.rid = rid) : w.Begun v₁ j :=
        (bnew bn).resolve_right fun ⟨e₁, hk⟩ => off j hk (by subst e₁; exact congrArg (·, j) (‹x₁.x.rid = rid›.symm.trans (bg.alike A T b₁).2.2.2.2.1))
      have same (c) (hc : c ∈ p.load) : z.2.runs[c]? = w.z.2.runs[c]? :=
        lp.late c (h.loads _ _ _ u' hc).1 fun k hk e => off k hk ((ldk k hk).2.2 _ _ u' (e ▸ hc))
      have mir {r₁ t κ sp mm} (mi : Mirror w.z r₁ t κ sp p mm) : Mirror z r₁ t κ sp p mm := OnBytes.Core.Mirror.same mi lp.early same
      have cop {r₁ mm} (mi : Copy w.z r₁ p mm) : Copy z r₁ p mm := by
        unfold Copy at mi ⊢
        split at mi
        · rwa [lp.early]
        · obtain ⟨c, hc, a', h₁, h₂⟩ := mi
          exact ⟨c, hc, a', (same c hc).trans h₁, h₂⟩
        · exact mi
      refine ⟨q₁, q₂, q₂', q₃, ?_⟩
      by_cases bt : ¬ isBatch x'.t
      · rw [if_pos bt] at q₄ ⊢
        refine ⟨q₄.1, ?_⟩
        have q₅ := q₄.2
        by_cases c₁ : H' = []
        · rw [if_pos c₁] at q₅ ⊢
          exact ⟨cop q₅.1, by rw [ez, lp.early]; exact q₅.2⟩
        rw [if_neg c₁] at q₅ ⊢
        by_cases c₂ : rid ∈ w.B.stored ∧ Writes x'.t j
        · rw [if_pos c₂] at q₅
          obtain ⟨r', v₂, y, s₁, s₂, s₃, s₄⟩ := q₅
          exact (if_pos c₂).mpr ⟨r', v₂, y, s₁, by rw [ez, lp.stored]; exact s₂, s₃, cop s₄⟩
        · rw [if_neg c₂] at q₅; exact (if_neg c₂).mpr (q₅.imp_right cop)
      rw [if_neg bt] at q₄ ⊢
      split_ifs at q₄ ⊢
      · obtain ⟨r', list, th', s₁, s₂, s₀, s₃, s₄⟩ := q₄
        refine ⟨r', list, th', s₁, s₂, s₀, fun f₁ v₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn e => s₃ _ _ _ _ _ _ _ _ b₁ (other b₁ bn e) e, ?_⟩
        refine (congrArg (Mirror z _ _ _ · p _) (funext fun τ => propext ⟨fun ⟨f₁, v₁, ts₁, m₁, y₁, y₂, y₃⟩ => ⟨f₁, v₁, ts₁, m₁, ?_, y₂, y₃⟩,
          fun ⟨f₁, v₁, ts₁, m₁, y₁, y₂⟩ => ⟨f₁, v₁, ts₁, m₁, bold y₁, y₂⟩⟩)).mpr (mir s₄)
        refine (bnew y₁).resolve_right fun ⟨e₁, hk⟩ => off j hk ?_
        subst e₁
        obtain ⟨rfl, -⟩ := opening_eq A y₂ op
        obtain ⟨-, -, -, e, H₀, rfl, -⟩ := bg.form
        obtain ⟨td, -, l₀, vw⟩ := bg.1.tail
        rw [(Hashed.view.inj (A.eq vw s₁)).1] at td
        rw [← p₄, (p₃.across A td).2.1]
      · exact ⟨fun f₁ v₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn e => q₄.1 _ _ _ _ _ _ _ _ b₁ (other b₁ bn e) e, mir q₄.2⟩
    · cases e'
      obtain ⟨⟨-, st', sp, hd, Hk, vk, list, bk, et, ek, s₁, s₂, s₃, s₃', s₄, s₅, s₆, s₇, ph', s₈, s₉⟩, -⟩ := hf j hk
      obtain ⟨τ₀, u', mi⟩ := lp.base j hk
      cases u.symm.trans u'
      refine ⟨_, root, vk, Hk, et ▸ rt, s₁, s₂, ek, s₃, s₃', fun _ => ⟨s₄, s₅, wrote_batch bk.2.2.1, fun v' o' H' a' e' n' op' wr =>
        (s₈ v' o' H' a' e' n' op' wr).imp_left (·.imp_right fun u => ⟨rfl, u.2⟩), ?_⟩⟩
      rw [if_neg (not_not.2 bk.2.2.1), if_pos rfl]
      refine ⟨r, list, th, s₆, (congrArg (ready ·.2) s₇).trans bk.rd, fun k hk => let ⟨_, _, _, bk⟩ := h.began_on A op (all k (et ▸ hk)); bk.gv,
        fun f₁ v₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn e => (bnew bn).elim (fun bn => s₉ _ _ _ _ _ _ _ _ b₁ bn e) fun ⟨e₁, _⟩ => by subst e₁; exact (bg.alike A T b₁).1, ?_⟩
      have : Mirror z (firstOf root o.x.rid) (f j).o.t (lined w.g w.K (f j).o) (fun n => (f j).spent n ∨ n ∈ ts) { (f j).p with ready := true, term := τ₀ }
          (w.A (f j).o ((r, 0, th) :: Hk)).2 := by
        simp only [OnBytes.Core.Mirror, ph', et]; exact ⟨_, st'.load, mi⟩
      refine (congrArg (Mirror z _ _ _ · _ _) (funext fun τ => propext ⟨fun u => ?_, fun u => ?_⟩)).mpr this
      · obtain ⟨f₁, v₁, ts₁, m₁, y₁, y₂, y₃⟩ := u
        refine (bnew y₁).imp (fun y₁ => (sp τ).2 ⟨f₁, v₁, ts₁, m₁, y₁, y₂, y₃⟩) fun ⟨e₁, _⟩ => ?_
        subst e₁
        exact (opening_eq A y₂ op).2.2.1 ▸ y₃
      · exact u.elim (fun u => let ⟨f₁, v₁, ts₁, m₁, y₁, y₂⟩ := (sp τ).1 u; ⟨f₁, v₁, ts₁, m₁, bold y₁, y₂⟩) fun u => ⟨true, v, ts, msg, here j hk, op, u⟩
  · refine (rn.dealt c).trans ?_
    show _ ↔ (bs.lookup c).isSome
    by_cases e : ∃ k ∈ honest o.t.signers, c = (o.x.rid, k)
    · obtain ⟨k, hk, rfl⟩ := e
      rw [(hf k hk).1.1, (lp.base k hk).choose_spec.1]; exact Iff.rfl
    · rw [lp.base' c fun k hk e' => e ⟨k, hk, e'⟩]
  · have := rn.roots rid t root u
    show _ ∧ _ ∧ _ ∧ (∀ j c, _ → c < z.1.runs.length) ∧ (∀ j ∈ _, ∃ c, _ ∧ (_ → z.1.runs[c]? = _)) ∧ ∀ T ∈ z.1.tables.lookup _, _
    rw [lp.early]; exact this
  · by_cases e : u = v
    · subst e
      obtain ⟨f', e⟩ := Option.isSome_iff_exists.1 sp
      exact ⟨fun _ => ⟨i, f', e, (rec' .first e).1 ▸ cl⟩, fun _ => by rw [show w'.B.gap.lookup u = some gp from lookup_at]; rfl⟩
    · rw [gold e]; exact h.gap u e
  · by_cases n : u = v
    · subst n
      obtain ⟨-, e₂, hk⟩ := rec' .first e
      exact e₂ ▸ here j hk
    · exact bold (h.closed u n j f' e cu)
  · by_cases n : u = v
    · subst n; rw [show w'.B.gap.lookup u = some gp from lookup_at]; rfl
    · rw [gold n]; exact h.passed u j e
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
