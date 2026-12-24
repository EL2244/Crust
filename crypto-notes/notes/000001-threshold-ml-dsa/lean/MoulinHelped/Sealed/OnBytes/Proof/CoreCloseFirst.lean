import MoulinHelped.Sealed.OnBytes.Proof.CoreCloseAhead
import MoulinHelped.Sealed.OnBytes.Proof.CoreOnlineAhead
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i g : Party G} {v v₀ th : Dig} {t : Task G} {x : Sown G} {H : Hist G} {a b : Phase G} {ts : List ℕ} {msg : Bytes} {y : Vals} {Y : List Vals}
theorem rooted_head {r₁ e : Broadcast G} {l} (h : l ≠ []) : (rooted r₁ ⟨t, e :: l⟩).past.head? = some e := by simp [rooted, List.dropLast_cons_of_ne_nil h]
theorem Both.Began.rooted {j f} (h : w.Began j f v₀ t x th H a ts msg) : a.transcript.past ≠ [] := by
  have ad := h.1.admits
  cases H with
  | nil => exact ((Core.Sent.stage ad (sent_nil ad)).2.2.2.1 h.2.2.2.2.2.1).elim
  | cons e H =>
    obtain ⟨-, -, -, -, -, a₀, _, _, _, _, ec, -, -, -, -, -, -, p, e⟩ := ready_stage ad (h.2.1 e H rfl).2.2.1 h.2.2.2.2.2.1
    obtain ⟨a₁, e₁, rfl⟩ := Option.map_eq_some_iff.1 h.2.2.2.2.1
    cases ec.symm.trans e₁
    show a₀.transcript.past ≠ []
    rw [e]; simp
theorem feeds_first (hG : G.Ok) (sd : Sound w.g) (h : w.Pre v (m + 1)) (A : Apart w.s.seen) (c : w.Closing i g v v₀ t x th H a ts msg [] b) :
    w.Feeds v t (sizeOf t ts (stepOf b)) (ownOf b) m := by
  obtain ⟨bg, sm, qk, sp, cl, hg, ln, low⟩ := c
  obtain rfl := sm.nil
  intro B look e₁ e₂ e₃ e₄ e₅ e₆ lk y my
  have o := bg.seen
  have all (k) (hk : k ∈ t.signers \ G.corrupt) : w.Opened true v k := (h.spoke _).1 (cl k hk)
  have hi : i ∈ t.signers \ G.corrupt := mem_sdiff.2 ⟨bg.2.2.2.2.2.2.2.1 rfl, bg.1.2.1⟩
  have hon {k} : k ∈ honest t.signers ↔ k ∈ t.signers \ G.corrupt := mem_sort _
  obtain ⟨root, rt⟩ : ∃ root, w.B.roots.lookup x.rid = some (t, root) := by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (bg.1.1 ▸ bg.2.2.2.1.1))
    obtain ⟨t₂, root, x₂, v₂, H₂, r₁, -, r₃, r₄, -⟩ := h.runs.base _ i p hp
    exact ⟨root, by rw [r₁, (r₃.2.2.2.rid A bg.1.2.2.2 r₄).1]⟩
  have nonempty := bg.rooted
  generalize er : (H.map Prod.fst).headD {} = r
  generalize ed : rooted (firstReply root x.rid) ⟨t.afterCommit, { request := (ts, msg), fast := true } :: a.transcript.past⟩ = d
  have ah (k) (hk : k ∈ honest t.signers) : ∃ s : Seat G, s.look = look k ∧ w.Before' t root x.rid v th r ts msg d k s :=
    er ▸ ed ▸ h.ahead A bg all hg ln rt (hon.1 hk) (lk k (hon.1 hk))
  obtain ⟨s₀, -⟩ := ah i (hon.2 hi)
  let f (k : Party G) : Seat G := if hk : k ∈ honest t.signers then (ah k hk).choose else { s₀ with look := look k }
  have fl (k) : (f k).look = look k := by
    simp only [f]; split
    exacts [(ah k ‹_›).choose_spec.1, rfl]
  have hf (k) (hk : k ∈ honest t.signers) : w.Before' t root x.rid v th r ts msg d k (f k) := by
    simp only [f, dif_pos hk]; exact (ah k hk).choose_spec.2
  clear_value f
  obtain ⟨-, ne, le, up, -⟩ := h.opened i true v _ _ _ _ _ _ _ bg (all i hi)
  have rq : r.request.1 = [] := by
    obtain ⟨-, -, -, -, x₁, hd, H₁, -, -, b₁, -⟩ := hf i (hon.2 hi)
    exact (b₁.2.1 _ H₁ rfl).2.1
  have st := h.static; have rn := h.runs; have tg := h.tags
  have ldk (k) (hk : k ∈ honest t.signers) := h.loads _ _ _ (hf k hk).1 (hf k hk).2.1.load
  have dt : d.task = t.afterCommit := by rw [← ed]; rfl
  simp only [← fl] at my
  obtain ⟨π, bs, ps, wt, sum0, -, r₁, r₂, r₃, lp⟩ := feed_all (D := D) (u := w.u) (B := B) (s := f) hG sd rq ne up (honest t.signers) (sort_nodup ..)
    (fun k hk k' hk' e => (Prod.mk.inj ((ldk k' hk').2.2 _ _ (hf k hk).1 (by rw [← e]; exact (hf k hk).2.1.load))).2) st.good st.keep
    (fun i j c => by rw [Books.key, e₆]; exact st.shown i j c) (fun k hk => ⟨(mem_sdiff.1 (hon.1 hk)).2, e₁ ▸ (hf k hk).1, (hf k hk).2.1⟩)
    (by have := st.room.2.2; split_ifs <;> omega) (fun π e => by have := st.pads _ (lookup_mem e); rwa [show (d, π).1.task = _ from dt, after_signers] at this) y my
  rw [e₁, e₂, e₃] at lp
  generalize y.2.1 = z at lp ⊢
  have sz (k) (hk : k ∈ honest t.signers) : sizeOf t ts (stepOf (f k).b) = sizeOf t ts (stepOf b) ∧ ownOf (f k).b = ownOf b :=
    ⟨(first_size (hf k hk).2.1.first).1.trans (first_size qk).1.symm, (first_size (t := t) (hf k hk).2.1.first).2.trans (first_size (t := t) qk).2.symm⟩
  refine ⟨π, bs, ps, wt, w.B.passed, update w.fedY v [], sum0, ?_, by rw [r₃, ← e₄], r₁, ?_⟩
  · rw [r₂, honest, ← List.sum_toFinset _ (sort_nodup ..), sort_toFinset]
    exact sum_congr rfl fun k hk => by rw [(sz k (hon.2 hk)).1, (sz k (hon.2 hk)).2, (hf k (hon.2 hk)).2.2.2.1]
  generalize eg : ∑ k ∈ t.signers \ G.corrupt, (leaves t.signers (sizeOf t ts (stepOf b)) (ownOf b) k ((w.first v k).1 + π k) -
    leaves t.signers (sizeOf t ts (stepOf b)) (ownOf b) k (w.first v k).2) = gp
  intro w'
  have nb := h.unbegun A bg
  have pold {c : Dig × Party G} (n : c.1 ≠ v) : ps.lookup c = w.B.phases.lookup c ∧ wt.lookup c = w.B.waiting.lookup c := lp.phase' c fun k _ e => n (by rw [e])
  have pnew {c n} (u : ps.lookup c = some n) : w.B.phases.lookup c = some n ∧ c.1 ≠ v ∨ ∃ k ∈ honest t.signers, c = (v, k) ∧ w.z.2.runs.length ≤ n := by
    by_cases e : ∃ k ∈ honest t.signers, c = (v, k)
    · obtain ⟨k, hk, rfl⟩ := e
      obtain ⟨n', u', -, le, -⟩ := lp.phase k hk
      cases u.symm.trans u'; exact .inr ⟨k, hk, rfl, le⟩
    · have u' := (lp.phase' c fun k hk e' => e ⟨k, hk, e'⟩).1.symm.trans u
      exact .inl ⟨u', fun e' => nb c.2 (by rw [Both.Begun, ← e', u']; rfl)⟩
  have bold {v₁ k} (u : w.Begun v₁ k) : w'.Begun v₁ k := (congrArg Option.isSome (pold (c := (v₁, k)) fun e => nb k (e ▸ u)).1).trans u
  have bnew {v₁ k} (u : w'.Begun v₁ k) : w.Begun v₁ k ∨ v₁ = v ∧ k ∈ honest t.signers := by
    obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 u
    rcases pnew u with ⟨u, -⟩ | ⟨k', hk, e, -⟩
    · exact .inl (by rw [Both.Begun, u]; rfl)
    · cases e; exact .inr ⟨rfl, hk⟩
  have here (k) (hk : k ∈ honest t.signers) : w'.Begun v k := let ⟨n, u, _⟩ := lp.phase k hk; by rw [Both.Begun]; exact u ▸ rfl
  have back {c p} (u : bs.lookup c = some p) : w.B.base.lookup c = some p ∧ (∀ k ∈ honest t.signers, c ≠ (x.rid, k)) ∨ ∃ k ∈ honest t.signers, c = (x.rid, k) := by
    by_cases e : ∃ k ∈ honest t.signers, c = (x.rid, k)
    exacts [.inr e, .inl ⟨(lp.base' c fun k hk e' => e ⟨k, hk, e'⟩).symm.trans u, fun k hk e' => e ⟨k, hk, e'⟩⟩]
  have back' {c p} (u : bs.lookup c = some p) : ∃ p₀, w.B.base.lookup c = some p₀ ∧ p₀.load = p.load := (back u).elim (fun u => ⟨p, u.1, rfl⟩) fun ⟨k, hk, e⟩ => by
    obtain ⟨p', u', -, l, -⟩ := lp.base k hk
    cases (e ▸ u : bs.lookup (x.rid, k) = some p).symm.trans u'
    exact ⟨_, e ▸ (hf k hk).1, (hf k hk).2.1.load.trans l.symm⟩
  have lt {c n} (u : w.B.phases.lookup c = some n) : n < w.z.2.runs.length := (h.begun c.1 c.2 n u).1
  have gold {u} (n : u ≠ v) : w'.B.gap.lookup u = w.B.gap.lookup u := lookup_ne n
  have rec' {u j f' Y} (sm : Summed w.s.seen v u Y) (e : w.B.spoke.lookup (u, j) = some f') : f'.1.t = t ∧ (f'.1.phase f'.2.1).1 = v ∧ j ∈ honest t.signers := by
    obtain ⟨v₁, t₁, x₁, th₁, H₁, a₁, ts₁, m₁, Y₁, b₁, bj, -, sm₁, -, -, -, -, c₁, -, -, c₄, -⟩ := h.record u j f' e
    obtain ⟨rfl, -⟩ := Summed.unique A bj.seen o sm₁ sm
    obtain ⟨-, -, -, -, rfl, -⟩ := bg.alike A bj
    exact ⟨c₁, by rw [c₄], hon.2 (mem_sdiff.2 ⟨bj.2.2.2.2.2.2.2.1 rfl, bj.1.2.1⟩)⟩
  have proc (j c c') : w.ProcOk j c c' → w'.ProcOk j c c' := fun ⟨p₃, p₄, p₅, p₆⟩ => ⟨p₃, p₄, p₅, fun l => (p₆ l).imp_right fun ⟨H, q₁, q₂, q₃, q₄, q₅, q₆⟩ =>
    ⟨H, q₁, q₂, q₃, q₄, q₅, q₆.imp_right fun ⟨r₁, r₂, r₀, r₃, b, spent, r₄, r₅, r₆⟩ => ⟨r₁, r₂, r₀, r₃, b, spent, r₄, r₅, fun k => (r₆ k).imp_right
      fun ⟨c, f, ts, msg, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈⟩ => ⟨c, f, ts, msg, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈.imp_right (·.imp_right fun ⟨n, X, y, u₁, u₂, u₃, u₄, u₅⟩ =>
        ⟨n, X, y, u₁, u₂, u₃, u₄, fun e => ⟨bold (u₅ e).1, (u₅ e).2⟩⟩)⟩⟩⟩⟩
  refine ⟨⟨{ st with keep := lp.stored ▸ st.keep, good := lp.good, room := ?_, signed := fun τ mτ S key k ts' m' fs past e ne' => ?_
                     pads := fun y my => (lp.pads y my).elim (st.pads y) ?_, waits := fun y my => (lp.below y my).elim (fun u => (st.waits y u).trans_le lp.grow) id },
    { h.seals with }, { h.records with }, { tg with true := fun v j y u => ?_ }, ⟨h.opened, fun v₁ j n u => ?_, fun c c' n u u' => ?_, fun c p n u ld => ?_⟩,
    ⟨fun rid j p u => ?_, fun c => ?_, fun rid t root u => ?_, rn.once⟩,
    ⟨h.spoke, h.record, fun u => ?_, fun u j f' e cu => ?_, fun u j e => ?_, h.uses, h.named⟩,
    fun j hj q => (h.procs j hj q).imp_right fun ⟨c, c', p₁, p₂, p₃⟩ => ⟨c, c', p₁, p₂, proc j c c' p₃⟩⟩, proc⟩
  · have := st.room; have := lp.met; have : min G.n 128 * m ≤ min G.n 128 * (m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ m)
    show z.1.runs.length + _ ≤ _ ∧ leads z.1 + _ ≤ _ ∧ z.2.attemptsSpent + _ ≤ _
    rw [lp.early]; split_ifs at * <;> omega
  · rcases lp.new τ mτ with u | u | ⟨k', hk, rfl⟩
    · exact st.signed τ u S key k ts' m' fs past e ne'
    · exact (ne' (u ⟨S, key, k, by rw [e]⟩ _ (by rw [e]; rfl))).elim
    · obtain ⟨-, -, -, -, xk, hd, Hk, -, -, bk, -⟩ := hf k' hk
      have e₀ : t.afterCommit = .batch S key k := dt.symm.trans (congrArg Transcript.task e)
      have hd' := rooted_head (t := t.afterCommit) (r₁ := firstReply root x.rid) (e := { request := (ts, msg), fast := true }) nonempty
      rw [ed, show d = _ from e] at hd'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Broadcast.request (Option.some.inj hd'))
      refine ⟨st.kept ▸ kept_of bk.1.2.2.1 e₀, fun _ => ?_⟩
      rw [show (k', d).2.task = _ from dt, after_signers]
      exact (h.opened k' true v _ _ _ _ _ _ _ bk (all k' (hon.1 hk))).1 (mem_sdiff.1 (hon.1 hk)).1 _ _ _ e₀
  · rintro rfl
    rw [show (d, π).1.task = _ from dt, after_signers]; exact sum0
  · exact (tg.true v j y u).imp (fun ⟨t, x, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨t, x, H, p₁, p₂, p₃, p₄, fun a b => let ⟨root, q₁, q₂⟩ := p₅ a b
      ⟨root, q₁, q₂.mono (by rewrite [show w'.z = z from rfl, lp.early]; exact List.Subset.refl _) lp.tags⟩⟩) fun ⟨v₁, t, x, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄, p₅⟩ =>
      ⟨v₁, t, x, th, H, a, ts, msg, X, p₁, p₂, p₃, p₄, fun e => ⟨bold (p₅ e).1, (p₅ e).2⟩⟩
  · rcases pnew u with ⟨u', n'⟩ | ⟨k, hk, e', -⟩
    · obtain ⟨p₀, fs, t₁, x₁, th₁, H₁, a₁, ts₁, m₁, root₁, p₁, p₂, p₃, p₄⟩ := h.begun v₁ j n u'
      have run : z.2.runs[n]? = w.z.2.runs[n]? := lp.late n p₀ fun k hk e => (ldk k hk).2.1 _ (e ▸ u')
      refine ⟨p₀.trans_le lp.grow, fs, t₁, x₁, th₁, H₁, a₁, ts₁, m₁, root₁, p₁, p₂, fun k hk => ⟨bold (p₃ k hk).1, (p₃ k hk).2⟩, ?_⟩
      cases fs
      · obtain ⟨⟨a', q₁, q₂⟩, q₃⟩ := p₄
        refine ⟨⟨a', run.trans q₁, q₂⟩, fun X s => ?_⟩
        obtain ⟨v', y, q₁, q₂, q₃, q₄, q₅⟩ := q₃ X s
        exact ⟨v', y, q₁, q₂, q₃, fun s ms e => lp.tags (q₄ s ms e), q₅⟩
      obtain ⟨⟨u₁, b₁, n₁, q₁, q₂, q₃, q₄, q₅, q₆⟩, q₇, q₈⟩ := p₄
      have ef : w'.fedY v₁ = w.fedY v₁ := update_of_ne n' ..
      show w'.Quick v₁ j t₁ x₁ a₁ ts₁ m₁ root₁ n
      unfold Both.Quick
      rw [ef]
      refine ⟨⟨u₁, b₁, q₁, q₂, q₃, q₄, (pold (c := (u₁, j)) n₁).2.trans q₅, fun l => ?_⟩, fun y Y s => let ⟨u, _, r⟩ := q₇ y Y s; ⟨u, r⟩,
        fun u Y s cu => q₈ u Y (fun e => n' (Summed.unique A p₁.seen o (e ▸ s) .first).1) s cu⟩
      obtain ⟨π₁, z₁, ⟨a', w₁, w₂, w₃, w₄, w₅, ⟨k₁, w₆, w₇⟩, w₈⟩, g₁⟩ := q₆ l
      refine ⟨π₁, z₁, ⟨a', run.trans w₁, w₂, w₃, w₄, w₅, ⟨k₁, (lp.waits n p₀).trans w₆, w₇⟩, (lp.marks _ fun k hk e => ?_).trans w₈⟩, by rw [gold n₁]; exact g₁⟩
      have e := (Prod.mk.inj e).2
      obtain ⟨f₁, k₂, br⟩ := quick_brief q₂
      rw [w₃, ← ed] at e
      have er : x₁.rid = x.rid := by
        have := congrArg Transcript.sid e
        rw [rooted_sid, rooted_sid] at this
        exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj this)).2).2
      have dj := (h.older A bg all hg ln p₁ (by rw [Both.Begun, u']; rfl) er).2
      have e' := congrArg (·.past.head?) e
      rw [br.script] at e'
      rcases ey : w.fedY v₁ with _ | ⟨y, Y⟩ <;> rw [ey] at e'
      · simp only [List.map_nil, List.nil_append, rooted_head p₁.rooted, rooted_head nonempty, Option.some.injEq] at e'
        obtain ⟨rfl, -⟩ := Prod.mk.inj (congrArg Broadcast.request e')
        obtain ⟨τ, l', rfl⟩ := List.exists_cons_of_ne_nil ne
        exact dj (.head _) (.head _)
      · rw [List.map_cons, List.cons_append] at e'
        simp only [rooted_head (show _ ++ _ :: _ ≠ [] by simp), rooted_head nonempty, Option.some.injEq] at e'
        exact ne (congrArg (·.request.1) e').symm
    · cases e'
      obtain ⟨-, ps', -, fst, xk, hd, Hk, -, -, bk, ek, -⟩ := hf j hk
      obtain ⟨n', u', wt', -, wa⟩ := lp.phase j hk
      cases u.symm.trans u'
      have ef : w'.fedY v = [] := update_self ..
      refine ⟨(List.getElem?_eq_some_iff.1 wa.choose_spec.1).1, true, t, xk, th, _, _, ts, msg, root, bk, ek ▸ rt, fun k hk => ⟨here k (hon.2 hk), all k hk⟩, ?_⟩
      show w'.Quick v j t xk _ ts msg root n
      unfold Both.Quick
      rw [ef]
      refine ⟨⟨v, (f j).b, .first, ps'.first, cl, Option.not_isSome_iff_eq_none.1 fun c => ?_, wt', fun _ => ⟨π, sum0, by rw [ek, show (w'.first v j).1 = _ from fst]; exact wa, ?_⟩⟩,
        fun y Y s => by simp at s, fun u Y s cu => ?_⟩
      · have := h.passed _ _ c; rw [h.fresh] at this; cases this
      · have e₃ : w'.B.gap.lookup v = some gp := lookup_at
        show w'.B.gap.lookup v = some (∑ k ∈ t.signers \ G.corrupt, (leaves t.signers (sizeOf t ts (stepOf (f j).b)) (ownOf (f j).b) k ((w.first v k).1 + π k) -
          leaves t.signers (sizeOf t ts (stepOf (f j).b)) (ownOf (f j).b) k (w.first v k).2)) ∧ ∀ d ∈ w'.B.gap.lookup v, (∀ c, (d c).1 = 0) ∧ (¬ ownOf (f j).b → d = 0)
        rw [(sz j hk).1, (sz j hk).2, e₃]
        exact ⟨congrArg some eg.symm, fun d e => by cases e; exact eg ▸ low π sum0⟩
      · rcases Y with _ | ⟨y, Y⟩
        · exact List.suffix_refl _
        obtain ⟨f', e⟩ := Option.isSome_iff_exists.1 ((h.spoke _).1 (cu g hg))
        obtain ⟨e₁, e₂, -⟩ := rec' s e
        exact (nb g (e₂ ▸ h.closed u (fun e => by subst e; exact List.cons_ne_nil _ _ (Summed.unique A o o s .first).2.2.2.2) g f' e (e₁ ▸ cu))).elim
  · rcases pnew u with ⟨v, -⟩ | ⟨k, hk, rfl, le⟩ <;> rcases pnew u' with ⟨v', -⟩ | ⟨k', hk', rfl, le'⟩
    exacts [h.apart _ _ _ v v', ((lt v).not_ge le').elim, ((lt v').not_ge le).elim, by rw [lp.apart k hk k' hk' (u.trans u'.symm)]]
  · obtain ⟨p₀, u₀, e₀⟩ := back' u
    obtain ⟨l₁, l₂, l₃⟩ := h.loads c p₀ n u₀ (e₀.trans ld)
    refine ⟨l₁.trans_le lp.grow, fun c' v => (pnew v).elim (fun v => l₂ c' v.1) fun ⟨_, _, _, le⟩ => l₁.not_ge le, fun c' p' v v' => ?_⟩
    obtain ⟨p₁, u₁, e₁⟩ := back' v
    exact l₃ c' p₁ u₁ (e₁.trans v')
  · rcases back u with ⟨u', off⟩ | ⟨k, hk, e'⟩
    · obtain ⟨t', root', x', v', H', p₁, p₂, p₃, p₄, p₅, p₆⟩ := rn.base rid j p u'
      refine ⟨t', root', x', v', H', p₁, p₂, p₃, p₄, p₅, fun f => ?_⟩
      obtain ⟨q₁, q₂, q₃, q₄⟩ := p₆ f
      have other {f₁ v₁ t₁ x₁ th₁ H₁ a₁ ts₁ m₁} (b₁ : w.Began j f₁ v₁ t₁ x₁ th₁ H₁ a₁ ts₁ m₁) (bn : w'.Begun v₁ j) (e : x₁.rid = rid) : w.Begun v₁ j :=
        (bnew bn).resolve_right fun ⟨e₁, hk⟩ => off j hk (by subst e₁; exact congrArg (·, j) (‹x₁.rid = rid›.symm.trans (bg.alike A b₁).2.2.2.2.2.1))
      have mir {sp mm} (mi : Mirror w.z (firstReply root' rid) t' (lined w.g w.K j rid) sp p mm) : Mirror z (firstReply root' rid) t' (lined w.g w.K j rid) sp p mm := by
        unfold Mirror at mi ⊢
        split at mi
        · rwa [lp.early]
        · obtain ⟨c, hc, a', h₁, h₂⟩ := mi
          exact ⟨c, hc, a', (lp.late c (h.loads _ _ _ u' hc).1 fun k hk e => off k hk ((ldk k hk).2.2 _ _ u' (e ▸ hc))).trans h₁, h₂⟩
        · exact mi
      refine ⟨q₁, q₂, q₃, ?_⟩
      split_ifs at q₄ ⊢
      · obtain ⟨r', list, th', s₁, s₂, s₀, s₃, s₄⟩ := q₄
        refine ⟨r', list, th', s₁, s₂, s₀, fun f₁ v₁ t₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn e => s₃ _ _ _ _ _ _ _ _ _ b₁ (other b₁ bn e) e, ?_⟩
        refine (congrArg (Mirror z _ _ _ · p _) (funext fun τ => propext ⟨fun ⟨f₁, v₁, ts₁, m₁, y₁, y₂, y₃⟩ => ⟨f₁, v₁, ts₁, m₁, ?_, y₂, y₃⟩,
          fun ⟨f₁, v₁, ts₁, m₁, y₁, y₂⟩ => ⟨f₁, v₁, ts₁, m₁, bold y₁, y₂⟩⟩)).mpr (mir s₄)
        refine (bnew y₁).resolve_right fun ⟨e₁, hk⟩ => off j hk ?_
        subst e₁
        cases A.eq y₂ o
        obtain ⟨-, -, -, -, xk, hd, Hk, uk, lk', -, ek, -, ak, -, -, -, vw, -⟩ := hf j hk
        cases A.eq vw s₁
        rw [← p₄, (p₃.2.2.2.across A ak.2.2.2).2.1, ek]
      · exact ⟨fun f₁ v₁ t₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn e => q₄.1 _ _ _ _ _ _ _ _ _ b₁ (other b₁ bn e) e, mir q₄.2⟩
    · cases e'
      obtain ⟨-, st', sp, -, xk, hd, Hk, vk, list, bk, ek, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉⟩ := hf j hk
      obtain ⟨p', u', rd, -, no, mi⟩ := lp.base j hk
      cases u.symm.trans u'
      refine ⟨t, root, xk, vk, Hk, rt, no ▸ s₁, s₂, ek, s₃, fun _ => ⟨s₄, s₅, fun v' t' x' H' a' e' n' mt wh =>
        (s₉ v' t' x' H' a' e' n' mt wh).imp_right (·.imp_right fun u => ⟨rd, u.2⟩), ?_⟩⟩
      rw [if_pos rd]
      refine ⟨r, list, th, s₆, s₇ ▸ s₈, fun k hk => let ⟨_, _, _, _, bk⟩ := h.began_at A o (all k hk); bk.2.2.2.2.2.2.1, fun f₁ v₁ t₁ x₁ th₁ H₁ a₁ ts₁ m₁ b₁ bn e =>
        (bnew bn).elim (fun bn => (h.older A bg all hg ln b₁ bn e).1) fun ⟨e₁, _⟩ => by subst e₁; exact (bg.alike A b₁).2.1, ?_⟩
      rw [s₇] at mi
      refine (congrArg (Mirror z _ _ _ · _ _) (funext fun τ => propext ⟨fun u => ?_, fun u => ?_⟩)).mpr mi
      · obtain ⟨f₁, v₁, ts₁, m₁, y₁, y₂, y₃⟩ := u
        refine (bnew y₁).imp (fun y₁ => (sp τ).2 ⟨f₁, v₁, ts₁, m₁, y₁, y₂, y₃⟩) fun ⟨e₁, _⟩ => ?_
        subst e₁
        cases A.eq y₂ o; exact y₃
      · exact u.elim (fun u => let ⟨f₁, v₁, ts₁, m₁, y₁, y₂⟩ := (sp τ).1 u; ⟨f₁, v₁, ts₁, m₁, bold y₁, y₂⟩) fun u => ⟨true, v, ts, msg, here j hk, o, u⟩
  · refine (rn.dealt c).trans ?_
    show _ ↔ (bs.lookup c).isSome
    by_cases e : ∃ k ∈ honest t.signers, c = (x.rid, k)
    · obtain ⟨k, hk, rfl⟩ := e
      rw [(hf k hk).1, (lp.base k hk).choose_spec.1]; exact Iff.rfl
    · rw [lp.base' c fun k hk e' => e ⟨k, hk, e'⟩]
  · have := rn.roots rid t root u
    show _ ∧ _ ∧ _ ∧ (∀ j c, _ → c < z.1.runs.length) ∧ (∀ j ∈ _, (z.2.share t j).isSome → ∃ c, _ ∧ (_ → z.1.runs[c]? = _)) ∧ ∀ T ∈ z.1.tables.lookup _, _
    simp only [State.share, lp.early, lp.stored]; exact this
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
end MoulinHelped.Sealed.OnBytes.Core
