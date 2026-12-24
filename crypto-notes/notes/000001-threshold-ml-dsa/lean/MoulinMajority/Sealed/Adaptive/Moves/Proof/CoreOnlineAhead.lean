import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreOnlineLoop
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreOnlineAhead
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted lastOf Loaded Heard' Plain lockAt scriptOf
  phase_stage phase_nil phase_fixed phase_echo phase_end commons_length commons_cons suffix_cons_of online_honest echoIn Passes' Kin formed_quiet shape formed_eq face_echo back_said)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i j g : Party G} {o o' : Origin G} {v v' v₀ th th' : Dig} {H H' : Path G} {a a' : Phase G} {ts ts' : List ℕ}
  {msg msg' : Bytes}

namespace Both
theorem At.batch (h : w.At j o th H) (b : isBatch o.t) : Batch' o := batch_of b h.2.2.1 h.mem
theorem Began.batch (b : w.Began j v₀ o th H a ts msg) : Batch' o := b.1.batch b.2.2.1
theorem Began.opens (b : w.Began j v₀ o th H a ts msg) : (.inl (.opening th ts msg), v₀) ∈ w.s.seen := b.2.2.2.2.2.2.2
/-- A party that opened the phase was ready on the hash before it. -/
theorem Inv.began_on (h : w.Inv m) (A : w.s.seen.Apart) (p : (.inl (.opening th ts msg), v₀) ∈ w.s.seen) (hj : j ∉ G.corrupt)
    (s : (w.B.said.lookup (v₀, j)).isSome) : ∃ o H a, w.Began j v₀ o th H a ts msg := by
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 s
  rcases h.tags.true v₀ j y hj u with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · exact (a₀.ne_led A p .first).elim
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Led.unique A b₀.opens p ld .first
  exact ⟨_, _, _, b₀⟩
theorem Began.alike (A : w.s.seen.Apart) (T : True' w.g w.s.seen w.s.sends) (b : w.Began i v₀ o th H a ts msg) (b' : w.Began j v₀ o' th' H' a' ts' msg') :
    th' = th ∧ ts' = ts ∧ msg' = msg ∧ o'.t = o.t ∧ o'.x.rid = o.x.rid ∧ H'.map (·.1) = H.map (·.1) ∧ (j = i → o' = o ∧ H' = H ∧ a' = a) := by
  obtain ⟨-, rfl, rfl, rfl, -⟩ := Led.unique A b'.opens b.opens .first .first
  obtain ⟨e₁, e₂, -, e₄, -⟩ := b'.1.across A b.1
  refine ⟨rfl, rfl, rfl, e₁, e₂, e₄, fun e => ?_⟩
  subst e
  obtain ⟨rfl, rfl⟩ := At.same A T b'.1 b.1
  exact ⟨rfl, rfl, Option.some.inj (b'.2.2.2.2.2.1.symm.trans b.2.2.2.2.2.1)⟩
theorem Began.form (b : w.Began j v₀ o th H a ts msg) : Loaded o.t j a ∧ Sessions.Rooted a.transcript.past ∧ a.wait = none ∧
    ∃ e H₀, H = e :: H₀ ∧ w.Sent o H₀ ∧ H₀.length + 1 = lockAt o.t + 2 ∧ (∀ e', ¬ w.Sent o (e' :: H₀)) ∧ (∀ x, w.A o ((e.1, 0, x) :: H₀) = w.A o (e :: H₀)) ∧
      ((w.A o H₀).2.phases 0).isSome ∧ ∀ y ∈ lastOf (w.A o H₀).2 0, y.2.2.1 = false := by
  have bt := b.batch
  obtain ⟨at', ps, -, sg, -, ph, rd, -⟩ := b
  rw [A, Core.run_batch bt.1] at ph rd
  cases H with
  | nil => exact ((OnBytes.Core.Sent.stage bt.2 (OnBytes.Core.sent_nil bt.2)).2.2.2.1 rd).elim
  | cons e H₀ =>
    have s := (ps e H₀ rfl).2.2.1
    have s' := (Core.sent_batch bt.1).1 s
    obtain ⟨len, stop, flt, -, -, b, pool, S, key, k, r₁, r₂, r₃, r₄, r₅, r₆, -, r₈⟩ := OnBytes.Core.ready_stage (e := (e.1, e.2.1)) bt.2 s' rd
    cases ph.symm.trans r₁
    refine ⟨⟨r₄.trans at'.1, r₅.trans r₆.symm, bt.2.1, OnBytes.Core.batched_of bt.2.2.1, sg, pool, r₂⟩, r₈, r₃, e, H₀, rfl, s, flat_length ▸ len,
      fun e' u => stop (e'.1, e'.2.1) ((Core.sent_batch bt.1).1 u), fun x => ?_, ?_, ?_⟩
    · rw [A, A, Core.run_batch bt.1, Core.run_batch bt.1]; exact flt
    · rw [A, Core.run_batch bt.1]; exact (OnBytes.Core.Sent.stage bt.2 s').1.2 (by omega)
    · rw [A, Core.run_batch bt.1]; exact OnBytes.Core.ready_flat (e := (e.1, e.2.1)) bt.2 s' rd
theorem Began.quiet (b : w.Began j v₀ o th H a ts msg) : ∀ r ∈ a.transcript.past, r.request.1 = [] := by
  have bt := b.batch
  obtain ⟨-, -, -, e, H₀, rfl, s, -⟩ := b.form
  have rd := b.2.2.2.2.2.2.1
  have ph := b.2.2.2.2.2.1
  rw [A, Core.run_batch bt.1] at ph rd
  obtain ⟨-, -, -, c, pool, p, tr, -⟩ := OnBytes.Core.ready_cases bt.2 rd
  cases ph.symm.trans p
  rw [tr]
  refine OnBytes.Core.script_quiet fun r m => ?_
  obtain ⟨y, my, rfl⟩ := List.mem_map.1 (List.drop_subset _ _ m)
  exact (List.mem_cons.1 my).elim (· ▸ (b.2.1 e H₀ rfl).2.1 bt.1) (OnBytes.Core.sent_quiet bt.2 ((Core.sent_batch bt.1).1 s) y)
theorem Sent.back (bt : Batch' o) {e} (s : w.Sent o (e :: H)) : w.Sent o H :=
  (Core.sent_batch bt.1).2 (OnBytes.Core.Sent.tail (e := (e.1, e.2.1)) bt.2 ((Core.sent_batch bt.1).1 s))
theorem Sent.locks (bt : Batch' o) (s : w.Sent o H) : (((w.A o H).2.phases 0).isSome ↔ lockAt o.t < H.length + 1) ∧
    (commits (w.A o H).2 ↔ H.length + 1 = lockAt o.t) ∧ ∀ k, (w.A o H).2.phases (k + 1) = none := by
  have := OnBytes.Core.Sent.stage bt.2 ((Core.sent_batch bt.1).1 s)
  rw [A, Core.run_batch bt.1, ← flat_length]; exact ⟨this.1, this.2.1, this.2.2.2.2.2.1⟩
theorem signer_tags (b : isBatch o.t) (hg : g ∈ o.t.signers) (n) : g ∈ tagging o.t n := by
  rw [Core.tagging_batch b, taggers]; split; exacts [hg, signers_sub hg]
variable (h : w.Inv m) (A : w.s.seen.Apart)
include h
theorem Inv.said_begun (hj : j ∉ G.corrupt) (b : w.Begun v₀ j) : (w.B.said.lookup (v₀, j)).isSome := by
  obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 b
  obtain ⟨o, th, H, a, ts, msg, root, bg, -, all, -⟩ := h.phases.begun v₀ j n hj u
  exact (all j (mem_sdiff.2 ⟨bg.2.2.2.1, bg.1.2.1⟩)).2
include A
/-- A signer has sent on each open hash. -/
theorem Inv.gave_on (a : w.At j o v H) (ne : H ≠ []) (p : w.Open j o v H) (hg : g ∈ tagging o.t (H.length + 1) \ G.corrupt) :
    w.B.Gave .view v g ∧ ∃ o' H', w.At g o' v H' ∧ o'.x.rid = o.x.rid ∧ H'.length = H.length := by
  obtain ⟨p₁, p₂⟩ := p.resolve_left ne
  have gv : w.B.Gave .view v g := by
    by_cases c : g = j
    · exact c ▸ p₁
    obtain ⟨x, u, -⟩ := p₂ g (mem_sdiff.2 ⟨mem_erase.2 ⟨c, (mem_sdiff.1 hg).1⟩, (mem_sdiff.1 hg).2⟩)
    rw [Books.Gave, u]; rfl
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 gv
  obtain ⟨o₀, r, H₀, a₀, -⟩ := h.records.view v g f (mem_sdiff.1 hg).2 u
  obtain ⟨-, e₂, -, -, e₅, -⟩ := a₀.across A a
  exact ⟨gv, o₀, _, a₀, e₂, e₅⟩
theorem Inv.none_begun (b : w.Began i v₀ o th H a ts msg) (nb : ¬ w.Begun v₀ i) (j) (hj : j ∉ G.corrupt) : ¬ w.Begun v₀ j := fun u => by
  obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨o', th', H', a', ts', m', root, b', -, all, -⟩ := h.phases.begun v₀ j n hj u
  obtain ⟨-, -, -, e, -⟩ := b.alike A h.static.seen b'
  exact nb (all i (mem_sdiff.2 ⟨e ▸ b.2.2.2.1, b.1.2.1⟩)).1
/-- A session with a ready party has not failed. -/
theorem Inv.no_fail (b : w.Began i v₀ o th H a ts msg) (hg : g ∈ o.t.signers \ G.corrupt) (ln : w.Line g o.x.rid) (k) : w.B.failed.lookup (o.x.rid, k) = none := by
  by_contra c
  obtain ⟨κ, u⟩ := Option.ne_none_iff_exists'.1 c
  obtain ⟨⟨t₁, nonces, rc, -, -, -, wh⟩, -⟩ := h.records.failed _ k κ u
  obtain ⟨-, -, -, e, H₀, rfl, -, len, -⟩ := b.form
  have et : t₁ = o.t := by obtain ⟨n, _, -, u, -⟩ := b.1.named; exact (Hashed.rid.inj (A.eq rc u)).1
  have ne : H₀ ≠ [] := by rintro rfl; revert len; unfold lockAt; split <;> simp
  obtain ⟨x, u, -⟩ := wh g (mem_sdiff.2 ⟨et ▸ signers_sub (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩)
  obtain ⟨gv, o₂, H₂, a₂, e₂, l₂⟩ := h.gave_on A b.1.tail.1 ne (b.2.1 e H₀ rfl).2.2.2.1
    (mem_sdiff.2 ⟨signer_tags b.2.2.1 (mem_sdiff.1 hg).1 _, (mem_sdiff.1 hg).2⟩)
  obtain ⟨o₀, u₀, H₁, a₀, b₀, e₀, -, s₀, p₀, c₀, -, -, -, bd, -⟩ := h.records.fail _ g x (mem_sdiff.1 hg).2 u
  have le := bd ln _ o₂ H₂ gv a₂ e₂
  obtain ⟨s₁, s₂, -⟩ := s₀.locks (a₀.batch b₀)
  have n₁ : ¬ lockAt o₀.t < H₁.length + 1 := fun c => by have := s₁.2 c; rw [p₀] at this; cases this
  rw [(a₀.rid A b.1 e₀).1] at n₁
  omega
/-- The attempts that the game's load of j has spent on the hash th. -/
def Gone (w : Both W) (j : Party G) (th : Dig) (τ : ℕ) : Prop := ∃ v₀ ts m, w.Begun v₀ j ∧ (.inl (.opening th ts m), v₀) ∈ w.s.seen ∧ τ ∈ ts
/-- What the books hold of signer j before the phase begins. -/
def Ahead (w : Both W) (t : Task G) (root : Root G) (rid v₀ th : Dig) (r : Broadcast G) (ts : List ℕ) (msg : Bytes) (j : Party G) (p : Base G) (c : ℕ)
    (a : Phase G) (spent : ℕ → Prop) : Prop := w.B.base.lookup (rid, j) = some p ∧ Set' W w.g w.K t root rid r ts w.z j p c a spent ∧
  (∀ τ, spent τ ↔ w.Gone j th τ) ∧ ∃ o h H v list, w.Began j v₀ o th ((r, h, th) :: H) a ts msg ∧ o.t = t ∧ o.x.rid = rid ∧ root j = .inl p.no ∧ w.At j o v H ∧
    w.B.dealt.lookup (rid, j) = some (dealtAt W w.g w.K o) ∧ (p.rounds ↔ isBatch o.t ∧ j ∈ o.t.rounders) ∧ w.Open j o v H ∧ w.Sent o H ∧
    (.inl (.view v r list), th) ∈ w.s.seen ∧ w.A o ((r, 0, th) :: H) = w.A o ((r, h, th) :: H) ∧
    (∀ v' o' H', w.At j o' v' H' → o'.x.rid = rid → H' ≠ [] → w.Open j o' v' H' → w.wrote o' H' = none → H' <:+ H ∧ o' = o) ∧
    ∀ v₁ o' th' H' a ts m, w.Began j v₁ o' th' H' a ts m → w.Begun v₁ j → o'.x.rid = rid → th' = th
theorem Inv.ahead (b : w.Began i v₀ o th H a ts msg) (all : ∀ k ∈ o.t.signers \ G.corrupt, (w.B.said.lookup (v₀, k)).isSome)
    (hg : g ∈ o.t.signers \ G.corrupt) (ln : w.Line g o.x.rid) (nb : ¬ w.Begun v₀ i) {root} (rt : w.B.roots.lookup o.x.rid = some (o.t, root))
    (hj : j ∈ o.t.signers \ G.corrupt) : ∃ p c a spent, w.Ahead o.t root o.x.rid v₀ th ((H.map (·.1)).headD {}) ts msg j p c a spent := by
  have op := b.opens
  have T := h.static.seen
  have hj' := (mem_sdiff.1 hj).2
  have hg' := (mem_sdiff.1 hg).2
  obtain ⟨o₁, H₁, a₁, b₁⟩ := h.began_on A op hj' (all j hj)
  have qt := b₁.quiet
  obtain ⟨-, -, -, e₄, e₅, e₆, -⟩ := b.alike A T b₁
  have nbj := h.none_begun A b nb j hj'
  rw [← e₆, ← e₅, ← e₄]
  rw [← e₅] at ln; rw [← e₅, ← e₄] at rt; rw [← e₄] at hg all hj
  clear b nb e₄ e₅ e₆
  obtain ⟨ld, rt₁, wt, ⟨r, hd, th₁⟩, H₀, rfl, s₀, len, stop, flt, late, fl⟩ := b₁.form
  rw [List.map_cons, List.headD_cons]
  have nf := h.no_fail A b₁ hg ln
  have ad := b₁.batch
  obtain ⟨at₀, rfl, list, vw⟩ := b₁.1.tail
  generalize eu : before o₁ ((r, hd, th₁) :: H₀) = u at at₀ vw
  have ne : H₀ ≠ [] := by rintro rfl; revert len; unfold lockAt; split <;> simp
  obtain ⟨tg, rq, -, wh, tests⟩ := b₁.2.1 _ H₀ rfl
  rw [eu] at wh tests
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (b₁.1.1 ▸ b₁.2.2.2.2.1.1 (b₁.1.1.symm ▸ signers_sub b₁.2.2.2.1)))
  obtain ⟨o₂, root₂, v₂, H₂, r₁, r₂, r₃, r₄, r₅, r₅', r₆⟩ := h.runs.base _ j p hj' hp
  obtain ⟨q₁, q₂, -, q₃, q₄⟩ := r₆ (nf j)
  obtain ⟨sf, rfl⟩ := q₃ u o₁ H₀ at₀ rfl ne wh (wrote_batch ad.1)
  cases rt.symm.trans r₁
  obtain rfl : H₀ = H₂ := by
    obtain ⟨P, rfl⟩ := sf
    induction P using List.reverseRecOn with
    | nil => rfl
    | append_singleton P e _ =>
      refine (stop e ?_).elim
      rw [List.append_assoc] at q₂
      clear * - q₂ ad
      induction P with
      | nil => exact q₂
      | cons _ P ih => exact ih (Sent.back ad q₂)
  obtain rfl : v₂ = u := (r₃.before (r, hd, th₁)).symm.trans eu
  obtain ⟨-, -, -, -, fr, -, -, -⟩ := h.phases.opened j v₀ _ _ _ _ _ _ b₁ (all j hj)
  -- the phases that the good signer opened
  obtain ⟨og, Hg, ag, bg⟩ := h.began_on A op hg' (all g hg)
  obtain ⟨-, -, -, -, eg, -⟩ := b₁.alike A T bg
  have pairs := ((h.phases.opened g v₀ _ _ _ _ _ _ bg (all g hg)).2.2.2.2.2.2.2 (eg ▸ ln)).2
  have old {v₁ th₂ ts₁ m₁} (bn : w.Begun v₁ j) (o₃ : (.inl (.opening th₂ ts₁ m₁), v₁) ∈ w.s.seen) {o' H'} (td' : w.At j o' th₂ H') (e : o'.x.rid = o₁.x.rid) :
      th₂ = th₁ ∧ ts.Disjoint ts₁ := by
    obtain ⟨n, un⟩ := Option.isSome_iff_exists.1 bn
    obtain ⟨x₃, th₃, H₃, a₃, ts₃, m₃, _, b₃, -, al, -⟩ := h.phases.begun v₁ j n hj' un
    obtain ⟨-, rfl, rfl, rfl, -⟩ := Led.unique A b₃.opens o₃ .first .first
    obtain ⟨-, e₃, -⟩ := b₃.1.across A td'
    rw [(b₃.1.rid A b₁.1 (e₃.trans e)).1] at al
    obtain ⟨x₄, H₄, a₄, b₄⟩ := h.began_on A o₃ hg' (al g hg).2
    obtain ⟨-, -, -, -, e₄, -⟩ := b₃.alike A T b₄
    obtain ⟨y₁, y₂⟩ := pairs v₁ _ _ _ _ _ _ b₄ (al g hg).2 (by rw [e₄, e₃, e, eg])
    exact ⟨y₁, y₂.resolve_left fun c => nbj (c ▸ bn)⟩
  rw [if_neg (not_not.2 ad.1)] at q₄
  split_ifs at q₄ with rd
  · obtain ⟨r₀, list₀, th₀, s₁, s₂, s₃, s₄, v₅, ts₅, m₅, s₅, s₆⟩ := q₄
    obtain ⟨n₅, u₅⟩ := Option.isSome_iff_exists.1 s₅
    obtain ⟨x₅, th₅, H₅, a₅, ts₆, m₆, _, b₅, -⟩ := h.phases.begun v₅ j n₅ hj' u₅
    obtain ⟨-, rfl, rfl, rfl, -⟩ := Led.unique A b₅.opens s₆ .first .first
    obtain ⟨-, -, -, e₅', H₆, rfl, -⟩ := b₅.form
    obtain ⟨td₆, -, l₆, vw₆⟩ := b₅.1.tail
    rw [(Hashed.view.inj (A.eq vw₆ s₁)).1] at td₆
    obtain ⟨-, e₇, -⟩ := td₆.across A at₀
    obtain ⟨rfl, -⟩ := old s₅ s₆ b₅.1 e₇
    obtain rfl : r₀ = r := (Hashed.view.inj (A.eq s₁ vw)).2.1
    have ph : (w.A o₁ ((r₀, 0, th₅) :: H₀)).2.phases 0 = some a₁ := (congrArg (·.2.phases 0) (flt _)).trans b₁.2.2.2.2.2.1
    simp only [OnBytes.Core.Mirror, ph] at s₄
    obtain ⟨c, hc, a', r₇, r₈⟩ := s₄
    exact ⟨p, c, a₁, _, hp, ⟨hc, (List.getElem?_eq_some_iff.1 r₇).1, ld, rt₁, wt, qt, fun n mn => ⟨fun ⟨v₁, ts₁, m₁, y₁, y₂, y₃⟩ =>
      (old y₁ y₂ b₁.1 rfl).2 mn y₃, fun pool mp => fr pool mp n mn⟩, .inl ⟨rd, a', r₇, r₈⟩⟩, fun _ => Iff.rfl,
      o₁, hd, H₀, _, list, b₁, rfl, rfl, r₂, at₀, r₅, r₅', q₁, s₀, vw, flt _, q₃, s₃⟩
  · obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.1 late
    have mi := q₄.2
    simp only [OnBytes.Core.Mirror, ha₀] at mi
    obtain ⟨c, hc, a', r₇, -⟩ := mi
    refine ⟨p, c, a₁, fun _ => False, hp, ⟨hc, (List.getElem?_eq_some_iff.1 r₇).1, ld, rt₁, wt, qt, fun n mn => ⟨id, fun pool mp => fr pool mp n mn⟩,
      .inr ⟨rd, rfl, o₁, H₀, th₁, b₁.1.1, rfl, b₁.1.2.1, ad, q₄.2, late, s₀, (congrArg (ready ·.2) (flt _)).trans b₁.2.2.2.2.2.2.1,
        (congrArg (·.2.phases 0) (flt _)).trans b₁.2.2.2.2.2.1, fun y my => ?_⟩⟩, fun τ => ⟨False.elim, fun ⟨v₁, ts₁, m₁, y₁, y₂, _⟩ => ?_⟩,
      o₁, hd, H₀, _, list, b₁, rfl, rfl, r₂, at₀, r₅, r₅', q₁, s₀, vw, flt _, q₃, fun v₁ o' th' H' a ts m y₁ y₂ y₃ => (q₄.1 v₁ o' th' H' a ts m y₁ y₂ y₃).elim⟩
    · have := tests y my
      simp only [fl y my, Bool.false_eq_true, if_false] at this ⊢
      refine ⟨this.1, fun k mk hk => ?_⟩
      obtain ⟨yk, sk, ek⟩ := (h.tags.said _ _ _ _ _ hk (this.2 k mk hk)).resolve_right fun ⟨o₃, _, a₃, n, _⟩ => n ((a₃.across A at₀).1 ▸ ad.1)
      rcases h.tags.true _ k yk hk sk with ⟨o₃, H₃, a₃, -, s₃, -, tg₃⟩ | ⟨v₁, _, _, _, _, _, _, X, b₃, -, ld₃, -⟩
      swap; · exact (at₀.ne_led A b₃.opens ld₃).elim
      obtain ⟨et, e₃, -, e₄, l₃, -⟩ := a₃.across A at₀
      have b₃ := a₃.batch (et ▸ ad.1)
      obtain ⟨root₃, rt₃, tg₄⟩ := tg₃ (e₃ ▸ nf k) (h.tags.echo _ _ _ _ _ (this.2 k mk hk) _ _ a₃).1 (wrote_batch b₃.1)
      rw [e₃, et] at rt₃; rw [e₃] at tg₄
      cases rt.symm.trans rt₃
      exact ⟨yk, OnBytes.Core.tagAt.scripted tg₄ (script_batch b₃ ad et.symm e₄.symm (.inl s₃) (.inl s₀)) ((s₃.locks b₃).1.2 (by rw [et]; omega)) late, ek.symm.trans (back_said ..)⟩
    · obtain ⟨n, un⟩ := Option.isSome_iff_exists.1 y₁
      obtain ⟨x₃, th₃, H₃, a₃, ts₃, m₃, _, b₃, -⟩ := h.phases.begun v₁ j n hj' un
      obtain ⟨-, rfl, -⟩ := Led.unique A b₃.opens y₂ .first .first
      exact q₄.1 _ _ _ _ _ _ _ b₃ y₁ (b₃.1.across A b₁.1).2.1
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
