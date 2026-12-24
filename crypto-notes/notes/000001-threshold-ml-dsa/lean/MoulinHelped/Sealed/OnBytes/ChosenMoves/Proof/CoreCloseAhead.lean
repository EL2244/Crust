import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreSpeak
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreOnlineAhead
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf lastOf Loaded Heard' Plain lockAt scriptOf
  phase_stage phase_nil phase_fixed phase_echo phase_end commons_length commons_cons suffix_cons_of online_honest echoIn Passes' Kin formed_quiet)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i j g : Party G} {o o' : Origin G} {v v' v₀ th th' : Dig} {H H' : Path G} {a a' : Phase G} {ts ts' : List ℕ}
  {msg msg' : Bytes} {f f' : Bool}

namespace Both
variable {c₀ : Dig} (h : w.Pre c₀ m) (A : w.s.seen.Apart)
include h A
theorem Pre.began_on (p : (.inl (.opening th f ts msg), v₀) ∈ w.s.seen) (s : w.Opened f v₀ j) :
    ∃ o H a, w.Began j f v₀ o th H a ts msg := by
  cases f
  · obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (show (w.B.said.lookup (v₀, j)).isSome from s)
    rcases h.tags.true v₀ j y u with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
    · exact (a₀.ne_led A p .first).elim
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Led.unique A b₀.op p ld .first
    exact ⟨_, _, _, b₀⟩
  · obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (show (w.B.spoke.lookup (v₀, j)).isSome from s)
    obtain ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, Y, c, b₀, -, sm, -⟩ := h.record v₀ j y u
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Summed.unique A b₀.op p sm .first
    exact ⟨_, _, _, b₀⟩
theorem Pre.gave_on (a : w.At j o v H) (ne : H ≠ []) (p : w.Open j o v H) (hg : g ∈ tagging o.t (H.length + 1) \ G.corrupt) :
    w.B.Gave .view v g ∧ ∃ o' H', w.At g o' v H' ∧ o'.x.rid = o.x.rid ∧ H'.length = H.length := by
  obtain ⟨p₁, p₂⟩ := p.resolve_left ne
  have gv : w.B.Gave .view v g := by
    by_cases c : g = j
    · exact c ▸ p₁
    obtain ⟨x, u, -⟩ := p₂ g (mem_sdiff.2 ⟨mem_erase.2 ⟨c, (mem_sdiff.1 hg).1⟩, (mem_sdiff.1 hg).2⟩)
    rw [Books.Gave, u]; rfl
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 gv
  obtain ⟨o₀, r, H₀, a₀, -⟩ := h.records.view v g f u
  obtain ⟨-, e₂, -, -, e₅, -⟩ := a₀.across A a
  exact ⟨gv, o₀, _, a₀, e₂, e₅⟩
theorem Pre.no_fail (b : w.Began i f v₀ o th H a ts msg) (hg : g ∈ o.t.signers \ G.corrupt) (ln : w.Line g o.x.rid) (k) : w.B.failed.lookup (o.x.rid, k) = none := by
  by_contra c
  obtain ⟨κ, u⟩ := Option.ne_none_iff_exists'.1 c
  obtain ⟨o₁, a₁, -, e₁, -, wh⟩ := h.records.failed _ k κ u
  obtain ⟨-, -, -, e, H₀, rfl, -, len, -⟩ := b.form
  have et := (a₁.rid A b.1 e₁).1
  have ne : H₀ ≠ [] := by rintro rfl; revert len; unfold lockAt; split <;> simp
  obtain ⟨x, u, -⟩ := wh g (mem_sdiff.2 ⟨et ▸ holders_sub (signers_holders (mem_sdiff.1 hg).1), (mem_sdiff.1 hg).2⟩)
  obtain ⟨gv, o₂, H₂, a₂, e₂, l₂⟩ := h.gave_on A b.1.tail.1 ne (b.2.1 e H₀ rfl).2.2.2.1
    (mem_sdiff.2 ⟨signer_tags b.2.2.1 (mem_sdiff.1 hg).1 _, (mem_sdiff.1 hg).2⟩)
  obtain ⟨o₀, u₀, H₁, a₀, b₀, e₀, -, s₀, p₀, c₀, -, -, -, bd, -⟩ := h.records.fail _ g x u
  have le := bd ln _ o₂ H₂ gv a₂ e₂
  obtain ⟨s₁, s₂, -⟩ := s₀.locks (a₀.batch b₀)
  have n₁ : ¬ lockAt o₀.t < H₁.length + 1 := fun c => by have := s₁.2 c; rw [p₀] at this; cases this
  rw [(a₀.rid A b.1 e₀).1] at n₁
  omega
theorem Pre.ahead (b : w.Began i f v₀ o th H a ts msg) (all : ∀ k ∈ (if f then o.t.signers else o.t.holders) \ G.corrupt, w.Opened f v₀ k)
    (hg : g ∈ o.t.signers \ G.corrupt) (ln : w.Line g o.x.rid) (nb : ∀ k, ¬ w.Begun v₀ k) {root} (rt : w.B.roots.lookup o.x.rid = some (o.t, root))
    (hj : j ∈ (if f then o.t.signers else o.t.holders) \ G.corrupt) :
    ∃ o₁ p c a spent, w.Ahead f o.t root o.x.rid v₀ th ((H.map (·.1)).headD {}) ts msg j o₁ p c a spent := by
  have op := b.op
  have T := h.static.seen
  obtain ⟨o₁, H₁, a₁, b₁⟩ := h.began_on A op (all j hj)
  obtain ⟨-, -, -, e₄, e₅, e₆, -⟩ := b.alike A T b₁
  have nbj := nb j
  rw [← e₆, ← e₅, ← e₄]
  rw [← e₅] at ln; rw [← e₅, ← e₄] at rt; rw [← e₄] at hg all hj
  clear b nb e₄ e₅ e₆
  obtain ⟨ld, rt₁, wt, ⟨r, hd, th₁⟩, H₀, rfl, s₀, len, stop, flt, late, fl⟩ := b₁.form
  obtain ⟨a₀, ph₀, rfl⟩ := Option.map_eq_some_iff.1 b₁.arm
  rw [List.map_cons, List.headD_cons]
  have nf := h.no_fail A b₁ hg ln
  have ad := b₁.batch
  obtain ⟨at₀, rfl, list, vw⟩ := b₁.1.tail
  generalize eu : before o₁ ((r, hd, th₁) :: H₀) = u at at₀ vw
  have ne : H₀ ≠ [] := by rintro rfl; revert len; unfold lockAt; split <;> simp
  obtain ⟨tg, rq, -, wh, tests⟩ := b₁.2.1 _ H₀ rfl
  rw [eu] at wh tests
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 (b₁.1.1 ▸ b₁.2.2.2.2.1.1 (b₁.1.1.symm ▸ holders_sub b₁.2.2.2.1)))
  obtain ⟨o₂, root₂, v₂, H₂, r₁, r₂, r₃, r₄, r₅, r₅', r₆⟩ := h.runs.base _ j p hp
  obtain ⟨q₁, q₂, -, q₃, q₄⟩ := r₆ (nf j)
  obtain ⟨sf, rfl⟩ := q₃ u o₁ H₀ at₀ rfl ne wh (wrote_batch ad.1)
  cases rt.symm.trans r₁
  rw [if_neg (not_not.2 ad.1)] at q₄
  rw [gist_batch ad.1, gist_batch ad.1] at sf
  replace sf : H₀ <:+ H₂ := sf.resolve_right fun ⟨rd, e⟩ => by
    rw [if_pos rd] at q₄
    obtain ⟨r₀, -, th₀, -, s₂, -⟩ := q₄
    rw [Both.A, Core.run_batch ad.1] at s₂
    have := (OnBytes.Core.ready_stage (e := (r₀, 0)) ad.2 ((Core.sent_batch ad.1).1 q₂) s₂).1
    rw [flat_length] at this
    rcases H₀ with _ | ⟨_, _⟩
    · exact ne rfl
    · cases e; simp only [List.length_cons, List.tail_cons] at len this; omega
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
  obtain ⟨-, -, -, -, fr, -, -, -⟩ := h.opened j f v₀ _ _ _ _ _ _ b₁ (all j hj)
  -- the phases that the good signer opened
  obtain ⟨og, Hg, ag, bg⟩ := h.began_on A op (all g (seat_of hg))
  obtain ⟨-, -, -, -, eg, eg', -⟩ := b₁.alike A T bg
  have pairs := ((h.opened g f v₀ _ _ _ _ _ _ bg (all g (seat_of hg))).2.2.2.2.2.2.2 (eg ▸ ln)).2
  have old {f₁ v₁ th₂ ts₁ m₁} (bn : w.Begun v₁ j) (o₃ : (.inl (.opening th₂ f₁ ts₁ m₁), v₁) ∈ w.s.seen) {o' H'} (td' : w.At j o' th₂ H') (e : o'.x.rid = o₁.x.rid) :
      th₂ = th₁ ∧ ts.Disjoint ts₁ := by
    obtain ⟨n, un⟩ := Option.isSome_iff_exists.1 bn
    obtain ⟨-, f₃, x₃, th₃, H₃, a₃, ts₃, m₃, _, b₃, -, al, -⟩ := h.begun v₁ j n un
    obtain ⟨rfl, rfl, rfl, rfl⟩ := opens_eq A b₃.op o₃
    obtain ⟨-, e₃, -⟩ := b₃.1.across A td'
    rw [(b₃.1.rid A b₁.1 (e₃.trans e)).1] at al
    obtain ⟨x₄, H₄, a₄, b₄⟩ := h.began_on A o₃ (al g (seat_of hg)).2
    obtain ⟨-, -, -, -, e₄, -⟩ := b₃.alike A T b₄
    obtain ⟨y₁, y₂⟩ := pairs _ v₁ _ _ _ _ _ _ b₄ (al g (seat_of hg)).2 (by rw [e₄, e₃, e, eg])
    exact ⟨y₁, y₂.resolve_left fun c => nbj (c ▸ bn)⟩
  split_ifs at q₄ with rd
  · obtain ⟨r₀, list₀, th₀, s₁, s₂, s₀', s₃, s₄⟩ := q₄
    obtain rfl : th₀ = th₁ := by
      obtain ⟨y, u₅⟩ := Option.isSome_iff_exists.1 (s₀' g hg)
      obtain ⟨o₅, r₅, H₅, a₅, -⟩ := h.records.view th₀ g y u₅
      obtain ⟨td₆, -, l₆, vw₆⟩ := a₅.tail
      rw [(Hashed.view.inj (A.eq vw₆ s₁)).1] at td₆
      obtain ⟨-, e₇, -, -, e₈, -⟩ := td₆.across A at₀
      refine h.records.line g th₁ og Hg th₀ o₅ _ (eg ▸ ln) bg.gv (s₀' g hg) bg.1 a₅ (e₇.trans eg.symm) ?_
      have l₂ := congrArg List.length eg'
      simp only [List.length_map, List.length_cons] at l₂ ⊢; omega
    obtain rfl : r₀ = r := (Hashed.view.inj (A.eq s₁ vw)).2.1
    have ph : (w.A o₁ ((r₀, 0, th₀) :: H₀)).2.phases 0 = some a₀ := (congrArg (·.2.phases 0) (flt _)).trans ph₀
    simp only [OnBytes.Core.Mirror, ph] at s₄
    obtain ⟨c, hc, a', r₇, r₈⟩ := s₄
    exact ⟨o₁, p, c, a₀, _, hp, ⟨b₁.1.1, rfl, rfl, hc, (List.getElem?_eq_some_iff.1 r₇).1, ld, rt₁, wt, fun n mn => ⟨fun ⟨f₁, v₁, ts₁, m₁, y₁, y₂, y₃⟩ =>
      (old y₁ y₂ b₁.1 rfl).2 mn y₃, fun pool mp => fr pool mp n mn⟩, .inl ⟨rd, a', r₇, r₈⟩⟩, fun _ => Iff.rfl,
      hd, H₀, _, list, b₁, rfl, rfl, r₂, at₀, r₅, r₅', q₁, s₀, vw, flt _, ph, q₃, s₃⟩
  · obtain ⟨a₉, ha₀⟩ := Option.isSome_iff_exists.1 late
    have mi := q₄.2
    simp only [OnBytes.Core.Mirror, ha₀] at mi
    obtain ⟨c, hc, a', r₇, -⟩ := mi
    refine ⟨o₁, p, c, a₀, fun _ => False, hp, ⟨b₁.1.1, rfl, rfl, hc, (List.getElem?_eq_some_iff.1 r₇).1, ld, rt₁, wt, fun n mn => ⟨id, fun pool mp => fr pool mp n mn⟩,
      .inr ⟨rd, rfl, H₀, th₁, b₁.1.2.1, ad, q₄.2, late, s₀, (congrArg (ready ·.2) (flt _)).trans b₁.rd,
        (congrArg (·.2.phases 0) (flt _)).trans ph₀, fun y my => ?_⟩⟩, fun τ => ⟨False.elim, fun ⟨f₁, v₁, ts₁, m₁, y₁, y₂, _⟩ => ?_⟩,
      hd, H₀, _, list, b₁, rfl, rfl, r₂, at₀, r₅, r₅', q₁, s₀, vw, flt _, (congrArg (·.2.phases 0) (flt _)).trans ph₀, q₃,
      fun f₁ v₁ o' th' H' a ts m y₁ y₂ y₃ => (q₄.1 f₁ v₁ o' th' H' a ts m y₁ y₂ y₃).elim⟩
    · have := tests y my
      simp only [fl y my, Bool.false_eq_true, if_false] at this ⊢
      refine ⟨this.1, fun k mk hk => ?_⟩
      obtain ⟨yk, sk, ek⟩ := (h.tags.said _ _ _ _ _ (this.2 k mk hk)).resolve_right fun ⟨o₃, _, a₃, n, _⟩ => n ((a₃.across A at₀).1 ▸ ad.1)
      rcases h.tags.true _ k yk sk with ⟨o₃, H₃, a₃, -, s₃, -, tg₃⟩ | ⟨v₁, _, _, _, _, _, _, X, b₃, -, ld₃, -⟩
      swap; · exact (at₀.ne_led A b₃.op ld₃).elim
      obtain ⟨et, e₃, -, e₄, l₃, -⟩ := a₃.across A at₀
      have b₃ := a₃.batch (et ▸ ad.1)
      replace s₃ : w.Sent o₃ H₃ := s₃.resolve_right fun u => by
        rw [Core.run_batch b₃.1] at u
        have := (OnBytes.Core.ready_cases b₃.2 u).1; rw [flat_length, et] at this; omega
      obtain ⟨root₃, rt₃, tg₄⟩ := tg₃ (e₃ ▸ nf k) (h.tags.echo _ _ _ _ _ (this.2 k mk hk) _ _ a₃).1 (wrote_batch b₃.1)
      rw [e₃, et] at rt₃; rw [e₃, gist_batch b₃.1] at tg₄
      cases rt.symm.trans rt₃
      exact ⟨yk, OnBytes.Core.tagAt.scripted tg₄ (script_batch b₃ ad et.symm e₄.symm (.inl s₃) (.inl s₀)) ((s₃.locks b₃).1.2 (by rw [et]; omega)) late, ek.symm.trans (OnBytes.Core.back_said ..)⟩
    · obtain ⟨n, un⟩ := Option.isSome_iff_exists.1 y₁
      obtain ⟨-, f₃, x₃, th₃, H₃, a₃, ts₃, m₃, _, b₃, -⟩ := h.begun v₁ j n un
      obtain ⟨rfl, -⟩ := opens_eq A b₃.op y₂
      exact q₄.1 _ _ _ _ _ _ _ _ b₃ y₁ (b₃.1.across A b₁.1).2.1
/-- The phase from the open context has not begun in the game. -/
theorem Pre.unbegun (b : w.Began i true c₀ o th H a ts msg) (k) : ¬ w.Begun c₀ k := fun u => by
  obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨-, f, o', th', H', a', ts', m', root, b', -, -, q⟩ := h.begun c₀ k n u
  obtain rfl := b.kind A b'
  obtain ⟨⟨u₁, _, n₁, s₁, -⟩, q₂, -⟩ := q
  rcases List.eq_nil_or_concat (w.fedY c₀) with e | ⟨Y, y, e⟩
  · exact n₁ (e ▸ s₁).nil
  · obtain ⟨u₂, n₂, s₂, -⟩ := q₂ y [] (by rw [e, List.concat_eq_append]; exact List.suffix_append ..)
    exact n₂ s₂.nil
/-- A phase that has begun in this session started from the same hash, on other attempts. -/
theorem Pre.older (b : w.Began i true c₀ o th H a ts msg) (all : ∀ k ∈ o.t.signers \ G.corrupt, w.Opened true c₀ k) (hg : g ∈ o.t.signers \ G.corrupt)
    (ln : w.Line g o.x.rid) {v₁} (b₁ : w.Began j f v₁ o' th' H' a' ts' msg') (bn : w.Begun v₁ j) (e : o'.x.rid = o.x.rid) : th' = th ∧ ts.Disjoint ts' := by
  have T := h.static.seen
  obtain ⟨og, Hg, ag, bg⟩ := h.began_on A b.op (all g hg)
  obtain ⟨-, -, -, -, eg, -⟩ := b.alike A T bg
  obtain ⟨n, un⟩ := Option.isSome_iff_exists.1 bn
  obtain ⟨-, f₃, o₃, th₃, H₃, a₃, ts₃, m₃, _, b₃, -, al, -⟩ := h.begun v₁ j n un
  obtain rfl := b₁.kind A b₃
  obtain ⟨-, -, -, -, e₃, -⟩ := b₁.alike A T b₃
  rw [(b₃.1.rid A b.1 (e₃.trans e)).1] at al
  have og' := (al g (seat_of hg)).2
  obtain ⟨o₄, H₄, a₄, b₄⟩ := h.began_on A b₁.op og'
  obtain ⟨-, -, -, -, e₄, -⟩ := b₁.alike A T b₄
  obtain ⟨y₁, y₂⟩ := ((h.opened g true c₀ _ _ _ _ _ _ bg (all g hg)).2.2.2.2.2.2.2 (eg ▸ ln)).2 _ _ _ _ _ _ _ _ b₄ og' (by rw [e₄, e, eg])
  exact ⟨y₁, y₂.resolve_left fun c => h.unbegun A b j (c ▸ bn)⟩
omit A in
theorem Pre.stored_at {S key k} (a : w.At j o v H) (b : isBatch o.t) (mj : j ∈ o.t.parties) (e : o.t.afterCommit = .batch S key k) : Stored w.S.log key := by
  obtain ⟨κ, hd, -⟩ := a.2.2.2.2.1
  obtain ⟨t, x, r, sh, su, pt⟩ := o
  cases t with
  | batch S₀ key₀ k₀ =>
    obtain rfl : key₀ = key := by rcases k₀ with ⟨_, _ | _, _⟩ <;> cases e <;> rfl
    obtain ⟨_, my, -⟩ := heldIn_mem hd mj rfl
    obtain ⟨z, mz, ez⟩ := List.mem_map.1 my
    have := (h.stores.made j a.2.1 z mz).1
    rwa [ez] at this
  | _ => cases b
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
