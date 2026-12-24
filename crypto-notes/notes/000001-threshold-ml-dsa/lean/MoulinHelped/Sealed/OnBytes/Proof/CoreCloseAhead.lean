import MoulinHelped.Sealed.OnBytes.Proof.CoreCloseLoop
import MoulinHelped.Sealed.OnBytes.Proof.CoreSpeak
import MoulinHelped.Sealed.OnBytes.Proof.CoreGive
import MoulinHelped.Sealed.OnBytes.Proof.CoreHalf
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i j g : Party G} {t t' : Task G} {x x' : Sown G} {v v₀ th th' : Dig} {H H' : Hist G} {a a' b : Phase G} {ts ts' : List ℕ}
  {msg msg' : Bytes} {f f' : Bool}

theorem first_size {o} (h : quickAt o a ts msg [] = some b) : sizeOf t ts (stepOf b) = (0, 1536 * ts.length) ∧ ownOf b = false := by
  obtain ⟨f, k, br⟩ := quick_brief h
  have := br.stage
  simp only [stepOf, ownOf, br.head, Option.elim_some]
  cases e : f.step <;> rw [e] at this <;> first | exact ⟨rfl, rfl⟩ | cases this
namespace Both
theorem Began.alike (A : Apart w.s.seen) (b : w.Began i f v₀ t x th H a ts msg) (b' : w.Began j f' v₀ t' x' th' H' a' ts' msg') :
    f' = f ∧ th' = th ∧ ts' = ts ∧ msg' = msg ∧ t' = t ∧ x'.rid = x.rid ∧ H'.map Prod.fst = H.map Prod.fst := by
  cases A.eq b'.seen b.seen
  obtain ⟨rfl, e₂, -, e₄⟩ := b'.1.2.2.2.across A b.1.2.2.2
  exact ⟨rfl, rfl, rfl, rfl, rfl, e₂, e₄⟩
theorem Records.stood (h : w.Records) (A : Apart w.s.seen) (a : w.At j t x v H) (u : w.B.Gave .view v g) :
    ∃ x' H', w.At g t x' v H' ∧ x'.rid = x.rid ∧ H'.length = H.length := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨t₀, x₀, r, H₀, a₀, -⟩ := h.view v g f u
  obtain ⟨rfl, e₂, -, e₄⟩ := a₀.2.2.2.across A a.2.2.2
  exact ⟨x₀, _, a₀, e₂, by simpa using congrArg List.length e₄⟩
variable (h : w.Pre v m) (A : Apart w.s.seen)
include h A
theorem Pre.began_at (o : (.inl (.opening th f ts msg), v₀) ∈ w.s.seen) (s : w.Opened f v₀ j) : ∃ t x H a, w.Began j f v₀ t x th H a ts msg := by
  cases f
  · obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 s
    rcases h.tags.true v₀ j y u with ⟨t₀, x₀, H₀, a₀, -⟩ | ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
    · obtain ⟨_, _, _, e⟩ := a₀.2.2.2.view; cases A.eq e o
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Led.unique A b₀.seen o ld .first
    exact ⟨_, _, _, _, b₀⟩
  · obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 s
    obtain ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, Y, b, b₀, -, sm, -⟩ := h.record v₀ j y u
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Summed.unique A b₀.seen o sm .first
    exact ⟨_, _, _, _, b₀⟩
/-- The phase from v has not begun in the game. -/
theorem Pre.unbegun (b : w.Began i true v t x th H a ts msg) (k) : ¬ w.Begun v k := fun u => by
  obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨-, f, t', x', th', H', a', ts', m', root, b', -, -, q⟩ := h.begun v k n u
  obtain ⟨rfl, -⟩ := b.alike A b'
  obtain ⟨⟨u₁, _, n₁, s₁, -⟩, q₂, -⟩ := q
  rcases List.eq_nil_or_concat (w.fedY v) with e | ⟨Y, y, e⟩
  · exact n₁ (e ▸ s₁).nil
  · obtain ⟨u₂, n₂, s₂, -⟩ := q₂ y [] (by rw [e, List.concat_eq_append]; exact List.suffix_append ..)
    exact n₂ s₂.nil
/-- A phase that has begun in this session started from the same hash, on other attempts. -/
theorem Pre.older (b : w.Began i true v t x th H a ts msg) (all : ∀ k ∈ t.signers \ G.corrupt, w.Opened true v k) (hg : g ∈ t.signers \ G.corrupt) (ln : w.Line g x.rid)
    {v₁} (b₁ : w.Began j f v₁ t' x' th' H' a' ts' msg') (bn : w.Begun v₁ j) (e : x'.rid = x.rid) : th' = th ∧ ts.Disjoint ts' := by
  obtain ⟨tg, xg, Hg, ag, bg⟩ := h.began_at A b.seen (all g hg)
  obtain ⟨-, -, -, -, rfl, eg, -⟩ := b.alike A bg
  obtain ⟨n, un⟩ := Option.isSome_iff_exists.1 bn
  obtain ⟨-, f₃, t₃, x₃, th₃, H₃, a₃, ts₃, m₃, _, b₃, -, al, -⟩ := h.begun v₁ j n un
  obtain ⟨rfl, rfl, rfl, rfl, rfl, e₃, -⟩ := b₁.alike A b₃
  obtain ⟨rfl, -⟩ := b.1.2.2.2.rid A b₁.1.2.2.2 e.symm
  have og := (al g (mem_sdiff.2 ⟨by split_ifs; exacts [(mem_sdiff.1 hg).1, signers_holders (mem_sdiff.1 hg).1], (mem_sdiff.1 hg).2⟩)).2
  obtain ⟨_, x₄, H₄, a₄, b₄⟩ := h.began_at A b₁.seen og
  obtain ⟨-, -, -, -, rfl, e₄, -⟩ := b₁.alike A b₄
  obtain ⟨y₁, y₂⟩ := ((h.opened g true v _ _ _ _ _ _ _ bg (all g hg)).2.2.2.2.2.2.2 (eg ▸ ln)).2 _ _ _ _ _ _ _ _ _ b₄ og (by rw [e₄, e, eg])
  exact ⟨y₁, y₂.resolve_left fun c => h.unbegun A b j (c ▸ bn)⟩
omit h A in
/-- What the books hold of signer j before four rounds begin. -/
def Before' (w : Both D) (t : Task G) (root : Root G) (rid v th : Dig) (r : Broadcast G) (ts : List ℕ) (msg : Bytes) (d : Transcript G) (j : Party G) (s : Seat G) : Prop :=
  w.B.base.lookup (rid, j) = some s.p ∧ Poised D w.g w.K w.S.recs t root rid v r ts msg d w.z j s ∧
  (∀ τ, s.spent τ ↔ ∃ f v₀ ts m, w.Begun v₀ j ∧ (.inl (.opening th f ts m), v₀) ∈ w.s.seen ∧ τ ∈ ts) ∧ (w.first v j).1 = said₀ w.g w.K t v j s ∧
  ∃ x h H u list, w.Began j true v t x th ((r, h) :: H) (armed w.g w.K t j rid s.a) ts msg ∧ x.rid = rid ∧ root j = .inl s.p.no ∧ w.At j t x u H ∧
    w.B.dealt.lookup (rid, j) = some (w.msg t x []) ∧ w.Open t u H ∧ w.Sent t x H ∧ (.inl (.view u r list), th) ∈ w.s.seen ∧
    s.m = (w.A t x ((r, 0) :: H)).2 ∧ ready s.m ∧
    ∀ v' t' x' H', w.At j t' x' v' H' → x'.rid = rid → H' ≠ [] → j ∈ taggers t' (H'.length + 1) →
      w.B.Whole .view v' (taggers t' (H'.length + 1)) → x' = x ∧ (H' <:+ H ∨ s.p.ready ∧ H'.tail = H)
theorem Pre.ahead (b : w.Began i true v t x th H a ts msg) (all : ∀ k ∈ t.signers \ G.corrupt, w.Opened true v k) (hg : g ∈ t.signers \ G.corrupt) (ln : w.Line g x.rid)
    {root} (rt : w.B.roots.lookup x.rid = some (t, root)) (hj : j ∈ t.signers \ G.corrupt) {look : Proc G × ℕ × Dig × Vals}
    (lk : ∃ f ∈ w.B.spoke.lookup (v, j), look.1 = f.1 ∧ look.2.1 = f.2.1 ∧ look.2.2.1 = f.2.2.1) : ∃ s : Seat G, s.look = look ∧
    w.Before' t root x.rid v th ((H.map Prod.fst).headD {}) ts msg
      (rooted (firstReply root x.rid) ⟨t.afterCommit, { request := (ts, msg), fast := true } :: a.transcript.past⟩) j s := by
  obtain ⟨y, hy, l₁, l₂, -⟩ := lk
  obtain ⟨v₁, t₁, x₁, th₁, H₁, a₁, ts₁, m₁, Y, b₁, bj, -, sm, qk, fst, -, -, c₁, c₂, c₃, c₄, ⟨b', hb', like, -⟩, ⟨y₀, hy₀, p₀, hp₀, c₅, c₆, -⟩, -⟩ := h.record v j y hy
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Summed.unique A bj.seen b.seen sm .first
  obtain ⟨-, -, -, -, rfl, e₅, e₆⟩ := b.alike A bj
  have ad := bj.1.admits
  obtain ⟨⟨r, hd⟩, H₀, rfl⟩ : ∃ e H₀, H₁ = e :: H₀ := by
    cases H₁ with
    | nil => exact ((Core.Sent.stage ad (sent_nil ad)).2.2.2.1 bj.2.2.2.2.2.1).elim
    | cons e H₀ => exact ⟨e, H₀, rfl⟩
  obtain ⟨mj, rq, sn, pv⟩ := bj.2.1 _ H₀ rfl
  have rd := bj.2.2.2.2.2.1
  obtain ⟨len, nsn, flat, -, -, a₀, pool, S, key, k, ec, res, -, pa, tk, tk', -, rt₀⟩ := ready_stage ad sn rd
  obtain rfl : armed w.g w.K t₁ j x₁.rid a₀ = a₁ := by have := bj.2.2.2.2.1; rw [show (w.A t₁ x₁ _).2.phases 0 = _ from ec] at this; exact Option.some.inj this
  obtain rfl : pool = p₀ := by rw [show (armed _ _ _ _ _ a₀).result = _ from res] at hp₀; exact Option.some.inj hp₀
  have past : a.transcript.past = a₀.transcript.past := by
    obtain ⟨ai, ei, rfl⟩ := Option.map_eq_some_iff.1 b.2.2.2.2.1
    have := script_eq b.1.admits ad e₆ (.inr b.2.2.2.2.2.1) (.inr rd)
    simp only [scriptOf, show (batchAt D w.g w.K w.S.recs t₁ x₁ _).2.phases 0 = _ from ec, show (batchAt D w.g w.K w.S.recs t₁ x H).2.phases 0 = _ from ei,
      Option.some.injEq] at this
    exact (congrArg Transcript.past this).symm
  rw [← e₆, ← e₅, List.map_cons, List.headD_cons, past]
  rw [← e₅] at ln rt
  have mem {d} : g ∈ taggers t₁ d \ G.corrupt := mem_sdiff.2 ⟨signers_taggers (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩
  have lock : 16 ≤ lockAt t₁ := by unfold lockAt; split <;> omega
  have gave (k) (hk : k ∈ t₁.signers \ G.corrupt) : w.B.Gave .view th₁ k := let ⟨_, _, _, _, bk⟩ := h.began_at A bj.seen (all k hk); bk.2.2.2.2.2.2.1
  obtain ⟨xg, Hg, ag, eg, lg⟩ := h.records.stood A bj.1 (gave g hg)
  have nf (k) : w.B.failed.lookup (x₁.rid, k) = none := Option.eq_none_iff_forall_ne_some.2 fun κ u => by
    obtain ⟨-, t₀, nonces, r₀, -, -, -, wf⟩ := h.records.failed _ k κ u
    obtain ⟨_, -, r₁, -⟩ := bj.1.2.2.2.named
    obtain rfl : t₀ = t₁ := (Hashed.rid.inj (A.eq r₀ r₁)).1
    obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (wf g (mem_sdiff.2 ⟨signers_sub (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩))
    obtain ⟨t₂, x₀, v₀, H₂, a₂, e₀, -, s₀, p₂, -, -, -, -, -, bd, -⟩ := h.records.fail _ g y u
    obtain ⟨rfl, -⟩ := bj.1.2.2.2.rid A a₂.2.2.2 e₀.symm
    have le := bd ln th₁ _ xg Hg (gave g hg) ag eg
    have n₁ : ¬ lockAt t₀ < H₂.length + 1 := fun c => by have := (Core.Sent.stage a₂.admits s₀).1.2 c; rw [p₂] at this; cases this
    rw [lg, List.length_cons] at le; omega
  obtain ⟨u, list, td, vw⟩ := bj.1.2.2.2.tail
  have au : w.At j t₁ x₁ u H₀ := ⟨bj.1.1, bj.1.2.1, bj.1.2.2.1, td⟩
  have ne : H₀ ≠ [] := fun c => by rw [c] at len; simp at len <;> omega
  obtain ⟨op, tests⟩ := pv u ⟨_, _, vw⟩
  have wu := op.resolve_left ne
  obtain ⟨p, bp⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 bj.2.2.2.1.1)
  rw [bj.1.1] at bp
  obtain ⟨t₀, root₀, x₀, v₀, H₂, rt', rn, a₂, e₀, dl, rest⟩ := h.runs.base _ j p bp
  cases rt.symm.trans rt'
  obtain ⟨op₀, s₀, mx, br⟩ := rest (nf j)
  obtain ⟨rfl, sf⟩ := mx u t₁ x₁ H₀ au rfl ne mj wu
  obtain rfl : H₀ = H₂ := by
    have sh := Core.Sent.short ad s₀
    rcases sf with sf | ⟨rp, sf⟩
    · exact sf.eq_of_length_le (by omega)
    · rw [if_pos rp] at br
      obtain ⟨r', -, -, -, rd', -⟩ := br
      have := (ready_stage ad s₀ rd').1
      have := congrArg List.length sf
      simp only [List.length_tail] at this; omega
  obtain rfl : v₀ = u := by
    obtain ⟨x₃, H₃, a₃, e₃, l₃⟩ := h.records.stood A au (wu g mem)
    obtain ⟨x₄, H₄, a₄, e₄, l₄⟩ := h.records.stood A a₂ (op₀.resolve_left ne g mem)
    exact h.records.line g u t₁ x₃ H₃ v₀ t₁ x₄ H₄ (e₃ ▸ ln) (wu g mem) (op₀.resolve_left ne g mem) a₃ a₄ (by rw [e₃, e₄]) (by omega)
  obtain ⟨-, -, -, -, fr, -⟩ := h.opened j true v₁ _ _ _ _ _ _ _ bj (all j hj)
  have ph : (w.A t₁ x₁ ((r, 0) :: H₀)).2.phases 0 = some a₀ := (congrArg (·.2.phases 0) flat).trans ec
  have rd₀ : ready (w.A t₁ x₁ ((r, 0) :: H₀)).2 := (congrArg (ready ·.2) flat).trans rd
  have brf := (quick_brief qk).choose_spec.choose_spec
  have poised (c spent) (ld : p.load = some c) (fs : ∀ n ∈ ts₁, ¬ spent n) (st) : Poised D w.g w.K w.S.recs t₁ root x₁.rid v₁ r ts₁ m₁
      (rooted (firstReply root x₁.rid) ⟨t₁.afterCommit, { request := (ts₁, m₁), fast := true } :: a₀.transcript.past⟩) w.z j
      ⟨p, c, (w.A t₁ x₁ ((r, 0) :: H₀)).2, a₀, pool, spent, b₁, look⟩ :=
    ⟨ld, (h.loads _ _ _ bp ld).1, ph, pa.trans bj.1.1, tk.trans tk'.symm, res, rt₀, (mem_sdiff.1 hj).1, qk, by rw [brf.script, ← tk.trans tk'.symm]; rfl,
      fun n mn => ⟨fs n mn, fr pool hp₀ n mn⟩, ⟨l₁ ▸ c₁, l₁ ▸ c₂, by rw [l₁, c₃]; rfl, by rw [l₁, l₂]; exact c₄, ⟨b', by rw [l₁, l₂]; exact hb', like⟩,
        y₀, l₁ ▸ hy₀, c₅.trans (tk.trans tk'.symm), c₆⟩, st⟩
  by_cases rp : p.ready
  · rw [if_pos rp] at br
    obtain ⟨r', list', th', s₁, -, s₃, -, mi⟩ := br
    obtain ⟨yg, q'⟩ := Option.isSome_iff_exists.1 (s₃ g hg)
    obtain ⟨t₃, x₃, r₃, H₃, a₃, -⟩ := h.records.view th' g yg q'
    obtain ⟨u₃, l₃, td₃, b₃⟩ := a₃.2.2.2.tail
    cases A.eq b₃ s₁
    obtain ⟨rfl, e₃, -, e₄⟩ := td₃.across A td
    obtain rfl : th' = th₁ := h.records.line g th₁ t₃ xg Hg th' t₃ x₃ _ (eg ▸ ln) (gave g hg) (s₃ g hg) ag a₃ (e₃.trans eg.symm)
      (by have := congrArg List.length e₄; simp only [List.length_map] at this; rw [lg, List.length_cons, List.length_cons, this])
    cases A.eq vw s₁
    obtain ⟨c, ld⟩ : ∃ c, p.load = some c := by have mi' := mi; simp only [Mirror, ph] at mi'; exact ⟨_, mi'.choose_spec.1⟩
    refine ⟨_, rfl, bp, poised c _ ld (fun n mn ⟨f₂, v₂, ts₂, m₂, y₁, y₂, y₃⟩ => ?_) (.inl ⟨rp, mi⟩), fun _ => Iff.rfl, fst, x₁, hd, H₀, _, list, bj, rfl, rn, au, dl, op₀, sn, vw,
      rfl, rd₀, mx⟩
    obtain ⟨n₂, u₂⟩ := Option.isSome_iff_exists.1 y₁
    obtain ⟨-, _, _, _, _, _, _, _, _, _, b₂, -⟩ := h.begun v₂ j n₂ u₂
    cases A.eq b₂.seen y₂
    exact (h.older A bj all hg ln b₂ y₁ (b₂.1.2.2.2.across A bj.1.2.2.2).2.1).2 mn y₃
  · rw [if_neg rp] at br
    have late : ((w.A t₁ x₁ H₀).2.phases 0).isSome := (Core.Sent.stage ad sn).1.2 (by omega)
    obtain ⟨c, ld⟩ : ∃ c, p.load = some c := by
      obtain ⟨c₁, e₁⟩ := Option.isSome_iff_exists.1 late
      have mi := br.2; simp only [Mirror, e₁] at mi; exact ⟨_, mi.choose_spec.1⟩
    refine ⟨_, rfl, bp, poised c _ ld (fun _ _ => id) (.inr ⟨rp, rfl, x₁, H₀, bj.1.1, rfl, bj.1.2.2.1, br.2, late, sn, rfl, rd₀, fun y my => ?_⟩),
      fun τ => ⟨False.elim, fun ⟨f₂, v₂, ts₂, m₂, y₁, y₂, _⟩ => ?_⟩, fst, x₁, hd, H₀, _, list, bj, rfl, rn, au, dl, op₀, sn, vw, rfl, rd₀, mx⟩
    · have fl := ready_flat ad sn rd y my
      have := tests y my
      simp only [fl, Bool.false_eq_true, if_false] at this ⊢
      refine ⟨this.1, fun k mk hk => ?_⟩
      obtain ⟨yk, sk, ek⟩ := h.tags.said _ _ _ _ (this.2 k mk hk)
      rcases h.tags.true _ k yk sk with ⟨t₃, x₃, H₃, a₃, -, s₃, -, tg₃⟩ | ⟨v₂, _, _, _, _, _, _, _, X, b₃, -, ld₃, -⟩
      swap; · exact (Led.ne_tied A b₃.seen ld₃ td).elim
      obtain ⟨rfl, e₃, -, e₄⟩ := a₃.2.2.2.across A td
      have ec₃ := h.tags.echo _ _ _ _ (this.2 k mk hk) _ _ _ a₃
      have s₃ : w.Sent t₃ x₃ H₃ := s₃.resolve_right fun rd => by rw [echoAt, if_pos rd] at ec₃; cases ec₃
      obtain ⟨root₃, rt₃, tg₄⟩ := tg₃ (e₃ ▸ nf k) ec₃
      rw [e₃] at rt₃ tg₄
      cases rt.symm.trans rt₃
      have l₃ : H₃.length = H₀.length := by simpa using congrArg List.length e₄
      obtain ⟨c₃, f₃⟩ := Option.isSome_iff_exists.1 ((Core.Sent.stage a₃.admits s₃).1.2 (by omega))
      obtain ⟨c₄, f₄⟩ := Option.isSome_iff_exists.1 late
      have sc := script_eq a₃.admits ad e₄.symm (.inl s₃) (.inl sn)
      refine ⟨yk, ?_, ek.symm.trans (back_said ..)⟩
      simp only [tagAt, scriptOf, f₃, f₄, Option.some.injEq] at tg₄ sc ⊢
      rwa [sc]
    · obtain ⟨n₂, u₂⟩ := Option.isSome_iff_exists.1 y₁
      obtain ⟨-, _, _, _, _, _, _, _, _, _, b₂, -⟩ := h.begun v₂ j n₂ u₂
      cases A.eq b₂.seen y₂
      exact br.1 _ _ _ _ _ _ _ _ _ b₂ y₁ (b₂.1.2.2.2.across A bj.1.2.2.2).2.1
end Both
end MoulinHelped.Sealed.OnBytes.Core
