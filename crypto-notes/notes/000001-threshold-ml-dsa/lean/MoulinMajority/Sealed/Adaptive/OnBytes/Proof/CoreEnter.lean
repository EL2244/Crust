import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreHalf
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i j : Party G} {t : Task G} {x : Sown G} {v : Dig} {r : Broadcast G} {H : Hist G} {f : Formed G} {E : Party G → Prop}
namespace Both
/-- Party i has sent its tags on v among S. -/
def more (w : Both D) (i : Party G) (v : Dig) (S : Finset (Party G)) (f : Formed G) (made : List (Party G × Party G × Dig × Tagged))
    (fresh fresh' : List (Dig × Party G × Party G)) (held : List ((Label × Dig × Party G) × Mark × Stream)) (left : List (Dig × Party G × Party G × Mark)) :
    Both D := { w with
  s := { w.s with made := made ++ w.s.made, formed := ((.view, v, i), S) :: w.s.formed, fresh := fresh, held := held }
  B := { w.B with formed := ((.view, v, i), f) :: w.B.formed, fresh := fresh', left := left } }
section
variable {S : Finset (Party G)} {made : List (Party G × Party G × Dig × Tagged)} {fresh fresh' : List (Dig × Party G × Party G)}
  {held : List ((Label × Dig × Party G) × Mark × Stream)} {left : List (Dig × Party G × Party G × Mark)} {l : Label} {v' v₀ th : Dig} {T : Finset (Party G)}
theorem more_gave : (w.more i v S f made fresh fresh' held left).B.Gave l v' j ↔ (l, v', j) = (.view, v, i) ∨ w.B.Gave l v' j := gave_cons
theorem more_gave' : (w.more i v S f made fresh fresh' held left).s.Gave l v' j ↔ (l, v', j) = (.view, v, i) ∨ w.s.Gave l v' j := gave_cons
theorem whole_more (h : w.B.Whole l v' T) : (w.more i v S f made fresh fresh' held left).B.Whole l v' T := fun k u => more_gave.2 (.inr (h k u))
theorem whole_more' (h : w.s.Whole l v' T) : (w.more i v S f made fresh fresh' held left).s.Whole l v' T := fun k u => more_gave'.2 (.inr (h k u))
theorem whole_old (n : (l, v') ≠ (.view, v)) (h : (w.more i v S f made fresh fresh' held left).B.Whole l v' T) : w.B.Whole l v' T :=
  fun k u => (more_gave.1 (h k u)).resolve_left fun e => n (by cases e; rfl)
theorem Open.more (h : w.Open t v' H) : (w.more i v S f made fresh fresh' held left).Open t v' H := h.imp_right whole_more
theorem Passed.more (h : w.Passed j t x v' H) : (w.more i v S f made fresh fresh' held left).Passed j t x v' H := fun e H' u =>
  let ⟨p₁, p₂, p₃, p₄⟩ := h e H' u; ⟨p₁, p₂, p₃, fun u b => ⟨(p₄ u b).1.more, (p₄ u b).2⟩⟩
theorem Began.more {a ts msg} (h : w.Began j v₀ t x th H a ts msg) : (w.more i v S f made fresh fresh' held left).Began j v₀ t x th H a ts msg :=
  ⟨h.1, h.2.1.more, h.2.2⟩
theorem Inv.began_again (h : w.Inv m) (A : Apart w.s.seen) {a ts msg} (s : (w.B.said.lookup (v₀, j)).isSome)
    (b : (w.more i v S f made fresh fresh' held left).Began j v₀ t x th H a ts msg) : w.Began j v₀ t x th H a ts msg := by
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 s
  have a₁ : w.At j t x th H := b.1
  have o₁ : (.inl (.opening th ts msg), v₀) ∈ w.s.seen := b.2.2.2.2.2.2
  rcases h.tags.true v₀ j y a₁.2.1 u with ⟨t₀, x₀, H₀, a₀, -⟩ | ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · exact (Led.ne_tied A o₁ .first a₀.2.2.2).elim
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Led.unique A b₀.2.2.2.2.2.2 o₁ ld .first
  obtain ⟨rfl, rfl, rfl⟩ := At.same A b₀.1 a₁
  exact ⟨a₁, b₀.2.1, b.2.2⟩
theorem Held.more {b} (h : w.Held l v' j T b) (n : (l, v', j) ≠ (.view, v, i)) (e : ∀ k ≠ (.view, v, i), held.lookup k = w.s.held.lookup k) :
    (w.more i v S f made fresh fresh' held left).Held l v' j T b :=
  ⟨(lookup_ne n).trans h.1, h.2.imp (fun u => (e _ n).trans u) fun u => ⟨(e _ n).trans u.1, whole_more' u.2⟩⟩
theorem pad_more (n : (l, v', j) ≠ (.view, v, i)) (e : ∀ k ≠ (.view, v, i), held.lookup k = w.s.held.lookup k) :
    (w.more i v S f made fresh fresh' held left).pad l v' j T = w.pad l v' j T := congrArg (Option.elim · _ _) (e _ n)
theorem ProcOk.more {a a'} (h : w.ProcOk j a a') : (w.more i v S f made fresh fresh' held left).ProcOk j a a' :=
  ⟨h.1, h.2.1, h.2.2.1, fun l => (h.2.2.2 l).imp_right fun ⟨H, p₁, p₂, p₃, p₄, p₅, p₆⟩ => ⟨H, p₁, p₂.more, p₃, p₄, p₅,
    p₆.imp_left fun ⟨q₁, q₂, q₃, q₄, q₅, q₆⟩ => ⟨q₁, q₂, q₃, q₄, fun u => more_gave.2 (.inr (q₅ u)), q₆⟩⟩⟩
end
theorem At.admits (a : w.At j t x v H) : Admits x.i (mine w.S.recs x.i) t := by rw [a.1]; exact a.2.2.1
theorem At.tail {e} (a : w.At j t x v (e :: H)) : ∃ u, w.At j t x u H ∧ Before w.s.seen u v :=
  let ⟨u, list, p, q⟩ := a.2.2.2.tail; ⟨u, ⟨a.1, a.2.1, a.2.2.1, p⟩, _, list, q⟩
/-- Below a whole hash lies a whole hash at each lower depth. -/
theorem Inv.below (h : w.Inv m) (A : Apart w.s.seen) {g} (hg : g ∈ t.signers \ G.corrupt) {n} (pos : 0 < n) : ∀ (k : ℕ) {j x v H}, w.At j t x v H → H.length = n + k →
    w.B.Whole .view v (taggers t (H.length + 1)) → ∃ x' v' H', w.At g t x' v' H' ∧ x'.rid = x.rid ∧ H'.length = n ∧ w.B.Whole .view v' (taggers t (n + 1)) := by
  have mem {d} : g ∈ taggers t d \ G.corrupt := mem_sdiff.2 ⟨signers_taggers (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩
  intro k
  induction k with
  | zero =>
    intro j x v H a len o
    obtain ⟨x₁, H₁, a₁, e₁, l₁, -⟩ := h.gave_at A a (mem_sdiff.1 hg).2 (o g mem)
    exact ⟨x₁, v, H₁, a₁, e₁, by omega, by rwa [len] at o⟩
  | succ k ih =>
    intro j x v H a len o
    obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (o g mem)
    obtain ⟨t₀, x₀, r, H₀, a₀, ps, -⟩ := h.records.view v g y (mem_sdiff.1 hg).2 u
    obtain ⟨rfl, e₂, -, e₄⟩ := a₀.2.2.2.across A a.2.2.2
    have l₀ : H₀.length + 1 = H.length := by simpa using congrArg List.length e₄
    obtain ⟨u', a', b⟩ := a₀.tail
    have op := ((ps _ _ rfl).2.2.2 u' b).1.resolve_left fun e => by rw [e] at l₀; simp at l₀; omega
    obtain ⟨x', v', H', p₁, p₂, p₃⟩ := ih a' (by omega) op
    exact ⟨x', v', H', p₁, p₂.trans e₂, p₃⟩
/-- Before i sends, no whole hash of the session lies as deep as v. -/
theorem Inv.shallow (h : w.Inv m) (A : Apart w.s.seen) (s : w.Sending i t x v r H f) (o : ∀ k ∈ taggers t (H.length + 2) \ G.corrupt, k = i ∨ w.B.Gave .view v k)
    {j t' x' v' H'} (a : w.At j t' x' v' H') (e : x'.rid = x.rid) (ne : H' ≠ []) (o' : w.B.Whole .view v' (taggers t' (H'.length + 1))) : H'.length ≤ H.length := by
  obtain ⟨g, hg, ln⟩ := s.good
  obtain ⟨rfl, -⟩ := s.at'.2.2.2.rid A a.2.2.2 e.symm
  have mem {d} : g ∈ taggers t d \ G.corrupt := mem_sdiff.2 ⟨signers_taggers (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩
  by_contra c
  obtain ⟨x₁, v₁, H₁, a₁, e₁, l₁, o₁⟩ := h.below A hg (n := H.length + 1) (by omega) (H'.length - (H.length + 1)) a (by omega) o'
  rcases o g mem with rfl | u
  · have := (s.top ln).2 v₁ t x₁ H₁ (o₁ g mem) a₁ (e₁.trans e); omega
  · obtain ⟨x₂, H₂, a₂, e₂, l₂, -⟩ := h.gave_at A s.at' (mem_sdiff.1 hg).2 u
    cases h.records.line g v t x₂ H₂ v₁ t x₁ H₁ (e₂ ▸ ln) u (o₁ g mem) a₂ a₁ (by rw [e₁, e₂, e]) (by rw [l₁, l₂]; rfl)
    exact s.new (o₁ i (mem_sdiff.2 ⟨s.mem, s.at'.2.1⟩))
/-- The runs of the game stand at the hash before v. -/
theorem Inv.tip (h : w.Inv m) (A : Apart w.s.seen) (s : w.Sending i t x v r H f) (o : ∀ k ∈ taggers t (H.length + 2) \ G.corrupt, k = i ∨ w.B.Gave .view v k)
    {j t' x' e H'} (a : w.At j t' x' v (e :: H')) (ps : w.Passed j t' x' v (e :: H')) (st : w.Sent t' x' (e :: H')) :
    w.B.said.lookup (v, j) = none ∧ ((w.B.failed.lookup (x'.rid, j)).isSome → (e :: H').length + 1 < lockAt t') ∧
    (w.B.failed.lookup (x'.rid, j) = none → ∀ p, w.B.base.lookup (x'.rid, j) = some p → ∃ root, w.B.roots.lookup x'.rid = some (t', root) ∧
      p.ready = false ∧ Twin w.z (firstReply root x'.rid) (fun _ => False) p (w.A t' x' H').2 ∧
      ∀ v' t'' x'' H'', w.At j t'' x'' v' H'' → x''.rid = x'.rid → H'' ≠ [] → j ∈ taggers t'' (H''.length + 1) →
        w.B.Whole .view v' (taggers t'' (H''.length + 1)) → H'' <:+ H' ∧ x'' = x') := by
  obtain ⟨rfl, e₂, -, e₄⟩ := s.at'.2.2.2.across A a.2.2.2
  have len : H'.length = H.length := by simpa using (congrArg List.length e₄).symm
  refine ⟨Option.eq_none_iff_forall_ne_some.2 fun y u => ?_, fun u => ?_, fun nf p hp => ?_⟩
  · rcases h.tags.true v j y a.2.1 u with ⟨t₀, x₀, H₀, a₀, op, -⟩ | ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
    · obtain ⟨rfl, rfl, rfl⟩ := At.same A a a₀
      exact s.new ((op.resolve_left nofun) i (mem_sdiff.2 ⟨by rw [List.length_cons, len]; exact s.mem, s.at'.2.1⟩))
    · exact Led.ne_tied A b₀.2.2.2.2.2.2 ld a.2.2.2
  · obtain ⟨κ, u⟩ := Option.isSome_iff_exists.1 u
    obtain ⟨t₀, nonces, r₀, -, -, -, wf, -⟩ := h.records.failed _ j κ u
    obtain ⟨_, -, r₁, -⟩ := a.2.2.2.named
    obtain rfl : t₀ = t := (Hashed.rid.inj (A.eq r₀ r₁)).1
    obtain ⟨g, hg, ln⟩ := s.good
    have gf := wf g (mem_sdiff.2 ⟨signers_sub (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩)
    rcases o g (mem_sdiff.2 ⟨signers_taggers (mem_sdiff.1 hg).1, (mem_sdiff.1 hg).2⟩) with rfl | gv
    · exact ((s.top ln).1 (e₂ ▸ gf)).elim
    obtain ⟨x₁, H₁, a₁, e₁, l₁, -⟩ := h.gave_at A a (mem_sdiff.1 hg).2 gv
    obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 gf
    obtain ⟨t₁, x₀, v₀, H₀, a₀, e₀, -, s₀, p₀, c₀, -, -, -, -, bd, -⟩ := h.records.fail _ g y (mem_sdiff.1 hg).2 u
    obtain ⟨rfl, -⟩ := a.2.2.2.rid A a₀.2.2.2 e₀.symm
    have le := bd (e₂ ▸ ln) v _ x₁ H₁ gv a₁ e₁
    obtain ⟨s₁, s₂, -⟩ := Core.Sent.stage a₀.admits s₀
    have n₁ : ¬ lockAt t₀ < H₀.length + 1 := fun c => by have := s₁.2 c; rw [p₀] at this; cases this
    have n₂ : H₀.length + 1 ≠ lockAt t₀ := fun c => c₀ (s₂.2 c)
    omega
  obtain ⟨t₀, root, x₀, v₀, H₀, rt, -, a₀, e₀, -, rest⟩ := h.runs.base _ j p a.2.1 hp
  obtain ⟨op₀, s₀, mx, br⟩ := rest nf
  obtain ⟨rfl, -⟩ := a.2.2.2.rid A a₀.2.2.2 e₀.symm
  have short (ne : H₀ ≠ []) : H₀.length ≤ H'.length := len ▸ h.shallow A s o a₀ (e₀.trans e₂.symm) ne (op₀.resolve_left ne)
  obtain ⟨u, au, bu⟩ := a.tail
  obtain ⟨q₁, -, -, q₄⟩ := ps _ _ rfl
  by_cases c : H' = []
  · subst c
    obtain rfl : H₀ = [] := by_contra fun ne => ne (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (short ne)))
    have same : w.A t x' [] = w.A t x₀ [] := batch_nil a₀.admits (a.1.trans a₀.1.symm) e₀.symm
    refine ⟨root, rt, ?_, ?_, fun v' t'' x'' H'' a' e' ne _ wh => ?_⟩
    · by_contra c
      rw [if_pos (by simpa using c)] at br
      obtain ⟨r', _, _, -, rd, -⟩ := br
      have := (ready_stage a₀.admits s₀ rd).1
      unfold lockAt at this; split_ifs at this <;> simp at this
    · split_ifs at br with c
      · obtain ⟨r', _, _, -, rd, -⟩ := br
        have := (ready_stage a₀.admits s₀ rd).1
        unfold lockAt at this; split_ifs at this <;> simp at this
      · rw [same]; exact br.2
    · have := h.shallow A s o a' (e'.trans e₂.symm) ne wh
      have := List.length_pos_iff.2 ne
      simp at len; omega
  obtain ⟨sf, rfl⟩ := mx u t x' H' au rfl c q₁ ((q₄ u bu).1.resolve_left c)
  obtain rfl : H' = H₀ := sf.eq_of_length_le (short fun e => c (List.eq_nil_of_suffix_nil (e ▸ sf)))
  have nr : p.ready = false := by
    by_contra c
    rw [if_pos (by simpa using c)] at br
    obtain ⟨r', _, _, -, rd, -⟩ := br
    exact (ready_stage a₀.admits s₀ rd).2.1 e st
  rw [if_neg (by simp [nr])] at br
  exact ⟨root, rt, nr, br.2, mx⟩
theorem Inv.enter (hG : G.Ok) (h : w.Inv m) (A : Apart w.s.seen) (s : w.Sending i t x v r H f) : (w.tagged' i t x v r H f).Half m v i fun _ => True := by
  let S := taggers t (H.length + 2); let H₁ : Hist G := (r, f.2.1) :: H; let b := bytesAt D w.g w.K w.S.recs t x H₁ v
  let w₁ : Both D := { w with s := { w.s with made := madeBy D i v 0 (w.A t x H₁) ++ w.s.made } }
  have sl₁ : w₁.Seals := { h.seals with }
  have c : ¬ w₁.s.Gave .view v i := fun u => s.new ((h.seals.gave ..).1 u)
  have ag : w₁.s.Agrees .view v S := (h.agrees A s.at').1 nofun
  let s' := w₁.s.closed w.g true i .view v S b; let B' := marks w.B w.g w.K i .view v S f
  have eq : w.tagged' i t x v r H f = w.more i v S f (madeBy D i v 0 (w.A t x H₁)) s'.fresh B'.fresh s'.held B'.left := by
    show ({ w with s := s', B := B' } : Both D) = _
    have e₁ : s' = _ := if_neg c
    have e₂ : B' = _ := if_neg s.new
    rw [e₁, e₂]; rfl
  have hd : ∀ k ≠ (Label.view, v, i), s'.held.lookup k = w.s.held.lookup k := fun k n => closed_held (s := w₁.s) (.inl n)
  have nw := closed_new (w := w₁) (l := .view) (v := v) (i := i) (S := S) (m := b) sl₁ c
  have fs : s'.formed = ((.view, v, i), S) :: w.s.formed := congrArg Mid.formed (if_neg c)
  have fb : B'.formed = ((.view, v, i), f) :: w.B.formed := congrArg Books.formed (if_neg s.new)
  rw [eq]
  obtain ⟨st, sl, rc, tg, ph, rn, pr⟩ := id h
  have whole {T} (o : (w.more i v S f (madeBy D i v 0 (w.A t x H₁)) s'.fresh B'.fresh s'.held B'.left).B.Whole .view v T) (e : T = S) :
      ∀ k ∈ S \ G.corrupt, k = i ∨ w.B.Gave .view v k := fun k u => (more_gave.1 (o k (e ▸ u))).imp_left fun e => by cases e; rfl
  refine ⟨{ st with }, { tg with mine := fun j k v' e hj u => ?_, theirs := fun y u => List.mem_append_right _ (tg.theirs u), true := fun v' j y hj u => ?_, given := fun j t' x' v' H' a g e k => ?_ },
    ⟨fun j v₀ t' x' th H' a ts msg bg sd => ?_, fun v₀ j n hj u => ?_, ph.apart, ph.loads, ph.below⟩, A, fun pads hp => ?_, fun l v' j => ?_, fun v' j f' hj u => ?_,
    fun rid j f' hj u => ?_, fun j v₁ t₁ x₁ H₁' v₂ t₂ x₂ H₂ ln g₁ g₂ a₁ a₂ e len => ?_, fun rid j κ u => ?_, fun v' j f' t' x' H' u a => ?_, fun l v' j T u => ?_, fun rid j p hj u => ?_,
    rn.dealt, rn.roots, rn.once, rn.based, rn.unlisted, rn.single, rn.marked,
    fun j hj q => (pr j hj q).imp_right fun ⟨a, a', p₁, p₂, p₃⟩ => ⟨a, a', p₁, p₂, p₃.more⟩⟩
  · rcases List.mem_append.1 u with u | u
    · obtain ⟨y, hy⟩ := s.sent
      obtain ⟨-, -, -, -, -, -, -, -, ec, -⟩ := Core.Sent.stage s.at'.admits s.sent
      simp only [madeBy, show (w.A t x H₁).1.1 = .sent y from hy] at u
      split_ifs at u with mi
      swap; · cases u
      obtain ⟨k', -, u⟩ := List.mem_map.1 (List.mem_reverse.1 u)
      cases u
      exact .inr ⟨t, x, H₁, s.at', nofun, more_gave.2 (.inl rfl), ec ▸ mi, congrArg (fun b : Message G => D.wire.said (faceOf (w.A t x H₁).2 0) i (b.entry k)) (show w.msg t x H₁ = y from congrArg bodyOf hy).symm⟩
    · exact (tg.mine j k v' e hj u).imp_right fun ⟨t', x', H', p₁, p₂, p₃, p₄⟩ => ⟨t', x', H', p₁, p₂, more_gave.2 (.inr p₃), p₄⟩
  · exact (tg.true v' j y hj u).imp (fun ⟨t', x', H', p₁, p₂, p₃⟩ => ⟨t', x', H', p₁, p₂.more, p₃⟩)
      fun ⟨v₀, t', x', th, H', a, ts, msg, X, p₁, p₂⟩ => ⟨v₀, t', x', th, H', a, ts, msg, X, p₁.more, p₂⟩
  · rcases more_gave.1 g with g | g
    · cases g
      obtain ⟨rfl, rfl, rfl⟩ := At.same A s.at' a
      obtain ⟨y, hy⟩ := s.sent
      obtain ⟨-, -, -, -, -, -, -, -, ec, -⟩ := Core.Sent.stage s.at'.admits s.sent
      refine List.mem_append_left _ ?_
      simp only [madeBy, show (w.A t x H₁).1.1 = .sent y from hy]
      rw [if_pos (show i ∈ echoIn (w.A t x H₁).2 0 from ec ▸ e)]
      exact List.mem_reverse.2 (List.mem_map.2 ⟨k, List.mem_finRange k,
        congrArg (fun b : Message G => (i, k, v, D.wire.said (faceOf (w.A t x H₁).2 0) i (b.entry k))) (show w.msg t x H₁ = y from congrArg bodyOf hy).symm⟩)
    · exact List.mem_append_right _ (tg.given j t' x' v' H' a g e k)
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened j v₀ t' x' th H' a ts msg (h.began_again A sd bg) sd
    exact ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, fun l => ⟨(p₈ l).1, fun v₀' t'' x'' th' H'' a' ts' m' b' s' =>
      (p₈ l).2 v₀' t'' x'' th' H'' a' ts' m' (h.began_again A s' b') s'⟩⟩
  · obtain ⟨t', x', th, H', a, ts, msg, root, p₁, p₂⟩ := ph.begun v₀ j n hj u
    exact ⟨t', x', th, H', a, ts, msg, root, p₁.more, p₂⟩
  · exact Seals.marked (w := w₁) (x := f) (m := b) sl₁ ag s.mem s.at'.2.1 rfl rfl fs.symm rfl rfl fb.symm rfl rfl hp
  · exact more_gave'.trans ((or_congr_right (sl.gave ..)).trans more_gave.symm)
  · by_cases n : (Label.view, v', j) = (.view, v, i)
    · cases n
      cases (lookup_at.symm.trans u : some f = some f')
      refine ⟨t, x, r, H, s.at', s.passed.more, s.known, s.sent, s.mem, s.aged, s.task, s.sown, s.th, s.past, s.shade,
        ⟨lookup_at, nw.2.elim (fun u => .inl u.2) fun u => .inr ⟨u.2, whole_more' u.1⟩⟩, fun n => (n rfl).elim, fun _ n => (n ⟨rfl, trivial⟩).elim, fun o _ => ?_⟩
      obtain ⟨q₁, q₂, q₃⟩ := h.tip A s (whole o rfl) s.at' s.passed s.sent
      exact ⟨q₁, q₂, fun nf p hp => let ⟨root, r₁, r₂, r₃, r₄⟩ := q₃ nf p hp
        ⟨root, r₁, r₂, r₃, fun v₂ t₂ x₂ H₂ n a e ne mt wh => r₄ v₂ t₂ x₂ H₂ a e ne mt (whole_old (fun e => n (by cases e; rfl)) wh)⟩⟩
    obtain ⟨t', x', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅⟩ := rc.view v' j f' hj ((lookup_ne n).symm.trans u)
    refine ⟨t', x', r', H', p₁, p₂.more, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃.more n hd, fun _ => by rw [pad_more n hd]; exact q₄,
      fun o k => q₅ (whole_old (fun e => k ⟨by cases e; rfl, trivial⟩) o), fun o ⟨e, _⟩ => ?_⟩
    subst e
    obtain ⟨rfl, -, -, e₄⟩ := s.at'.2.2.2.across A p₁.2.2.2
    have len : H'.length = H.length := by simpa using (congrArg List.length e₄).symm
    obtain ⟨y₁, y₂, y₃⟩ := h.tip A s (whole o (by rw [List.length_cons, len])) p₁ p₂ p₄
    exact ⟨y₁, y₂, fun nf p hp => let ⟨root, r₁, r₂, r₃, r₄⟩ := y₃ nf p hp
      ⟨root, r₁, r₂, r₃, fun v₂ t₂ x₂ H₂ n a e ne mt wh => r₄ v₂ t₂ x₂ H₂ a e ne mt (whole_old (fun e => n (by cases e; rfl)) wh)⟩⟩
  · have u' : w.B.formed.lookup (.failed, rid, j) = some f' := (lookup_ne (by nofun)).symm.trans u
    obtain ⟨t', x', v', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃⟩ := rc.fail rid j f' hj u'
    refine ⟨t', x', v', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁.more nofun hd, fun l v₂ t₂ x₂ H₂ g a e => ?_, fun o => q₃ (whole_old nofun o)⟩
    rcases more_gave.1 g with g | g
    · cases g
      obtain ⟨-, rfl, -⟩ := At.same A s.at' a
      subst e
      exact ((s.top l).1 (by rw [Books.Gave, u']; rfl)).elim
    · exact q₂ l v₂ t₂ x₂ H₂ g a e
  · rcases more_gave.1 g₁ with g₁ | g₁ <;> rcases more_gave.1 g₂ with g₂ | g₂
    · cases g₁; cases g₂; rfl
    · cases g₁
      obtain ⟨-, rfl, rfl⟩ := At.same A s.at' a₁
      have := (s.top ln).2 v₂ t₂ x₂ H₂ g₂ a₂ e
      simp at len; omega
    · cases g₂
      obtain ⟨-, rfl, rfl⟩ := At.same A s.at' a₂
      have := (s.top (e ▸ ln)).2 v₁ t₁ x₁ H₁' g₁ a₁ e.symm
      simp at len; omega
    · exact rc.line j v₁ t₁ x₁ H₁' v₂ t₂ x₂ H₂ ln g₁ g₂ a₁ a₂ e len
  · obtain ⟨t', nonces, p₂, p₃, p₄, p₅, p₆, p₇⟩ := rc.failed rid j κ u
    exact ⟨t', nonces, p₂, p₃, p₄, p₅, whole_more p₆, p₇⟩
  · by_cases n : (Label.view, v', j) = (.view, v, i)
    · cases n
      cases (lookup_at.symm.trans u : some f = some f')
      obtain ⟨-, -, rfl⟩ := At.same A s.at' a
      exact s.hist
    · exact rc.hist v' j f' t' x' H' ((lookup_ne n).symm.trans u) a
  · by_cases n : (l, v', j) = (.view, v, i)
    · cases n
      cases (lookup_at.symm.trans u : some S = some T)
      exact ⟨t, x, H₁, s.at'.2.2.2, nofun, rfl⟩
    · exact rc.shape l v' j T ((lookup_ne n).symm.trans u)
  · obtain ⟨t', root, x', v', H', p₁, p₂, p₃, p₄, p₅, p₆⟩ := rn.base rid j p hj u
    refine ⟨t', root, x', v', H', p₁, p₂, p₃, p₄, p₅, fun nf => ?_⟩
    obtain ⟨q₁, q₂, q₃, q₄⟩ := p₆ nf
    refine ⟨q₁.more, q₂, fun v₂ t₂ x₂ H₂ n a e ne mt wh => q₃ v₂ t₂ x₂ H₂ a e ne mt (whole_old (fun e => n ⟨by cases e; rfl, trivial⟩) wh), ?_⟩
    split_ifs at q₄ ⊢
    · obtain ⟨r', list, th, s₁, s₂, s₃, s₄⟩ := q₄
      exact ⟨r', list, th, s₁, s₂, fun v₀ t₂ x₂ th' H₂ a ts msg bg be => s₃ v₀ t₂ x₂ th' H₂ a ts msg (h.began_again A (h.begun_said hj be) bg) be, s₄⟩
    · exact ⟨fun v₀ t₂ x₂ th' H₂ a ts msg bg be => q₄.1 v₀ t₂ x₂ th' H₂ a ts msg (h.began_again A (h.begun_said hj be) bg) be, q₄.2⟩
/-- The round is open for all, or the hash is not whole. -/
theorem Half.close (h : w.Half m v i E) (hi : i ∉ G.corrupt) {pads body S} (fi : w.s.formed.lookup (.view, v, i) = some S) (done : w.B.Whole .view v S → ∀ j ∈ S \ G.corrupt, ¬ E j)
    (hp : ∀ l y v i P, pads.lookup (l, y, v, i) = some P ↔
      ∃ S, w.s.formed.lookup (l, v, i) = some S ∧ w.s.held.lookup (l, v, i) = some (y, P) ∧ (i ∈ G.corrupt ∨ w.s.Whole l v S))
    (hb : ∀ t x H, w.At i t x v H → body = under (w.pad .view v i S) (List.replicate 48 0 ++ bytesAt D w.g w.K w.S.recs t x H v)) :
    Inv { w with B := { w.B with pads := pads, sent := ((v, i), body) :: w.B.sent } } m := by
  have same {j t x H} (a : w.At j t x v H) : taggers t (H.length + 1) = S := by
    obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 ((h.gave .view v i).1 (by rw [Mid.Gave, fi]; rfl))
    obtain ⟨t₀, x₀, r, H₀, a₀, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := h.view v i y hi u
    obtain ⟨rfl, -, -, e₄⟩ := a₀.2.2.2.across h.apart a.2.2.2
    rw [← show ((r, y.2.1) :: H₀).length = H.length by simpa using congrArg List.length e₄]
    exact Option.some.inj (hd.1.symm.trans fi)
  refine ⟨{ h.static with }, { h.seals pads hp with }, ⟨fun v' j f' hj u => ?_, h.fail, h.line, h.failed, h.hist, h.shape⟩, { h.tags with }, { h.phases with },
    ⟨fun rid j p hj u => ?_, h.dealt, h.roots, h.once, h.based, h.unlisted, h.single, h.marked⟩, h.procs⟩
  · obtain ⟨t', x', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, -⟩ := h.view v' j f' hj u
    refine ⟨t', x', r', H', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, ?_, fun o => q₅ o fun ⟨e, k⟩ => ?_⟩
    · by_cases n : (v', j) = (v, i)
      · cases n; rw [hb _ _ _ p₁, ← same p₁]; exact lookup_at
      · exact (lookup_ne n).trans (q₄ n)
    · subst e; exact done (same p₁ ▸ o) j (same p₁ ▸ mem_sdiff.2 ⟨p₅, p₁.2.1⟩) k
  · obtain ⟨t', root, x', v', H', p₁, p₂, p₃, p₄, p₅, p₆⟩ := h.base rid j p hj u
    refine ⟨t', root, x', v', H', p₁, p₂, p₃, p₄, p₅, fun nf => ?_⟩
    obtain ⟨q₁, q₂, q₃, q₄⟩ := p₆ nf
    refine ⟨q₁, q₂, fun v₂ t₂ x₂ H₂ a e ne mt wh => q₃ v₂ t₂ x₂ H₂ (fun ⟨e', k⟩ => ?_) a e ne mt wh, q₄⟩
    subst e'; exact done (same a ▸ wh) j (same a ▸ mem_sdiff.2 ⟨mt, a.2.1⟩) k
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
