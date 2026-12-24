import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallAmong
/-! # A fall: the views that become whole -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
set_option linter.unusedSectionVars false
variable [Bad] {G : Setup} {V α β : Type} {D : Form G V} {w : Both D} {m : ℕ} {C : Finset (Party G)}
variable {g k k' : Party G} {t t' : Task G} {x x' : Sown G} {v v' v₀ th : Dig} {H H' : Hist G}
namespace Both
/-- Each party of S outside C has sent on v. -/
def Full (w : Both D) (C : Finset (Party G)) (l : Label) (v : Dig) (S : Finset (Party G)) : Prop := ∀ k ∈ S \ C, w.B.Gave l v k
/-- The set C holds the fallen parties, and each session has a signer outside C whose steps lie on one line. -/
structure Beyond (w : Both D) (C : Finset (Party G)) : Prop where
  sub : G.corrupt ⊆ C
  good : ∀ rid t root, w.B.roots.lookup rid = some (t, root) → ∃ g ∈ t.signers \ C, w.Line g rid
theorem At.admits' (a : w.At k t x v H) : Admits x.i (mine w.S.recs x.i) t := by rw [a.1]; exact a.2.2.1
theorem At.tail' {e} (a : w.At k t x v (e :: H)) : ∃ u, w.At k t x u H ∧ Before w.s.seen u v :=
  let ⟨u, list, p, q⟩ := a.2.2.2.tail; ⟨u, ⟨a.1, a.2.1, a.2.2.1, p⟩, _, list, q⟩
theorem Beyond.full (c : w.Beyond C) {l S} (o : w.B.Whole l v S) : w.Full C l v S :=
  fun k u => o k (mem_sdiff.2 ⟨(mem_sdiff.1 u).1, fun b => (mem_sdiff.1 u).2 (c.sub b)⟩)
variable (h : w.Inv m) (A : Apart w.s.seen)
include h A
theorem Inv.root_of (a : w.At k t x v H) (kn : w.Known t x) : ∃ root, w.B.roots.lookup x.rid = some (t, root) := by
  obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 kn.1)
  obtain ⟨t₀, root, r, -⟩ := h.runs.based _ _ _ e
  obtain ⟨⟨n, u⟩, -⟩ := h.runs.roots _ _ _ r
  obtain ⟨n', -, u', -⟩ := a.2.2.2.named
  cases (Hashed.rid.inj (A.eq u u')).1
  exact ⟨root, r⟩
/-- A standing party that sealed on a hash stands there, and has passed the reply before. -/
theorem Inv.stands (a : w.At k t x v H) (hg : g ∉ G.corrupt) (u : w.B.Gave .view v g) :
    ∃ x' e H', w.At g t x' v (e :: H') ∧ w.Passed g t x' v (e :: H') ∧ x'.rid = x.rid ∧ H'.length + 1 = H.length := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨t₀, x₀, r, H₀, a₀, ps, -⟩ := h.records.view v g f hg u
  obtain ⟨rfl, e₂, -, e₄⟩ := a₀.2.2.2.across A a.2.2.2
  exact ⟨x₀, _, H₀, a₀, ps, e₂, by simpa using congrArg List.length e₄⟩
/-- Below a hash on which a signer sent lies a whole hash at each lower depth. -/
theorem Inv.down (sg : g ∈ t.signers) {n} (pos : 0 < n) : ∀ (d : ℕ) {x v H}, w.At g t x v H → w.B.Gave .view v g → H.length = n + 1 + d →
    ∃ x' v' H', w.At g t x' v' H' ∧ x'.rid = x.rid ∧ H'.length = n ∧ w.B.Whole .view v' (taggers t (n + 1)) := by
  intro d
  induction d with
  | zero =>
    intro x v H a u len
    obtain ⟨x₁, e, H₁, a₁, ps, e₁, l₁⟩ := h.stands A a a.2.1 u
    obtain ⟨u', a', b⟩ := a₁.tail'
    have l : H₁.length = n := by omega
    exact ⟨x₁, u', H₁, a', e₁, l, l ▸ ((ps _ _ rfl).2.2.2 u' b).1.resolve_left fun c => by rw [c] at l; simp at l; omega⟩
  | succ d ih =>
    intro x v H a u len
    obtain ⟨x₁, e, H₁, a₁, ps, e₁, l₁⟩ := h.stands A a a.2.1 u
    obtain ⟨u', a', b⟩ := a₁.tail'
    have op := ((ps _ _ rfl).2.2.2 u' b).1.resolve_left fun c => by rw [c] at l₁; simp at l₁; omega
    obtain ⟨x₂, v₂, H₂, p₁, p₂, p₃⟩ := ih a' (op g (mem_sdiff.2 ⟨signers_taggers sg, a.2.1⟩)) (by omega)
    exact ⟨x₂, v₂, H₂, p₁, p₂.trans e₁, p₃⟩
/-- Beside a view that becomes whole, each other full view of the session lies lower and was whole. -/
theorem Inv.beside (c : w.Beyond C) (a : w.At k t x v H) (kn : w.Known t x) (o : w.Full C .view v (taggers t (H.length + 1)))
    (n : ¬ w.B.Whole .view v (taggers t (H.length + 1))) (a' : w.At k' t' x' v' H') (e : x'.rid = x.rid) (ne : v' ≠ v)
    (o' : w.Full C .view v' (taggers t' (H'.length + 1))) : H'.length < H.length ∧ w.B.Whole .view v' (taggers t' (H'.length + 1)) := by
  obtain ⟨root, rt⟩ := h.root_of A a kn
  obtain ⟨g, hg, ln⟩ := c.good _ _ _ rt
  obtain ⟨rfl, -⟩ := a.2.2.2.rid A a'.2.2.2 e.symm
  obtain ⟨sg, out⟩ := mem_sdiff.1 hg
  have st : g ∉ G.corrupt := fun b => out (c.sub b)
  have mem {d} : g ∈ taggers t d \ C := mem_sdiff.2 ⟨signers_taggers sg, out⟩
  have mem' {d} : g ∈ taggers t d \ G.corrupt := mem_sdiff.2 ⟨signers_taggers sg, st⟩
  obtain ⟨x₁, e₁, H₁, a₁, -, r₁, l₁⟩ := h.stands A a st (o g mem)
  obtain ⟨x₂, e₂, H₂, a₂, -, r₂, l₂⟩ := h.stands A a' st (o' g mem)
  rcases lt_trichotomy H'.length H.length with q | q | q
  · obtain ⟨x₃, v₃, H₃, a₃, r₃, l₃, o₃⟩ := h.down A sg (n := H'.length) (by omega) (H.length - (H'.length + 1)) a₁ (o g mem) (by simp; omega)
    cases h.records.line g v' t x₂ _ v₃ t x₃ H₃ (by rw [r₂, e]; exact ln) (o' g mem) (o₃ g mem') a₂ a₃ (by rw [r₃, r₁, r₂, e]) (by simp; omega)
    exact ⟨q, o₃⟩
  · exact (ne (h.records.line g v t x₁ _ v' t x₂ _ (r₁ ▸ ln) (o g mem) (o' g mem) a₁ a₂ (by rw [r₁, r₂, e]) (by simp; omega))).elim
  · obtain ⟨x₃, v₃, H₃, a₃, r₃, l₃, o₃⟩ := h.down A sg (n := H.length) (by omega) (H'.length - (H.length + 1)) a₂ (o' g mem) (by simp; omega)
    cases h.records.line g v t x₁ _ v₃ t x₃ H₃ (r₁ ▸ ln) (o g mem) (o₃ g mem') a₁ a₃ (by rw [r₃, r₁, r₂, e]) (by simp; omega)
    exact (n o₃).elim
/-- A session whose disclosures are full has no full view at the commit round or after it. -/
theorem Inv.soon (c : w.Beyond C) (a : w.At k t x v H) (kn : w.Known t x) (o : w.Full C .view v (taggers t (H.length + 1)))
    (f : w.Full C .failed x.rid t.parties) : H.length + 1 < lockAt t := by
  obtain ⟨root, rt⟩ := h.root_of A a kn
  obtain ⟨g, hg, ln⟩ := c.good _ _ _ rt
  obtain ⟨sg, out⟩ := mem_sdiff.1 hg
  have st : g ∉ G.corrupt := fun b => out (c.sub b)
  have gv := o g (mem_sdiff.2 ⟨signers_taggers sg, out⟩)
  obtain ⟨x₁, e₁, H₁, a₁, -, r₁, l₁⟩ := h.stands A a st gv
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (f g (mem_sdiff.2 ⟨signers_sub sg, out⟩))
  obtain ⟨t₀, x₀, v₀, H₀, a₀, e₀, -, s₀, p₀, c₀, -, -, -, -, bd, -⟩ := h.records.fail _ g y st u
  obtain ⟨rfl, -⟩ := a.2.2.2.rid A a₀.2.2.2 e₀.symm
  have le := bd ln v t x₁ _ gv a₁ r₁
  obtain ⟨s₁, s₂, -⟩ := Core.Sent.stage a₀.admits' s₀
  have n₁ : ¬ lockAt t < H₀.length + 1 := fun c => by have := s₁.2 c; rw [p₀] at this; cases this
  have n₂ : H₀.length + 1 ≠ lockAt t := fun c => c₀ (s₂.2 c)
  simp only [List.length_cons] at le
  omega
/-- The run of the game stands at the hash before a view that becomes whole. -/
theorem Inv.edge (c : w.Beyond C) {e} (a : w.At k t x v (e :: H)) (ps : w.Passed k t x v (e :: H)) (kn : w.Known t x) (st : w.Sent t x (e :: H))
    (o : w.Full C .view v (taggers t ((e :: H).length + 1))) (n : ¬ w.B.Whole .view v (taggers t ((e :: H).length + 1))) :
    w.B.said.lookup (v, k) = none ∧ (w.B.failed.lookup (x.rid, k) = none → ∀ p, w.B.base.lookup (x.rid, k) = some p →
      ∃ root, w.B.roots.lookup x.rid = some (t, root) ∧ p.ready = false ∧ Twin w.z (firstReply root x.rid) (fun _ => False) p (w.A t x H).2 ∧
      ∀ v' t' x' H', v' ≠ v → w.At k t' x' v' H' → x'.rid = x.rid → H' ≠ [] → k ∈ taggers t' (H'.length + 1) →
        w.Full C .view v' (taggers t' (H'.length + 1)) → H' <:+ H ∧ x' = x) := by
  refine ⟨Option.eq_none_iff_forall_ne_some.2 fun y u => ?_, fun nf p hp => ?_⟩
  · rcases h.tags.true v k y a.2.1 u with ⟨t₀, x₀, H₀, a₀, op, -⟩ | ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
    · obtain ⟨rfl, rfl, rfl⟩ := At.same A a a₀
      exact n (op.resolve_left nofun)
    · exact Led.ne_tied A b₀.2.2.2.2.2.2 ld a.2.2.2
  obtain ⟨t₀, root, x₀, v₀, H₀, rt, -, a₀, e₀, -, rest⟩ := h.runs.base _ k p a.2.1 hp
  obtain ⟨op₀, s₀, mx, br⟩ := rest nf
  obtain ⟨rfl, -⟩ := a.2.2.2.rid A a₀.2.2.2 e₀.symm
  have short (ne : H₀ ≠ []) : H₀.length ≤ H.length := by
    have wh := op₀.resolve_left ne
    refine Nat.lt_succ_iff.1 (h.beside A c a kn o n a₀ e₀ (fun q => ?_) (c.full wh)).1
    subst q
    obtain ⟨-, -, rfl⟩ := At.same A a a₀
    exact n wh
  obtain ⟨u, au, bu⟩ := a.tail'
  obtain ⟨q₁, -, -, q₄⟩ := ps _ _ rfl
  by_cases d : H = []
  · subst d
    obtain rfl : H₀ = [] := by_contra fun ne => ne (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (short ne)))
    have same : w.A t x [] = w.A t x₀ [] := batch_nil a₀.admits' (a.1.trans a₀.1.symm) e₀.symm
    have nr : p.ready = false := by
      by_contra c
      rw [if_pos (by simpa using c)] at br
      obtain ⟨r', _, _, -, rd, -⟩ := br
      have := (ready_stage a₀.admits' s₀ rd).1
      unfold lockAt at this; split_ifs at this <;> simp at this
    rw [if_neg (by simp [nr])] at br
    refine ⟨root, rt, nr, same ▸ br.2, fun v' t' x' H' ne a' e' ne' _ wh => ?_⟩
    have := (h.beside A c a kn o n a' e' ne wh).1
    have := List.length_pos_iff.2 ne'
    simp only [List.length_cons, List.length_nil] at *; omega
  obtain ⟨sf, rfl⟩ := mx u t x H au rfl d q₁ ((q₄ u bu).1.resolve_left d)
  obtain rfl : H = H₀ := sf.eq_of_length_le (short fun e => d (List.eq_nil_of_suffix_nil (e ▸ sf)))
  have nr : p.ready = false := by
    by_contra c
    rw [if_pos (by simpa using c)] at br
    obtain ⟨r', _, _, -, rd, -⟩ := br
    exact (ready_stage a₀.admits' s₀ rd).2.1 e st
  rw [if_neg (by simp [nr])] at br
  exact ⟨root, rt, nr, br.2, fun v' t' x' H' ne a' e' ne' mk wh => mx v' t' x' H' a' e' ne' mk (h.beside A c a kn o n a' e' ne wh).2⟩
/-- A standing party that opened a phase began it. -/
theorem Inv.began_back {b ts msg} (s : (w.B.said.lookup (v₀, k)).isSome) (a : w.At k t x th H) (e : (w.A t x H).2.phases 0 = some b)
    (o : (.inl (.opening th ts msg), v₀) ∈ w.s.seen) : w.Began k v₀ t x th H b ts msg := by
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 s
  rcases h.tags.true v₀ k y a.2.1 u with ⟨t₀, x₀, H₀, a₀, -⟩ | ⟨v₁, t₀, x₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · exact (Led.ne_tied A o .first a₀.2.2.2).elim
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Led.unique A b₀.2.2.2.2.2.2 o ld .first
  obtain ⟨rfl, rfl, rfl⟩ := At.same A b₀.1 a
  cases b₀.2.2.2.2.1.symm.trans e
  exact b₀
omit A in
theorem Inv.said_of (hk : k ∉ G.corrupt) (b : w.Begun v₀ k) : (w.B.said.lookup (v₀, k)).isSome := by
  obtain ⟨n, u⟩ := Option.isSome_iff_exists.1 b
  obtain ⟨t, x, th, H, a, ts, msg, root, bg, -, all, -⟩ := h.phases.begun v₀ k n hk u
  exact (all k (mem_sdiff.2 ⟨bg.2.2.1, hk⟩)).2
/-- No hash carries both labels. -/
theorem Inv.label {l l'} (a : w.s.Gave l v k) (a' : w.s.Gave l' v k') : l = l' := by
  obtain ⟨S, e⟩ := Option.isSome_iff_exists.1 a
  obtain ⟨S', e'⟩ := Option.isSome_iff_exists.1 a'
  have s := h.records.shape _ _ _ _ e
  have s' := h.records.shape _ _ _ _ e'
  cases l <;> cases l'
  · rfl
  · obtain ⟨_, _, _, p, -⟩ := s; obtain ⟨_, _, q, -⟩ := s'; exact (p.ne_rid A q).elim
  · obtain ⟨_, _, _, p, -⟩ := s'; obtain ⟨_, _, q, -⟩ := s; exact (p.ne_rid A q).elim
  · rfl
/-- The set of a view record is that of the round. -/
theorem Inv.among_view (a : w.At k t x v H) {f} (e : w.B.formed.lookup (.view, v, k) = some f) : OnBytes.among f .view = taggers t (H.length + 1) := by
  obtain ⟨t₀, x₀, r, H₀, a₀, -, -, sn, -, -, ft, -, -, fp, sh, -⟩ := h.records.view v k f a.2.1 e
  obtain ⟨rfl, rfl, rfl⟩ := At.same A a₀ a
  rw [OnBytes.among, ft, depth_of a₀.admits' sn sh fp]
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
