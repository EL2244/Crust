import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallDefs
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreTip
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreInner
/-! # A fall: the views that open -/
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown gone shows lookup_of_mem)
variable [Bad] {G : Setup} {W : Gear G} {w : Both W} {m : ℕ} {C : Finset (Party G)}
variable {g k : Party G} {o o' : Origin G} {v v' : Dig} {H H' : Path G}
namespace Both
/-- Each tag that k expects from a party of S outside C has left. -/
def Past (w : Both W) (C : Finset (Party G)) (l : Label) (v : Dig) (S : Finset (Party G)) (k : Party G) (κ : Ring G) : Prop :=
  ∀ i ∈ S.erase k \ C, w.B.Met l v i k (κ i)
/-- The set C holds the fallen parties, each session has a good party outside C, and each set of parties that may start a run has a member outside C. -/
structure Beyond (w : Both W) (C : Finset (Party G)) : Prop where
  sub : G.corrupt ⊆ C
  good : ∀ rid t root, w.B.roots.lookup rid = some (t, root) → ∃ g ∈ guards t \ C, w.Line g rid
  old : ∀ t : Task G, t.Ok → ∃ i, i ∈ t.parties \ C
  storer : ∀ t : Task G, t.Ok → ¬ isBatch t → ∃ i, i ∈ storers t \ C
theorem Beyond.out (c : w.Beyond C) (n : k ∉ C) : k ∉ G.corrupt := fun b => n (c.sub b)
theorem Beyond.past (c : w.Beyond C) {l S κ} (u : w.B.Out l v S k κ) : w.Past C l v S k κ :=
  fun i mi => u i (mem_sdiff.2 ⟨(mem_sdiff.1 mi).1, c.out (mem_sdiff.1 mi).2⟩)
theorem Past.gave {l S κ} (u : w.Past C l v S k κ) (gk : w.B.Gave l v k) (hg : g ∈ S \ C) : w.B.Gave l v g := by
  by_cases c : g = k
  · exact c ▸ gk
  · obtain ⟨x, e, -⟩ := u g (mem_sdiff.2 ⟨mem_erase.2 ⟨c, (mem_sdiff.1 hg).1⟩, (mem_sdiff.1 hg).2⟩)
    rw [Books.Gave, e]; rfl
variable (h : w.Inv m) (A : w.s.seen.Apart)
include h A
theorem Inv.root_by {i} (a : w.At k o v H) (d : (w.B.dealt.lookup (o.x.rid, i)).isSome) : ∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) := by
  obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 ((h.runs.dealt _).1 d)
  obtain ⟨t₀, root, r, -⟩ := h.runs.based _ _ _ e
  obtain ⟨⟨n, u⟩, -⟩ := h.runs.roots _ _ _ r
  obtain ⟨n', -, -, u', -⟩ := a.named
  cases (Hashed.rid.inj (A.eq u u')).1
  exact ⟨root, r⟩
/-- A standing party that sealed on a hash stands there, and has passed the reply before. -/
theorem Inv.stands (a : w.At k o v H) (hg : g ∉ G.corrupt) (u : w.B.Gave .view v g) : ∃ o' e H', w.At g o' v (e :: H') ∧ w.Passed g o' (e :: H') ∧
    w.Known o' ∧ w.Sent o' (e :: H') ∧ o'.t = o.t ∧ o'.x.rid = o.x.rid ∧ H'.length + 1 = H.length := by
  obtain ⟨f, u⟩ := Option.isSome_iff_exists.1 u
  obtain ⟨o₀, r, H₀, a₀, ps, kn, st, -⟩ := h.records.view v g f hg u
  obtain ⟨e₁, e₂, -, -, e₅, -⟩ := a₀.across A a
  exact ⟨o₀, _, H₀, a₀, ps, kn, st, e₁, e₂, by simpa using e₅⟩
/-- Below a hash on which a party sent lie its open hashes. -/
theorem Inv.descent {n} (pos : 0 < n) : ∀ (d : ℕ) {v H}, w.At k o v H → w.B.Gave .view v k → H.length = n + 1 + d →
    ∃ v' H', w.At k o v' H' ∧ H'.length = n ∧ w.Open k o v' H' ∧ H' <:+ H.tail := by
  intro d
  induction d with
  | zero =>
    intro v H a u len
    obtain ⟨o₁, e, H₁, a₁, ps, -, -, -, -, l₁⟩ := h.stands A a a.2.1 u
    obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a a₁
    exact ⟨_, H₁, a.tail.1, by simpa using len, (ps _ _ rfl).2.2.2.1, List.suffix_refl _⟩
  | succ d ih =>
    intro v H a u len
    obtain ⟨o₁, e, H₁, a₁, ps, -, -, -, -, l₁⟩ := h.stands A a a.2.1 u
    obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a a₁
    rw [List.length_cons] at len
    have op := (ps _ _ rfl).2.2.2.1.resolve_left fun c => by rw [c] at len; simp at len; omega
    obtain ⟨v₂, H₂, p₁, p₂, p₃, p₄⟩ := ih a.tail.1 op.1 (by omega)
    exact ⟨v₂, H₂, p₁, p₂, p₃, p₄.trans (List.tail_suffix _)⟩
/-- A good party gives on one hash at each depth. -/
theorem Inv.level {k'} (hg : g ∉ G.corrupt) (ln : w.Line g o.x.rid) (a : w.At k o v H) (a' : w.At k' o' v' H') (e : o'.x.rid = o.x.rid)
    (l : H'.length = H.length) (u : w.B.Gave .view v g) (u' : w.B.Gave .view v' g) : v' = v := by
  obtain ⟨o₁, e₁, H₁, a₁, -, -, -, -, r₁, l₁⟩ := h.stands A a hg u
  obtain ⟨o₂, e₂, H₂, a₂, -, -, -, -, r₂, l₂⟩ := h.stands A a' hg u'
  exact h.records.line g v o₁ _ v' o₂ _ (r₁ ▸ ln) u u' a₁ a₂ (by rw [r₁, r₂, e]) (by simp; omega)
/-- Beside a view of k that opens, each other view of k on which the good party sent lies below it on the same line. -/
theorem Inv.beside (hg : g ∈ guards o.t \ G.corrupt) (ln : w.Line g o.x.rid) (a : w.At k o v H) (gk : w.B.Gave .view v k) (gv : w.B.Gave .view v g)
    (d : isBatch o.t ∨ H.length + 1 < writeK o.t) (n : ¬ w.B.Out .view v (tagging o.t (H.length + 1)) k o.ring)
    (a' : w.At k o' v' H') (e : o'.x.rid = o.x.rid) (ne : v' ≠ v) (pos : H' ≠ []) (gk' : w.B.Gave .view v' k)
    (gv' : H'.length ≤ H.length → w.B.Gave .view v' g) : H' <:+ H.tail ∧ o' = o ∧ w.Open k o v' H' := by
  obtain ⟨sg, st⟩ := mem_sdiff.1 hg
  have et : o'.t = o.t := (a'.rid A a e).1
  have p' := List.length_pos_iff.2 pos
  rcases lt_trichotomy H'.length H.length with q | q | q
  · obtain ⟨v₃, H₃, a₃, l₃, o₃, sf⟩ := h.descent A (n := H'.length) p' (H.length - (H'.length + 1)) a gk (by omega)
    have g₃ := o₃.gave (g := g) (fun c => by rw [c] at l₃; simp at l₃; omega) (mem_sdiff.2 ⟨guard_tags (d.imp_right fun _ => by omega) sg, st⟩)
    cases h.level A st ln a₃ a' e l₃.symm g₃ (gv' q.le)
    obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a' a₃
    exact ⟨sf, rfl, o₃⟩
  · exact (ne (h.level A st ln a a' e q gv (gv' q.le))).elim
  · have p : 0 < H.length := by
      obtain ⟨_, _, _, -, -, -, -, -, -, l⟩ := h.stands A a a.2.1 gk
      omega
    obtain ⟨v₃, H₃, a₃, l₃, o₃, -⟩ := h.descent A (n := H.length) p (H'.length - (H.length + 1)) a' gk' (by omega)
    have ne₃ : H₃ ≠ [] := fun c => by rw [c] at l₃; simp at l₃; omega
    have g₃ := o₃.gave (g := g) ne₃ (mem_sdiff.2 ⟨by rw [et, l₃]; exact guard_tags d sg, st⟩)
    cases h.level A st ln a a₃ e l₃ gv g₃
    obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a a₃
    exact (n (o₃.resolve_left ne₃).2).elim
/-- The session of a view that opens has a root. -/
theorem Inv.rooted_at (c : w.Beyond C) {e} (a : w.At k o v (e :: H)) (ps : w.Passed k o (e :: H)) (kn : w.Known o) (gk : w.B.Gave .view v k)
    (u : w.Past C .view v (tagging o.t (H.length + 2)) k o.ring) :
    (H ≠ [] ∨ isBatch o.t → (w.B.dealt.lookup (o.x.rid, k)).isSome) ∧ ∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) := by
  have dl (c : H ≠ [] ∨ isBatch o.t) : (w.B.dealt.lookup (o.x.rid, k)).isSome :=
    c.elim (fun c => h.fed A a.tail.1 c (ps _ _ rfl).2.2.2.1) fun c => a.1 ▸ kn.1 (everyone_batch c ▸ a.mem)
  refine ⟨dl, ?_⟩
  by_cases q : H ≠ [] ∨ isBatch o.t
  · exact h.root_by A a (dl q)
  obtain ⟨q, kb⟩ := not_or.1 q
  obtain ⟨i, mi⟩ := c.old _ a.2.2.1
  have z : H.length = 0 := by rw [not_not.1 q]; rfl
  have gi := u.gave gk (g := i) (mem_sdiff.2 ⟨by rw [tagging_early kb (by omega)]; exact mem_union_left _ (mem_sdiff.1 mi).1, (mem_sdiff.1 mi).2⟩)
  obtain ⟨o₀, _, _, a₀, -, k₀, -, t₀, e₀, -⟩ := h.stands A a (c.out (mem_sdiff.1 mi).2) gi
  exact h.root_by A a (e₀ ▸ a₀.1 ▸ k₀.1 (a₀.1.symm ▸ t₀ ▸ (mem_sdiff.1 mi).1))
/-- A batch whose good signer has disclosed has no view on which it sent at the commit round or after it. -/
theorem Inv.soon (b : isBatch o.t) (st : g ∉ G.corrupt) (ln : w.Line g o.x.rid) (a : w.At k o v H) (gv : w.B.Gave .view v g)
    (f : w.B.Gave .failed o.x.rid g) : H.length + 1 < OnBytes.Core.lockAt o.t := by
  obtain ⟨o₁, e₁, H₁, a₁, -, -, -, -, r₁, l₁⟩ := h.stands A a st gv
  obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 f
  obtain ⟨o₂, v₂, H₂, a₂, b₂, r₂, -, s₂, p₂, c₂, -, -, -, bd, -⟩ := h.records.fail _ g y st u
  have t₂ : o₂.t = o.t := (a₂.rid A a r₂).1
  have le := bd ln v o₁ _ gv a₁ r₁
  rw [on_batch b₂] at p₂ c₂
  obtain ⟨s₁, s₃, -⟩ := OnBytes.Core.Sent.stage (a₂.admits b₂) (s₂.batch b₂)
  rw [show (flat H₂).length = H₂.length from List.length_map _] at s₁ s₃
  have n₁ : ¬ OnBytes.Core.lockAt o₂.t < H₂.length + 1 := fun c => by have := s₁.2 c; rw [p₂] at this; cases this
  have n₂ : H₂.length + 1 ≠ OnBytes.Core.lockAt o₂.t := fun c => c₂ (s₃.2 c)
  rw [List.length_cons] at le
  rw [← t₂]; omega
/-- From round 4 on, standing parties on one hash hold one name for their key. -/
theorem Inv.concur {k' e} (a : w.At k o v (e :: H)) (ps : w.Passed k o (e :: H)) (ne : H ≠ []) (st : k' ∉ G.corrupt) (d : k' ≠ k)
    (mem : k' ∈ tagging o.t (H.length + 1)) (gv : w.B.Gave .view v k') : w.B.Met .view v k' k (o.ring k') := by
  obtain ⟨f₁, e₁, r₁⟩ := ((ps _ _ rfl).2.2.2.1.resolve_left ne).2 k' (mem_sdiff.2 ⟨mem_erase.2 ⟨d, mem⟩, st⟩)
  obtain ⟨f₂, e₂⟩ := Option.isSome_iff_exists.1 gv
  obtain ⟨o₁, _, H₁, a₁, -, -, -, -, -, fl₁, -⟩ := h.records.view _ k' f₁ st e₁
  obtain ⟨o₂, _, H₂, a₂, -, -, -, -, -, fl₂, -⟩ := h.records.view _ k' f₂ st e₂
  have a₃ := a₂.tail.1
  rw [(a₂.across A a).2.2.2.2.2] at a₃
  obtain ⟨rfl, -⟩ := At.same A h.static.seen a₁ a₃
  exact ⟨f₂, e₂, by rw [fl₂.2.2, ← r₁, fl₁.2.2]⟩
/-- The runs of the game stand at the hash before a view that opens. -/
theorem Inv.edge (c : w.Beyond C) {e} (a : w.At k o v (e :: H)) (ps : w.Passed k o (e :: H)) (kn : w.Known o) (st : w.Sent o (e :: H)) (gk : w.B.Gave .view v k)
    (u : w.Past C .view v (tagging o.t (H.length + 2)) k o.ring) (n : ¬ w.B.Out .view v (tagging o.t (H.length + 2)) k o.ring)
    (nf : w.B.failed.lookup (o.x.rid, k) = none) (nw : w.wrote o (e :: H) = none) : o.x.rid ∉ w.B.stored ∧ ∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) ∧
      (∀ v' o' H', v' ≠ v → w.At k o' v' H' → o'.x.rid = o.x.rid → H' ≠ [] → w.B.Gave .view v' k → w.Past C .view v' (tagging o'.t (H'.length + 1)) k o'.ring →
        H' <:+ H ∧ o' = o) ∧
      ∀ p, w.B.base.lookup (o.x.rid, k) = some p → p.ready = false ∧
        if ¬ isBatch o.t ∧ H = [] then Dealt w.g w.K o w.z root p else Mirror w.z (firstOf root o.x.rid) (fun _ => False) p (w.A o H).2 := by
  obtain ⟨-, root, rt⟩ := h.rooted_at A c a ps kn gk u
  obtain ⟨g, hg, ln⟩ := c.good _ _ _ rt
  obtain ⟨sg, out⟩ := mem_sdiff.1 hg
  have dp := a.unwritten st nw
  have gv := u.gave gk (g := g) (mem_sdiff.2 ⟨guard_tags dp sg, out⟩)
  have side {v' o' H'} (ne : v' ≠ v) (a' : w.At k o' v' H') (e' : o'.x.rid = o.x.rid) (pos : H' ≠ []) (gk' : w.B.Gave .view v' k)
      (u' : w.Past C .view v' (tagging o'.t (H'.length + 1)) k o'.ring ∨ ∀ i ∈ guards o.t \ C, w.B.Gave .view v' i) : H' <:+ H ∧ o' = o ∧ w.Open k o v' H' :=
    h.beside A (mem_sdiff.2 ⟨sg, c.out out⟩) ln a gk gv dp n a' e' ne pos gk' fun le => u'.elim (fun u' => u'.gave gk' (mem_sdiff.2
      ⟨by rw [(a'.rid A a e').1]; exact guard_tags (dp.imp_right fun _ => by omega) sg, out⟩)) fun u' => u' g hg
  have other {o₀ v₀ H₀} (a₀ : w.At k o₀ v₀ H₀) (op : w.Open k o₀ v₀ H₀) : v₀ ≠ v := fun q => by
    subst q
    obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a a₀
    exact n (op.resolve_left nofun).2
  have ns : o.x.rid ∉ w.B.stored := fun q => by
    obtain ⟨t, root', rt', kb, each'⟩ := h.stores.began _ q
    cases rt.symm.trans rt'
    obtain ⟨i, mi⟩ := c.storer _ a.2.2.1 kb
    obtain ⟨o₀, v₀, H₀, a₀, e₀, op, s₀, l₀⟩ := each' i (mem_sdiff.2 ⟨(mem_sdiff.1 mi).1, c.out (mem_sdiff.1 mi).2⟩)
    have t₀ : o₀.t = o.t := (a₀.rid A a e₀).1
    have dp := dp.resolve_left kb
    rw [List.length_cons] at dp
    have ne₀ : H₀ ≠ [] := fun c => by rw [c] at l₀; simp at l₀; omega
    have ev : guards o.t = everyone o.t := if_neg kb
    have wide {d} : tagging o.t d ⊆ everyone o.t := by
      cases et : o.t with
      | batch => simp [et, isBatch] at kb
      | keygen ρ => rw [tagging_keygen, everyone_keygen]
      | reshare => unfold tagging; dsimp only; split_ifs; exacts [subset_union_right, Subset.rfl]
    have all {i} (mi : i ∈ everyone o.t) (si : i ∉ G.corrupt) : w.B.Gave .view v₀ i :=
      op.gave ne₀ (mem_sdiff.2 ⟨by rw [t₀]; exact guard_tags (.inr (by omega)) (ev ▸ mi), si⟩)
    have gk₀ := all a.2.2.2.1 a.2.1
    obtain ⟨o₁, e₁, H₁, a₁, -, -, -, -, r₁, l₁⟩ := h.stands A a₀ a.2.1 gk₀
    by_cases q : v₀ = v
    · subst q
      obtain ⟨rfl, e'⟩ := At.same A h.static.seen a a₁
      cases e'
      have six : 6 ≤ writeK o.t := by unfold writeK; split <;> omega
      refine n fun i mi => ?_
      obtain ⟨mi, si⟩ := mem_sdiff.1 mi
      obtain ⟨d, mi⟩ := mem_erase.1 mi
      exact h.concur A a ps (fun c => by rw [c] at l₁; simp at l₁; omega) si d (guard_tags (.inr (by omega)) (ev ▸ wide mi)) (all (wide mi) si)
    have := (side q a₁ (r₁.trans e₀) nofun gk₀ (.inr fun i mi => all (ev ▸ (mem_sdiff.1 mi).1) (c.out (mem_sdiff.1 mi).2))).1.length_le
    rw [List.length_cons] at this; omega
  refine ⟨ns, root, rt, fun v' o' H' ne a' e' pos gk' u' => ?_, fun p hp => ?_⟩
  · exact (side ne a' e' pos gk' (.inl u')).imp_right (·.1)
  obtain ⟨o₀, root₀, v₀, H₀, rt₀, -, a₀, e₀, -, -, rest⟩ := h.runs.base _ k p a.2.1 hp
  obtain ⟨op₀, s₀, n₀, mx, br⟩ := rest nf
  obtain ⟨t₀, same⟩ := a₀.rid A a e₀
  obtain rfl : root₀ = root := (Prod.mk.inj (Option.some.inj (rt₀.symm.trans rt))).2
  have short (ne : H₀ ≠ []) : H₀ <:+ H := (side (other a₀ op₀) a₀ e₀ ne (op₀.resolve_left ne).1 (.inl (c.past (op₀.resolve_left ne).2))).1
  have unready (b : isBatch o₀.t) (c : H₀ = [] ∨ ∃ e, w.Sent o₀ (e :: H₀)) : p.ready = false := by
    by_contra n
    rw [if_neg (not_not.2 b), if_pos (by simpa using n)] at br
    obtain ⟨r', _, th, -, rd, -⟩ := br
    rw [on_batch b] at rd
    obtain ⟨x₁, x₂, -⟩ := OnBytes.Core.ready_stage (a₀.admits b) (s₀.batch b) rd
    rcases c with rfl | ⟨e, c⟩
    · unfold OnBytes.Core.lockAt at x₁; split_ifs at x₁ <;> simp [flat] at x₁
    · exact x₂ (e.1, e.2.1) (c.batch b)
  by_cases q : H = []
  · subst q
    obtain rfl : H₀ = [] := by_contra fun ne => ne (List.eq_nil_of_suffix_nil (short ne))
    have ei : o.x.i = o₀.x.i := a.1.trans a₀.1.symm
    by_cases b : isBatch o₀.t
    · have nr := unready b (.inl rfl)
      rw [if_neg (not_not.2 b), if_neg (by simp [nr])] at br
      refine ⟨nr, ?_⟩
      rw [if_neg fun u => u.1 (t₀ ▸ b)]
      obtain ⟨-, -, sh, rg⟩ := same rfl
      rw [show w.A o [] = w.A o₀ [] from run_nil b t₀.symm ei e₀.symm ⟨(rg b).1.symm, sh.symm⟩]; exact br.2
    · rw [if_pos b, if_pos rfl] at br
      refine ⟨br.1, ?_⟩
      rw [if_pos ⟨t₀ ▸ b, rfl⟩]
      have := br.2
      unfold Dealt at this ⊢
      rwa [key_nil ei t₀.symm, ei, ← e₀]
  have dp' := dp
  rw [List.length_cons] at dp'
  obtain ⟨sf, rfl⟩ := mx _ o H a.tail.1 rfl q (ps _ _ rfl).2.2.2.1 (a.tail.1.no_write (dp'.imp_right fun _ => by omega))
  obtain rfl : H = H₀ := sf.eq_of_length_le (short fun e => q (List.eq_nil_of_suffix_nil (e ▸ sf))).length_le
  rw [if_neg fun u => q u.2]
  by_cases b : isBatch o.t
  · have nr := unready b (.inr ⟨e, st⟩)
    rw [if_neg (not_not.2 b), if_neg (by simp [nr])] at br
    exact ⟨nr, br.2⟩
  · rw [if_pos b, if_neg q, if_neg fun u => ns u.1] at br
    exact br
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
