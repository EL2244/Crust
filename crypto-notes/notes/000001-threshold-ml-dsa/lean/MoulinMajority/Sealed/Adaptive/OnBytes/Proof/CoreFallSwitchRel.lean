import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallSwitchTip
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreSignA
/-! # A fall: the relation from the facts on the game -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
set_option linter.unusedSectionVars false
variable [Bad] {G : Setup} {V α β : Type} {D : Form G V} {w : Both D} {m : ℕ} {j : Party G}
variable {fd : List ((Dig × Party G) × (Party G → PairStreams × PairStreams))} {W : World G} {u : Shelf G} {E R : Dig → Party G → Prop}
variable {k : Party G} {t : Task G} {x : Sown G} {v v₀ th rid : Dig} {H : Hist G}
namespace Both
/-- The class after the fall of j, and its set. -/
abbrev next (w : Both D) (j : Party G) : Bad := at' (w.s.vault.fallen ++ [j])
abbrev past (w : Both D) (j : Party G) : Finset (Party G) := @Setup.corrupt (w.next j) G
/-- What the fall and the ends of runs leave in the game, and which records are ripe. -/
structure Across (w : Both D) (j : Party G) (fd : List ((Dig × Party G) × (Party G → PairStreams × PairStreams))) (W : World G) (u : Shelf G)
    (E R : Dig → Party G → Prop) : Prop where
  (ahead : w.Beyond (w.past j)) (mem : ∀ i, i ∈ w.past j ↔ i ∈ G.corrupt ∨ i = j)
  (sown : u.sown = w.u.sown) (listed : u.listed = w.u.listed) (stock : Stocked w.g (w.s.vault.fallen ++ [j]) u)
  view : ∀ v k, E v k ↔ ∃ f, w.B.formed.lookup (.view, v, k) = some f ∧ k ∉ w.past j ∧ ¬ w.B.Whole .view v (among f .view) ∧
    w.Full (w.past j) .view v (among f .view)
  fail : ∀ v k, R v k ↔ ∃ f, w.B.formed.lookup (.failed, v, k) = some f ∧ k ∉ w.past j ∧ ¬ w.B.Whole .failed v f.1.t.parties ∧
    w.Full (w.past j) .failed v f.1.t.parties
  old : ∀ rid k, ¬ R rid k → fd.lookup (rid, k) = w.B.failed.lookup (rid, k)
  new : ∀ rid k f, R rid k → w.B.formed.lookup (.failed, rid, k) = some f → ∃ κ, fd.lookup (rid, k) = some κ ∧ ∀ i ∈ f.1.t.parties, κ i = streams w.g w.K k rid i
  good : @Sessions.Good G (w.next j) (w.fell j fd W u).z
  (stored : (w.fell j fd W u).z.2.stored = w.z.2.stored) (late : (w.fell j fd W u).z.2.tags = w.z.2.tags) (tags : w.z.1.tags ⊆ W.tags)
  (tables : W.tables = w.z.1.tables) (len : W.runs.length = w.z.1.runs.length) (len' : (w.fell j fd W u).z.2.runs.length = w.z.2.runs.length)
  (led : leads W ≤ leads w.z.1) (spent : spent (w.fell j fd W u).z.2 ≤ spent w.z.2)
  twin : ∀ rid k p r₁ sp mem, k ∉ w.past j → w.B.base.lookup (rid, k) = some p → fd.lookup (rid, k) = none → Owned k mem →
    Twin w.z r₁ sp p mem → @Twin (w.next j) G (w.fell j fd W u).z r₁ sp p mem
  run : ∀ (n : ℕ) a, w.z.2.runs[n]? = some a → a.party ∉ w.past j → (w.fell j fd W u).z.2.runs[n]? = some a
  fresh : ∀ rid t root k c, w.B.roots.lookup rid = some (t, root) → root k = .inl c → k ∉ w.past j → w.B.dealt.lookup (rid, k) = none →
    w.z.1.runs[c]? = some (freshRun k t) → W.runs[c]? = some (freshRun k t)
variable (c : w.Across j fd W u E R)
include c
theorem Across.out (n : k ∉ w.past j) : k ∉ G.corrupt := fun b => n (c.ahead.sub b)
theorem Across.diff {S : Finset (Party G)} (n : k ∈ S \ w.past j) : k ∈ S \ G.corrupt := mem_sdiff.2 ⟨(mem_sdiff.1 n).1, c.out (mem_sdiff.1 n).2⟩
theorem Across.up (a : w.At k t x v H) (n : k ∉ w.past j) : @At (w.next j) G V D (w.fell j fd W u) k t x v H := ⟨a.1, n, a.2.2⟩
theorem Across.down (a : @At (w.next j) G V D (w.fell j fd W u) k t x v H) : w.At k t x v H := ⟨a.1, c.out a.2.1, a.2.2⟩
theorem Across.open (o : w.Open t v H) : @Open (w.next j) G V D (w.fell j fd W u) t v H := o.imp_right c.ahead.full
theorem Across.passed (p : w.Passed k t x v H) : @Passed (w.next j) G V D (w.fell j fd W u) k t x v H := fun e H' q =>
  let ⟨p₁, p₂, p₃, p₄⟩ := p e H' q
  ⟨p₁, p₂, p₃, fun v' b => ⟨c.open (p₄ v' b).1, fun y my => ⟨((p₄ v' b).2 y my).1, fun i mi n => ((p₄ v' b).2 y my).2 i mi (c.out n)⟩⟩⟩
theorem Across.known (kn : w.Known t x) : (w.fell j fd W u).Known t x := ⟨kn.1, fun r => by show (u.sown.lookup x).isSome; rw [c.sown]; exact kn.2 r⟩
theorem Across.held {l S y} (q : w.Held l v k S y) : @Held (w.next j) G V D (w.fell j fd W u) l v k S y :=
  ⟨q.1, q.2.imp_right fun e => ⟨e.1, fun i mi => e.2 i (c.diff mi)⟩⟩
theorem Across.began {a ts msg} (b : w.Began k v₀ t x th H a ts msg) (n : k ∉ w.past j) : @Began (w.next j) G V D (w.fell j fd W u) k v₀ t x th H a ts msg :=
  ⟨c.up b.1 n, c.passed b.2.1, b.2.2.1, c.known b.2.2.2.1, b.2.2.2.2⟩
omit c in
theorem ages_fell (i rid) : ages (w.fell j fd W u).S.log i rid = ages w.S.log i rid := rfl
omit c in
theorem did_fell {i r} (d : w.Did i r) : (w.fell j fd W u).Did i r := let ⟨run, o, n, e⟩ := d; ⟨run, o, n, .tail _ e⟩
theorem Across.none (n : fd.lookup (rid, k) = none) : w.B.failed.lookup (rid, k) = none := by
  by_cases r : R rid k
  · obtain ⟨f, e, -⟩ := (c.fail ..).1 r
    obtain ⟨κ, q, -⟩ := c.new _ _ _ r e
    cases q.symm.trans n
  · exact (c.old _ _ r).symm.trans n
theorem Across.tag {r₁ mem y} (q : tagAt w.z r₁ mem k y) : tagAt (w.fell j fd W u).z r₁ mem k y := by
  unfold tagAt at q ⊢; split at q
  exacts [c.late ▸ q, c.tags q, q]
variable (h : w.Inv m) (A : Apart w.s.seen)
include h A
theorem Across.back {a ts msg} (s : (w.B.said.lookup (v₀, k)).isSome) (b : @Began (w.next j) G V D (w.fell j fd W u) k v₀ t x th H a ts msg) :
    w.Began k v₀ t x th H a ts msg := h.began_back A s (c.down b.1) b.2.2.2.2.1 b.2.2.2.2.2.2
omit A in
theorem Across.static : @Static (w.next j) G V D (w.fell j fd W u) m := by
  have st := h.static
  exact @Static.mk (w.next j) G V D (w.fell j fd W u) m (congrArg (fun L : Log (layered D) => L.add _) st.log)
    (fun i => (List.mem_cons.trans ((or_congr ⟨fun e => by cases e; rfl, fun e => e ▸ rfl⟩ (st.bad i)).trans or_comm)).trans (c.mem i).symm)
    (fun i run y ⟨x', o, n, e, e'⟩ => (List.mem_cons.1 e).elim nofun fun e => st.mute i run y ⟨x', o, n, e, e'⟩)
    st.pub st.kept (c.stored ▸ st.keep) c.good
    ⟨c.len ▸ st.room.1, (Nat.add_le_add_right c.led _).trans st.room.2.1, (Nat.add_le_add_right c.spent _).trans st.room.2.2⟩
    rfl rfl (fun _ => corrupt_at.symm) c.stock
    (fun y my => (c.mem _).2 ((List.mem_append.1 my).imp (st.draws y) fun e => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 e; rfl))
    (fun i => ⟨(st.armed i).1, fun r mr => did_fell ((st.armed i).2 r mr)⟩) st.seen (fun y my => st.sown y (c.sown ▸ my))
    fun τ mτ S key n ts msg past a b => (st.signed τ (c.late ▸ mτ) S key n ts msg past a b).imp_right did_fell
omit A in
theorem Across.tagged : @Tags (w.next j) G V D (w.fell j fd W u) := by
  have tg := h.tags
  exact @Tags.mk (w.next j) G V D (w.fell j fd W u)
    (fun i k v e n q => (tg.mine i k v e (c.out n) q).imp_right fun ⟨t, x, H, p₁, p₂⟩ => ⟨t, x, H, c.up p₁ n, p₂⟩) tg.theirs tg.said
    (fun v i y n q => (tg.true v i y (c.out n) q).imp (fun ⟨t, x, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨t, x, H, c.up p₁ n, c.open p₂, p₃, p₄, fun f e =>
        let ⟨root, r, q⟩ := p₅ (c.none f) e; ⟨root, r, c.tag q⟩⟩)
      fun ⟨v₀, t, x, th, H, a, ts, msg, X, p₁, p₂⟩ => ⟨v₀, t, x, th, H, a, ts, msg, X, c.began p₁ n, p₂⟩)
    (fun i k v e q t x H a => tg.echo i k v e q t x H (c.down a)) fun i t x v H a => tg.given i t x v H (c.down a)
theorem Across.phases : @Phases (w.next j) G V D (w.fell j fd W u) := by
  have ph := h.phases
  refine @Phases.mk (w.next j) G V D (w.fell j fd W u) (fun i v₀ t x th H a ts msg b s => ?_) (fun v₀ i n ni e => ?_) ph.apart
    (fun y p n e l => ⟨c.len' ▸ (ph.loads y p n e l).1, (ph.loads y p n e l).2⟩) fun y n e => c.len' ▸ ph.below y n e
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened i v₀ t x th H a ts msg (c.back h A s b) s
    exact ⟨fun S key k e => did_fell (p₁ S key k e), p₂, p₃, p₄, p₅, p₆, p₇, fun l => ⟨(p₈ l).1, fun v₀' t' x' th' H' a' ts' m' b' s' =>
      (p₈ l).2 v₀' t' x' th' H' a' ts' m' (c.back h A s' b') s'⟩⟩
  · obtain ⟨t, x, th, H, a, ts, msg, root, p₁, p₂, p₃, ⟨a', p₄, p₅⟩, p₆⟩ := ph.begun v₀ i n (c.out ni) e
    refine ⟨t, x, th, H, a, ts, msg, root, c.began p₁ ni, p₂, fun k mk => p₃ k (c.diff mk), ⟨a', c.run n a' p₄ ?_, p₅⟩, fun X s => ?_⟩
    · rw [p₅.seat, (phase_form p₁.loaded.1 _).1]; exact ni
    · obtain ⟨v, y, q₁, q₂, q₃, q₄, q₅⟩ := p₆ X s
      exact ⟨v, y, q₁, q₂, q₃, c.late ▸ q₄, fun e s => ⟨(q₅ e s).1, (q₅ e s).2.1, fun n k mk => (q₅ e s).2.2 n k (c.diff mk)⟩⟩
theorem Across.left {v a i y} : (v, a, i, y) ∈ w.outs j ++ w.B.left ↔ (v, a, i) ∈ w.s.fresh ∧
    ∃ l, w.s.Gave l v i ∧ (w.s.Gave l v a ∨ a ∈ w.past j ∨ i ∈ w.past j) ∧ y = mark w.g w.K l a i v := by
  have gave {z} (mz : z ∈ w.B.formed) (e : z.1.2 = (v, i)) : w.s.Gave z.1.1 v i := by
    rw [h.seals.gave, Books.Gave, ← e, lookup_of_mem h.seals.once mz]; rfl
  rw [List.mem_append, h.seals.left]
  constructor
  · rintro (q | ⟨q, l, q₁, q₂, q₃⟩)
    · obtain ⟨_, q, q'⟩ := List.mem_flatten.1 q
      obtain ⟨z, mz, rfl⟩ := List.mem_map.1 q
      obtain ⟨mz, end'⟩ := List.mem_filter.1 mz
      rcases e : w.B.formed.find? (·.1.2 = (z.1, z.2.2)) with _ | f <;> rw [e] at q'
      · cases q'
      cases List.mem_singleton.1 q'
      exact ⟨h.seals.fresh ▸ mz, f.1.1, gave (List.mem_of_find?_eq_some e) (by simpa using List.find?_some e),
        .inr ((of_decide_eq_true end').imp (fun e => (c.mem _).2 (.inr e)) fun e => (c.mem _).2 (.inr e)), rfl⟩
    · exact ⟨q, l, q₁, q₂.imp_right (Or.imp (c.ahead.sub ·) (c.ahead.sub ·)), q₃⟩
  · rintro ⟨q, l, q₁, q₂, rfl⟩
    by_cases o : w.s.Gave l v a ∨ a ∈ G.corrupt ∨ i ∈ G.corrupt
    · exact .inr ⟨q, l, q₁, o, rfl⟩
    have end' : a = j ∨ i = j := by
      rcases q₂ with q₂ | q₂ | q₂
      exacts [(o (.inl q₂)).elim, .inl (((c.mem _).1 q₂).resolve_left fun e => o (.inr (.inl e))), .inr (((c.mem _).1 q₂).resolve_left fun e => o (.inr (.inr e)))]
    obtain ⟨f₀, e₀⟩ := Option.isSome_iff_exists.1 ((h.seals.gave ..).1 q₁)
    rcases e : w.B.formed.find? (·.1.2 = (v, i)) with _ | f
    · exact absurd (List.find?_eq_none.1 e _ (lookup_mem e₀)) (by simp)
    refine .inl (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨(v, a, i), List.mem_filter.2 ⟨h.seals.fresh ▸ q, decide_eq_true end'⟩, rfl⟩, ?_⟩)
    rw [e, h.label A q₁ (gave (List.mem_of_find?_eq_some e) (by simpa using List.find?_some e))]
    exact .head _
theorem Across.ripe (a : w.At k t x v H) (n : k ∉ w.past j) (mk : k ∈ taggers t (H.length + 1)) (o : w.Full (w.past j) .view v (taggers t (H.length + 1)))
    (e : ¬ E v k) : w.B.Whole .view v (taggers t (H.length + 1)) := by
  by_contra q
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 (o k (mem_sdiff.2 ⟨mk, n⟩))
  have := h.among_view A a ef
  exact e ((c.view ..).2 ⟨f, ef, n, this ▸ q, this ▸ o⟩)
/-- A record of a disclosure under the identifier of a names its task. -/
theorem Across.task (a : w.At k t x v H) {i f} (n : i ∉ G.corrupt) (e : w.B.formed.lookup (.failed, x.rid, i) = some f) : f.1.t = t := by
  obtain ⟨t₀, x₀, v₀, H₀, a₀, e₀, -, -, -, -, ft, -⟩ := h.records.fail _ i f n e
  exact ft.trans (a₀.2.2.2.rid A a.2.2.2 e₀).1
theorem Across.full (a : w.At k t x v H) (q : (fd.lookup (x.rid, k)).isSome) : w.Full (w.past j) .failed x.rid t.parties := by
  by_cases r : R x.rid k
  · obtain ⟨f, e, -, -, o⟩ := (c.fail ..).1 r
    exact c.task h A a a.2.1 e ▸ o
  · rw [c.old _ _ r] at q
    obtain ⟨κ, q⟩ := Option.isSome_iff_exists.1 q
    obtain ⟨t₀, nonces, r₀, -, -, -, wf, -⟩ := h.records.failed _ k κ q
    obtain ⟨_, -, r₁, -⟩ := a.2.2.2.named
    cases (Hashed.rid.inj (A.eq r₀ r₁)).1
    exact c.ahead.full wf
theorem Across.views {f} (n : k ∉ w.past j) (e : w.B.formed.lookup (.view, v, k) = some f) :
    @ViewHalf (w.next j) G V D (w.fell j fd W u) (fun _ _ => False) E v k f := by
  obtain ⟨t, x, r, H, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃, b₄, b₅⟩ := h.records.view v k f (c.out n) e
  refine ⟨t, x, r, H, c.up a₁ n, c.passed a₂, c.known a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, c.held b₃, fun _ => b₄,
    fun o q => b₅ (c.ripe h A a₁ n a₅ o q), fun o q => ?_⟩
  obtain ⟨f', e', -, shut, -⟩ := (c.view ..).1 q
  rw [h.among_view A a₁ e'] at shut
  obtain ⟨p₁, p₂⟩ := h.edge A c.ahead a₁ a₂ a₃ a₄ o shut
  refine ⟨p₁, fun q => h.soon A c.ahead a₁ a₃ o (c.full h A a₁ q), fun nf p hp => ?_⟩
  obtain ⟨root, rt, nr, tw, mx⟩ := p₂ (c.none nf) p hp
  exact ⟨root, rt, nr, c.twin _ _ _ _ _ _ n hp nf (a₁.1 ▸ owned_at a₁.admits') tw, fun v' t' x' H' ne a' => mx v' t' x' H' ne (c.down a')⟩
theorem Across.fails {f} (n : k ∉ w.past j) (e : w.B.formed.lookup (.failed, rid, k) = some f) : @FailRec (w.next j) G V D (w.fell j fd W u) rid k f := by
  obtain ⟨t, x, v, H, p₁, rfl, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃⟩ := h.records.fail rid k f (c.out n) e
  refine ⟨t, x, v, H, c.up p₁ n, rfl, c.known p₃, p₄, p₅, p₆, p₇, p₈, p₉, c.held q₁, fun l v' t' x' H' g a => q₂ l v' t' x' H' g (c.down a), fun o i mi => ?_⟩
  show (fd.lookup (x.rid, i)).isSome
  obtain ⟨f', e'⟩ := Option.isSome_iff_exists.1 (o i mi)
  have ft := c.task h A p₁ (c.out (mem_sdiff.1 mi).2) e'
  by_cases r : R x.rid i
  · obtain ⟨κ, q, -⟩ := c.new _ _ _ r e'
    rw [q]; rfl
  · rw [c.old _ _ r]
    exact q₃ (by_contra fun q => r ((c.fail ..).2 ⟨f', e', (mem_sdiff.1 mi).2, ft ▸ q, ft ▸ o⟩)) i (c.diff mi)
theorem Across.failed {κ} (e : fd.lookup (rid, k) = some κ) : ∃ t nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen ∧ t.Ok ∧ Batched t ∧ k ∈ t.parties ∧
    w.Full (w.past j) .failed rid t.parties ∧ ∀ i ∈ t.parties, κ i = streams w.g w.K k rid i := by
  by_cases r : R rid k
  · obtain ⟨f, ef, n, -, o⟩ := (c.fail ..).1 r
    obtain ⟨κ', q, s⟩ := c.new _ _ _ r ef
    cases q.symm.trans e
    obtain ⟨t, x, v, H, a, rfl, -, -, -, -, rfl, -⟩ := h.records.fail rid k f (c.out n) ef
    obtain ⟨nonces, -, r₁, -⟩ := a.2.2.2.named
    exact ⟨_, nonces, r₁, a.2.2.1.1, (admits_ok a.2.2.1).2, a.2.2.1.2.2.1, o, s⟩
  · obtain ⟨t, nonces, p₁, p₂, p₃, p₄, p₅, p₆⟩ := h.records.failed _ k κ ((c.old _ _ r).symm.trans e)
    exact ⟨t, nonces, p₁, p₂, p₃, p₄, c.ahead.full p₅, p₆⟩
theorem Across.bases {p} (n : k ∉ w.past j) (e : w.B.base.lookup (rid, k) = some p) : @BaseHalf (w.next j) G V D (w.fell j fd W u) E rid k p := by
  obtain ⟨t, root, x, v, H, p₁, p₂, p₃, p₄, p₅, p₆⟩ := h.runs.base rid k p (c.out n) e
  refine ⟨t, root, x, v, H, p₁, p₂, c.up p₃ n, p₄, p₅, fun f => ?_⟩
  obtain ⟨q₁, q₂, q₃, q₄⟩ := p₆ (c.none f)
  have own {H} : Owned k (w.A t x H).2 := p₃.1 ▸ owned_at p₃.admits'
  refine ⟨c.open q₁, q₂, fun v' t' x' H' ne a e₁ e₂ e₃ e₄ => q₃ v' t' x' H' (c.down a) e₁ e₂ e₃ (c.ripe h A (c.down a) n e₃ e₄ ne), ?_⟩
  split_ifs at q₄ ⊢
  · obtain ⟨r, list, th, s₁, s₂, s₃, s₄, s₅⟩ := q₄
    exact ⟨r, list, th, s₁, s₂, fun v₀ t' x' th' H' a ts msg b bg => s₃ v₀ t' x' th' H' a ts msg (c.back h A (h.said_of (c.out n) bg) b) bg,
      c.twin _ _ _ _ _ _ n e f own s₄, s₅⟩
  · exact ⟨fun v₀ t' x' th' H' a ts msg b bg => q₄.1 v₀ t' x' th' H' a ts msg (c.back h A (h.said_of (c.out n) bg) b) bg, c.twin _ _ _ _ _ _ n e f own q₄.2⟩
omit h A in
theorem Across.proc {a a'} (n : k ∉ w.past j) (ok : w.ProcOk k a a') : @ProcOk (w.next j) G V D (w.fell j fd W u) k a a' :=
  ⟨ok.1, ok.2.1, ok.2.2.1, fun l => (ok.2.2.2 l).imp_right fun ⟨H, p₁, p₂, p₃, p₄⟩ => ⟨H, c.up p₁ n, c.passed p₂, c.known p₃, p₄⟩⟩
theorem Across.wide : @Wide (w.next j) G V D (w.fell j fd W u) m (fun _ _ => False) E := by
  have sl := h.seals; have rn := h.runs
  refine @Wide.mk (w.next j) G V D (w.fell j fd W u) m (fun _ _ => False) E (c.static h) (c.tagged h) (c.phases h A) A
    (fun pads hp => @Seals.mk (w.next j) G V D _ sl.gave sl.fresh (fun _ _ _ _ => c.left h A) hp sl.held sl.formed sl.inside sl.born sl.once) sl.gave
    (fun v k f n e => c.views h A n e) (fun rid k f n e => c.fails h A n e)
    (fun k v t x H v' t' x' H' l g g' a a' => h.records.line k v t x H v' t' x' H' l g g' (c.down a) (c.down a'))
    (fun rid k κ e => c.failed h A e) (fun v k f t x H e a => h.records.hist v k f t x H e (c.down a)) h.records.shape
    (fun rid k p n e => c.bases h A n e) rn.dealt (fun rid t root e => ?_) rn.once rn.based (fun rid e => c.listed ▸ rn.unlisted rid e) rn.single
    (fun rid t root e => let ⟨i, run, x, y, n, notes, q⟩ := rn.marked rid t root e; ⟨i, run, x, y, n, notes, .tail _ q⟩)
    fun i n p => (h.procs i (c.out n) p).imp_right fun ⟨a, a', p₁, p₂, p₃⟩ => ⟨a, a', p₁, p₂, c.proc n p₃⟩
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, ⟨S, s₁, s₂, s₃⟩, a₈⟩ := rn.roots rid t root e
  refine ⟨a₁, a₂, a₃, fun i n q => c.len ▸ a₄ i n q, fun i mi sh => ?_, fun T mT a b l => a₆ T (c.tables ▸ mT) a b ?_,
    ⟨S, c.listed ▸ s₁, s₂, fun i mi => s₃ (c.diff mi)⟩, c.tables ▸ a₈⟩
  · obtain ⟨n, q₁, q₂⟩ := a₅ i (c.diff mi) (by unfold State.share at sh ⊢; rwa [c.stored] at sh)
    exact ⟨n, q₁, fun d => c.fresh _ _ _ _ _ e q₁ (mem_sdiff.1 mi).2 d (q₂ d)⟩
  · rwa [Shelf.Listed, ← c.listed]
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
