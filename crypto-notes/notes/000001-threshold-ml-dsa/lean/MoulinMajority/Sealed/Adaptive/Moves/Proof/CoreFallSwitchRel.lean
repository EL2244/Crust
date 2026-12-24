import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallSwitchTip
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallGame
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreSignA
/-! # A fall: the relation from the facts on the game -/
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
variable [Bad] {G : Setup} {W : Gear G} {w : Both W} {m : ℕ} {j : Party G}
variable {fd : List ((Dig × Party G) × Streams G)} {V : World G} {u : Shelf G} {E R : Dig → Party G → Prop}
variable {k : Party G} {o : Origin G} {v v₀ th rid : Dig} {H : Path G}
theorem opened_snoc {F : List (Party G)} {p} (h : Opened F p) : Opened (F ++ [j]) p := h.imp (List.mem_append_left _) (List.mem_append_left _)
theorem ite_imp {c a b a' b' : Prop} {_ : Decidable c} (f : a → a') (g : b → b') (h : if c then a else b) : if c then a' else b' := by
  split_ifs at h ⊢; exacts [f h, g h]
namespace Both
/-- The class after the fall of j, and its set. -/
abbrev next (w : Both W) (j : Party G) : Bad := OnBytes.Core.at' (w.F ++ [j])
abbrev past (w : Both W) (j : Party G) : Finset (Party G) := @Setup.corrupt (w.next j) G
/-- Each party of S outside C has sent, and its key is out. -/
def Full (w : Both W) (C : Finset (Party G)) (l : Label) (v : Dig) (S : Finset (Party G)) : Prop :=
  ∀ k ∈ S \ C, ∃ x ∈ w.B.formed.lookup (l, v, k), w.Past C l v S k x.seat.ring
/-- What the fall and the ends of runs leave in the game, and which records are ripe. -/
structure Across (w : Both W) (j : Party G) (fd : List ((Dig × Party G) × Streams G)) (V : World G) (u : Shelf G) (E R : Dig → Party G → Prop) : Prop where
  (ahead : w.Beyond (w.past j)) (mem : ∀ i, i ∈ w.past j ↔ i ∈ G.corrupt ∨ i = j) (apart : w.s.Good)
  (calm : (w.struck j).clashed = false) (clean : (w.struck j).Clean) (fits : Fits W w.g (w.struck j) w.K)
  (sown : u.sown = w.u.sown) (listed : u.listed = w.u.listed) (stock : Stocked (narrow w.g) w.s.names (w.F ++ [j]) u)
  view : ∀ v k, E v k ↔ ∃ f, w.B.formed.lookup (.view, v, k) = some f ∧ k ∉ w.past j ∧ ¬ w.B.Out .view v (among f .view) k f.seat.ring ∧
    w.Past (w.past j) .view v (among f .view) k f.seat.ring
  fail : ∀ v k, R v k ↔ ∃ f, w.B.formed.lookup (.failed, v, k) = some f ∧ k ∉ w.past j ∧ ¬ w.B.Whole .failed v f.seat.proc.t.parties ∧
    w.Full (w.past j) .failed v f.seat.proc.t.parties
  old : ∀ rid k, ¬ R rid k → fd.lookup (rid, k) = w.B.failed.lookup (rid, k)
  new : ∀ rid k, R rid k → ∃ κ, fd.lookup (rid, k) = some κ ∧ ∀ o v H, w.At k o v H → o.x.rid = rid → ∀ i ∈ o.t.parties, κ i = streams w.g w.K o i
  tidy : @Tidy (w.next j) G w.d (w.fell j fd V u).z
  (tags : w.z.1.tags ⊆ V.tags) (tables : V.tables = w.z.1.tables) (len : V.runs.length = w.z.1.runs.length) (led : ∀ k, leaders V k ≤ leaders w.z.1 k)
  mirror : ∀ rid k p r₁ sp mem, k ∉ w.past j → w.B.base.lookup (rid, k) = some p → fd.lookup (rid, k) = none → Owned k mem →
    OnBytes.Core.Mirror w.z r₁ sp p mem → @OnBytes.Core.Mirror (w.next j) G (w.fell j fd V u).z r₁ sp p mem
  fresh : ∀ rid t root k c, w.B.roots.lookup rid = some (t, root) → root k = .inl c → k ∉ w.past j → w.B.dealt.lookup (rid, k) = none →
    w.z.1.runs[c]? = some (freshRun k t) → V.runs[c]? = some (freshRun k t)
theorem ages_fell (i rid) : ages (w.fell j fd V u).S.log i rid = ages w.S.log i rid := rfl
theorem did_fell {i r} (d : w.Did i r) : (w.fell j fd V u).Did i r := let ⟨run, o, n, e⟩ := d; ⟨run, o, n, .tail _ e⟩
theorem stored_fell {key} (d : Stored w.S.log key) : Stored (w.fell j fd V u).S.log key := let ⟨i, run, x, y, n, e, q⟩ := d; ⟨i, run, x, y, n, .tail _ e, q⟩
theorem flagged_fell (f : w.Flagged o) : (w.fell j fd V u).Flagged o := fun i => by
  obtain ⟨p, q⟩ := f i
  exact ⟨p, ite_imp (fun q => ⟨q.1, q.2.1.imp_right opened_snoc, List.mem_append_right _ q.2.2⟩)
    (fun q => ⟨q.1, ite_imp id (fun q => ⟨q.1, opened_snoc q.2.1, List.mem_append_right _ q.2.2⟩) q.2⟩) q⟩
variable (c : w.Across j fd V u E R)
include c
theorem Across.out (n : k ∉ w.past j) : k ∉ G.corrupt := c.ahead.out n
theorem Across.diff {S : Finset (Party G)} (n : k ∈ S \ w.past j) : k ∈ S \ G.corrupt := mem_sdiff.2 ⟨(mem_sdiff.1 n).1, c.out (mem_sdiff.1 n).2⟩
theorem Across.up (a : w.At k o v H) (n : k ∉ w.past j) : @At (w.next j) G W (w.fell j fd V u) k o v H :=
  ⟨a.1, n, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, flagged_fell a.2.2.2.2.2⟩
theorem Across.open (p : w.Open k o v H) : @Open (w.next j) G W (w.fell j fd V u) k o v H := p.imp_right fun p => ⟨p.1, c.ahead.past p.2⟩
theorem Across.passed (p : w.Passed k o H) : @Passed (w.next j) G W (w.fell j fd V u) k o H := fun e H' q =>
  let ⟨p₁, p₂, p₃, p₄, p₅⟩ := p e H' q
  ⟨p₁, p₂, p₃, c.open p₄, fun y my => ⟨(p₅ y my).1, fun i mi n => (p₅ y my).2 i mi (c.out n)⟩⟩
theorem Across.known (kn : w.Known o) : (w.fell j fd V u).Known o := ⟨kn.1, fun b r => by show (u.sown.lookup o.x).isSome; rw [c.sown]; exact kn.2 b r⟩
theorem Across.held {l S κ y} (q : w.Held l v k S κ y) : @Held (w.next j) G W (w.fell j fd V u) l v k S κ y :=
  ⟨q.1, q.2.imp_right fun e => ⟨e.1, fun i mi => e.2 i (c.diff mi)⟩⟩
theorem Across.began {a ts msg} (b : w.Began k v₀ o th H a ts msg) (n : k ∉ w.past j) : @Began (w.next j) G W (w.fell j fd V u) k v₀ o th H a ts msg :=
  ⟨c.up b.1 n, c.passed b.2.1, b.2.2.1, b.2.2.2.1, c.known b.2.2.2.2.1, b.2.2.2.2.2⟩
theorem Across.whole {l S} (q : w.B.Whole l v S) : w.Full (w.past j) l v S := fun i mi => let ⟨x, e, p⟩ := q i (c.diff mi); ⟨x, e, c.ahead.past p⟩
theorem Across.unfailed (n : fd.lookup (rid, k) = none) : w.B.failed.lookup (rid, k) = none := by
  by_cases r : R rid k
  · obtain ⟨κ, q, -⟩ := c.new _ _ r
    cases q.symm.trans n
  · exact (c.old _ _ r).symm.trans n
theorem Across.tag {r₁ mem y} (q : tagAt w.z r₁ mem k y) : tagAt (w.fell j fd V u).z r₁ mem k y := by
  unfold tagAt OnBytes.Core.tagAt at q ⊢; split at q
  exacts [q, c.tags q, q]
variable (h : w.Inv m)
include h
theorem Across.same {o' H'} (a : w.At k o v H) (a' : @At (w.next j) G W (w.fell j fd V u) k o' v H') : o = o' ∧ H = H' :=
  @At.same (w.next j) G W o o' v H H' (w.fell j fd V u) k c.apart.1 h.static.seen (c.up a a'.2.1) a'
/-- A party that stands on a hash on which it has sent stood there before the fall. -/
theorem Across.down (a : @At (w.next j) G W (w.fell j fd V u) k o v H) (g : w.B.Gave .view v k) : w.At k o v H := by
  obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 g
  obtain ⟨o₀, r, H₀, a₀, -⟩ := h.records.view v k f (c.out a.2.1) e
  obtain ⟨rfl, rfl⟩ := c.same h a₀ a
  exact a₀
theorem Across.spoken {y} (a : @At (w.next j) G W (w.fell j fd V u) k o v H) (s : w.Spoke v k y) : w.At k o v H := by
  rcases h.tags.true v k y (c.out a.2.1) s with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld, -⟩
  · obtain ⟨rfl, rfl⟩ := c.same h a₀ a
    exact a₀
  · obtain ⟨_, -, q⟩ := a.2.2.2.2.1
    exact (ld.ne_tied c.apart.1 b₀.2.2.2.2.2.2.2 q).elim
/-- A standing party that spoke in a phase began it before the fall. -/
theorem Across.phased {a ts msg rs y} (b : @Began (w.next j) G W (w.fell j fd V u) k v₀ o th H a ts msg) (ld : Led w.s.seen v₀ v rs) (s : w.Spoke v k y) :
    w.Began k v₀ o th H a ts msg := by
  have op : (.inl (.opening th ts msg), v₀) ∈ w.s.seen := b.2.2.2.2.2.2.2
  rcases h.tags.true v k y (c.out b.1.2.1) s with ⟨o₀, H₀, a₀, -⟩ | ⟨v₁, o₀, th₀, H₀, a₀, ts₀, m₀, X, b₀, -, ld₀, -⟩
  · exact (a₀.ne_led c.apart.1 op ld).elim
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := Led.unique c.apart.1 b₀.2.2.2.2.2.2.2 op ld₀ ld
  obtain ⟨rfl, rfl⟩ := c.same h b₀.1 b.1
  cases b₀.2.2.2.2.2.1.symm.trans b.2.2.2.2.2.1
  exact b₀
theorem Across.back {a ts msg} (s : (w.B.said.lookup (v₀, k)).isSome) (b : @Began (w.next j) G W (w.fell j fd V u) k v₀ o th H a ts msg) :
    w.Began k v₀ o th H a ts msg := let ⟨_, e⟩ := Option.isSome_iff_exists.1 s; c.phased h b .first e
theorem Across.begun {a ts msg} (s : w.Begun v₀ k) (b : @Began (w.next j) G W (w.fell j fd V u) k v₀ o th H a ts msg) : w.Began k v₀ o th H a ts msg := by
  obtain ⟨n, e⟩ := Option.isSome_iff_exists.1 s
  obtain ⟨_, _, _, _, _, _, _, bg, -, all, -⟩ := h.phases.begun v₀ k n (c.out b.1.2.1) e
  exact c.back h (all k (mem_sdiff.2 ⟨bg.2.2.2.1, bg.1.2.1⟩)).2 b
theorem Across.static : @Static (w.next j) G W (w.fell j fd V u) m := by
  have st := h.static
  exact @Static.mk (w.next j) G W (w.fell j fd V u) m (congrArg (fun L : Log (layered W) => L.add _) st.log)
    (fun i => (List.mem_cons.trans ((or_congr ⟨fun e => by cases e; rfl, fun e => e ▸ rfl⟩ (st.bad i)).trans or_comm)).trans (c.mem i).symm) c.tidy
    ⟨c.len ▸ st.room.1, (Nat.add_le_add_right (c.led _) _).trans st.room.2.1, (Nat.add_le_add_right OnBytes.Core.gone_spent.le _).trans st.room.2.2⟩
    ⟨(c.led _).trans st.caps.1, (c.led _).trans st.caps.2⟩ rfl c.fits (fun _ => OnBytes.Core.corrupt_at.symm) c.stock
    (fun y my => (c.mem _).2 ((List.mem_append.1 my).imp (st.draws y) fun e => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 e; rfl)) st.sources
    (fun i => ⟨(st.armed i).1, fun r mr => did_fell ((st.armed i).2 r mr)⟩) st.seen (fun y my => st.sown y (c.sown ▸ my))
    fun τ mτ S key n ts msg past a b => (st.signed τ mτ S key n ts msg past a b).imp stored_fell did_fell
theorem Across.stores : @Stores (w.next j) G W (w.fell j fd V u) := by
  have st := h.stores
  refine @Stores.mk (w.next j) G W (w.fell j fd V u) st.shadow (fun i n y my => ?_)
    (fun i run x y notes key e q => (st.logged i run x y notes key ((List.mem_cons.1 e).resolve_left nofun) q).imp_right fun p k mk => p k (c.diff mk))
    (fun i n y my => ⟨fun k mk => (st.game i (c.out n) y my).1 k (c.diff mk), (st.game i (c.out n) y my).2⟩)
    (fun i n k n' => st.rings i (c.out n) k (c.out n')) st.once fun rid e => ?_
  · obtain ⟨p, o, v, H, p₁, p₂, p₃⟩ := st.made i (c.out n) y my
    exact ⟨stored_fell p, o, v, H, c.up p₁ n, c.passed p₂, p₃⟩
  · obtain ⟨t, root, p₁, p₂, p₃⟩ := st.began rid e
    refine ⟨t, root, p₁, p₂, fun i mi => ?_⟩
    obtain ⟨o, v, H, q₁, q₂, q₃, q₄⟩ := p₃ i (c.diff mi)
    exact ⟨o, v, H, c.up q₁ (mem_sdiff.1 mi).2, q₂, c.open q₃, q₄⟩
theorem Across.tagged : @Tags (w.next j) G W (w.fell j fd V u) := by
  have tg := h.tags
  refine @Tags.mk (w.next j) G W (w.fell j fd V u)
    (fun x i k v e n q => (tg.mine x i k v e (c.out n) q).imp_right fun ⟨o, H, p₁, p₂⟩ => ⟨o, H, c.up p₁ n, p₂⟩) tg.theirs
    (fun x i k v e n q => (tg.said x i k v e (c.out n) q).imp_right fun ⟨o, y, p₁, p₂⟩ => ⟨o, y, c.up p₁ n, p₂⟩)
    (fun v i y n q => (tg.true v i y (c.out n) q).imp (fun ⟨o, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨o, H, c.up p₁ n, c.open p₂, p₃, p₄, fun f e e' =>
        let ⟨root, r, q⟩ := p₅ (c.unfailed f) e e'; ⟨root, r, c.tag q⟩⟩)
      fun ⟨v₀, o, th, H, a, ts, msg, X, p₁, p₂⟩ => ⟨v₀, o, th, H, a, ts, msg, X, c.began p₁ n, p₂⟩)
    (fun x i k v e q o H a => tg.echo x i k v e q o H ?_) fun i o v H a g => tg.given i o v H (c.down h a g) g
  rcases tg.said x i k v e (c.out a.2.1) q with ⟨y, s, -⟩ | ⟨_, _, -, -, g, -⟩
  exacts [c.spoken h a s, c.down h a g]
theorem Across.phases : @Phases (w.next j) G W (w.fell j fd V u) := by
  have ph := h.phases
  have len' : (w.fell j fd V u).z.2.runs.length = w.z.2.runs.length := OnBytes.Core.gone_length'
  refine @Phases.mk (w.next j) G W (w.fell j fd V u) (fun i v₀ o th H a ts msg b s => ?_) (fun v₀ i n ni e => ?_)
    (fun i v₀ o th H a ts msg X v y s b ld sp => ph.tagged i v₀ o th H a ts msg X v y s (c.phased h b ld sp) ld sp) ph.apart
    (fun y p n e l => ⟨len' ▸ (ph.loads y p n e l).1, (ph.loads y p n e l).2⟩) fun y n e => len' ▸ ph.below y n e
  · obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := ph.opened i v₀ o th H a ts msg (c.back h s b) s
    exact ⟨fun S key k e => did_fell (p₁ S key k e), p₂, p₃, p₄, p₅, p₆, p₇, fun l => ⟨(p₈ l).1, fun v₀' o' th' H' a' ts' m' b' s' =>
      (p₈ l).2 v₀' o' th' H' a' ts' m' (c.back h s' b') s'⟩⟩
  · obtain ⟨o, th, H, a, ts, msg, root, p₁, p₂, p₃, p₄, p₆⟩ := ph.begun v₀ i n (c.out ni) e
    refine ⟨o, th, H, a, ts, msg, root, c.began p₁ ni, p₂, fun k mk => p₃ k (c.diff mk), OnBytes.Core.gone_lateAt p₄ ?_, fun X s => ?_⟩
    · rw [(OnBytes.Core.phase_form p₁.loaded.1 _).1]; exact fun e => ni ((c.mem _).2 (.inr e))
    · obtain ⟨v, y, q₁, q₂, q₃, q₄, q₅⟩ := p₆ X s
      exact ⟨v, y, q₁, q₂, q₃, q₄, fun e s => ⟨(q₅ e s).1, (q₅ e s).2.1, fun n k mk => (q₅ e s).2.2 n k (c.diff mk)⟩⟩
omit c in
/-- No hash carries both labels. -/
theorem Inv.label (A : w.s.seen.Apart) {l l' k'} (a : w.s.Gave l v k) (a' : w.s.Gave l' v k') : l = l' := by
  obtain ⟨S, e⟩ := Option.isSome_iff_exists.1 a
  obtain ⟨S', e'⟩ := Option.isSome_iff_exists.1 a'
  have s := h.records.shape _ _ _ _ e
  have s' := h.records.shape _ _ _ _ e'
  cases l <;> cases l'
  · rfl
  · obtain ⟨_, _, _, p, -⟩ := s; obtain ⟨_, _, q, -⟩ := s'; exact (p.ne_rid A q).elim
  · obtain ⟨_, _, _, p, -⟩ := s'; obtain ⟨_, _, q, -⟩ := s; exact (p.ne_rid A q).elim
  · rfl
theorem Across.left {v a i y} : (v, a, i, y) ∈ w.outs j ++ w.B.left ↔ (v, a, i) ∈ w.s.fresh ∧ ∃ l x, w.s.formed.lookup (l, v, i) = some x ∧
    (w.s.Met l v a i (x.2 a) ∨ a ∈ w.past j ∨ i ∈ w.past j) ∧ y = mark w.g w.K i x.2 l a false v := by
  have A := c.apart.1
  have gave {z} (mz : z ∈ w.B.formed) (e : z.1.2 = (v, i)) : ∃ x, w.s.formed.lookup (z.1.1, v, i) = some x ∧ z.2.seat.ring = x.2 := by
    have q : w.B.formed.lookup (z.1.1, v, i) = some z.2 := by rw [← e]; exact lookup_of_mem h.seals.once mz
    obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 ((h.seals.gave z.1.1 v i).2 (by rw [Books.Gave, q]; rfl))
    obtain ⟨f, ef, r⟩ := h.seals.ring _ x ex
    cases q.symm.trans ef
    exact ⟨x, ex, r⟩
  rw [List.mem_append, h.seals.left]
  constructor
  · rintro (q | ⟨q, l, x, q₁, q₂, q₃⟩)
    · obtain ⟨_, q, q'⟩ := List.mem_flatten.1 q
      obtain ⟨z, mz, rfl⟩ := List.mem_map.1 q
      obtain ⟨mz, end'⟩ := List.mem_filter.1 mz
      rcases e : w.B.formed.find? (·.1.2 = (z.1, z.2.2)) with _ | f <;> rw [e] at q'
      · cases q'
      cases List.mem_singleton.1 q'
      obtain ⟨x, ex, r⟩ := gave (List.mem_of_find?_eq_some e) (by simpa using List.find?_some e)
      exact ⟨h.seals.fresh ▸ mz, f.1.1, x, ex,
        .inr ((of_decide_eq_true end').imp (fun e => (c.mem _).2 (.inr e)) fun e => (c.mem _).2 (.inr e)), by rw [r]⟩
    · exact ⟨q, l, x, q₁, q₂.imp_right (Or.imp (c.ahead.sub ·) (c.ahead.sub ·)), q₃⟩
  · rintro ⟨q, l, x, q₁, q₂, rfl⟩
    by_cases o : w.s.Met l v a i (x.2 a) ∨ a ∈ G.corrupt ∨ i ∈ G.corrupt
    · exact .inr ⟨q, l, x, q₁, o, rfl⟩
    have end' : a = j ∨ i = j := by
      rcases q₂ with q₂ | q₂ | q₂
      exacts [(o (.inl q₂)).elim, .inl (((c.mem _).1 q₂).resolve_left fun e => o (.inr (.inl e))), .inr (((c.mem _).1 q₂).resolve_left fun e => o (.inr (.inr e)))]
    obtain ⟨f₀, e₀, -⟩ := h.seals.ring _ x q₁
    rcases e : w.B.formed.find? (·.1.2 = (v, i)) with _ | f
    · exact absurd (List.find?_eq_none.1 e _ (OnBytes.Core.lookup_mem e₀)) (by simp)
    refine .inl (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨(v, a, i), List.mem_filter.2 ⟨h.seals.fresh ▸ q, decide_eq_true end'⟩, rfl⟩, ?_⟩)
    obtain ⟨x', ex, r⟩ := gave (List.mem_of_find?_eq_some e) (by simpa using List.find?_some e)
    obtain rfl : l = f.1.1 := h.label A (k := i) (k' := i) (by rw [Mid.Gave, q₁]; rfl) (by rw [Mid.Gave, ex]; rfl)
    cases q₁.symm.trans ex
    rw [e, ← r]
    exact .head _
omit c in
/-- The set and the names of a view record are those of its origin. -/
theorem Inv.among_view (A : w.s.seen.Apart) (a : w.At k o v H) {f} (e : w.B.formed.lookup (.view, v, k) = some f) :
    Moves.among f .view = tagging o.t (H.length + 1) ∧ f.seat.ring = o.ring := by
  obtain ⟨o₀, r, H₀, a₀, -, -, sn, -, -, fo, -, -, fp, sh, -⟩ := h.records.view v k f a.2.1 e
  obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a₀ a
  have b : f.seat.proc.memory.batch.isSome := by
    have := (Sent.stage a.2.2.1 a.mem sn).2.2.2.2.1
    rcases sh.batch with ⟨e, -⟩ | ⟨_, _, -, e, -⟩
    · rw [e] at this; cases this
    · rw [e]; rfl
  have : f.seat.proc.depth = H₀.length + 1 + 1 := by simp [Proc.depth, b, fp]
  exact ⟨by rw [Moves.among, fo.1, this]; rfl, fo.2.2⟩
theorem Across.ripe (a : w.At k o v H) (n : k ∉ w.past j) (g : w.B.Gave .view v k) (q : w.Past (w.past j) .view v (tagging o.t (H.length + 1)) k o.ring)
    (e : ¬ E v k) : w.B.Out .view v (tagging o.t (H.length + 1)) k o.ring := by
  by_contra q'
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 g
  obtain ⟨e₁, e₂⟩ := h.among_view c.apart.1 a ef
  exact e ((c.view ..).2 ⟨f, ef, n, by rw [e₁, e₂]; exact q', by rw [e₁, e₂]; exact q⟩)
/-- A record of a disclosure under the identifier of a names its task. -/
theorem Across.task (a : w.At k o v H) {i f} (n : i ∉ G.corrupt) (e : w.B.formed.lookup (.failed, o.x.rid, i) = some f) : f.seat.proc.t = o.t ∧ isBatch o.t := by
  obtain ⟨o₀, v₀, H₀, a₀, b₀, e₀, -, -, -, -, fo, -⟩ := h.records.fail _ i f n e
  have := (a₀.rid c.apart.1 a e₀).1
  exact ⟨fo.1.trans this, this ▸ b₀⟩
theorem Across.full (a : w.At k o v H) (q : (fd.lookup (o.x.rid, k)).isSome) : isBatch o.t ∧ w.Full (w.past j) .failed o.x.rid o.t.parties := by
  by_cases r : R o.x.rid k
  · obtain ⟨f, e, -, -, p⟩ := (c.fail ..).1 r
    obtain ⟨e₁, b⟩ := c.task h a a.2.1 e
    exact ⟨b, e₁ ▸ p⟩
  · rw [c.old _ _ r] at q
    obtain ⟨κ, q⟩ := Option.isSome_iff_exists.1 q
    obtain ⟨⟨t₀, nonces, r₀, -, b, -, wf⟩, -⟩ := h.records.failed _ k κ q
    obtain ⟨_, _, -, r₁, -⟩ := a.named
    cases (Hashed.rid.inj (c.apart.seen.eq r₀ r₁)).1
    exact ⟨b, c.whole wf⟩
theorem Across.views {f} (n : k ∉ w.past j) (e : w.B.formed.lookup (.view, v, k) = some f) :
    @ViewHalf (w.next j) G W (w.fell j fd V u) (fun _ _ => False) E v k f := by
  have A := c.apart.1
  obtain ⟨o, r, H, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈⟩ := h.records.view v k f (c.out n) e
  have gk : w.B.Gave .view v k := by rw [Books.Gave, e]; rfl
  refine ⟨o, r, H, c.up a₁ n, c.passed a₂, c.known a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃, b₄, c.held b₅, fun _ => b₆, b₇,
    fun q => by rwa [if_neg fun p => q (c.ahead.past p)] at b₈, fun q q' => by rwa [if_pos (c.ripe h a₁ n gk q q')] at b₈, fun q q' => ?_⟩
  obtain ⟨f', e', -, shut, -⟩ := (c.view ..).1 q'
  obtain ⟨e₁, e₂⟩ := h.among_view A a₁ e'
  rw [e₁, e₂] at shut
  obtain ⟨dl, root, rt⟩ := h.rooted_at A c.ahead a₁ a₂ a₃ gk q
  refine ⟨by rwa [if_neg shut] at b₈, fun p => ?_, dl, fun nf nw => ?_⟩
  · obtain ⟨b, fu⟩ := c.full h a₁ p
    obtain ⟨g, hg, ln⟩ := c.ahead.good _ _ _ rt
    obtain ⟨sg, out⟩ := mem_sdiff.1 hg
    obtain ⟨x, ex, -⟩ := fu g (mem_sdiff.2 ⟨signers_sub (by rwa [guards, if_pos b] at sg), out⟩)
    exact ⟨b, h.soon A b (c.out out) ln a₁ (Past.gave q gk (mem_sdiff.2 ⟨guard_tags (.inl b) sg, out⟩)) (by rw [Books.Gave, show List.lookup _ _ = _ from ex]; rfl)⟩
  obtain ⟨ns, root, rt, mx, br⟩ := h.edge A c.ahead a₁ a₂ a₃ a₄ gk q shut (c.unfailed nf) nw
  refine ⟨ns, root, rt, fun v' o' H' ne a' e' pos op _ => ?_, fun p hp => ⟨(br p hp).1, ?_⟩⟩
  · obtain ⟨g', op⟩ := op.resolve_left pos
    exact mx v' o' H' ne (c.down h a' g') e' pos g' op
  · have := (br p hp).2
    split_ifs at this ⊢
    exacts [c.mirror _ _ _ _ _ _ n hp nf (a₁.1 ▸ key_owned) this, c.mirror _ _ _ _ _ _ n hp nf (a₁.1 ▸ owned_at a₁.2.2.1 a₁.mem) this]
theorem Across.fails {f} (n : k ∉ w.past j) (e : w.B.formed.lookup (.failed, rid, k) = some f) : @FailRec (w.next j) G W (w.fell j fd V u) rid k f := by
  obtain ⟨o, v, H, p₁, p₂, rfl, p₃, p₄, p₅, p₆, p₇, p₈, q₁, q₂, q₃⟩ := h.records.fail rid k f (c.out n) e
  refine ⟨o, v, H, c.up p₁ n, p₂, rfl, c.known p₃, p₄, p₅, p₆, p₇, p₈, c.held q₁, fun l v' o' H' g a => q₂ l v' o' H' g (c.down h a g), fun p i mi => ?_⟩
  show (fd.lookup (o.x.rid, i)).isSome
  obtain ⟨f', e', -⟩ := p i mi
  have ft := (c.task h p₁ (c.out (mem_sdiff.1 mi).2) e').1
  by_cases r : R o.x.rid i
  · obtain ⟨κ, q, -⟩ := c.new _ _ r
    rw [q]; rfl
  · rw [c.old _ _ r]
    exact q₃ (by_contra fun q => r ((c.fail ..).2 ⟨f', e', (mem_sdiff.1 mi).2, ft ▸ q, ft ▸ p⟩)) i (c.diff mi)
theorem Across.failed {κ} (e : fd.lookup (rid, k) = some κ) : @Failed (w.next j) G W (w.fell j fd V u) rid k κ := by
  by_cases r : R rid k
  · obtain ⟨f, ef, n, -, p⟩ := (c.fail ..).1 r
    obtain ⟨κ', q, s⟩ := c.new _ _ r
    cases q.symm.trans e
    obtain ⟨o, v, H, a, b, rfl, -, -, -, -, fo, -⟩ := h.records.fail rid k f (c.out n) ef
    obtain ⟨nonces, _, -, r₁, -⟩ := a.named
    exact ⟨⟨_, nonces, r₁, a.2.2.1, b, everyone_batch b ▸ a.2.2.2.1, fo.1 ▸ p⟩, fun _ => ⟨o, c.up a.root n, b, rfl, s o v H a rfl⟩⟩
  · obtain ⟨⟨t, nonces, p₁, p₂, p₃, p₄, p₅⟩, p₆⟩ := h.records.failed _ k κ ((c.old _ _ r).symm.trans e)
    exact ⟨⟨t, nonces, p₁, p₂, p₃, p₄, c.whole p₅⟩, fun n => let ⟨o, a, q⟩ := p₆ (c.out n); ⟨o, c.up a n, q⟩⟩
theorem Across.bases {p} (n : k ∉ w.past j) (e : w.B.base.lookup (rid, k) = some p) : @BaseHalf (w.next j) G W (w.fell j fd V u) E rid k p := by
  obtain ⟨o, root, v, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := h.runs.base rid k p (c.out n) e
  refine ⟨o, root, v, H, p₁, p₂, c.up p₃ n, p₄, p₅, p₆, fun f => ?_⟩
  obtain ⟨q₁, q₂, q₀, q₃, q₄⟩ := p₇ (c.unfailed f)
  have own {H} : Owned k (w.A o H).2 := p₃.1 ▸ owned_at p₃.2.2.1 p₃.mem
  refine ⟨c.open q₁, q₂, q₀, fun v' o' H' ne a e₁ e₂ op e₄ => ?_, ?_⟩
  · obtain ⟨g', op⟩ := op.resolve_left e₂
    exact q₃ v' o' H' (c.down h a g') e₁ e₂ (.inr ⟨g', c.ripe h (c.down h a g') n g' op ne⟩) e₄
  have mir {r₁ sp H} := c.mirror rid k p r₁ sp (w.A o H).2 n e f own
  refine ite_imp (fun q => ⟨q.1, ite_imp (c.mirror _ _ _ _ _ _ n e f (p₃.1 ▸ key_owned)) (ite_imp ?_ mir) q.2⟩) (ite_imp ?_ ?_) q₄
  · exact fun ⟨r, v', y, s₁, s₂, s₃, s₄⟩ => ⟨r, v', y, s₁, s₂, fun i mi => s₃ i (c.diff mi), mir s₄⟩
  · exact fun ⟨r, list, th, s₁, s₂, s₃, s₄, s₅⟩ =>
      ⟨r, list, th, s₁, s₂, fun v₀ o' th' H' a ts msg b bg => s₃ v₀ o' th' H' a ts msg (c.begun h bg b) bg, mir s₄, s₅⟩
  · exact fun q => ⟨fun v₀ o' th' H' a ts msg b bg => q.1 v₀ o' th' H' a ts msg (c.begun h bg b) bg, mir q.2⟩
omit h in
theorem Across.proc {a a'} (n : k ∉ w.past j) (ok : w.ProcOk k a a') : @ProcOk (w.next j) G W (w.fell j fd V u) k a a' :=
  ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2.1, fun l => (ok.2.2.2.2.2 l).imp_right fun ⟨o, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ =>
    ⟨o, H, p₁, p₂, p₃, c.up p₄ n, c.passed p₅, c.known p₆, p₇⟩⟩
theorem Across.rooted {t root} (e : w.B.roots.lookup rid = some (t, root)) : @Rooted (w.next j) G W (w.fell j fd V u) rid t root := by
  obtain ⟨a₁, a₂, ⟨i, run, x, y, n, notes, q, q'⟩, a₄, a₅, ⟨T, a₆, a₇⟩, ⟨S, s₁, s₂, s₃⟩⟩ := h.runs.roots rid t root e
  refine ⟨a₁, a₂, ⟨i, run, x, y, n, notes, .tail _ q, q'⟩, fun i n q => c.len ▸ a₄ i n q, fun i mi => ?_, ⟨T, c.tables ▸ a₆, fun a b l => ?_⟩,
    ⟨S, c.listed ▸ s₁, s₂, fun i mi => s₃ (c.diff mi)⟩⟩
  · obtain ⟨n, q₁, q₂⟩ := a₅ i (c.diff mi)
    exact ⟨n, q₁, fun d => c.fresh _ _ _ _ _ e q₁ (mem_sdiff.1 mi).2 d (q₂ d)⟩
  · have := a₇ a b (by rwa [Shelf.Listed, ← c.listed])
    split_ifs at this ⊢
    exacts [this, fun n => this fun p => n (opened_snoc p)]
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
