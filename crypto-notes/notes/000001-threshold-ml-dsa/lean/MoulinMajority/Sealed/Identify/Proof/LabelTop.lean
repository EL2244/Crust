import MoulinMajority.Sealed.Identify.Proof.LabelMiss
import MoulinMajority.Sealed.Identify.Proof.SeatEnds
import MoulinMajority.Proof.KeyOnly.Tidy
/-! # Misses in the log give batches with labels -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding Memory Need Out)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt needsAt ev_hash wants_hash eval_inner)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {dec : Reader G} {c : Party G → ℕ} {j : Party G}
variable {L : Split.Trace G}
theorem filterMap_inj {f : α → Option β} {a b : α} {y : β} (ea : f a = some y) (eb : f b = some y) : ∀ {l : List α}, (l.filterMap f).Nodup → a ∈ l → b ∈ l → a = b
  | x :: l, n, ma, mb => by
    have tail : (l.filterMap f).Nodup := n.sublist ((List.sublist_cons_self x l).filterMap f)
    have head {u v : α} (eu : f u = some y) (ev : f v = some y) (e : u = x) (mv : v ∈ l) : False := by
      rw [← e, List.filterMap_cons_some eu] at n
      exact (List.nodup_cons.1 n).1 (List.mem_filterMap.2 ⟨v, mv, ev⟩)
    rcases List.mem_cons.1 ma with a₁ | a₁ <;> rcases List.mem_cons.1 mb with b₁ | b₁
    exacts [a₁.trans b₁.symm, (head ea eb a₁ b₁).elim, (head eb ea b₁ a₁).elim, filterMap_inj ea eb tail a₁ b₁]
/-- Two processes of one party whose first steps carry one identifier. -/
theorem born_twice {p p' a a' rid} (ne : p ≠ p') (u : Born j p z) (u' : Born j p' z) (ha : proc z j p = some a) (ha' : proc z j p' = some a')
    (d : a.depth ≠ 0) (d' : a'.depth ≠ 0) (r : a.rid = rid) (r' : a'.rid = rid) : ¬ (ages z.1.log j rid).Nodup := fun n => by
  obtain ⟨_, e, u⟩ := u; obtain ⟨_, e', u'⟩ := u'
  cases ha.symm.trans e; cases ha'.symm.trans e'
  obtain ⟨-, run, x, y, notes, m⟩ := u.resolve_left fun v => d v.1
  obtain ⟨-, run', x', y', notes', m'⟩ := u'.resolve_left fun v => d' v.1
  have := filterMap_inj (y := 0) (by simp [r]) (by simp [r']) n m m'
  injection this with _ _ e
  injection e with e
  injection e with e
  exact ne e
theorem Near.deep {rid salt r o κ a} (u : Near t j rid salt r o κ a) : a.depth ≠ 0 := by
  obtain ⟨-, -, -, -, b, hb, -⟩ := u
  rw [Proc.depth, if_pos (by rw [Option.mem_def.1 hb]; rfl)]; omega
def taskOf : Outcome G → Task G | .load t .. => t | .phase t .. => t
/-- The entry holds the least attempt of its batch. -/
def Least (q : Party G → Desk G V) : Outcome G → Prop
  | .load .. => False
  | .phase t c _ _ ts .. => ∃ τ ∈ ts, firstLive q t c = some τ
theorem parted (hG : G.Ok) (b : Base w z) (bud : Budget z.1.log) {x y : Label G} (u : Parted x y) (px : Placed w z L x) (py : Placed w z L y)
    (lx : Least (fun i => (z.1.state i).2) x.1) (ly : Least (fun i => (z.1.state i).2) y.1) : x.2.1 ≠ y.2.1 ∧ (taskOf x.1, x.2.2.1) ≠ (taskOf y.1, y.2.2.1) := by
  obtain ⟨e, no, rid, salt⟩ := x; obtain ⟨e', no', rid', salt'⟩ := y
  cases e; · exact lx.elim
  cases e'; · exact ly.elim
  rename_i t c p part ts msg got t' c' p' part' ts' msg' got'
  rcases u with ⟨rfl, rfl, dis⟩ | ⟨ne, apart⟩
  · obtain ⟨τ, m, e⟩ := lx; obtain ⟨τ', m', e'⟩ := ly
    cases e.symm.trans e'
    exact (dis m m').elim
  refine ⟨ne, fun e => ?_⟩
  obtain ⟨rfl, rfl⟩ : t = t' ∧ rid = rid' := Prod.mk.inj e
  obtain ⟨-, ok, -, -, -, κ, th, r, o, -, -, all⟩ := px
  obtain ⟨-, -, -, -, -, κ', th', r', o', -, -, all'⟩ := py
  obtain ⟨i, hi, -⟩ := head_honest hG ok
  obtain ⟨⟨_, e₀, born⟩, a, ha, near, -⟩ := all i hi
  cases ha.symm.trans e₀
  obtain ⟨-, run, x, y, notes, ev⟩ := born.resolve_left fun v => near.deep v.1
  obtain ⟨g, mg, honest, line⟩ := bud _ _ _ _ _ _ _ _ ev
  rw [near.1] at mg; rw [near.2.1] at line
  have hg : g ∈ t.signers \ G.corrupt := mem_sdiff.2 ⟨mg, fun u => honest ((b.bad g).2 u)⟩
  obtain ⟨b₁, a₁, h₁, n₁, -⟩ := all g hg
  obtain ⟨b₂, a₂, h₂, n₂, -⟩ := all' g hg
  exact born_twice (apart g (by rwa [inter_self])) b₁ b₂ h₁ h₂ n₁.deep n₂.deep n₁.2.1 n₂.2.1 line
section
attribute [local irreducible] Hop.eval
theorem hit_of (hG : G.Ok) {msg} {x : Label G} (px : Placed w z L x) (rt : Right w z x.1) (miss : eval (ora w) (x.1.misses (fun i => (z.1.state i).2) msg)) :
    Least (fun i => (z.1.state i).2) x.1 ∧ (∃ y ∈ L, y.1.h.no = x.2.1 ∧ y.1.h.rid = x.2.2.1 ∧ y.2 = x.2.2.2) ∧ eval (ora w) (x.1.fails (fun i => (z.1.state i).2) msg) ∧
      x.1.Tags w.pub.1 (fun i => (z.1.state i).2) (taskOf x.1) x.2.2.1 x.2.2.2 := by
  have seat := px.seated hG
  obtain ⟨e, no, rid, salt⟩ := x
  cases e; · exact (Eq.mp (eval_pure _ False) miss).elim
  rename_i t c p part ts m got
  obtain ⟨o, own, ⟨rfl, -⟩, -, -, -, im⟩ := rt
  obtain ⟨bt, -, -, shot, -, κ, th, r, o', -, -, all⟩ := px
  dsimp only at miss ⊢
  rw [misses_eq] at miss
  rw [fails_eq]
  rcases e : firstLive (fun i => (z.1.state i).2) t c with _ | τ
  · rw [e] at miss; exact (Eq.mp (eval_pure _ False) miss).elim
  rw [e, Option.elim_some, eval_map] at miss
  obtain ⟨rfl, rd, mem, no⟩ := miss
  refine ⟨⟨τ, mem, e⟩, shot, ?_, rfl, bt, seat.1, rd, fun j hj a ha => ?_⟩
  · rw [Option.elim_some, ← seat.2.2.2 rd τ (seat.2.1 τ mem), own.whole]
    exact miss_of (List.mem_range.1 (List.mem_of_find?_eq_some e)) mem im no
  · obtain ⟨-, a', ha', near, -⟩ := all j hj
    cases (show proc z j (c j) = some a from ha).symm.trans ha'
    exact ⟨near.2.1, near.2.2.2.1⟩
end
theorem pairwise_ne {R : α → α → Prop} (sy : ∀ a b, R a b → R b a) {l : List α} (u : l.Pairwise R) : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  induction u with
  | nil => nofun
  | cons h _ ih =>
    intro a ma b mb ne
    rcases List.mem_cons.1 ma with a₁ | a₁ <;> rcases List.mem_cons.1 mb with b₁ | b₁
    exacts [(ne (a₁.trans b₁.symm)).elim, a₁ ▸ h b b₁, b₁ ▸ sy _ _ (h a a₁), ih a a₁ b b₁ ne]
theorem labels_of (hG : G.Ok) (b : Base w z) (bud : Budget z.1.log) {n log msg k} {s : Salts n} (salts : ∀ x ∈ L, x.2 = s.at x.1.h.no x.1.h.rid)
    (rt : ∀ e ∈ log, Right w z e) (u : Seated w z L n log) (many : k ≤ log.countP fun e => decide (eval (ora w) (e.misses (fun i => (z.1.state i).2) msg))) :
    ((L.map fun x => (x.1.h.no, x.1.h.rid)).map (·.1)).Nodup ∧ ∃ I ∈ powersetCard k (range (n - 1)), ∃ (v : ℕ → Task G) (rid : ℕ → Dig), Set.InjOn (fun i => (v i, rid i)) I ∧
      ∀ i ∈ I, (i, rid i) ∈ L.map (fun x => (x.1.h.no, x.1.h.rid)) ∧ ∃ e ∈ log, eval (ora w) (e.fails (fun i => (z.1.state i).2) msg) ∧
        e.Tags w.pub.1 (fun i => (z.1.state i).2) (v i) (rid i) (s.at i (rid i)) := by
  obtain ⟨nos, -, l, rfl, all, pw, low⟩ := u
  refine ⟨by rw [List.map_map]; exact (show L.map _ = _ from nos) ▸ List.nodup_reverse.2 List.nodup_range, ?_⟩
  set l' := l.filter fun x => decide (eval (ora w) (x.1.misses (fun i => (z.1.state i).2) msg))
  have hit (x) (hx : x ∈ l') := hit_of hG (all x (List.mem_filter.1 hx).1) (rt _ (List.mem_map_of_mem (List.mem_filter.1 hx).1)) (of_decide_eq_true (List.mem_filter.1 hx).2)
  have pw' : l'.Pairwise fun x y => x.2.1 ≠ y.2.1 ∧ (taskOf x.1, x.2.2.1) ≠ (taskOf y.1, y.2.2.1) :=
    (pw.filter _).imp_of_mem fun hx hy u => parted hG b bud u (all _ (List.mem_filter.1 hx).1) (all _ (List.mem_filter.1 hy).1) (hit _ hx).1 (hit _ hy).1
  have nd : (l'.map (·.2.1)).Nodup := List.pairwise_map.2 (pw'.imp (·.1))
  obtain ⟨I, sub, card⟩ := exists_subset_card_eq (s := (l'.map (·.2.1)).toFinset) (n := k) (by
    rw [List.toFinset_card_of_nodup nd, List.length_map, ← List.countP_eq_length_filter]
    rwa [List.countP_map] at many)
  have one (i) (hi : i ∈ I) : ∃ x ∈ l', x.2.1 = i := by simpa using sub hi
  have : Nonempty (Label G) := ⟨(.load (.keygen 0) 0 ⟨0, 0, 0, 0, 0⟩ none, 0, 0, 0)⟩
  choose! x mx ex using one
  refine ⟨I, mem_powersetCard.2 ⟨fun i hi => mem_range.2 ?_, card⟩, fun i => taskOf (x i).1, fun i => (x i).2.2.1, fun i hi i' hi' e => by_contra fun ne => ?_, fun i hi => ?_⟩
  · have := low _ (List.mem_filter.1 (mx i hi)).1 (by have := (hit _ (mx i hi)).1; revert this; cases (x i).1; exacts [id, fun _ => trivial])
    have := ex i hi
    omega
  · exact (pairwise_ne (fun _ _ u => ⟨u.1.symm, u.2.symm⟩) pw' _ (mx i hi) _ (mx i' hi') fun v => ne (by rw [← ex i hi, v, ex i' hi'])).2 e
  · obtain ⟨-, ⟨y, my, e₁, e₂, e₃⟩, fails, tags⟩ := hit _ (mx i hi)
    refine ⟨List.mem_map.2 ⟨y, my, by rw [e₁, e₂, ex i hi]⟩, _, List.mem_map_of_mem (List.mem_filter.1 (mx i hi)).1, fails, ?_⟩
    rwa [← e₃, salts y my, e₁, e₂, ex i hi] at tags
theorem play_map (f : α → β) (A : Threshold.Adversary (layered D) α) :
    (model D).play G.corrupt (fun z => f <$> A z) = (fun r => (f r.1, r.2)) <$> (model D).play G.corrupt A := by
  simp only [Model.play, Common.serve_map, _root_.map_bind]
/-- If at each table a win shows a clash or the goal E, it costs E and two collisions. -/
theorem split_goal (hG : G.Ok) {A : Threshold.Adversary (layered D) α} (rd : α → List (Read G)) {M} {v : Gains} (gr : Grows v)
    (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M)
    (tally : ∀ z, Tally (!·.isOracle) G.n (A z) 0 fun y k => (rd y).length ≤ k) (W E : Goal (layered D) α) (still : ∀ y g, NoDraw (W y g)) (still' : ∀ y g, NoDraw (E y g))
    (h : ∀ o : Table G, ∀ y ∈ (fixed o ((model D).play G.corrupt A)).support, eval o (W y.1 y.2) →
      (∃ x ∈ rd y.1, x.Clash o fun i => (y.2.state i).1.2.1) ∨ eval o (E y.1 y.2)) :
    advOf W A ≤ advOf E A + (v.collide 1 (Sealed.own G M) (1 / 2 ^ 384) + v.collide 1 (Sealed.own G M) (1 / 2 ^ 512)) := by
  have := countable_oracle (G := G)
  have hM' : Common.Sends Threshold.Move.isOracle (fun z => (fun y => (y, rd y)) <$> A z) M := fun z => Law.calls_map.2 (hM z)
  have cl (b) := clash_le hG b gr (Shared.Gauss.Tidy.bounds_map' (fun y => (y, rd y)) hv hM) hM' le_rfl fun z => Tally.bind (tally z) fun _ _ u => u
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (cl false) (cl true)))
  simp only [advOf, adv_eq', Hop.chance_on, play_eq, play_map, bind_map_left]
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩⟩) ?_
  refine three _ _ _ _ _ fun o => ?_
  simp only [Hop.fixed_bind, PMF.bind_apply, ← ENNReal.tsum_add, ← mul_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases m : y ∈ (fixed o ((model D).play G.corrupt A)).support
  swap; · rw [(PMF.apply_eq_zero_iff _ _).2 m, zero_mul, zero_mul]
  refine mul_le_mul_right ?_ _
  rw [Hop.fixed_eval o (Hop.noDraw_map _ (still _ _)), Hop.fixed_eval o (Hop.noDraw_map _ (still' _ _)), eval_map, eval_map]
  by_cases w : eval o (W y.1 y.2)
  swap; · exact le_of_eq_of_le (by simp [w]) zero_le
  refine (PMF.coe_le_one _ _).trans ?_
  rcases h o y m w with ⟨x, mx, u⟩ | u
  · obtain ⟨b, e⟩ := test_true o _ u
    obtain ⟨r, e', u⟩ := any_true o (test_sure o (fun i => (y.2.state i).1.2.1) b) (rd y.1)
    cases u x mx e
    cases b <;> rw [e', PMF.pure_apply_self]
    exacts [le_add_left le_self_add, le_add_left le_add_self]
  · exact le_add_right (le_of_eq (by simp [u]))
theorem tally_salted (B : Cheaters D) (n s z) : Tally (!·.isOracle) G.n (B.salted dec n s z) 0 fun y k => y.1.2.length ≤ k := by
  have life : Owes (whole' (D := D) dec z.1.1 n) 0 0 := (owes_ask _).bind fun a => Owes.bind (b := 0) ⟨fun h k e l => by
    have := (owes_lifetime (D := D) dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {}).out h k e l
    rw [lifetime_eq] at this
    exact Tally.unmap (f := fun y : _ × Held G => (Prod.fst y.1, y.2)) this⟩ fun _ => .ret _
  rw [salted_eq]
  refine Tally.bind (Tally.serve (P := fun (r : _ × Held G) k => r.2.read.length ≤ k) (c := sends) (fun _ _ _ u l => u.trans l) (fun x s k => ?_)
    ((life.out {} 0 0 le_rfl).mono fun _ _ u => u) le_rfl _) fun _ _ u => u
  rcases x with x | x
  · exact fun _ => le_rfl
  · exact (Tally.grows _ k).mono fun _ _ u => by simpa [sends] using u
theorem logSeated : LogSeated := fun G V D dec B n _ _ hG reads gr hv hM =>
  clash_by hG gr hv hM (tally_kept B n) _ (fun _ _ => trivial) fun o y m ⟨e, he, bad⟩ => by
    obtain ⟨w, tr, L, rfl, b, u⟩ := ends_kept hG reads B n o y m
    refine u.resolve_right fun u => bad ?_
    rw [show y.2.log.pub = w.pub from b.pub]
    exact u.2.out hG e he
theorem labels : Labels := fun G V D dec B n s msg k _ _ hG reads gr hv hM =>
  split_goal hG (fun y => y.1.2) gr hv hM (tally_salted B n s) _ _
    (fun _ _ => Hop.noDraw_map _ (Hop.noDraw_via (noDraw_mapM (noDraw_misses _ _) _) fun _ _ => trivial))
    (fun _ _ => Hop.noDraw_map _ (Hop.noDraw_via (noDraw_mapM (fun e => Hop.noDraw_map _ (noDraw_fails _ _ e)) _) fun _ _ => trivial)) fun o y m win => by
    obtain ⟨w, tr, L, rfl, b, asked, salts, u⟩ := ends_salted hG reads B n s o y m
    refine u.imp_right fun u => ?_
    rw [missGoal, eval_map, eval_via, Seen.eval_mapM, List.countP_map] at win
    obtain ⟨nd, I, mI, v, rid, inj, all⟩ := labels_of (z := (y.2, tr)) hG b win.2 salts u.1 u.2 win.1
    rw [labelled, eval_map, eval_via, Seen.eval_mapM, asked, show y.2.log.pub = w.pub from b.pub]
    refine ⟨win.2, nd, I, mI, v, rid, inj, fun i hi => ⟨(all i hi).1, ?_⟩⟩
    obtain ⟨e, he, fails, tags⟩ := (all i hi).2
    exact ⟨_, List.mem_map_of_mem he, by rw [eval_map]; exact ⟨fails, tags⟩⟩
end MoulinMajority.Sealed.Identify.Sure
