import Refine.FrazilRobust.Proof.Safe.Plans.State
import Refine.FrazilRobust.Proof.Safe.Plans.Tally
import Refine.FrazilRobust.Proof.Safe.Plans.Reach
/-! # The engine takes a batch that breaks no rule -/
noncomputable section
namespace Refine.RobustPlans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region Line)
open Refine.SeedEngine.Batch.Build (word vec snoc most card)
open Refine.SeedEngineFirm (span)
open Refine.SeedEngineFirm.Builder (Built May Call)
open Refine.SeedEngineFirm.Builder (rings inSlot bySlot linesOf groups singles eights Single fewest counts stands standing openRound commitRound taking
  tallied onFirm)
open Refine.SeedEngine.Batch.Build (upto cuts Binary Makes)
open Refine.SeedEngine.Batch.Full (least)
open Refine.SeedEngineFirm (firmBits reach reachIn classOf)
variable {c : Program} {U : U32} {n : ℕ}

theorem need_of {p : Prop} (h : p) (c : Program) : Build.need c p = c := by rw [eq_true h, need_true]
theorem foldl_snoc {α : Type} (f : List α → α → α) (R : α → α → Prop) (h : ∀ d a, R a (f d a)) (l : List α) :
    List.Forall₂ R l (l.foldl (fun d a => d ++ [f d a]) []) := by
  induction l using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton l a ih => rw [List.foldl_append]; exact List.rel_append ih (.cons (h _ a) .nil)
theorem mem_right {α β : Type} {R : α → β → Prop} {l l'} (h : List.Forall₂ R l l') {b} (m : b ∈ l') : ∃ a ∈ l, R a b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  exact ⟨_, List.getElem_mem (h.length_eq ▸ hi), (List.forall₂_iff_get.1 h).2 i _ hi⟩
/-- The places of a round, once they are filed. -/
theorem filed_sum {P : Plan} {k r : ℕ} (e : P.rounds = Full.filed P k) (hk : k < 1000) (hl : P.steps.val.length < 2 ^ 31) (hr : r ∈ List.range' 1 (rounds P))
    (φ : Step → ℕ) : (∀ p ∈ places P r, step P p ∈ P.steps.val) ∧
      ((places P r).map fun p => φ (step P p)).sum = ((P.steps.val.filter (·.round.val = r)).map φ).sum := by
  have v : P.rounds.val = _ := (congrArg (·.val) e).trans (vec_val (by simp; omega))
  have len : rounds P = k := by simp [rounds, v]
  rw [len, List.mem_range'_1] at hr
  have q : places P r = (List.range P.steps.val.length).filter fun p => (step P p).round.val = r := by
    have l := List.length_filter_le (fun p => (step P p).round.val = r) (List.range P.steps.val.length)
    rw [places, v, getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range', show 1 + 1 * (r - 1) = r by omega,
      vec_val (by simp at l ⊢; omega), nats, List.map_map]
    conv_rhs => rw [← List.map_id (List.filter _ _)]
    exact List.map_congr_left fun p m => wval (by have := List.mem_range.1 (List.mem_of_mem_filter m); omega)
  refine ⟨fun p m => bang_mem (List.mem_range.1 (List.mem_of_mem_filter (q ▸ m))), ?_⟩
  rw [q, sum_filter, sum_filter]
  congr 1
  exact List.ext_getElem (by simp) fun i a b => by simp [step, show i < P.steps.val.length by simpa using a]
/-- What a batch holds beside its lists. -/
def Batched (c : Program) (U : U32) : Prop := Valid c.plan.terms ∧ (c.plan.parties.wide = U ∧ c.plan.parties.narrow.val ≠ 0 ∧ Build.Within c.plan.parties.narrow U) ∧
  (c.plan.ties.val = [] ∧ c.plan.numbers.val = [] ∧ c.plan.factors.val = [] ∧ c.plan.link = none) ∧ c.wide = some 22#usize ∧
  ∃ F, c.plan.firm = some F ∧ F.bare.val = [] ∧ F.summed.val = []
theorem Batched.same {c'} (h : Batched c U) (e : shell c' = shell c) : Batched c' U := (e ▸ h : Batched (shell c') U)
abbrev Wholes (r : Ring) : Prop := r = .K ∨ r = .L 22#usize
/-- The plan has these wires, replies and places after those of c. -/
structure Ended (c : Program) (G : Plan) : Prop where
  nodes : ∃ ns, G.nodes.val = c.plan.nodes.val ++ ns ∧ ns.length ≤ 600 ∧ ∀ x ∈ ns, Wholes x.ring ∧ x.count.val ≤ 14
  steps : ∃ ss, G.steps.val = c.plan.steps.val ++ ss ∧ ss.length ≤ 300 ∧ ∀ s ∈ ss, Wholes s.ring ∧ s.count.val ≤ 14 ∧ s.also.val = [] ∧ ∀ k, s.kind ≠ .Cut k
  rest : Replies G ∧ firmBits G = 22 ∧ G.link = none ∧ ∀ R ∈ G.regions.val, R.stream = .Source ∨ R.stream = .Mask ∨ R.stream = .Blind

theorem finish_ok (h : St U c n) (B : Batched c U) (hn : n < 2 ^ 30) (some : c.plan.lines.val ≠ []) (wide : ∃ x ∈ c.plan.nodes.val, ∃ m, x.ring = .Z m)
    (bits : bitsOf c.plan.steps.val + 896 ≤ 2 ^ 26 ∧ 2 * wideOf c.plan.steps.val + 896 ≤ 2 ^ 22) :
    ∃ G, SeedEngineFirm.Builder.finish c = .some G ∧ Ended c G := by
  obtain ⟨V, pan, ⟨ties, nums, facs, link⟩, w22, F, hF, bare, summed⟩ := B
  obtain ⟨ok, ⟨⟨pre, U0, -⟩, fol, tal, -, run⟩, zone, -⟩ := h.ok
  have len := h.lengths; have sz := h.sizes; have t180 := h.top
  have kinds (s) (m : s ∈ c.plan.steps.val) : (∀ v, s.kind ≠ .Loose v) ∧ (∀ k, s.kind ≠ .Cut k) ∧ s.kind ≠ .Sum := by
    rcases (h.steps s m).1.kind.1 with e | e | ⟨_, e⟩ <;> simp [e]
  have heads (L) (m : L ∈ c.plan.lines.val) : L.ring = .Bit ∨ ∃ k, L.ring = .Z k := by
    obtain ⟨s, -, -, d⟩ := (h.lines L m).slot
    have a := (d _ (bang_mem (List.length_pos_iff.2 (h.lines L m).form.1))).1
    exact a.2.1 ▸ (h.node a.1).ring.imp_right fun ⟨k, e, _⟩ => ⟨k, e⟩
  have e1 : SeedEngineFirm.Builder.widened c = onFirm ({ · with wide := 22#usize }) c := by
    unfold SeedEngineFirm.Builder.widened
    rw [w22, if_neg fun z => let ⟨x, m, k, e⟩ := wide; (z x m k).1 e]
    refine need_of ⟨by decide, fun x m k => ?_, fun s m k e => ?_⟩ _
    · rcases (h.nodes x m).ring with e | ⟨j, e, l⟩ <;> simp [e]
      exact fun z => z ▸ l
    · rcases (h.steps s m).1.ring with z | ⟨_, -, -, a, b⟩
      exacts [by simp [z] at e, ⟨a, b, by simp [run]⟩]
  obtain ⟨A, hA, e2⟩ : ∃ A, (top c.plan ≤ A ∧ A ≤ 180) ∧ SeedEngineFirm.Builder.weigh (Build.opening (onFirm ({ · with wide := 22#usize }) c)) =
      { Build.opening (onFirm ({ · with wide := 22#usize }) c) with plan.weighed := word A } := by
    refine ⟨_, ⟨?_, max_le (max_le (by omega) ?_) (most_map fun L m => most_map fun w hw => ?_)⟩, need_of (fun L m => ?_) _⟩
    · exact le_max_of_le_left (le_max_of_le_right (most_map fun s m => le_most (List.mem_map_of_mem (List.mem_filter.2 ⟨m, decide_eq_true (kinds s m).1⟩))))
    · exact most_map fun s m => (h.steps s (List.mem_of_mem_filter m)).1.round
    · exact h.ready ((h.lines L (List.mem_of_mem_filter m)).reads hw)
    · have o := h.lines L (List.mem_of_mem_filter m)
      obtain ⟨s, a, -, d⟩ := o.slot
      have z := d _ (bang_mem (List.length_pos_iff.2 o.form.1))
      refine ⟨fun w hw => ⟨(d w hw).1.2.1.trans z.1.2.1.symm, UScalar.eq_of_val_eq ((d w hw).1.2.2.trans z.1.2.2.symm), .inr ?_,
        (d w hw).2.trans z.2.symm, (h.node (d w hw).1.1).plain.1⟩, fun i => ?_, by simp [o.form.2.1]⟩
      · rw [Build.wire, wval (by have := (d w hw).1.1; omega), a]; exact (d w hw).2
      · replace i : Build.Inner L.ring := z.1.2.1 ▸ i
        rcases heads L (List.mem_of_mem_filter m) with e | ⟨_, e⟩ <;> simp [e, Build.Inner] at i
  generalize hd : ({ Build.opening (onFirm ({ · with wide := 22#usize }) c) with plan.weighed := word A } : Program) = d at e2
  have own : d.plan.own_wires.val = c.plan.nodes.val.length := hd ▸ wval (n := c.plan.nodes.val.length) (by omega)
  have fb : firmBits d.plan = 22 := by rw [← hd]; simp [firmBits, Build.opening, onFirm, hF]
  have sm : SeedEngineFirm.summed d.plan = [] := by rw [← hd]; simp [SeedEngineFirm.summed, Build.opening, onFirm, hF, summed]
  have e3 : SeedEngineFirm.Builder.Searched d.plan := by
    rw [SeedEngineFirm.Builder.Searched, sm, own]
    subst hd
    refine ⟨fun s m => ⟨(kinds s m).1, (kinds s m).2.1⟩, fun L m i => ?_, facs, fun L m => (h.lines L m).form.2.1, fun w hw => ?_,
      fun i hi => absurd hi (by erw [ties]; simp), by simp, by simp, List.length_eq_zero_iff.2 (List.filter_eq_nil_iff.2 fun s m => by simpa using (kinds s m).2.2)⟩
    · simpa [i.2.1, i.2.2] using (h.lines L m).place.1
    · have o := h.node hw
      exact ⟨fun g => ⟨by erw [(o.given g).1]; simp [SeedEngineFirm.WholeRing, Full.Whole], (o.given g).2⟩, fun a e => (o.low a e).2,
        fun k e => ⟨fb, fun g => by cases (o.given g).1.symm.trans e; rfl⟩⟩
  obtain ⟨e, he, F', hF', tal', bare', wide'⟩ : ∃ e, onFirm ({ · with owners := vec (SeedEngineFirm.Builder.owners d.plan) }) d = e ∧
      ∃ F', e.plan.firm = .some F' ∧ F'.tallies.val = [] ∧ F'.bare.val = [] ∧ F'.wide = 22#usize ∧ F'.span = F.span :=
    ⟨_, rfl, { F with wide := 22#usize, owners := vec (SeedEngineFirm.Builder.owners d.plan) },
      by conv_lhs => rw [onFirm, show d.plan.firm = .some { F with wide := 22#usize } by rw [← hd]; simp only [onFirm, Build.opening, hF, Option.map_some]]
         rfl, by simpa [SeedEngineFirm.tallies, hF] using tal, bare, rfl, rfl⟩
  have same : e.plan = { c.plan with own_wires := e.plan.own_wires, weighed := word A, firm := e.plan.firm } ∧ e.wide = c.wide ∧ e.refused = false ∧ Zoned e := by
    rw [← he, ← hd]; exact ⟨rfl, rfl, ok, zone⟩
  have hl : ∀ i ∈ Full.everyLine d.plan, i < c.plan.lines.val.length := fun i m => by rw [← hd] at m; exact List.mem_range.1 m
  have tk (R) (m : R ∈ taking e.plan (Full.everyLine d.plan) (rings e)) : Wholes R.2.1 := by
    obtain ⟨a, b⟩ := List.mem_filter.1 m
    rcases ring_cases a with rfl | rfl | rfl | rfl
    · exact .inl rfl
    iterate 2
      rcases of_decide_eq_true b with b | ⟨i, b, -⟩
      · obtain ⟨i, z⟩ := List.exists_mem_of_ne_nil _ b
        obtain ⟨x, -, y⟩ := mem_linesOf.1 z
        rw [same.1] at y
        rcases heads _ (bang_mem (hl i x)) with q | ⟨_, q⟩ <;> erw [q] at y <;> simp [Likes, Binary] at y
      · rw [same.1] at b; simp [ties] at b
    · exact .inr (by rw [same.2.1, w22]; rfl)
  have t3 : (taking e.plan (Full.everyLine d.plan) (rings e)).length < 4 := List.length_filter_lt_length_iff_exists.2
    ⟨(.Residue, .F, 11), by simp [rings, Full.rings], fun z => by
      rcases tk _ (List.mem_filter.2 ⟨by simp [rings, Full.rings], z⟩) with q | q <;> cases q⟩
  obtain ⟨D, x, tests, a1, a2, a3, d1, d2, K, tl, e4⟩ := tallied_chk (c := e) (Q := Wholes) (T := top c.plan) (lines := Full.everyLine d.plan) (after := A) (S := 180)
    ⟨by rw [same.1]; have := V.2.2.1; have := V.2.2.2.2; dsimp only; omega, by rw [same.1]; simpa [pan.1, pre, U0, Build.Within] using pan.2⟩
    same.2.2 (by simp [SeedEngineFirm.tallies, hF', tal']) (by
      obtain ⟨L, m⟩ := List.exists_mem_of_ne_nil _ some
      obtain ⟨i, hi, rfl⟩ := bang_of m
      obtain ⟨s, a, b, -⟩ := (h.lines _ m).slot
      have z (R) (y : R ∈ rings e) (l : Likes (line c.plan i).ring R.1) : taking e.plan (Full.everyLine d.plan) (rings e) ≠ [] :=
        List.ne_nil_of_mem (List.mem_filter.2 ⟨y, decide_eq_true (.inl (List.ne_nil_of_mem (a := i) (mem_linesOf.2
          ⟨by rw [← hd]; exact List.mem_range.2 hi, by rw [same.1]; erw [a]; exact b, .inl (by rw [same.1]; exact l)⟩)))⟩)
      rcases heads _ m with q | ⟨_, q⟩
      exacts [z (.Bit, .K, 256) (by simp [rings, Full.rings]) (.inl q), z _ (List.mem_append_right _ (List.mem_singleton_self _)) (.inr ⟨⟨_, q⟩, _, rfl⟩)])
    tk hA.1 (fun R hR => (sizes_le (n := n) ⟨List.nodup_range, by rw [same.1]; exact hl⟩ hR (by rw [same.1]; exact fun L m => (h.lines L m).form.2.2.1) (by
      rw [same.1]
      refine (List.sum_le_sum fun L m => ?_).trans sz.2.2.2.2
      rw [(h.lines L m).form.2.1]; exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))).trans_lt (by omega))
    ⟨hA.2, fun i m => most_le fun y hy => by
      have o := h.lines _ (bang_mem (hl i m))
      rw [same.1] at hy
      rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
      · refine h.ready ?_
        erw [Full.lineWires, starWires, o.form.2.1, o.form.2.2.1, o.form.2.2.2] at hw
        simp only [nats, List.map_nil, Option.toList_none, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, Option.mem_toList] at hw
        exact hw.elim (fun z => o.reads (List.mem_append_left _ z)) fun ⟨y, z, q⟩ => q ▸ o.place.2.1 y z
      · exact (h.publics.1 _ (bang_mem (o.place.2.2 w (Option.mem_toList.1 hw)))).trans t180⟩ (by omega)
  obtain ⟨ns, us, ss, n1, n2, n3, ls, n4, n5, n6, n7⟩ := K.lists
  have xf : x.plan.firm = .some F' := (congrArg (·.plan.firm) K.same.1).trans hF'
  have xp : x.plan.terms = c.plan.terms ∧ x.plan.run = false ∧ x.plan.link = none := by
    have := K.same.1
    exact ⟨(congrArg (·.plan.terms) this).trans (by rw [shell, same.1]), (congrArg (·.plan.run) this).trans (by rw [shell, same.1]; exact run),
      (congrArg (·.plan.link) this).trans (by rw [shell, same.1]; exact link)⟩
  rw [same.1] at n1 n2 n3 n7
  dsimp only at n1 n2 n3 n7
  have e5 : SeedEngineFirm.Builder.closed c = SeedEngineFirm.Builder.ending (tallied (Full.everyLine d.plan) A e).2 := by
    unfold SeedEngineFirm.Builder.closed
    rw [e1]
    dsimp only
    rw [if_neg (by exact fun z => z ties), e2, need_of e3, he, show d.plan.weighed.val = A from hd ▸ wval (n := A) (by omega)]
  rw [e4] at e5
  generalize hy : onFirm _ { x with slot := e.slot } = y at e5
  have yp : y.plan = { x.plan with firm := .some { F' with tallies := snoc F'.tallies ⟨e.«name».1, vec tests, word D, a1, a2, a3⟩ } } ∧ y.refused = false := by
    rw [← hy]; exact ⟨by simp only [onFirm, xf, Option.map_some], K.ok.1⟩
  have yt : SeedEngineFirm.tallies y.plan = [⟨e.«name».1, vec tests, word D, a1, a2, a3⟩] := by
    rw [yp.1]; exact (snoc_val (v := F'.tallies) (by simp [tal'])).trans (by simp [tal'])
  have rv : SeedEngineFirm.lastReveal y.plan = D + 1 := by simp [SeedEngineFirm.lastReveal, yt, wval (n := D) (by omega), most]
  have pl : List.Forall₂ (fun H G : Region => G.stream = H.stream) y.plan.regions.val (Build.placed y.plan.regions.val) := by
    unfold Build.placed; apply foldl_snoc; exact fun _ _ => rfl
  have rl : x.plan.regions.val.length ≤ c.plan.regions.val.length + 300 := K.ok.2.2.trans (Nat.add_le_add (by rw [same.1]) (by omega))
  have fine : (SeedEngineFirm.Builder.ending y).refused = false := by
    refine need_ok.2 ⟨yp.2, ?_, by omega, ?_, ?_, fun k _ => most_map fun r hr => ?_⟩
    · show ∀ k ∈ SeedEngineFirm.tallies y.plan, _
      simp [yt, vec_val (l := tests) (by omega)]; omega
    · rw [rv, yp.1, n1]
      exact List.forall_mem_append.2 ⟨fun z m => by have := (h.nodes z m).plain.2; omega, fun z m => by have := (n4 z m).2.1; omega⟩
    · rw [rv, yp.1, n2]
      exact List.forall_mem_append.2 ⟨fun z m => by have := h.publics.1 z m; omega, fun z m => by have := n5 z m; omega⟩
    generalize hP : ({ y.plan with regions := vec (Build.placed y.plan.regions.val), rounds := Full.filed y.plan (SeedEngineFirm.lastReveal y.plan) } : Plan) = P at hr ⊢
    have ps : P.steps.val = c.plan.steps.val ++ ss := by rw [← hP, yp.1]; exact n3
    obtain ⟨f1, f2⟩ := filed_sum (P := P) (k := SeedEngineFirm.lastReveal y.plan) (hP ▸ rfl) (by omega) (by rw [ps]; simp; omega) hr (weightAt k)
    have dg : deg P = degreeOf c.plan.terms := by rw [← hP, yp.1, ← xp.1]; rfl
    refine (reachIn_le (by rw [dg, degreeOf, degree]; split_ifs <;> omega) (by rw [← hP, yp.1]; exact xp.2.1)
      (by rw [← hP, yp.1]; simp [SeedEngineFirm.IsBare, bare', nats]) (fun p m => ?_) k).trans ?_
    · have sp : span P = span c.plan := by rw [← hP, yp.1]; simp [span, hF, wide'.2]
      rcases List.mem_append.1 (ps ▸ f1 p m) with z | z
      · exact ⟨(h.steps _ z).1.ring.imp_right fun ⟨j, a, b, _⟩ => .inr (.inl ⟨j, a, b⟩), (kinds _ z).2.1, sp ▸ (h.steps _ z).1.packed⟩
      · obtain ⟨a, -, -, b, q⟩ := n6 _ z
        exact ⟨.inr (a.imp_right .inr), by rcases q with q | q <;> simp [q.1], by simp [b.2.1]⟩
    rw [f2, ps, List.filter_append, List.map_append, List.sum_append]
    by_cases z : r ≤ top c.plan
    · rw [(List.filter_eq_nil_iff (l := ss)).2 fun s m => by have := (n6 s m).2.1.1; simp; omega]
      have : (c.plan.steps.val.map (weightAt k)).sum ≤ if k = 0 then bitsOf c.plan.steps.val else 2 * wideOf c.plan.steps.val := by
        split <;> simp only [bitsOf, wideOf, ← List.sum_map_mul_left] <;> refine List.sum_le_sum fun s m => ?_ <;>
          rcases (h.steps s m).1.ring with q | ⟨_, q, -⟩ <;> simp [weightAt, q, classOf, *] <;> split <;> omega
      have := (sum_filter_le _ (·.round.val = r) _).trans this
      unfold SeedEngineFirm.streamEnd
      split_ifs at this ⊢ <;> simp <;> omega
    · rw [(List.filter_eq_nil_iff (l := c.plan.steps.val)).2 fun s m => by have := le_most (List.mem_map_of_mem (f := (·.round.val)) m); unfold top at z; simp; omega]
      have : (ss.map (weightAt k)).sum ≤ ss.length * 7168 := by
        refine (List.sum_le_card_nsmul _ 7168 fun _ m => ?_).trans (by simp)
        obtain ⟨s, m', rfl⟩ := List.mem_map.1 m
        obtain ⟨q, -, b, -⟩ := n6 s m'
        rcases q with q | q <;> simp only [weightAt, q] <;> split <;> omega
      have := (sum_filter_le _ (·.round.val = r) _).trans this
      unfold SeedEngineFirm.streamEnd
      split <;> simp <;> omega
  refine ⟨(SeedEngineFirm.Builder.ending y).plan, by
    rw [SeedEngineFirm.Builder.finish, e5, if_pos ⟨ok, run, by simp [Full.Tests, Full.Deals, ties, nums], by simp [Full.Tests, Full.Deals, ties, nums],
      fun s m a ha w q => ((h.steps s m).2 a ha).2 w q |>.2, fine⟩], ?_⟩
  have g1 : (SeedEngineFirm.Builder.ending y).plan.steps.val = _ := (congrArg (·.steps.val) yp.1).trans n3
  refine ⟨⟨ns, (congrArg (·.nodes.val) yp.1).trans n1, by omega, fun z m => ⟨(n4 z m).1, (n4 z m).2.2.1⟩⟩,
    ⟨ss, g1, by omega, fun s m => ⟨(n6 s m).1, (n6 s m).2.2.1, (n6 s m).2.2.2.1.2.2.2, by rcases (n6 s m).2.2.2.2 with q | q <;> simp [q.1]⟩⟩, fun u hu => ?_,
    (congrArg firmBits yp.1).trans (congrArg (·.val) wide'.1), (congrArg (·.link) yp.1).trans xp.2.2, fun R m => ?_⟩
  · rw [g1]
    by_cases z : u < c.plan.publics.val.length
    · exact (h.publics.2 u z).imp fun _ q => ⟨List.mem_append_left _ q.1, q.2⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 z)
      erw [(congrArg (·.publics.val) yp.1).trans n2] at hu
      exact (n7 i (by simpa using hu)).imp fun _ q => ⟨List.mem_append_right _ q.1, q.2⟩
  · erw [vec_val (by erw [← pl.length_eq, yp.1]; dsimp only; omega)] at m
    obtain ⟨H, a, b⟩ := mem_right pl m
    rw [yp.1] at a
    rcases (K.ok.2.1 H a).2.2.2 with q | q | ⟨q, -⟩ <;> simp [b, q]

end Refine.RobustPlans
