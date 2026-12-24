import Refine.SeedEngineFirm.Proof.Honest.Batch.Mirrors
/-! # Honest batches: the two parts add up -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Parts
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem operand_bit local_bit)
open Refine.SeedEngineFirm.Proof.Safe (batch_of flows moves mem_moves has_public public_in link_ok now_eq no_second bang_set bang_sub)
open Rows (linear_congr add_left allDrawn_eq drawnAt halts_loop Fed coefficient_lt formed_eq formable_fed)
variable {aes : Cipher} {k : keys.Keys} {P : Plan} {c j w : ℕ} {y m : Mem} {v : Vec} {x : Member} {g h : Glass}

open Rows (heldAs heldAs_plain held_has mirror_has has_zero has_assoc linear_add bent_heldAs)

theorem unkept (hP : Mirrored P) (e : (node P w).op ≠ .Shown) : keptAs P w = none :=
  Option.eq_none_iff_forall_not_mem.2 fun a ha => e (hP.kept w a ha).2.1
theorem Traced.of_drawn (hP : Mirrored P) (T : Traced P j y c m w v) (d : SeedEngineFirm.IsDrawn P w) : v = y.points w := by
  obtain ⟨_, _, e⟩ := d
  cases T with
  | drawn => rfl
  | kept q => simp [unkept hP (w := w) (by simp [e])] at q
  | sum _ q => simp [e, Local] at q
  | set q | given q => simp [e] at q
theorem Traced.of_kept (hP : Mirrored P) (T : Traced P j y c m w v) {p a} (e : keptAs P w = some (p, a)) :
    ∃ u, Traced P j y c m a u ∧ v = u.add (Check.shownAt P m p) := by
  have s := (hP.kept w _ e).2.1
  cases T with
  | drawn q => obtain ⟨_, _, q⟩ := q; simp [s] at q
  | kept q _ r _ _ _ T => cases e.symm.trans q; exact ⟨_, T, by rw [Check.shownAt, r]; rfl⟩
  | sum _ q => simp [s, Local] at q
  | set q | given q => simp [s] at q
theorem held_word {M} (A : IsMirror M g) (hw : w < g.plan.nodes.val.length) (t : (g.mem.points w).There) {n} (e : (node g.plan w).ring = .Z n) :
    heldAs g.plan w = .L (Build.word (heldBits g.plan w)) ∧ (Build.word (heldBits g.plan w)).val = heldBits g.plan w ∧ 1 ≤ heldBits g.plan w := by
  simpa [bent_heldAs] using (held_has (Mirror.stands A) (hw.trans_eq Mirror.bent_len.symm) t).2 n (by simpa using e)
theorem add_zeroAt {M} (A : IsMirror M g) (hw : w < g.plan.nodes.val.length) (t : (g.mem.points w).There) :
    (g.mem.points w).add (zeroAt g.plan w) = g.mem.points w := by
  refine Eq.trans (congrArg _ ?_) (has_zero (mirror_has A hw t))
  unfold zeroAt
  split
  · obtain ⟨a, b, -⟩ := held_word A hw t ‹_›
    simp only [a, Vec.zero]
    rw [b]
  · rename_i nz
    rw [heldAs_plain nz]
theorem adds (F : FirmOk x.plan) (hj : j < x.plan.terms.n.val) {s M M'} (X : Stands x.plan s x.mem) (G : Clear x j y g) (H : Clear x j y h)
    (sg : g.shadow = false) (sh : h.shadow = true) (A : IsMirror M g) (B : IsMirror M' h) (given : ∀ w < x.plan.nodes.val.length,
      (node x.plan w).op = .Given → Adds (g.mem.points w) (h.mem.points w) (x.mem.points w))
    (T : Traced x.plan j y c x.mem w v) (hw : w < x.plan.nodes.val.length) (tg : (g.mem.points w).There) (th : (h.mem.points w).There) :
    (g.mem.points w).add (h.mem.points w) = v := by
  have hP := firmMirrored_holds _ F
  have ha {w} (lt : w < x.plan.nodes.val.length) (t : (g.mem.points w).There) := G.plan ▸ mirror_has A (G.plan ▸ lt) t
  have hb {w} (lt : w < x.plan.nodes.val.length) (t : (h.mem.points w).There) := H.plan ▸ mirror_has B (H.plan ▸ lt) t
  have zero {w} (lt : w < x.plan.nodes.val.length) (t : (g.mem.points w).There) := G.plan ▸ add_zeroAt A (G.plan ▸ lt) t
  induction T with
  | drawn d =>
    have a := (G.made _ hw tg).drawn d
    have b := (H.made _ hw th).drawn d
    simp only [sg, sh, Bool.false_eq_true, if_false, if_true] at a b
    rw [b, zero hw tg, a.1]
  | @kept w p a u v e lt s _ t _ _ ih =>
    have q := (G.made _ hw tg).kept _ e
    have q' := (H.made _ hw th).kept _ e
    simp only [sg, sh, Bool.false_eq_true, if_false, if_true, Check.shownAt, s, Option.elim] at q q'
    obtain ⟨-, -, W, -, u', s', U⟩ := Mirror.kept_place hP.framed e
    cases s.symm.trans s'
    have r : heldAs x.plan a = (node x.plan w).ring := (heldAs_plain (W.2.1 ▸ (hP.kept w _ e).2.2)).trans W.2.1
    have tb := add_left (q'.2 ▸ th)
    have h1 := ha W.1 (q ▸ tg)
    have h2 := hb W.1 tb
    have h3 := ((X.publics.at U.1 U.2.2.2).has t).2
    rw [r, W.2.2] at h1 h2
    rw [U.2.1, U.2.2.1] at h3
    rw [q, q'.2, (H.publics _ U.1).1 (.inl sh) q'.1, ← has_assoc h1 h2 h3, ih W.1 (q ▸ tg) tb]
  | @set w U v e _ q =>
    have a := (G.made _ hw tg).set U e
    have b := (H.made _ hw th).set U e
    simp only [sg, sh, Bool.false_eq_true, if_false, if_true] at a b
    rw [b, zero hw tg, a.1]
    by_cases kn : Knows x.plan w j
    · have := G.values w U e (a.2 kn)
      rw [this, q (this ▸ a.2 kn)]
    · exact set_zero (F.nodes w hw) hj F.n_le e kn ..
  | @sum w Y l no lt _ pub ih =>
    obtain ⟨f, q⟩ := (G.made _ hw tg).sum l no
    obtain ⟨f', q'⟩ := (H.made _ hw th).sum l no
    simp only [sg, sh, Mirror.bent_node hw] at f f' q q'
    have op : operands (Mirror.bentNode false x.plan.publics.val.length (node x.plan w)).op = operands (node x.plan w).op :=
      Mirror.bent_node hw ▸ Mirror.bent_operands hw
    have N := hP.framed.nodes w hw
    have two := Mirror.twice hP
    rw [q, q', ← linear_congr (n := Mirror.bentNode true _ _) (u := h.mem.publics) (u' := x.mem.publics) (fun _ _ => rfl) fun p hp =>
      ((H.publics p (coefficient_lt N hp)).1 (.inl sh) (f'.2 p hp)).symm]
    refine linear_add N two l no (fun u hu => ?_) fun p hp => ?_
    · have lu := (lt u hu).1.trans hw
      have tu := f.1 u (op ▸ hu)
      exact ⟨ih u hu lu tu (f'.1 u hu), ha lu tu, hb lu (f'.1 u hu), fun n e =>
        let ⟨c1, c2, c3⟩ := G.plan ▸ held_word A (G.plan ▸ lu) tu (G.plan ▸ e); ⟨_, c1, c2.symm ▸ c3⟩⟩
    · have lp := coefficient_lt N hp
      refine ⟨fun e => e ▸ ((X.publics.at lp (not_picks (by simp [e]))).has (pub p hp).1).2, fun ⟨u, e⟩ => (G.publics p lp).2 sg (f.2 _ ?_),
        fun pk => (G.publics p lp).1 (.inr pk.1) (f.2 _ ?_)⟩
      · simp [Mirror.bentNode, bentOp, e, coefficients, Mirror.word_val (show p ≤ Usize.max by omega),
          Mirror.word_val (show p + x.plan.publics.val.length ≤ Usize.max by omega)]
      · obtain ⟨l, u, e, rfl⟩ : ∃ l u, (node x.plan w).op = .Pick l u ∧ u.val = p := by
          have N := N.2.2.2.2
          generalize (node x.plan w).op = o at N hp
          cases o <;> simp only [coefficients, List.mem_singleton, List.not_mem_nil] at hp <;> subst hp
          exacts [absurd pk N.2.2.1.2.2.2, absurd pk N.2.2.1.2.2.2, ⟨_, _, rfl, rfl⟩]
        simp [Mirror.bentNode, bentOp, e, coefficients]
  | given e _ _ t => exact given _ hw e tg th t
/-- What holds in all states of a batch. -/
theorem facts (W : Words64) (K : Either k) (h : Batched aes k x) (E : Entered x.plan) : FirmOk x.plan ∧ k.me.val < x.plan.terms.n.val ∧
    (∃ s, Stands x.plan s x.mem) ∧ Sound x.plan k.me.val (allDrawn aes x.plan k [x.rid]) (passes x) (heard x) x.mem := by
  have R := batched_reached K h
  have G := Safe.reached_good R
  obtain ⟨b, I⟩ := batched_inv K h
  obtain ⟨X, A, L⟩ := Rows.lawful aes
  obtain ⟨r, a⟩ := Safe.reached_acts (startsFirm Rows.below) growsFirm (takesFirm others Rows.below) (sendsFirm others Rows.below)
    (endsFirm Rows.below) opening W X A L R
  exact ⟨G.1.1, b.2.1 ▸ G.1.me_lt, ⟨_, a.store⟩, b.2.1 ▸ (I E).2⟩
theorem partsAdd : BatchPartsAdd := fun W aes k x g h K R E a b sg sh ⟨_, A⟩ ⟨_, B⟩ given w hw => by
  obtain ⟨F, hj, ⟨s, X⟩, S⟩ := facts W K R E
  have G := reflects_clear F hj X rfl a
  refine ⟨fun tg th t => ?_, fun d tg => ?_⟩
  · by_cases e : (node x.plan w).op = .Given
    exacts [given w hw e tg th t, adds F hj X G (reflects_clear F hj X rfl b) sg sh A B given (S.points w hw e t) hw tg th]
  · have q := (G.made w hw tg).drawn d
    simp only [sg, Bool.false_eq_true, if_false] at q
    obtain ⟨_, _, e⟩ := id d
    exact ⟨fun t => q.1.trans ((S.points w hw (by simp [e]) t).of_drawn (firmMirrored_holds _ F) d).symm, fun t => q.2.trans (S.values w hw d t).symm⟩

/-! ## Lanes -/
/-- Residues modulo q or p on count lanes. -/
def Laned (count : ℕ) (v : Vec) : Prop := (∃ l, v = .q l ∧ l.length = count) ∨ ∃ l, v = .ten l ∧ l.length = count
theorem lane_eq {α : Type} [Zero α] {l : List α} {i} (h : i < l.length) : (l.drop i).take 1 = [l.getD i 0] := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem _ _ h]; rfl
theorem patched_lane {C : ℕ → Prop} {count i} {new old : Vec} (L : Laned count new) (hi : i < count) (h : C i ∨ lanesOf i 1 old = lanesOf i 1 new) :
    lanesOf i 1 (patched C count new old) = lanesOf i 1 new := by
  have key {α : Type} [Zero α] {l o : List α} (e : l.length = count) (h : C i ∨ (o.drop i).take 1 = (l.drop i).take 1) :
      (((List.range count).map fun i => if C i then l.getD i 0 else o.getD i 0).drop i).take 1 = (l.drop i).take 1 := by
    rw [lane_eq (by simpa using hi), lane_eq (e ▸ hi), List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    split
    · rfl
    have h := h.resolve_left ‹_›
    have : i < o.length := by have := congrArg List.length h; simp at this; omega
    rwa [lane_eq this, lane_eq (e ▸ hi)] at h
  rcases L with ⟨l, rfl, e⟩ | ⟨l, rfl, e⟩
  · exact congrArg Vec.q (key e (h.imp_right fun h => by cases old <;> first | exact Vec.q.inj h | cases h))
  · exact congrArg Vec.ten (key e (h.imp_right fun h => by cases old <;> first | exact Vec.ten.inj h | cases h))
theorem probed_lanes (calls : List (List (ℕ × ℕ))) (g : Glass) (f : Mem → ℕ → Vec) (hf : f = (·.points) ∨ f = (·.values)) :
    let z := calls.foldl (·.probed · y) g
    z.plan = g.plan ∧ ((∀ i, (w, i) ∉ calls.flatten) → f z.mem w = f g.mem w) ∧ ∀ i < (node g.plan w).count.val, (w, i) ∈ calls.flatten →
      Laned (node g.plan w).count.val (f y (maskOr g.plan w)) → lanesOf i 1 (f z.mem w) = lanesOf i 1 (f y (maskOr g.plan w)) := by
  induction calls using List.reverseRecOn with
  | nil => exact ⟨rfl, fun _ => rfl, nofun⟩
  | append_singleton calls l ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.flatten_append, List.flatten_singleton, List.mem_append, not_or, forall_and]
    generalize List.foldl _ g calls = z at *
    have e : f (z.probed l y).mem w = if ∃ a, (w, a) ∈ l then patched (fun i => ∃ a b, (w, a) ∈ l ∧ (w, b) ∈ l ∧ a ≤ i ∧ i ≤ b ∧ b ≤ a + 16)
        (node g.plan w).count.val (f y (maskOr g.plan w)) (f z.mem w) else f z.mem w := by rcases hf with rfl | rfl <;> rw [← i1] <;> rfl
    refine ⟨i1, fun ⟨a, b⟩ => by rw [e, if_neg (not_exists.2 b), i2 a], fun i hi m L => ?_⟩
    rw [e]
    split
    · exact patched_lane L hi (m.symm.imp (fun m => ⟨i, i, m, m, le_rfl, le_rfl, by omega⟩) fun m => i3 i hi m L)
    · next n => exact i3 i hi (m.resolve_right fun m => n ⟨i, m⟩) L
theorem total_laned {rid G n a b f u} (r : n.ring = .Residue ∨ n.ring = .Short) : Laned n.count.val (Batch.total aes k rid G n a b f u) := by
  rcases r with r | r <;> simp [Laned, Batch.total, r]
theorem lane_add {count i} {a b : Vec} (L : Laned count a) : (lanesOf i 1 a).add (lanesOf i 1 b) = lanesOf i 1 (a.add b) := by
  rcases L with ⟨l, rfl, -⟩ | ⟨l, rfl, -⟩ <;> cases b <;> simp [lanesOf, Vec.add, List.take_zipWith, List.drop_zipWith]
theorem probedAdds : ProbedAdds := fun W aes k x g calls K R E e => by
  obtain ⟨F, hj, ⟨s, X⟩, S⟩ := facts W K R E
  have hP := firmMirrored_holds _ F
  have a {w} := e ▸ (probed_lanes (y := allDrawn aes x.plan k [x.rid]) (w := w) calls g _ (.inl rfl)).2
  have b {w} := e ▸ (probed_lanes (y := allDrawn aes x.plan k [x.rid]) (w := w) calls g _ (.inr rfl)).2
  refine ⟨fun w n => ⟨a.1 n, b.1 n⟩, fun w i m hw hi r d => ?_⟩
  obtain ⟨lu, ru, cu⟩ : IsWire x.plan (maskOr x.plan w) (node x.plan w).ring (node x.plan w).count.val := by
    unfold maskOr
    cases q : keptAs x.plan w
    exacts [⟨hw, rfl, rfl⟩, (Mirror.kept_place hP.framed q).2.2.1]
  obtain ⟨G, n, o⟩ := id d
  have L : Laned (node x.plan w).count.val ((allDrawn aes x.plan k [x.rid]).points (maskOr x.plan w)) := by
    rw [allDrawn_eq o, ← cu]; exact total_laned (ru ▸ r)
  refine ⟨fun h Rh sh ⟨M, B⟩ th t => ?_, fun d' => ?_⟩
  · have H := reflects_clear F hj X rfl Rh
    have z (t : (h.mem.points (maskOr x.plan w)).There) : h.mem.points (maskOr x.plan w) = .zero (node x.plan w).ring (node x.plan w).count.val := by
      have := (H.made _ lu t).drawn d
      rcases r with r | r <;> simpa [sh, zeroAt, ru, cu, r] using this
    have Y : ((allDrawn aes x.plan k [x.rid]).points (maskOr x.plan w)).Has (node x.plan w).ring (node x.plan w).count.val := by
      rw [allDrawn_eq o, ← cu]
      rcases r with r | r <;> simp [drawnAt, Batch.total, ru, r, Vec.Has, Vec.qs, Vec.ss]
    rw [a.2 i hi m L, lane_add L]
    congr 1
    cases q : keptAs x.plan w with
    | none =>
      rw [show maskOr x.plan w = w by rw [maskOr, q]; rfl] at *
      rw [z th, has_zero Y, (S.points w hw (by simp [o]) t).of_drawn hP d]
    | some c =>
      rw [show maskOr x.plan w = c.2 by rw [maskOr, q]; rfl] at *
      obtain ⟨u, T, eu⟩ := (S.points w hw (by simp [(hP.kept w c q).2.1]) t).of_kept hP q
      obtain ⟨-, -, -, -, v, s, U⟩ := Mirror.kept_place hP.framed q
      have q' := (H.made w hw th).kept c q
      simp only [sh, if_true, Check.shownAt, s, Option.elim] at q' eu
      have e' := (H.publics _ U.1).1 (.inl sh) q'.1
      have h3 := ((X.publics.at U.1 U.2.2.2).has (e' ▸ q'.1)).2
      rw [U.2.1, U.2.2.1] at h3
      rw [eu, T.of_drawn hP d, q'.2, z (add_left (q'.2 ▸ th)), e', ← has_assoc Y (Vec.has_zero ..) h3, has_zero Y]
  · obtain ⟨G', n', o'⟩ := id d'
    have q : maskOr x.plan w = w := by rw [maskOr, unkept hP (by simp [o'])]; rfl
    refine ⟨fun t => by rw [a.2 i hi m L, q, (S.points w hw (by simp [o']) t).of_drawn hP d'], fun t => ?_⟩
    have v := S.values w hw d' t
    rw [b.2 i hi m ?_, q, v]
    rw [q]
    rw [v] at t
    simp only [allDrawn, drawnOn, o'] at t ⊢
    split at t
    exacts [by rw [if_pos ‹_›]; exact total_laned r, absurd rfl t]

end Refine.SeedEngineFirm.Honest.Parts
