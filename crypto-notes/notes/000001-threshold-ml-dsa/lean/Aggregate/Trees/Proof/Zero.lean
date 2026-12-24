import Aggregate.Built.Proof.Three
import Aggregate.Circuit.Proof.Fidelity.OneMessageInner
import Aggregate.High.Proof.Parts
import Aggregate.Inner.Proof.OneMessageGame.Top
import Aggregate.Inner.Proof.Verifier.TopMore
import Aggregate.Trees.Proof.Bounds
import Aggregate.Trees.Proof.Fold
import Aggregate.Trees.Proof.Good
import Aggregate.Trees.Statement.Zero
open Aggregate.Iop.ClaimFold Aggregate.Iop.Events Aggregate.Iop.Fidelity.OneMessage Aggregate.Iop.Fidelity.OneMessagePinned Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.InnerGame Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Fidelity Aggregate.Iop.OneMessageInner Aggregate.Iop.OneMessageWalk Compressed

/-! # The game at depth 0 on records: proofs -/

noncomputable section
namespace Aggregate.Tree
open Classical Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Tree.Rec Aggregate.Descent Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Fidelity.Shown (sorts input index Agrees wide input_val label)
open Aggregate.Iop.Fidelity.Built (asked cell chainOf indexDig rowsOf agrees_asked)
open Aggregate.Iop.Fidelity.PinsTie (Row doms)
open Aggregate.Iop.Fidelity.OneMessagePinned (rekey made)
open Aggregate.Iop.Fields (K E4)

/-! ## The inner game -/

theorem row_facts {c : Size} (hc : c ∈ Tree.Rec.sizes) : rowOf c ∈ PinsTie.classes ∧ c.inner = (rekey (rowOf c) c.inner.vk).c ∧
    c.inner.vk.length = 7 ∧ (∀ a ∈ c.inner.vk, a < 2 ^ 64) ∧ (rowOf c).c.n = c.ln ∧ (rowOf c).pins.n = c.ln ∧
    (∀ x ∈ PinsTie.classes, x.c.n = c.ln → x = rowOf c) ∧ max 19 (c.ln + 9) = 19 ∧ 2 ^ c.ln / 64 * 64 = 2 ^ c.ln := by
  simp only [Tree.Rec.sizes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · refine ⟨.head _, rfl, rfl, by decide, rfl, rfl, fun x hx e => ?_, rfl, by decide⟩
    rcases PinsTie.mem_classes hx with rfl | rfl | rfl <;> first | rfl | cases e
  all_goals
    refine ⟨.tail _ (.head _), rfl, rfl, by decide, rfl, rfl, fun x hx e => ?_, rfl, by decide⟩
    rcases PinsTie.mem_classes hx with rfl | rfl | rfl <;> first | rfl | cases e

/-- The one system of a size, on the entries of a list. -/
abbrev sysAt (c : Size) (L : Tie.Terms) : OneMessage.System Pinned.Rest :=
  made 0 ⟨(rekey (rowOf c) c.inner.vk).c, 0, 1, 0, stack⟩ (rekey (rowOf c) c.inner.vk) L

theorem fair_at {c : Size} (hc : c ∈ Tree.Rec.sizes) : Fair doms (kindOf c) := by
  obtain ⟨a, e, l, -⟩ := row_facts hc
  unfold kindOf; rw [e]; exact fair_key a l

theorem rules_with {L : OneMessageInner.Reader sorts (List (List K)) (Fin 224 → K)} [Fintype sorts.Val]
    (hU : WalkGame.Uniform (Shown.base doms) L.stream nums) (hL : L.Ok (Shown.base doms)) :
    Oracle.Rules (OneMessageWalk.game (counting L) nums.κ (Shown.base doms)) nums := by
  let R := OneMessageInner.reading L
  refine wide_rules sorts _ _ _ (counting L) (Shown.base doms)
    nums (by norm_num [nums, FoldGame.tableOne]) hU fun st hst => ?_
  obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 hst
  obtain ⟨hreg, hleaf, hnode, hall⟩ := hL
  obtain ⟨hP, hM, hq⟩ := hall st h hh
  have hs := inner_shape
  have etrees : (counting L).trees st = trees L.labels (OneMessageInner.wide h [] 0) := by simp [counting, OneMessageInner.reading, hh]
  have erounds : (counting L).rounds st = innerRounds (OneMessageInner.wide h [] 0) := by simp [counting, OneMessageInner.reading, hh]
  obtain ⟨-, -, -, -, hnum, hlater⟩ := hs.1 sorts sorts.Ws L.wd L.e4 L.labels (OneMessageInner.wide h [] 0) hP
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnum
  rw [etrees, erounds]
  refine ⟨fun j hj => ?_, ?_, ?_, fun r => ?_, fun t ht' => ?_, fun ρ ρ' h1 h2 _ => ?_,
    hq.1, ?_, ?_, fun c₀ c₁ hf => ⟨?_, hf.2⟩, fun ws hd hnf => ?_⟩
  · interval_cases j <;> exact ⟨_, rfl, rfl⟩
  · show _ ≤ 911
    omega
  · show _ ≤ 41243424
    omega
  · show _ ≤ 160
    by_cases hr : r = 0
    · subst hr; omega
    · have := hlater r hr; omega
  · simp only [trees, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ht'
    rcases ht' with (rfl | rfl | rfl | rfl) | ⟨x, -, rfl⟩
    · exact hreg _
    all_goals exact ⟨hleaf, hnode⟩
  · rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h1), List.length_eq_zero_iff.1 (Nat.le_zero.1 h2)]
  · show (L.q st).iop.Ordered 2
    rw [hq.2]
    exact (hs.1 sorts sorts.Ws L.wd L.e4 L.labels (OneMessageInner.wide h (L.msg st) 0) hP).1
  · show WalkGame.Timed _ (L.q st).iop 0
    rw [hq.2]
    exact (hs.1 sorts sorts.Ws L.wd L.e4 L.labels (OneMessageInner.wide h (L.msg st) 0) hP).2.1
  · intro h' hh' R Z hc
    obtain ⟨a, ha, hg⟩ := hf.1 h' hh' R hc
    exact ⟨a, ha.1, hg⟩
  · obtain ⟨Rw, hc0, hb⟩ : ∃ Rw, IsC0 L.wd (OneMessageInner.wide h (L.msg st) Rw) (ws 0) ∧
        Doomed (ENNReal.ofReal (1 / 2 ^ 218 : ℚ)) (fun out => ∀ c ∈ out, c.Holds (OneMessageInner.wide h (L.msg st) Rw).data)
          ((OneMessageInner.wide h (L.msg st) Rw).parts.tree fun x => InnerGame.column L.wd h.ids₁ (ws 1 x)) := by
      by_cases hc : (OneMessageInner.wide h [] 0).Counted
      · by_contra no
        refine hnf ⟨fun h' hh' Rw hc0 => ?_, fun h' hh' => Option.some.inj (hh.symm.trans hh') ▸ hc⟩
        obtain rfl : h = h' := Option.some.inj (hh.symm.trans hh')
        by_contra hno
        exact no ⟨Rw, hc0, base_sound _ _ hP.1 (fun hc => ⟨hM Rw hc, OneMessageInner.messages h _ Rw hc⟩)
          fun a ha hg => hno ⟨a, ha, hg⟩⟩
      · obtain ⟨Rw, hc0⟩ := hd h hh
        exact ⟨Rw, isC0_msg hc0, base_count _ _ hP.1 hc⟩
    have := (wide_tree sorts.Ws L.wd L.e4 h (L.msg st) Rw ws _ _ hP hc0).1 hb
    show Doomed _ _ ((L.q st).iop.tree ws)
    rw [hq.2]
    exact this.mono le_rfl fun out ho => ho h hh

/-! ## An input that hashes to zero -/

/-- Each hash cell is a chain of its own, and it is bad if its digest is zero. -/
def zeroSystem : Oracle.System (Cell sorts) sorts.Val where
  Label := Cell sorts
  Key := sorts.Dig
  Ch := Cell sorts
  label := id
  key _ u := (Shown.base doms).dig u
  kind _ := .round
  last := id
  rd _ c := {c}
  bad D c := ∃ u, D c = some u ∧ (Shown.base doms).dig u = 0

theorem zero_meets [Fintype sorts.Val] : Meets zeroSystem nums := by
  have dig := (uniform ([] : List (OneMessage.System Unit)) doms).1
  have none (p : sorts.Val → Prop) (h : ∀ u, ¬ p u) : Compressed.chance {u | p u} = 0 := by
    rw [show {u | p u} = ∅ from Set.eq_empty_of_forall_notMem h]; simp [Compressed.chance]
  refine ⟨fun _ k => dig k, fun D c ⟨u, hu, _⟩ => ⟨rfl, rfl, fun _ h => by rw [show _ = c from h, hu]; simp⟩,
    fun D c j _ hj => ⟨by simp only [zeroSystem, DB.drop, Function.update_of_ne (Ne.symm hj)], rfl⟩,
    fun D j _ => le_trans (b := Compressed.chance {u | (Shown.base doms).dig u = 0}) (chance_mono fun u hu => ?_) ((dig 0).trans (by
      show (1 : ℚ) / 2 ^ 448 ≤ 1 / 2 ^ 218; gcongr <;> norm_num)),
    fun D j s _ _ _ => (none _ fun u ⟨c, h, e⟩ => e (Eq.symm h.2.2)).trans_le (by
      show (0 : ℚ) ≤ s * (1 / 2 ^ 507); positivity), fun _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
    fun D c _ _ => ⟨?_, .inr ⟨by simp [System.count, zeroSystem], by simp [System.count, zeroSystem]⟩⟩,
    fun E c j _ ⟨u, hu, _⟩ hj => (none _ fun v h => ?_).trans_le (by simp [zeroSystem])⟩
  · obtain ⟨c, h, e⟩ := hu
    obtain ⟨v, hv, z⟩ := h.2.1
    have hv : D.put j u j = some v := (show c = j from e) ▸ hv
    obtain rfl : u = v := by simpa [DB.put] using hv
    exact z
  · simp only [System.count, zeroSystem, nums, FoldGame.tableOne, and_true, Set.setOf_mem_eq, ]
    exact (Set.encard_singleton c).trans_le (by norm_num)
  · rw [show j = c from h.2, hu] at hj; cases hj

theorem ok_at {c : Size} (hc : c ∈ Tree.Rec.sizes) {y : OneMessage.System Pinned.Rest} (hk : y.kind = kindOf c) [Fintype sorts.Val] :
    (OneMessage.innerReader [y] doms).Ok (Shown.base doms) := by
  have d := PinsTie.apart_all.1
  have ne : ∀ x, (x = doms.leaf ∨ x = doms.node ∨ ∃ n, x = doms.regLeaf n ∨ x = doms.regNode n) →
      label doms.tag x ≠ label doms.tag doms.msgList := fun x hx => Shown.label_ne _ (d.2 x hx).1 d.1 (d.2 x hx).2
  refine ⟨fun n => ⟨ne _ (.inr (.inr ⟨n, .inl rfl⟩)), ne _ (.inr (.inr ⟨n, .inr rfl⟩))⟩,
    ne _ (.inl rfl), ne _ (.inr (.inl rfl)), fun st h hh => ?_⟩
  obtain ⟨k, hk', rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hh)
  obtain ⟨ha, y', hy, rfl⟩ := kindOf_mem hk'
  obtain rfl := List.mem_singleton.1 hy
  obtain ⟨ko, -, -, hF⟩ := hk ▸ fair_at hc
  have hs := ha.2.2.2.2.2
  refine ⟨(pinned_wide pinned_tables ko _ _ hs [] 0).1, fun R => (pinned_wide pinned_tables ko _ _ hs _ R).2, ?_⟩
  simp only [OneMessage.innerReader, hk', Option.elim_some]
  have w := Walk.walk_fair K _ _ (innerQ wordAt Ran.e4 (OneMessageInner.wide (OneMessage.head y'.kind st) (message y'.kind st) 0))
    _ _ (hF _ _ _ _ hs sorts.Ws wordAt) ko.2.2.2.2.2.2.2.2.2.1
  exact ⟨Shown.reread_fair w.1 _, (Shown.reread_iop _ _).trans w.2⟩

theorem Proof.idealZero : IdealZero := by
  intro Mem _ _ _ k A ψ q d n hA hψ bad hb
  rcases List.mem_cons.1 hb with rfl | hb
  · have pos : (0 : ℚ) ≤ nums.κ := by simp [nums, FoldGame.tableOne]
    have pp : ∀ D, HitsZero D → ∀ D', D.Within D' → zeroSystem.PP D' := fun D ⟨s, l, w, u, hu, z⟩ D' hw =>
      (_root_.em _).imp_right fun h => ⟨h, _, u, hw _ _ hu, z⟩
    exact ideal_bounds A ψ q d n hA hψ
      (fun hq => (A.prob_mono_event_acc ψ fun D h => pp D h D D.within_refl_acc).trans (define_zero _ _ Mem k _ _ _ A ψ d n
        zero_meets nums_ok (fun D j h => zero_meets.last D j h) (hq ▸ hA) hψ))
      fun a e ha he => (A.prob_mono_event_acc ψ pp).trans (Flow.lift _ _ Mem k _ _ _ A ψ q d n a e zero_meets
        (define_rows _ _ _ _ zero_meets nums_ok) nums_ok (fun _ D' j _ h => zero_meets.last D' j h) hA hψ ha he)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact ideal_of (rules_with (uniform _ doms) (ok_at hc rfl)) A ψ q d n hA hψ

/-! ## A win at depth 0 -/

section
variable {T : Sorts} {G : Game T} {D : DB (Cell T) T.Val}
theorem st_congr {G' : Game T} (h1 : G.dig = G'.dig) (h2 : G.cv = G'.cv) : G.system.ST D → G'.system.ST D :=
  fun ⟨c, c', u, u', a, b, d, e, f⟩ => ⟨c, c', u, u', a, b, d, e, by
    cases c <;> cases c' <;> simpa only [Game.system, h1, h2] using f⟩
open Inner Aggregate.Iop.Events in
theorem leaf_accepted (hst : ¬ G.system.ST D) {ch : Chain T} {rows : Pos → Option T.Ws} {w : Pos → T.Ws} {u : T.Val}
    (hptr : G.msgPtrs ch.start = []) (hlink : G.Linked D ch) (hruns : G.runs ch) (hrows : Hashed G D ch rows)
    (hreg : Hashed G D (.first ch.start) fun x => if G.isCom ch.start x then some (w x) else none)
    (hder : G.derived ch.start w) (hu : D ch.last = some u)
    (hacc : ∀ opened : Pos → Option T.Ws, (∀ p ws, rows p = some ws → opened p = some ws) →
      G.accepts ⟨ch, [], w, opened⟩ (ch.vals D) u) : ∃ opened, G.Accepted D ⟨ch, [], w, opened⟩ := by
  let opened : Pos → Option T.Ws := fun p => if G.isCom ch.start p then some (w p) else rows p
  have hext : ∀ p ws, rows p = some ws → opened p = some ws := fun p ws h => by
    by_cases hc : G.isCom ch.start p
    · have a := hrows.mem_words p ws h
      have c := Game.words_of_mem_prefixes (Chain.first_mem_prefixes ch) p (hreg.mem_words p (w p) (if_pos hc))
      simp only [opened, if_pos hc, Game.words_unique hst _ _ a c]
    · simp only [opened, if_neg hc, h]
  refine ⟨opened, ⟨hlink, hruns, ⟨by simp [hptr], by simp⟩, fun _ => ⟨hder, fun p hc => if_pos hc⟩, ?_⟩, u, hu,
    hacc opened hext⟩
  intro p ws h
  by_cases hc : G.isCom ch.start p
  · obtain ⟨dg, hres, hm⟩ := hreg p ws (by simpa only [opened, if_pos hc] using h)
    refine ⟨dg, hres, ?_⟩
    cases p with
    | cap i e =>
      obtain ⟨pre, hpre, hi, he⟩ := hm
      exact ⟨pre, Chain.mem_prefixes_trans hpre (Chain.first_mem_prefixes ch), hi, he⟩
    | kid p' k =>
      obtain ⟨ws', hw', hk⟩ := hm
      by_cases hc' : G.isCom ch.start p'
      · exact ⟨ws', by simpa only [opened, if_pos hc'] using hw', hk⟩
      · simp only [if_neg hc'] at hw'; cases hw'
  · obtain ⟨dg, hres, hm⟩ := hrows p ws (by simpa only [opened, if_neg hc] using h)
    refine ⟨dg, hres, ?_⟩
    cases p with
    | cap i e => exact hm
    | kid p' k =>
      obtain ⟨ws', hw', hk⟩ := hm
      exact ⟨ws', hext _ _ hw', hk⟩

open Inner Aggregate.Iop.Events in
/-- Outside a collision, a path to the root starts at the digest that registration gives the shard. -/
theorem path_start {X : Index T} (hst : ¬ G.system.ST D) (hX : X.Ok) (R : Call X) (com : X.Com) (t : ℕ) :
    ∀ (free : List T.Dig) (root : T.Dig), regDig G D R free.length (t / 2 ^ free.length) = some root →
      Events.climb G D R.salt com t free = some root → ∃ d, regDig G D R 0 t = some d ∧ Events.climb G D R.salt com t [] = some d
  | [], root, hr, hc => ⟨root, by simpa using hr, hc⟩
  | s :: ss, root, hr, hc => by
    simp only [List.length_cons, regDig, Option.bind_eq_some_iff] at hr
    simp only [Events.climb, Option.bind_eq_some_iff] at hc
    obtain ⟨a, ha, b, hb, hr⟩ := hr
    obtain ⟨cur, hcur, hc⟩ := hc
    have hn := digOf_unique hst hr hc
    have hdiv : t / 2 ^ (ss.length + 1) = t / 2 ^ ss.length / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    have hbit := Nat.testBit_eq_decide_div_mod_eq (x := t) (i := ss.length)
    refine path_start hst hX R com t ss cur ?_ hcur
    by_cases h : t.testBit ss.length
    · rw [if_pos h] at hn
      have : t / 2 ^ ss.length % 2 = 1 := by simpa [h] using hbit
      rw [show t / 2 ^ ss.length = 2 * (t / 2 ^ (ss.length + 1)) + 1 by omega, hb, (hX.2 _ _ _ _ hn).2]
    · rw [if_neg h] at hn
      have : ¬ t / 2 ^ ss.length % 2 = 1 := by simpa [h] using hbit
      rw [show t / 2 ^ ss.length = 2 * (t / 2 ^ (ss.length + 1)) by omega, ha, (hX.2 _ _ _ _ hn).1]
end

theorem counting_accepted {L : OneMessageInner.Reader sorts (List (List K)) (Fin 224 → K)} {D r}
    (h : (OneMessageInner.innerGame L (Shown.base doms)).Accepted D r) :
    (OneMessageWalk.game (counting L) nums.κ (Shown.base doms)).Accepted D r := by
  have link : ∀ {ch}, (OneMessageInner.innerGame L (Shown.base doms)).Linked D ch →
      (OneMessageWalk.game (counting L) nums.κ (Shown.base doms)).Linked D ch := fun {ch} => by
    induction ch with
    | first _ => exact id
    | next _ _ _ ih => exact fun h => ⟨ih h.1, h.2⟩
  have past : ∀ ch vals, (counting L).past ch vals = (OneMessageInner.reading L).past ch vals := fun ch => by
    induction ch with
    | first _ => exact fun _ => rfl
    | next _ _ _ ih => exact fun vals => congrArg (· ++ _) (ih _)
  obtain ⟨⟨a, b⟩, u, hu, m, out, c⟩ := h
  exact ⟨⟨link a, b⟩, u, hu, m, out, by rw [past]; exact c⟩

theorem climbs_short {a top : ℕ → K} : ∀ {cur ds ks}, Climbs limbs a top cur ds ks → ∀ w ∈ ks, w.length = 14
  | _, [], [], _ => by simp
  | _, _ :: _, _ :: _, h => List.forall_mem_cons.2 ⟨h.1, climbs_short h.2.2⟩

theorem pub_parts {A B C M : List Word} (hA : A.length = 7) (hB : B.length = 7) (hC : C.length = 7) :
    let p := (A ++ (B ++ C) ++ M).map (·.val)
    (∀ i < 7, p.getD (7 + i) 0 = (B.getD i 0).val ∧ p.getD (14 + i) 0 = (C.getD i 0).val) ∧ p.drop 21 = M.map (·.val) := by
  refine ⟨fun i hi => ?_, by rw [← List.map_drop, List.drop_left' (by simp [hA, hB, hC])]⟩
  have e (l : List Word) (j : ℕ) : (l.map (·.val)).getD j 0 = (l.getD j 0).val := List.getD_map l 0 (·.val)
  have g (u v w : List Word) (a : ℕ) (ha : u.length = a) (hv : i < v.length) : (u ++ v ++ w).getD (a + i) 0 = v.getD i 0 := by
    rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega), ha, Nat.add_sub_cancel_left]
  rw [e, e]
  exact ⟨congrArg _ (by simpa only [List.append_assoc] using g A B (C ++ M) 7 hA (by omega)),
    congrArg _ (by simpa only [List.append_assoc] using g (A ++ B) C M 14 (by simp [hA, hB]) (by omega))⟩

theorem salt_build {F T l} {σ : Salt} (hl : l.length ≤ 16384) (i : Fin 7) :
    Fields.word ((saltOf (build F T l σ)).getD i 0).val = Built.saltOf σ i := by
  have := i.2
  rw [saltOf, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, build_at hl,
    List.getD_append _ _ _ _ (by simp [-List.ofFn_succ, salt_words]; omega), List.getD_append_right _ _ _ _ (by simp),
    show 8 + i - _ = i.val by simp, Reader.wordsOf]
  exact congrArg (fun w => Fields.word (cleared i w).val) (List.getD_map _ _ BitVec.toFin)

theorem valid_parts {F J f b h o} (v : (run F J f b h o).valid) : Taken h.table o.list ∧ o.msg.length ≤ 207 := ⟨v.2.1, v.2.2.1⟩
theorem Proof.zeroShown : ZeroShown := by
  intro F absent J f b hT hk h o n k win D
  obtain ⟨x, u, y, rfl, rfl, no⟩ := Descent.Proof.depthZero (parts f.entries) (tests f.entries) _ win
  obtain ⟨pass, tied, acc, -⟩ := win
  by_cases all : ∀ e ∈ y.claims, (parts f.entries).holds (x.pub.1, e)
  swap
  · push Not at all
    obtain ⟨e, he, bad⟩ := all
    have names : (F.hashed absent).names = F.names := funext fun c => by
      simp only [Fixed.names, Fixed.hashed]
    have := (foldsShown (F.hashed absent) J f b (by rw [names]; exact hk) h o _).1 pass tied acc
      ⟨_, List.mem_map_of_mem he, bad⟩ (regCalls absent (keys o.list) (pairs h.table o.list) o.salt ++ wrapCalls (.wrap x u y))
    rw [names] at this
    exact .inl this
  refine .inr ?_
  obtain ⟨-, hc, hu, hy, ⟨z, hz, zn, s17, ult, short, climbs, forces⟩, -⟩ := pass
  obtain ⟨valid, pub, -⟩ := tied
  obtain ⟨taken, msg⟩ := valid_parts valid
  obtain ⟨c', u⟩ := u
  have pub : x.pub = _ := pub
  set c := sizeOf o.list.length with hcdef
  have pc : x.pub.1 = c := congrArg Prod.fst pub
  obtain rfl : c' = c := hu.trans pc
  rw [pc] at hc
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := row_facts hc
  obtain rfl : z = rowOf c := r7 z hz (pc ▸ zn)
  obtain ⟨-, -, -, t, ht, tn, L, hL, hs⟩ := hT.1 c hc
  have ent : f.entries c = Stack.keyOf L := by rw [Files.entries, show Tie.read _ = some L from hL]; rfl
  have stacked := (High.stacked_of ht hL (by rw [tn, r8]) (tn ▸ hs)).2
  rw [Pinned.class_of r1 ht (tn.trans r6.symm)] at stacked
  have cz : All.Circuit.cz ⟨(rekey (rowOf c) c.inner.vk).c, 0, 1, 0, stack⟩ = 19 := (congrArg (max 19 <| · + 9) r5).trans r8
  have kind : (sysAt c L).kind = kindOf c := by unfold kindOf; rw [r2]; rfl
  have ok : OneMessage.Ok [sysAt c L] doms := ⟨fun w hw => by
      obtain rfl := List.mem_singleton.1 hw
      exact ⟨⟨List.mem_cons_self, cz.trans_le (show 19 ≤ 20 by decide), show 18 ≤ 19 by decide, fun k hk =>
        (@Finset.mem_filter _ _ (fun a => (zOf 20 19 _ a).decidableEqNone) _ _).2 ⟨Finset.mem_univ _, hk⟩⟩,
        (congrArg (· + 24) cz).trans_le (by norm_num), r5.trans r6.symm, kind ▸ fair_at hc,
        forced_key r1 r3 r4 rfl (cz.symm ▸ stacked)⟩,
    fun a ha a' ha' _ => by rw [List.mem_singleton.1 ha, List.mem_singleton.1 ha'],
    fun a ha a' ha' _ _ _ => by rw [List.mem_singleton.1 ha, List.mem_singleton.1 ha'], PinsTie.apart_all.1⟩
  have game : innerGame c = OneMessageWalk.game (counting (OneMessage.innerReader [sysAt c L] doms)) nums.κ (Shown.base doms) := by
    have : OneMessage.kindOf [sysAt c L] = fun st => [kindOf c].find? fun y => decide (Admits y st) := by
      funext st; rw [OneMessage.kindOf, List.map_singleton, kind]
    unfold innerGame OneMessage.innerReader
    rw [this]
    rfl
  rw [game]
  by_cases hst : (OneMessage.game [sysAt c L] doms).system.ST D
  · exact .inl (.inl (st_congr rfl rfl hst))
  let s : sorts.Salt := fun i => saltIn x.pub i
  have hs7 : ∀ i < 7, saltIn x.pub i = Shown.wide s i := fun i hi => by simp [Shown.wide, s, hi]
  let R := registration absent (keys o.list) (pairs h.table o.list) o.salt
  have klen : (keys o.list).length = o.list.length := List.length_map _
  have sz : sizeOf (keys o.list).length = c := by rw [klen]
  obtain ⟨p1, p2⟩ := pub_parts (A := List.ofFn (F.middleKey c)) (C := saltOf (build (F.hashed absent) h.table o.list o.salt))
    (B := List.ofFn ((F.hashed absent).root (keys o.list) (pairs h.table o.list) o.salt))
    (M := (selWords o.msg).map BitVec.toFin) (by simp) (by simp) (by simp [saltOf])
  have pw : x.pub.2 = (List.ofFn (F.middleKey c) ++ (List.ofFn ((F.hashed absent).root (keys o.list) (pairs h.table o.list)
      o.salt) ++ saltOf (build (F.hashed absent) h.table o.list o.salt)) ++ (selWords o.msg).map BitVec.toFin).map
      (·.val) := congrArg Prod.snd pub
  rw [← pw] at p1 p2
  have rsalt : R.salt = s := funext fun i => ((congrArg Fields.word (p1 i i.2).2).trans (salt_build taken.1 i)).symm
  have depth : R.depth = c.height := congrArg Size.height sz
  have own : ∀ q ∈ wrapCalls (tables := f.entries) (.wrap x (c, u) y), Shown.Agrees limbs D q := fun q hq =>
    agrees_asked (List.mem_append_right _ (List.mem_append_right _ hq))
  have reg : ∀ q ∈ regCalls absent (keys o.list) (pairs h.table o.list) o.salt, Shown.Agrees limbs D q := fun q hq =>
    agrees_asked (List.mem_append_right _ (List.mem_append_left _ hq))
  simp only [wrapCalls, pc, List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq] at own
  obtain ⟨⟨own1, own2, own3⟩, own4⟩ := own
  rw [pc] at forces climbs ult
  have F₀ := forces o.msg (by rw [p2, List.map_map, List.map_map]; rfl)
  have comLen : y.com.length = 1 + 7 * 2 ^ (rowOf c).pins.capLog := F₀.2.2.1
  obtain ⟨cap, -, preLen⟩ := Built.capLog_of r1
  have pre : (kindOf c).pre = (rowOf c).c.descPre := by unfold kindOf; rw [r2]; rfl
  have dl : ((kindOf c).pre.map Fields.word ++ y.com).length < 2 ^ 24 := by
    rw [List.length_append, List.length_map, pre, preLen, comLen]; rcases cap with a | a <;> rw [a] <;> norm_num
  obtain ⟨r, older, ended⟩ := List.exists_cons_of_ne_nil short.1
  obtain bad | ⟨rows, S⟩ := OneMessage.inner_shown ok (List.mem_singleton_self _) (u := limbs.U) (D := D) hs7 msg
    (com := y.com) (bm := y.bitmap) (t := y.run) (ch := chainOf limbs s (kindOf c).cls.tag y.run.last)
    (by rw [kind]; show OneMessage.Forces limbs _ _ _ 20 19 (All.Circuit.cz _) (Stack.keyOf L) _ _ _ _ _; rw [cz, ← ent]; exact F₀)
    (by rw [kind, chainOf, ended]; exact Built.lists_chainAt _ _ _ _ (ended ▸ short.2.1))
    (fun q hq => own1 _ (List.mem_map_of_mem hq)) (by
      rw [kind]
      exact fun q hq => ⟨⟨short.2.2.1 q hq _ List.mem_cons_self, own4 _ (List.mem_flatMap.2 ⟨q, hq, List.mem_cons_self⟩)⟩,
        fun w hw => ⟨short.2.2.1 q hq _ (List.mem_cons_of_mem _ hw),
          own4 _ (List.mem_flatMap.2 ⟨q, hq, List.mem_cons_of_mem _ (List.mem_map_of_mem hw)⟩)⟩⟩)
  · exact (hst bad).elim
  let G₀ := Shown.game ([] : List (Shown.System Unit)) doms
  have hst₀ : ¬ G₀.system.ST D := fun a =>
    hst (st_congr (G := Shown.base doms) rfl rfl (st_congr (G' := Shown.base doms) rfl rfl a))
  have start := Shown.dig_called (ys := ([] : List (Shown.System Unit))) (d := doms) (u := limbs.U) hs7 (by norm_num) ⟨dl, own2⟩
  have plen : y.path.length = c.height := by simpa using Shown.climbs_length _ _ _ climbs
  obtain ⟨free, fl, top⟩ := Shown.climb_up (ys := ([] : List (Shown.System Unit))) (d := doms) (u := limbs.U) hs7
    (input ((kindOf c).pre.map Fields.word ++ y.com)) u y.path [] _ start
    (fun w hw => ⟨by rw [climbs_short climbs w hw]; norm_num, own3 _ (List.mem_map_of_mem hw)⟩)
    (by rw [plen, List.length_nil, ← List.range_eq_range']; exact climbs)
  have root := Built.reg_dig (G := G₀) (D := D) (c := R) rfl
    (fun t ht w hw => reg _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, by
      rw [show (registration absent (keys o.list) (pairs h.table o.list) o.salt).com t = some w from hw]
      exact List.mem_cons_self⟩)))
    (fun a ha j hj => reg _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, List.mem_range.2 ha,
      List.mem_map_of_mem (List.mem_range.2 hj)⟩))) R.depth le_rfl 0 (by simp)
  have fl : free.length = R.depth := by rw [fl, depth, plen]; simp
  obtain ⟨d, d1, d2⟩ := path_start (G := G₀) hst₀ Shown.index_ok R (input ((kindOf c).pre.map Fields.word ++ y.com)) u free _
    (by rw [fl, Nat.div_eq_of_lt (depth ▸ ult)]; exact root) (by
      rw [rsalt]
      refine top.trans (congrArg some (funext fun i => ?_))
      rw [(p1 i i.2).1, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      exact (congrArg Fields.word (Nat.mod_eq_of_lt (Top.word_num _).2)).trans (Top.word_num _).1)
  cases hcom : R.com u with
  | none =>
    rw [regDig, hcom] at d1
    obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 d2
    exact .inr ⟨_, _, _, v, hv, e.trans (Option.some.inj d1).symm⟩
  | some w =>
  rw [regDig, hcom] at d1
  have same : w = input ((kindOf c).pre.map Fields.word ++ y.com) := digOf_unique hst₀ d1 d2
  let T := treeAt absent (keys o.list) (pairs h.table o.list) o.salt u
  have tx : T.x = rowOf c := congrArg rowOf sz
  have tm : T.x ∈ PinsTie.classes := tx ▸ r1
  have cells : ∀ q ∈ T.cells limbs, Shown.Agrees limbs D q := fun q hq =>
    reg _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨u, List.mem_range.2 (depth ▸ ult), by
      rw [show (registration absent (keys o.list) (pairs h.table o.list) o.salt).com u = some w from hcom]
      exact List.mem_cons_of_mem _ hq⟩))
  obtain ⟨m, desc⟩ : ∃ m, T.descriptor limbs m = (kindOf c).pre.map Fields.word ++ y.com := by
    simp only [R, registration] at hcom
    split_ifs at hcom
    have e := congrArg Subtype.val ((Option.some.inj hcom).trans same)
    have cl := Built.cap_length T
    obtain ⟨a, -, b⟩ := Built.capLog_of tm
    rw [input_val dl, input_val (by
      unfold Built.Tree.cap at cl
      simp only [Built.Tree.descriptor, List.length_append, List.length_map, List.length_cons]
      erw [cl, b]
      rcases a with a | a <;> rw [a] <;> norm_num)] at e
    exact ⟨_, e⟩
  obtain ⟨hreg, hC0⟩ := High.words_key (v := c.inner.vk) ok (List.mem_singleton_self _) tm (by rw [tx]; rfl) cells S.admits
    (S.salt.trans rsalt.symm) (n := m) (by rw [S.com, desc, kind])
  obtain ⟨v, hv, -⟩ := own1 _ (List.mem_map_of_mem (Shown.self_mem_prefixes _))
  obtain ⟨opened, accepted⟩ := leaf_accepted hst rfl S.linked S.runs S.hashed hreg (OneMessage.derived_of S.kind hC0) hv
    (S.accepts v hv (fun i hi => by
      have := all _ (List.mem_map_of_mem (List.mem_range.2 hi))
      rw [kind]
      show ClaimFold.Holds (entrySum 20 19 (Stack.keyOf L)) (MessageClaim.claim 20 19 (All.Circuit.cz _) (rowOf c).pins.n 0 y.run.left i)
      rw [cz, r6, ← ent]
      rw [hy, pc] at this
      exact this) _)
  refine .inl (.inr ⟨_, counting_accepted (L := OneMessage.innerReader [sysAt c L] doms) accepted, fun both => ?_⟩)
  obtain ⟨holds, counted⟩ := both
  have hh := OneMessage.head_eq (d := doms) S.kind
  obtain ⟨a, -, good⟩ := holds _ (Option.mem_def.2 hh.1) _ (isC0_msg hC0)
  have count := (counted _ (Option.mem_def.2 hh.1)).1
  rw [hh.2, S.message, S.head, kind] at good
  rw [S.head, kind] at count
  have posns : (kindOf c).cls.indices y.bitmap = setAt (numbers y.bitmap) 0 (2 ^ c.ln / 64) := by
    rw [Ran.Class.indices, setAt, show (kindOf c).cls.pins.n = c.ln from r6, Nat.mul_comm, r9]
    exact Finset.filter_congr fun i _ => by rw [Nat.zero_add]; rfl
  have shard : shardAt absent (keys o.list) (pairs h.table o.list) u = shardOf h.table o.list absent (2 ^ c.ln) u := by
    unfold shardAt shardOf; rw [sz, klen]; rfl
  refine goodTable (F.hashed absent) J f b h o y absent T.rows _ c hc u taken ?_ (by rw [← posns]; exact good)
    (by rw [← posns]; exact count) no
  rw [← shard]
  refine Built.derived_rows _ _ (fun i hi => ?_) _ _ _ fun _ _ => msg
  have hi : i < min _ ((keys o.list).length - u * _) := hi
  show ((keys o.list).getD _ []).length = 1952
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact (taken.2.2 _ (List.getElem_mem _)).1

theorem Proof.zeroRooted : ZeroRooted := by
  intro F absent J f b hk h o n k win
  obtain ⟨x, u, y, rfl, rfl, -⟩ := Descent.Proof.depthZero (parts f.entries) (tests f.entries) _ win
  obtain ⟨⟨-, -, -, -, ⟨z, -, -, -, -, short, -⟩, fo⟩, ⟨valid, pub, -⟩, -⟩ := win
  have taken := (valid_parts valid).1
  have pub : x.pub = _ := pub
  set c := sizeOf o.list.length
  obtain ⟨p1, -⟩ := pub_parts (A := List.ofFn (F.middleKey c)) (C := saltOf (build (F.hashed absent) h.table o.list o.salt))
    (B := List.ofFn ((F.hashed absent).root (keys o.list) (pairs h.table o.list) o.salt))
    (M := (selWords o.msg).map BitVec.toFin) (by simp) (by simp) (by simp [saltOf])
  have pw : x.pub.2 = (List.ofFn (F.middleKey c) ++ (List.ofFn ((F.hashed absent).root (keys o.list) (pairs h.table o.list)
      o.salt) ++ saltOf (build (F.hashed absent) h.table o.list o.salt)) ++ (selWords o.msg).map BitVec.toFin).map
      (·.val) := congrArg Prod.snd pub
  rw [← pw] at p1
  have salt : (fun i => saltIn x.pub i : sorts.Salt) = Built.saltOf o.salt :=
    funext fun i => (congrArg Fields.word (p1 i i.2).2).trans (salt_build taken.1 i)
  have key : (x.pub.2.take 7).map Fields.word = F.names x.pub.1 := by
    rw [pw, show x.pub.1 = c from congrArg Prod.fst pub]
    simp only [List.append_assoc, List.map_append]
    rw [List.take_left' (by simp), Fixed.names, List.map_ofFn, List.map_ofFn]
    rfl
  have sf := fold_short hk key (by simp [InnerRun.claims]) rfl fo
  obtain ⟨r, older, ended⟩ := List.exists_cons_of_ne_nil short.1
  have la : Shown.Lists limbs (Built.saltOf o.salt) (Fields.word (kindOf x.pub.1).cls.tag)
      (chainOf limbs (Built.saltOf o.salt) (kindOf x.pub.1).cls.tag y.run.last) y.run.last.ended := by
    rw [chainOf, ended]; exact Built.lists_chainAt _ _ _ _ (ended ▸ short.2.1)
  have lb := (Built.lists_chainOf (X := limbs) (Built.saltOf o.salt) 64 sf).1
  simp only [nodeFold, foldCalls, wrapCalls, salt]
  refine ⟨_, _, _, _, _, _, la, lb, fun a => absurd (word_injOn (show 1 < 2 ^ 64 by norm_num)
    (show 64 < 2 ^ 64 by norm_num) a) (by norm_num), fun q hq => ?_, fun q hq => ?_⟩
  · rcases List.mem_append.1 hq with hq | hq
    · exact ⟨End.lists_solid la short.2.2.2 q hq, List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hq))))⟩
    · exact ⟨End.lists_solid lb sf.1 q hq, List.mem_append_left _ (List.mem_map_of_mem hq)⟩
  · simp only [regCalls, Built.Tree.cells, List.mem_append, List.mem_map, List.mem_cons, List.mem_flatMap] at hq
    rcases hq with ⟨p, hp, rfl⟩ | (⟨t, -, hq⟩ | ⟨_, -, _, -, rfl⟩) | (⟨p, hp, rfl⟩ | rfl | ⟨_, -, rfl⟩) | ⟨_, -, rfl | ⟨_, -, rfl⟩⟩
    · exact .inr ⟨p, List.mem_append_right _ hp, rfl⟩
    · left
      generalize (registration absent _ _ _).com t = v at hq
      cases v with
      | none => cases hq
      | some v =>
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨_, _, rfl, .head _⟩
        · obtain ⟨_, -, hq⟩ := List.mem_flatMap.1 hq
          obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq
          exact ⟨_, _, rfl, .tail _ (.head _)⟩
    · exact .inl ⟨_, _, rfl, .head _⟩
    · exact .inr ⟨p, List.mem_append_left _ hp, rfl⟩
    · exact .inl ⟨_, _, rfl, .head _⟩
    · exact .inl ⟨_, _, rfl, .head _⟩
    · exact .inl ⟨_, _, rfl, .tail _ (.head _)⟩
    · exact .inl ⟨_, _, rfl, .tail _ (.head _)⟩

end Aggregate.Tree
