import Aggregate.Built.Proof.Target
import Aggregate.Circuit.Proof.Fidelity.OneMessageInner
import Aggregate.High.Proof.Circuit
import Aggregate.High.Proof.Layers
import Aggregate.Inner.Proof.OneMessageFold.Inner
import Aggregate.Inner.Proof.OneMessageGame.Top
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.OneMessage Aggregate.Iop.InnerGame Aggregate.Iop.Mod.Fidelity Aggregate.Iop.OneMessageFold

/-! # The layer below the outer proof near category 3: the theorems -/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Form
open Aggregate.Iop.Fidelity.OneMessage (System foldReader)
open Aggregate.Iop.Fidelity.Shown (sorts input label Agrees input_val Lists)
open Aggregate.Iop.Fidelity.Built (asked hashed cell saltOf rowsOf agrees_asked lists_chainOf)
open Aggregate.Iop.Fidelity.PinsTie (doms)
open Aggregate.Iop.Fields (K E4)

variable {F₀ : Fixed} {file : ℕ → List UInt8} {P : ℕ → Tie.Cert}

theorem cells_length {n s o r L} (g : Gives n s o r L) : (n.cells s).length ≤ 2 ^ 20 := by
  obtain ⟨-, a, b, c, d⟩ := g.short
  have a := (lists_chainOf (X := limbs) s n.y.kind.cls.tag a).2
  have b := (lists_chainOf (X := limbs) s 65534 b).2
  have e := Built.length_flatMap_le (fun o : Paths.Opening K => cell s 1 (n.y.kind.cls.doms o.tree).1 o.row ::
      o.kids.map (cell s 1 (n.y.kind.cls.doms o.tree).2)) 33 _ fun o ho => by
    have := (d o ho).2.1
    simp only [List.length_cons, List.length_map]; omega
  simp only [Native.cells, Native.proof, Native.fold, List.length_append, List.length_map, List.length_cons] at e ⊢
  omega

theorem challenge_eq {T o w n r L} (hn : native F₀ file P o.seen.cls w = some n) (g : Gives n (saltOf o.salt) o r L) :
    challenge F₀ file P T o w = regCells (keys o.list) (pairs T o.list) o.salt ++ n.cells (saltOf o.salt) := by
  have a := cells_length g
  have b := regCells_length (keys o.list) (pairs T o.list) o.salt
  simp only [challenge, innerProof, hn, Option.elim_some, calls]
  exact List.take_of_length_le (by rw [List.length_append]; omega)

theorem keys_ok (hT : Tabled F₀ file) : ∀ s ∈ (foldReader (belows F₀ file)).systems,
    ∀ s' ∈ (foldReader (belows F₀ file)).systems, s.name = s'.name → s = s' := fun s hs s' hs' e => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hs'
  exact (ok hT).keys y hy y' hy' e

theorem Proof.forces : Forces := by
  intro F₀ file P hP T o w ht hr
  obtain ⟨n, L, x, v, hn, hb, hy, hln, hx, hk, hm, g⟩ := native_spec hP ht.2.1 hr
  have ok := ok hP.1
  have hys : n.y ∈ belows F₀ file := List.mem_filterMap.2 ⟨_, hb, hy⟩
  have hA := challenge_eq (T := T) hn g
  have reg := reg_agrees T o.list o.salt (innerProof F₀ file P o w).calls
  change ∀ c ∈ _, Agrees limbs (asked limbs (challenge F₀ file P T o w)) c at reg
  have own : ∀ c ∈ n.cells (saltOf o.salt), Agrees limbs (asked limbs (challenge F₀ file P T o w)) c :=
    fun c hc => agrees_asked (hA ▸ List.mem_append_right _ hc)
  by_cases hst : (proofs F₀ file).system.ST (asked limbs (challenge F₀ file P T o w))
  · exact .inr (.inl hst)
  obtain ⟨q1, q2, q3, -, q5⟩ := g.short
  have chains := fun c hc => own _ (List.mem_append_left _ (List.mem_map_of_mem (f := Chain.last) hc : Chain.last c ∈ _))
  have rest := fun c hc => own c (List.mem_append_right _ hc)
  obtain ⟨lv, F, eP, ev⟩ := OneMessage.fold_shown ok hys (u := limbs.U) g.salt g.folds (lists_chainOf _ 65534 q3).1
    fun c hc => chains c (List.mem_append_right _ hc)
  by_cases all : ∀ j, ClaimFold.Holds (Fold.g ⟨n.y.pinned, lv⟩) (Fold.P ⟨n.y.pinned, lv⟩ j, Fold.v ⟨n.y.pinned, lv⟩ j)
  swap
  · obtain ⟨j, hj⟩ := not_forall.1 all
    obtain ⟨u, hu, t1, t2, t3⟩ := F.last
    refine .inr (.inr ?_)
    rw [foldRun, hn, Option.bind_some]
    dsimp only
    erw [Option.mem_def.1 (fold_of_admits (keys_ok hP.1) F.admits)]
    rw [Option.map_some, Option.getD_some]
    exact ⟨⟨F.other, F.tied _, u, hu, _, F.admits, rfl, t1, _, t3,
      congrArg (fun q => (⟨_, _, q⟩ : Evaluation)) (Prod.ext t2 rfl)⟩, g.acc, _,
      (List.mem_ofFn' _ _).2 ⟨j, rfl⟩, hj⟩
  rw [eP, ev] at all
  have five : ∀ i < 5, ClaimFold.Holds (entrySum n.y.pinned.MU n.y.pinned.M n.y.pinned.key)
      (MessageClaim.claim n.y.pinned.MU n.y.pinned.M n.y.pinned.Cz n.y.kind.cls.pins.n 0 L i) := fun i hi => by
    have := all ⟨i, by rw [show (Fold.mk n.y.pinned lv).k = 1 from g.one]; omega⟩
    simp only [Fold.P, Fold.v, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi] at this
    rw [← (ok.systems _ hys).2.2.1]
    exact this
  obtain h | ⟨rows, s⟩ := OneMessage.inner_shown ok hys (u := limbs.U) g.salt hm g.forces (lists_chainOf _ _ q2).1
    (fun c hc => chains c (List.mem_append_left _ hc)) fun q hq => ⟨⟨(q5 q hq).1, rest _ (List.mem_cons_of_mem _
      (List.mem_flatMap.2 ⟨q, hq, List.mem_cons_self⟩))⟩, fun a ha => ⟨(q5 q hq).2.2 a ha, rest _ (List.mem_cons_of_mem _
      (List.mem_flatMap.2 ⟨q, hq, List.mem_cons_of_mem _ (List.mem_map_of_mem ha)⟩))⟩⟩
  · exact (hst h).elim
  have short : (n.held.hashed.map (vk n.σ)).length < 2 ^ 24 := by rwa [List.length_map]
  have d1 := Built.dig_any (G := proofs F₀ file) rfl (by norm_num) (descriptor_short ..) (reg _ List.mem_cons_self)
  have d2 := Built.dig_any (G := proofs F₀ file) rfl (by norm_num) short (rest _ List.mem_cons_self)
  have path := (Events.inner_path sorts (proofs F₀ file) _ Shown.index
    ⟨saltOf o.salt, 0, fun _ => some (input (descriptor (keys o.list) (pairs T o.list) o.salt)), fun _ _ => default⟩
    (input (n.held.hashed.map (vk n.σ))) 0 [] _ Shown.index_ok rfl one_pos (Option.some_ne_none _) d1
    (d2.trans (congrArg some (funext fun i => (Built.hashed_getD ..).trans
      ((Shown.hash_zero (u := limbs.U) g.salt _ (by norm_num) _ _).trans (g.root i i.2).symm))))).resolve_right hst
  have com := congrArg Subtype.val (Option.some.inj path)
  rw [input_val (descriptor_short ..), input_val short, g.hashed, ← s.com] at com
  obtain ⟨hreg, hC0⟩ := words_key ok hys (tree_mem ..) (hx ▸ hk) (fun c hc => reg c (List.mem_cons_of_mem _ hc))
    s.admits s.salt com
  have hleaf : (proofs F₀ file).inner (n.proof (saltOf o.salt)).start := by
    show (OneMessage.innerReader _ doms).head _ ≠ none
    erw [(OneMessage.head_eq s.kind).1]; simp
  obtain ⟨u, hu, -⟩ := chains _ (List.mem_append_left _ (Shown.self_mem_prefixes _))
  have acc := inner_accepted (F := foldReader (belows F₀ file)) hst hleaf rfl s.linked s.runs s.hashed hreg
    (OneMessage.derived_of s.kind hC0) hu (s.accepts u hu five _)
  refine .inl ?_
  simp only [challenge, innerProof, hn, Option.elim_some] at acc
  simp only [Runs, innerProof, hn, Option.elim_some]
  exact ⟨_, hb, _, hy, hln, s.admits, s.cuts, s.salt, com, (congrArg (·.M.bm) s.head).trans g.signers, s.message,
    g.value.trans (congrArg (fun h => shownPart h.clear) s.head).symm, acc⟩

theorem Proof.outside : Outside := by
  intro F₀ file hT
  have ok := ok hT
  refine ⟨fun T π digest ht hm ⟨b, hb, y, hy, hln, adm, _, salt, com, hbm, hmsg, hdig, opened, ha⟩ no => ?_, ?_⟩
  · have hys : y ∈ belows F₀ file := List.mem_filterMap.2 ⟨b, hb, hy⟩
    obtain ⟨_, -, x, v, S, z, L, h, e, -⟩ := member hT hys
    have hkind := OneMessage.kindOf_eq ok hys adm
    have hh := OneMessage.head_eq (d := doms) hkind
    have leaf : (proofs F₀ file).inner π.chain.start := by
      show (OneMessage.innerReader _ doms).head _ ≠ none
      rw [hh.1]; simp
    have holds := not_not.1 fun a => no (.inr ⟨_, ha, (if_pos leaf).mpr a⟩)
    have hx : (tree (keys π.list) (pairs T π.list) π.salt).x = x :=
      h.tree (by rw [keys, List.length_map, ← hln, e]; rfl)
    obtain ⟨-, c0⟩ := words_key (v := v) ok hys (tree_mem ..) (by rw [hx, e]; rfl)
      (fun c hc => reg_agrees T π.list π.salt π.calls c (List.mem_cons_of_mem _ hc)) adm salt com
    obtain ⟨a, -, hg⟩ := holds _ (Option.mem_def.2 hh.1) _ (isC0_msg c0)
    rw [hh.2, hmsg] at hg
    refine ⟨_, _, Built.derived_rows _ _ (fun i hi => ?_) _ _ _ fun _ _ => hm, by rw [← hbm]; exact hg, hdig⟩
    have hi : i < (keys π.list).length := hi
    show ((keys π.list).getD i []).length = 1952
    rw [List.getD_eq_getElem _ _ hi]
    obtain ⟨k, hk, e⟩ := List.mem_map.1 (List.getElem_mem hi)
    exact by_contra fun a => ht.1 (.inr (.inr (.inr (.inr (.inr ⟨k, hk, e ▸ a⟩)))))
  · rintro cs π c ⟨other, tied, u, hu, f, had, rfl, todo, v, hv, rfl⟩ hold no c hc
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hc
    by_contra bad
    exact no (.inr ⟨⟨π.chain, [], default, fun _ => none⟩,
      ⟨tied, u, hu, (if_neg other).mpr ⟨f, had, todo, v, hv, hold⟩⟩, (if_neg other).mpr
        ⟨f, had, j / 5, by have := j.2; omega, j % 5, Nat.mod_lt _ (by norm_num), bad⟩⟩)

theorem Proof.idealHash : IdealHash := by
  intro F₀ file hT Mem _ _ _ k A ψ q d n hA hψ
  have ok := ok hT
  have hG := OneMessageInner.wide_inner_rules sorts _ _ (OneMessage.innerReader _ doms) (Shown.base doms) (uniform _ doms)
    (OneMessage.inner_ok Inner.pinned_tables ok)
  have rules := fold5_rules sorts E4 _ _ InnerGame.nums hG (OneMessage.fold_ok ok)
  have pos : (0 : ℚ) ≤ InnerGame.nums.κ := by simp [InnerGame.nums, FoldGame.tableOne]
  have h2 := fold5_define sorts E4 _ _ InnerGame.nums hG (OneMessage.fold_ok ok) nums_ok Mem k
    (fun _ _ => InnerGame.nums.κ) A ψ q d n ⟨fun _ _ => pos, fun _ _ ch _ _ _ hr _ => (rules.lines ch).2 hr.2.1⟩ hA hψ
  have luck : A.lucky ψ (fun _ _ => InnerGame.nums.κ) ≤ n / 2 ^ 218 :=
    (CompileOuter.lucky_le_calls pos (fun _ _ => le_rfl) hA hψ).trans (le_of_eq (by
      simp [InnerGame.nums, FoldGame.tableOne]; ring))
  refine ⟨fun hq => (h2.2 hq).trans (add_le_add luck (le_of_eq ?_)), fun a e ha he => (h2.1 a e ha he).trans ?_⟩
  · simp only [InnerGame.nums, FoldGame.tableOne]
    push_cast
    rw [pow_succ (2 : ℝ) 448]
    generalize (2 : ℝ) ^ 448 = x
    ring
  generalize A.lucky ψ (fun _ _ => InnerGame.nums.κ) = x at luck
  generalize InnerGame.nums = N
  have amp0 (κ : ℝ) : 0 ≤ amp N q d n κ := by unfold amp r0; positivity
  have a1 := amp0 N.κ
  have a2 := amp0 0
  unfold yBound r0
  gcongr

theorem Proof.fidelity : Fidelity := fidelity_of forces
theorem Proof.threeCases : Below := below_of forces
theorem Proof.joined : Joined := joined_of forces
theorem Proof.joinedQuantum : JoinedQuantum := joinedQuantum_of forces
theorem Proof.joinedOnDemand : JoinedOnDemand := joinedOnDemand_of forces
theorem Proof.events : Events := events_of outside

theorem rooted {F₀ file P E b} (hP : Premises F₀ file P) (h : (form (fixed F₀ file) E b).Held) (y)
    (hy' : Candidate.Passes y h) : Built.Rooted (saltOf y.sub.salt) (challenge F₀ file P h.table y.sub y.wit) := by
  obtain ⟨o, w, e⟩ := y
  obtain ⟨⟨_, ht⟩, hr, _⟩ := hy'
  change Relation (fixed F₀ file) (o.claim (fixed F₀ file) h.table) w at hr
  change Taken h.table o.list at ht
  obtain ⟨n, Lf, x, v, hn, hb, hy, -, -, -, -, g⟩ := native_spec hP ht.2.1 hr
  obtain ⟨-, -, t1, t2, -⟩ := ((ok hP.1).systems _ (List.mem_filterMap.2 ⟨_, hb, hy⟩)).2.2.2.1.1
  obtain ⟨-, q2, q3, -⟩ := g.short
  have la := (lists_chainOf (X := limbs) (saltOf o.salt) n.y.kind.cls.tag q2).1
  have lb := (lists_chainOf (X := limbs) (saltOf o.salt) 65534 q3).1
  change Built.Rooted (saltOf o.salt) (challenge F₀ file P h.table o w)
  rw [show challenge F₀ file P h.table o w = _ from challenge_eq hn g]
  refine ⟨_, _, _, _, _, _, la, lb, fun a => t2 (Fields.word_injOn (show _ < 2 ^ 64 by omega)
    (show _ < 2 ^ 64 by norm_num) a), fun c hc => ⟨(List.mem_append.1 hc).elim (End.lists_solid la q2.1 c)
      (End.lists_solid lb q3.1 c), List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hc))⟩,
    fun c hc => ?_⟩
  simp only [regCells, Built.Tree.cells, Native.cells, List.mem_append, List.mem_map, List.mem_cons,
    List.mem_flatMap] at hc
  rcases hc with (rfl | ⟨_, -, _, -, rfl⟩) | ⟨q, hq, rfl⟩ | rfl | ⟨_, -, rfl | ⟨_, -, rfl⟩⟩
  · exact .inl ⟨_, _, rfl, .head _⟩
  · exact .inl ⟨_, _, rfl, .tail _ (.head _)⟩
  · exact .inr ⟨q, List.mem_append.2 hq, rfl⟩
  · exact .inl ⟨_, _, rfl, .head _⟩
  · exact .inl ⟨_, _, rfl, .tail _ (.head _)⟩
  · exact .inl ⟨_, _, rfl, .tail _ (.head _)⟩

theorem Proof.realTarget : RealTarget := fun F₀ file P E b H h y hy hc =>
  Built.Proof.roots.1 _ _ (rooted H h y hy) ((clash_iff _).2 (by simpa only [Form.Layers.Collides, layers] using hc))

theorem Proof.chained : Chained := fun _ _ _ _ _ H h y hy => rooted H h y hy

end Aggregate.High
