import Aggregate.Built.Proof.Target
import Aggregate.Inner.Proof.GameBase.Top
import Aggregate.RingForm.Proof.Layers
import Aggregate.RingForm.Proof.Passes
import Aggregate.RingForm.Proof.Three
open Aggregate.Iop.ClaimFold Aggregate.Iop.Events Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Pinned Aggregate.Iop.Inner Aggregate.Iop.InnerGame Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Oracle

/-! # The ring form: what the circuit forces, and what holds outside the bad event -/

noncomputable section
namespace Aggregate.RingForm
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.KeyLists Aggregate.Reader Aggregate.Form Aggregate.Iop.KeyLists.Form Digest.Family
open Compressed (DB)
open Aggregate.Iop.Fidelity (limbs embAlg)
open Aggregate.Iop.Fidelity.Shown (sorts System Play input cut texts foldReader game base Ruled Meets Recorded Called Agrees three kindOf_eq head_eq fold_ok fold_ok_game foldOf)
open Aggregate.Iop.Fidelity.PinsTie (doms)
open Aggregate.Iop.Fidelity.Pinned (names Rest)
open Aggregate.Iop.Fidelity.Built (asked value regCall regCells chained playCells tree built Short)
open Aggregate.Iop.Entries (gives classOf)
open Common (Bytes)

attribute [local irreducible] Shown.System.whole

variable {F₀ : Fixed Nw} {file : ℕ → List UInt8} {P : ℕ → Tie.Cert} {sol : Solver}

theorem systems_ok (hT : Tabled F₀ file) : Shown.Ok (systems' F₀ file) doms :=
  (Pinned.ok_tabled pinned_tables _ file hT.1 hT.2).1
theorem Premises.tabled (h : Premises F₀ file P) : Tabled F₀ file := ⟨Pinned.tabled file h.1, h.2.1⟩

theorem names_claim (F : Fixed Nw) (T : Table) (o : Sub) (w c) :
    ((o.claim F T).bundle F w).nm c = (o.entry c, o.roll c) := by
  rw [Outer.Claim.bundle, Outer.Claim.names, entries_claim]
  simp only [Sub.claim]
  rfl

theorem value_congr {a b : ℕ → ℕ → BitVec 64} (h : ∀ k < 16, ∀ x, a k x = b k x) :
    Ring.read (limit := 4096) a = Ring.read (limit := 4096) b := by
  ext t g v
  simp only [Ring.read, Matrix.of_apply, Digest.Poly.of_apply, show a (v.val % 16) = b (v.val % 16) from
    funext (h _ (by omega))]

/-- The native runs where the outer relation holds. -/
theorem native_spec (hP : Premises F₀ file P) {T} {o : Sub} {w c} (hl : ¬ Refuses o.list)
    (hr : Outer.Relation (fixed F₀ file P sol) (o.claim (fixed F₀ file P sol) T) w) (hc : c < kOf o.cls) :
    ∃ p : Shown.Play Rest, native F₀ file P sol T o w c = some p ∧ o.cls.val ∈ Rec.bytes ∧
      Pinned.system (Pinned.names F₀) file o.cls.val = some p.y ∧ p.y.pinned.ln = (classOf o.list.length).ln ∧ p.u = limbs.U ∧
      p.call = regCall limbs F₀ (keys o.list) (pairs T o.list) o.salt ∧ p.shard p.c = (o.entry c).t ∧
      p.msgList p.c = texts (o.roll c) ∧
      let D := asked limbs (calls F₀ T o.list o.salt (playCells p))
      let s := p.y.pinned
      (Shown.Ruled (systems' F₀ file) doms (fixed F₀ file P sol).eA D p ∧ Shown.Meets p ∧ Recorded doms D p ∧
        ClaimFold.Holds (MessageClaim.table s.MU s.M s.ln s.k s.key fun j => MessageClaim.word ((p.msgList j).map Subtype.val))
          (Fold.acc limbs embAlg p.σ (s.MU + s.M + 6))) ∧
      p.digested.l.bm = (o.entry c).bm ∧ (∀ k < 16, ∀ x, p.digested.l.clear k x = shownWords (fixed F₀ file P sol) o.cls w c k x) ∧
      ∀ c ∈ p.inner.prefixes ++ p.fold.prefixes, (WalkGame.lastMsg c).1 ≠ [] := by
  have hb := Pinned.mem_bytes hr.2.2.1.1
  obtain ⟨y, hy, -, hln, hch⟩ := Pinned.passes F₀ file P sol o.list (pairs T o.list) o.salt _ c ⟨none, 0, 0⟩ (by decide)
    hP.1 hP.2.1 hl hr.2.2 hc
  obtain ⟨rows, hbm, hcl, ⟨lf, sh⟩, hlen⟩ := hch idle
  have hy : Pinned.system (Pinned.names F₀) file o.cls.val = some y := hy
  have nm := names_claim (fixed F₀ file P sol) T o w c
  rw [nm] at hbm
  refine ⟨_, by rw [native, hy]; rfl, hb, hy, hln, rfl, rfl, congrArg (·.1.t) nm, congrArg (texts ·.2) nm, ?_⟩
  have e := List.take_of_length_le hlen
  rw [← e] at rows
  refine ⟨rows, hbm, hcl, fun c' hc' => (List.mem_append.1 hc').elim (fun a => ?_) fun a => ?_⟩
  · erw [Built.chained_inner sh.leaf] at a
    exact End.lists_solid (Built.lists_chainOf _ _ sh.log).1 sh.log.1 c' a
  · exact End.lists_solid (Built.lists_chainOf _ 65534 sh.fold).1 sh.fold.1 c' a

theorem Proof.forces : Forces := by
  intro F₀ file P sol hP T o w e ht hr hc
  have ok := systems_ok hP.tabled
  obtain ⟨p, hn, hb, hy, hln, hu', hcall, hsh, hmsgList, ⟨hR, hM, hC, hacc⟩, hbm, hwords, -⟩ := native_spec hP ht.1 hr hc
  have hall : challenge F₀ file P sol T o w e = calls F₀ T o.list o.salt (playCells p) := by
    rw [challenge, hn]; rfl
  have unit : Shown.unit p.u = limbs := by rw [hu']; rfl
  rcases Shown.three ok hR hM hC with st | ⟨L, hF, i, hi⟩ | ⟨⟨opened, ha⟩, adm, salt, com, named, cuts⟩
  · exact .inr (.inl (hall ▸ st))
  · obtain ⟨had, ⟨tied, -⟩⟩ := hF.accepted ok hR (unit ▸ hacc)
    have hf := FoldGame.fold_of_admits (Shown.fold_ok_game ok).keys had
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hF.called
    obtain ⟨hQ, hlast⟩ := hF.last u hu
    have tab := FoldGame.g_congr (foldOf p L) (R' := fun c => (p.msgList c).map Subtype.val)
      (R := FoldGame.named (foldReader (systems' F₀ file)) ((List.range p.y.pinned.k).map p.msgList)) fun c hc => by
        simp only [FoldGame.named, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]; rfl
    rw [unit] at hQ hlast
    refine .inr (.inr ?_)
    rw [foldRun, hn, Option.bind_some, Option.mem_def.1 hf, Option.map_some, Option.getD_some, hall]
    dsimp only
    refine ⟨⟨hF.other, ⟨tied.1, tied.2.1, tied.2.2.1, fun a => (hF.other a).elim, fun _ _ a => by cases a⟩,
      u, hu, _, had, rfl, ?_, _, hlast, ?_⟩, ?_, _, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, ?_⟩
    · apply List.eq_nil_of_length_eq_zero
      rw [todo_length, hF.round, Nat.sub_self]
    · rw [← hQ]
    · rw [tab]; exact hacc
    · rw [tab]; exact hi
  · refine .inl ?_
    rw [named] at hbm hwords
    rw [hcall, hsh] at com ha
    rw [hcall] at salt
    rw [hmsgList] at ha
    simp only [innerProof, hn, Option.elim_some]
    exact ⟨o.cls.val, hb, p.y, hy, hln, adm, cuts, salt, com, hbm, (value_congr hwords).symm, opened, ha⟩

theorem gives_short {ρ : List Bytes} (h : ∀ m ∈ ρ, m.length ≤ 207) (bm i) : (gives ρ bm i).length ≤ 207 := by
  rw [gives, List.getD_eq_getElem?_getD]
  cases e : ρ[#{o' ∈ bm | o' < i}]? with
  | none => simp
  | some m => exact h m (List.mem_of_getElem? e)

theorem tree_rows (ks ps σ t) : (tree F₀ ks ps σ t).rows =
    Built.rowsOf F₀.eA (Built.shard F₀ ks ps t) := by simp only [tree]

theorem good_of_runs (hT : Tabled F₀ file) {T} {π : InnerProof} {digest} (ht : Taken T π.list)
    (hm : ∀ m ∈ π.roll, m.length ≤ 207) (hr : Runs F₀ file T π digest)
    (no : ¬ Bad F₀ file (asked limbs (calls F₀ T π.list π.salt π.calls))) : ∃ clear table,
      let S := Built.shard F₀ (keys π.list) (pairs T π.list) π.entry.t
      let l : Decode.InnerStmt := ⟨Built.rowsOf F₀.eA S, π.entry.bm, gives π.roll π.entry.bm, clear⟩
      Decode.Derived F₀.eA S l ∧ l.Good table ∧ digest = Ring.read clear := by
  have ok := systems_ok hT
  obtain ⟨f1, f2⟩ := Built.built_fields limbs F₀
  obtain ⟨b, hb, y, hy, hln, adm, -, salt, com, hbm, hdig, opened, ha⟩ := hr
  rw [keys] at salt com ha ⊢
  have hys : y ∈ systems' F₀ file := List.mem_filterMap.2 ⟨b, hb, hy⟩
  have hkind := Shown.kindOf_eq ok hys adm
  have leaf : (proofs F₀ file).inner π.chain.start := fun h => by
    change (Shown.innerReader _ doms).head _ = none at h
    rw [Shown.head_eq hkind] at h; cases h
  have holds := not_not.1 fun a => no (.inr ⟨_, ha, (if_pos leaf).mpr a⟩)
  have C := Pinned.called (F := built limbs F₀) (ps := pairs T π.list) (σ := π.salt)
    (D := asked limbs (calls F₀ T π.list π.salt π.calls)) hT.1 hT.2 (by decide) hb hy hln ht.1 f1 f2 rfl fun c hc => by
      refine Built.agrees_asked ?_
      have := Built.regCells_length limbs F₀ (π.list.map Prod.fst) (pairs T π.list) π.salt
        (by rw [List.length_map]; exact short ht.1)
      rw [calls, keys, List.take_append, List.take_of_length_le (this.trans (Nat.sub_le _ _))]
      exact List.mem_append_left _ hc
  generalize asked limbs (calls F₀ T π.list π.salt π.calls) = D at *
  obtain ⟨a, -, hg⟩ := holds _ (Option.mem_def.2 (Shown.head_eq hkind)) _
    ((Shown.isC0_msgList _ _ _ _ _ _).1 (C.words _ _ adm salt com).2)
  have msgList := Shown.End.texts_val _ hm
  have good : Decode.InnerStmt.Good ⟨_, (y.kind.head π.chain.start).M.bm, fun i => MessageClaim.msgOf ((texts π.roll).map Subtype.val)
    (16 + #{j ∈ (y.kind.head π.chain.start).M.bm | j < i}), (y.kind.head π.chain.start).clear⟩ _ := hg
  rw [hbm, msgList, show (fun i => MessageClaim.msgOf π.roll (16 + #{j ∈ π.entry.bm | j < i})) = gives π.roll π.entry.bm from
    funext fun i => by rw [MessageClaim.msgOf, if_neg (by omega), Nat.add_sub_cancel_left, gives]] at good
  have der := C.derived π.entry.t π.entry.bm (gives π.roll π.entry.bm) (y.kind.head π.chain.start).clear
    fun i _ => gives_short hm _ i
  rw [← Built.shard_eq f1, f2, tree_rows] at der
  obtain ⟨table, good⟩ : ∃ table, Decode.InnerStmt.Good ⟨(tree F₀ (π.list.map Prod.fst) (pairs T π.list) π.salt π.entry.t).rows,
    π.entry.bm, gives π.roll π.entry.bm, (y.kind.head π.chain.start).clear⟩ table := ⟨_, good⟩
  rw [tree_rows] at good
  exact ⟨_, table, der, good, hdig⟩

theorem true_of_folds (ok : Shown.Ok (systems' F₀ file) doms) {cs π} {c : Evaluation} (h : Folds F₀ file cs π c)
    (hold : ClaimFold.Holds c.2.1 c.2.2) (no : ¬ Bad F₀ file (asked limbs π.calls)) : ∀ c ∈ cs, ClaimFold.Holds c.2.1 c.2.2 := by
  obtain ⟨other, tied, u, hu, f, had, rfl, todo, v, hv, rfl⟩ := h
  intro c hc
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hc
  refine (all_true_iff ((Shown.fold_ok_game ok).systems _ had.2.1).1 _).2 (fun c hc => ⟨?_, fun i hi => ?_⟩) j <;>
    by_contra h <;> refine no (.inr ⟨⟨π.chain, π.rolls, default, fun _ => none⟩,
      ⟨tied, u, hu, (if_neg other).mpr ⟨f, had, todo, v, hv, hold⟩⟩, (if_neg other).mpr ⟨f, had, c, hc, ?_⟩⟩)
  exacts [.inl h, .inr ⟨i, hi, h⟩]

theorem Proof.outside : Outside := fun _ _ hT => ⟨fun _ _ _ => good_of_runs hT, fun _ _ _ => true_of_folds (systems_ok hT)⟩

theorem Proof.fidelity : Fidelity := fidelity_of forces
theorem Proof.below : Below := below_of forces
theorem Proof.joined : Joined := joined_of forces
theorem Proof.joinedOnDemand : JoinedOnDemand := fun F₀ file P sol b S U n B hs h hB =>
  (onDemand _ sol hs b S U n B hB).1.trans (add_le_add le_rfl (sum_le_sum fun _ _ => add_le_add le_rfl
    (below F₀ file P sol b S _ h).1))
theorem Proof.joinedQuantum : JoinedQuantum := by
  intro F₀ file P sol b S U W _ K F G i g A q d n a e ha he hs h hA M aim
  exact (@headlineQuantum _ sol hs b S U W _ K i g A q d n a e ha he hA).trans (add_le_add le_rfl (sum_le_sum fun _ _ =>
    add_le_add le_rfl (below F₀ file P sol b S _ h).1))
theorem Proof.events : Events := events_of outside

theorem Proof.idealHash : IdealHash := by
  intro F₀ file hT Mem _ _ _ k A ψ q d n hA hψ
  have ok := systems_ok hT
  have h := inner_end sorts _ _ Mem (Shown.innerReader _ doms) (foldReader _) (base doms) (Shown.uniform _ doms)
    (Shown.inner_ok pinned_tables ok) (Shown.fold_ok ok)
  have pos : (0 : ℚ) ≤ nums.κ := by simp [nums, FoldGame.tableOne]
  have h2 := h.2 k (fun _ _ => nums.κ) A ψ q d n
    ⟨fun _ _ => pos, fun _ _ ch _ _ _ hr _ => (h.1.lines ch).2 hr.2.1⟩ hA hψ
  have luck : A.lucky ψ (fun _ _ => nums.κ) ≤ n / 2 ^ 218 :=
    (CompileOuter.lucky_le_calls pos (fun _ _ => le_rfl) hA hψ).trans (le_of_eq (by
      simp [nums, FoldGame.tableOne]; ring))
  refine ⟨fun hq => (h2.2 hq).trans (add_le_add luck le_rfl), fun a e ha he => (h2.1 a e ha he).trans ?_⟩
  generalize A.lucky ψ (fun _ _ => nums.κ) = x at luck
  generalize nums = N
  have amp0 (κ : ℝ) : 0 ≤ amp N q d n κ := by unfold amp r0; positivity
  have a1 := amp0 N.κ
  have a2 := amp0 0
  unfold yBound r0
  gcongr

theorem rooted {F₀ file P sol b S} (hP : Premises F₀ file P) (h : (form (fixed F₀ file P sol) b S).Held) (y)
    (hy' : Candidate.Passes y h) : Aggregate.Built.Rooted (Built.saltOf y.sub.salt)
      (challenge F₀ file P sol h.table y.sub y.wit y.pair) := by
  obtain ⟨o, w, e⟩ := y
  obtain ⟨⟨_, htaken⟩, hrel, hmem⟩ := hy'
  dsimp only at htaken hrel hmem
  have hl := htaken.1
  have hfit : S.fits h.salt (keys o.list) o.salt := by_contra fun a =>
    empty_fails _ _ w (by have := hrel; simp only [form, if_neg a] at this; exact this)
  have hr : Outer.Relation (fixed F₀ file P sol) (o.claim (fixed F₀ file P sol) h.table) w := by
    have := hrel; simp only [form, if_pos hfit] at this; exact this
  obtain ⟨⟨j, m⟩, hp, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨-, hlt, -⟩ := leaf_spec _ h.table o hl hr hp
  obtain ⟨p, hn, hb, hy, -, hu, hcall, -, -, ⟨-, -, ⟨l, hl', -, -, ⟨la, -⟩, lb, ag⟩, -⟩, -, -, solid⟩ := native_spec hP hl hr hlt
  have hys : p.y ∈ systems' F₀ file := List.mem_filterMap.2 ⟨_, hb, hy⟩
  obtain ⟨-, -, t1, t2, -⟩ := ((systems_ok hP.tabled).systems _ hys).2.2.2.1
  have unit : Shown.unit p.u = limbs := by rw [hu]; rfl
  rw [unit, hcall] at la lb
  have hall : challenge F₀ file P sol h.table o w (key o.list j, m) = calls F₀ h.table o.list o.salt (playCells p) :=
    congrArg (fun r : Option (Shown.Play Rest) => calls F₀ h.table o.list o.salt (r.elim [] playCells)) hn
  change Aggregate.Built.Rooted (Built.saltOf o.salt) (challenge F₀ file P sol h.table o w (key o.list j, m))
  rw [hall]
  refine ⟨_, _, _, _, _, _, la, lb, fun a => t2 (Fields.word_injOn (show _ < 2 ^ 64 by omega)
    (show _ < 2 ^ 64 by norm_num) a), fun c hc => ⟨solid c hc, let ⟨_, hv, _⟩ := ag c hc; (asked_some hv).1⟩,
    fun c hc => ?_⟩
  rcases List.mem_append.1 (List.mem_of_mem_take hc) with hc | hc
  · left
    simp only [regCells, Built.Tree.cells, List.mem_append, List.mem_flatMap, List.mem_map] at hc
    rcases hc with ⟨t, -, hc⟩ | ⟨_, -, _, -, rfl⟩
    · generalize (regCall limbs _ _ _ _).com t = z at hc
      cases z with
      | none => cases hc
      | some z =>
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨_, _, rfl, .head _⟩
        · obtain ⟨_, -, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc
          exact ⟨_, _, rfl, .tail _ (.head _)⟩
    · exact ⟨_, _, rfl, .head _⟩
  · rw [Built.cells_eq (Option.mem_def.1 hl')] at hc
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_flatMap, hcall] at hc
    rcases hc with (⟨_, -, rfl⟩ | ⟨q, hq, rfl⟩) | (rfl | ⟨_, -, rfl⟩) | ⟨_, -, rfl | ⟨_, -, rfl⟩⟩
    · exact .inl ⟨_, _, rfl, .tail _ (.head _)⟩
    · exact .inr ⟨q, List.mem_append.2 hq, rfl⟩
    · exact .inl ⟨_, _, rfl, .head _⟩
    · exact .inl ⟨_, _, rfl, .head _⟩
    · exact .inl ⟨_, _, rfl, .tail _ (.head _)⟩
    · exact .inl ⟨_, _, rfl, .tail _ (.head _)⟩

theorem Proof.realTarget : RealTarget := fun F₀ file P sol b S H h y hy hc =>
  Built.Proof.roots.1 _ _ (rooted H h y hy) ((clash_iff _).2 (by simpa only [Form.Layers.Collides, layers] using hc))

theorem Proof.chained : Chained := fun _ _ _ _ _ _ H h y hy => rooted H h y hy

end Aggregate.RingForm
