import Gyre.Async.Proof.Digests.NamedSend
import Gyre.Async.Proof.Signing.LuckGame
import Gyre.Async.Quantum.Proof.Hashed.KeepBase
import Gyre.Async.Quantum.Proof.Hashed.Opens
import Gyre.Async.Quantum.Proof.Hashed.TurnBase
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow.Mir
open Gyre.Async.Arith Gyre.Async Gyre.Async.Rename Gyre.Async.Both Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical Gyre.Async.Hashed.Opening Gyre.Async.Opening
section
variable {P A : Type} {O O' : Opn P A} (h : O.G = O'.G)
include h
theorem hd_congr : O.hd = O'.hd := funext fun _ => by simp only [Opn.hd, h]
theorem stmt_congr : O.stmt = O'.stmt := funext fun _ => by simp only [Opn.stmt, hd_congr h]
theorem sts_congr : O.sts = O'.sts := funext fun _ => by simp only [Opn.sts, stmt_congr h]
theorem dg_congr : O.dg = O'.dg := funext fun _ => by simp only [Opn.dg, sts_congr h]
theorem entry_congr : O.entry = O'.entry := funext fun y => by cases y <;> simp only [Opn.entry, sts_congr h]
theorem signed_congr : O.signed = O'.signed := funext fun y => by cases y <;> simp only [Opn.signed, stmt_congr h]
theorem check_congr (s st j) : O.pf s st 1 j = O'.pf s st 1 j := funext fun _ => by simp only [Opn.pf, dg_congr h, if_true]
end
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {O O' : Opn ℕ (V L)} {h h' : In (V L) → Ans L}
  {D D' : Finset (In (V L) × Ans L)}
def Agree (p : Game.Setup L) (O O' : Opn ℕ (V L)) : Prop :=
  O.G = O'.G ∧ (∀ s st j k, ¬ p.pair s j k → O.V s st j k = O'.V s st j k) ∧ O.S = O'.S
theorem Agree.pf (a : Agree p O O') (s st run j y) : p.veil s j (O.pf s st run j y) = p.veil s j (O'.pf s st run j y) := by
  simp only [Setup.veil, Opn.pf, dg_congr a.1, Proof.mk.injEq, true_and, and_true]
  split_ifs
  · rfl
  refine List.ext_getElem (by simp [Setup.veiled]) fun k _ _ => ?_
  simp only [Setup.veiled, Opn.hashes, List.getElem_mapIdx]
  split_ifs with e
  · rfl
  · rw [a.2.1 _ _ _ _ e]
theorem Agree.pay (a : Agree p O O') (s j) (hide : Prop) (y) :
    p.veilPay s j hide (O.pay s j y) = p.veilPay s j hide (O'.pay s j y) := by
  cases y <;> simp only [Opn.pay, Setup.veilPay, a.pf, hd_congr a.1, stmt_congr a.1, sts_congr a.1, dg_congr a.1,
    entry_congr a.1, check_congr a.1, a.2.2]

def Test : In (V L) → Prop | .leaf .. | .list _ | .node .. | .vec .. => True | _ => False
section
variable (hD : Apart D) (hD' : Apart D') (e : ∀ x y, Test x → ((x, y) ∈ D ↔ (x, y) ∈ D'))
include hD hD' e
theorem find_congr {d x} (t : Test x) : find D d = some x ↔ find D' d = some x :=
  ⟨fun f => let ⟨y, h1, h2⟩ := find_mem f; h2 ▸ find_eq hD' ((e x y t).1 h1),
    fun f => let ⟨y, h1, h2⟩ := find_mem f; h2 ▸ find_eq hD ((e x y t).2 h1)⟩
theorem find_bind {β : Type} {φ : In (V L) → Option β} (hφ : ∀ x, ¬ Test x → φ x = none) (d) :
    (find D d).bind φ = (find D' d).bind φ := Option.ext fun a => by
  have t {x} (k : φ x = some a) : Test x := by_contra fun n => by rw [hφ x n] at k; cases k
  simp only [Option.bind_eq_some_iff]
  exact ⟨fun ⟨x, f, k⟩ => ⟨x, (find_congr hD hD' e (t k)).1 f, k⟩, fun ⟨x, f, k⟩ => ⟨x, (find_congr hD hD' e (t k)).2 f, k⟩⟩
theorem below_congr : ∀ k d n, below D k d n = below D' k d n
  | 0, _, _ => rfl
  | k + 1, d, n => by
    simp only [below, below_congr k]
    exact find_bind hD hD' e (fun x t => by cases x <;> first | rfl | exact (t trivial).elim) d
theorem sliceIn_congr (z d) : sliceIn D z d = sliceIn D' z d :=
  find_bind hD hD' e (fun x t => by cases x <;> first | rfl | exact (t trivial).elim) d
theorem halves_congr (z) : halves D z = halves D' z :=
  find_bind hD hD' e (fun x t => by cases x <;> first | rfl | exact (t trivial).elim) _
theorem leafIn_congr (z j) : leafIn D z j = leafIn D' z j := by
  simp only [leafIn, halves_congr hD hD' e, below_congr hD hD' e, Option.bind_assoc]
  refine congrArg _ (funext fun y => congrArg _ (funext fun d => ?_))
  exact find_bind hD hD' e (fun x t => by cases x <;> first | rfl | exact (t trivial).elim) d
theorem keyIn_congr (z) : keyIn D z = keyIn D' z := by
  simp only [keyIn, halves_congr hD hD' e, Option.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  exact find_bind hD hD' e (fun x t => by cases x <;> first | rfl | exact (t trivial).elim) _
theorem sumIn_congr (z j) : sumIn D z j = sumIn D' z j := by
  simp only [sumIn, below_congr hD hD' e]
  refine congrArg _ (funext fun d => ?_)
  split_ifs
  iterate 2 rfl
  exact find_bind hD hD' e (fun x t => by cases x <;> first | rfl | exact (t trivial).elim) d
theorem openStub_congr : openStub D = openStub D' := funext fun z => by
  simp only [openStub, filled, sliceIn_congr hD hD' e]
theorem openRoot_congr : openRoot D = openRoot D' := funext fun r => by
  have e1 : Fills D = Fills D' := funext₂ fun _ _ => by simp only [Fills, below_congr hD hD' e]
  have e2 : filled D = filled D' := funext₂ fun _ _ => by simp only [filled, sliceIn_congr hD hD' e]
  have e3 : leafIn D = leafIn D' := funext₂ (leafIn_congr hD hD' e)
  have e4 : sliceIn D = sliceIn D' := funext₂ (sliceIn_congr hD hD' e)
  have e5 : halves D = halves D' := funext (halves_congr hD hD' e)
  have e6 : keyIn D = keyIn D' := funext (keyIn_congr hD hD' e)
  have e7 : sumIn D = sumIn D' := funext₂ (sumIn_congr hD hD' e)
  unfold openRoot
  rw [e1, e2, e3, e4, e5, e6, e7]
theorem openVec_congr (t : Tabled h D) (t' : Tabled h D') (s st j k) : openVec D s st j k = openVec D' s st j k := by
  funext ⟨xs, d⟩
  have f {d y} := find_congr hD hD' e (d := d) (x := .vec (s, st, j, k) y) trivial
  by_cases n : xs = []
  · subst n
    rcases openVec_cases (D := D) (s := s) (st := st) (j := j) (k := k) d with e1 | ⟨y, f1, n, e1⟩
    · rcases openVec_cases (D := D') (s := s) (st := st) (j := j) (k := k) d with e2 | ⟨y, f2, n, -⟩
      · rw [e1, e2]
      · exact absurd (congrArg Prod.fst ((openVec_nil (f.2 f2) n).symm.trans e1)) n
    · rw [e1, openVec_nil (f.1 f1) n]
  by_cases f1 : ∃ d', find D d' = some (.vec (s, st, j, k) (xs, d))
  · obtain ⟨d', f1⟩ := f1
    rw [openVec_back t f1 n, openVec_back t' (f.1 f1) n]
  · rw [openVec_other n (not_exists.1 f1), openVec_other n fun d' f2 => f1 ⟨d', f.2 f2⟩]
end

section
variable (e : ∀ x, ¬ Test x → h' x = h x)
include e
theorem link_congr : ∀ v y k, link h' y k v = link h y k v
  | [], _, _ | [_], _, _ => rfl
  | _ :: _ :: v, y, k => by rw [link, link, e (.next ..) id, link_congr v]
theorem muls_congr : muls h' = muls h := funext fun x => by
  simp only [muls, link_congr e, fun a b c d f => e (.prove a b c d f) id, fun a b c => e (.next a b c) id]
theorem calls_congr {τ τ' x} (c : Luck.IsChain x) : calls h' τ' x = calls h τ x := by
  cases x <;> first | exact c.elim | simp only [calls, link_congr e, fun a b c => e (.deal a b c) id, fun a b => e (.totals a b) id,
    fun a => e (.kings a) id, fun a b c d f g => e (.check a b c d f g) id]
end
theorem link_free : ∀ v y k, ∀ x ∈ linkPts h y k v, ¬ Test x
  | [], _, _, _, e | [_], _, _, _, e => nomatch e
  | _ :: _ :: v, y, k, x, e => by
    rcases List.mem_cons.1 e with rfl | e
    exacts [id, link_free v _ _ x e]
theorem ptsD_free {s i H} : ∀ x ∈ ptsD h s i H, ¬ Test x :=
  List.forall_mem_cons.2 ⟨id, List.forall_mem_cons.2 ⟨id, link_free _ _ _⟩⟩
theorem ptsM_free {s ds st j pf} : ∀ x ∈ ptsM h s ds st j pf, ¬ Test x :=
  List.forall_mem_cons.2 ⟨id, List.forall_mem_cons.2 ⟨id, link_free _ _ _⟩⟩
theorem ptsK_free {s st j pf} : ∀ x ∈ ptsK h s st j pf, ¬ Test x := by
  unfold ptsK
  cases pf.dg
  exacts [fun _ e => (nomatch e), List.forall_mem_cons.2 ⟨id, List.forall_mem_cons.2 ⟨id, link_free _ _ _⟩⟩]
theorem getD_free {o : Option (List (In (V L)))} (k : ∀ l ∈ o, ∀ x ∈ l, ¬ Test x) : ∀ x ∈ o.getD [], ¬ Test x := by
  cases o
  exacts [fun _ e => (nomatch e), k _ rfl]
theorem chain_free {c x b} : ∀ z ∈ chainPts p h c x b, ¬ Test z := by
  unfold chainPts
  split
  case h_2 => exact ptsD_free
  case h_8 =>
    intro z hz
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hz)
    exact id
  case h_10 =>
    refine getD_free fun l hl => ?_
    obtain ⟨r, -, hl⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨pub, -, hl⟩ := Option.bind_eq_some_iff.1 hl
    obtain ⟨y, -, hl⟩ := List.exists_of_findSome?_eq_some hl
    split at hl <;> cases hl
    exact ptsM_free
  case h_12 => exact fun _ e => nomatch e
  all_goals
    refine getD_free fun l hl => ?_
    simp only [Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
  · obtain ⟨_, -, _, -, rfl⟩ := hl; exact ptsD_free
  iterate 4 obtain ⟨_, -, rfl⟩ := hl; exact ptsD_free
  · obtain ⟨_, -, _, -, _, -, rfl⟩ := hl; exact ptsK_free
  · obtain ⟨_, -, rfl⟩ := hl; exact ptsK_free
  · obtain ⟨_, -, _, -, rfl⟩ := hl; exact ptsM_free
theorem msg_free {m} : ∀ z ∈ msgPts h m, ¬ Test z := by
  unfold msgPts
  split
  exacts [ptsK_free, fun _ e => nomatch e]

theorem named_loc {τ τ' ς ς' σ σ' a pid b x'} (e : named p τ ς σ a = some (.loc pid b)) (hb : ∀ s l y, b ≠ .send s l y)
    (hx : State.running σ' pid = some x') : ∃ b', named p τ' ς' σ' a = some (.loc pid b') := by
  cases a with
  | loc pid' b₀ =>
    cases b₀ with
    | send s l y =>
      rw [named, Digests.named_send] at e
      obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      exact (hb _ _ _ rfl).elim
    | deal a =>
      cases a
      case deal =>
        obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
        cases e
        exact ⟨_, Option.map_eq_some_iff.2 ⟨_, hx, rfl⟩⟩
      all_goals cases e; exact ⟨_, rfl⟩
    | arith a =>
      cases a
      case mulSend =>
        obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
        cases e
        exact ⟨_, Option.map_eq_some_iff.2 ⟨_, hx, rfl⟩⟩
      all_goals cases e; exact ⟨_, rfl⟩
    | _ => cases e; exact ⟨_, rfl⟩
  | inject pid q m => cases m <;> cases e
  | approve pid t =>
    cases t
    case committee => cases (Option.ite_none_right_eq_some.1 e).2
    all_goals cases e
  | _ => cases e
end Gyre.Async.Hashed.Follow.Mir
