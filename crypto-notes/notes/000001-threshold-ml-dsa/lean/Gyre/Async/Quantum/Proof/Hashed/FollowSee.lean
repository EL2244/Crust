import Gyre.Async.Proof.Signing.MapStepFactsKeygen
import Gyre.Async.Quantum.Proof.Hashed.FollowDeal
open Gyre.Async.Coupling Gyre.Async.Digests Gyre.Async.Hashed.Follow.Mir Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow.Mir
open Gyre.Async.Arith Gyre.Async Gyre.Async.Rename Gyre.Async.Rename.Alg Gyre.Async.Both Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical
section
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P}
  {T : Sh K A P} {O : Opn P A}
theorem echo_flat (hG : c.Good) {σ} (hr : c.Reachable .none σ) {y} (hy : y ∈ σ.net) {fr st j pf} (e : y.x.2 = .frame fr)
    (hp : fr.pay = .proofEcho st 1 j pf) : pf.hashes = [] := by
  obtain ⟨-, h | ⟨x, hx, -, -, hm⟩⟩ := (Dealing.inv_reach hG hr).net y hy fr e <;> rw [hp] at *
  · cases h
  have hI := Checks.mem_inv c σ (reach_from hr) x hx
  obtain ⟨_, _, -, -, h⟩ := hI.ok _ hm trivial
  exact (((hI.ok _ h).1) rfl).1
theorem pf_flat {s st run j} {pf : Proof P A} (h : run = 1 → pf.hashes = []) : T.pf s st run j pf = pf := by
  unfold Sh.pf
  split_ifs with e
  · obtain ⟨_, _, _, _⟩ := pf
    obtain rfl := h e
    rfl
  · rfl
theorem pay_fixed [Stubs O] (inj : Function.Injective O.S) {s src dst} {y : Pay P A} (h1 : T.m.pay true s src dst (O.pay s src y) = onPay T.m.leaf (O.pay s src y))
    (h2 : ¬ (T.μ.hon s src && T.μ.hon s dst) = true) (h3 : ∀ st j pf, y = .proofEcho st 1 j pf → pf.hashes = []) :
    T.pay true s src dst y = y := by
  cases y <;> simp only [Sh.pay, entry_off _ h2] <;> simp only [Opn.pay, Mv.pay, onPay, Keep.hd_b] at h1
  · rw [(Pay.deal.inj h1).2.1]
  · rw [(Pay.answer.inj h1).2.2]
  · rw [(Pay.forward.inj h1).2.2]
  · refine congrArg _ (List.map_injective_iff.2 inj (.trans ?_ (Pay.complaint.inj h1).2.2))
    simp only [List.map_map, Function.comp_def, stub_eq]
  · exact h1
  · rw [pf_flat]
    exact fun e => h3 _ _ _ (by rw [e])
end
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Z : Pairing I}
theorem give_still (B : Z.Base) {k} (hk : k ≤ Z.n) {s : Sd L} {j q} (h : s.party' j = some q) (hq : Z.S.p.cor q = true) (a v) :
    Z.sh.μ.add s j a v = v := by
  have : Z.sh.μ.Γ s j = 0 := (B.on k hk).link.still s j (.inl fun k' => by
    have k' : (s.party' j).any (fun z => !Z.S.p.cor z) = true := k'
    simp [h, hq] at k')
  refine List.ext_getElem (by simp [Move₃.add]) fun n _ _ => ?_
  simp [Move₃.add, this]
theorem m_cor : Z.sh.m.c.cor = Z.S.p.cor := rfl
theorem m_c : Z.sh.m.c = Z.S.c₁ := rfl
attribute [local irreducible] own Scene.mid Scene.c Setup.circuit Pairing.sh
theorem shut_pay {s src dst} {y : Pay ℕ (V L)} (h3 : ∀ st j pf, y = .proofEcho st 1 j pf → pf.hashes = []) :
    (match Z.sh.pay true s src dst y with | .mulVec st xs _ => .mulVec st (xs.map fun _ => 0) 0 | pay => shut pay) =
      (match y with | .mulVec st xs _ => Pay.mulVec st (xs.map fun _ => (0 : V L)) 0 | pay => shut pay) := by
  cases y <;> try rfl
  · simp only [Sh.pay, shut]
    unfold Mv.whole Mv.leaf
    split_ifs <;> rfl
  · simp only [Sh.pay, shut]
    unfold Mv.whole Mv.leaf
    split_ifs <;> rfl
  · simp only [Sh.pay, Move₂.entry, Move₂.vec]
    split_ifs <;> simp [List.map_const']
  · simp only [Sh.pay, shut]
    rw [pf_flat]
    exact fun e => h3 _ _ _ (by rw [e])
end Gyre.Async.Hashed.Follow.Mir
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Rename Gyre.Async.Base Gyre.Async.Hashed.Follow Gyre.Async.Hashed.Follow.Mir
attribute [local irreducible] own Scene.mid Scene.c Game.Setup.circuit Pairing.sh
theorem seen {L : Type} [Field L] [Algebra Fq L] : Seen L := by
  intro I Z B k hk σ
  have hG := B.lifted.good
  have hr := B.lifted.reach k hk
  unfold see
  refine congrArg₂ _ (congrArg (State.mk [] · _) ?_) ?_
  · simp only [Sh.state, List.map_map]
    refine List.map_congr_left fun y hy => ?_
    have hy' : (⟨y.pid, y.p, (y.x.1, Z.S.O.msg y.x.2)⟩ : Ev ℕ _) ∈ (Z.S.O.state (Z.σ k)).net := List.mem_map_of_mem hy
    obtain ⟨pid, q', q, m⟩ := y
    cases m with
    | obj => simp only [Function.comp_apply, Sh.msg, Both.Move₃.msg, Both.Move₂.msg]
    | give s j v =>
      obtain ⟨_, -, -, -, h⟩ := Basic.net_reach _ _ hr _ hy'
      simp only [Function.comp_apply, Sh.msg, Both.Move₃.msg]
      split_ifs with hq
      · rw [give_still B hk h hq]
      · rfl
    | frame fr =>
      have h3 st j pf (e : fr.pay = .proofEcho st 1 j pf) : pf.hashes = [] :=
        echo_flat hG hr hy' (st := st) (j := j) (pf := Z.S.O.pf fr.sid st 1 j pf) rfl (by simp only [e, Opn.pay])
      simp only [Function.comp_apply, Sh.msg]
      split_ifs with hq
      · have h1 := ((Dealing.inv_reach hG hr).net _ hy' _ rfl).1
        rw [pay_fixed (Mir.inj B).3 (View.pay_corrupt (Mir.rel B) (m_c (Z := Z) ▸ hG) (m_c (Z := Z) ▸ hr) hy' rfl (m_cor (Z := Z) ▸ hq)) (fun e => ?_) h3]
        have := (hon_pair _ _ _).1 e fr.dst (by simp)
        simp only at h1
        simp [h1, hq] at this
      · exact congrArg (fun y => (⟨pid, q', (q, .frame { fr with pay := y })⟩ : Ev ℕ (ℕ × Msg ℕ (V L))))
          (shut_pay (Z := Z) h3)
  · simp only [procs_state, List.flatMap_map]
    refine List.flatMap_congr fun x hx => ?_
    simp only [Sh.proc, List.filterMap_map]
    refine List.filterMap_congr fun y hy => ?_
    have j := Mir.joinedAt_proc Z.sh x
    have e' := Mir.positionOf_proc Z.sh x
    simp only [Sh.proc] at e' j
    cases y <;> try exact Eq.refl none
    case dealt s ks H =>
      simp only [Function.comp_apply, Sh.fact, j, Option.map_map]
      cases e : x.joinedAt s with
      | none => exact Eq.refl none
      | some z =>
        have t := own_totals B hk hx σ hy (Opening.joinedAt_mem e)
        simp only [Option.map_some, Function.comp_apply, t, totalDigs_list (dig_list B), levels_node (dig_node B), totals_mid]
    rename_i s l y
    cases y <;> try exact Eq.refl none
    rename_i H key item
    have e : positionOf x s = Mv.position x.party s := B.placed k hk x hx s l _ (.inl hy)
    obtain ⟨d1, d2⟩ := dig_leaves B fun w hw => record_mono hk _ ((Z.S.met B.ok.ok.ok k).made x hx s l H key item hy w hw)
    have o (D : Digs ℕ (V L)) (u : Option (Leaf ℕ (V L))) : u.toList.map (D.leaf · 0) = (u.map (D.leaf · 0)).toList := by
      cases u <;> rfl
    simp only [Function.comp_apply, Sh.fact, Sh.pay, e', own_mkRoot, ← e, Header.b]
    rw [root_key B fun a => made_len hG hr (w := Z.S.O.proc x) (List.mem_map_of_mem hx)
      (Dealing.mem_positions.2 (View.honest_position a.2.2)) (List.mem_map_of_mem (f := Z.S.O.fact x.party) hy) rfl, mkRoot_mid,
      d1, o, o, d2, levels_node (dig_node B)]
end Gyre.Async.Hashed
