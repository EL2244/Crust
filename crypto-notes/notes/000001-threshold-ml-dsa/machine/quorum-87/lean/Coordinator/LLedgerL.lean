import Coordinator.JLaidP
import Model.PB.AlgVal
import Moulin.JInjA
/-! What the proofs on batches read of the stores. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot Vec
open MM hiding upd
open E2E.RO Fields Spec Classical Lang JPf

/-- The entry of message 19. -/
noncomputable def loadOf (o : Ops) (P : SP) : E2E.Vec := form o.E P.out P.share.sec (.load (rhoAt P.hd.kh) P.hd.K)
structure LaidB (Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop) : Prop where
  blank : ∀ W U o z, Rep W U o none z → z.1.headD 0 = 0
  key : ∀ W U o Q z, Rep W U o (some Q) z → z.1.head? = some 3 ∨ z.1.head? = some 4 → ∀ k, Q.hd.kh = some k → cut z.1 1 8736 = k.pk ++ encQ k.t
  /-- a living process that can still answer -/
  ids : ∀ W U o Q z rid, Rep W U o (some Q) z → (∃ e a m, call o U Q e a m ≠ still Q) → Q.rid = some rid →
    cut z.1 9216 64 = bytesOf rid ∧ cut z.1 9280 64 = bytesOf Q.th
  three : ∀ W U o Q z, Rep W U o (some Q) z → z.1.head? = some 3 → Q.dead = false ∧ Q.cs.isSome ∧ cut z.2 1640 64 = Q.sk
  twin : ∀ W U o P Q z, Rep W U o (some P) z → Rep W U o (some Q) z → z.1.head? = some 3 → Q.hd.kind = .batch → P.hd.kind = .batch ∧ P.round = Q.round ∧
    P.th = Q.th ∧ P.i = Q.i ∧ (U.par P.hd).S.length = (U.par Q.hd).S.length ∧ loadOf o P = loadOf o Q
theorem lb_head {a : Bytes} {n : Nat} (h : a.head? = some n) : rd a.toArray 0 = n := by
  rw [← getD_toList, List.toList_toArray, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, h]; rfl
theorem lb_three {W U o Q} {z : Store} (h : JPf.Rep eng W U o (some Q) z) (t : z.1.head? = some 3) : JPf.Pub eng W U Q z.1.toArray z.2.toArray ∧
    Live U Q z.1.toArray z.2.toArray ∧ ∃ rid cs, Keyed U Q rid z.1.toArray z.2.toArray ∧ Kept3 U o Q rid cs z.1.toArray z.2.toArray := by
  have e := lb_head t
  rcases h.1 with ⟨_, g, _⟩ | ⟨b, ⟨g, _⟩ | ⟨g, _⟩ | ⟨_, c, _, d⟩ | ⟨g, _⟩⟩
  any_goals omega
  exact ⟨b, c, d⟩
theorem lb_has {a : Bytes} {x : Nat} {y : Y} (h : Has a.toArray x (bytesOf y)) : cut a x 64 = bytesOf y := by
  have := h.2; rwa [length_bytesOf] at this
theorem lb_key {k k' : Key} (h : k.pk ++ encQ k.t = k'.pk ++ encQ k'.t) : k = k' := by
  have a := List.append_inj h ((Orc.pk_facts k).1.trans (Orc.pk_facts k').1.symm)
  have b : k.ρ = k'.ρ := rho_inj (by rw [← (Orc.pk_facts k).2.1, a.1, (Orc.pk_facts k').2.1])
  obtain ⟨_, _⟩ := k; obtain ⟨_, _⟩ := k'
  cases b; cases encQ_inj' a.2; rfl
theorem laidB : LaidB (JPf.Rep JPf.eng) where
  blank _ _ _ _ h := h.1
  key W U o Q z h t k e := by
    have u : rd z.1.toArray 0 = 3 ∨ rd z.1.toArray 0 = 4 := t.imp lb_head lb_head
    have := (h.1.resolve_left fun c => by omega).1.key k e
    rwa [ktOf, toList_slice] at this
  ids W U o Q z rid h := fun ⟨e, a, m, n⟩ r => by
    have k : ∀ rid', Keyed U Q rid' z.1.toArray z.2.toArray → _ := fun _ k => by
      cases r.symm.trans k.rid_eq.1; exact And.intro (lb_has k.rid_eq.2) (lb_has k.th)
    rcases h.1 with ⟨_, _, g⟩ | ⟨_, ⟨_, _, _, g⟩ | ⟨_, _, _, _, _, g, _⟩ | ⟨_, _, _, _, _, g, _⟩ | ⟨_, _, _, ⟨_, _, g, _⟩ | ⟨g, _⟩⟩⟩
    · exact absurd (g ..) n
    · rw [g.fresh.1] at r; cases r
    · exact k _ g
    · exact k _ g
    · exact k _ g
    · exact absurd (over_of_dead g ..) n
  three W U o Q z h t := by
    obtain ⟨-, a, _, cs, b, d⟩ := lb_three h t
    have l := d.post.len
    have r := d.round
    have s := b.sk (by
      cases k : Q.hd.kind <;> rw [k] at l
      · omega
      · omega
      · have := r.2.1 k; omega)
    have := s.1.2
    rw [s.2] at this
    exact ⟨a.alive.1, by rw [d.post.cs_eq]; rfl, this⟩
  twin W U o P Q z h h' t b := by
    obtain ⟨p, a, _, _, k, d⟩ := lb_three h t
    obtain ⟨p', a', _, _, k', d'⟩ := lb_three h' t
    have r := p.hdr.par; have r' := p'.hdr.par
    have b' : P.hd.kind = .batch := by
      have e := r.1.symm.trans r'.1
      unfold kindOf at e
      rw [show (U.par Q.hd).kind = .batch from b, show (U.par P.hd).kind = P.hd.kind from rfl] at e
      cases k : P.hd.kind <;> rw [k] at e <;> first | rfl | (dsimp only at e; split at e <;> cases e)
    have f : ∀ {P : SP} {rid cs}, P.hd.kind = .batch → JPf.Pub eng W U P z.1.toArray z.2.toArray → Live U P z.1.toArray z.2.toArray →
        Kept3 U o P rid cs z.1.toArray z.2.toArray → P.hd.K = 32 ∧ (∃ k, P.hd.kh = some k ∧ (ktOf z.1.toArray).toList = keyBytes k) ∧
        W8 z.2.toArray 46760 3968 P.share.sec.p ∧ W8 (sxOf z.2.toArray) 8192 3840 P.out.p ∧ W4 (sxOf z.2.toArray) 1187840 122880 P.out.q := fun {P _ _} b p a d => by
      have K := p.adm.ok.K_ok b
      have u := d.post.out (.inr b)
      obtain ⟨k, e, -⟩ := (d.post.kept b).2
      unfold OutAt outP outQ at u
      rw [show (U.par P.hd).kind = .batch from b, if_pos rfl, K.1] at u
      exact ⟨K.1, ⟨k, e, p.key k e⟩, (a.share (by rw [b]; nofun) (not_not.1 fun n => d.keeps.1.2 ⟨⟨b, K.2⟩, n⟩)).1, u.1, u.2.2.1⟩
    obtain ⟨f1, ⟨_, f2, f3⟩, f4, f5, f6⟩ := f b' p a d
    obtain ⟨g1, ⟨_, g2, g3⟩, g4, g5, g6⟩ := f b p' a' d'
    cases lb_key (f3.symm.trans g3)
    refine ⟨b', a.round.symm.trans a'.round, bytesOf_inj ((lb_has k.th).symm.trans (lb_has k'.th)), Fin.ext (r.2.1.symm.trans r'.2.1),
      r.2.2.2.2.2.2.1.symm.trans r'.2.2.2.2.2.2.1, ?_⟩
    unfold loadOf form
    rw [f1, f2, g1, g2]
    dsimp only
    refine congr (congrArg E2E.Vec.mk (List.map_congr_left fun n m => ?_)) (Basics.flatMap_congr fun a m => List.map_congr_left fun n l => ?_)
    · have := List.mem_range.1 m
      rw [Sig.ZP.ext ((f4.2 n (by omega)).symm.trans (g4.2 n (by omega))), Sig.ZP.ext ((f5.2 n this).symm.trans (g5.2 n this))]
    · have := List.mem_range.1 m; have := List.mem_range.1 l
      rw [E2E.PB.Alg.abar_congr _ (fun i x => E2E.PB.Alg.polyQ_congr fun j y => Sig.ZP.ext ((f6.2 _ (by omega)).symm.trans (g6.2 _ (by omega)))) (by omega)]
end Threshold.Moulin.Out.L
