import MoulinMajority.Counted.Proof.Coordinator.GateReplyTwin
import MoulinMajority.Counted.Proof.Coordinator.GateWord
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Cheaters.Gate
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs Function
open Cost.Data (code)
open MoulinMajority.Approvals (D Report File Grant Trace hashed holding certified ownRecord labelOf titleOf pass starting respond)
variable {G : Setup} {E : Library} {δ : ENNReal} {φ : Fees} {X Y : Type} {v w : Val} {a b j m n n' n'' s β π : ℕ}
  {r : _root_.Cost.Rep X}
variable (k : Kit G)

theorem respond_moves : Moves k (2 ^ 17 + 2 ^ 15) (moved fun x : ℕ × Bytes × Bytes => (.reply x.1 x.2.1 x.2.2 : ByteMove G)) (fun β j _ => stands k β j j)
    (fun x => respond k x.1 x.2.1 x.2.2) back ⟨9 * 2 ^ 40, 38912, 0, 544, 1, 0, 5, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j hj x w h => ?_, ?_⟩
  · dsimp only at h ⊢
    have : Has _ x w := ⟨h⟩
    apply dLe
    · rw [respond_eq]
      have X : Has (sized β) x w := ⟨h.1⟩
      apply dGet; intro s
      apply dCases (evTrace (ev_snd s.ok) (i := x.1) got)
      · intro q; rw [q]; exact dFail
      intro τ q; rw [q]; dsimp only [Option.elim]
      have N : τ.a.n ≤ j := s.ok.2.2.2 _ (List.mem_of_getElem? q)
      apply dNeed (evIs gotCode); intro _
      apply dIte (evAnd (evStores (β := β) got) (evNot (evMissing (evReadAt (a := j) (b := j) got (evHost (h := gotCode)) (evLong (a := 520) got)))))
      · intro _
        apply dBind (stands k β (j + 1) (j + 1)) (r := any)
        swap; · exact fun _ => dFail
        have Z : Ev E (pair (pair w s.w) τ.w) s.a (stands k β j j) _ _ := got
        exact dSet (evState (logsUp Z) ((kill_makes k).call (evOn Z (x := (x.1, τ.a)) (evBoth got (evEmpty trivial)) q))
          ⟨by simpa using (grownUp Z).1, fun y u => (List.mem_or_eq_of_mem_set u).elim ((grownUp Z).2 y) fun e => e ▸ N.trans j.le_succ⟩)
      intro _
      unfold replying
      apply dNext ((before_does k).call (x := (τ.a, x.2.1)) (evBoth got got)); intro d
      apply dNext
      · apply dHashed (evParts (evCons (evLong (evLabel "view")) (evCons (evLong (a := 520) got) (evCons got (evNil (k := 0))))))
        exact bitsBig E (by decide +kernel)
      intro dg
      apply dLet ((after_makes k).call (x := (τ.a, x.2.1, x.2.2)) (evBoth got (evBoth got got))); intro r e
      rw [← e]
      apply dBind (stands k β j (j + 1))
      · apply dModify; intro z
        have Z := evPinned (E := E) (v := pair (pair (pair (pair (pair w s.w) τ.w) d.w) dg.w) r.w) z.ok
        have T : Ev E (pair (pair (pair (pair (pair (pair w s.w) τ.w) d.w) dg.w) r.w) z.w)
            ({ τ.a with r := r.a, n := τ.a.n + 1, digest := dg.a } : Trace G) (trace β) _ _ :=
          (evBoth (x := τ.a.party) got (evBoth (x := encode τ.a.parts) got (evBoth (x := r.a) got (evBoth (x := τ.a.new) got
            (evBoth (x := τ.a.makes) got (evBoth (x := τ.a.joins) got (evBoth (evNext (n := τ.a.n) got (by omega))
            (evBoth (x := dg.a) got (evEmpty (r := any) (x := ()) trivial))))))))).as fun _ => id
        exact evState (evLogs Z) ((set_makes k).call (evOn Z (x := ((x.1, _), τ.a)) (evBoth (evBoth got T) (evEmpty trivial))
          ⟨z.ok.2.2 ▸ q, rfl, rfl⟩)) ⟨by simpa using (grownUp Z).1, fun y u =>
            (List.mem_or_eq_of_mem_set u).elim ((grownUp Z).2 y) fun e => e ▸ Nat.succ_le_succ N⟩
      intro o
      apply dNext (dPass (y := x) (a := β) 5 got rfl h.2 rfl fun _ _ => back_of); intro y
      apply dIte (evAnd (evStores (β := β) got) (Ev.comp (r := back) got (more_made.spec E _)))
      · intro _
        apply dNext ((keyHash_does k).call (evFiled got)); intro p
        apply dBind (stands k β (j + 1) (j + 1)) (r := any)
        swap; · exact fun _ => dPure got
        apply dModify; intro z
        have Z := ev_snd (E := E) (v := pair (pair (pair (pair (pair (pair (pair (pair w s.w) τ.w) d.w) dg.w) r.w) o.w) y.w) p.w) z.ok
        have P : Ev E (pair (pair (pair (pair (pair (pair (pair (pair (pair w s.w) τ.w) d.w) dg.w) r.w) o.w) y.w) p.w) z.w)
            (τ.a.party, (⟨τ.a.new, dg.a, r.a.rho, r.a.t, r.a.name⟩ : Report)) (_root_.Cost.both seat report) _ _ :=
          evBoth got (evReport (r := ⟨τ.a.new, dg.a, r.a.rho, r.a.t, r.a.name⟩)
            ⟨(hash_iff.1 τ.ok.1.2.2.2.1).2, (hash_iff.1 dg.ok).2, r.ok.2.2.1⟩ (evNew (codePair (h := gotCode)
            (h' := codePair (h := gotCode) (h' := codePair (h := keyOf (flat got)) (h' := codePair (h := vectorOf (flat got))
            (h' := nameOf (flat got))))))))
        exact evState (logDisk (evLogs Z) P) ((store_makes k).call (evOn Z P)) (z.ok.2.2 :)
      · exact fun _ => dPure got
    · exact paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Cheaters.Gate
