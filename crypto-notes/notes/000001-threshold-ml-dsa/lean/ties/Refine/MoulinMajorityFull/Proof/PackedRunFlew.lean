import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.PackedGivenCalls
import Refine.MoulinMajorityFull.Proof.PackedProgSendBase
import Refine.MoulinMajorityFull.Proof.PackedRunFlow
import Refine.MoulinMajorityFull.Proof.PackedShapeLayoutRead
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
open Refine.MoulinMajorityFull.Packed MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

def further (t : MoulinMajority.Task G) (n : ℕ) : List (MoulinMajority.Field G) := (codeFields (t.rounds.getD (n - 1) [])).drop (giveAt n + 1)
def nextW (C : Setting G Self S) (V' : Dealt) (r : Broadcast G) (n : ℕ) (mw : Prog) : Prog := (landW C.t C.party V' r n mw).settle
def landS (t : MoulinMajority.Task G) (n : ℕ) (r : Broadcast G) (ms : Prog) : Prog :=
  if n = 7 then ms.land ((List.range (256 * t.attempts)).map fun j => (r.sum j).1) else ms

structure Flew (C : Setting G Self S) (n : ℕ) (γ : ℕ → Broadcast G) (s : S) (c : packed.program.Packed) (mw ms : Prog)
    (r : Broadcast G) (s' : S) (c' : packed.program.Packed) (ms' : Prog) : Prop where
  views : C.R.Keeps n s s'
  agrees : Agrees C.t n (C.V s) (C.V s')
  cx : ∀ j < 2816 * C.t.candidates, nonceMask C.t C.i (C.p.own s') j = nonceMask C.t C.i (C.p.own s) j
  pk : Is c' C.t C.party C.keeps (C.V s') (valsQ C.t C.i (C.p.own s')) (covers C.t C.i (C.p.own s')) (update γ n r) (n + 1)
    (nextW C (C.V s') (update γ n r 3) n mw) ms'.settle
  grows : (landS C.t n r ms).Grows ms' (2 ^ 24) ∧ (landS C.t n r ms).Quiet ms' ∧ (∀ w, ms'.wait w = false) ∧
    ms'.kept.length ≤ ms.kept.length + 2 ^ 24
  ext : Ext c.wide c'.wide ∧ Ext c.summed c'.summed
  named : c'.named = c.named ∧ c'.next.val = c'.named.val.length
  reads : ∀ e ∈ c'.reads.val, e.1.val < placesTo C.t (n + 1)
  six : n = 6 → ∀ e ∈ c.named.val.drop c.next.val, c'.read_at e.1 ⦃ x => if C.party then x.val = [] else
    Tab IsP x.val (C.t.slots * e.2.1.covers.val.length) fun j => C.R.read s' (e.1.val - placesTo C.t 6 + j / C.t.slots) (j % C.t.slots) ⦄
  records : c'.wide.claims = c.wide.claims

omit X in
theorem fields_at {t : MoulinMajority.Task G} (hk : t.slots ≠ 0) {n : ℕ} (h3 : 3 ≤ n) (h11 : n ≤ 11) : codeFields (t.rounds.getD (n - 1) []) =
    (if n = 7 then [.sum t.dealers [(false, 256 * t.attempts)]] else []) ++ .packed n :: further t n := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> first | exact absurd rfl hk | skip
  interval_cases n <;> rfl
omit X in
theorem further_eq {t : MoulinMajority.Task G} (hk : t.slots ≠ 0) : further t 3 = [.echo "dealt" t.partyList (holders t true),
      .toCoordinator (t.rounders.sort (· ≤ ·)) [(true, 2816 * t.candidates)], .word 64] ∧
    further t 4 = [.octets (t.rounders.sort (· ≤ ·)), .toCoordinator (holders t true) [(false, 40), (true, 40)]] ∧
    further t 5 = [] ∧ further t 6 = [] ∧ further t 7 = [.image (1536 * t.attempts)] ∧ further t 8 = [] ∧ further t 9 = [] ∧
    further t 10 = [] ∧ further t 11 = [.echo "held" t.partyList (holders t true)] := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _ <;> first | exact absurd rfl hk | skip
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Refine.MoulinMajorityFull.PackedRun
