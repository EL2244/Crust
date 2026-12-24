import Refine.MoulinMajorityFull.Proof.BatchRunGame
import Refine.MoulinMajorityFull.Proof.BatchRunStep
import Refine.MoulinMajorityFull.Proof.CheckExchange
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import MoulinMajority.Proof.Simulation.ShapeDigest
open Common Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S β δ Lz : Type}

omit X in
theorem segs_lengths {m : Prog} {ys : Ys} : ∀ {a : List (List (ℕ × ℕ))} {b : List (List (Fp × Fp))},
    List.Forall₂ (m.SegAt ys) a b → b.map (·.length) = a.map (·.length)
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp only [List.map_cons, h.length, segs_lengths t]

theorem late_turn {I : batch.Preparing Self} {line : Self → Line} {p : Role G S} {At : ℕ → Self → S → Prop}
    {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {member : Bool} {wordOf : S → Vals} {DyAt : S → (ℕ → Fq) → Prop}
    {rOf : S → Broadcast G} (hS : ShowLaw I.openOpenerInst.prepRunningInst line p At t i member wordOf DyAt rOf)
    {K : ℕ} (hK0 : 0 < K)
    {R : β → Outputs Fp → Prop} {ah : Affine → Fp} {plain kept : Array Fp} {pts : Bool → ℕ → Fp}
    (hp : pts false = rd' plain) (hk : pts true = rd' kept) {e : ℕ → Fp}
    {P : Ys → ℕ → ℕ → Fp} {xf : Ys → Tried} {sf : Ys → ℕ → ℕ → ℕ → Fp} {L : ℕ → Ys → List (List (Fp × Fp))}
    {j n : ℕ} (hn : n + j = 9) (hj : j < 3) {ls : List ℕ} (hls : ∃ l ∈ ls, 2 ≤ l)
    (hfl : t.rounds.getD (n - 1) [] = [.sum t.dealers [(false, sizeOf ls * K)]])
    {ee : PreCommit G (β × List OpenedRelation × ℕ)} {m : Prog}
    (hA : ShowsAt t i o R ah plain kept (fun ys => stageLate (pts true) e K (P ys) (xf ys) (j + 1) (L · ys) (sf ys)) ee m n)
    {x : Self} {s : S} (hx : At n x s) (ho : p.own s = o)
    {circ : batch.Circuit} {c : program.Program} (hc : Is c m) (hf : m.Fine pts)
    (hcl : circ.coins.val.length = K)
    (hseg : ∀ j (hj : j < circ.coins.val.length), (segsOf circ.coins.val[j].comparisons).map (·.length) = ls ∧
      (∀ ys, m.SegsAt ys (segsOf circ.coins.val[j].comparisons) (L j ys)) ∧ m.SegsFree (segsOf circ.coins.val[j].comparisons))
    (hfol : member = true → i ∈ t.dealers → m.follows = false)
    (plainR : m.PreTake false (sizeOf ls * K)) (fitR : m.Fits (roomOf ls * K)) (spareR : m.Spare (sizeOf ls * K))
    {r : Usize} (hr : r.val + j = 5)
    {line' : Lz → Line} {Rf : core.result.Result δ End → Lz → Last (β × List OpenedRelation × ℕ) × S → Prop}
    {REST : batch.Circuit × Self × program.Program × core.result.Result Unit End → Result (core.result.Result δ End × Lz)}
    (hnext : ∀ circ' x' c' s' ee' m' (L' : ℕ → Ys → List (List (Fp × Fp))) (r' : Usize), r'.val = r.val + 1 →
      At (n + 1) x' s' → p.own s' = o → wordOf s' = wordOf s → (∀ dy, DyAt s dy → DyAt s' dy) → rOf s' = rOf s →
      Is c' m' → Ext c c' → m'.Fine pts → m'.follows = m.follows → m'.dealt = m.dealt → m.Takes m' (sizeOf ls * K) →
      (∀ k, m.Fits (roomOf ls * K + k) → m'.Fits k) → m.wires ≤ m'.wires → (∀ w, m'.wait w = false) → m.lists <+: m'.lists →
      (∀ w < m.wires, ∀ ys, m'.val ys w = m.val ys w) →
      circ'.blocks = circ.blocks → circ'.coins.val.length = circ.coins.val.length →
      (∀ j (hj : j < circ'.coins.val.length) (hj' : j < circ.coins.val.length),
        circ'.coins.val[j] = { circ.coins.val[j] with comparisons := circ'.coins.val[j].comparisons } ∧
        (segsOf circ'.coins.val[j].comparisons).map (·.length) = halve ls ∧
        (∀ ys, m'.SegsAt ys (segsOf circ'.coins.val[j].comparisons) (L' j ys)) ∧ m'.SegsFree (segsOf circ'.coins.val[j].comparisons)) →
      ShowsAt t i o R ah plain kept (fun ys => stageLate (pts true) e K (P ys) (xf ys) j (L' · ys) (sf ys)) ee' m' (n + 1) →
      Meets X.toTables line' endKind (batch.Circuit.run_loop3 I circ' x' c' r' (.Ok ()) >>= REST) ((earlyP p ee').run s')
        (line x') Rf)
    (herr : ∀ a b c err, ∃ L', REST (a, b, c, .Err err) = ok (.Err err, L') ∧ line' L' = line b) :
    Meets X.toTables line' endKind (batch.Circuit.run_loop3 I circ x c r (.Ok ()) >>= REST)
      ((earlyP p ee).run s) (line x) Rf := by
  have hafresh : key.afresh = ok () := by
    obtain ⟨u, e, -⟩ := spec_imp_exists afresh_spec
    cases u; exact e
  have hisok : (core.result.Result.Ok () : core.result.Result Unit End).is_ok = ok true := rfl
  have hr6 : r < 6#usize := by scalar_tac
  have two : ∀ ys, ∃ i < K, ∃ l ∈ L i ys, 2 ≤ l.length := by
    intro ys
    obtain ⟨l0, hl0, h2⟩ := hls
    have h0 := hseg 0 (by omega)
    have hlen : (L 0 ys).map (·.length) = ls := by
      rw [← h0.1]; exact segs_lengths (h0.2.1 ys)
    obtain ⟨k, hk, e⟩ := List.mem_map.1 (hlen ▸ hl0 : l0 ∈ (L 0 ys).map (·.length))
    exact ⟨0, hK0, k, hk, e ▸ h2⟩
  rw [run_loop3_unfold]
  unfold batch.Circuit.run_loop3.body
  simp only [hr6, if_true, hisok, bind_tc_ok, bind_assoc_eq]
  refine Check.meets_step (round_later_spec (pts := pts) hc hf circ r (by omega) ls L (fun j hj => hseg j hj)
    (by rwa [hcl]) (by rwa [hcl]) (by rwa [hcl])) ?_
  rintro ⟨circ1, c1⟩ ⟨m1, L1, w1, tk1, bl1, cl1, hco1, st1⟩
  rw [hcl] at w1 tk1 st1
  simp only [hafresh, bind_tc_ok]
  simp
  have same := w1.grows.same
  have hc1 : m1.count = m.count + sizeOf ls * K := tk1.2.2.1
  have hv : m.values.length = m.count := hA.2.1
  have hwait : m1.waiting = sizeOf ls * K := by
    simp only [Prog.waiting]; rw [same.2.2.2.2, hc1, hv]; omega
  refine show_step_law (Q' := fun ys => stageLate (pts true) e K (P ys) (xf ys) j (L1 · ys) (sf ys)) hS hp hk hx ho
    (by omega) (by omega) w1.is hA (fun ys => steps_late (two ys) (st1 ys j)) (fun ys => sends_late (two ys))
    ⟨same.2.2.2.1, same.2.2.2.2⟩ (fun a b => same.1 ▸ hfol a b) (by rw [hwait]; exact hfl) ?_ ?_
  · intro x' c'' s' e' sums hx' ho' hw' hd' hq' hsl his hext hA'
    simp
    refine Check.meets_step (show (r + 1#usize : Result Usize) ⦃ r' => r'.val = r.val + 1 ⦄ by step*) ?_
    intro r' hr'
    have hpre : m1.PreLand sums := by
      unfold PreLand; rw [hsl, hwait, same.2.2.2.2, hv, hc1]
    refine hnext circ1 x' c'' s' e' (m1.land sums) L1 r' hr' hx' ho' hw' hd' hq' his (w1.ext.trans hext) (w1.fine.land hpre) same.1
      same.2.2.1 (tk1.after ⟨rfl, rfl⟩) (fun k h => (h.after w1.grows : m1.Fits k)) w1.grows.wires.1 (fun _ => rfl) w1.grows.lists.1
      (fun w hw ys => (w1.grows.old w hw).2 ys) bl1 cl1 (fun jj hj hj' => ?_) hA'
    obtain ⟨a1, a2, a3⟩ := hco1 jj hj hj'
    exact ⟨a1, a2, fun ys => ((a3 ys).land sums).1, ((a3 fun _ => 0).land sums).2⟩
  · rintro err ⟨z1, z2⟩
    obtain ⟨r', e1, -⟩ := spec_imp_exists (show (r + 1#usize : Result Usize) ⦃ r' => r'.val = r.val + 1 ⦄ by step*)
    obtain ⟨L', e2, e3⟩ := herr circ1 z1 z2 err
    refine ⟨L', ?_, e3⟩
    simp [e1, run_loop3_err, e2]

end Refine.MoulinMajorityFull.Batch
