import Refine.MoulinMajorityFull.Proof.BatchRunLate
import Refine.MoulinMajorityFull.Proof.BatchRunTen
open Common Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 32000 in
theorem seven_meets {I : batch.Preparing Self} {line : Self → Line} {p : Role G S} {At : ℕ → Self → S → Prop}
    {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {member : Bool} {wordOf : S → Vals} {DyAt : S → (ℕ → Fq) → Prop}
    {rOf : S → Broadcast G} (hS : ShowLaw I.openOpenerInst.prepRunningInst line p At t i member wordOf DyAt rOf)
    {S₀ : Finset (Party G)} {kr : KeyInfo} {K : ℕ} (ht : t = .batch S₀ kr K) (hK : K % 4 = 0) (hK0 : 0 < K)
    {β : Type} {R : β → Outputs Fp → Prop} {ah : Affine → Fp} {plain kept : Array Fp} {pts : Bool → ℕ → Fp}
    (hp : pts false = rd' plain) (hk : pts true = rd' kept) {e : ℕ → Fp} {live : ℕ → ℕ} {a6 c6 : ℕ}
    {pq : ℕ → Ys → ℕ → Fp} {L : ℕ → Ys → List (List (Fp × Fp))} {sf : ℕ → ℕ → Ys → ℕ → Fp} {B : ℕ → ℕ}
    {m M7 : Prog} (room : RunRoom m K) {c0 : program.Program} {s0 : S}
    {ee : PreCommit G (β × List OpenedRelation × ℕ)}
    (hA7 : ShowsAt t i o R ah plain kept (fun ys => stageLate (pts true) e K (pq · ys)
      (shownOf (shownAt ys m.count (K / 4) 11264), nxOf (pts true) live (shownAt ys m.count (K / 4) 11264), keptAt pts ys a6 c6 K 256)
      3 (L · ys) (fun j k => sf j k ys)) ee M7 7)
    {x : Self} {s : S} (hx7 : At 7 x s) (ho7 : p.own s = o)
    (hwS : wordOf s = wordOf s0) (hdS : ∀ dy, DyAt s0 dy → DyAt s dy) (hrS : rOf s = rOf s0)
    {circ2 : batch.Circuit} {c : program.Program} (hc7 : Is c M7) (hf7 : M7.Fine pts) (hext7 : Ext c0 c)
    (hcl2 : circ2.coins.val.length = K)
    (hco7 : ∀ j (hj : j < circ2.coins.val.length), CoinBits M7 circ2.coins.val[j] (B j) (coinBits e K j) ∧
      (segsOf circ2.coins.val[j].comparisons).map (·.length) = halve lens2 ∧
      (∀ ys, M7.SegsAt ys (segsOf circ2.coins.val[j].comparisons) (L j ys)) ∧ M7.SegsFree (segsOf circ2.coins.val[j].comparisons) ∧
      CoinSets M7 circ2.coins.val[j] made2 (sf j) ∧ CoinSetsFree M7 circ2.coins.val[j] made2)
    (hcnt7 : M7.count = m.count + 3168 * K + 256 * K + 373 * K)
    (hprd7 : M7.products = m.products + 3168 * K + 2816 * K + 373 * K)
    (htf7 : M7.taken false = m.taken false + 352 * K + 373 * K) (htt7 : M7.taken true = m.taken true + 256 * K)
    (hde7 : M7.dealt = m.dealt) (hfo7 : M7.follows = m.follows)
    (hwM7 : m.wires ≤ M7.wires) (hold7 : ∀ w < m.wires, ∀ ys, M7.val ys w = m.val ys w) (hfit7 : M7.Fits (2555 * K))
    (hfol : member = true → i ∈ t.dealers → m.follows = false)
    {starts : alloc.vec.Vec Usize} {made1 : alloc.vec.Vec (Option program.Masked)} {mks : List program.Masked}
    (hst' : starts.val.map (·.val) = (List.range K).map fun j => m.count + 11264 * (j / 4) + 2816 * (j % 4))
    (hmd' : made1.val = mks.map some) (hmks : mks.length = K) (hur7 : MaskedRow pts M7 mks K 256 a6 c6)
    (hc6 : c6 = m.count + 3168 * K) (ha6 : a6 = m.taken true) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (sevenCode I circ2 starts made1 (.Ok (), x, c))
      ((earlyP p ee).run s) (line x)
      fun r z v => At 11 z.1 v.2 ∧ p.own v.2 = o ∧ wordOf v.2 = wordOf s0 ∧ (∀ dy, DyAt s0 dy → DyAt v.2 dy) ∧
        rOf v.2 = rOf s0 ∧ match v.1 with
        | .done (out, seen, n) => n = 11 ∧ ∃ shown m'' a6 c6 c10 a11 c11, r = .Ok shown ∧ Is z.2 m'' ∧ Ext c0 z.2 ∧
            m''.Fine pts ∧ m''.follows = m.follows ∧ m''.dealt = m.dealt ∧ m''.taken false = m.taken false + 845 * K ∧
            m''.taken true = m.taken true + 498 * K ∧ m''.landed = m''.count ∧
            m''.values.length = m''.count ∧ m''.count = m.count + 4161 * K ∧ m''.products = m.products + 6477 * K ∧
            (∀ w < m.wires, ∀ ys, m''.val ys w = m.val ys w) ∧ ∀ v', seen.map (evalShown ah) = m''.seen (m''.path v') ∧ ∃ o',
            endOf pts K live m.count a6 c6 c10 a11 c11 (m''.path v') = .done o' ∧ R out o' ∧ ShownList m'' (m''.path v') shown.val o' ∧
            (∀ s' ∈ shown.val, AttemptAt m'' (pts true) (m.dealt true) K live s' o') ∧ ∀ τ, K ≤ τ → o'.revealed τ = none
        | .last _ => False := by
  simp only [sevenCode]
  simp
  refine Check.meets_step (show (2#usize + 1#usize : Result Usize) ⦃ r => r.val = 3 ⦄ by step*) ?_
  intro r3 hr3
  obtain rfl : r3 = 3#usize := UScalar.eq_of_val_eq (by simp [hr3])
  refine late_meets (L := L) (sf := fun ys i k => sf i k ys) hS ht hK0 hp hk hA7 hx7 ho7 hc7 hf7 hcl2
    (fun j hj => ⟨(hco7 j hj).2.1, (hco7 j hj).2.2.1, (hco7 j hj).2.2.2.1⟩)
    (fun hm hi => by rw [hfo7]; exact hfol hm hi)
    (by unfold Prog.PreTake; rw [htf7, hde7]; have := room.plain; unfold Prog.PreTake at this; omega)
    (hfit7.mono (by omega))
    (by
      refine ⟨?_, ?_⟩
      · rw [hcnt7]; have h1 := room.spare.1
        rw [show (2:ℕ) ^ 31 = 2147483648 by norm_num] at h1 ⊢; clear * - h1; omega
      · rw [hprd7]; have h2 := room.spare.2
        rw [show (2:ℕ) ^ 32 = 4294967296 by norm_num] at h2 ⊢; clear * - h2; omega) ?_ ?_
  · intro circ5 x10 c10' s10 e10 m13' K6 hx10 ho10 hw10 hd10 hr10 hc10' hext10' hf13 hfo13 hde13 htf13 htt13 hcnt13
      hpr13 hval13 hland13 hold13 hwi13 hwt13 hls13 hfit13 hbl13 hcl13 hco13 hA10
    show Meets _ _ _ (tailRest I starts made1 (circ5, x10, c10', .Ok ())) _ _ _
    have hcl5 : circ5.coins.val.length = K := by rw [hcl13, hcl2]
    have hco5 : ∀ j (hj : j < circ5.coins.val.length), CoinBits m13' circ5.coins.val[j] (B j) (coinBits e K j) ∧
        (segsOf circ5.coins.val[j].comparisons).map (·.length) = List.replicate 15 1 ∧
        (∀ ys, m13'.SegsAt ys (segsOf circ5.coins.val[j].comparisons) (K6 j ys)) ∧
        m13'.SegsFree (segsOf circ5.coins.val[j].comparisons) ∧
        CoinSets m13' circ5.coins.val[j] made2 (sf j) ∧ CoinSetsFree m13' circ5.coins.val[j] made2 := by
      intro j hj
      have hj2 : j < circ2.coins.val.length := by rw [← hcl13]; exact hj
      obtain ⟨eqc, lens, sa, sfree⟩ := hco13 j hj hj2
      obtain ⟨cb7, -, -, -, cs7, -⟩ := hco7 j hj2
      refine ⟨?_, lens, sa, sfree, ?_, coinSetsFree_keep hwt13⟩
      · rw [eqc]
        have h := coinBits_keep cb7 hwi13 hold13 hwt13
        exact ⟨h.numbers, h.noise, h.candidates, h.has, h.ready⟩
      · rw [eqc]
        exact fun k hk => coinSets_keep cs7 hwi13 hold13 k hk
    have hfoM : m13'.follows = m.follows := by rw [hfo13, hfo7]
    refine meets_weaken (ten_meets (e := e) (pq := pq) (sf := sf) hS ht hK hK0 hp hk room hA10 hx10 ho10
      (hw10.trans hwS) (fun dy h => hd10 dy (hdS dy h)) (hr10.trans hrS) hc10' hf13 (hext7.trans hext10') hcl5 hco5
      (hfit13 _ (hfit7.mono (by omega))) (by rw [hcnt13, hcnt7]) (by rw [hpr13, hprd7])
      (by rw [htf13, htf7]; ring) (by rw [htt13, htt7]) (by rw [hde13, hde7]) hfoM hval13 (le_trans hwM7 hwi13)
      (fun w hw ys => (hold13 w (lt_of_lt_of_le hw hwM7) ys).trans (hold7 w hw ys))
      (fun hm hi => by rw [hfoM]; exact hfol hm hi) hst' hmd' hmks
      ⟨hur7.1, fun j hj => ⟨(hur7.2 j hj).1, (hur7.2 j hj).2.1, has_keep' (hur7.2 j hj).2.2 hls13 hwi13 hold13⟩⟩ hc6 ha6)
      (fun _ _ h => h) (fun r z v h => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      refine ⟨h1, h2, h3, h4, h5, ?_⟩
      rcases v with ⟨(⟨out, seen, n⟩ | lm), σ⟩
      · obtain ⟨hn, shown, m'', a6, c6, c10, a11, c11, hr, his, hext, hfine, hfo, hde, htf, htt, hla, hva, hco, hpr,
          hold, hall⟩ := h6
        exact ⟨hn, shown, hr, m'', his, hext, hfine, hfo, hde, htf, htt, hla, hva, hco, hpr, hold, a6, c6, c10, a11, c11,
          hall⟩
      · exact h6)
  · rintro a b c err
    exact ⟨(b, c), by simp [prep_branch_err, prep_residual_err], rfl⟩

end Refine.MoulinMajorityFull.Batch
