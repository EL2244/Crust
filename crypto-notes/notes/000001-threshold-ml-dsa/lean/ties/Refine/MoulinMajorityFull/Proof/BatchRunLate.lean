import Refine.MoulinMajorityFull.Proof.BatchRunLateTurn
open Common Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S β δ Lz : Type}

theorem late_meets {I : batch.Preparing Self} {line : Self → Line} {p : Role G S} {At : ℕ → Self → S → Prop}
    {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {member : Bool} {wordOf : S → Vals} {DyAt : S → (ℕ → Fq) → Prop}
    {rOf : S → Broadcast G} (hS : ShowLaw I.openOpenerInst.prepRunningInst line p At t i member wordOf DyAt rOf)
    {S₀ : Finset (Party G)} {kr : KeyInfo} {K : ℕ} (ht : t = .batch S₀ kr K) (hK0 : 0 < K)
    {R : β → Outputs Fp → Prop} {ah : Affine → Fp} {plain kept : Array Fp} {pts : Bool → ℕ → Fp}
    (hp : pts false = rd' plain) (hk : pts true = rd' kept) {e : ℕ → Fp}
    {P : Ys → ℕ → ℕ → Fp} {xf : Ys → Tried} {L : ℕ → Ys → List (List (Fp × Fp))} {sf : Ys → ℕ → ℕ → ℕ → Fp}
    {ee : PreCommit G (β × List OpenedRelation × ℕ)} {m : Prog}
    (hA : ShowsAt t i o R ah plain kept (fun ys => stageLate (pts true) e K (P ys) (xf ys) 3 (L · ys) (sf ys)) ee m 7)
    {x : Self} {s : S} (hx : At 7 x s) (ho : p.own s = o)
    {circ : batch.Circuit} {c : program.Program} (hc : Is c m) (hf : m.Fine pts)
    (hcl : circ.coins.val.length = K)
    (hseg : ∀ j (hj : j < circ.coins.val.length), (segsOf circ.coins.val[j].comparisons).map (·.length) = halve lens2 ∧
      (∀ ys, m.SegsAt ys (segsOf circ.coins.val[j].comparisons) (L j ys)) ∧ m.SegsFree (segsOf circ.coins.val[j].comparisons))
    (hfol : member = true → i ∈ t.dealers → m.follows = false)
    (plainR : m.PreTake false (120 * K)) (fitR : m.Fits (1000 * K)) (spareR : m.Spare (120 * K))
    {line' : Lz → Line} {Rf : core.result.Result δ End → Lz → Last (β × List OpenedRelation × ℕ) × S → Prop}
    {REST : batch.Circuit × Self × program.Program × core.result.Result Unit End → Result (core.result.Result δ End × Lz)}
    (hok : ∀ circ' x' c' s' ee' m' (L' : ℕ → Ys → List (List (Fp × Fp))), At 10 x' s' → p.own s' = o →
      wordOf s' = wordOf s → (∀ dy, DyAt s dy → DyAt s' dy) → rOf s' = rOf s → Is c' m' → Ext c c' → m'.Fine pts →
      m'.follows = m.follows → m'.dealt = m.dealt → m'.taken false = m.taken false + 120 * K → m'.taken true = m.taken true →
      m'.count = m.count + 120 * K → m'.products = m.products + 120 * K → m'.values.length = m'.count →
      m'.landed = m'.count → (∀ w < m.wires, ∀ ys, m'.val ys w = m.val ys w) → m.wires ≤ m'.wires → (∀ w, m'.wait w = false) → m.lists <+: m'.lists →
      (∀ k, m.Fits (555 * K + k) → m'.Fits k) →
      circ'.blocks = circ.blocks → circ'.coins.val.length = circ.coins.val.length →
      (∀ j (hj : j < circ'.coins.val.length) (hj' : j < circ.coins.val.length),
        circ'.coins.val[j] = { circ.coins.val[j] with comparisons := circ'.coins.val[j].comparisons } ∧
        (segsOf circ'.coins.val[j].comparisons).map (·.length) = List.replicate 15 1 ∧
        (∀ ys, m'.SegsAt ys (segsOf circ'.coins.val[j].comparisons) (L' j ys)) ∧ m'.SegsFree (segsOf circ'.coins.val[j].comparisons)) →
      ShowsAt t i o R ah plain kept (fun ys => stageLate (pts true) e K (P ys) (xf ys) 0 (L' · ys) (sf ys)) ee' m' 10 →
      Meets X.toTables line' endKind (REST (circ', x', c', .Ok ())) ((earlyP p ee').run s') (line x') Rf)
    (herr : ∀ a b c err, ∃ L', REST (a, b, c, .Err err) = ok (.Err err, L') ∧ line' L' = line b) :
    Meets X.toTables line' endKind (batch.Circuit.run_loop3 I circ x c 3#usize (.Ok ()) >>= REST)
      ((earlyP p ee).run s) (line x) Rf := by
  obtain ⟨-, s2, s3, s4, s5⟩ := sizes
  have r2 : roomOf (halve lens2) = 345 := by decide
  have r3 : roomOf (halve (halve lens2)) = 135 := by decide
  have r4 : roomOf (halve (halve (halve lens2))) = 75 := by decide
  subst ht
  have fl : ∀ {jj : ℕ} (hj : jj < 6) (nn : ℕ), nn = 5 + jj → (Task.batch S₀ kr K : MoulinMajority.Task G).rounds.getD (nn - 1) [] =
      [.sum (Task.batch S₀ kr K : MoulinMajority.Task G).dealers [(false, [3168, 629, 75, 30, 15, 244].getD jj 0 * K)]] := by
    intro jj hj nn e; subst e; exact rounds_shown S₀ kr K hj
  have pT : ∀ {mm : Prog} {a b : ℕ}, mm.PreTake false (a + b) → mm.PreTake false a := fun h => by unfold PreTake at *; omega
  refine late_turn hS hK0 hp hk (j := 2) (n := 7) rfl (by norm_num) ⟨6, by decide, by norm_num⟩
    (by rw [s2]; exact fl (jj := 2) (by norm_num) 7 rfl) hA hx ho hc hf hcl hseg hfol
    (pT (b := 45 * K) (by rw [s2]; convert plainR using 1; ring))
    (fitR.mono (by rw [r2]; omega)) (spareR.mono (by rw [s2]; omega)) (r := 3#usize) (by simp) ?_ herr
  intro circ1 x1 c1 s1 ee1 m1 L1 r1 hr1 hx1 ho1 hw1 hd1 hq1 hc1 he1 hf1 hfo1 hde1 htk1 hfit1 hwi1 hwt1 hls1 hval1 hbl1 hcl1 hco1 hA1
  have tk1 : m.Takes m1 (75 * K) := by rw [← s2]; exact htk1
  refine late_turn hS hK0 hp hk (j := 1) (n := 8) rfl (by norm_num) ⟨3, by decide, by norm_num⟩
    (by rw [s3]; exact fl (jj := 3) (by norm_num) 8 rfl) hA1 hx1 ho1 hc1 hf1 (hcl1.trans hcl)
    (fun j hj => let h := hco1 j hj (hcl1 ▸ hj); ⟨h.2.1, h.2.2.1, h.2.2.2⟩) (fun a b => hfo1 ▸ hfol a b)
    (by unfold PreTake at plainR ⊢; rw [s3, tk1.1, hde1]; omega)
    (hfit1 _ (fitR.mono (by rw [r2, r3]; omega))) (Spare.after (n := 75 * K) (spareR.mono (by rw [s3]; omega)) tk1)
    (r := r1) (by rw [hr1]; simp) ?_ herr
  intro circ2 x2 c2 s2' ee2 m2 L2 r2' hr2 hx2 ho2 hw2 hd2 hq2 hc2 he2 hf2 hfo2 hde2 htk2 hfit2 hwi2 hwt2 hls2 hval2 hbl2 hcl2 hco2 hA2
  have tk2 : m1.Takes m2 (30 * K) := by rw [← s3]; exact htk2
  refine late_turn hS hK0 hp hk (j := 0) (n := 9) rfl (by norm_num) ⟨2, by decide, by norm_num⟩
    (by rw [s4]; exact fl (jj := 4) (by norm_num) 9 rfl) hA2 hx2 ho2 hc2 hf2 (hcl2.trans (hcl1.trans hcl))
    (fun j hj => let h := hco2 j hj (hcl2 ▸ hj); ⟨h.2.1, h.2.2.1, h.2.2.2⟩) (fun a b => hfo2 ▸ hfo1 ▸ hfol a b)
    (by unfold PreTake at plainR ⊢; rw [s4, tk2.1, tk1.1, hde2, hde1]; omega)
    (hfit2 _ (hfit1 _ (fitR.mono (by rw [r2, r3, r4]; omega))))
    (Spare.after (n := 30 * K) (Spare.after (n := 75 * K) (spareR.mono (by rw [s4]; omega)) tk1) tk2)
    (r := r2') (by rw [hr2, hr1]; simp) ?_ herr
  intro circ3 x3 c3 s3' ee3 m3 L3 r3' hr3 hx3 ho3 hw3 hd3 hq3 hc3 he3 hf3 hfo3 hde3 htk3 hfit3 hwi3 hwt3 hls3 hval3 hbl3 hcl3 hco3 hA3
  have tk3 : m2.Takes m3 (15 * K) := by rw [← s4]; exact htk3
  have e6 : r3' = 6#usize := UScalar.eq_of_val_eq (by rw [hr3, hr2, hr1]; simp)
  subst e6
  rw [run_loop3_unfold]
  unfold batch.Circuit.run_loop3.body
  simp only [show ¬ (6#usize : Usize) < 6#usize by decide, if_false, bind_tc_ok]
  refine hok circ3 x3 c3 s3' ee3 m3 L3 hx3 ho3 (hw3.trans (hw2.trans hw1)) (fun dy h => hd3 dy (hd2 dy (hd1 dy h)))
    (hq3.trans (hq2.trans hq1)) hc3 (he1.trans (he2.trans he3)) hf3 (hfo3.trans (hfo2.trans hfo1))
    (hde3.trans (hde2.trans hde1)) (by rw [tk3.1, tk2.1, tk1.1]; ring) (by rw [tk3.2.1, tk2.2.1, tk1.2.1])
    (by rw [tk3.2.2.1, tk2.2.2.1, tk1.2.2.1]; ring) (by rw [tk3.2.2.2, tk2.2.2.2, tk1.2.2.2]; ring)
    hA3.2.1 hA3.2.2.1 (fun w hw ys => by
      rw [hval3 w (by omega) ys, hval2 w (by omega) ys, hval1 w hw ys]) (hwi1.trans (hwi2.trans hwi3)) hwt3 (hls1.trans (hls2.trans hls3))
    (fun k h => hfit3 k (hfit2 _ (hfit1 _ (h.mono (by rw [r2, r3, r4]; omega)))))
    (hbl3.trans (hbl2.trans hbl1))
    (hcl3.trans (hcl2.trans hcl1)) (fun j hj hj' => ?_) hA3
  have h1 := hco1 j (by rw [hcl1]; exact hj') hj'
  have h2 := hco2 j (by rw [hcl2, hcl1]; exact hj') (by rw [hcl1]; exact hj')
  have h3 := hco3 j hj (by rw [hcl2, hcl1]; exact hj')
  refine ⟨?_, h3.2.1.trans s5, h3.2.2.1, h3.2.2.2⟩
  rw [h3.1]
  conv_lhs => rw [h2.1, h1.1]

end Refine.MoulinMajorityFull.Batch
