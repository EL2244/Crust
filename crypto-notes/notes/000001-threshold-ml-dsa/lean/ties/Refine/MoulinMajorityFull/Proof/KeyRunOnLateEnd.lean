import Refine.MoulinMajorityFull.Proof.CheckProgram
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.KeyMakingRuns
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.KeyRunOnQ0
import Refine.MoulinMajorityFull.Proof.MovedBase
import MoulinMajority.Proof.Packed.SizeForms
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

omit X in
theorem unmasked_fps {ρ : ℕ} {t : MoulinMajority.Task G} (htask : t = .keygen ρ) {i : Party G} {o : PartyState G} {pts : dealt.Points}
    (hkept : Check.Tab Check.IsP (pts.kept : alloc.vec.Vec field.Fp).val (t.plan.count t true).1
      (fun k => (t.plan.points t i o true k).1))
    {c : program.Program} {m : Prog} (hc : Prog.Is c m) {g : program.Masked} {w : Wv} {a b n : ℕ}
    (hg : IsMasked c g (w, (a, a + n), (b, b + n))) (ha : a + n ≤ 10147) (hb : b + n ≤ m.values.length) :
    dealt.Points.unmasked pts c g ⦃ r => Fps r.val n (fun k => ptsG t i o true (a + k) + m.path 0 (b + k)) ⦄ := by
  subst htask
  obtain ⟨-, ⟨hm1, hm2⟩, ⟨hs1, hs2⟩⟩ := hg
  simp only at hm1 hm2 hs1 hs2
  obtain ⟨hkl, hkv⟩ := hkept
  have hkl' : 10147 ≤ (pts.kept : alloc.vec.Vec field.Fp).val.length := by rw [hkl]; simp [Plan.count, Task.plan]
  obtain ⟨v, hv, hvv⟩ := spec_imp_exists (Prog.shown_spec hc g.revealed (by rw [hs1, hs2]; omega) (by rw [hs2]; exact hb))
  have hvl : v.val.length = n := by
    rw [← List.length_map (f := fpOf), hvv.1, hs1, hs2]; simp; omega
  have hgk : Goods fpLaws (pts.kept : alloc.vec.Vec field.Fp).val := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact (hkv j hj).1
  refine spec_mono (dealt_unmasked_spec pts c g v hv hgk hvv.2) fun r hr => ?_
  have hlen : r.val.length = n := by
    rw [← List.length_map (f := fpLaws.val), hr.2, plusL, if_pos ⟨by rw [hm1, hm2]; omega, by rw [hm2]; exact le_trans ha hkl'⟩]
    simp [hm1, hm2, hvl]
  refine ⟨hlen, fun k hk => ⟨?_, ?_⟩⟩
  · rw [getElem!_pos _ _ (by omega)]; exact hr.1 _ (List.getElem_mem _)
  · have hk' : k < r.val.length := by omega
    have hkv' : k < v.val.length := by omega
    have hpl : plusL (pts.kept : alloc.vec.Vec field.Fp).val v.val g.masks.start.val g.masks.end.val =
        (List.range n).map fun j => fpLaws.val (pts.kept : alloc.vec.Vec field.Fp).val[a + j]! + fpLaws.val v.val[j]! := by
      rw [plusL, if_pos ⟨by rw [hm1, hm2]; omega, by rw [hm2]; exact le_trans ha hkl'⟩, hm1, hm2, hvl,
        show a + n - a = n by omega, min_self]
    have e1 := congrArg (fun l => l.getD k 0) hr.2
    rw [hpl, getD_map_range _ _ _ hk, List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map] at e1
    have e2 : fpOf v.val[k]! = m.values.getD (b + k) 0 := by
      have := congrArg (fun l => l.getD k 0) hvv.1
      rw [List.getD_eq_getElem _ _ (by simpa using hkv'), List.getElem_map, hs1, hs2, show b + n - b = n by omega] at this
      rw [getElem!_pos v.val k hkv', this, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
        List.getD_eq_getElem _ _ (by omega)]
    have e3 : fpOf (pts.kept : alloc.vec.Vec field.Fp).val[a + k]! = ptsG (Task.keygen ρ) i o true (a + k) := by
      have hj : a + k < (pts.kept : alloc.vec.Vec field.Fp).val.length := by omega
      rw [getElem!_pos (pts.kept : alloc.vec.Vec field.Fp).val (a + k) hj, (hkv (a + k) hj).2]
      simp only [ptsG, keptTw, if_true, rd_tab]
      rw [if_pos (by simp [Plan.count, Task.plan]; omega)]
    have e4 : m.path 0 (b + k) = m.values.getD (b + k) 0 := by simp [Prog.path, show b + k < m.values.length by omega]
    rw [getElem!_pos r.val k hk']
    show fpOf r.val[k] = ptsG (Task.keygen ρ) i o true (a + k) + m.path 0 (b + k)
    rw [e4, ← e2, ← e3]
    exact e1

theorem end_meets {line : Self → Line} {p : Role G S} {Rel : Self → S → Prop}
    {ρ : ℕ} {t : MoulinMajority.Task G} (htask : t = .keygen ρ) {i : Party G} {o : PartyState G} {pts : dealt.Points}
    (hkept : Check.Tab Check.IsP (pts.kept : alloc.vec.Vec field.Fp).val (t.plan.count t true).1
      (fun k => (t.plan.points t i o true k).1))
    {x : Self} {s : S} (hx : Rel x s) (ho : p.own s = o) {nOf : S → ℕ} (hn : nOf s = 17)
    {c : program.Program} {m : Prog} (hc : Prog.Is c m) (hf : m.Fine (ptsG t i o))
    (hclosed : m.Closed) (hprod : m.products = 44305) (hdealt : m.dealt = sizesDealt dealt.Sizes.KEY)
    (hfol : i ∈ t.dealers → m.follows = false)
    {tied half : program.Masked} {g : program.Masked} {Nb : ℕ}
    (hmt : IsMasked c tied (wv tied.values, (5665, 10017), (42506, 46858)))
    (hmh : IsMasked c half (wv half.values, (10017, 10145), (46858, 46986)))
    (hmb : IsMasked c g (wv g.values, (10145, 10147), (Nb, Nb + 2))) (hNb : Nb + 2 ≤ m.values.length)
    (h48 : 46986 ≤ m.values.length)
    {z : Ys → (ℕ → Fp) × ((ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp)} {bitsF : Ys → ℕ → Fp}
    (htv : ∀ v k, k < 4352 → (z (m.path v)).1 k = ptsG t i o true (5665 + k) + m.path v (42506 + k))
    (hgm : ∀ v k, k < 128 → (z (m.path v)).2.1.1 k = gmOf (fun j => ptsG t i o true (10017 + j) + m.path v (46858 + j)) k)
    (hbf : ∀ v k, k < 2 → bitsF (m.path v) k = ptsG t i o true (10145 + k) + m.path v (Nb + k))
    {e : PreCommit G (Outputs Affine × List OpenedRelation × ℕ)}
    (hA : ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p
      (keptTw t i o).p (fun ys => makingEnd (ptsG t i o true) (z ys) (bitsF ys)) e m 17) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind
      (ok (.Ok { tied := tied, half := half, bits := g }, x, c)) ((earlyP p e).run s) (line x)
      fun r z v => Rel z.1 v.2 ∧ match v.1 with
        | .done (out, seen, n) => ∃ outs, r = .Ok outs ∧ n = 17 ∧ nOf v.2 = 17 ∧ p.own v.2 = o ∧
            OutputsAt t i o out outs pts z.2 ∧ Check.Ready t.plan t i seen o z.2
        | .last _ => False := by
  subst htask
  obtain ⟨-, -, -, hagree⟩ := hA
  obtain ⟨seen', hAg, hseen⟩ := hagree 0
  simp only [makingEnd] at hAg
  obtain ⟨b, seen, rfl, hR, hs⟩ := hAg
  show Meets _ _ _ _ ((pure (Last.done (b, seen, 17)) : StateT S Prg _).run s) _ _
  refine meets_pure rfl rfl ⟨hx, _, rfl, rfl, hn, ho, ?_, ?_⟩
  ·
    have hh : ∀ x k, (Task.keygen (G := G) ρ).plan.eval (Task.keygen ρ) i o (b.shared x k) = _ := fun x k =>
      congrArg (fun q : Outputs Fp => q.shared x k) hR
    refine ⟨_, _, _, unmasked_fps rfl hkept hc hmt (by norm_num) (by omega),
      unmasked_fps rfl hkept hc hmh (by norm_num) (by omega), unmasked_fps rfl hkept hc hmb (by norm_num) hNb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      split_ifs with h1
      · rw [hh]; simp only [if_pos h1]; exact htv 0 k hk
      · rw [hh]; simp only [after]; rw [show 2816 + (k - 2816) = k by omega]; exact htv 0 k hk
    · intro k hk
      rw [hh]
      simp only [show ¬ (2816 + k < 2816) by omega, if_false, show 2816 + k - 2816 = k by omega]
      rw [hgm 0 k hk, gmOf, below, if_pos hk]
    · intro k hk
      rw [hh]
      exact hbf 0 k hk
    · intro k hk
      rw [hh]
      simp only [below, if_pos hk, ptsG, keptTw, ↓reduceIte, rd_tab]
      rw [if_pos (by simp [Plan.count, Task.plan]; omega)]
    · intro l hl
      rw [hh]
      simp only [below, if_pos hl, after, ptsG, keptTw, ↓reduceIte, rd_tab]
      rw [if_pos (by simp [Plan.count, Task.plan]; omega)]
    · intro l hl
      rw [hh]
      simp only [below, if_neg (show ¬ l < 12 by omega)]
    · intro k
      rw [hh]
      simp [makingEnd]
    · intro k
      rw [hh]
      simp [makingEnd]
  ·
    refine ⟨m, hc, hclosed, by rw [hprod]; rfl, fun hd => ⟨hfol hd, by rw [hdealt, key_dealt]; rfl, 0, ?_, ?_⟩⟩
    · show m.seen (m.path 0) = _
      rw [← hseen, ← hs]
      rfl
    · intro n hn
      have hn' : n < 37135 := by simpa [Task.plan] using hn
      have hd := (hf.dealt n (by simp [Prog.one, hdealt, key_dealt]; omega)).2 (m.path 0)
      rw [hd]
      simp only [Prog.dealtVal, hdealt, key_dealt, Bool.false_eq_true, if_false, if_pos hn', ptsG, plainTw, rd_tab]
      rw [if_pos (by simp [Plan.count, Task.plan]; omega)]

end Refine.MoulinMajorityFull.Key
