import Model.PH.Tied
import Model.PH.ShutA
import Model.PW.FormsA
namespace E2E.PB.Tr
open Lean.Grind MM Fields Classical Skel E2E.PB Alg
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] tab

/-- The outputs o and keys ky of the places that have passed in a batch whose values are loaded. -/
def HReady (E : Env) (h : VH) (o ky : Id → Sec) (n : Nat) : Prop := ∀ R st, h.pars[n]? = some R → R.kind = .batch → Loaded h R n st →
  ∃ x d live a ka fam, RO.Truth R x d live a ka fam ky ∧ (∀ st', Loaded h R n st' → st' = tab 3840 fun m => (x m : FP) - (d.sh m : FP)) ∧
    (∀ ρ e wh, h.All R n (.load ρ R.K) e → LongQ R e (2048 * R.K) wh → RO.Commits (E.xa ρ) a wh) ∧
    ∀ i cs, h.Passed n i cs → i ∈ R.hon R.S ∧ (∀ m, m < pv → (o i).p m = (fam i).p m) ∧ (o i).q = (fam i).q ∧
      (∀ cs' t, cs <+: cs' → (R.cand cs' t).isSome = live t) ∧
      ∀ l cs', h.Passed n l cs' → l ≠ i → ∀ p m, p < 32 → m < 60 → ownAt (o i) p l m = farAt (o l) p i m
theorem digits32 {m p l n : Nat} (w : Nat) (h : m = 262144 * w + 8192 * p + 60 * l + n) (hp : p < 32) (hl : l < 128) (hn : n < 60) :
    m % 8192 / 60 = l ∧ m % 262144 / 8192 = p ∧ m % 8192 % 60 = n := by
  rw [(PW.Fm.cut (m := m) (d := 8192) (r := n + 60 * l) (q := 32 * w + p) (by omega) (by omega)).1,
    (PW.Fm.cut (m := m) (d := 262144) (r := n + 60 * l + 8192 * p) (q := w) (by omega) (by omega)).1]
  exact ⟨(PW.Fm.cut rfl hn).2, (PW.Fm.cut rfl (by omega)).2, (PW.Fm.cut rfl hn).1⟩
theorem pair_out {k : FKey} {B : HBat} {V : Views} (h : V.Ok B) {i l : Id} (hi : i ∈ B.H) (hl : l ∈ B.H) (ne : l ≠ i) {p m : Nat} (hp : p < 32)
    (hm : m < 60) : ownAt (V.out k B i) p l m = farAt (V.out k B l) p i m := by
  have lt : ∀ u ∈ B.H, u.val < 128 := fun u hu => h.sets.2.2.1 u (List.mem_append_left _ (List.mem_filter.1 (h.sets.2.2.2.2.2 ▸ hu)).1)
  have l1 := lt l hl; have i1 := lt i hi
  have d := digits32 (m := 8192 * p + 60 * l.val + m) 0 (by omega) hp l1 hm
  have e := digits32 (m := 262144 + 8192 * p + 60 * i.val + m) 1 (by omega) hp i1 hm
  have z1 := (h.zero i hi l hl p m hp hm).1
  have z2 := (h.zero l hl i hi p m hp hm).2
  unfold ownAt at z1 ⊢
  unfold farAt at z2 ⊢
  rw [PW.Fm.out_high h, PW.Fm.out_high h, z1, z2, PW.Fm.priv_at _ _ i l (by clear d e; omega) d.1 d.2.1 d.2.2,
    PW.Fm.priv_at _ _ l i (by clear d e; omega) e.1 e.2.1 e.2.2, if_pos (show l ∈ B.H ∧ l ≠ i from ⟨hl, ne⟩),
    if_pos (show i ∈ B.H ∧ i ≠ l from ⟨hi, Ne.symm ne⟩),
    if_pos (show 8192 * p + 60 * l.val + m < 262144 by clear d e; omega),
    if_neg (show ¬ 262144 + 8192 * p + 60 * i.val + m < 262144 by clear d e; omega)]

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2}
theorem hready (hI : Inv E cap k j (h, g)) (hs : Short k.s) {n : Nat} {o ky : Id → Sec} (hn : n ∈ g.s.lin)
    (eo : ∀ R i cs, h.pars[n]? = some R → h.Passed n i cs → R.kind = .batch → o i = g.tout k n i ∧ ky i = g.tkey k n i) : HReady E h o ky n := by
  intro R st pr kb ld
  obtain ⟨ρ, e, al, -⟩ := id ld
  have hR := hI.1.ok R (List.mem_of_getElem? pr)
  obtain ⟨i0, hi0⟩ := hon_ne hR
  obtain ⟨R', ω, t, x, h', cs0, r, -, sf, p0, -, -, -, m0, k', d', pa, -⟩ := run' hI (.inr ⟨_, al i0 hi0⟩)
  obtain rfl := Option.some.inj (pr.symm.trans (par_of_run hI.1 r))
  have hb : IsBat g n R x := ⟨hn, kb, ω, t, r⟩
  have ap := (loaded' hI hb (List.suffix_refl _) ld).2
  obtain ⟨o1, -, b, fa, -, a2⟩ := hI.2.kb n hn R ω t x r
  obtain ⟨rfl, -, mk⟩ := a2 kb
  obtain ⟨ka, fk, kz⟩ := key_fit hI hn pr fun i' hi' => (hI.1.join n R ω t _ r i').1.1 (passed_all hI.1 r p0 i' (hon_S_places hi')).1
  have pa := parent_mono sf pa
  have ts := let ⟨_, q, j', _, s0⟩ := pa; (hI.2.key m0 (lin_parent hI.1 hn pa) j' q k' d' s0).2
  have va := visB_add k R.f R.K (liveOf R x.cs) R.inX (g.xk n) (g.s.yk n) (g.d n)
  rw [← hid_bat r kb] at va
  obtain ⟨vo, vs⟩ := vis' hI hb ap
  refine ⟨k.s, flip k (g.d n), liveOf R x.cs, _, _, _, ⟨⟨hs, (sums_iff hs).1 ts, FitS.congr (FitS.add fk (fitS_at hR.S_cor _ (hk k))) fun i hi => ?_,
    fun m => ?_⟩, ⟨FitS.add fa (fitS_at hR.S_cor _ (g.hid k n)), fun m _ => ?_⟩, mk⟩, fun st' l' => ?_, fun ρ e wh al op c m hc hm => ?_, fun i cs p => ?_⟩
  · obtain ⟨cs, p⟩ := ap i hi
    rw [(eo R i cs pr p kb).2]
    unfold G2.tkey
    simp only [r, hn, if_true]
  · show ka.p m + (hk k).p m = (hk k).p m
    rw [kz]; grind
  · rw [va, (hR.K_ok kb).1]; rfl
  · rw [(loaded' hI hb (List.suffix_refl _) l').1]
    refine tab_congr fun m hm => ?_
    have := congrArg (·.p m) va
    rw [hid_bat r kb] at this
    simp only [Sec.add, visB, hidB, newB, if_pos hm] at this
    rw [← this]; grind
  · obtain ⟨_, kz, -, a2, -, ft⟩ := entries_fit hI hn r
    obtain rfl := a2 kb
    rw [← (hR.K_ok kb).1] at hc
    rw [(longQ_true hR (fun u => (ft _ e al rfl u).2) op).2 _ (by have := Nat.mul_le_mul_left 2048 (show c + 1 ≤ R.K from hc); omega),
      ← form_add E _ _ _ _ _ (What.flat_of_lin rfl)]
    exact flat_getD 2048 _ 0 _ (List.getElem?_range hc) hm
  have hi : ∀ {i cs}, h.Passed n i cs → i ∈ R.hon R.S := fun p => by
    have := passed_hon hI.1 r p
    rwa [if_neg (by rw [kb]; decide)] at this
  rw [(eo R i cs pr p kb).1]
  refine ⟨hi p, fun m hm => ?_, funext fun m => ?_, fun cs' u pf => ?_, fun l cs' q ne pp m hp hm => ?_⟩
  · unfold G2.tout
    simp only [r, hn, if_true]
    rw [o1 i cs p]
    simp only [Sec.add, (dpr_low R ω t (g.lt n) i).1 m hm, (priv_low R _ i).1 m hm]; grind
  · unfold G2.tout
    simp only [r, hn, if_true]
    rw [o1 i cs p]
    simp only [Sec.add, (dpr_low R ω t (g.lt n) i).2 m, (priv_low R _ i).2 m]; grind
  · obtain ⟨y, rfl⟩ := pf
    obtain ⟨-, kp, ln, ec⟩ := (hI.1.pass n R ω t _ r i cs).1 p
    have l6 : R.k + 6 ≤ cs.length := by
      rw [ec, List.length_map, ln]
      unfold Par.stop
      rw [if_neg (by rw [kb]; decide)]
      split <;> omega
    unfold liveOf
    rw [← (hI.1.fix n R ω t _ r).2.2 x rfl i cs p, cand_take, ← cand_take R (cs ++ y), List.take_append_of_le_length l6, cand_take]
  · rw [(eo R l cs' pr q kb).1, (vs i (hi p)).1, (vs l (hi q)).1]
    exact pair_out vo (hi p) (hi q) ne hp hm
end E2E.PB.Tr
