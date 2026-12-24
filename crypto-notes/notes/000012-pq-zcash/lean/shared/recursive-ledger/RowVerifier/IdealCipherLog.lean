import RowVerifier.DumpDecode
import RowVerifier.IdealCipherCalls
import TowerProofs.Blake3Cipher
/-! The statement on the log over BLAKE3's cipher as an ideal cipher (key = block, state = chaining value, IV, counter, length and flags), asked both ways. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum Leaf.instDecidableEqD TowerProofs.BlakeCipher.finK
set_option maxRecDepth 8000
namespace TowerProofs.SqueezeOracle
open TowerField Leaf
attribute [local irreducible] fK fD
def cT (t : K) : Dg := ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, 0x1b00000040#64⟩
def emb (z : In) : Out × Out := (z.2.2, z.2.1, cT z.1)
def prj (x : Out × Out) : In := (x.2.2.c, x.2.1, x.1)
def On (x : Out × Out) : Prop := emb (prj x) = x
def dx (x y : Dg) : Dg := ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c, x.d ^^^ y.d⟩
theorem dx_dx (x y : Dg) : dx (dx x y) y = x := by simp [dx]
/-- the feed-forward -/
def ff (x : Out × Out) : Out ≃ Out := ⟨fun y => (dx y.1 y.2, dx y.2 x.2.1), fun o => (dx o.1 (dx o.2 x.2.1), dx o.2 x.2.1), fun _ => by simp only [dx_dx], fun _ => by simp only [dx_dx]⟩
def SC : Sq (Out × Out) Out Dg where
  lo := (·.1)
  cv := (·.2.1)
  sq x d j := emb (SQ.sq (prj x) d j)
  Is x := On x → SQ.Is (prj x)
  is x d j l := ⟨fun _ => (SQ.is (prj x) d j l).1, rfl⟩
  ne x d := have h := SQ.ne (prj x) d; ⟨fun e => h.1 (congrArg prj e), fun e => h.2.1 (congrArg prj e), fun e => h.2.2 (congrArg prj e)⟩
/-- the entries on the slice -/
noncomputable def back (D : Finset ((Out × Out) × Cell)) : Finset (In × Cell) := (D.filter (On ·.1)).image fun e => (prj e.1, e.2)
theorem back_ins (D x y) : back (insert (x, y) D) = if On x then insert (prj x, y) (back D) else back D := by rw [back, filter_insert]; split; exact image_insert ..; rfl
theorem cO : Fintype.card Out = 2 ^ 512 := by rw [Fintype.card_prod, cD, ← pow_add]
theorem knowC {α β : Type} {ε : ℝ} {G Q : ℕ} (N : ℕ → Ln) {p : ℕ → List K → IOP (List K) Cell (List K) α} {Φ} (s : ∀ g x u, (p g x).Safe ε (Φ x) [u]) (e0 : 0 ≤ ε) (e1 : 1 / 2 ^ 192 ≤ G * ε) (q0 : Q ≤ 2 ^ 131) (A : OP _ _ β)
    (hQ : ∀ ω, (A.calls ((SC.cip ff).ans ω)).length ≤ Q) : (SC.cip ff).Pr (fun ω => ¬ ∀ g < G, (N g).Know (p g) Φ (back ((SC.cip ff).log ω A ∅))) ≤ BlakeCipher.ρ * (Q * (G * ε) + 3 / 2 * Q ^ 2 / 2 ^ 256) := by
  obtain ⟨Bad, hb⟩ : ∃ Bad : Log In Cell → In × Cell → Prop, ∀ B e, Bad B e ↔ ∃ g ∈ range G, (N g).fmt.Bad ε (fun x => .commit 0 (p g x)) Φ B e := ⟨_, fun _ _ => .rfl⟩
  have hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ G * ε * Fintype.card Cell := fun B x => by
    have : #{y | Bad B (x, y)} ≤ ∑ g ∈ range G, #{y | (N g).fmt.Bad ε (fun x => .commit 0 (p g x)) Φ B (x, y)} := le_trans (card_le_card fun y m => have ⟨g, a, b⟩ := (hb _ _).1 (mem_filter.1 m).2; mem_biUnion.2 ⟨g, a, mem_filter.2 ⟨mem_univ _, b⟩⟩) card_biUnion_le
    refine (Nat.cast_le.2 this).trans ?_
    rw [Nat.cast_sum]; refine (sum_le_card_nsmul _ _ _ fun g _ => (N g).fmt.bad_density _ _ e0 B x).trans (le_of_eq ?_)
    rw [card_range, nsmul_eq_mul, mul_assoc]
  have r0 := zero_le_one.trans BlakeCipher.rho1
  have ro : 2 ^ 131 * 4 < Fintype.card Out ∧ (Fintype.card Out : ℝ) ≤ BlakeCipher.ρ * (Fintype.card Out - (2 ^ 131 : ℕ) * (4 : ℕ) * (4 : ℕ) : ℝ) := by
    rw [cO]; set_option exponentiation.threshold 600 in norm_num [BlakeCipher.ρ]
  have rp := rho_pow ro.1 (by omega) ro.2 r0
  have st := SC.stepC ff (R := fun D => sig.Rb Bad (back D)) (u := G * ε) (v := 1 / 2 ^ 256) (p := 1 / 2 ^ 256) (by positivity) (by positivity) (by positivity) r0 ro.1 rp.1 rp.2 (fun d => by convert den (.refl Out) d; rfl)
    (fun D x n => by
      have := wt.fwd hB _ (prj x) n; rw [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at this
      have l : (#(back D) : ℝ) ≤ #D := Nat.cast_le.2 (card_image_le.trans (card_filter_le ..))
      refine le_trans (Nat.cast_le.2 (card_le_card fun y m => mem_filter.2 ⟨mem_univ _, ?_⟩)) (this.trans (by gcongr))
      have := (mem_filter.1 m).2; rw [back_ins] at this; split at this; exact this; exact (n this).elim)
    (fun D x c n i f b => by
      rw [back_ins] at b; split at b; swap; exact n b
      rename_i o; replace i : _ = 4 := i o
      refine ((Sig.flip fun u => ?_).1 b).elim n fun h => have ⟨_, _, _, _, _, ⟨_, t, _⟩, _⟩ := (hb _ _).1 h; t.is.1.2 i
      simp only [Sig.L1, Sig.forb, if_pos i, Sum.elim_inr, mem_union, mem_biUnion, notMem_empty, false_or, or_false] at u
      obtain ⟨e, me, u⟩ := u; split_ifs at u with a b b; swap; cases u; swap; cases b; swap; cases u
      obtain ⟨e, m2, rfl⟩ := mem_image.1 me; obtain ⟨me, o'⟩ := mem_filter.1 m2
      exact f e me (o'.symm.trans ((congrArg emb (Sum.inr.inj b)).trans o))) fun k => by
      have : #{x : Out | ¬ SC.Is (k, x)} ≤ #((univ : Finset (Dg × K)).image fun p => (p.1, cT p.2)) := card_le_card fun x m => mem_image.2 ⟨(x.1, x.2.c), mem_univ _, congrArg (·.2) (not_imp.1 (mem_filter.1 m).2).1⟩
      refine (Nat.cast_le.2 (this.trans card_image_le)).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right e1 (by positivity)))
      rw [card_univ, Fintype.card_prod, cO, cD, cK, ← pow_add, Nat.cast_pow, Nat.cast_pow, show 512 = 192 + (256 + 64) from rfl, pow_add _ 192]; field_simp; norm_num
  have := (SC.cip ff).bound (by positivity) (by positivity) st (D0 := ∅) Sig.not_rb_empty (by simpa) A hQ
  rw [Ideal.PrC_empty] at this
  refine ((SC.cip ff).Pr_mono fun ω c => by_contra fun n => c fun g l L z y a t m r => ?_).trans (this.trans (le_of_eq (by simp; ring)))
  have k := (N g).fmt.readout (ver := fun x => .commit 0 (p g x)) (fun _ _ b => (hb _ _).2 ⟨g, mem_range.2 l, b⟩) n (s g _) (.commit (Ln.acc r [] (Ln.good t m)))
  exact (congrArg (fun x => Φ _ (List.mapIdx _ x) a) (Ln.it_roots _ _)).mp k
end TowerProofs.SqueezeOracle
namespace CompiledCircuits.BlakeRowVerifier
open TowerProofs TowerProofs.SqueezeOracle LedgerRules.ChainCircuits
attribute [local irreducible] TowerProofs.SqueezeOracle.fK fD instFintypeQ
theorem row_endC {c : Par} {net chw m} (o : c.ok = true) (y : c.lay = true) (v : c.okV = true) (h : c.P.checkB m (tagCv net chw 201) (tagCv net chw 202) = true) {b cap pc ch vx p L} (k : BlakeRowVerifier.check c b cap pc ch vx p L = true)
    {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 131) (A : OP _ _ β) (hQ : ∀ ω, (A.calls ((SC.cip ff).ans ω)).length ≤ Q) :
    (SC.cip ff).Pr (fun ω => ¬ Down c net chw m b cap pc (back ((SC.cip ff).log ω A ∅))) ≤ BlakeCipher.ρ * (Q * (c.G * (1 / 2 ^ (128 + c.s.x))) + 3 / 2 * Q ^ 2 / 2 ^ 256) := by
  refine ((SC.cip ff).Pr_mono fun f => mt (down o y v k (f := Sq.fn ff f ∘ emb) fun e me => ?_)).trans (knowC c.ln (row_safe o y h) (by positivity) ?_ q0 A hQ)
  · obtain ⟨e, m2, rfl⟩ := mem_image.1 me; obtain ⟨me, u⟩ := mem_filter.1 m2
    exact (congrArg (SC.cell _) u).trans ((SC.cip ff).log_gr f A ∅ (fun _ m => (notMem_empty _ m).elim) e me)
  · have y := of_decide_eq_true y
    have : (1 : ℝ) ≤ c.G := by exact_mod_cast (by omega : 1 ≤ c.G)
    exact le_trans (by gcongr; norm_num; omega) (le_mul_of_one_le_left (by positivity) this)
theorem bitsC : BlakeCipher.ρ * ((63 * 2 ^ 128 / 100 : ℝ) * (10 * (1 / 2 ^ 132)) + 3 / 2 * (63 * 2 ^ 128 / 100) ^ 2 / 2 ^ 256) < 1 := by norm_num [BlakeCipher.ρ]
#print axioms row_endC
end CompiledCircuits.BlakeRowVerifier
