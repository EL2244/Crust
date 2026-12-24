import Frm.InvSigners
import Frm.StdKeyAt
namespace Frm.Inv
open Skel Skel.Dist Comp Classical Lean.Grind

section
variable {Pt Ky Pk In X O Out HX HY : Type} {D : Cls Ky Pk Unit In X O HX HY} {L : Plain D Out} {key : X → Ky} {ε : Rat}
/-- **Key by key**: for each key of key generation, the simulator of OnStd, which does not depend on the key, serves the ideal
execution with this key. -/
theorem OnStd.byKey (h : OnStd L key ε) (hε : 0 ≤ ε) (P : Pol Pt) (n : Nat) {uY : List HY} (hY : uY ≠ []) {x : X}
    (hx : (D.gen.map D.kval).Supp x) :
    Realizes (n * ε) (ideal D.std P D.x0 uY (Std.stdSrc (.pure x) (fun x => Pub.key (D.pk (key x))) (fun x => (D.slot (key x)).map (·.2)) mkSlot n))
      (Std.simStd D.std P mkSlot some n L.sim) (((L.alg.stored D.kval key).at x).res P true uY) :=
  Std.sim_realizes_key (F := L.alg.stored D.kval key) P D.x0 n hY hε (std_shape D) (h Pt P n uY hY).1 hx

/-- The class and the signer with another distribution of keys. -/
def Cls.keys (D : Cls Ky Pk Unit In X O HX HY) (gen : Dist Ky) : Cls Ky Pk Unit In X O HX HY := { D with gen := gen }
def Plain.keys (L : Plain D Out) (gen : Dist Ky) : Plain (D.keys gen) Out := ⟨L.ev, L.fake⟩
theorem go_keys (gen k e m h) : ∀ j vs, (D.keys gen).go k e m h j vs = D.go k e m h j vs
  | 0, _ => rfl
  | j + 1, vs => by simp only [Cls.go, go_keys gen k e m h j]; rfl
theorem Plain.Hides.keys (h : L.Hides ε) {gen : Dist Ky} (s : ∀ k, gen.Supp k → D.gen.Supp k) : (L.keys gen).Hides ε :=
  fun k hk m y => by simp only [go_keys]; exact h k (s k hk) m y
end

variable {Pt K G G₂ Gt In HX HY : Type} [Field K] [Mod K G] [Mod K G₂] [Mod K Gt] (E : Pairing K G G₂ Gt)
  {u : List K} {g₂ : G₂} (pt : In → HX)
theorem supp_any (hu : All u) (x : K) : (unif u).Supp x :=
  ⟨_, List.mem_map.2 ⟨x, hu.mem x, rfl⟩, Rat.inv_pos.2 (by exact_mod_cast List.length_pos_of_mem (hu.mem 0))⟩
/-- **Each distribution of keys**, among them x ≠ 0 and a fixed key: weak Boneh-Boyen, and BBS and BBS+ at both depths. -/
theorem keys_secure (hu : All u) (hg : g₂ ≠ 0) (gen : Dist K) (g P₀ : G) (sc : In → HY → K) (B : In → HY → G) :
    ((bb u g₂ pt g sc).keys gen).Secure (bbVf E g₂ pt g sc) 0 ∧ ((bbsTwo u g₂ pt B).keys gen).Secure (bbsVf E g₂ pt B) 0 ∧
      ((bbs u g₂ pt fun m h s => B m h + s •• P₀).keys gen).Secure (bbsPlusVf E g₂ pt B P₀) 0 ∧
      ((bbsStored u g₂ pt B).keys gen).Secure (bbsVf E g₂ pt B) 0 ∧ ((bbsPlus u g₂ pt B P₀).keys gen).Secure (bbsPlusVf E g₂ pt B P₀) 0 :=
  ⟨Plain.secure _ Rat.le_refl ((bb_hides u g₂ pt hu hg g sc).keys fun k _ => supp_any hu k) _,
   Plain.secure _ Rat.le_refl ((bbsTwo_hides u g₂ pt B hu hg).keys fun k _ => supp_any hu k) _,
   Plain.secure _ Rat.le_refl ((bbs_hides u g₂ pt hu hg _).keys fun k _ => supp_any hu k) _,
   Plain.secure _ Rat.le_refl ((bbsStored_hides u g₂ pt B).keys fun k _ => supp_any hu k) _,
   Plain.secure _ Rat.le_refl ((bbsPlus_hides u g₂ pt B P₀).keys fun k _ => supp_any hu k) _⟩

/-- The signer of the full scheme that draws θ ≠ 0, and draws again at x + m + θ y = 0. -/
noncomputable def bbStar (u : List K) (g₂ : G₂) (pt : In → HX) (g : G) (sc : In → HY → K) : Plain (bbStdCls u g₂ pt g sc) (G × K) where
  ev k m h := (unif (having (nz u) fun t => k.1 + t * k.2 + sc m h ≠ 0)).bind fun t => .pure ((k.1 + t * k.2 + sc m h)⁻¹ •• g, t)
  fake := (bbFull u g₂ pt g sc).fake
/-- **The full scheme with x, y, θ ≠ 0** is reached with the error 1 / p + 1 / (p − 1) for each slot. -/
theorem bbStar_secure (hu : All u) (hg : g₂ ≠ 0) (g : G) (sc : In → HY → K) :
    (bbStar u g₂ pt g sc).Secure (bbFullVf E g₂ pt g sc) ((u.length : Rat)⁻¹ + ((nz u).length : Rat)⁻¹) :=
  Plain.secure _ (Rat.add_nonneg (inv_nonneg' Rat.natCast_nonneg) (inv_nonneg' Rat.natCast_nonneg))
    (hides_near (D := bbStdCls u g₂ pt g sc) ⟨(bbFull u g₂ pt g sc).ev, (bbFull u g₂ pt g sc).fake⟩
      (fun k _ m h => by simp only [go_gen]; exact bbFull_hides u g₂ pt hu hg g sc k (supp_all u g₂ pt g sc hu k) m h) _
      fun k hk m h => by
        have a := close_again hu.nodup (· ≠ 0) (fun a b => by grind) fun t => Dist.pure ((k.1 + t * k.2 + sc m h)⁻¹ •• g, t)
        rw [show having u (· ≠ 0) = nz u from List.filter_congr fun _ _ => by simp] at a
        exact a.trans (close_again (u := nz u) (hu.nodup.filter _) (fun t => k.1 + t * k.2 + sc m h ≠ 0)
          (fun a b => by have := std_key u g₂ pt g sc hk; grind) _)) _

theorem pair_iff (hg : g₂ ≠ 0) (w : K) (A B : G) : E.e A (w •• g₂) = E.e B g₂ ↔ w •• A = B := by
  rw [E.move]; exact ⟨E.inj hg, fun h => by rw [h]⟩
/-- **What the verifiers accept** under an honest key: one point for each exponent with a non-zero denominator w. At w = 0, BBS and
BBS+ accept only if the signed point is 0, the full scheme accepts nothing, and the weak scheme accepts the point 0. -/
theorem verifiers_exact (hg : g₂ ≠ 0) {g : G} (h1 : g ≠ 0) (B : In → HY → G) (P₀ : G) (sc : In → HY → K) (x y θ s : K) (m : In) (A : G) :
    bbsVf E g₂ pt B Pt (.key (x •• g₂)) m (A, θ) = .ask (pt m) (fun h => .ret (decide ((x + θ) •• A = B m h))) ∧
    bbsPlusVf E g₂ pt B P₀ Pt (.key (x •• g₂)) m (A, θ, s) = .ask (pt m) (fun h => .ret (decide ((x + θ) •• A = B m h + s •• P₀))) ∧
    bbVf E g₂ pt g sc Pt (.key (x •• g₂)) m A = .ask (pt m) (fun h => .ret (decide (A = (x + sc m h)⁻¹ •• g))) ∧
    bbFullVf E g₂ pt g sc Pt (.key (x •• g₂, y •• g₂)) m (A, θ) =
      .ask (pt m) (fun h => .ret (decide ((x + θ * y + sc m h) •• A = g))) := by
  refine ⟨?_, ?_, ?_, by simp only [bbFullVf, eqVf, full_point, pair_iff E hg]⟩ <;>
    simp only [bbsVf, bbsPlusVf, bbVf, eqVf, ← Mod.add_smul, pair_iff E hg, bb_unique E g₂ g hg h1]

/-- **Groups of prime order have a pairing**: if a ≠ 0 and b ≠ 0 generate and c ≠ 0, there is one with e(a, b) = c. -/
theorem pairing_exists {a : G} {b : G₂} {c : Gt} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (sa : ∀ z, ∃ r : K, z = r •• a)
    (sb : ∀ z, ∃ r : K, z = r •• b) : ∃ E : Pairing K G G₂ Gt, E.e a b = c := by
  have un : ∀ {M : Type} [Mod K M] {a : M}, a ≠ 0 → ∀ {r s : K}, r •• a = s •• a → r = s := fun {M} _ {a} h r s e => by
    have : (r + (-1) * s) •• a = 0 := by rw [Mod.add_smul, Mod.mul_smul, e]; exact Lss.add_neg _
    have := free h this; grind
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice sa
  obtain ⟨f', hf'⟩ := Classical.axiomOfChoice sb
  refine ⟨⟨fun z w => (f z * f' w) •• c, fun z z' r w => ?_, fun z w w' r => ?_, fun z w h => ?_⟩, ?_⟩
  · rw [show f (z + r •• z') = f z + r * f z' from un ha (by rw [← hf, Mod.add_smul, Mod.mul_smul, ← hf, ← hf]),
      ← Mod.mul_smul, ← Mod.add_smul]; congr 1; grind
  · rw [show f' (w + r •• w') = f' w + r * f' w' from un hb (by rw [← hf', Mod.add_smul, Mod.mul_smul, ← hf', ← hf']),
      ← Mod.mul_smul, ← Mod.add_smul]; congr 1; grind
  · have := free hc h
    by_cases d : f z = 0
    · exact .inl (by rw [hf z, d, Mod.zero_smul])
    · exact .inr (by rw [hf' w, show f' w = 0 by grind, Mod.zero_smul])
  · show (f a * f' b) •• c = c
    rw [show f a = 1 from un ha (by rw [← hf, Mod.one_smul]), show f' b = 1 from un hb (by rw [← hf', Mod.one_smul]),
      show (1 : K) * 1 = 1 by grind, Mod.one_smul]
end Frm.Inv
