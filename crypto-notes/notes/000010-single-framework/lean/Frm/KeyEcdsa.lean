import Frm.InvEcdsa
import Frm.InvStd
import Frm.KeyEcdsaSlots
namespace Frm.Key.Ecdsa
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Std Frm.Inv
variable {Pt K G In HX HY : Type} [Field K] [Mod K G] (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K)

abbrev PK (Pt G : Type) := Inv.Pub Pt G Unit
def key (x : K) : V K := (x, 0, 0, 0)
/-- The signer of ECDSA, with the key in the first coordinate and no retry at r = 0 or s = 0. -/
noncomputable def alg : Alg (V K) (PK Pt G) In (K × K) HX HY where
  gen := (unif (nz u)).map key
  pub k := .key (k.1 •• g)
  eval k m := .ask (pt m) fun h => .coin (unif (nz u)) fun r => .ret (conv (r •• g), sig g conv k.1 r (hs h))
/-- The slot (k, k⁻¹, k⁻¹ x). -/
noncomputable def slot (x : V K) : Dist (V K) := (unif (nz u)).map fun k => (k, k⁻¹, k⁻¹ * x.1, 0)
/-- Open R = k g, then s. -/
def prg : Prg Pt (PK Pt G) In Nat (V K) (W K G) HX HY where
  once := true
  G a := [0, a + 1]
  W _ p := match p with | [.key _, .slot W _] => some W | _ => none
  next a _ m vs := match vs with
    | [] => .ret (some fun v => form z4 z4 (1, 0, 0, 0) g (v 0) (v (a + 1)))
    | [R] => .ask (pt m) fun h => .ret (some fun v => sMap (hs h) (conv R.2.2) (v 0) (v (a + 1)))
    | _ => .ret none
  o0 := (0, 0, 0)
/-- The point that the verifier computes. -/
def point (y : G) (h : K) (σ : K × K) : G := σ.2⁻¹ •• (h •• g + σ.1 •• y)
def sim (_ : Nat) (p : List (PK Pt G)) (m : In) (σ : K × K) : Prog HX HY (List (W K G)) := match p with
  | .key y :: _ => .ask (pt m) fun h => .ret [(0, 0, point g y (hs h) σ), (σ.2, 0, 0)]
  | _ => .ret []

theorem point_eq (y : G) (h : K) (σ : K × K) : (h * σ.2⁻¹) •• g + (σ.1 * σ.2⁻¹) •• y = point g y h σ := by
  unfold point; rw [Mod.smul_add, ← Mod.mul_smul, ← Mod.mul_smul, CommSemiring.mul_comm h, CommSemiring.mul_comm σ.1]
theorem point_sig {x k h : K} (hk : k ≠ 0) (c : sig g conv x k h ≠ 0) : point g (x •• g) h (conv (k •• g), sig g conv x k h) = k •• g := by
  unfold point; dsimp only
  rw [← Mod.mul_smul, ← Mod.add_smul, ← Mod.mul_smul]
  congr 1
  unfold sig at c ⊢; generalize h + conv (k •• g) * x = w at c ⊢
  have : w ≠ 0 := fun z => c (by rw [z]; grind)
  grind

theorem shape : Shape (prg (Pt := Pt) g conv pt hs) some 2 where
  groups _ := rfl
  fresh _ _ h := ⟨rfl, fun _ h' => by cases h; cases h'; rfl⟩
  depth a p m vs h := by match vs, h with | _ :: _ :: _, _ => rfl
  reads a p m vs := by
    simp only [prg]; split
    · intro φ h; cases h; exact (form_lin _ _ _ _ a).reads
    · intro _ φ h; cases h; exact (form_lin _ _ _ _ a).reads
    · intro φ h; cases h
theorem r_val (k a b : K) (kv : V K) : form (G := G) z4 z4 (1, 0, 0, 0) g kv (k, a, b, 0) = (0, 0, k •• g) :=
  w_ext (by unfold dot; grind) (by unfold dot; grind) (congrArg (· •• g) (by unfold dot; grind))
theorem supp_gen {k : V K} (h : (alg (Pt := Pt) u g conv pt hs).gen.Supp k) : ∃ x, x ≠ 0 ∧ k = key x :=
  let ⟨x, hx, e⟩ := supp_map h; ⟨x, supp_nz hx, e⟩

variable {t : Nat} (ht : ∀ c, ((nz u).filter fun k => decide (conv (k •• g) = c)).length ≤ t)
include ht
theorem outSim (uY : List HY) : OutSim (prg (Pt := Pt) g conv pt hs) (alg u g conv pt hs) (slot u) Inv.mkSlot some 2 uY (sim g pt hs) (Inv.slotErr u t) where
  key _ _ _ _ _ h := nomatch h
  slot k a j W m τ hk _ := fun F hF => by
    obtain ⟨x, hx, rfl⟩ := supp_gen u g conv pt hs hk
    simp only [slot, trace, prg, hbind, HP.prog, two, alg, key, sim, Prog.bind, E_bind, E_map, E_ask, E_coin, E_ret, List.nil_append,
      List.cons_append, r_val, s_val]
    rw [E_comm]
    have e : ∀ c : Rat, 0 ≤ c → ∀ f : HY × Table HX HY → Rat, (lazy uY τ (pt m)).E (fun r => f r + c) ≤ (lazy uY τ (pt m)).E f + c :=
      fun c hc f => by rw [E_add]; exact Rat.add_le_add_left.2 (E_le_const _ hc fun _ _ => Rat.le_refl)
    refine Rat.le_trans (E_mono_supp fun r hr => ?_) (e _ (Inv.slotErr_nonneg u _) _)
    simp only [E_lazy_some (Run.lazy_ext hr).1]
    have := (close_bad (unif (nz u)) (fun k => [((0 : K), (0 : K), k •• g), (sig g conv x k (hs r.1), 0, 0)])
      (fun k => [(0, 0, point g (x •• g) (hs r.1) (conv (k •• g), sig g conv x k (hs r.1))), (sig g conv x k (hs r.1), 0, 0)])
      (fun k => decide (sig g conv x k (hs r.1) = 0)) fun k hk c => by
        rw [point_sig g conv (supp_nz hk) (by simpa using c)]).mono (rare_zero u g conv ht hx (hs r.1)) (fun l => F (l, r.2)) fun _ => hF _
    rw [E_map, E_map] at this; exact this

omit ht
/-- The tweak w: key x + w, public key y + w g, slot (k, k⁻¹, k⁻¹ x + w k⁻¹), refused if the derived public key is 0. -/
noncomputable def tweak : Tweak K (V K) (PK Pt G) where
  τ := key
  dp w p := match p with | .key y => .key (y + w •• g) | p => p
  sh w s := (s.1, s.2.1, s.2.2.1 + w * s.2.1, s.2.2.2)
  ok w p := match p with | .key y => decide (y + w •• g ≠ 0) | _ => false
theorem supp_of_mem {α β : Type} {l : List α} {x : α} (h : x ∈ l) (f : α → β) : ((unif l).map f).Supp (f x) := by
  have p : (0 : Rat) < (l.length : Rat)⁻¹ := Rat.inv_pos.2 (by exact_mod_cast List.length_pos_of_mem h)
  refine ⟨(l.length : Rat)⁻¹ * 1, List.mem_flatMap.2 ⟨(x, _), List.mem_map.2 ⟨x, h, rfl⟩, List.mem_map.2 ⟨(f x, 1), List.mem_singleton.2 rfl, rfl⟩⟩, ?_⟩
  rwa [Rat.mul_one]
theorem tweak_fits (hu : Inv.All u) : (tweak g).Fits K (alg (Pt := Pt) u g conv pt hs) (slot u) where
  supp k w hk ok := by
    obtain ⟨x, hx, rfl⟩ := supp_gen u g conv pt hs hk
    have e : key x + key w = key (x + w) := show vadd _ _ = _ from v_ext (by simp only [vadd, key]; grind)
    have n : x •• g + w •• g ≠ 0 := of_decide_eq_true ok
    rw [show (tweak (Pt := Pt) g).τ w = key w from rfl, e]
    have z : x + w ≠ 0 := fun z => n (by rw [← Mod.add_smul, z, Mod.zero_smul])
    exact supp_of_mem (List.mem_filter.2 ⟨hu.mem _, by simpa using z⟩) key
  pub k w := congrArg Inv.Pub.key (Mod.add_smul k.1 w g)
  slot k w _ F := by
    simp only [slot, E_map, tweak]
    exact E_congr _ fun r => congrArg (fun z => F (r, r⁻¹, z, 0)) (show r⁻¹ * (k.1 + w) = _ by grind)
end Frm.Key.Ecdsa
