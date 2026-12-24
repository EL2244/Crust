import Ml87.Glaze.Moulin.Proof.Engine.FormAlg
import Ml87.Glaze.Moulin.Proof.Engine.FormCalcQuiet
import Ml87.Glaze.Moulin.Proof.Engine.FormLaw
-- A copy of `Moulin.Proof.Engine.FormHopBack`, cut to what is used here, with no constant changed.
open Common
noncomputable section
namespace Moulin.Engine.Hiding.Hop
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
attribute [local irreducible] family elt hidden each poly drawYm drawCu drawGa drawGm drawCover

theorem bind_eq_of {α β : Type} {p p' : Steps G α} {post : α → Prop} (hp : p = p') (he : Ends post p'.run)
    {f f' : α → Steps G β} (hf : ∀ a, post a → Alike (f a) (f' a)) : Alike (p >>= f) (p' >>= f') := by
  subst hp; exact Alike.bind_of he hf
theorem nth_lo (g : Fin 2 → O) (r : Fin 1) : nth g (1 * ((0 : Fin 2) : ℕ) + r) = nth g r := by simp
theorem nth_hi (g : Fin 2 → O) (r : Fin 1) : nth g (1 * ((1 : Fin 2) : ℕ) + r) = nth g (1 + r) := by simp
theorem nth_sub6 {m : ℕ} (g h : Fin m → O) (i : ℕ) : nth (g - h) i = nth g i - nth h i := by
  unfold nth; split_ifs <;> simp
theorem nth_add6 {m : ℕ} (g h : Fin m → O) (i : ℕ) : nth (g + h) i = nth g i + nth h i := by
  unfold nth; split_ifs <;> simp
theorem nth_own_lo (x : FirstDraws G) (r : Fin 1) : nth (own x) r = x.w .sk * x.w .sk := own_low x r
theorem nth_own_hi (x : FirstDraws G) (r : Fin 1) : nth (own x) (1 + r) = x.e1 r * x.w .sk + x.e0 r * x.w .uk := own_high x r
theorem keyed_lk (x : FirstDraws G) (g : Fin 2 → O) (r : Fin 1) :
    keyed x g (.lk r) = nth g (1 * ((0 : Fin 2) : ℕ) + r) - x.w .sk * (x.w .sk) := by
  simp only [keyed, withLk, nth_sub6, nth_own_lo, nth_lo]
theorem nth_smul6 {m : ℕ} (a : O) (g : Fin m → O) (i : ℕ) : nth (a • g) i = a * nth g i := by
  unfold nth; split_ifs <;> simp
theorem nth_val6 (g : Fin 2 → O) (i : Fin 2) : nth g i = g i := dif_pos i.2
theorem fin6_iff (P : ℕ → Prop) : (∀ i : Fin 2, P i) ↔ ∀ r : Fin 1, P r ∧ P (1 + r) := by
  simp only [Fin.forall_fin_two, Fin.forall_fin_one]; rfl
theorem first_same {D D' : Scene G} (hs : D'.s = D.s) (ht : D'.t = D.t) (hL : D'.L = D.L) (x : FirstDraws G)
    (y : Field G → O) : D'.first x y = D.first x y := by
  obtain ⟨s, t, L, V, c1, c2, l⟩ := D; obtain ⟨s', t', L', V', c1', c2', l'⟩ := D'
  simp only at hs ht hL; subst hs ht hL
  funext f
  rcases f with ((_ | _) | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
theorem lift_bind {α β : Type} (p : PartyProg G α) (f : α → PartyProg G β) :
    (OptionT.lift (p >>= f) : Steps G β) = OptionT.lift p >>= fun a => OptionT.lift (f a) := by
  apply OptionT.ext; simp only [OptionT.run_bind_lift, OptionT.run_lift, bind_assoc]
def lastTail (x : FirstDraws G) (m : Field G → O) (t : Mid G) (cu : Fin 3 → Fin 8 → ℤ) (gm : Fin 36 → O) (c : Coins G)
    (zk : Fin 86 → O) (r : (Part G → O) × (Relation G → O)) : Steps G (Kept G) := do
  let D := t.D; let γ := challenge c.2.2
  guard (∀ l d, Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (cu l d + co (D.weigh l d (ow D x) 0) 0))
  let cb ← .lift drawCube
  let ga ← .lift (drawList 2 1 (.wide 15 881438214802))
  guard (∀ i, ∀ n < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (cb i - γ * own x i) n))
  let zl := γ • (t.g - own x) + ga + cb
  closing D j c m (koOwn D x t.g) (clOwn D x t.g t.ym gm) (withLk zl (coverW zk (r.1 + γ • x.w)))
    (withKo zl (coverE zk (r.2 + γ • x.e))) t.pr t.kept
theorem last_eq (x : FirstDraws G) (m : Field G → O) (t : Mid G) (k : Hidden strides) (cu : Fin 3 → Fin 8 → ℤ) (gm : Fin 36 → O)
    (c : Coins G) : last j x m t k cu gm c = k.times 0 (challenge c.2.2) >>= fun zk =>
      OptionT.lift (secrets j (.wide 3 0)) >>= lastTail j x m t cu gm c zk := rfl
attribute [local irreducible] co onCo Scene.exchange Scene.finish Scene.weigh Scene.Ξ Scene.map Scene.b tau challenge pos opening
  Scene.first nth Inner
theorem back_alike (x : FirstDraws G) (hx : ∀ c, x.e (.cl c) = 0) (X zk : Fin 86 → O) (cu : Fin 3 → Fin 8 → ℤ) (gm : Fin 36 → O)
    (u : Field G → O) (t : Mid G) (c : Coins G) (r : (Part G → O) × (Relation G → O)) (m : Field G → O)
    (hm : m = t.D.first (full x X t.ym cu gm) (padded u 0)) (F : Front G) (hD : F.D = t.D) (hk : F.kept = t.kept)
    (hw : F.w = withLk (t.g - own x) (coverW X x.w)) (hv : F.v = view t.D x) (hos : F.os = fun i : Fin 1 => nth (own x) i)
    (hon : F.on = fun i : Fin 1 => nth (own x) (1 + i)) (how : F.ow = ow t.D x) (hpr : F.pr = t.pr) :
    Alike (F.back j (full x X t.ym cu gm) m (coverW (zk - challenge c.2.2 • X) r.1)
      (coverE (zk - challenge c.2.2 • X) r.2 - challenge c.2.2 • F.D.b (padded u 0)) (pure c)) (lastTail j x m t cu gm c zk r) := by
  obtain ⟨D, kept, w, v, os, on, ow', pr⟩ := F
  obtain ⟨g, ym, pr', kept', D'⟩ := t
  simp only at hm hD hk hw hv hos hon how hpr
  subst hD hk hw hv hos hon how hpr
  unfold Front.back lastTail
  refine Alike.bind (.refl _) fun _ => ?_
  refine (Alike.law quiet_drawCube (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt 1 (quiet_cube _))
    (fun g (i : Fin 2) (r : Fin 1) => nth g (1 * i + r)) (six_law _) _).symm.trans ?_
  refine Alike.bind (.refl _) fun cb => ?_
  refine (Alike.law (quiet_drawList 2 1 _) (Quiet.family fun _ => Quiet.family fun _ => Quiet.elt 1 (Quiet.draw _))
    (fun g (i : Fin 2) (r : Fin 1) => nth g (1 * i + r)) (six_law _) _).symm.trans ?_
  refine Alike.bind (.refl _) fun ga => ?_
  unfold closing
  extract_lets mw me m6 zl γ m6'
  have hmw : mw = withLk (cb + ga) (coverW (zk - γ • X) r.1) := by
    funext p; cases p <;> first | rfl | simp only [mw, withLk, nth_lo, nth_add6]
  have hme : me = withKo (cb + ga) (coverE (zk - γ • X) r.2 - γ • D.b (padded u 0)) := by
    funext l; cases l <;> first | rfl | simp only [me, withKo, nth_hi, nth_add6]
  have hzl : zl = γ • (g - own x) + (cb + ga) := by simp only [zl, γ]; abel
  have h6 : m6 = m6' := by
    have := tau_eq D x hx X zk ym cu gm u g (cb + ga) r.1 r.2 c.2.2
    simp only [← hm] at this
    funext f
    rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | l | _ <;> try rfl
    simp only [m6, m6', hmw, hme, hzl]
    exact congrFun this l
  have hz : mw + γ • withLk (g - own x) (coverW X x.w) = withLk zl (coverW zk (r.1 + γ • x.w)) := by
    rw [hmw, hzl]
    funext p
    cases p <;> simp only [withLk, coverW, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, nth_add6, nth_smul6,
      nth_sub6] <;> ring
  simp only [pure_bind]
  refine (Alike.bind (.refl _) fun x => Alike.opening c _).trans ?_
  refine (Alike.bind (.refl _) fun x => (Alike.swap (quiet_guard _) _ _).symm).trans ?_
  refine (Alike.swap (quiet_guard _) _ _).symm.trans (Alike.of_eq (bind_both (guard_eq ?_) fun _ => ?_))
  · have := fin6_iff fun v => ∀ i < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (nth cb v - γ * nth (own x) v) i)
    simp only [nth_val6] at this
    rw [this]
    simp only [nth_lo, nth_hi, imp_and, forall_and, γ]
  · rw [← h6, ← hz]
end Moulin.Engine.Hiding.Hop
