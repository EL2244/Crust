import Signer.AloneDef
import Signer.Standard
/-! The spare oracle costs no query to H. -/
namespace MlDsa.Signer.Split
open Skel Skel.Q Skel.Dist Classical Quant Target.Id
open Problems (Y Mat Sb Sol succSTM bytesOf)
open FinSum (univ)
open Modular (Fq)
attribute [local irreducible] FinSum.funsOn FinSum.FinT.elems
variable {G : Reg XQ Y} (S : Split G) {α β : Type}

theorem held_zero : held (hpt (bytesOf (fun _ => 0 : Cnt.Key))) = true := by decide +kernel
theorem inH_toH (p : XQ) : (inH (toH p)).isSome := by
  unfold toH
  split
  · assumption
  · rfl
def mix (h a : XQ → Y) (p : XQ) : Y := if (inH p).isSome then h p else a p
theorem mix_mean (y0 : Y) (zs : List XQ) (F : (XQ → Y) → Rat) :
    ((tabs (univ Y) y0 zs).E fun h => (tabs (univ Y) y0 zs).E fun a => F (mix h a)) = (tabs (univ Y) y0 zs).E F := by
  unfold tabs
  induction zs generalizing F with
  | nil =>
    simp only [prodF, E_pure]
    exact congrArg F (funext fun p => ite_self _)
  | cons x zs ih =>
    have e : ∀ h a y y', mix (setAt h x y) (setAt a x y') = setAt (mix h a) x (if (inH x).isSome then y else y') := fun h a y y' =>
      funext fun p => by
        unfold mix setAt
        by_cases c : p = x
        · simp only [c, if_true]
        · simp only [if_neg c]
    simp only [prodF, E_bind, E_map, e]
    refine Eq.trans (E_congr _ fun y => (E_comm _ _ _).trans (E_congr _ fun y' =>
      ih fun g => F (setAt g x (if (inH x).isSome then y else y')))) ?_
    by_cases c : (inH x).isSome
    · simp only [if_pos c, Br.unif_const Hard.full y0]
    · simp only [if_neg c, Br.unif_const Hard.full y0]
theorem call_own (u τ : Table XQ Y) (hτ : ∀ p ∈ G.pts, look τ p ≠ none) (h a : XQ → Y) (v : G.V) :
    (reg (onH G)).orc (over u h) (fun b => v (if (inH (G.pt b)).isSome then b else (reg G).act (over (u ++ τ) (fun _ => G.y0) (G.pt b)) b)) =
      (reg G).orc (over u (mix h (over τ a))) v := funext fun (b : G.B) => by
  have r : ∀ y (b : G.B), (reg (onH G)).act y b = if held (toH (G.pt b)) then b else G.act y b := fun _ _ => rfl
  have t : ∀ y (b : G.B), G.pt ((reg (onH G)).act y b) = G.pt b := fun y b => by rw [r]; split; rfl; exact G.pt_act ..
  show v (if (inH (G.pt ((reg (onH G)).act (over u h (toH (G.pt b))) b))).isSome then (reg (onH G)).act (over u h (toH (G.pt b))) b else
    (reg G).act (over (u ++ τ) (fun _ => G.y0) (G.pt ((reg (onH G)).act (over u h (toH (G.pt b))) b))) ((reg (onH G)).act (over u h (toH (G.pt b))) b)) =
      v ((reg G).act (over u (mix h (over τ a)) (G.pt b)) b)
  rw [t]
  by_cases c : (inH (G.pt b)).isSome
  · have e : toH (G.pt b) = G.pt b := if_pos c
    have o : over u (mix h (over τ a)) (G.pt b) = over u h (G.pt b) := by simp only [over, mix, if_pos c]
    refine congrArg v ((if_pos c).trans ((r _ b).trans ?_))
    rw [e, o]; rfl
  · have e : held (toH (G.pt b)) = true := by unfold toH; rw [if_neg c]; exact held_zero
    have o : over (u ++ τ) (fun _ => G.y0) (G.pt b) = over u (mix h (over τ a)) (G.pt b) := by
      rw [over_append]
      cases z : look τ (G.pt b) with
      | none => exact absurd z (hτ (G.pt b) (List.mem_map.2 ⟨b, G.all b, rfl⟩))
      | some y => simp only [over, mix, if_neg c, z, Option.getD_some]
    refine congrArg v ((if_neg c).trans ?_)
    rw [o]
    exact congrArg _ ((r _ b).trans (if_pos e))
theorem ev_own {zs : List XQ} (hn : zs.Nodup) (h : XQ → Y) (g : α → Rat) (T : QP (reg G) XQ Y α) (c : Cov zs T) (τ : Table XQ Y)
    (hτ : ∀ p ∈ G.pts, look τ p ≠ none) (v : G.V) :
    ev (R := reg (onH G)) h g (own T τ) v = (tabs (univ Y) G.y0 zs).E fun a => ev (R := reg G) (mix h (over τ a)) g T v := by
  induction T generalizing τ v with
  | ret x => simp only [own, ev]; rw [E_const, tabs_mass Hard.full, Rat.one_mul]; rfl
  | ask p k ih =>
    unfold own
    by_cases e : (inH p).isSome
    · rw [if_pos e]
      simp only [ev, show ∀ a, mix h a p = h p from fun _ => if_pos e]
      exact ih _ (c.2 _) τ hτ v
    · rw [if_neg e]
      simp only [ev, show ∀ a, mix h a p = a p from fun _ => if_neg e]
      exact lazy_mean Hard.full G.y0 hn c.1 τ _ (fun y a => ev (R := reg G) (mix h a) g (k y) v) fun r hr =>
        ih _ (c.2 _) r.2 (fun p hp => lazy_keeps hr _ (hτ p hp)) v
  | coin d k ih =>
    simp only [own, ev]
    rw [E_comm (tabs (univ Y) G.y0 zs)]
    exact E_congr_supp fun b hb => ih b (c b hb) τ hτ v
  | meas I k ih =>
    simp only [own, ev]
    rw [E_lsum]
    exact lsum_congr fun o ho => ih o (c o ho) τ hτ _
  | qry u k ih =>
    unfold own
    refine (ev_perm (G := reg (onH G)) (fun (b : G.B) => ?_) h g _ v).trans ?_
    · have inv : ∀ (f : XQ → Y) (π : G.B → G.B), (∀ b, π b = if (inH (G.pt b)).isSome then b else (reg G).act (f (G.pt b)) b) → π (π b) = b :=
        fun f π e => by
          by_cases c : (inH (G.pt b)).isSome
          · have z : π b = b := (e b).trans (if_pos c)
            rw [z, z]
          · have z : π b = (reg G).act (f (G.pt b)) b := (e b).trans (if_neg c)
            have t : G.pt (π b) = G.pt b := z ▸ (reg G).pt_act _ b
            rw [e, t]
            exact (if_neg c).trans ((congrArg _ z).trans ((reg G).act_act ..))
      exact inv _ _ fun _ => rfl
    · refine (ih c τ hτ _).trans (E_congr _ fun a => ?_)
      exact congrArg (ev (R := reg G) (mix h (over τ a)) g k) (call_own u τ hτ h a v)
theorem val_alone (T : QP (reg G) XQ Y α) (f : α → Prog Bytes Y Bool) :
    val (univ Y) [] ((S.alone T).bind fun x => .ofProg ((f x).mapQ hpt)) = val (univ Y) [] (T.bind fun x => .ofProg ((f x).mapQ hpt)) := by
  have pm : ∀ (h a : XQ → Y) (P : Prog Bytes Y Bool), pv (mix h a) ind (P.mapQ hpt) = pv h ind (P.mapQ hpt) := fun h a P => by
    induction P with
    | ret x => rfl
    | ask x k ih => exact ih _
    | coin d k ih => exact E_congr _ ih
  obtain ⟨z₀, c₀⟩ := Br.some_cov Hard.full T
  obtain ⟨z₁, -, p₁, m₁, c₁⟩ := exists_cov Hard.full (T.bind fun x => .ofProg ((f x).mapQ hpt)) z₀
  obtain ⟨zs, hn, p₂, m₂, c₂⟩ := exists_cov Hard.full ((S.alone T).bind fun x => .ofProg ((f x).mapQ hpt)) z₁
  rw [val_eq' Hard.full G.y0 hn p₂ _ c₂, val_eq' Hard.full G.y0 hn (fun x hx => m₂ x (p₁ x hx)) _ (c₁.mono m₂), ← mix_mean G.y0 zs fun h => ev (over [] h) ind (T.bind fun x => .ofProg ((f x).mapQ hpt)) (reg G).v0]
  refine E_congr _ fun h => ?_
  simp only [over_nil, ev_bind_ofProg, pm]
  refine Eq.trans (E_congr_supp fun τ hτ => (S.moved.ev_standard h _ _).trans
    (ev_own hn h _ T (c₀.mono fun x hx => m₂ x (m₁ x hx)) τ (fill_total _ _ hτ).1 G.v0)) ?_
  exact fill_mean Hard.full G.y0 hn _ (fun x hx => m₂ x (p₁ x hx)) [] fun a => ev (R := reg G) (mix h a) _ T G.v0
theorem budget_own {n : Nat} {T : QP (reg G) XQ Y α} (h : T.Budget (fun _ => 1) 1 n) (τ) : (own T τ).Budget (fun _ => 1) 1 n := by
  induction T generalizing n τ with
  | ret x => trivial
  | ask q k ih =>
    unfold own
    split
    · exact ⟨h.1, fun a => ih a (h.2 a) τ⟩
    · exact fun r _ => (ih _ (h.2 _) _).mono (Nat.sub_le ..)
  | coin d k ih => exact fun b hb => ih b (h b hb) τ
  | meas I k ih => exact fun o => ih o (h o) τ
  | qry u k ih => exact fun _ => ⟨h.1, ih h.2 τ⟩
theorem asks_own (T : QP (reg G) XQ Y α) (τ) : QAsks (fun p => (inH p).isSome) (own T τ) := by
  induction T generalizing τ with
  | ret x => trivial
  | ask q k ih =>
    unfold own
    split
    · exact ⟨‹_›, fun a => ih a τ⟩
    · exact fun r _ => ih _ _
  | coin d k ih => exact fun b _ => ih b τ
  | meas I k ih => exact fun o => ih o τ
  | qry u k ih => exact fun _ => ih τ
theorem asks_steps {p : XQ → Prop} {T : QP (reg G) XQ Y α} (h : QAsks p T) : QAsks p (S.steps T) := by
  induction T with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
  | meas I k ih => exact fun o => ih o (h o)
  | qry u k ih => exact fun _ _ _ => ih h
theorem alone_of (dist : Mat → List Fq → QP (reg G) XQ Y Bool) (solve : Sb → Mat → List Fq → QP (reg G) XQ Y Sol) :
    Alone { X := XQ, inH := inH, R := reg G, dist, solve } (S.solver solve) := by
  let B : Quant.QRed := { X := XQ, inH := inH, R := reg G, dist, solve }
  refine ⟨fun _ => inH_toH _, ?_, fun sb M t => ⟨fun τ _ => S.moved.plain_steps _, fun τ _ _ => S.moved.asks_steps (asks_own _ τ),
    fun c h τ _ _ => S.moved.budget_steps (budget_own h τ)⟩⟩
  have i : ∀ p x, inH p = some x → p = hpt x := fun p x e => by
    obtain ⟨d, y, i⟩ := p
    cases d <;> cases i <;> cases e
    rfl
  exact E_congr _ fun sb => E_congr _ fun M => E_congr _ fun t =>
    (@Hard.den_solve (S.solver solve) (inferInstance : DecidableEq XQ) hpt (fun _ => rfl) i (Problems.PK.checkSol sb M t) sb M t).trans
      ((S.val_alone (solve sb M t) _).trans
        (@Hard.den_solve B (inferInstance : DecidableEq XQ) hpt (fun _ => rfl) i (Problems.PK.checkSol sb M t) sb M t).symm)
end MlDsa.Signer.Split
