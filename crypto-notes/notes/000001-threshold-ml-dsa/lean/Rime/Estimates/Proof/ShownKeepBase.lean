import Common.Hops.Proof.LawVia
import Rime.Estimates.Proof.ShownPlan
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Shown
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {τ : Asks ρ W} {τ' : Asks' ρ W}

section Rel
variable {Z Z' α α' β β' : Type} {V : Z → Type} {V' : Z' → Type} {t : (z : Z) → V z} {t' : (z : Z') → V' z}
def Rel (t : (z : Z) → V z) (t' : (z : Z') → V' z) (P : α → α' → Prop) (p : Prog Z V α) (p' : Prog Z' V' α') : Prop :=
  ∀ F F' : _ → ℝ≥0∞, (∀ r r', P r r' → F r ≤ F' r') → avg (fixed t p) F ≤ avg (fixed t' p') F'
variable {P : α → α' → Prop} {P' : β → β' → Prop}
theorem rel_pure {a a'} (h : P a a') : Rel t t' P (pure a) (pure a') := fun F F' le => by
  rw [fixed_pure, fixed_pure, avg_pure, avg_pure]; exact le _ _ h
theorem rel_bind {p p'} {f : β → Prog Z V α} {f' : β' → Prog Z' V' α'} (h : Rel t t' P' p p')
    (h' : ∀ b b', P' b b' → Rel t t' P (f b) (f' b')) : Rel t t' P (p >>= f) (p' >>= f') := fun F F' le => by
  rw [fixed_bind, fixed_bind, avg_bind, avg_bind]
  exact h (fun b => avg (fixed t (f b)) F) (fun b => avg (fixed t' (f' b)) F') fun b b' e => h' b b' e F F' le
theorem rel_left {p q} {f : β → Prog Z V α} (n : NoDraw p) (h : Rel t t' P (f (Hop.eval t p)) q) : Rel t t' P (p >>= f) q := fun F F' le => by
  rw [fixed_bind, fixed_eval t n, PMF.pure_bind]; exact h F F' le
theorem rel_both {p p'} {f : β → Prog Z V α} {f' : β' → Prog Z' V' α'} (n : NoDraw p) (n' : NoDraw p')
    (h : Rel t t' P (f (Hop.eval t p)) (f' (Hop.eval t' p'))) : Rel t t' P (p >>= f) (p' >>= f') := fun F F' le => by
  rw [fixed_bind, fixed_eval t n, PMF.pure_bind, fixed_bind, fixed_eval t' n', PMF.pure_bind]; exact h F F' le
theorem rel_ite {c c' : Prop} {d : Decidable c} {d' : Decidable c'} {p q p' q'} (e : c ↔ c') (h : c → Rel t t' P p p')
    (h' : ¬ c → Rel t t' P q q') : Rel t t' P (@ite _ c d p q) (@ite _ c' d' p' q') := by
  by_cases k : c
  · rw [if_pos k, if_pos (e.1 k)]; exact h k
  · rw [if_neg k, if_neg (mt e.2 k)]; exact h' k
theorem rel_draw (q : PMF β) {f : β → Prog Z V α} {f' : β → Prog Z' V' α'} (h : ∀ b, Rel t t' P (f b) (f' b)) :
    Rel t t' P (sample q >>= f) (sample q >>= f') := fun F F' le => by
  show avg (q.bind fun b => fixed t (f b)) F ≤ avg (q.bind fun b => fixed t' (f' b)) F'
  rw [avg_bind, avg_bind]; exact ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (h b F F' le)
end Rel
attribute [local irreducible] accept

theorem noDraw_elim {Z α β : Type} {V : Z → Type} {p : Prog Z V β} {f : α → Prog Z V β} (o : Option α) (h : NoDraw p)
    (h' : ∀ a, NoDraw (f a)) : NoDraw (o.elim p f) := by cases o; exacts [h, h' _]
theorem noDraw_if {Z β : Type} {V : Z → Type} {p q : Prog Z V β} {c : Prop} {d : Decidable c} (h : NoDraw p) (h' : NoDraw q) :
    NoDraw (@ite _ c d p q) := by split_ifs; exacts [h, h']
section Hash
variable {Z : Type} {V : Z → Type} {hash : Bytes → Prog Z V Out} (h : ∀ y, NoDraw (hash y))
include h
theorem noDraw_digest (k msg) : NoDraw (digest hash k msg) := noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial
theorem noDraw_steer (A T hidden mu w) : NoDraw (steer hash A T hidden mu w) :=
  noDraw_bind (noDraw_each fun _ => noDraw_map _ (h _)) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_map _ (h _)) fun _ => trivial
omit h in
theorem pick_spec (t : (z : Z) → V z) {A T hidden mu w} {p : Pick} (e : Hop.eval t (steer hash A T hidden mu w) = some p) :
    p.c = Hop.eval (fun y => Hop.eval t (hash y)) (challenge p.point) := by
  simp only [steer, eval_bind, eval_each, eval_map, eval_pure, Option.map_eq_some_iff] at e
  obtain ⟨j, -, e⟩ := e
  rw [← e]; simp only [challenge, eval_bind, eval_map, eval_call]
end Hash
variable (g : Group (Gs ρ W)) (a : Share (Gs ρ W)) (b : Rest.Share (Gs ρ W))
theorem nd_H (x) : NoDraw (Masked.H (ρ := ρ) (W := W) x) := noDraw_call _
theorem nd_H' (x) : NoDraw (Rest.Masked.H (ρ := ρ) (W := W) x) := noDraw_call _
theorem nd_own' (u) : NoDraw (Rest.Masked.own (ρ := ρ) (W := W) u) := noDraw_call _
theorem nd_fips (y) : NoDraw (Masked.fips (ρ := ρ) (W := W) y) := noDraw_call _
theorem nd_fips' (y) : NoDraw (Rest.Masked.fips (ρ := ρ) (W := W) y) := noDraw_call _
theorem nd_values (u salt) : NoDraw (Masked.values g a u salt) :=
  noDraw_bind (nd_H _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_bind (nd_H _) fun _ => noDraw_map _ (noDraw_call _)) fun _ =>
    noDraw_bind (noDraw_call _) fun _ => noDraw_bind (nd_H _) fun _ => trivial
theorem nd_values' (u salt) : NoDraw (Rest.Masked.values g b u salt) :=
  noDraw_bind (nd_H' _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_bind (nd_H' _) fun _ => noDraw_map _ (noDraw_call _)) fun _ =>
    noDraw_bind (noDraw_call _) fun _ => noDraw_bind (nd_H' _) fun _ => trivial
theorem nd_masks (S lab) : NoDraw (Masked.masks a S lab) :=
  noDraw_bind (noDraw_each fun _ => noDraw_if (noDraw_map _ (noDraw_call _)) trivial) fun _ => trivial
theorem nd_masks' (S lab) : NoDraw (Rest.Masked.masks b S lab) :=
  noDraw_bind (noDraw_each fun _ => noDraw_if (noDraw_map _ (noDraw_call _)) trivial) fun _ => trivial
theorem nd_share (S v X k c) : NoDraw (Masked.share a S v X k c) :=
  noDraw_bind (nd_H _) fun _ => noDraw_bind (nd_masks ..) fun _ => trivial
theorem nd_share' (S v X k c) : NoDraw (Rest.Masked.share b S v X k c) := by
  simp only [Rest.Masked.share]
  refine @noDraw_bind _ _ _ _ _ _ (nd_H' _) fun lab => @noDraw_bind _ _ _ _ _ _ (nd_own' _) fun u => ?_
  generalize accept _ _ _ _ _ _ _ = o
  cases o
  · exact noDraw_pure _
  · exact noDraw_bind (nd_H' _) fun _ => noDraw_bind (nd_masks' ..) fun _ => noDraw_pure _
theorem nd_flag (R v X k c) : NoDraw (Masked.flag (ρ := ρ) (W := W) R v X k c) :=
  noDraw_bind (nd_H _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
theorem nd_flags (R v X) (p : Fin ρ.K → Option Pick) :
    NoDraw (each ρ.K fun m => (p m).elim (pure false) fun x => Masked.flag (ρ := ρ) (W := W) R v X m x.c) :=
  noDraw_each fun _ => noDraw_elim _ (noDraw_pure _) fun _ => nd_flag _ _ _ _ _
theorem nd_shares' (S v X) (p : Fin ρ.K → Option Pick) :
    NoDraw (each ρ.K fun m => (p m).elim (pure none) fun x => Rest.Masked.share b S v X m x.c) := by
  refine noDraw_each fun m => ?_
  rcases p m with _ | x
  · exact noDraw_pure _
  · rw [Option.elim_some]; exact nd_share' b S v X m x.c

abbrev toValues (v : Masked.Values ρ) : Rest.Masked.Values ρ := ⟨v.token, v.nonce, v.sd, v.commit, v.pad⟩
abbrev toContent (c : Masked.Session ρ W) : Rest.Masked.Session ρ W := ⟨c.S, c.mu, c.ssid, c.commits, c.sum⟩
namespace Agree
variable (h : Agree τ τ')
include h
theorem handle (r) : Hop.eval τ' (Rest.Masked.H (.handle r)) = Hop.eval τ (Masked.H (.handle r)) := (h.h (.handle r)).symm
theorem tau (gid i u s) : Hop.eval τ' (Rest.Masked.H (.token gid i u s)) = Hop.eval τ (Masked.H (.token gid i u s)) := (h.h (.token gid i u s)).symm
theorem nonce (x k) : Hop.eval τ' (Rest.Masked.H (.nonce x k)) = Hop.eval τ (Masked.H (.nonce x k)) := (h.h (.nonce x k)).symm
theorem coin (x X k) : Hop.eval τ' (Rest.Masked.H (.coin x X k)) = Hop.eval τ (Masked.H (.coin x X k)) := (h.h (.coin x X k)).symm
theorem mask (X k) : Hop.eval τ' (Rest.Masked.H (.mask X k)) = Hop.eval τ (Masked.H (.mask X k)) := (h.h (.mask X k)).symm
theorem cm (gid i sd) : Hop.eval τ' (Rest.Masked.H (.commit gid i sd)) = Hop.eval τ (Masked.H (.commit gid i sd)) := (h.h (.commit gid i sd)).symm
theorem ct (gid mu S cms s) : Hop.eval τ' (Rest.Masked.H (.session gid mu S cms s)) = Hop.eval τ (Masked.H (.session gid mu S cms s)) :=
  (h.h (.session gid mu S cms s)).symm
theorem x (c cts) : Hop.eval τ' (Rest.Masked.H (.challenges c cts)) = Hop.eval τ (Masked.H (.challenges c cts)) := (h.h (.challenges c cts)).symm
theorem fips (y) : Hop.eval τ' (Rest.Masked.fips y) = Hop.eval τ (Masked.fips y) := (h.f y).symm
theorem nonces (l) : Hop.eval τ' (Rest.Masked.own (.nonce l)) = Hop.eval τ (Masked.own (.nonce l)) := (h.own _ (by simp)).symm
theorem sd (l) : Hop.eval τ' (Rest.Masked.own (.sd l)) = Hop.eval τ (Masked.own (.sd l)) := (h.own _ (by simp)).symm
theorem coins (l) : Hop.eval τ' (Rest.Masked.own (.coins l)) = Hop.eval τ (Masked.own (.coins l)) := (h.own _ (by simp)).symm
theorem pairs (j m l) : τ' (.pair j (.mask m l)) = τ (.pair j (.mask m l)) := (h.pair _ _ (by simp)).symm
theorem offer : Rel τ τ' (· = ·) Masked.offer Rest.Masked.offer :=
  rel_draw _ fun r F F' le => by
    rw [fixed_eval τ (nd_H _), fixed_eval τ' (nd_H' _), avg_pure, avg_pure]; exact le _ _ (h.handle r).symm
variable (E : Rest.Slot (Gs ρ W) → Pair)
theorem values (u salt) : Hop.eval τ' (Rest.Masked.values g ⟨a.i, a.ks, E⟩ u salt) = toValues (Hop.eval τ (Masked.values g a u salt)) := by
  have e (x k) : Hop.eval τ' (Rest.Masked.own (.nonce (Hop.eval τ' (Rest.Masked.H (.nonce x k))))) =
    Hop.eval τ (Masked.own (.nonce (Hop.eval τ (Masked.H (.nonce x k))))) := by rw [h.nonce, h.nonces]
  simp only [Masked.values, Rest.Masked.values, eval_bind, eval_each, eval_map, eval_pure]
  rw [h.tau, h.sd, h.cm]; simp only [e]
theorem digest (k msg) : Hop.eval τ' (Common.digest Rest.Masked.fips k msg) = Hop.eval τ (Common.digest Masked.fips k msg) := by
  simp only [Common.digest, eval_bind, eval_pure, h.fips]
theorem picks (c pad) : Hop.eval τ' (Rest.Masked.picks g Rest.Masked.fips (toContent c) pad) = Hop.eval τ (Masked.picks g Masked.fips c pad) := by
  simp only [Masked.picks, Rest.Masked.picks, steer, eval_bind, eval_each, eval_map, eval_pure, h.fips]
theorem masks (S lab) : Hop.eval τ' (Rest.Masked.masks ⟨a.i, a.ks, E⟩ S lab) = Hop.eval τ (Masked.masks a S lab) := by
  simp only [Masked.masks, Rest.Masked.masks, eval_bind, eval_each, eval_pure]
  refine sum_congr rfl fun j _ => ?_
  by_cases k : j ∈ S.1.erase a.i
  · simp only [if_pos k, eval_map, eval_call, h.pairs]
  · simp only [if_neg k, eval_pure]
end Agree

theorem rest_add (c : Challenge) (d : Fq) (x M : Vec 5 Fq) (N kap : Pair) :
    x + scale c (d • modq (N - kap).1) + M + scale c (d • modq kap.1) = x + scale c (d • modq N.1) + M := by
  funext i
  simp only [Pi.add_apply, scale, ringMul, Pi.smul_apply, modq, Prod.fst_sub, Pi.sub_apply, Int.cast_sub, smul_eq_mul, mul_sub,
    sum_sub_distrib]
  ring
theorem lookup_given {K : ℕ} {o : Fin K → Option (ℕ × Bytes)} (ho : ∀ m, ∀ y ∈ o m, y.1 = m) {m : Fin K} {x : Bytes}
    (e : o m = some (m.val, x)) {l : List (Fin K)} (hm : m ∈ l) : (l.filterMap o).lookup (m : ℕ) = some x := by
  induction l with
  | nil => cases hm
  | cons j l ih =>
    by_cases k : m = j
    · subst k; simp [e]
    · have hl := (List.mem_cons.1 hm).resolve_left k
      cases hj : o j with
      | none => simpa [hj] using ih hl
      | some y =>
        obtain ⟨n, z⟩ := y; obtain rfl : n = j := ho j _ hj
        have : ((m : ℕ) == j) = false := by simpa [Fin.ext_iff] using k
        simpa [hj, List.lookup_cons, this] using ih hl
end Rime.Estimates.Shown
