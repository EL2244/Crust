import Common.Hops.Proof.LawVia
import Rime.Proof.OpenSessions.Base
import Rime.Proof.OpenSessions.RenewDefs
import Rime.Proof.OpenSessions.RenewLaw
open Common.Hop
noncomputable section
namespace Rime.Sess.Renew
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {Z α β γ : Type} {V : Z → Type} (g : (z : Z) → V z)

def ev (p : M ℓ W V α) (K : Kept ℓ W) (Ψ : α × Kept ℓ W → ℝ≥0∞) : ℝ≥0∞ := mean (fixed g (p K)) Ψ
variable (K : Kept ℓ W) (Ψ : α × Kept ℓ W → ℝ≥0∞)
theorem ev_bind (p : M ℓ W V β) (f : β → M ℓ W V α) : ev g (p >>= f) K Ψ = ev g p K fun r => ev g (f r.1) r.2 Ψ := by
  simp only [ev, run_bind, fixed_bind, mean_bind]
theorem ev_pure (a : α) : ev g (pure a : M ℓ W V α) K Ψ = Ψ (a, K) := mean_pure ..
theorem ev_up (p : Prog Z V α) : ev g (up p : M ℓ W V α) K Ψ = mean (fixed g p) fun a => Ψ (a, K) := by
  simp only [ev, run_up, fixed_map, mean_map]
theorem fixed_sample (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
theorem ev_number (n : ℕ) (Ψ : ℕ × Kept ℓ W → ℝ≥0∞) : ev g (number n : M ℓ W V ℕ) K Ψ = Ψ (K.next, { K with next := K.next + n }) := mean_pure ..
theorem ev_ite (c : Prop) [Decidable c] (p p' : M ℓ W V α) : ev g (if c then p else p') K Ψ = if c then ev g p K Ψ else ev g p' K Ψ := by
  split <;> rfl
theorem fixed_each {n : ℕ} (f : Fin n → Prog Z V α) : fixed g (each n f) = each n fun i => fixed g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, fixed_bind, ih]; rfl
variable {g K Ψ}
theorem ev_mono {p : M ℓ W V α} {Ψ' : α × Kept ℓ W → ℝ≥0∞} (h : ∀ r, Ψ r ≤ Ψ' r) : ev g p K Ψ ≤ ev g p K Ψ' := mean_mono _ fun r _ => h r
theorem mix_ev {μ : PMF β} {p : M ℓ W V α} {F : β → α × Kept ℓ W → ℝ≥0∞} (h : ∀ r, mean μ (F · r) ≤ Ψ r) :
    mean μ (fun z => ev g p K (F z)) ≤ ev g p K Ψ := (mean_comm ..).trans_le (ev_mono h)
theorem mix_mean {μ : PMF β} {p : PMF α} {F : β → α → ℝ≥0∞} {F' : α → ℝ≥0∞} (h : ∀ r, mean μ (F · r) ≤ F' r) :
    mean μ (fun z => mean p (F z)) ≤ mean p F' := (mean_comm ..).trans_le (mean_mono _ fun r _ => h r)
theorem mix_ite {μ : PMF β} {c : Prop} {d : Decidable c} {F F' : β → ℝ≥0∞} {x x' : ℝ≥0∞} (h : mean μ F ≤ x) (h' : mean μ F' ≤ x') :
    mean μ (fun z => if c then F z else F' z) ≤ if c then x else x' := by split <;> assumption
theorem pmf_ext {p p' : PMF α} (h : ∀ G, mean p G = mean p' G) : p = p' := by
  have e (p : PMF α) (a : α) : mean p (fun x => if x = a then 1 else 0) = p a :=
    (tsum_eq_single a fun x hx => by simp [hx]).trans (by simp)
  ext a; rw [← e, ← e, h]

abbrev Cell := (Dig × Key × Dig) × Dig × B 8
def cellOf (d : Digests ℓ) (z : Rest ℓ) : Index ℓ → Cell := fun j => (((d j).1, (z j).1), (d j).2, (z j).2)
theorem mean_cells (G : (Index ℓ → Cell) → ℝ≥0∞) :
    mean (unif (Index ℓ → Cell)) G = mean (unif (Digests ℓ)) fun d => mean (unif (Rest ℓ)) fun z => G (cellOf d z) := by
  let e : Digests ℓ × Rest ℓ ≃ (Index ℓ → Cell) :=
    ⟨fun x => cellOf x.1 x.2, fun c => (digests c, fun j => ((c j).1.2, (c j).2.2)), fun _ => rfl, fun _ => rfl⟩
  rw [← mean_unif_congr e, mean_unif_prod]; rfl
variable (b : (x : Pt ℓ W) → Prog Z V x.Ans) (f : Bytes → Prog Z V Out) (grp : Group (setting ℓ W)) (a : Share (setting ℓ W))
theorem ev_offer (Ψ : Off ℓ × Kept ℓ W → ℝ≥0∞) : ev g (offer (written b f) grp a) K Ψ = mean (unif (Index ℓ → Cell)) fun c =>
    ev g (look (written b f) (.handle (digests c))) { K with next := K.next + 2 * (ℓ.K + 4) } fun r => Ψ (⟨K.next, c, r.1⟩, r.2) := by
  have e : (fun _ : Index ℓ => (up (sample (unif (Dig × Key × Dig))) >>= fun x => up (sample (unif (Dig × B 8))) >>= fun y =>
      pure (x, y) : M ℓ W V Cell)) = fun _ => up (sample (unif _) >>= fun x => (x, ·) <$> sample (unif _)) := by
    funext _ K; simp only [run_bind, run_up, run_pure, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind]
  have u : fixed g (sample (unif (Dig × Key × Dig)) >>= fun x => (x, ·) <$> sample (unif (Dig × B 8))) = unif Cell :=
    pmf_ext fun G => by simp only [fixed_bind, fixed_map, fixed_sample, mean_bind, mean_map, mean_unif_prod (α := Dig × Key × Dig)]
  show ev g (up (sample (unif _)) >>= fun _ => number _ >>= fun no => each (M := M ℓ W V) _ (fun _ : Index ℓ =>
    up (sample (unif (Dig × Key × Dig))) >>= fun x => up (sample (unif (Dig × B 8))) >>= fun y => pure (x, y)) >>= fun c =>
      look (written b f) (.handle (digests c)) >>= fun u => pure ⟨no, c, u⟩) K Ψ = _
  rw [e, each_up, ev_bind, ev_up, fixed_sample]
  simp only [mean_const, ev_bind, ev_number, ev_up, ev_pure, fixed_each, u, each_unif]
theorem offer_again (Ψ : Off ℓ × Kept ℓ W → ℝ≥0∞) : ev g (offer (written b f) grp a) K Ψ =
    ev g (offer (written b f) grp a) K fun r => mean (unif (Rest ℓ)) fun z => Ψ (fill r.1 z, r.2) := by
  rw [ev_offer, ev_offer, mean_cells, mean_cells]
  refine congrArg _ (funext fun d => ?_)
  show mean _ (fun z => ev g (look _ (.handle d)) _ fun r => Ψ (⟨K.next, cellOf d z, r.1⟩, r.2)) =
    mean _ fun _ => ev g (look _ (.handle d)) _ fun r => mean _ fun z => Ψ (⟨K.next, cellOf d z, r.1⟩, r.2)
  rw [mean_const]; exact mean_comm ..
variable {C' : PieceSet (setting ℓ W)} {x : Req ℓ W} {Φ Φ' : Gave x → Link ℓ W → ℝ≥0∞}
abbrev Order (C' : PieceSet (setting ℓ W)) (A : Mat) (i : Parties ℓ) (Φ Φ' : Gave x → Link ℓ W → ℝ≥0∞) : Prop :=
  ∀ y t t', Like C' i t t' → mean (linkLaw C' A i true t) (Φ y) ≤ mean (linkLaw C' A i false t') (Φ' y)
variable {grp a}
theorem offer_le (H : Order C' grp.A a.i Φ Φ') {t t' o o'} (h : Like C' a.i ⟨o, t⟩ ⟨o', t'⟩) (y : Dig → Kept ℓ W → Gave x) :
    mean (tokLaw C' grp.A a.i t) (fun t => ev g (offer (written b f) grp a) K fun r => Φ (y r.1.u r.2) ⟨some r.1, t⟩) ≤
      ev g (offer (written b f) grp a) K fun r => Φ' (y r.1.u r.2) ⟨some r.1, t'⟩ := by
  refine (mean_comm ..).trans_le ?_
  show ev g _ _ _ ≤ _
  rw [offer_again, offer_again b f grp a fun r => Φ' _ _]
  refine ev_mono fun r => ?_
  have := H (y r.1.u r.2) ⟨some r.1, t⟩ ⟨some r.1, t'⟩ ⟨rfl, h.2⟩
  simp only [mean_linkLaw, offerLaw, mean_map, if_true, Bool.false_eq_true, if_false, mean_pure] at this
  exact this
theorem offerLaw_some {o : Option (Off ℓ)} (h : o ≠ none) : ∀ o' ∈ (offerLaw o).support, o' ≠ none := by
  rcases o with _ | o
  · exact (h rfl).elim
  · intro o' ho; obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho; exact Option.some_ne_none _
theorem idle {A i s s'} {F F' : Link ℓ W → ℝ≥0∞} (H : Order C' A i Φ Φ') (h : Like C' i s s') (y : Gave x)
    (e : ∀ o ∈ (offerLaw s.offer).support, ∀ t ∈ (tokLaw C' A i s.other).support, F ⟨o, t⟩ = Φ y ⟨o, t⟩)
    (e' : ∀ o ∈ (offerLaw s'.offer).support, F' ⟨o, s'.other⟩ = Φ' y ⟨o, s'.other⟩) :
    mean (linkLaw C' A i true s) F ≤ mean (linkLaw C' A i false s') F' := by
  have := H y s s' h
  simp only [mean_linkLaw, if_true, Bool.false_eq_true, if_false, mean_pure] at this ⊢
  rw [mean_congr _ e', mean_congr _ fun o ho => mean_congr _ (e o ho)]; exact this
theorem keeps_offer : Keeps C' (.offer : Req ℓ W) := by
  intro Z V g b f grp a room K ⟨o, t⟩ ⟨o', t'⟩ Φ Φ' h H
  obtain rfl : o = o' := h.1
  by_cases c : o = none ∧ room.offer
  · obtain ⟨rfl, c⟩ := c
    have e (m : Sim ℓ W V) Φ t : after C' g m grp a room .offer K Φ ⟨none, t⟩ =
        ev g (offer m grp a) K fun r => Φ (some r.1.u, [.offer], false, r.2) ⟨some r.1, t⟩ := by
      show ev g (if _ then _ else _) _ _ = _
      rw [if_pos ⟨rfl, c⟩, ev_bind]; simp only [ev_pure]
    simp only [mean_linkLaw, offerLaw, mean_pure, if_true, Bool.false_eq_true, if_false, e]
    exact offer_le b f H h fun u K => (some u, [.offer], false, K)
  · have e (m : Sim ℓ W V) Φ o' (ho : o' ∈ (offerLaw o).support) t : after C' g m grp a room .offer K Φ ⟨o', t⟩ =
        Φ (none, [], false, K) ⟨o', t⟩ := by
      show ev g (if _ then _ else _) _ _ = _
      rw [if_neg fun n => c ⟨by_contra fun e => offerLaw_some e o' ho n.1, n.2⟩, ev_pure]
    exact idle H h _ (fun o ho t _ => e _ _ o ho t) fun o ho => e _ _ o ho _
end Rime.Sess.Renew
