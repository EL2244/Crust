import Ml87.Glaze.Gyre.Links.Proof.ServiceBase
import Ml87.Glaze.Centred.Statement.Keys
-- A copy of `Glaze.Centred.Proof.Service.Sign` at the constants of ML-DSA-87.
/-! # The service: the step to logged signatures -/
noncomputable section
namespace Glaze.Game.Generated.Serves
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Gyre.Links (dist_pure dist_bind dist_map dist_sample closed_self via_closed closed_serve dist_each dist_serve pr_closed mean_le_until)
open Gyre.Links renaming dist → dist₀
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} (C : Finset (Party Γ.ρ))

/-- The signed texts. -/
abbrev Book (Γ : Setting) := List (Party Γ.ρ × Bytes)
/-- The service on its own secret keys. -/
def own (logs S : Prop) (z : Stock Γ π R₀) : (x : Service Γ π R₀) → Book Γ → Prog Empty Nil (x.Reply × Book Γ) :=
  serving C logs S z (fun i m => π.sig.sign (z.id i).2 m) fun l c => pure (π.opens (z.kem l).2 c)
/-- The service as a host. -/
def hostOf (logs S : Prop) (z : Stock Γ π R₀) (x : Service Γ π R₀) (b : Book Γ) : PMF (x.Reply × Book Γ) := dist₀ (own C logs S z x b)
/-- The chance of a true result on given keys. -/
def val (logs S : Prop) (B : Client Γ π R₀) (z : Stock Γ π R₀) : ℝ≥0∞ :=
  mean (lawWith (hostOf C logs S z) (B z.public) []) fun r => ind r.1
theorem served_val (ideal : Prop) (B : Client Γ π R₀) :
    served C ideal B = (mean (dist₀ (stock Γ π R₀)) (val C ideal ideal B)).toReal := by
  rw [served, pr_closed, dist_bind, mean_bind]
  simp only [dist_map, mean_map, dist_serve, Stock.serve, closed_self]; rfl

theorem serving_closed {Q : Type} {R : Q → Type} {logs S : Prop} {z : Stock Γ π R₀} {signer opener sg op} {x : Service Γ π R₀} {b}
    (h1 : ∀ i m, x = .sign i m → signer i m = closed (sg i m)) (h2 : ∀ l c, x = .decaps l c → opener l c = closed (op l c)) :
    serving (Q := Q) (R := R) C logs S z signer opener x b = closed (serving C logs S z sg op x b) := by
  cases x with
  | verify => rfl
  | link => rfl
  | sign i m => simp only [serving, h1 i m rfl]; split <;> simp [closed]
  | decaps l c =>
    simp only [serving, h2 l c rfl]; split; · rfl
    cases z.listed C S l c <;> simp [closed]
theorem signed_grows (logs S : Prop) (z : Stock Γ π R₀) (x : Service Γ π R₀) (b : Book Γ) (a)
    (ha : a ∈ (dist₀ (own C logs S z x b)).support) {y} (hy : y ∈ b) : y ∈ a.2 := by
  cases x <;> simp only [own, serving] at ha
  case verify => obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha; exact hy
  case link => obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha; exact hy
  all_goals split at ha <;> first
    | (obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha; exact hy)
    | (rw [dist_map, PMF.mem_support_map_iff] at ha; obtain ⟨_, -, rfl⟩ := ha; first | exact hy | exact List.mem_cons_of_mem _ hy)

/-- The call shows a valid signature of `i` on a text that it has not signed. -/
def Forged (vk : π.sig.PK) (i : Party Γ.ρ) (b : Book Γ) : Service Γ π R₀ → Prop
  | .verify j m t => j = i ∧ π.checks vk m t ∧ (i, m) ∉ b
  | _ => False
/-- The service with the set of honest parties whose signatures were forged. -/
def watch (logs : Prop) (z : Stock Γ π R₀) (x : Service Γ π R₀) (s : Book Γ × Set (Party Γ.ρ)) : PMF (x.Reply × Book Γ × Set (Party Γ.ρ)) :=
  (hostOf C logs False z x s.1).map fun y => (y.1, y.2, s.2 ∪ {i | i ∉ C ∧ Forged (z.id i).1 i s.1 x})
theorem val_watch (logs : Prop) (B : Client Γ π R₀) (z : Stock Γ π R₀) :
    val C logs False B z = mean (lawWith (watch C logs z) (B z.public) ([], ∅)) fun r => ind r.1 := by
  have := lawWith_abs (h := watch C logs z) (h' := hostOf C logs False z) Prod.fst
    (fun x s => by simp only [watch, PMF.map_comp]; exact PMF.map_id _) (B z.public) ([], ∅)
  rw [val, ← this, mean_map]
theorem val_le_watch (B : Client Γ π R₀) (z : Stock Γ π R₀) : val C False False B z ≤ val C True False B z +
    ∑ i ∈ Cᶜ, mean (lawWith (watch C True z) (B z.public) ([], ∅)) fun r => ind (i ∈ r.2.2) := by
  rw [val_watch, val_watch]
  refine (mean_lawWith_until_bad (h := watch C False z) (h' := watch C True z) (Bad := fun s => ∃ i ∈ Cᶜ, i ∈ s.2)
    (fun x s hs r hr => ?_) (fun x s hs r hr => ?_) _ _ fun _ => ind_le_one _).trans
    (add_le_add le_rfl (mean_ind_exists_le _ _ _))
  · cases x with
    | verify i m t =>
      by_cases f : i ∉ C ∧ Forged (R₀ := R₀) (z.id i).1 i s.1 (.verify i m t)
      · have bad : ∀ (l : PMF ((Service.verify i m t : Service Γ π R₀).Reply × Book Γ)),
            (l.map fun y => (y.1, y.2, s.2 ∪ {j | j ∉ C ∧ Forged (R₀ := R₀) (z.id j).1 j s.1 (.verify i m t)})) r = 0 := fun l => by
          rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
          rintro ⟨y, -, rfl⟩
          exact hr ⟨i, mem_compl.2 f.1, Or.inr f⟩
        simp only [watch, bad]
      · have : hostOf C False False z (.verify i m t) s.1 = hostOf C True False z (.verify i m t) s.1 := by
          simp only [hostOf, own, serving]
          congr 3; refine propext ⟨fun a => ⟨a.1, a.2.1, fun _ => ?_⟩, fun a => ⟨a.1, a.2.1, False.elim⟩⟩
          by_contra u; exact f ⟨a.1, rfl, a.2.1, u⟩
        simp only [watch, this]
    | _ => rfl
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨i, a, b⟩ := hs; exact ⟨i, a, Or.inl b⟩

section Forger
variable (i : Party Γ.ρ) (k : π.sig.PK × π.sig.SK) (z₀ : Stock Γ π R₀)
/-- The keys with the identity key of `i` replaced. -/
def setId (z : Stock Γ π R₀) (i : Party Γ.ρ) (k : π.sig.PK × π.sig.SK) : Stock Γ π R₀ := { z with id := update z.id i k }
theorem stock_setId (φ : Stock Γ π R₀ → ℝ≥0∞) :
    mean (dist₀ (stock Γ π R₀)) φ = mean (dist₀ π.sig.keygen) fun k => mean (dist₀ (stock Γ π R₀)) fun z => φ (setId z i k) := by
  simp only [stock, dist_bind, mean_bind, dist_each, dist_pure, mean_pure, dist_sample]
  rw [mean_each_update _ i]; rfl
abbrev Found (π : Primitives) := Option (Bytes × π.sig.Sig)
/-- The forger's host. -/
def planted (vk : π.sig.PK) (x : Service Γ π R₀) (s : Book Γ × Found π) :
    Prog (Empty ⊕ Bytes) (Two Nil fun _ => Option π.sig.Sig) (x.Reply × Book Γ × Found π) :=
  let z := setId z₀ i (vk, (z₀.id i).2)
  (fun y => (y.1, y.2, s.2 <|> match x with
    | .verify j m t => if j = i ∧ π.checks vk m t ∧ (i, m) ∉ s.1 then some (m, t) else none
    | _ => none)) <$> serving C True False z
    (fun j m => if j ≠ i then closed (π.sig.sign (z.id j).2 m) else if s.2.isSome then pure none else
      call (R := Two Nil fun _ => Option π.sig.Sig) (Sum.inr m)) (fun l c => pure (π.opens (z.kem l).2 c)) x s.1
theorem forger_eq [Inhabited π.sig.Sig] (B : Client Γ π R₀) (vk : π.sig.PK) : signForger C B i vk = (do
    let z₀ ← closed (stock Γ π R₀)
    let r ← (B (setId z₀ i (vk, (z₀.id i).2)).public).serve (planted C i z₀ vk) ([], none)
    pure (r.2.2.getD ([], default))) := rfl
abbrev SignLog (π : Primitives) := List (Bytes × Option π.sig.Sig)
/-- The forger's host above the signing oracle. -/
def above (x : Service Γ π R₀) (u : (Book Γ × Found π) × SignLog π) : PMF (x.Reply × (Book Γ × Found π) × SignLog π) :=
  dist₀ ((fun r => (r.1.1, r.1.2, r.2)) <$> (planted C i z₀ k.1 x u.1).serve (π.sig.oracle k.2) u.2)
def Won (u : (Book Γ × Found π) × SignLog π) : Prop := ∃ y, u.1.2 = some y ∧ π.checks k.1 y.1 y.2 ∧ y.1 ∉ u.2.map Prod.fst
def SignAlike (s : Book Γ × Set (Party Γ.ρ)) (u : (Book Γ × Found π) × SignLog π) : Prop :=
  s.1 = u.1.1 ∧ i ∉ s.2 ∧ u.1.2 = none ∧ ∀ m ∈ u.2.map Prod.fst, (i, m) ∈ s.1

theorem above_stays (x : Service Γ π R₀) (u) (w : Won k u) : ∀ r ∈ (above C i k z₀ x u).support, Won k r.2 := by
  obtain ⟨⟨b, o⟩, log⟩ := u; obtain ⟨y, rfl, w⟩ := w
  intro r hr
  simp only [above, planted] at hr
  rw [serving_closed C (sg := fun j m => if j ≠ i then π.sig.sign ((setId z₀ i (k.1, (z₀.id i).2)).id j).2 m else pure none)
    (op := fun l c => pure (π.opens ((setId z₀ i (k.1, (z₀.id i).2)).kem l).2 c))
    (opener := fun l c => pure (π.opens ((setId z₀ i (k.1, (z₀.id i).2)).kem l).2 c))
    (fun j m _ => by by_cases j ≠ i <;> simp [*, closed]) fun _ _ _ => rfl] at hr
  simp only [serve_map, closed_serve, Functor.map_map, dist_map, PMF.mem_support_map_iff] at hr
  obtain ⟨a, -, rfl⟩ := hr; exact ⟨y, rfl, w⟩
theorem above_step (hi : i ∉ C) (x : Service Γ π R₀) (s u) (e : SignAlike i s u) :
    Coupled (fun r r' => Won k r'.2 ∨ (r.1 = r'.1 ∧ SignAlike i r.2 r'.2)) 1 0 (watch C True (setId z₀ i k) x s) (above C i k z₀ x u) := by
  obtain ⟨b, W⟩ := s; obtain ⟨⟨b', o⟩, log⟩ := u; obtain ⟨rfl, hW, rfl, hl⟩ := e
  by_cases sx : ∃ m, x = .sign i m
  · obtain ⟨m, rfl⟩ := sx
    simp only [watch, hostOf, own, above, planted, serving, if_neg hi, ne_eq, not_true, if_false, Option.isSome_none,
      Bool.false_eq_true, serve_map, serve_call, SigScheme.oracle, Functor.map_map, dist_map, closed_self, PMF.map_comp,
      setId, update_self]
    refine Coupled.map ((Coupled.refl _).mono (fun a a' e => ?_) le_rfl le_rfl)
    subst e
    refine Or.inr ⟨rfl, rfl, by simpa [Forged] using hW, rfl, fun m' hm => ?_⟩
    simp only [List.map_cons, List.mem_cons, Function.comp] at hm ⊢
    exact hm.imp (fun e => by rw [e]) (hl m')
  · have e : serving (Q := Empty) (R := Nil) C True False (setId z₀ i (k.1, (z₀.id i).2))
        (fun j m => π.sig.sign ((setId z₀ i k).id j).2 m) (fun l c => pure (π.opens ((setId z₀ i k).kem l).2 c)) x b =
        own C True False (setId z₀ i k) x b := by
      cases x with
      | verify j m t => simp only [own, serving, setId]; by_cases j = i <;> simp [*]
      | _ => rfl
    simp only [watch, hostOf, above, planted]
    rw [serving_closed C (sg := fun j m => π.sig.sign ((setId z₀ i k).id j).2 m)
      (op := fun l c => pure (π.opens ((setId z₀ i k).kem l).2 c))
      (opener := fun l c => pure (π.opens ((setId z₀ i (k.1, (z₀.id i).2)).kem l).2 c))
      (fun j m h => by
        have : j ≠ i := fun e => sx ⟨m, e ▸ h⟩
        simp [this, setId]) fun _ _ _ => rfl, e]
    simp only [serve_map, closed_serve, Functor.map_map, dist_map, closed_self]
    refine Coupled.map (Coupled.of_joint ((dist₀ (own C True False (setId z₀ i k) x b)).map fun a => (a, a))
      (by rw [PMF.map_comp]; exact PMF.map_id _) (by rw [PMF.map_comp]; exact PMF.map_id _) fun c hc => ?_)
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    by_cases f : Forged k.1 i b x
    · cases x with
      | verify j m t => exact Or.inl ⟨(m, t), by simp only [Forged] at f; simp only []; rw [if_pos f]; rfl, f.2.1, fun h => f.2.2 (hl m h)⟩
      | _ => exact f.elim
    · refine Or.inr ⟨rfl, rfl, ?_, ?_, fun m hm => signed_grows C _ _ _ x b a ha (hl m hm)⟩
      · rintro (h | h); exact hW h; exact f (by simpa [setId] using h.2)
      · cases x with
        | verify j m t => simp only [Forged] at f; simp only []; rw [if_neg f]; rfl
        | _ => rfl
theorem watch_le_euf [Inhabited π.sig.Sig] (hi : i ∉ C) (B : Client Γ π R₀) :
    (mean (dist₀ (stock Γ π R₀)) fun z => mean (lawWith (watch C True z) (B z.public) ([], ∅)) fun r => ind (i ∈ r.2.2)).toReal ≤
      π.sig.euf Env.closed (signForger C B i) := by
  rw [SigScheme.euf, pr_closed, stock_setId i]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) ?_
  simp only [dist_bind, mean_bind, forger_eq, serve_seq, closed_serve, dist_map, mean_map, closed_self, serve_serve_pair,
    serve_pure, dist_pure, mean_pure, π.verify_eq, dist_serve]
  refine mean_mono _ fun k _ => mean_mono _ fun z₀ _ => ?_
  have pub : (setId z₀ i (k.1, (z₀.id i).2)).public = (setId z₀ i k).public := by
    funext j; by_cases j = i <;> simp [Stock.public, setId, *]
  rw [pub]
  refine le_trans ?_ (le_of_eq (congrArg (fun h => mean (lawWith h _ _) _)
    (by funext x s; simp only [above, dist_map, dist_serve] : above C i k z₀ = _)))
  refine (mean_le_until (φ := fun s => i ∈ s.2) (above_stays C i k z₀) (above_step C i k z₀ hi) (fun s t e => e.2.1) _
    (s := ([], ∅)) (t := (([], none), [])) ⟨rfl, by simp, rfl, by simp⟩).trans (mean_mono _ fun r _ => ind_mono ?_)
  rintro ⟨y, e, w⟩; simpa [e] using w
end Forger

theorem signs_step [Inhabited π.sig.Sig] (B : Client Γ π R₀) : (mean (dist₀ (stock Γ π R₀)) (val C False False B)).toReal ≤
    (mean (dist₀ (stock Γ π R₀)) (val C True False B)).toReal + ∑ i ∈ Cᶜ, π.sig.euf Env.closed (signForger C B i) := by
  have fin (i : Party Γ.ρ) : (mean (dist₀ (stock Γ π R₀)) fun z =>
      mean (lawWith (watch C True z) (B z.public) ([], ∅)) fun r => ind (i ∈ r.2.2)) ≠ ⊤ :=
    mean_ne_top _ fun _ => mean_ind_le_one _ _
  refine (toReal_le_add (b := mean (dist₀ (stock Γ π R₀)) (val C True False B)) (mean_ne_top _ fun _ => mean_ind_le_one _ _)
    (ENNReal.sum_ne_top.2 fun i (_ : i ∈ Cᶜ) => fin i)
    ((mean_mono _ fun z _ => val_le_watch C B z).trans (by rw [mean_add, mean_sum]))).trans (add_le_add le_rfl ?_)
  rw [ENNReal.toReal_sum fun i _ => fin i]
  exact sum_le_sum fun i hi => watch_le_euf C i (mem_compl.1 hi) B

end Glaze.Game.Generated.Serves
