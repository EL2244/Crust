import MoulinMajority.WithoutKeyFile.Proof.Combined.WatchSteps
open Common.Hop MoulinMajority.WithoutKeyFile.Approvals
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.WithoutKeyFile.Approvals
open Common (Layer Game Nothing)
open Common.Hop (Seen logger raise)
open Shared.Gauss.Tool
open MoulinMajority.OnBytes.Node
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β : Type} (k : Kit G)

def Hit : (x : Call G) → Approvals.Reply x → Prop
  | .inr x, y => Rare x y ∧ ∀ s z, x = .fn (.g s z) → s ≠ label "tie"
  | .inl _, _ => False
theorem raise_through {I Q Q' Z₀ α' : Type} {R : Q → Type} {V₀ : Z₀ → Type} (Γ : Game I R α') (p : Prog Q R Q') (t : Γ.σ) :
    raise ((p.via fun y => (.ask (.inl y) .ret : Prog (Q ⊕ Z₀) (Two R V₀) (R y))).serve (Γ.inner V₀) t) =
      p.serve (fun y t => raise (right (Γ.host y t))) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q g ih => exact congrArg _ (funext fun b => ih b t)
  | ask y g ih => exact (raise_bind _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem log_grows {Z : Type} {V : Z → Type} {P : (z : Z) × V z → Prop} (p : Prog Z V β) (l : Seen V) (h : ∃ a ∈ l, P a) :
    Leaves (fun r => ∃ a ∈ r.2, P a) (p.serve (logger fun _ => true) l) := by
  induction p generalizing l with
  | ret a => exact h
  | draw q g ih => exact fun b => ih b l h
  | ask z g ih => exact fun y => ih y _ (let ⟨a, m, e⟩ := h; ⟨a, List.mem_cons_of_mem _ m, e⟩)
theorem leaves_imp {Z : Type} {V : Z → Type} {P P' : β → Prop} {p : Prog Z V β} (h : Leaves P p) (u : ∀ a, P a → P' a) :
    Leaves P' p := by
  induction p with
  | ret a => exact u a h
  | draw q g ih => exact fun b => ih b (h b)
  | ask z g ih => exact fun y => ih y (h y)
theorem leaves_served {Z σ : Type} {V : Z → Type} {P : α × σ → Prop} {f : β → α} {p : Prog Z V β} {s : σ}
    {h : (z : Z) → σ → Prog Z V (V z × σ)} (u : Leaves (fun r => P (f r.1, r.2)) (p.serve h s)) : Leaves P ((f <$> p).serve h s) := by
  rw [Law.map_eq, Law.serve_bind]
  exact Rule.leaves_bind u fun _ e => e
theorem comp_passes {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (L : Layer I R α I' R' α')
    (L' : Layer I' R' α' I'' R'' α'') {x : Q} {s : L.σ} {y : Q'} {f : R' y → R x} (e : L.host x s = .ask (.inl y) fun r => .ret (f r, s))
    (t : L'.σ) : (L.comp L').host x (s, t) = (fun r => (f r.1, s, r.2)) <$> right (L'.host y t) := by
  show _ <$> (L.host x s).serve _ t = _
  rw [e]
  exact Law.bind_assoc ..
theorem flagged_ora (x : ByteMove G) (h : x.isOra) (t : (flagged k).σ) :
    (flagged k).host (.inr x) t = (fun r => (r.1, t.1, r.2)) <$> right ((bare k _).host x t.2) := by
  refine comp_passes (approvalLayer k fun o : End G => tested o.1) (bare k _) (x := .inr x) (s := t.1) (y := x) (f := id) ?_ t.2
  cases x
  case ora | fn => rfl
  all_goals cases h
theorem flagged_h (z : Ora) (t : (flagged k).σ) :
    (flagged k).host (.inr (.ora z)) t = .ask (.inr (.inr (oraPt k _ z))) fun y => .ret (y, t) := by
  rw [flagged_ora k _ rfl, host_ora]; rfl
theorem flagged_prf (a b c : Bytes) (t : (flagged k).σ) :
    (flagged k).host (.inr (.fn (.prf a b c))) t = .ask (.inr (.inr (funPt k _ (.prf a b c)))) fun y => .ret (y, t) := by
  rw [flagged_ora k _ rfl, host_fun k _ _ (by simp)]; rfl
theorem flagged_g {a y : Bytes} (e : ¬ Tie a y) (t : (flagged k).σ) :
    (flagged k).host (.inr (.fn (.g a y))) t = .ask (.inr (.inr (funPt k _ (.g a y)))) fun y => .ret (y, t) := by
  rw [flagged_ora k _ rfl, host_g, gProg]; simp only [dif_neg e]; rfl
def oddAt : (z : Empty ⊕ (flagged k).Z) → Set (Two Nothing (flagged k).V z)
  | .inr (.inr z) => {y | Odd k 0 z y}
  | _ => ∅
theorem odd_ora (z : Ora) (y : z.Ans) (h : Rare (G := G) (.ora z) y) : y ∈ oddAt k (.inr (.inr (oraPt k _ z))) := h
theorem odd_fun (f : Fun) (y : f.Ans) (h : Rare (G := G) (.fn f) y) : y ∈ oddAt k (.inr (.inr (funPt k _ f))) := h
structure Logged (x : Call G) (t : (flagged k).σ) (l : Seen (Two Nothing (flagged k).V)) : Prop where
  out : Leaves (fun r => (∃ a ∈ l, a.2 ∈ oddAt k a.1) ∨ Hit x r.1.1 → ∃ a ∈ r.2, a.2 ∈ oddAt k a.1)
    ((raise (right (V₀ := Nothing) ((flagged k).host x t))).serve (logger fun _ => true) l)
theorem logged_at {x : Call G} {t : (flagged k).σ} (z : (flagged k).Z) (f : (flagged k).V z → Approvals.Reply x)
    (e : (flagged k).host x t = .ask (.inr z) fun y => .ret (f y, t)) (h : ∀ y, Hit x (f y) → y ∈ oddAt k (.inr z))
    (l : Seen (Two Nothing (flagged k).V)) : Logged k x t l := by
  constructor
  rw [e]
  exact fun y c => c.elim (fun ⟨a, m, w⟩ => ⟨a, List.mem_cons_of_mem _ m, w⟩) fun c => ⟨_, List.mem_cons_self, h y c⟩
theorem logged_miss {x : Call G} (e : ∀ y, ¬ Hit x y) (t : (flagged k).σ) (l : Seen (Two Nothing (flagged k).V)) :
    Logged k x t l := by
  constructor
  by_cases h : ∃ a ∈ l, a.2 ∈ oddAt k a.1
  · exact leaves_imp (log_grows _ l h) fun r e _ => e
  · exact leaves_imp (Rule.leaves_true _) fun r _ c => (c.elim h (e _)).elim
theorem logged_ora (z : Ora) (t : (flagged k).σ) (l : Seen (Two Nothing (flagged k).V)) : Logged k (.inr (.ora z)) t l := by
  refine logged_at k (.inr (oraPt k (fun _ _ => pure false) z)) (fun y : z.Ans => y) (flagged_h k z t) ?_ l
  exact fun y c => odd_ora k z y c.1
theorem logged_prf (a b y : Bytes) (t : (flagged k).σ) (l : Seen (Two Nothing (flagged k).V)) :
    Logged k (.inr (.fn (.prf a b y))) t l := by
  refine logged_at k (.inr (funPt k (fun _ _ => pure false) (.prf a b y))) (fun u : Stream => u) (flagged_prf k a b y t) ?_ l
  exact fun u c => odd_fun k (.prf a b y) u c.1
theorem logged_g {a y : Bytes} (e : a ≠ label "tie") (t : (flagged k).σ) (l : Seen (Two Nothing (flagged k).V)) :
    Logged k (.inr (.fn (.g a y))) t l := by
  refine logged_at k (.inr (funPt k (fun _ _ => pure false) (.g a y))) (fun u : Stream => u) (flagged_g k (fun c => e c.1) t) ?_ l
  exact fun u c => odd_fun k (.g a y) u c.1
theorem logged (x : Call G) (t : (flagged k).σ) (l : Seen (Two Nothing (flagged k).V)) : Logged k x t l := by
  rcases x with w | x
  · exact logged_miss k (x := .inl w) (fun _ c => c) t l
  cases x with
  | ora z => exact logged_ora k z t l
  | fn f =>
    cases f with
    | hash y => exact logged_miss k (x := .inr (.fn (.hash y))) (fun _ c => c.1) t l
    | prf a b y => exact logged_prf k a b y t l
    | g a y =>
      by_cases e : a = label "tie"
      · exact logged_miss k (x := .inr (.fn (.g a y))) (fun _ c => c.2 a y rfl e) t l
      · exact logged_g k e t l
  | _ =>
    refine logged_miss k ?_ t l
    exact fun _ c => c.1
theorem logged_hit (x : Call G) (t : (flagged k).σ) (l : Seen (Two Nothing (flagged k).V)) :
    Leaves (fun r => (∃ a ∈ l, a.2 ∈ oddAt k a.1) ∨ Hit x r.1.1 → ∃ a ∈ r.2, a.2 ∈ oddAt k a.1)
      ((raise (right (V₀ := Nothing) ((flagged k).host x t))).serve (logger fun _ => true) l) :=
  (logged k x t l).out
end MoulinMajority.WithoutKeyFile.OnBytes
