import Ml87.Glaze.Common.Tools.Calls
import Ml87.Glaze.Centred.Proof.Plants.Plan
-- A copy of `Glaze.Centred.Proof.Plants.Pays` at the constants of ML-DSA-87.
/-! # What the machine costs below -/
noncomputable section
namespace Glaze.Game.Generated.Plants
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type}

namespace Paid
variable {Q : Type} {V : Q → Type} {c : Q → ℕ} {n : ℕ}
theorem across {ι : Type} [Fintype ι] {f : ι → Prog Q V α} (a : ℕ) (hf : ∀ i, Paid c (f i) a) (le : Fintype.card ι * a ≤ n) : Paid c (across f) n :=
  (map _ (each fun _ => hf _)).mono le
theorem members {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q V α} (a : ℕ) (hf : ∀ i, Paid c (f i) a) (le : Γ.ρ.N * a ≤ n) :
    Paid c (forMembers S d f) n := mono (each fun i => by split <;> [exact hf i; trivial]) le
theorem ite {P : Prop} {_ : Decidable P} {p p' : Prog Q V α} (h : Paid c p n) (h' : Paid c p' n) : Paid c (if P then p else p') n := by split <;> assumption
theorem elim {o : Option β} {p : Prog Q V α} {f : β → Prog Q V α} (h : Paid c p n) (h' : ∀ b, Paid c (f b) n) : Paid c (o.elim p f) n := by
  cases o <;> [exact h; exact h' _]
theorem seq {p : Prog Q V α} {f : α → Prog Q V β} (a : ℕ) (h : Paid c p a) (hf : ∀ x, Paid c (f x) (n - a)) (le : a ≤ n := by omega) : Paid c (p >>= f) n :=
  (h.bind hf).mono (by omega)
theorem closed (p : Prog Empty Nil α) : Paid c (closed p : Prog Q V α) n := (via (c := fun _ => 0) (fun x => x.elim) (free p)).mono (Nat.zero_le n)
theorem quiet {Q' σ : Type} {V' : Q' → Type} (p : Prog Q' V' α) {h : (x : Q') → σ → Prog Q V (V' x × σ)} (hh : ∀ x s, Paid c (h x s) 0) (s : σ) :
    Paid c (p.serve h s) n := (serve (c := fun _ => 0) hh (free p) s).mono (Nat.zero_le n)
theorem of_calls {o : Q → Bool} {p : Prog Q V α} (hp : p.Calls o 0) (h : ∀ x, o x = false → c x = 0) : Paid c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b (hp b)
  | ask x k ih =>
    have e : o x = false := by simpa using hp.1
    exact ⟨(h x e).le.trans (Nat.zero_le _), fun r => ih r (by simpa using hp.2 r)⟩
theorem register (bad c') (x : Ask₅ Γ π) (g) : Paid c (register bad c' x g : Prog Q V _) n := by
  cases x <;> [trivial; trivial; exact map _ (sample _)]
theorem cell {ι : Type} (t : ι → Option α) (i : ι) (l : PMF α) : Paid c (cell t i (Common.sample l) : Prog Q V _) n := elim (map _ (sample _)) fun _ => trivial
end Paid

namespace Paying
variable {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ} {test : ℕ → Pair → Prop} {n j : ℕ} {z : Stock Γ π R₀} {X : Fin R → Full Γ} {m : Mach π D R}
abbrev Pd (p : Code π D R α) (n : ℕ) : Prop := Paid Sub.cost p n
theorem pub (y : Ora₅ π Γ.ρ) : Pd (pub y : Code π D R _) 1 := .call le_rfl
theorem offer (x : Offer D R) : Pd (offer x : Code π D R _) n := .call (Nat.zero_le _)
theorem stop (v : Bool) : Pd (stop v : Code π D R α) n := .map _ (.call (Nat.zero_le _))
theorem stopIf (P : Prop) (v : Bool) : Pd (stopIf P v : Code π D R _) n := .ite (stop v) trivial
theorem fetch (i cm) (y : Use Γ.ρ) : Pd (fetch C i cm y : Code π D R _) 2 :=
  .ite (.call le_rfl) (.seq 1 (.call le_rfl) fun _ => by cases y <;> exact pub _)
theorem pieces : Fintype.card (PieceSet Γ.ρ) ≤ 2 ^ Γ.ρ.N := (Fintype.card_subtype_le _).trans (by simp)
theorem numbering (sid cms) : Pd (numbering C U j X sid cms m) (3 * 2 ^ Γ.ρ.N + 2) := by
  unfold Plants.numbering; split
  · refine .next (.call le_rfl) fun T => .ite (.next (.sample _) fun _ => .seq (2 ^ Γ.ρ.N) ?_ (fun _ => .map _ (.call ?_))) trivial
    · exact .across 1 (fun G => .ite trivial (.elim trivial fun _ => .map _ (.call le_rfl))) (by simp)
    · show 2 ^ (Γ.ρ.N + 1) + 2 ≤ _; omega
  · trivial
theorem agreeing (i r out l) : Pd (agreeing C U j X i r out l m) 2 := .ite (.map _ (fetch ..)) (.ite (.map _ (fetch ..)) (.map _ (.cell ..)))
theorem naming (r k) : Pd (naming C U j X r k m) (2 * Γ.ρ.N ^ 2 + 2) := by
  unfold Plants.naming; dsimp only; split
  · refine .seq 1 (pub _) fun _ => .next (stopIf ..) fun _ => .seq 1 (pub _) fun _ => .next (stopIf ..) fun _ => .seq (Γ.ρ.N ^ 2) ?_ fun _ => .first (.call ?_) fun _ => trivial
    · exact .across 1 (fun p => .ite (.call le_rfl) trivial) (by simp [sq])
    · show Γ.ρ.N ^ 2 ≤ _; omega
  · trivial
theorem fixing (r) : Pd (fixing C U j X r m) (4 * Γ.ρ.N ^ 2 + 2) := by
  unfold Plants.fixing; refine .next (.call le_rfl) fun T => ?_
  dsimp only; split
  · refine .seq (2 * Γ.ρ.N ^ 2) ?_ fun _ => ?_
    · exact .across 2 (fun p => .ite (fetch ..) trivial) (by simp [sq, mul_comm])
    refine .ite (.next (.pure _) fun _ => ?_) (.next (offer _) fun _ => .next (stopIf ..) fun _ => .next (.pure _) fun _ => ?_) <;>
      exact .next (.sample _) fun _ => .ite ((naming ..).mono (by omega)) (.pure _)
  · trivial
theorem asking (c) (x : Ask₅ Γ π) : Pd (asking C j c x m) n := by
  cases x with
  | coins => exact .elim (.map _ (.register ..)) fun _ => .next (offer _) fun _ => .elim (.map _ (.register ..)) fun _ => trivial
  | _ => exact .map _ (.register ..)
theorem acting (i run) (x : Act π Γ) : Pd (acting test C U j z X i run x m) (cost (.act i run x)) := by
  have := @pieces Γ; have : 2 ^ (Γ.ρ.N + 2) = 4 * 2 ^ Γ.ρ.N := by ring
  have := Nat.two_pow_pos Γ.ρ.N
  cases x with
  | ora y => exact .map _ (pub y)
  | describe => exact asking (j := j) (some i) .describe
  | toss => exact .ite (.map _ (.sample _)) (.next (.sample _) fun _ => .map _ (pub _))
  | deal | greet => exact .next (stopIf ..) fun _ => .map _ (.call le_rfl)
  | take | meet => exact .map _ (.call le_rfl)
  | coin r =>
    have last (c : Dig) {m P} : Pd (Plants.stopIf P false >>= fun _ => (c, ·) <$> Plants.numbering C U j X r.sid r.cms m : Code π D R _) (2 ^ (Γ.ρ.N + 2) + 1) :=
      .next (stopIf ..) fun _ => .map _ ((numbering ..).mono (by omega))
    simp only [Plants.acting, cost]; split
    · exact .next (.sample _) fun _ => .seq 1 (.call le_rfl) fun _ => last _
    · exact (last _).mono (by omega)
  | draw r coins =>
    simp only [Plants.acting, cost]
    have last {p : Code π D R (Prop × Mach π D R)} (h : Pd p (2 ^ (Γ.ρ.N + 2))) {f : Rho × Dig → Mat → Prop} : Pd (if 1 ≤ j then Plants.pub (.toss r.sid coins) >>= fun y =>
        Plants.pub (.matrix y.1) >>= fun A => Plants.stopIf (f y A) false >>= fun _ => p else p) (2 ^ (Γ.ρ.N + 2) + 2) :=
      .ite (.seq 1 (pub _) fun _ => .seq 1 (pub _) fun _ => .next (stopIf ..) fun _ => h) (h.mono (by omega))
    refine last (.ite (.seq (2 ^ Γ.ρ.N * 2) ?_ fun _ => .first ?_ fun _ => .pure _) (.elim (.pure _) fun _ => .ite (.pure _) (.map _ (offer _))))
    · exact .across 2 (fun _ => .ite trivial (fetch ..)) (by omega)
    · exact .across 2 (fun _ => .ite trivial (.map _ (fetch ..))) (by simp; omega)
  | commit r =>
    simp only [Plants.acting, cost]
    have mask : Pd (forMembers (univ.erase i) 0 fun l => if Γ.ρ.α₀ = none then pure 0 else Plants.fetch C i r.cm (.mask r.salt {i, l}) : Code π D R _) (Γ.ρ.N * 2) :=
      .members 2 (fun _ => .ite trivial (fetch ..)) le_rfl
    have last {f : Dig → Dig × Mach π D R} {op} : Pd (f <$> if j ≤ 1 then Plants.pub (.commit r.sid i op) else sample (Common.unif Dig) : Code π D R _)
        (2 * Γ.ρ.N + 4 - Γ.ρ.N * 2) := .map _ (.ite ((pub _).mono (by omega)) (.sample _))
    refine .ite (.map _ (.sample _)) (.ite (.next (.sample _) fun _ => ?_) (.next (.pure _) fun _ => ?_)) <;>
      exact .seq _ mask fun _ => .ite (.next (.sample _) fun _ => last) (.next (.pure _) fun _ => last)
  | agree => exact agreeing ..
  | check r => exact .map _ (.serve (c := fun _ => 2) (fun _ _ => agreeing ..) (.members 2 (fun _ => .call le_rfl) (by simp [cost, mul_comm])) m)
  | «open» r =>
    simp only [Plants.acting, cost]
    have last {a : Opened₅ × Mach π D R} {f : B32 → Opened₅} {m : Mach π D R} : Pd (if j ≤ 1 then pure a else sample (Common.unif B32) >>= fun s =>
        (fun _ => (f s, m)) <$> write (.commit r.sid i (f s)) r.com : Code π D R _) 1 := .ite trivial (.next (.sample _) fun _ => .map _ (.call le_rfl))
    exact .ite (((fixing r).bind fun _ => last).mono (by omega)) (last.mono (by omega))
  | store r lst kid u t =>
    simp only [Plants.acting, cost]
    have last {f : (Party Γ.ρ → B32) → Unit × Mach π D R} {a} : Pd (if j ≤ 4 then f <$> each _ fun l => Plants.fetch C i r.cm (.pair kid {i, l}) else pure a : Code π D R _)
        (Γ.ρ.N * 2) := .ite (.map _ (.each fun _ => fetch ..)) trivial
    exact .ite (.seq 1 (pub _) fun _ => .seq 1 (pub _) fun _ => .next (stopIf ..) fun _ => last.mono (by omega)) (last.mono (by omega))
  | sign => exact .map _ (.closed _)
  | verify | load => trivial
  | session kid y =>
    refine .ite (.elim trivial fun _ => .map _ (.quiet _ (fun x _ => ?_) m)) (.elim trivial fun _ => .map _ (offer _))
    cases x <;> [exact .map _ (offer _); exact asking ..]
theorem answer (y : Inner π Γ) : Pd (answer test C U j z X y m) (cost y) := by
  cases y with
  | hash => exact .map _ (Paying.offer _)
  | ora y => exact .map _ (Paying.pub y)
  | ask => exact Paying.asking ..
  | act => exact Paying.acting ..
  | certified => trivial
  | close => exact .map _ (.ite (.of_calls (o := (· matches .safe _)) (Prog.Calls.accepts (k := 0) (fun _ => .call_zero rfl _) ..)
      fun x e => by cases x <;> simp_all [Sub.cost]) (.elim trivial fun _ => .call (Nat.zero_le _)))
end Paying
theorem pays : Pays := fun _ _ _ _ _ _ _ _ _ _ _ _ _ y _ => .ite (Paying.stop _) (.map _ (Paying.answer y))

end Glaze.Game.Generated.Plants
