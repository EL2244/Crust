import Refine.Glaze.Statement.Game
/-! # What a program may give -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting

variable [Source] {Q Q' α β σ : Type} {A : Q → Type} {A' : Q' → Type} {a : (x : Q) → A x → Prop} {a' : (x : Q') → A' x → Prop}

theorem May.pure (x : α) : May a (pure x : Prog Q A α) x := .ret x
theorem May.of_eq {x y : α} (h : x = y) : May a (Pure.pure x : Prog Q A α) y := h ▸ .ret x
theorem May.bind {p : Prog Q A α} {f : α → Prog Q A β} {v} (x : α) (h : May a p x) (k : May a (f x) v) : May a (p >>= f) v := by
  induction h with
  | ret => exact k
  | draw b hb _ ih => exact .draw b hb (ih k)
  | ask r hr _ ih => exact .ask r hr (ih k)
theorem May.map {p : Prog Q A α} {f : α → β} {v} (x : α) (h : May a p x) (e : f x = v) : May a (f <$> p) v :=
  May.bind x h (.of_eq e)
theorem May.call {x : Q} {r : A x} (h : a x r) : May a (call x) r := .ask r h (.ret r)
theorem May.sample {p : PMF α} (x : α) (h : Source.ok p x) : May a (sample p : Prog Q A α) x := .draw x h (.ret x)
theorem May.mono {b : (x : Q) → A x → Prop} (m : ∀ x r, a x r → b x r) {p : Prog Q A α} {v} (h : May a p v) : May b p v := by
  induction h with
  | ret => exact .ret _
  | draw x hx _ ih => exact .draw x hx ih
  | ask r hr _ ih => exact .ask r (m _ _ hr) ih
theorem May.each : ∀ {n} {f : Fin n → Prog Q A α} (g : Fin n → α), (∀ i, May a (f i) (g i)) → May a (each n f) g
  | 0, _, _, _ => .of_eq (funext fun i => i.elim0)
  | _ + 1, _, g, h => .bind (g 0) (h 0) (.bind (fun i => g i.succ) (May.each _ fun i => h i.succ) (.of_eq (Fin.cons_self_tail g)))
theorem May.forMembers {G : Game} {S : Finset (Party G.ρ)} {d : α} {f : Party G.ρ → Prog Q A α} (g : Party G.ρ → α)
    (h : ∀ l ∈ S, May a (f l) (g l)) : May a (forMembers S d f) fun l => if l ∈ S then g l else d :=
  May.each _ fun l => by split <;> [exact h l ‹_›; exact .pure d]
theorem May.via {h : (x : Q) → Prog Q' A' (A x)} {p : Prog Q A α} {v} (m : May (fun x r => May a' (h x) r) p v) :
    May a' (p.via h) v := by
  induction m with
  | ret => exact .ret _
  | draw x hx _ ih => exact .draw x hx ih
  | ask r hr _ ih => exact .bind r hr ih
/-- A run with no draw is a run for each source. -/
theorem May.dry {p : Prog Q A α} {v} (h : May (src := ⟨fun _ _ => False⟩) a p v) : May a p v := by
  induction h with
  | ret => exact .ret _
  | draw _ hx => exact hx.elim
  | ask r hr _ ih => exact .ask r hr ih
omit [Source] in
theorem assoc {γ : Type} (p : Prog Q A α) (f : α → Prog Q A β) (g : β → Prog Q A γ) :
    p >>= f >>= g = p >>= fun x => f x >>= g := by
  induction p with
  | ret => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
variable {h : (x : Q) → σ → Prog Q' A' (A x × σ)}
omit [Source] in
theorem serve_bind (p : Prog Q A α) (f : α → Prog Q A β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    show (h x s >>= fun r => _) = (h x s >>= fun r => _) >>= _
    rw [assoc]; exact congrArg _ (funext fun r => ih _ _)
/-- One part of a served program, and then the rest from the state that it leaves. -/
theorem May.serve_bind {p : Prog Q A α} {f : α → Prog Q A β} {s v} (x : α) (t : σ) (m : May a' (p.serve h s) (x, t))
    (k : May a' ((f x).serve h t) v) : May a' ((p >>= f).serve h s) v := by
  rw [Play.serve_bind]; exact .bind _ m k
theorem May.serve_pure {x : α} {s : σ} {v} (e : (x, s) = v) : May a' ((Pure.pure x : Prog Q A α).serve h s) v := .of_eq e
theorem May.serve_map {p : Prog Q A α} {f : α → β} {s v} (x : α) (t : σ) (m : May a' (p.serve h s) (x, t)) (e : (f x, t) = v) :
    May a' ((f <$> p).serve h s) v := May.serve_bind x t m (.serve_pure e)
theorem May.serve_call {x : Q} {s v} (m : May a' (h x s) v) : May a' ((Common.call x).serve h s) v := .bind v m (.ret _)
theorem May.serve_sample {p : PMF α} (x : α) (s : σ) (e : Source.ok p x) :
    May a' ((Common.sample p : Prog Q A α).serve h s) (x, s) := .draw x e (.ret _)
/-- A program whose calls leave the state as it is. -/
theorem May.serve_const {p : Prog Q A α} {v} (s : σ) (m : May (fun x r => May a' (h x s) (r, s)) p v) : May a' (p.serve h s) (v, s) := by
  induction m with
  | ret => exact .ret _
  | draw x hx _ ih => exact .draw x hx ih
  | ask r hr _ ih => exact .bind (r, s) hr ih

end Refine.Glaze.Play
