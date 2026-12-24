import Moulin.Proof.Chain.PlantAll
import Moulin.Proof.Signer.Engine.WholeCredit
import MoulinUnaided.Whole.Pairwise.Prf
open Common.Hop Moulin.Proof
noncomputable section
namespace Shared.Gauss.Top
open Classical Shared.Games Common
open Common.Hop.Made (spends_up spends_right)
variable {I Q α I' Q' α' I'' Q'' α'' T T' β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {L : Layer I R α I' R' α'}
  {o : Q → Bool} {o' : Q' → Bool} {data : L.σ → T} {fits : T → Prop} {c : ℕ → ℕ} {w e : ℕ}
theorem Owed.read (h : Owed L o o' data fits c w e) {data' : L.σ → T'} {fits' : T' → Prop} (g : T' → T) (hg : ∀ s, g (data' s) = data s)
    (f : ∀ s, fits (data s) → fits' (data' s)) : Owed L o o' data' fits' c w e :=
  let ⟨ans, Inv, φ, r, u, a⟩ := h
  ⟨fun d => ans (g d), Inv, φ, ⟨fun s x hx => hg s ▸ r.host s x hx, fun t => r.weigh (g t)⟩, u, fun s hs => f s (a s hs)⟩
theorem spends_serve {σ : Type} {d : Q → Bool} {d' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Law.Calls d' (h x s) (d x).toNat) {p : Prog Q R β} {P : β → Prop} {n : ℕ} (u : Law.Spends d p n fun b _ => P b) (s) :
    Law.Spends d' (p.serve h s) n fun r _ => P r.1 := by
  induction p generalizing n s with
  | ret b => exact u
  | draw q f ih => exact fun b hb => ih b (u b hb) s
  | ask x f ih =>
    exact Law.spends_bind.2 (Law.spends_of_calls (hh x s) u.1 fun r m l => spends_mono (ih r.1 (u.2 r.1) r.2) (by omega))
theorem Owed.over (tl : Tools) {L' : Layer I' R' α' I'' R'' α''} (t : L'.σ) (h₀ : Owed L o (fun _ => false) data fits c w e)
    (h : Owed L o o' data fits c w e)
    (first : ∀ i, Law.Calls (fun _ => true) (L'.first i) 0) (last : ∀ a s, Law.Calls (fun _ => true) (L'.last a s) 0)
    (host : ∀ y s, Law.Calls (Sum.elim (fun _ => false) fun _ => true) (L'.host y s) (o' y).toNat) :
    Owed (L.comp L') o (fun _ => false) (fun s => data s.1) fits c w e := by
  obtain ⟨ans, -, -, r, -, -⟩ := h₀
  obtain ⟨-, Inv, φ, -, u, f⟩ := h
  have r' : L'.Reads (fun _ => false) (fun _ => false) (fun _ => ()) (fun _ y => Prod.fst <$> L'.host y t) id := ⟨nofun, nofun⟩
  have j := (tl.solves _ _ _ _ _ _ _ _ _ L o _ data ans c r).2.1 _ _ _ _ _ L' _ _ _ _ r'
  have inner (y s) : Law.Calls (Sum.elim (fun _ => false) fun _ => true) (L'.inner L.V y s) (Sum.elim o' (fun _ => true) y).toNat := by
    rcases y with y | z
    exacts [Chain.Wide.calls_right (calls_mark (fun | .inl _, e => e | .inr _, e => e) (host y s)), ⟨le_rfl, fun _ => trivial⟩]
  have quiet {γ : Type} {p : Prog (Q'' ⊕ L'.Z) (Two R'' L'.V) γ} (v : Law.Calls (fun _ => true) p 0) :
      Law.Calls (Sum.elim (fun _ => false) fun _ => true) (right (V₀ := L.V) p) 0 :=
    Chain.Wide.calls_right (calls_mark (fun _ _ => rfl) v)
  refine ⟨_, fun s => Inv s.1, fun s => φ s.1, ⟨fun s => j.host s, fun d => j.weigh (d, ())⟩,
    ⟨fun i => Law.spends_bind.2 (Law.spends_of_calls (quiet (first i)) (Nat.zero_le _) fun y m l =>
      Law.spends_map.2 (spends_mono (spends_serve inner (u.first y.1) y.2) (by omega))),
    fun x s hx hs => Law.spends_map.2 (spends_serve inner (u.host x s.1 hx hs) s.2), fun a s hs => Law.calls_bind.2
      ((spends_serve (P := fun _ => True) inner (Law.calls_iff.1 (u.last a s.1 hs)) s.2).imp fun r _ _ =>
        Law.calls_mono (quiet (last ..)) (Nat.zero_le _))⟩, fun s => f s.1⟩
end Shared.Gauss.Top
