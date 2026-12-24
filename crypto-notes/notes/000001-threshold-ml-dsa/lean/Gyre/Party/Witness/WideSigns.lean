import Gyre.Party.Witness.Honest
import Gyre.Band.Circuit.Witness
/-! # Witness: with wide masks, four honest parties that share a generated key sign an approved message -/
noncomputable section
namespace Gyre.Party.Witness
open Common Classical Polynomial
open Gyre.Circuit (keyPrepare keyFinish)
variable (H : Bytes → Out) (E : Rho → Mat) {Ends : Rho → Prop} (assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes)
attribute [local irreducible] Band.Circuit.finish Band.Circuit.prepare Band.Engine.atLeast
def SignsIn (Γ : Engine.Suite) (s : Sharing) (s1 : Vec 5 Fq) (mu : Bytes) : Prop :=
  ∃ τ' r σ, Gives (Γ.prepare (E s.rho) τ') (some r) ∧ Gives (Γ.finish H (E s.rho) s.t s1 r mu) (some σ)
theorem gives_at {α : Type} {n : ℕ} {c : Circuit.Circ Fq α} {a : α} (h : Gives c a) : Gives (Band.Engine.atLeast n c) a := by
  unfold Gives at *; rwa [Band.Engine.atLeast_run]
theorem band_signs (k : Circuit.KeyDraw) (mu nm) : SignsIn H E Band.Engine.band ⟨k.2.2, image (E k.2.2) k.key, nm⟩ k.material.s1 mu := by
  obtain ⟨τ', r, σ, h1, h2⟩ := Band.Circuit.Witness.signs_somewhere H (E k.2.2) k mu
  have h1' : Gives (Band.Circuit.prepare (E k.2.2) τ') (some r) := h1
  have h2' : Gives (Band.Circuit.finish H (E k.2.2) (image (E k.2.2) k.key) (modq k.key.1) r mu) (some σ) := h2
  exact ⟨τ', r, σ, h1', gives_at (n := 3) h2'⟩
theorem suite_true (x : Task) (h : x.wide = true) : x.suite = Band.Engine.band := by unfold Task.suite; rw [if_pos h]
/-- Under oracles of the game that meet all premises and a correct decoder, four honest parties that hold true shares of the key `k`
lock a batch, take an approved message and sign it: the coordinator gives what `assemble` forms from a signature that the stock
verifier accepts. -/
theorem signs_wide (hE : ∀ rho, Ends rho) (ha : ∀ pk ct z w, (assemble pk ct z w).isSome) (k : Circuit.KeyDraw) (ctx m : Bytes)
    (hc : ctx.length ≤ 255) (hm : m.length < 2 ^ 31) : ∃ κ g x me link fresh dec s, ∃ P : Fin 1280 → Fq[X],
    let O := oracles κ g; let pk := PK.of (s.rho, E s.rho) s.t
    Sound O ∧ Keeps dec ∧ (∀ f n l, Points (l.map (·.1)) → Decodes f n l (dec f n l)) ∧ Committed O x me link fresh ∧
    x.who.T = 3 ∧ x.who.f = 1 ∧ x.wide = true ∧ x.sharing = some s ∧ s.rho = k.2.2 ∧ s.t = image (E k.2.2) k.key ∧
    (∀ j, (P j).natDegree ≤ 1 ∧ (P j).eval 0 = modq k.key.1 j) ∧ ∃ c xs n n' b t σ w,
      start O x me link fresh (fun i => some ⟨s, x.who.name O, i, x.wide, fun j => (P j).eval (i : Fq), link i⟩) = some (c, xs) ∧
      let r := drive O H E Ends dec assemble me n c xs; let y := r.2.1.sign O (formatted ctx m) [] []
      r.1 = .ready ∧ y.1 = true ∧ (drive O H E Ends dec assemble me n' y.2 fun i => (r.2.2 i).approve O ctx m).1 = .signature b t ∧
        assemble pk.encode σ.ct σ.z w = some b ∧ Env.closed.Pr (accepts (fun x => pure (H x)) 55 pk (formatted ctx m) σ) = 1 := by
  obtain ⟨⟨Ψ, hΨ⟩, hf⟩ := Circuit.Main.generates
  obtain ⟨κ₀, k₀, h₀⟩ := Circuit.Witness.key_somewhere
  have hk : (keyPrepare (Ψ (κ₀, k)).1).run.2 = some k.material := by rw [hΨ, h₀]; rfl
  let s : Sharing := ⟨k.2.2, image (E k.2.2) k.key, zeros 64⟩
  let x : Task := ⟨.sign, committee, some s, 1, 1, true, none⟩
  obtain ⟨τ', r, σ, g1, g2⟩ : SignsIn H E x.suite s k.material.s1 (muOf H E s (formatted ctx m)) := by
    rw [suite_true x rfl]; exact band_signs H E k _ _
  have hlen : x.suite.len = 155759 := by rw [suite_true x rfl]; rfl
  let τ (t : ℕ) : Fq := Circuit.nth τ' (t - 2944)
  have v : x.Valid (world τ) := ⟨valid τ, by simp [x], by simp [x], by simp [x], by simp [x], nofun, fun _ => by simp [x]⟩
  let P (j : Fin 1280) : Fq[X] := X + C (k.material.s1 j)
  obtain ⟨c', xs, st, hl, h⟩ := signs (O := world τ) (H := H) (E := E) (Ends := Ends) (dec := decoder) (assemble := assemble) x me link fresh _ s _ k.material P ctx m (sound _) keeps rfl rfl
    (committed _ rfl v) hc hm hk (hf E k) fun j => ⟨(natDegree_X_add_C _).le, by simp [P]⟩
  obtain ⟨b1, b2, b3⟩ := start_batch (sound _) st
  replace hl : c'.batch.listed = upTo 4 := hl
  have len : c'.batch.len = 52917 := by
    rw [b3, hl]
    show (2944 + 1 * x.suite.len) ⌈/⌉ ((if Kind.sign = .sign then 4 else 3) - 1) + 16 = 52917
    rw [hlen]; simp [Nat.ceilDiv_eq_add_pred_div]
  obtain ⟨n, -, h3, -, h4, h5⟩ := (h (headed _ _ _)).resolve_left (not_zero _ _ _ (.inr (not_coin (shape_sign H x _ _ _ _ (by simp [x]) _).1)))
  obtain ⟨w, hw⟩ := signed_some H E g2
  have one := ready_one (τ := clear (world τ) x link fresh c'.batch) (fun i => by
    have hi : i.val < x.suite.len := i.2
    rw [clear_eq _ _ hl b2 b1 (by omega) (by omega)]
    simp only [τ, Nat.add_sub_cancel_left, Circuit.nth, dif_pos hi]) g1
  rw [show x.attempts = 1 from rfl, one] at h4 h5
  obtain ⟨n', -, h5⟩ := h5 (List.cons_ne_nil _ _)
  rw [show List.findSome? (signed H E x.suite s k.material.s1 (formatted ctx m)) [r] = some (σ, w) from first_one hw] at h5
  obtain ⟨acc, t, -, h5⟩ := h5
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (ha (PK.of (s.rho, E s.rho) s.t).encode σ.ct σ.z w)
  rw [hb] at h5
  exact ⟨_, _, x, me, link, fresh, decoder, s, P, sound τ, keeps, decodes, committed _ rfl v, rfl, rfl, rfl, rfl, rfl, rfl,
    fun j => ⟨(natDegree_X_add_C _).le, by simp [P, Circuit.KeyDraw.material]⟩, c', xs, n, n', b, t, σ, w, st, h3,
    h4.2 (List.cons_ne_nil _ _), h5, hb, acc⟩
end Gyre.Party.Witness
