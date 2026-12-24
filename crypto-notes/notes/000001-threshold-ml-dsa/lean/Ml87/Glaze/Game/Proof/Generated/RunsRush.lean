import Ml87.Glaze.Game.Proof.Generated.RunsEnd
import Ml87.Glaze.Common.Tools.Norm
-- A copy of `Glaze.Game.Proof.Generated.RunsRush` at the constants of ML-DSA-87.
/-! # Key generation without the check of the openings: the party that opens last -/
noncomputable section
namespace Glaze.Game.Generated.Runs
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {test : ℕ → Pair → Prop} {binds : Prop} {u α : Type} {i : Party Γ.ρ} {H : (x : Below Γ) → u → PMF (Hashes₃ Γ x × u)}
  {bad : Party Γ.ρ → Prop} {w : Around Γ u} {R₀ Qa Qs Qr : ℕ} {z : Outer Γ test binds u} {r : Turn Γ test binds}
  {e₁ e₂ e₃ e₄ : Entries Γ.ρ} {sec : Party Γ.ρ → Secrets Γ.ρ} {x : PieceSet Γ.ρ → B32}
variable {y : Drawn Γ.ρ} {M : Model (scheme₅ Γ test binds)}

theorem sat_countersign {x} (c : z.1.log.Corrupt i) : Sat (net H M) (call (.ideal (some i) (.sign x))) z fun _ z' => z'.1.log = z.1.log ∧
    z'.1.state = z.1.state ∧ z'.2 = z.2 ∧ ∀ l a, a ∈ z'.1.shared.signed l ↔ l = i ∧ a = x ∨ a ∈ z.1.shared.signed l :=
  (sat_ideal c (sat_sign (P := fun _ w => w.2 = z.2 ∧ ∀ l a, a ∈ w.1.signed l ↔ l = i ∧ a = x ∨ a ∈ z.1.shared.signed l) ⟨rfl, fun l a => by
    by_cases e : l = i
    · subst e; simp
    · simp [e]⟩)).mono fun _ _ ⟨_, h⟩ => ⟨h.2.1, h.2.2.1, h.2.2.2⟩
/-- What `rush` does after step 7. -/
def rushed (l : Party Γ.ρ) (τ : Common.Vec 8 Fq) (r : Turn Γ test binds) : Net Γ test binds (Party Γ.ρ → Said₅ Γ) := do
  let sign (z) := call (Q := Move (scheme₅ Γ test binds)) (R := Move.Reply) (.ideal (some l) (.sign z))
  let (y, st) := r
  let .signed (.inl (t, _)) := y l | pure y
  let b : Body Γ.ρ := { part := (0, τ) - ∑ i ∈ univ.erase l, trim Γ.ρ (bodies y i).part }
  let _ ← sign (.inl (t, b))
  let (y, _) ← everyone (.inr (.next (update (bodies y) l b))) st
  let _ ← each _ fun i => match y i with | .signed z => sign z | _ => pure none
  pure y
theorem rush_eq (l τ) : rush (test := test) (binds := binds) l τ = fun x => relayed (Γ := Γ) x.2 6 >>= rushed l τ := rfl
theorem sum_rushed (es : Entries Γ.ρ) (l τ) : ∑ i, trim Γ.ρ (update es l { part := (0, τ) - ∑ i ∈ univ.erase l, trim Γ.ρ (es i).part } i).part = (0, τ) := by
  generalize hb : ({ part := (0, τ) - ∑ i ∈ univ.erase l, trim Γ.ρ (es i).part } : Body Γ.ρ) = b
  rw [← add_sum_erase _ _ (mem_univ l), update_self, sum_congr rfl (g := fun i => trim Γ.ρ (es i).part) fun i m => by
    rw [update_of_ne (ne_of_mem_erase m)], ← hb]
  unfold trim; split
  · exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  · exact sub_add_cancel ..
/-- An identifier with `t = τ` is certified, and no other one was signed in step 8. -/
def Won (τ : Common.Vec 8 Fq) (o : Party Γ.ρ → Said₅ Γ) (g : Config (scheme₅ Γ test binds)) : Prop := ∃ X, g.shared.Certified X ∧ X.k.2 = τ ∧
  (∃ i, o i = .signed (.inr X)) ∧ (∀ i x, o i = .signed (.inr x) → x = X) ∧ ∃ v, Logged v g.log
theorem sat_rushed {test l τ} {r : Turn Γ test False} {z : Outer Γ test False u} (two : 2 ≤ Γ.ρ.N) (un : Unweighted Γ.Δ)
    (h : Shown (· ∈ ({l} : Finset _)) y r z) (clear : ∀ i, Clear Γ.Δ test y.2.1 i) :
    Sat (net H (model₅ Γ test False R₀ Qa Qs Qr)) (rushed l τ r) z fun o z' => Won τ o z'.1 := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, sec, salt, a, b, -⟩ := h
  have cor : z.1.log.Corrupt l := by rw [a.corrupt]; exact mem_singleton_self l
  simp only [rushed, a.said]
  rw [a.bodies]
  generalize hb : ({ part := (0, τ) - ∑ i ∈ univ.erase l, trim Γ.ρ (e₇ i).part } : Body Γ.ρ) = m
  refine (sat_countersign cor).bind fun _ z₁ ⟨lg, st, tb, sg⟩ => ?_
  have a₁ : At (· ∈ ({l} : Finset _)) [e₁, e₂, e₃, e₄, e₅, e₆] e₇ sec r z₁ := ⟨fun i => lg ▸ a.tied i, lg ▸ a.corrupt, a.said,
    fun i => by simpa only [full, st] using a.run i, fun i => (sg ..).2 (.inr (a.signed i)),
    fun i x m => a.unsigned i x (((sg ..).1 m).resolve_left fun c => by cases c.2), lg ▸ a.logged⟩
  refine (eighth_step un a₁ (tb ▸ b) (update e₇ l m) (fun i => ?_) False.elim).bind fun r₂ z₂ ⟨s₂, ends⟩ => ?_
  · by_cases e : i = l
    · subst e; exact (sg ..).2 (.inl ⟨rfl, by simp⟩)
    · simpa [e] using a₁.signed i
  have cor₂ : z₂.1.log.Corrupt l := by rw [s₂.corrupt, lg]; exact cor
  refine (sat_each (fun z' : Outer Γ test False u => z'.1.log = z₂.1.log ∧ ∀ i, z₂.1.shared.signed i ⊆ z'.1.shared.signed i)
    (fun i _ z' => ∀ x, r₂.1 i = .signed x → x ∈ z'.1.shared.signed l) (fun i z' k => ?_) ⟨rfl, fun _ _ => id⟩).bind fun _ z₃ ⟨k, p⟩ => sat_pure.2 ?_
  · split
    · next x e =>
      exact (sat_countersign (k.1 ▸ cor₂)).mono fun _ _ c => ⟨⟨c.1.trans k.1, fun j _ m => (c.2.2.2 ..).2 (.inr (k.2 j m))⟩,
        fun _ e' => (c.2.2.2 ..).2 (.inl ⟨rfl, by cases e.symm.trans e'; rfl⟩), fun _ _ _ q _ e => (c.2.2.2 ..).2 (.inr (q _ e))⟩
    · next e => exact sat_pure.2 ⟨k, fun x e' => (e x e').elim, fun _ _ _ => id⟩
  obtain ⟨j, ne⟩ : ∃ j, j ≠ l := (Fin.nontrivial_iff_two_le.2 two).exists_pair_ne.elim fun a ⟨b, n⟩ =>
    if e : a = l then ⟨b, fun c => n (e.trans c.symm)⟩ else ⟨a, e⟩
  have pass (i) (n : i ≠ l) := (ends i).pass (update_of_ne n ..) (clear i)
  refine ⟨_, fun i => ?_, ?_, ⟨j, (pass j ne).1⟩, fun i x e => ?_, _, k.1 ▸ s₂.logged a₁.logged nofun fun i t b e => ?_⟩
  · by_cases e : i = l
    · exact e ▸ p j _ (pass j ne).1
    · exact k.2 i (pass i e).2.2.2
  · simp only [identOf, ← hb, sum_rushed]
    rw [show centredPair 0 = 0 from Prod.ext centred_zero centred_zero, Common.image_zero, sub_zero]
  · rcases (ends i).said with c | c <;> cases c.symm.trans e; rfl
  · rcases (ends i).said with c | c <;> cases c.symm.trans e
theorem numbered_le {v} {w : Log (scheme₅ Γ test binds)} (h : Logged v w) : #(numbered w) ≤ 1 := by
  refine (card_le_card (t := {v}) fun a m => mem_singleton.2 ?_).trans_eq (card_singleton v)
  obtain ⟨p, m', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (mem_filter.1 m).1)
  obtain ⟨e, me, c⟩ := List.mem_filterMap.1 m'
  split at c
  · split at c <;> cases c
    exact (h _ _ _ _ _ me).2 _ _ rfl ‹_›
  · cases c

/-! ## The response 0 under `t = 0` -/
section Zero
variable {Q σ β : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {hash : Bytes → Prog Q R Out} {tab : σ → Tab (Hashes₃ Γ)} {I : σ → Prop}
  (hh : ∀ b s, I s → Sat h (hash b) s fun o s' => I s' ∧ Keeps (tab s) (tab s') ∧ tab s' (.inl b) = some o) {k : PK} {m : Bytes} {s : σ}
/-- The table holds the hashes that lead to `ct`. -/
def Zero (k : PK) (m ct : Bytes) (T : Tab (Hashes₃ Γ)) : Prop := ∃ a b c, T (.inl k.encode) = some a ∧ T (.inl (take 64 a ++ m)) = some b ∧
  T (.inl (take 64 b ++ w1Encode 0)) = some c ∧ ct = take 64 c
include hh
theorem sat_forge {f : Bytes × (Fin 256 → ℤ) → Prog Q R β} {P} (i : I s) (a : ∀ c s', I s' → Zero k m c.1 (tab s') → Sat h (f c) s' P) :
    Sat h (digest hash k m >>= fun mu => challengeOf hash mu 0 >>= f) s P := by
  simp only [digest, challengeOf, bind_assoc, pure_bind]
  exact (hh _ _ i).bind fun o₁ _ ⟨i, _, a₁⟩ => (hh _ _ i).bind fun o₂ _ ⟨i, k₂, a₂⟩ => (hh _ _ i).bind fun o₃ _ ⟨i, k₃, a₃⟩ =>
    (hh _ _ i).bind fun _ _ ⟨i, k₄, _⟩ => a _ _ i ⟨o₁, o₂, o₃, k₄ _ _ (k₃ _ _ (k₂ _ _ a₁)), k₄ _ _ (k₃ _ _ a₂), k₄ _ _ a₃, rfl⟩
theorem sat_accepts {ct} (i : I s) (t : k.t1 = 0) (z : Zero k m ct (tab s)) : Sat h (accepts hash 75 k m ⟨ct, 0, fun _ => false⟩) s fun ok _ => ok := by
  obtain ⟨a, b, c, a₁, a₂, a₃, rfl⟩ := z
  have w (c : Fin 256 → ℤ) : (fun i => useHint false ((k.A.app 0 - scale c fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)) = (0 : Common.Vec 8 (ZMod 16)) := by
    rw [t, app_zero, show (fun i => (((0 : Common.Vec 8 (Fin 1024)) i).val * 2 ^ 13 : Fq)) = 0 from funext fun _ => by simp, scale_zero, sub_zero]
    exact funext fun _ => (by decide : useHint false 0 = 0)
  simp only [accepts, verify, recompute, digest, bind_assoc, pure_bind, w]
  have read {x o s'} (i : I s') (k : Keeps (tab s) (tab s')) (e : tab s (.inl x) = some o) :
      Sat h (hash x) s' fun o' s'' => o' = o ∧ I s'' ∧ Keeps (tab s) (tab s'') := (hh x s' i).mono fun _ _ c =>
    ⟨Option.some.inj (c.2.2.symm.trans (c.2.1 _ _ (k _ _ e))), c.1, fun _ _ e => c.2.1 _ _ (k _ _ e)⟩
  refine (read i (fun _ _ => id) a₁).bind fun _ _ c₁ => ?_
  rw [c₁.1]
  refine (read c₁.2.1 c₁.2.2 a₂).bind fun _ _ c₂ => ?_
  rw [c₂.1]
  refine (hh _ _ c₂.2.1).bind fun _ _ c₃ => (read c₃.1 (fun _ _ e => c₃.2.1 _ _ (c₂.2.2 _ _ e)) a₃).bind fun _ _ c₄ => ?_
  rw [c₄.1]
  exact sat_pure.2 ⟨⟨by simp [centred_zero, size_zero], rfl⟩, by simp [Common.weight]⟩
end Zero

end Glaze.Game.Generated.Runs
