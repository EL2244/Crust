import Aggregate.Statement.QuantumForms
import Aggregate.Proof.QuantumTables
import Aggregate.Proof.QuantumLattices
/-! # The bounds for readers at one form -/
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common _root_.Quantum Form Digest.Family
variable {Γ : Scheme} [Inhabited Γ.Sig] {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D}
  {P : Lazy.Pointwise D} {Y : Layout F} {Λ : Solvers Place D.Entry} [Fintype F.proof.In] [AddCommGroup F.proof.Out]
  {ext : Extractor F.proof} {ε : ℕ → ℕ → ℕ → ℝ} {c : ℕ} {addr : Γ.PK → Place}

theorem solves_family (p : Params) : Solves (Lazy.family p Place) (.family p) :=
  fun k _ _ _ A hk hA => (familyHides A k hA hk).1
theorem solves_streams {p : Params} (S : Streams.Source (KeyMatrix p)) :
    Solves (Streams.pointwise S Place) (.streams p S.write) :=
  fun k _ _ _ A hk hA => (streamsHide.1 S A k.1 k.2 hA hk.1 hk.2).1
theorem solves_module : Solves (Lazy.streams Place) (.streams module Digest.plant) :=
  fun k _ _ _ A hk hA => ((streamsHide (p := module)).2 A k.1 k.2 hA hk.1 hk.2).1

variable (h : Fit P Y Λ ext ε c)
include h
theorem Fit.positions : PositionsAt P Y Λ ext ε c := ⟨h.calls, fun _ _ _ _ _ _ _ _ _ _ k _ hB hs hc hk _ =>
  (bounds _ ⟨h.lawful, h.near, hB, h.extracts, hs, hc⟩ fun A => h.solves k _ _ _ A hk).1⟩
variable (hp : ∀ o e, F.place o e = addr e.1)
include hp
theorem Fit.layers : LayersAt P Y Λ ext ε c addr := ⟨h.calls, fun _ _ _ _ _ _ _ _ _ _ k _ hB hs hc hk _ =>
  ((bounds _ ⟨h.lawful, h.near, hB, h.extracts, hs, hc⟩ fun A => h.solves k _ _ _ A hk).2 addr hp).1⟩
variable (hd : ∀ o w w' e, F.digest o w e = F.digest o w' e)
include hd
theorem Fit.shown : ShownAt P Y Λ ext ε c addr := ⟨h.calls, fun _ _ _ _ _ _ _ _ _ _ k kh hB hs hc hk hh w₀ =>
  (((bounds _ ⟨h.lawful, h.near, hB, h.extracts, hs, hc⟩ fun A => h.solves k _ _ _ A hk).2 addr hp).2 kh w₀ hh hd).1⟩
theorem Fit.digest {narrow wide} (hb : D.Binds narrow) (hw : D.wide narrow ≤ wide) (hf : F.Faithful) :
    DigestAt P Y Λ ext ε c addr wide := ⟨h.calls, fun _ _ _ _ _ _ _ _ _ _ k kh hB hs hc hk hh w₀ =>
  ((((bounds _ ⟨h.lawful, h.near, hB, h.extracts, hs, hc⟩ fun A => h.solves k _ _ _ A hk).2 addr hp).2 kh w₀ hh hd).2
    narrow hb hf).imp (·.trans (add_le_add_right (Finset.sum_le_sum fun _ _ => add_le_add_right hw _) _))
      (·.trans (add_le_add_right (Finset.sum_le_sum fun _ _ => add_le_add_right hw _) _))⟩
omit h hp hd in
theorem closes : Closes P Y Λ ext ε c addr := fun h => ⟨h.positions, fun hp => ⟨h.layers hp, fun hd =>
  ⟨h.shown hp hd, fun _ _ hb hw hf => h.digest hp hd hb hw hf⟩⟩⟩
omit h hp hd in
theorem plainAt {F : Form Γ (noDigest Γ.Sig)} [Fintype F.proof.In] [AddCommGroup F.proof.Out] {ext : Extractor F.proof}
    (hE : ∀ T s, QExtracts (F.at T s) ext ε) (hc : ∀ x π, (F.proof.verify x π).Calls (fun _ => true) c) (hf : F.Faithful) :
    PlainAt ε c F ext := ⟨hc, fun _ _ _ _ _ _ B b ks kc _ _ hB hs hk _ _ =>
  (flat (B := B)).2 b ext ε ks kc ⟨(flat (B := B)).1, short F _ (fun T T' o h => by
    obtain rfl : T = T' := funext fun _ => rfl
    exact ⟨fun _ => rfl, fun _ => .rfl, fun _ _ _ _ => rfl⟩), hB, hE, hs, hk⟩ hf⟩
omit h hp hd in
/-- Extraction for the proof system gives extraction at each table. -/
theorem atTables (hE : QExtracts F.proof ext ε) (T s) : QExtracts (F.at T s) ext ε := by
  intro W _ K P ψ q d n hP hψ
  refine le_trans ?_ (hE W K P ψ q d n hP hψ)
  simp only [chance_eq, bind_eq, wp_bind, pure_eq, wp_ret]
  exact run_mono _ fun r h => ⟨h.1, fun a => h.2 fun _ => a⟩
end Aggregate.Quantum.Tables
