import Refine.Glaze.Proof.Game.Ready
import Refine.Glaze.Proof.Game.Join
/-! # The steps of the pool follow the game -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting

variable {G : Game} [Kit G] {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {T : Table G} {i : Party G.ρ}
theorem start_next (hs : Shaped O Γ ρ) (hT : ∀ z, Reads O z (T z)) {σ σ' : Signer} {s y} (_hg : Good O Γ κ ρ σ)
    (hm : Mirrors O Γ κ i σ s) {m seed} (hf : ∀ id, poolIn (.start m seed, y) = some (str id) → s.1.2.1.pools id = none)
    (e : σ.step O Γ κ (.start m seed) = some (y, σ')) : Next O Γ κ T i σ (.start m seed) y σ' s := by
  simp only [Signer.step, Signer.start] at e
  split at e
  · cases e; exact .stay hm rfl
  · rename_i ha
    rcases keep_cases e with ⟨⟨_, rfl⟩, rfl⟩ | ⟨out, rfl, z⟩
    · exact .stay hm rfl
    · obtain ⟨p, hp, z⟩ := run_bind.1 z
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (run_pure.1 z)
      exact start_ok hs hT hm.1 ha hp fun x c => hf x (congrArg some c)
theorem echo_next (_hs : Shaped O Γ ρ) (_hT : ∀ z, Reads O z (T z)) {σ σ' : Signer} {s y} (hg : Good O Γ κ ρ σ)
    (hm : Mirrors O Γ κ i σ s) {m} (e : σ.step O Γ κ (.echo m) = some (y, σ')) : Next O Γ κ T i σ (.echo m) y σ' s := by
  rcases History.kept e with ⟨_, rfl, rfl⟩ | ⟨p, p', out, hp, z, rfl, rfl⟩
  · exact .stay hm rfl
  · obtain ⟨id, h, r, H⟩ := hm.2 p hp
    exact echo_ok' hm.1 hp (hg p hp) H (run_except.1 z)
theorem toss_next (_hs : Shaped O Γ ρ) (hT : ∀ z, Reads O z (T z)) {σ σ' : Signer} {s y} (hg : Good O Γ κ ρ σ)
    (hm : Mirrors O Γ κ i σ s) {m} (e : σ.step O Γ κ (.toss m) = some (y, σ')) : Next O Γ κ T i σ (.toss m) y σ' s := by
  rcases History.kept e with ⟨_, rfl, rfl⟩ | ⟨p, p', out, hp, z, rfl, rfl⟩
  · exact .stay hm rfl
  · obtain ⟨id, h, r, H⟩ := hm.2 p hp
    exact toss_ok' hT hm.1 hp (hg p hp) H z
theorem link_next (_hs : Shaped O Γ ρ) (_hT : ∀ z, Reads O z (T z)) {σ σ' : Signer} {s y} (hg : Good O Γ κ ρ σ)
    (hm : Mirrors O Γ κ i σ s) {m} (e : σ.step O Γ κ (.link m) = some (y, σ')) : Next O Γ κ T i σ (.link m) y σ' s := by
  rcases History.kept e with ⟨_, rfl, rfl⟩ | ⟨p, p', out, hp, z, rfl, rfl⟩
  · exact .stay hm rfl
  · obtain ⟨id, h, r, H⟩ := hm.2 p hp
    exact link_ok' hm.1 hp (hg p hp) H (run_except.1 z)
theorem check_next (_hs : Shaped O Γ ρ) (hT : ∀ z, Reads O z (T z)) {σ σ' : Signer} {s y} (hg : Good O Γ κ ρ σ)
    (hm : Mirrors O Γ κ i σ s) {m seed} (e : σ.step O Γ κ (.check m seed) = some (y, σ')) : Next O Γ κ T i σ (.check m seed) y σ' s := by
  rcases History.kept e with ⟨_, rfl, rfl⟩ | ⟨p, p', out, hp, z, rfl, rfl⟩
  · exact .stay hm rfl
  · obtain ⟨id, h, r, H⟩ := hm.2 p hp
    exact check_ok' hT hm.1 hp (hg p hp) H z
theorem settle_next (_hs : Shaped O Γ ρ) (_hT : ∀ z, Reads O z (T z)) {σ σ' : Signer} {s y} (hg : Good O Γ κ ρ σ)
    (hm : Mirrors O Γ κ i σ s) {m} (e : σ.step O Γ κ (.settle m) = some (y, σ')) : Next O Γ κ T i σ (.settle m) y σ' s := by
  rcases History.kept e with ⟨_, rfl, rfl⟩ | ⟨p, p', out, hp, z, rfl, rfl⟩
  · exact .stay hm rfl
  · obtain ⟨id, h, r, H⟩ := hm.2 p hp
    exact settle_ok' hm.1 hp (hg p hp) H (run_except.1 z)
theorem ready_next (_hs : Shaped O Γ ρ) (hT : ∀ z, Reads O z (T z)) {σ σ' : Signer} {s y} (hg : Good O Γ κ ρ σ)
    (hm : Mirrors O Γ κ i σ s) {m} (e : σ.step O Γ κ (.ready m) = some (y, σ')) : Next O Γ κ T i σ (.ready m) y σ' s := by
  simp only [Signer.step, Signer.ready, Option.some.injEq] at e
  split at e
  · cases e; exact .stay hm rfl
  · rename_i p hp
    split at e
    · cases e; exact .stay hm rfl
    · rename_i ho
      obtain ⟨id, h, r, H⟩ := hm.2 p hp
      have := opened_next hT hm.1 hp (hg p hp) H ho
      split at e <;> cases e <;> simpa only [*, if_true, if_false] using this

end Refine.Glaze.Play
