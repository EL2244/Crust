import Rime.Proof.Game.SimBase
import Rime.Proof.HashBytes.Join
import Rime.Proof.Shake.RelabelPad
import Rime.Proof.Shake.StockBase
open Rime.Encoding Rime.Model
noncomputable section
namespace Rime.Shake.Stock
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Common.Hop (fixed_bind fixed_map)
open Shared.Games.Roster.Core.Stock (Secret fromSeed keyAt)
section
variable {L : ℕ} {g : (z : Hash) → Ans L z} {t : Roster.Core.Stock.Table}
variable (e : ∀ {β : Type} (p : Roster.Core.Stock.X β), fixed g (p.via (onto L)) = fixed t p)
include e
theorem at_seed (xi : Key) : fixed g ((fromSeed xi).via (onto L)) = .pure (keyAt t xi) := by rw [e, Roster.Core.Stock.at_fromSeed]
theorem at_key (xi : Key) {f} (hf : fixed t (front xi) = .pure f) : fixed g ((scheme L).key xi) = .pure fun i : Fin 2592 => f.1.getD i 0 := by
  rw [key_eq, fixed_map, e, hf, PMF.pure_map]
theorem at_sign (xi : Key) {ctx m rnd y} (s : fixed g ((scheme L).sign xi ctx m rnd) = .pure (some y)) :
    ∃ j, (some y, j) ∈ (fixed t (signWith (keyAt t xi).2 ctx m rnd)).support := by
  rw [sign_eq, fixed_map, e, fixed_bind, Roster.Core.Stock.at_fromSeed, PMF.pure_bind] at s
  generalize fixed t (signWith (keyAt t xi).2 ctx m rnd) = p at s ⊢
  have u : some y ∈ (p.map (·.1)).support := by rw [s]; exact (PMF.mem_support_pure_iff _ _).2 rfl
  obtain ⟨⟨o, j⟩, hj, q⟩ := (PMF.mem_support_map_iff ..).1 u
  obtain rfl : o = some y := q
  exact ⟨j, hj⟩
theorem at_verify (vk : B 2592) {pk ctx m y} (b : B.bytes vk = pk) (v : fixed t (Roster.Core.Stock.verify pk ctx m y) = .pure True) :
    fixed g ((scheme L).verify vk ctx m y) = .pure true := by
  rw [verify_eq, fixed_map, e, b, v, PMF.pure_map, decide_true]
end
theorem plain_front (xi : Key) (t : Roster.Core.Stock.Table) {L : ℕ} {g : (z : Hash) → Ans L z}
    (e : fixed g ((front xi).via (onto L)) = fixed t (front xi)) : ∃ f, fixed t (front xi) = .pure f := by
  have d : Good any 117 ((front xi).via (onto L)) := on_front xi
  rw [← e]
  generalize (front xi).via (onto L) = p at d ⊢
  exact Sim.Drawless.pure g d.1
theorem sound : Sound := fun L g xi => by
  choose t ht using fun z => Sim.Drawless.pure g (plain_onto (L := L) z)
  have e {β : Type} (p : Roster.Core.Stock.X β) : fixed g (p.via (onto L)) = fixed t p := Sim.fixed_via ht p
  obtain ⟨f, hf⟩ := plain_front xi t (e _)
  have k := front_key t xi hf
  have l : f.1.length = 2592 := by rw [← k]; exact key_length t xi
  have b : B.bytes (fun i : Fin 2592 => f.1.getD i 0) = (keyAt t xi).1 := (bytes_pack _ l).trans k.symm
  refine ⟨_, _, at_seed e xi, at_key e xi hf, b, fun ctx m rnd y s => ?_⟩
  obtain ⟨j, hj⟩ := at_sign e xi s
  exact at_verify e _ b (verifies t xi (in_sign t hj rfl))
theorem wired_at (a b : ℕ) (ha : a = 2592) (hb : b = 1568) (lab : Key ↪ B a) (ρ : Row) (h : 0 < ρ.n) :
    Wired (W := marked (strings ρ.n h b b) lab Bytes) ⟨1, "rime/masked-65/", B.bytes (n := a), B.bytes (n := b), B.bytes (n := b), none⟩ :=
  ⟨⟨bytes_injective a, bytes_injective b, bytes_injective b, fun x => (bytes_length (n := a) x).trans ha,
    fun x => (bytes_length (n := b) x).trans hb⟩, fun x => (bytes_length (n := b) x).trans hb, .inl rfl⟩
theorem met_at (b : ℕ) (hb : b = 1568) : Met := fun ρ h => by
  have z := (by decide +kernel : ∀ ρ ∈ allowed, 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n) ρ h
  have n : 0 < ρ.n := by omega
  obtain ⟨C', ld, f⟩ := Rime.Whole.fit_at (Masked.setting ρ (strings _ n b b)) z.2 z.1 rfl rfl fun _ _ _ _ => rfl
  exact ⟨strings _ n b b, _, C', ld, wired_at 2592 b rfl hb pad ρ n, by dsimp only, ⟨fits _, by dsimp only; exact shows_pad⟩,
    ⟨f.honest, f.sub, f.lead, f.small, fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩⟩
theorem claims : Claims := ⟨split, hedged, fits, long_enough, sound, met_at _ rfl⟩
end Rime.Shake.Stock
