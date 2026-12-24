import Gyre.Party.Many.Statement.Each
import Gyre.Party.Many.Witness.Premises
/-! # The cap for each process admits `2 ^ 74` moves, and it is a cap -/
noncomputable section
namespace Gyre.Party.Many.Witness
open Common Classical Finset
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (parsed)
open Gyre.Party.Witness (toy decoder)
variable {p : Setup} {α : Type}

/-- `n` deliveries of one byte, where the one with `m` more to come goes to process `t m`. -/
def flood (t : ℕ → ℕ) (out : α) : ℕ → Prog (Move p) Move.Reply α
  | 0 => .ret out
  | m + 1 => .ask (.deliver (t m) [1]) fun _ => flood t out m
variable (t : ℕ → ℕ) (out : α)
theorem flood_map {β : Type} (f : α → β) (n) : f <$> flood (p := p) t out n = flood t (f out) n := by
  induction n with
  | zero => rfl
  | succ m ih => exact congrArg (Prog.ask _) (funext fun _ => ih)
theorem flood_calls {o : Move p → Bool} (f : ℕ → ℕ) (h : ∀ m, f m + (o (.deliver (t m) [1])).toNat ≤ f (m + 1)) (n) : (flood t out n).Calls o (f n) := by
  induction n with
  | zero => trivial
  | succ m ih => have := h m; exact ⟨by omega, fun _ => ih.mono (by omega)⟩
theorem flood_all {o : Move p → Bool} (h : ∀ m, o (.deliver (t m) [1])) (n c) (hc : (flood t out n).Calls o c) : n ≤ c := by
  induction n generalizing c with
  | zero => exact Nat.zero_le _
  | succ m ih => have := ih _ (hc.2 (.ok [])); have := hc.1; simp only [h m, Bool.toNat_true] at *; omega
theorem flood_frames {w : Bytes → ℕ} (h : w [1] ≤ 1) (n c) (l : n ≤ c) : Frames w (flood (p := p) t out n) c := by
  induction n generalizing c with
  | zero => trivial
  | succ m ih => exact ⟨by omega, fun _ => ih _ (by omega)⟩
/-- Deliveries in blocks of `2 ^ 34` for each process. -/
theorem flood_spread (n i) : (flood (p := p) (· / 2 ^ 34) out n).Calls (Move.feeds i) (2 ^ 64 - 1) :=
  (flood_calls _ out (fun m => min (m - i * 2 ^ 34) (2 ^ 34)) (fun m => by
    by_cases e : m / 2 ^ 34 = i <;> simp only [Move.feeds, e, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega) n).mono (by omega)
theorem flood_bounded (out) {n Q F G} (hF : n ≤ F) (hG : n ≤ G) : Bounded (p := p) (fun _ => flood t out n) Q n F G := fun _ =>
  ⟨(flood_calls t out (fun _ => 0) (fun _ => le_rfl) n).mono (Nat.zero_le _), flood_calls t out id (fun _ => le_rfl) n,
    flood_frames t out (by decide) n F hF, flood_frames t out (by simp [parsed]) n G hG⟩
/-- Witness. An adversary that makes `2 ^ 74` deliveries on each path, to process numbers below the cap `2 ^ 40` of the setup, meets the premises under the cap for
each process. It meets the premises of `Claim` at no counts. -/
theorem spread_met (wide : Bool) : ∃ (p : Setup) (κ : Fixed) (dec : Decoder) (enc₀ : _) (𝒜 : Adversary p), #p.Cᶜ = 8 ∧
    Each.Premises wide p κ (2 ^ 30) dec enc₀ 𝒜 (2 ^ 128) (2 ^ 74) (2 ^ 90) (2 ^ 80) 6 ∧
    (∀ k c, (𝒜 k).Calls (· matches .deliver ..) c → 2 ^ 74 ≤ c) ∧ (∀ k n, p.procs ≤ n → (𝒜 k).Calls (Move.feeds n) 0) ∧
    ∀ K enc₁ Q a F G L, ¬ Premises wide p κ K dec enc₁ 𝒜 Q a F G L := by
  obtain ⟨e, he⟩ := encodes (setup wide) toy (2 ^ 30)
  have out : Bytes × Bytes × Sig := ([], [], ⟨[], 0, fun _ => false⟩)
  obtain ⟨n, hn⟩ : ∃ n, n = 2 ^ 74 := ⟨_, rfl⟩
  refine ⟨setup wide, toy, decoder, e, fun _ => flood (· / 2 ^ 34) out n, ?_, ⟨he, coded wide, (by decide : 33 ≤ 2 ^ 20), le_rfl, by norm_num, Party.Witness.sizes, good,
    hn ▸ flood_bounded _ out (by omega) (by omega), fun _ => flood_spread out n, by norm_num [callsOf], by norm_num [movesOf], le_rfl⟩,
    fun _ c h => hn ▸ flood_all _ out (fun _ => rfl) n c h, fun _ i (hi : 2 ^ 40 ≤ i) => ?_, fun K _ Q a F G L ⟨_, _, _, _, _, _, _, b, ha, _⟩ => ?_⟩
  · have : (setup wide).Cᶜ = Iio (8 : Fin 33) := by ext j; simp [Fin.lt_def]
    rw [this, Fin.card_Iio]; rfl
  · exact (flood_calls _ out (fun m => m - i * 2 ^ 34) (fun m => by
      by_cases e : m / 2 ^ 34 = i <;> simp only [Move.feeds, e, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega) n).mono (by omega)
  · have := flood_all _ out (fun _ => rfl) n a (b fun _ => []).2.1; omega
/-- Control: `2 ^ 64` deliveries to one process pass the cap. -/
theorem spread_caps : ∃ 𝒜 : Adversary p, Bounded 𝒜 0 (2 ^ 64) (2 ^ 64) (2 ^ 64) ∧ ¬ Spread 𝒜 := by
  obtain ⟨n, hn⟩ : ∃ n, n = 2 ^ 64 := ⟨_, rfl⟩
  refine ⟨fun _ => flood (fun _ => 0) ([], [], ⟨[], 0, fun _ => false⟩) n, hn ▸ flood_bounded _ _ le_rfl le_rfl, fun h => ?_⟩
  have := flood_all _ _ (fun _ => rfl) n _ (h (fun _ => []) 0); omega
end Gyre.Party.Many.Witness
