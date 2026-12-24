import Rime.Proof.HashBytes.Join
import Rime.Proof.Shake.Relabel
import Rime.Proof.Shake.Spec
noncomputable section
namespace Rime.Shake
open Classical Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Encoding
theorem hosts : Host := ⟨fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
def padding (a : ℕ) (h : 32 ≤ a) : Key ↪ B a := ⟨fun x k => if c : k.val < 32 then x ⟨k, c⟩ else 0, fun x y e => funext fun k => by
  simpa using congrFun e ⟨k, k.2.trans_le h⟩⟩
def toy (L a : ℕ) : Coded L (B a) Wide.Stream where
  key xi := .ask (.inr (B.bytes xi)) fun o => .ret fun k => Whole.stream o k
  sign _ c m _ := .ask (.inl (c ++ m)) fun o => .ret (some o)
  verify _ c m s := .ask (.inl (c ++ m)) fun o => .ret (decide (s = o))
theorem toy_ok (L a : ℕ) : (toy L a).Ok 1 :=
  ⟨⟨fun _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩,
    ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun xi => ⟨by simp [long, B.bytes], fun _ => trivial⟩⟩
theorem shows_padding (a : ℕ) (h : 32 ≤ a) : Shows B.bytes (padding a h) := fun _ => funext fun i =>
  (seedOf_bytes _ i (i.2.trans_le h)).trans (dif_pos i.2)
theorem met_at (a b : ℕ) (ha : a = 2592) (hb : b = 1568) : Met := fun ρ h => by
  have z : 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ True := (by decide +kernel : ∀ ρ ∈ allowed, 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ True) ρ h
  obtain ⟨C', ld, f⟩ := Whole.fit_at (Masked.setting ρ (strings _ (by omega) a b)) z.2.1 z.1 rfl rfl fun _ _ _ _ => rfl
  exact ⟨strings _ (by omega) a b, B a, Wide.Stream, padding a (by omega),
    ⟨1, "rime/masked-65/", B.bytes (n := a), B.bytes (n := b), B.bytes (n := b), none⟩, toy _ a, 1, C', ld,
    ⟨⟨bytes_injective a, bytes_injective b, bytes_injective b, fun x => (bytes_length (n := a) x).trans ha,
      fun x => (bytes_length (n := b) x).trans hb⟩, fun x => (bytes_length (n := b) x).trans hb, .inl rfl⟩, ⟨toy_ok _ a, shows_padding a _⟩,
    ⟨f.honest, f.sub, f.lead, f.small, fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl⟩,
    fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem met : Met := met_at _ _ rfl rfl
end Rime.Shake
