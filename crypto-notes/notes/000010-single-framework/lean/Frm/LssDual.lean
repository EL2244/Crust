import Frm.LssParity
namespace Frm.Lss
open Classical Lean.Grind
variable {Pt R K ι : Type} [Field K]

theorem ksum_at {l : List ι} (hn : l.Nodup) {p : ι} (hp : p ∈ l) (c : K) (f : ι → K) :
    ksum l (fun k => (if k = p then c else 0) * f k) = c * f p :=
  (ksum_one hn hp fun k _ ne => by rw [if_neg ne]; grind).trans (by rw [if_pos rfl])
theorem solve_or_dual {l : List ι} (hn : l.Nodup) (d : Nat) : ∀ (one : ι → K) (mat : ι → Nat → K),
    (∃ κ : Nat → K, ∀ k ∈ l, one k + ksum (List.range d) (fun j => mat k j * κ j) = 0) ∨
    ∃ a : ι → K, ksum l (fun k => a k * one k) = 1 ∧ ∀ j, j < d → ksum l (fun k => a k * mat k j) = 0 := by
  induction d with
  | zero =>
    intro one mat
    by_cases h : ∃ p ∈ l, one p ≠ 0
    · obtain ⟨p, hp, ne⟩ := h
      exact .inr ⟨fun k => if k = p then (one p)⁻¹ else 0, by rw [ksum_at hn hp]; grind, nofun⟩
    · exact .inl ⟨fun _ => 0, fun k hk => by
        have : one k = 0 := Classical.byContradiction fun x => h ⟨k, hk, x⟩
        show one k + 0 = 0; grind⟩
  | succ d ih =>
    intro one mat
    by_cases h : ∃ p ∈ l, mat p d ≠ 0
    · obtain ⟨p, hp, ne⟩ := h
      have iv : mat p d * (mat p d)⁻¹ = 1 := Field.mul_inv_cancel ne
      generalize (mat p d)⁻¹ = u at iv
      rcases ih (fun k => one k - mat k d * u * one p) (fun k j => mat k j - mat k d * u * mat p j) with ⟨κ, x⟩ | ⟨a, x, y⟩
      · refine .inl ⟨fun j => if j = d then -(u * (one p + ksum (List.range d) fun j => mat p j * κ j)) else κ j, fun k hk => ?_⟩
        have e := x k hk
        rw [ksum_congr (g := fun j => 1 * (mat k j * κ j) + -(mat k d * u) * (mat p j * κ j)) fun _ _ => by grind, ksum_lin] at e
        dsimp only
        rw [ksum_succ, if_pos rfl, ksum_congr (g := fun j => mat k j * κ j) fun j hj => by
          rw [if_neg (Nat.ne_of_lt (List.mem_range.1 hj))]]
        grind
      · have key : ∀ f : ι → K, ksum l (fun k => (a k + if k = p then -(u * ksum l fun k => a k * mat k d) else 0) * f k) =
            ksum l fun k => a k * (f k - mat k d * u * f p) := fun f => by
          rw [ksum_congr (f := fun k => a k * (f k - mat k d * u * f p))
              (g := fun k => 1 * (a k * f k) + -(u * f p) * (a k * mat k d)) fun _ _ => by grind, ksum_lin,
            ksum_congr (g := fun k => 1 * (a k * f k) + 1 * ((if k = p then -(u * ksum l fun k => a k * mat k d) else 0) * f k))
              fun _ _ => by grind, ksum_lin, ksum_at hn hp]
          grind
        refine .inr ⟨_, (key one).trans x, fun j hj => (key (mat · j)).trans ?_⟩
        by_cases e : j = d
        · subst e
          rw [ksum_congr (g := fun _ => 0 * 0 + 0 * 0) fun _ _ => by grind, ksum_lin (f := fun _ => 0) (g := fun _ => 0)]; grind
        · exact y j (by omega)
    · have z : ∀ k ∈ l, mat k d = 0 := fun k hk => Classical.byContradiction fun x => h ⟨k, hk, x⟩
      rcases ih one mat with ⟨κ, x⟩ | ⟨a, x, y⟩
      · exact .inl ⟨κ, fun k hk => by have := x k hk; rw [ksum_succ, z k hk]; grind⟩
      · refine .inr ⟨a, x, fun j hj => ?_⟩
        by_cases e : j = d
        · subst e
          rw [ksum_congr (g := fun _ => 0 * 0 + 0 * 0) fun k hk => by rw [z k hk]; grind,
            ksum_lin (f := fun _ => 0) (g := fun _ => 0)]; grind
        · exact y j (by omega)

/-- **Privacy is the only condition on the corrupt set.** Over a field, let bad c list the rows of the corrupt members of
committee c. If these rows determine the secret in no committee, there is a sharing of 1 that vanishes on them. -/
theorem hides_of_private (S : Par Pt R K) (cor : Pt → Bool) (bad : Nat → List (Pt × R)) (hn : ∀ c, (bad c).Nodup)
    (hb : ∀ j, cor j = true → ∀ k ∈ S.rows j, (j, k) ∈ bad (S.com j)) (h : ∀ c a, ¬ S.Recovers c (bad c) a) :
    ∃ κ, ({ S with κ := κ } : Par Pt R K).Hides cor :=
  have ex : ∀ c, ∃ κ : Nat → K, ∀ b ∈ bad c, S.one c b.2 + ksum (List.range (S.dim c)) (fun j => S.mat c b.2 j * κ j) = 0 := fun c =>
    (solve_or_dual (hn c) (S.dim c) (fun b => S.one c b.2) fun b => S.mat c b.2).resolve_right fun ⟨a, x⟩ => h c a x
  ⟨fun c => choose (ex c), fun j hj k hk => choose_spec (ex (S.com j)) (j, k) (hb j hj k hk)⟩

end Frm.Lss
