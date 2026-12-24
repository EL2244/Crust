import Pins.Honest
import Signer.JoinFacts
/-! A signer that shows its key loses under echo, and one that shows nothing does not. -/
namespace MlDsa.Witness
open Skel Skel.Dist Signer Orc PPf
attribute [local irreducible] Fips.verify MlDsa.hash Spec.keygen Spec.sign keygenO signO pk₀ sk₀ first Spec.Pass.sig

theorem fresh (s : Bool) {g : Nat} {M : Octets} {σ : Bytes} {w : World} (b : IsBytes σ) (k : (w.keys.getD g ([], [])).1 = pk₀) (x : w.exposed = [])
    (l : ∀ e ∈ w.log, e.2.1 = false ∧ e.2.2.1 ≠ M.nat) (v : Gives echo (Fips.verify pk₀ M.nat σ) (some true)) :
    Gives echo (won s (g, M, σ.map (.ofNat 256)) w) true := by
  have e : Octets.nat (σ.map (.ofNat 256)) = σ := by
    rw [Octets.nat, List.map_map]
    exact (List.map_congr_left fun v hv => Nat.mod_eq_of_lt (b v hv)).trans (List.map_id _)
  unfold won
  refine (Lang.hash_gives ..).bind ((Lang.hash_gives ..).bind ?_)
  dsimp only
  split
  · rfl
  · rw [if_neg, k, e]
    · exact v.bind rfl
    · rintro (h | h)
      · rw [x] at h; cases h
      · obtain ⟨⟨g', ext, m, σ'⟩, a, h⟩ := List.any_eq_true.1 h
        obtain ⟨rfl, n⟩ := l _ a
        exact n (of_decide_eq_true h).2.1
theorem spent (s : Bool) (g : Nat) (M : Octets) {w : World} (f : w.fault = false) : Gives echo (won s (g, M, []) w) false := by
  unfold won
  refine (Lang.hash_gives ..).bind ((Lang.hash_gives ..).bind ?_)
  dsimp only
  rw [if_neg (by simp [f])]
  split
  · rfl
  · exact (empty_refused ..).bind rfl
theorem last (ch) (s : Bool) (g : Nat) (M : Octets) (sk : Bytes) (w : World) {b : Bool}
    (h : Gives echo (won s (g, M, (reply (signO echo false false sk M.nat (.replicate 32 0))).1.map (.ofNat 256)) w) b) :
    (under echo (((((lift (Spec.sign false false sk M.nat (.replicate 32 0))).mapQ (·, false)).map fun l => (g, M, (reply l).1.map (.ofNat 256))).via
      (fun w c => step (telling ch c.2) w c.1) w).bind fun r => won s r.1 r.2)).E ind = ind b := by
  have m : ∀ {α : Type} (U : Orc α), ((lift U).mapQ (·, false)).via (fun w c => step (telling ch c.2) w c.1) w = U.map (·, w) := fun U => by
    induction U with
    | ret a => rfl
    | ask p k ih => rw [lift, Prog.mapQ, Prog.via]; exact congrArg (Prog.ask p) (funext ih)
    | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
  rw [Join.pvia_map, m, under_bind, under_map, under_map, gives_under (gives_sign echo ..)]
  exact gives_under h ind
theorem through {ch : Bytes → Ev} {sk : Bytes} (s : Bool) (M : Octets) {b : Bool}
    (w : ∀ l, words (.seen ((ch sk₀ :: l).map outside)) = sk ∧ reply (ch sk₀ :: l) = reply l ∧ (ch sk₀).isFault = false)
    (h : ∀ g (w : World), (w.keys.getD g ([], [])).1 = pk₀ → w.exposed = [] → (∀ e ∈ w.log, e.2.1 = false ∧ e.2.2.1 ≠ M.nat) → w.fault = false →
      Gives echo (won s (g, M, (reply (signO echo false false sk M.nat (.replicate 32 0))).1.map (.ofNat 256)) w) b)
    {c : Cmd} (hm : c ∈ [Cmd.make, .again 0, .sign 0 false false (0 :: M) fun _ => 0]) : stolen ch s (thief c M) = ind b := by
  have k : ∀ ξ : Seed, reply (keygenO echo (Problems.bytesOf ξ)) = (pk₀, sk₀) := fun ξ => spec_key (by simp [Problems.bytesOf])
  have f : ∀ ξ, (keygenO echo ξ).any (·.isFault) = false := fun ξ => ((Join.keygen_fine ξ).gives (gives_keygen echo ξ)).1.1
  have g : ∀ f (ξ : Bytes), Gives echo (telling ch f .keygen [[], [], [], ξ])
      (if f then ch (reply (keygenO echo ξ)).2 :: keygenO echo ξ else keygenO echo ξ) := fun f ξ => (gives_keygen echo ξ).map _
  have one : ∀ {F : Seed → Rat}, (∀ ξ, F ξ = ind b) → (Problems.unifT Seed).E F = ind b := fun h => by
    rw [E_congr _ h, E_const, show (Problems.unifT Seed).mass = 1 from mass_unif Problems.PF.univ_ne, Rat.one_mul]
  show (under echo _).E ind = _
  unfold thief
  rw [Prog.via, bind_assoc', step, Prog.bind, under_coin]
  refine one fun ξ => ?_
  rw [under_bind, gives_under ((g false _).map _)]
  simp only [Bool.false_eq_true, if_false, k, f, List.nil_append]
  rw [Prog.via, bind_assoc']
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  obtain rfl | rfl | rfl := hm
  · rw [step, Prog.bind, under_coin]
    refine one fun ξ' => ?_
    rw [under_bind, gives_under ((g true _).map _)]
    simp only [if_true, k, (w _).1, (w _).2.1, List.any_cons, (w []).2.2, f]
    exact last _ _ _ _ _ _ (h _ _ rfl rfl nofun rfl)
  · rw [under_bind, step]
    dsimp only [List.getElem?_cons_zero]
    rw [gives_under ((g true _).map _)]
    simp only [if_true, k, (w _).1, List.any_cons, (w []).2.2, f]
    exact last _ _ _ _ _ _ (h _ _ rfl rfl nofun rfl)
  · obtain ⟨a, r, e⟩ := List.exists_cons_of_ne_nil pk_some
    rw [under_bind, e, step]
    dsimp only [List.getElem?_cons_zero]
    have y : ∀ m r, Gives echo (telling ch true (.sign false false) [[], m, sk₀, r]) (ch sk₀ :: signO echo false false sk₀ m r) :=
      fun m r => (gives_sign echo ..).map _
    rw [gives_under ((y ..).map _)]
    dsimp only
    rw [(w _).1, List.any_cons, (w []).2.2, ((Join.sign_calm ..).gives (gives_sign echo ..)).1]
    refine last _ _ _ _ _ _ (h _ _ e.symm rfl (fun x hx => ?_) rfl)
    obtain rfl := List.mem_singleton.1 hx
    exact ⟨rfl, fun h => by simpa [Octets.nat] using congrArg List.length h⟩
theorem within (c : Cmd) (M : Octets) (f : Cmd → Nat) (k : Nat) (h : ∀ p, f (.xof p) ≤ k) :
    (thief c M).Budget (fun c => f c.1) (f .make + (f c + k * 2 ^ 17)) := by
  refine ⟨Nat.le_add_right .., fun _ => ?_⟩
  rw [Nat.add_sub_cancel_left]
  refine ⟨Nat.le_add_right .., fun a => ?_⟩
  rw [Nat.add_sub_cancel_left]
  have := Join.lift_budget h ((Join.sign_budget false false (words a) M.nat (.replicate 32 0)).mono (m := 2 ^ 17) (by decide))
  generalize k * 2 ^ 17 = n at this ⊢
  exact budget_map (Cover.budget_mapQ (c := f) (c' := fun c : Cmd × Bool => f c.1) (e := (·, false)) (fun _ => Nat.le_refl _) this) _
theorem shownKey : ∀ strong (M : Octets), M ≠ [] → ∀ c ∈ [Cmd.make, .again 0, .sign 0 false false (0 :: M) fun _ => 0], let A := thief c M
    (∀ ch ∈ [Ev.leak, .reveal, (.hash .shake256 · 0)], stolen ch strong A = 1) ∧ stolen (fun _ => .leak []) strong A = 0 ∧
    A.Budget (·.1.isXof) (2 ^ 17) ∧ A.Budget (·.1.isMake) 2 ∧ A.Budget (·.1.isSign) 1 := by
  intro s M hM c hm A
  have n : M.nat ≠ [] := fun e => hM (List.map_eq_nil_iff.1 e)
  have z : c.isXof = 0 ∧ c.isMake ≤ 1 ∧ c.isSign ≤ 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    obtain rfl | rfl | rfl := hm <;> simp [Cmd.isXof, Cmd.isMake, Cmd.isSign]
  refine ⟨fun ch hc => through (sk := sk₀) (b := true) s M (fun l => ?_) (fun g w a b c _ => ?_) hm,
    through (sk := []) (b := false) s M (fun _ => ⟨rfl, rfl, rfl⟩) (fun g w _ _ _ f => ?_) hm,
    (within c M _ 1 fun _ => Nat.le_refl _).mono (by rw [z.1]; decide), (within c M _ 0 fun _ => Nat.le_refl _).mono (by have := z.2.1; simp [Cmd.isMake] at *; omega),
    (within c M _ 0 fun _ => Nat.le_refl _).mono (by simpa [Cmd.isSign] using z.2.2)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    obtain rfl | rfl | rfl := hc <;> exact ⟨rfl, rfl, rfl⟩
  · rw [spec_signs n]; exact fresh s sig_bytes.2 a b c (verifies n)
  · rw [blank_signs n]; exact spent s g M f
end MlDsa.Witness
