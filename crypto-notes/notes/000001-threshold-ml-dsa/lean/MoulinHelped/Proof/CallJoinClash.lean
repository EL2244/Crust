import MoulinHelped.Proof.CallJoinMach
import MoulinHelped.Proof.LinkMachClash
open Common Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open Moulin.Engine (nth)
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open Common.Hop (Seen logger Apart)
variable {G : Setup} (k : Kit G)

theorem quiet_refl (s : HiddenStore G) : Quiet s s := fun _ m n => (n (List.mem_map_of_mem m)).elim
theorem hostW_ora (x : Vault G) (τ : Flagged G) (h : Vault.isOra x) : ∃ f, hostW k x τ = (·, τ) <$> f ∧ Law.Plain (fun _ => true) f 1 :=
  let ⟨f, e, u⟩ := host_ora k x τ.1 h
  ⟨f, by rw [hostW, e, Functor.map_map]; simp [quiet_refl], u⟩
theorem clashes (ok : k.Ok) (B : Linking.Above G (Account G)) (v : Gains) (N n : ℕ) (hv : v.Bounds Vault.isOra B) (sends : Common.Sends Vault.isOra B N)
    (hn : N + 2 ≤ n) : (machW k fun _ r τ => (lg τ.1).Clash ∨ ∃ x ∈ (lg τ.1).hashes, x.1 ≠ r.1 ∧ x.2 = r.2).chance B ≤
      max 0 (v.collide 1 n (1 / 2 ^ 512)) := by
  let Γ := machW k fun _ r τ => (lg τ.1).Clash ∨ ∃ x ∈ (lg τ.1).hashes, x.1 ≠ r.1 ∧ x.2 = r.2
  have profile : Γ.Profile Vault.isOra (fun _ => false) fun _ => 1 := fun x σ h =>
    let ⟨f, e, u⟩ := hostW_ora k x σ h
    ⟨lower f, (congrArg lower e).trans (lower_map ..), fun _ => weigh_lower u⟩
  have owns := tools.owns _ _ _ _ _ _ _ _ Γ Vault.isOra (onSide watch) B N sends
  have one (x : Vault G) (τ : Flagged G) (h : ¬ Vault.isOra x) : Law.Calls watch (hostW k x τ) 1 := by
    have := (calls_host k x τ.1).resolve_right h
    unfold hostW
    generalize hostM k x τ.1 = p, 1 = m at this ⊢
    induction p generalizing m with
    | ret a => trivial
    | draw p f ih => exact fun b u => ih b _ (this b u)
    | ask z f ih => exact ⟨this.1, fun y => ih y _ (this.2 y)⟩
  have own : Γ.Own Vault.isOra (onSide watch) B n := owns.2.2 (N + 2) n hn (owns.2.1 (fun _ m => m + 2) (N + 2)
    ⟨fun _ => Law.spends_of_calls (k := 0) (calls_lower fun _ _ => trivial) (Nat.zero_le _) fun _ _ l => by omega,
      fun x σ m h => Law.spends_of_calls (calls_lower (one x σ h)) (by omega) fun _ _ l => by omega,
      fun a σ m => calls_lower ⟨Nat.zero_le _, fun _ => ⟨Nat.le_add_left 1 (m + 1), fun _ => ⟨Nat.le_add_left 1 m, fun _ => trivial⟩⟩⟩⟩)
  refine le_trans ?_ ((((tools.collides _ _ _ _ Γ Vault.isOra watch B).2 v 1 n profile hv).1 _ mark _ (by positivity)
    (fun z z' y' h _ _ => mark_spread z z' y' h)).1 own |>.trans (le_max_right ..))
  refine le_of_le_of_eq ?_ (congrArg (Game.chance · B) (logged_on (laws Ora.law Cell.law) (firstW k) (hostW k) _ _ watch _)).symm
  refine on_le _ (fun _ s t => t.1 = s ∧ Covers s.1 t.2) (fun g F F' h => ?_) (fun g x s t F F' r h => ?_) (fun g a s t r => ?_) B
  · rw [fixed_map (p := Prog.serve _ _ _), avg_map]
    have first : At g (fun y => y.2.1.1.2.2.hashes = []) (firstW k) := at_map (at_map (at_map (at_any fun _ => rfl)))
    exact avg_logger g watch _ _ fun r m l' _ => h _ _ _ ⟨rfl, fun x u => by rw [first r m] at u; cases u⟩
  · obtain ⟨rfl, c⟩ := r
    by_cases hx : ∃ y u, x = .sec (.hash y) u
    · obtain ⟨y, u, rfl⟩ := hx
      refine (avg_pure ..).trans_le (le_trans (h _ _ _ ⟨rfl, fun x m => ?_⟩) (Eq.ge (avg_pure ..)))
      rcases List.mem_append.1 m with m | m
      · exact (c x m).imp fun _ u => ⟨List.mem_cons_of_mem _ u.1, u.2⟩
      · rw [List.mem_singleton.1 m]; exact ⟨_, List.mem_cons_self, rfl⟩
    · have same : At g (fun r => r.2.1.1.2.2.hashes = t.1.1.1.2.2.hashes) (hostW k x t.1) :=
        at_map (hashes_same k g ok x t.1.1 fun y u e => hx ⟨y, u, e⟩)
      split_ifs
      · rw [fixed_map (p := hostW k x t.1), avg_map]
        exact avg_le_avg fun r m => h _ _ _ ⟨rfl, fun x u => c x (same r m ▸ u)⟩
      · rw [fixed_map (p := Prog.serve _ _ _), avg_map]
        exact avg_logger g watch _ _ fun r m l' s => h _ _ _ ⟨rfl, fun x u => (c x (same r m ▸ u)).imp fun _ u => ⟨s u.1, u.2⟩⟩
  · obtain ⟨rfl, c⟩ := r
    rw [fixed_lastW]
    let x₁ := encode [label "image", pack [(true, 1536)] (ofQ (nth (Mat.app (g (.inl (.a a.1.1.rho))) fun n => (ofQ (nth a.1.1.t) n).2)))]
    let x₂ := encode (label "key" :: keyInput g a.1.1)
    let L : Seen (Two Ora.Ans Cell.Ans) := ⟨.inr (.pub (.hash x₂)), g _⟩ :: ⟨.inr (.pub (.hash x₁)), g _⟩ :: t.2
    show _ ≤ PMF.pure (@decide (¬ Apart mark L) (propDecidable _)) true
    by_cases e : (lg t.1.1).Clash ∨ ∃ x ∈ (lg t.1.1).hashes, x.1 ≠ x₂ ∧ x.2 = hashOf g "key" (keyInput g a.1.1)
    · have : ¬ Apart mark L := fun u => by
        rcases e with ⟨x, mx, y, my, ne, e⟩ | ⟨x, mx, ne, e⟩
        · obtain ⟨a, ma, ea⟩ := c x mx; obtain ⟨b, mb, eb⟩ := c y my
          have := u _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ma)) _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mb)) (ea.symm.trans (e.trans eb))
          exact ne (by simpa using this)
        · obtain ⟨a, ma, ea⟩ := c x mx
          exact ne (by simpa using u _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ma)) _ List.mem_cons_self (ea.symm.trans e))
      rw [@decide_eq_true _ (propDecidable _) this]; exact (PMF.coe_le_one ..).trans_eq (PMF.pure_apply_self _).symm
    · exact (PMF.pure_apply_of_ne _ _ fun u => e (@of_decide_eq_true _ (propDecidable _) u.symm)).trans_le zero_le
end MoulinHelped.ByteBlame.Road
