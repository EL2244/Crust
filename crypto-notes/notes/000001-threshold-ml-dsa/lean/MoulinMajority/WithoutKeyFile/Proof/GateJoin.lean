import MoulinMajority.Proof.All
import MoulinMajority.Proof.CallJoinAll
import MoulinMajority.Proof.CallJoinFlag
import MoulinMajority.Proof.CallJoinTop
import MoulinMajority.Proof.LinkCountAll
import MoulinMajority.Proof.LinkKept
import MoulinMajority.Proof.LinkMachJoin
import MoulinMajority.Proof.LinkPlaceAll
import MoulinMajority.Proof.LinkStepAll
import MoulinMajority.WithoutKeyFile.Proof.Combined.Plan
import MoulinMajority.WithoutKeyFile.Proof.GatePlan
open Common Common.Hop MoulinMajority.ByteBlame MoulinMajority.ByteBlame.Road MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.WithoutKeyFile.OnBytes
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Gate
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.ByteBlame.Finding
open Common (Layer Nothing Gains onBelow)
open Moulin.Proof.Box (X)
open scoped ENNReal
variable {G : Setup} {α β : Type} {k : Kit G}

theorem bounds_map {I Q : Type} {R : Q → Type} {v : Gains} {o : Q → Bool} {A : I → Prog Q R α} (h : v.Bounds o A) (f : α → β) :
    v.Bounds o fun i => f <$> A i := by
  let L : Layer I R α I R β := ⟨Unit, Empty, Nothing, fun _ => pure (), fun i => pure (i, ()),
    fun x u => (·, u) <$> call (Sum.inl x), fun a _ => pure (f a)⟩
  have e : L.run A = fun i => f <$> A i := funext fun i => by
    show aside _ ((A i).serve L.host () >>= _) = _
    induction A i with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  have own (i) : L.Mine o (onBelow o) (A i) () 0 := by
    induction A i with
    | ret a => trivial
    | draw q k ih => exact fun b _ => ih b
    | ask x k ih =>
      by_cases hx : o x
      · simp only [Layer.Mine, hx, if_true]; exact ih
      · simp only [Layer.Mine, hx]; exact ⟨by simp [hx], fun r => (Nat.zero_sub _).symm ▸ ih r⟩
  have := (tools.passes _ _ _ _ _ _ _ _ L o o id fun x _ hx => ⟨call (Sum.inl x), rfl, fun _ => ⟨hx, le_rfl, fun _ => trivial⟩⟩).1
    ⟨()⟩ A v 0 (fun i => own i) h
  rw [e] at this
  refine (congrArg (Gains.Bounds · _ _) ?_).mp this
  simp only [Gains.under, id, mul_zero, add_zero]
theorem above_map (last : β → State G → X Bool) (f : α → β) (B : ByteAdversary G α) :
    (above k last).run (fun i => f <$> B i) = (above k fun a => last (f a)).run B := by
  unfold above
  rw [composes, composes, composes, composes]
  have e : (vault false _ β).run ((wire k β).run fun i => f <$> B i) = fun i => f <$> (vault false _ α).run ((wire k α).run B) i :=
    funext fun i => by rw [vault_run, vault_run, wire_run, wire_run, Mch.serve_map, ← Hop.via_map, map_map', map_map']
  rw [e]
  refine funext fun i => congrArg (aside _) (congrArg _ (funext fun y => ?_))
  rw [Mch.serve_map, bind_map']; rfl
theorem told_eq {bad : RunSummary G → Prop} (h : ¬ bad (account none).1) : OnBytes.told bad = fun o => ByteBlame.ends bad (account o.1.2.1) := by
  funext ⟨⟨_, o, _⟩, _⟩ s
  rcases o with _ | y
  exacts [congrArg pure (decide_eq_false fun u => h u.1).symm, rfl]

variable (k) in
def calm (bad : RunSummary G → Prop) (B : ByteAdversary G (Account G)) : ℝ :=
  (machW k fun a r τ => (Road.Met bad a (lt τ.1) ∧ ¬ Lost τ ∧ (¬ ∃ x ∈ (lg τ.1).hashes, x.1 ≠ r.1 ∧ x.2 = r.2) ∧
    ¬ ∃ x ∈ (lt τ.1).reports, Off x.2 (lt τ.1)) ∧ ¬ τ.1.2.misplaced ∧ ¬ τ.1.2.misstep).chance ((wire k _).run B)
theorem lower_any (ok : k.Ok) (B : ByteAdversary G (Account G)) {bad : RunSummary G → Prop} {v : Gains} {M : ℕ} (hv : v.Bounds ByteMove.isOra B)
    (hM : Common.Sends ByteMove.isOra B M) {x : ℝ} (t0 : calm k bad B ≤ x) : (shut k).chance ((above k (ByteBlame.ends bad)).run B) ≤ blameError G + x + slack v M := by
  obtain ⟨u, s1, -⟩ := Linking.counts G k _ (ByteBlame.ends bad) ok B v M hv hM
  have t5 := (of_machW k offs _ _).trans_eq (Linking.kept G k _ _ ok B)
  unfold above calm slack at *; rw [composes]
  generalize (wire k _).run B = D at *
  have t0' := (machW_split k (f := fun a r τ => Road.Met bad a (lt τ.1) ∧ ¬ Lost τ ∧ (¬ ∃ x ∈ (lg τ.1).hashes, x.1 ≠ r.1 ∧ x.2 = r.2) ∧
      ¬ ∃ x ∈ (lt τ.1).reports, Off x.2 (lt τ.1)) (fun a r τ h => by
    have : Lost τ ↔ τ.2 = true ∨ ¬ τ.1.1.2.1.cts.Nodup ∨ τ.1.1.2.2.Clash ∨ τ.1.2.hit = true := .rfl
    have := h.2.1; tauto) D).trans (add_le_add t0 t5)
  have c1 := Road.clashes k ok D _ _ (calls M - 2 ^ 3 * (M + 2)) u s1 (by unfold calls; omega)
  have c2 := (of_machW k offs (fun _ σ => σ.2.hit) D).trans (hit G k _ _ ok _ _ s1)
  have c4 := flag_rare k ok D _ s1
  have e1 : calls M - 2 ^ 3 * (M + 2) + 1 * (2 ^ 3 * (M + 2)) = calls M := by unfold calls; omega
  simp only [Gains.under, e1, mul_one] at c1
  have c3 : ((256 : ℝ) * (2 ^ 13 * (M + 2) : ℕ)) ^ 2 / 2 ^ 513 + (2 * (2 ^ 13 * (M + 2) : ℕ)) ^ 2 / 2 ^ 513 ≤ (calls M : ℝ) ^ 2 / 2 ^ 513 := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold calls; push_cast; nlinarith [sq_nonneg ((M : ℝ) + 2)]
  have e : ByteBlame.ends (G := G) bad = fun a s => pure (decide (Road.Met bad a s)) := funext₂ fun a s => congrArg pure (decide_eq_decide.2 .rfl)
  rw [e]
  have t1 := (joined G k _ _ ok D).trans (to_machW k (fun a s => decide (Road.Met bad a s)) (fun b σ => Log.verdict b σ.1.2) D)
  have t6 := (of_machW k offs _ D).trans (((placing G k _ _ ok D).trans (Linking.stepped G k _ _ ok D)).trans (lines keyConsistent G _ _ ok.1))
  refine t1.trans ((split_all bad D).trans ((add_le_add t0' (add_le_add t6 (add_le_add t5 (add_le_add c1 ((add_le_add c2 c4).trans c3))))).trans_eq ?_))
  ring
theorem lower_front (ok : k.Ok) {n} {A : CombinedAdversary G} {bad : RunSummary G → Prop} (h : ¬ bad (account none).1) {v : Gains} {M : ℕ}
    (hv : v.Bounds ByteMove.isOra (front k n A)) (hM : Common.Sends ByteMove.isOra (front k n A) M) {x : ℝ}
    (t0 : v.Bounds ByteMove.isOra (fronted k n A) → Common.Sends ByteMove.isOra (fronted k n A) M → calm k bad (fronted k n A) ≤ x) :
    (shut k).chance ((above k (OnBytes.told bad)).run (front k n A)) ≤ blameError G + x + slack v M := by
  have hv' : v.Bounds ByteMove.isOra (fronted k n A) := bounds_map hv _
  have hM' : Common.Sends ByteMove.isOra (fronted k n A) M := fun i => Law.calls_map.2 (hM i)
  rw [told_eq h, ← above_map (ByteBlame.ends bad) fun o : Approvals.LayerOutput G (End G) => account o.1.2.1]
  exact lower_any ok _ hv' hM' (t0 hv' hM')
theorem not_bad {g : Fix'} {bad : RunSummary G → Prop} {a : Account G} {σ : Mach G} (h : Road.Met bad a (lt σ)) (h4 : ¬ Road.Clashes g a.1.1 σ)
    (h5 : ¬ ∃ x ∈ (lt σ).reports, Off x.2 (lt σ)) (s) : ¬ Road.Bad g (a.1.1, a.2) (s, σ) := by
  rintro (u | ⟨key, u, y, my, -, e, S, K, e'⟩)
  · exact h4 u
  · obtain ⟨j, mj⟩ := h.2 y my e S key K e'; exact h5 ⟨_, mj, u⟩
end MoulinMajority.WithoutKeyFile.Gate
