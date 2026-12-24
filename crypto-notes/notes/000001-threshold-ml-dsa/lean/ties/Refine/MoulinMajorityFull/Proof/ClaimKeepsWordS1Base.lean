import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordPath
import Refine.MoulinMajorityFull.Proof.KeyShareMath
import Refine.MoulinMajorityFull.Proof.PartyQ
import Refine.MoulinMajorityFull.Proof.RelayLayer
open Refine.MoulinMajorityFull.Words MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {B W : Type}

def restartOf (k : Kit G) (d : Hosts G) (h : Party G) : Hosts G := { d with
  grants := d.grants.filter (·.host ≠ h), approved := d.approved.filter (·.1 ≠ h)
  traces := d.traces.map fun τ => { τ with live := τ.live && k.host τ.party ≠ h } }
def spawnProc (ro hedge : Bytes) (c : ℕ) : Proc G := ⟨processNumber, ro, hedge, c, 0, false, 0, [], [], [], [], [], 0⟩
def St.spawned (s : St G) (h : Party G) (ro hedge : Bytes) (c : ℕ) : St G :=
  { s.put h (spawnProc ro hedge c) with made := s.made + 1 }
def St.Spawns (k : Kit G) (s : St G) (h : Party G) (ro hedge : Bytes) (c : ℕ) : Prop :=
  k.host h = h ∧ (∃ x ∈ s.committees, x.2.1 = ro) ∧ hedge.length = 64 ∧ c < 2 ^ 64 ∧ KeysOk k ro

theorem relay_spawnAt (k : Kit G) (N : ℕ) (X : Tables) (s : St G) (d : Hosts G) (h : Party G) (ro hedge : Bytes) (c : ℕ)
    (f : Fault) : WpD k X (St.host k N (.spawn h ro hedge c f) s) d fun r d' =>
      (s.Spawns k h ro hedge c → r = (true, s.spawned h ro hedge c) ∧ d' = restartOf k d h) ∧
      (¬ s.Spawns k h ro hedge c → r = (false, s) ∧ d' = d) := by
  simp only [St.host]
  split_ifs with hc
  · rw [wpD_map, wpD_saying]
    simp only [OperatorCall.answer, wpR_modify]
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun u => absurd hc u⟩
  · rw [wpD_pure]
    exact ⟨fun u => absurd u hc, fun _ => ⟨rfl, rfl⟩⟩

theorem laid_short (hG : G.Ok) {ρ : ℕ} {d : Bytes} (hL : Laid G ρ d) : d.length ≤ Aeneas.Std.Usize.max := by
  have h1 := card_on_le hG ρ
  have h2 := hL.2.1
  have h3 : 4294967295 ≤ Aeneas.Std.Usize.max := by scalar_tac
  omega
def freshHost (seed : Dig) (hedge : Bytes) (c : ℕ) (box : Box) : Host :=
  ⟨seed, hedge, c, box.tape, if box.fault.fails then 0 else 3, true, box.disk, box.faults⟩
theorem first_spawn (X : Tables) (seed : Dig) {hedge ro : Bytes} {c : ℕ} (box : Box) (hc : c < 2 ^ 64)
    (hl : ro.length ≤ Aeneas.Std.Usize.max) (hh : hedge.length = 64) :
    SignerQ.first (B := B) (W := W) X (List.ofFn seed) hedge ro c box =
      .ok (if committeeTakes X ro then some (SignerQ.fresh X (freshHost seed hedge c box) ro) else none) := by
  have hs : (fun i : Fin 64 => (List.ofFn seed).getD i.val 0) = seed := Rust.fix_ofFn seed
  unfold SignerQ.first
  rw [if_neg (not_not.2 hc), if_neg (not_not.2 hl)]
  by_cases ht : committeeTakes X ro
  · rw [if_neg (not_not.2 ht), if_pos ⟨by simp, hh⟩, if_pos ht, hs]; rfl
  · rw [if_pos ht, if_neg ht]
theorem takes_iff (k : Kit G) (r : Rest) (d : Drawn) (ro : Bytes) : committeeTakes (Tables.of k r d) ro ↔ KeysOk k ro := by
  simp [committeeTakes, KeysOk, Tables.of]

theorem spend_grants (L : Ledger G) (h : Party G) (p : ℕ) (joins : Bool) (nm new : Bytes) :
    ∀ x ∈ (L.spend h p joins nm new).grants, x ∈ L.grants := by
  intro x hx
  unfold Ledger.spend at hx
  split at hx
  · exact List.mem_of_mem_erase hx
  · exact hx
theorem step_grants (X : Tables) (L : Ledger G) (e : Logged G) :
    ∀ x ∈ (Ledger.step X L e).grants, x ∈ L.grants ∨ x.2.1 = e.proc := by
  intro x hx
  have rep : ∀ n (y : Party G × ℕ × Grant'), y.2.1 = e.proc → x ∈ List.replicate n y ++ L.grants → x ∈ L.grants ∨ x.2.1 = e.proc :=
    fun n y hy u => (List.mem_append.1 u).elim (fun v => Or.inr (by rw [List.eq_of_mem_replicate v, hy])) Or.inl
  unfold Ledger.step at hx
  cases hc : e.call with
  | approveKey =>
    simp only [hc] at hx
    split_ifs at hx
    · rcases List.mem_cons.1 hx with rfl | u
      · exact Or.inr rfl
      · exact Or.inl (List.mem_filter.1 u).1
    · exact Or.inl hx
  | approveResharing f new n =>
    simp only [hc] at hx
    split at hx
    · exact rep n _ rfl hx
    · exact Or.inl hx
  | approveJoining f new n =>
    simp only [hc] at hx
    split at hx
    · exact rep n _ rfl hx
    · exact Or.inl hx
  | start d =>
    simp only [hc] at hx
    split at hx
    · split_ifs at hx
      · have u := spend_grants _ _ _ _ _ _ x hx; exact Or.inl u
      · have u := spend_grants _ _ _ _ _ _ x hx; exact Or.inl u
      · exact Or.inl hx
    · exact Or.inl hx
  | join d =>
    simp only [hc] at hx
    split at hx
    · have u := spend_grants _ _ _ _ _ _ x hx; exact Or.inl u
    · exact Or.inl hx
  | openSigning b o =>
    simp only [hc] at hx
    split at hx
    · split at hx <;> split_ifs at hx <;> exact Or.inl hx
    · exact Or.inl hx
  | approve f c y => simp only [hc] at hx; split at hx <;> exact Or.inl hx
  | vouch rb => simp only [hc] at hx; split at hx <;> exact Or.inl hx
  | withdraw c y => simp only [hc] at hx; split_ifs at hx <;> exact Or.inl hx
  | _ => simp only [hc] at hx; exact Or.inl hx
theorem grants_numbered {P : Program G} {X : Tables} (w : World P X) : ∀ x ∈ w.ledger.grants, ∃ e ∈ w.log, x.2.1 = e.proc := by
  unfold World.ledger
  induction w.log with
  | nil => intro x hx; cases hx
  | cons e l ih =>
    intro x hx
    rw [List.reverse_cons, List.foldl_append] at hx
    rcases step_grants X _ e x hx with u | u
    · obtain ⟨e', he', v⟩ := ih x u; exact ⟨e', List.mem_cons_of_mem _ he', v⟩
    · exact ⟨e, List.mem_cons_self, u⟩
end Refine.MoulinMajorityFull
