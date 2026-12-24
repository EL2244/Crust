import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordPoints
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {β : Type} {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables}

def CertAsked (df : Bytes) (l : List Point) : Prop :=
  ∀ z, fileParts df = some z → z.2.2.length = 3309 → (Sum.inl (.h (z.2.2.take 48)) : Point) ∈ l
theorem CertAsked.grow {df : Bytes} {l l' : List Point} (h : CertAsked df l) (e : ∃ q, l' = l ++ q) : CertAsked df l' := by
  obtain ⟨q, rfl⟩ := e
  exact fun z hz len => List.mem_append_left _ (h z hz len)
theorem certServes_of {df : Bytes} {l : List Point} (h : CertAsked df l) (good : ∀ z ∈ l, ¬ Bad X z) : Words.certServes X df := by
  intro z hz len
  have := good _ (h z hz len)
  simp only [Bad, List.length_take, len, not_and] at this
  have := this (by omega)
  unfold Fips.Full
  exact not_not.1 this
theorem wpRun_certAsked (df : Bytes) (z : Hosts G × Lower k last × List Point) :
    WpRun k last X (certRead (G := G) df) z fun _ z' => CertAsked df z'.2.2 := by
  obtain ⟨d, b, l⟩ := z
  unfold certRead
  rcases e : fileParts df with _ | ⟨r, rep, c⟩
  · dsimp only; rw [wpRun_pure]; intro z hz; rw [e] at hz; cases hz
  dsimp only
  split_ifs with len
  · rw [wpRun_map, wpRun_real]
    rintro v ⟨d', b', l'⟩ hg z hz -
    obtain ⟨-, -, -, rfl⟩ := gateRun_ora hg
    rw [e] at hz; cases hz
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · rw [wpRun_pure]; intro z hz u; rw [e] at hz; cases hz; exact (len u).elim
theorem resharing_certAsked (N : ℕ) (s : St G) (h : Party G) (p : Proc G) (hp : s.procs h = some p) (f : Fault) (df new : Bytes)
    (n c : ℕ) (hpass : s.Passes k N h p (.approveResharing df new n) ∧ c < 2 ^ 64) (z : Hosts G × Lower k last × List Point) :
    WpRun k last X (St.ask k N s h (.approveResharing df new n) f c) z fun _ z' => CertAsked df z'.2.2 := by
  have h3 : St.Passes k N s h p (.approveResharing df new n) ∧ c < 2 ^ 64 ∧
      (f.fails = true → ∀ d', Public.approveResharing df new n ≠ .start d' ∧ Public.approveResharing df new n ≠ .join d') :=
    ⟨hpass.1, hpass.2, fun _ _ => ⟨nofun, nofun⟩⟩
  simp only [St.ask, hp, if_pos h3]
  rw [if_neg (fun e => e), wpRun_map]
  simp only [Proc.word]
  rw [wpRun_bind]
  exact (wpRun_certAsked df z).mono fun _ z₁ u => (wpRun_grow _ z₁).mono fun _ _ e => u.grow e
theorem joining_certAsked (N : ℕ) (s : St G) (h : Party G) (p : Proc G) (hp : s.procs h = some p) (f : Fault) (df new : Bytes)
    (n c : ℕ) (hpass : s.Passes k N h p (.approveJoining df new n) ∧ c < 2 ^ 64) (z : Hosts G × Lower k last × List Point) :
    WpRun k last X (St.ask k N s h (.approveJoining df new n) f c) z fun _ z' => CertAsked df z'.2.2 := by
  have h3 : St.Passes k N s h p (.approveJoining df new n) ∧ c < 2 ^ 64 ∧
      (f.fails = true → ∀ d', Public.approveJoining df new n ≠ .start d' ∧ Public.approveJoining df new n ≠ .join d') :=
    ⟨hpass.1, hpass.2, fun _ _ => ⟨nofun, nofun⟩⟩
  simp only [St.ask, hp, if_pos h3]
  split_ifs
  · rw [wpRun_map]; exact wpRun_certAsked df z
  rw [wpRun_map]
  simp only [Proc.word]
  rw [wpRun_bind]
  exact (wpRun_certAsked df z).mono fun _ z₁ u => (wpRun_grow _ z₁).mono fun _ _ e => u.grow e
end Refine.MoulinMajorityFull
