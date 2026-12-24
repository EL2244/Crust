import Rime.Proof.Identity.Game.ShakeForgeGames
import Rime.Reasons.Proof.Shake.Identity.ForgeShort
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Identity.Forging
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shell Rime.Tool Rime.Shake.Forge
open scoped ENNReal
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable (C : Whole.Coding (Tm W₀ lab σ)) (S : Coded C.L VK σ) (use : Bool) (i : HonestParty (Gm W₀ lab σ))
namespace Shown
def pHostF : (c : (Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) → Shake.Forge.Shown.Held C use →
    Prog Ground (GroundAns C) (Shown.Mid ρ (marked W₀ lab σ) σ C.L c × Shake.Forge.Shown.Held C use)
  | .inl (.inl z), s => (·, s) <$> call (Sum.inl z)
  | .inl (.inr y), s => (fun r => (r.1, s.1, r.2)) <$> Shown.moving C use y s.2
  | .inr c, s => (·, s) <$> want C S true s.1 c
theorem probe_eqF : Shown.probe C S use i true = .on (groundLaw C) (Shake.Forge.Shown.pFirst C S use) (pHostF C S use) fun f s => Shown.found C use i f s.2 := by
  unfold Shown.probe; congr 1
def lHostF (c) (s : Shake.Forge.Shown.Listed C use) : Prog Ground (GroundAns C) (Shown.Mid ρ (marked W₀ lab σ) σ C.L c × Shake.Forge.Shown.Listed C use) :=
  (fun r => (r.1, r.2, s.2.1, noteF i c s.2.2)) <$> pHostF C S use c s.1
def lLastF (f : Model.Output ρ (marked W₀ lab σ)) (s : Shake.Forge.Shown.Listed C use) : Prog Ground (GroundAns C) Bool :=
  Shown.grounded C use ((Shown.chain C use).last f s.1.2) >>= fun o => hashes C (verdictF C S s.2.1 s.2.2 (pick i o))
theorem probe_leF (Y) : (Shown.probe C S use i true).chance Y ≤
    (Game.on (groundLaw C) (Shake.Forge.Shown.lFirst C S use i) (lHostF C S use i) fun f s => Shown.found C use i f s.1.2).chance Y := by
  rw [probe_eqF]
  refine on_le _ (fun _ s t => s = t.1) (fun g F F' e => ?_) (fun g x s t F F' r e => ?_) (fun g a s t r => r ▸ le_rfl) Y
  · rw [Shake.Forge.Shown.lFirst, fixed_map, avg_map]; exact avg_le_avg fun y _ => e _ _ _ rfl
  · rw [lHostF, fixed_map, avg_map, r]; exact avg_le_avg fun y _ => e _ _ _ rfl
end Shown
variable {C S use i}
variable (G : (z : _root_.Empty ⊕ Ground) → Two Nothing (GroundAns C) z)
namespace Shown
theorem hostsF : Shake.Forge.Shown.Hosts i (fun z => G (.inr (.inl z))) (At G) (Hop.under Nothing (lHostF C S use i)) where
  hash z t := ends_second G fun _ e => ⟨e, rfl⟩
  move y t := ends_second G (Forge.Ends.map (Forge.Ends.map ((moving_post C use i.1 y t.1.2).mono fun _ h => ⟨h.1, h.2, rfl⟩)))
  want j y rnd t := ends_second G (Forge.Ends.map (Forge.Ends.map (ends_all fun o => ⟨rfl, rfl, by
    show ite _ _ _ = _ ∨ _ ∧ ite _ _ _ = _
    split_ifs with c
    · exact .inr ⟨c.1, rfl⟩
    · exact .inl rfl⟩)))
theorem host_shortF (c) (t : Shake.Forge.Shown.Listed C use) (h : Short (Shake.Forge.Shown.now t).2) :
    Forge.Ends (At G) (Hop.under Nothing (lHostF C S use i) c t) fun r => True ∧ Short (Shake.Forge.Shown.now r.2).2 := by
  rcases c with ((z | y) | w) | e
  · exact ends_second G (Forge.Ends.map (Forge.Ends.map (ends_all fun _ => ⟨trivial, h⟩)))
  · exact ends_second G (Forge.Ends.map (Forge.Ends.map ((moving_short C use y t.1.2 h).mono fun _ u => ⟨trivial, u⟩)))
  · exact ends_second G (Forge.Ends.map (Forge.Ends.map (ends_all fun _ => ⟨trivial, h⟩)))
  · exact e.elim
theorem relay_shortF (y) {n} (t : Shake.Forge.Shown.Listed C use) (h : Short (Shake.Forge.Shown.now t).2) :
    Forge.Ends (At G) ((Shown.relay C S y n).serve (Hop.under Nothing (lHostF C S use i)) t) fun r => Short (Shake.Forge.Shown.now r.2).2 :=
  (Forge.Ends.serve (ok := Any) (P := fun _ => True) (Inv := fun t : Shake.Forge.Shown.Listed C use => Short (Shake.Forge.Shown.now t).2) (host_shortF G)
    (ends_all fun _ => trivial) t h).mono fun _ u => u.2
theorem first_shortF : Forge.Ends Any (Shake.Forge.Shown.lFirst C S use i) fun y => Short (Shake.Forge.Shown.now y.2).2 := by
  refine Forge.Ends.map fun xi => ends_then (p := hashes C _) fun vks => Forge.Ends.map (Shake.Forge.Shown.ends_grounded ((Shake.Forge.Shown.first_post C use _).any.mono fun y h => ?_))
  have e : Shake.Forge.Shown.now (C := C) (use := use) ((xi, y.2), (y.1 i.1).getD (lab 0), []) = _ := h.2
  intro f m; rw [e] at m; cases m
theorem last_leF {g : (z : Ground) → GroundAns C z} {t : Shake.Forge.Shown.Listed C use} (c : Shake.Forge.Shown.Core S i (fun z => g (.inl z)) t) (sh : Short (Shake.Forge.Shown.now t).2) (f)
    (fine : Shake.Forge.Shown.Fine S i (fun z => g (.inl z)) t (f.recoveryData.certifications i.1).2) :
    fixed g (Shown.found C use i f t.1.2) true ≤ fixed g (lLastF C S use i f t) true := by
  rw [Shown.found, lLastF, fixed_map, map_true, fixed_bind, bind_true]
  refine avg_le_avg fun o m => ?_
  by_cases e : ∃ y ∈ o, y.1 = i
  · obtain ⟨y, rfl, e⟩ := e
    have w : Shake.Forge.Shown.Wins S (fun z => g (.inl z)) t y := by
      rcases (Shake.Forge.Shown.ends_grounded (Shake.Forge.Shown.last_post C use f t.1.2)).support _ m y rfl with u | ⟨n, r, u, v⟩
      · exact c.found y u e
      · refine Shake.Forge.Shown.fresh_wins c n v e fun mr a => Option.some.inj a ▸ ?_
        exact u.elim (fun u => u ▸ fine) (c.kept r)
    have l : y.2.1.1.length < 256 := (last_short C use (ok := At g) f t.1.2 sh).support _ m y rfl
    obtain ⟨s, a, b, d⟩ := w
    have p : pick i (some y) = some (y.2.1, s) := by rw [pick, Option.bind_some, if_pos e, a]; rfl
    rw [p, fixed_hashes]
    exact (Hyb.ind_le _).trans_eq (Ends.sure (p := verdictF C S t.2.1 t.2.2 (some (y.2.1, s)))
      (Forge.Ends.map (b.mono fun _ u => by simp [u, d, l]))).symm
  · rw [decide_eq_false e]; exact zero_le
theorem marker_leF (plain : ∀ vk c m s, Drawless (S.verify vk c m s)) (A) :
    (Game.on (groundLaw C) (Shake.Forge.Shown.lFirst C S use i) (lHostF C S use i) fun f s => Shown.found C use i f s.1.2).chance ((Shown.marker C S).run A) ≤
    (Game.on (groundLaw C) (Shake.Forge.Shown.lFirst C S use i) (lHostF C S use i) (lLastF C S use i)).chance ((Shown.marker C S).run A) := by
  have : ∀ z, Countable (Two Nothing (GroundAns C) z) := fun | .inl e => e.elim | .inr z => ground_countable C z
  rw [comp_on, comp_on]
  refine inv_le (V := Two Nothing (GroundAns C)) (σ := Notes ρ (marked W₀ lab σ) σ × Shake.Forge.Shown.Listed C use) _
    (fun G s => Shake.Forge.Shown.Inv S i (fun z => G (.inr (.inl z))) s.1 s.2 ∧ Short (Shake.Forge.Shown.now s.2).2) (fun G => ?_) (fun G x s v => ?_) (fun G a s v => ?_) A
  · exact (ends_second G ((Shake.Forge.Shown.first_inv i _).any.and first_shortF.any)).bind fun _ h => h
  · refine Forge.Ends.map ?_
    rcases x with z | y
    · exact ((hostsF G).hash z s.2).bind fun r h => h.2 ▸ v
    · exact ((hostsF G).relay plain y v.1).and (relay_shortF G y s.2 v.2)
  · have e : Forge.Ends (At G) (((Shown.marker C S).last a s.1).serve (Hop.under Nothing (lHostF C S use i)) s.2) fun r =>
        Shake.Forge.Shown.Fine S i (fun z => G (.inr (.inl z))) s.2 (r.1.recoveryData.certifications i.1).2 ∧ r.2 = s.2 := by
      obtain ⟨⟨vk, _ | p, l⟩, t⟩ := s
      · exact ⟨.inl (.inl rfl), rfl⟩
      · exact Forge.serve_then ((hostsF G).hashed (rec_real (i := i) plain p a.record) t) fun r h =>
          ⟨.inl (v.1.params p rfl ▸ h.1), h.2⟩
    refine le_of_eq_of_le ((congrArg (· true) (fixed_bind ..)).trans (bind_true ..))
      (le_of_le_of_eq (avg_le_avg fun r m => ?_) ((congrArg (· true) (fixed_bind ..)).trans (bind_true ..)).symm)
    obtain ⟨u, w⟩ := e.support r m
    have q (p : Prog Ground (GroundAns C) Bool) : fixed G (second p) true = fixed (fun z => G (.inr z)) p true :=
      congrArg (fun μ : PMF Bool => μ true) (Sim.fixed_via (fun _ => rfl) p)
    exact (q _).trans_le (le_of_le_of_eq (w ▸ last_leF v.1.core v.2 _ u) (q _).symm)
end Shown
end Rime.Shake.Identity.Forging
