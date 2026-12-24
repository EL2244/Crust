import Rime.Proof.Shake.Forge
import Rime.Reasons.Proof.Shake.ForgeInto
import Rime.Reasons.Proof.Shake.ForgeStep
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Shake.Forge
open Rime.Reasons (secrets)
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool
variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable {C : Whole.Coding (Tm W₀ lab σ)} {S : Coded C.L VK σ} {use : Bool} (i : HonestParty (Gm W₀ lab σ))
namespace Shown
theorem ends_grounded {ok} {p : Prog _ (Two (Signing (marks lab σ) (HonestParty (Gm W₀ lab σ))) (Shown.chain C use).V) α} {P : α → Prop}
    (h : Ends (onLeft Marking) p P) : Ends ok (Shown.grounded C use p) P :=
  (h.via (ok' := Any) fun | .inl _ => rfl | .inr _ => ends_all fun _ => trivial).viaAny
end Shown
variable (G : (z : _root_.Empty ⊕ Ground) → Two Nothing (GroundAns C) z)
namespace Shown
theorem hosts_listed : Hosts i (fun z => G (.inr (.inl z))) (At G) (Hop.under Nothing (lHost C S use i)) where
  hash z t := ends_second G fun _ e => ⟨e, rfl⟩
  move y t := ends_second G (Ends.map (Ends.map (ends_grounded ((move_post C use i.1 y t.1.2).mono fun _ h => ⟨h.1, h.2, rfl⟩))))
  want j y rnd t := ends_second G (Ends.map (Ends.map (ends_all fun o => ⟨rfl, rfl, by
    show ite _ _ _ = _ ∨ _ ∧ ite _ _ _ = _
    split_ifs with c
    · exact .inr ⟨c.1, rfl⟩
    · exact .inl rfl⟩)))
theorem first_inv (g) : Ends Any (lFirst C S use i) fun y => Inv S i g ⟨y.1, none, []⟩ y.2 := by
  refine Ends.map fun xi => ends_then (p := hashes C _) fun vks => Ends.map (ends_grounded ((first_post C use _).any.mono fun y h => ?_))
  have e : now (C := C) (use := use) ((xi, y.2), (y.1 i.1).getD (lab 0), []) = _ := h.2
  refine ⟨⟨fun _ => nofun, fun f m => ?_, fun r m => ?_⟩, by rw [e]; rfl, ?_, nofun, nofun⟩
  · rw [e] at m; cases m
  · rw [e] at m; cases m
  · show y.1 i.1 = some ((y.1 i.1).getD _)
    rw [h.1, show (Shell.begin (T := Tm W₀ lab σ) fun j => vks j.1).1 i.1 = some (vks i.1) from dif_pos i.2]; rfl
theorem last_le {g : (z : Ground) → GroundAns C z} {t : Listed C use} (c : Core S i (fun z => g (.inl z)) t) (f)
    (fine : Fine S i (fun z => g (.inl z)) t (f.recoveryData.certifications i.1).2) :
    fixed g (Shown.found C use i f t.1.2) true ≤ fixed g (lLast C S use i f t) true := by
  rw [Shown.found, lLast, fixed_map, map_true, fixed_bind, bind_true]
  refine avg_le_avg fun o m => ?_
  by_cases e : ∃ y ∈ o, y.1 = i
  · obtain ⟨y, rfl, e⟩ := e
    have w : Wins S (fun z => g (.inl z)) t y := by
      rcases (ends_grounded (last_post C use f t.1.2)).support _ m y rfl with u | ⟨n, r, u, v⟩
      · exact c.found y u e
      · refine fresh_wins c n v e fun mr a => Option.some.inj a ▸ ?_
        exact u.elim (fun u => u ▸ fine) (c.kept r)
    obtain ⟨s, a, b, d⟩ := w
    have p : pick i (some y) = some (y.2.1, s) := by rw [pick, Option.bind_some, if_pos e, a]; rfl
    rw [p, fixed_hashes]
    exact (Hyb.ind_le _).trans_eq (Ends.sure (p := verdict C S t.2.1 t.2.2 (some (y.2.1, s)))
      (Ends.map (b.mono fun _ u => by simp [u, d]))).symm
  · rw [decide_eq_false e]; exact zero_le
theorem marker_le (plain : ∀ vk c m s, Drawless (S.verify vk c m s)) (A) :
    (Game.on (groundLaw C) (lFirst C S use i) (lHost C S use i) fun f s => Shown.found C use i f s.1.2).chance ((Shown.marker C S).run A) ≤
    (Game.on (groundLaw C) (lFirst C S use i) (lHost C S use i) (lLast C S use i)).chance ((Shown.marker C S).run A) := by
  have : ∀ z, Countable (Two Nothing (GroundAns C) z) := fun | .inl e => e.elim | .inr z => ground_countable C z
  rw [comp_on, comp_on]
  refine inv_le (V := Two Nothing (GroundAns C)) (σ := Notes ρ (marked W₀ lab σ) σ × Listed C use) _ (fun G s => Inv S i (fun z => G (.inr (.inl z))) s.1 s.2)
    (fun G => ?_) (fun G x s v => ?_) (fun G a s v => ?_) A
  · exact (ends_second G (first_inv i _).any).bind fun _ h => h
  · refine Ends.map ?_
    rcases x with z | y
    · exact ((hosts_listed i G).hash z s.2).bind fun r h => h.2 ▸ v
    · exact (hosts_listed i G).relay plain y v
  · have e : Ends (At G) (((Shown.marker C S).last a s.1).serve (Hop.under Nothing (lHost C S use i)) s.2) fun r =>
        Fine S i (fun z => G (.inr (.inl z))) s.2 (r.1.recoveryData.certifications i.1).2 ∧ r.2 = s.2 := by
      obtain ⟨⟨vk, _ | p, l⟩, t⟩ := s
      · exact ⟨.inl (.inl rfl), rfl⟩
      · exact serve_then ((hosts_listed i G).hashed (rec_real (i := i) plain p a.record) t) fun r h =>
          ⟨.inl (v.params p rfl ▸ h.1), h.2⟩
    refine le_of_eq_of_le ((congrArg (· true) (fixed_bind ..)).trans (bind_true ..))
      (le_of_le_of_eq (avg_le_avg fun r m => ?_) ((congrArg (· true) (fixed_bind ..)).trans (bind_true ..)).symm)
    obtain ⟨u, w⟩ := e.support r m
    have q (p : Prog Ground (GroundAns C) Bool) : fixed G (second p) true = fixed (fun z => G (.inr z)) p true :=
      congrArg (fun μ : PMF Bool => μ true) (Sim.fixed_via (fun _ => rfl) p)
    exact (q _).trans_le (le_of_le_of_eq (w ▸ last_le i v.core _ u) (q _).symm)
end Shown
end Rime.Shake.Forge
namespace Rime.Shake
namespace Shown
theorem forges_le : Shake.Plan.Shown.Forges := fun _ _ _ _ _ _ _ S _ _ ok use i A =>
  (Shake.Forge.Shown.probe_le _ S use i _).trans ((Shake.Forge.Shown.marker_le i ok.plain.2.2 A).trans (Shake.Forge.Shown.listed_le use i ok.plain.1 _))
end Shown
end Rime.Shake
