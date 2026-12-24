import Rime.Reasons.Proof.Flags.Tie
import Rime.Reasons.Witness.Frame
import Rime.Witness.Flags.Base
open Rime.Model Rime.Model.Adaptive Rime.Reasons.Witness Rime.Witness Rime.Witness.Flags
noncomputable section
namespace Rime.Reasons.Flags
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Reasons.Aside
variable {ρ : Row} {W : World ρ.n}

theorem chance_eq {Φ : Face (signer ρ W)} (st : Φ.Steady) (x k least weak A) :
    chance x Φ k least weak A = Reasons.chance (reasons W) x Φ k least weak (lifted A) :=
  (tie ρ W Φ x _ (fun f s => (Model.final k least weak f s).via Φ.text) _ st).trans (by rw [lifted_map]; rfl)
theorem printed_eq {Φ : Face (signer ρ W)} (st : Φ.Steady) (x k least weak A) :
    printed x Φ k least weak A = Reasons.printed (reasons W) x Φ k least weak (lifted A) :=
  (tie ρ W Φ x _ (fun f s => (Model.final k least weak f s).via Φ.text) _ st).trans (by rw [lifted_tallied]; rfl)
theorem equal : Equal := fun ρ W =>
  have e (Φ : Face (signer ρ W)) (st : Φ.Steady) (x k least weak A) := And.intro (chance_eq st x k least weak A) (printed_eq st x k least weak A)
  ⟨Flags.steady_faces e, fun _ _ => e _ (Narrow.full_steady _)⟩
theorem each_of {P : Premise}
    (keep : ∀ ρ W (Φ : Face (signer ρ W)) (A : Player Φ (Output ρ W)) v, P Sum.isLeft A v → P Sum.isLeft (lifted A) v)
    (H : Reasons.Each P) : Each P := fun ρ hρ W C' ld y f oy m x k weak v N om ok u => by
  obtain ⟨a, b⟩ := H ρ hρ W C' ld y f oy m x k weak v N om ok u
  have s := steadies ρ W
  have n (Φ A) := (passes ρ W Φ (Output ρ W) A).2.1 N
  refine ⟨fun A p c => ?_, fun w hw => ⟨fun whole A p c => ?_, fun A p c => ?_, fun A p c => ?_⟩⟩
  · exact (chance_eq s.1 ..).trans_le (a _ (keep _ _ _ A v p) (n _ A c))
  · exact (chance_eq ((s.2 w hw.masked).1 whole) ..).trans_le ((b w hw.masked).1 whole _ (keep _ _ _ A v p) (n _ A c))
  · have e := (b w hw.masked).2.1 _ (keep _ _ _ A v p) (n _ A c)
    exact ⟨(chance_eq (s.2 w hw.masked).2 ..).trans_le e.1, (chance_eq (s.2 w hw.masked).2 ..).trans_le e.2⟩
  · exact (chance_eq (Narrow.full_steady _) ..).trans_le ((b w hw.masked).2.2 _ (keep _ _ _ A v p) (n _ A c))
theorem three_of (H : Three Reasons.Each) : Three Each :=
  ⟨each_of (fun ρ W Φ A v p => ⟨p.1, (passes ρ W Φ _ A).1 v p.2⟩) H.1,
    each_of (fun ρ W Φ A _ ⟨q, e, c⟩ => ⟨q, e, (passes ρ W Φ _ A).2.2 q c⟩) H.2.1,
    each_of (fun ρ W Φ _ _ ⟨F, q, d, h, e, a, c⟩ => let ⟨_, s₀, host, fin, _, _, b⟩ := lifts ρ W Φ; let b := b F q d h c
      ⟨⟨F.S, F.start, fun i => Hosted.tree host fin (F.tree i) s₀⟩, q, d, h, e, a ▸ b.1.symm, b.2.1⟩) H.2.2⟩
theorem printed_of (H : Reasons.Printed) : Printed := fun ρ hρ W C' ld y f oy m x k weak N om ok u w hw A d c =>
  (printed_eq ((steadies ρ W).2 w hw.masked).2 ..).trans_le
    (H ρ hρ W C' ld y f oy m x k weak N om ok u w hw.masked _ d ((passes ρ W _ _ A).2.1 N c))
theorem closed_of (H : Reasons.Closed) : Closed := fun ρ h W C' ld f cap m x k weak q N w A om ok u hw c n => by
  have st := ((steadies ρ W).2 w hw.masked).2
  have p := passes ρ W _ _ A
  simp only [chance_eq st]
  exact H ρ h W C' ld f cap m x k weak q N w _ om ok u hw.masked (p.2.2 q c) (p.2.1 N n)
section
open Rime.Witness Rime.Witness.Flags Rime.Live
theorem met_toy (hρ : Rowed ρ) {C : Finset (Fin ρ.n)} {h : Fin ρ.n} (hh : h ∉ C) (Φ : Face (signer ρ (W0 C h))) (g)
    (fo : Witness.Follows Φ (τ0 C h) g) (st : Φ.Steady) (x : Tests) (least weak) : ∃ (F : Flags.Foe Φ) (N : ℕ),
    F.Caps Sum.isLeft 1 1 1 0 ∧ Sends Sum.isLeft F.shadow N ∧ Sends Sum.isLeft (fun i => (F.tree i).skel) N ∧
    (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧ 0 < Model.Flags.chance x Φ (counts ρ) least weak F.shadow ∧
    0 < Model.Flags.printed x Φ (counts ρ) least weak F.shadow := by
  obtain ⟨y, d⟩ := encoded false zero_small (η := fun _ => false) (by simp)
  obtain ⟨o, a, c⟩ := fo.call
  obtain ⟨go, t⟩ := face_goes (x := x) (K := fun _ => empty) (L := []) hρ fo (.nil _)
  have won (n) (q : n ≤ 1) : 0 < (Model.Flags.game x Φ (counts ρ) least weak).chance fun _ => .ask (.inl o) fun _ =>
      (fun _ => (out C h false y, n)) <$> script (Flags.sent Φ ((Witness.keyPlay C h (Sign.M.F ρ) ++ []).flatMap (expand none))) := by
    refine ends_after none st fo.support (fo.first _ first_path) go _
      (fun f s => (Model.final (counts ρ) least weak f s).via Φ.text) ?_ c
    rw [final_eq]
    refine t _ _ _ _ _ plain_zero (tested_path d zero_small ?_ (Witness.within hh least (by simp) (by simp) (by simp)) q)
    cases weak
    · rintro ⟨_, _, _, ⟨_, _, m⟩, -⟩; cases m
    · intro _ _ _ m; cases m
  generalize (Witness.keyPlay C h (Sign.M.F ρ) ++ []).flatMap (expand none) = l at won
  let p : Prog (Φ.O ⊕ Move ρ (W0 C h)) (Model.Flags.Replies Φ) _ := (fun _ => out C h false y) <$> script (Flags.sent Φ l)
  have e : (layered (.inl o) p : Flags.Foe Φ).shadow = fun _ => .ask (.inl o) fun _ => p := funext (layered_shadow _ p)
  have z : Law.Calls Sum.isLeft p 0 := script_quiet l _
  refine ⟨layered (.inl o) p, (Flags.sent Φ l).length,
    ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ z⟩⟩,
    fun i => e ▸ ⟨Nat.zero_le _, fun _ => script_calls _ _ _⟩,
    fun _ => (after_caps _ (fun _ => True) (script_calls _ _ _)).skel, fun i => e ▸ ⟨le_rfl, fun _ => z⟩, ?_, ?_⟩
  · rw [Model.Flags.chance, e, (after_call o l _).1]; exact won 0 (Nat.zero_le _)
  · rw [Model.Flags.printed, e, (after_call o l _).2]; exact won 1 le_rfl
end
theorem met : Met := Witness.each_of fun ρ hρ C h _ hh Φ g st fo _ x => by
  obtain ⟨w, hw⟩ := wired (C := C) (h := h)
  refine ⟨⟨⟨2, _, w.vk, w.ek, w.ct, w.attempts⟩, ⟨hw.1.vk, hw.1.ek, hw.1.ct, hw.1.vkLen, hw.1.ekLen⟩, hw.2.1, rfl⟩, capped_toy C h,
    hedged_toy C h, fun least weak => ?_⟩
  obtain ⟨A, N, caps, n, sk, one, c₁, c₂⟩ := met_toy hρ hh Φ g fo st x least weak
  obtain ⟨F, caps', e, sk'⟩ := foe_dropping (Option Why) A caps
  have one' (i) : Law.Calls Sum.isLeft (F.shadow i) 1 := e ▸ calls_dropping (c := id) (one i)
  have e' : F.shadow = forget A.shadow := e.trans (forget_eq _).symm
  obtain ⟨g₁, g₂⟩ := forgets ρ _ Φ x (counts ρ) least weak A.shadow st
  exact ⟨F, N, caps', fun i => e ▸ calls_dropping (c := not) (n i), sk' N sk, one', ⟨pos_counted 1, (tools.meets _ _ _ _ _).1 _ 1 one'⟩,
    e' ▸ c₁.trans_eq g₁.symm, e' ▸ c₂.trans_eq g₂.symm⟩
theorem claims_of (H : Reasons.Claims) : Claims :=
  ⟨tie, equal, passes, forgets, three_of H.2.2.2.2.2.2.1, printed_of H.2.2.2.2.2.2.2.1, closed_of H.2.2.2.2.2.2.2.2, hosts, lifts, met⟩
end Rime.Reasons.Flags
