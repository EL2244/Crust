import Block.Refused.Statement
import Block.Proof.Core.All
import Block.Proof.Second.Top
import Block.Proof.Quantum.Top
import Block.Proof.Wide
import Common.Threshold.Refused.Proof.Bearing
/-! # The steps to the core read only that the key was born -/
noncomputable section
namespace Block.Middle
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {g : Table} {Q : Caps} {bad : ℕ → Prop}
def winsBorn (g : Table) (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ)) : ENNReal :=
  fixed g ((model g Q).game C ((model g Q).bearing.unanswered 4) fun x => (A x).via (toMiddle g Q)) True
theorem firstBorn (g Q C A) :
    fixed g ((Block.model Q).game C ((Block.model Q).bearing.unanswered 4) A) True ≤ winsBorn g Q C A := by
  let w : Log (middle g Q) := ⟨(), C.toList.map .corrupt⟩
  have start (s : Pair) : (⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩ : Config (scheme Q)) =
      upConfig w.Corrupt ⟨w, fun _ => .init, (.empty, ⟨s, default, default, 0⟩), .init _⟩ := by
    simp only [upConfig, upLog, w, List.map_map, upMachine, Prep.empty, Set.mem_empty_iff_false, if_false]; rfl
  have H (s : Pair) : Holds w.Corrupt ⟨w, fun _ => .init, (.empty, ⟨s, default, default, 0⟩), .init _⟩ :=
    ⟨rfl, ⟨nofun, nofun, nofun⟩, ⟨nofun, nofun, nofun⟩, fun _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩
  refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _
  refine (congrArg (· True) ((fixed_bind' ..).trans (congrArg (PMF.bind · _) ((congrArg (fun c => fixed g (Prog.serve _ _ c))
    (start s)).trans (run_up _ (H s)))))).trans_le ?_
  rw [PMF.bind_map]
  refine le_of_le_of_eq (ENNReal.tsum_le_tsum fun r => mul_le_mul_right ?_ _) (congrArg (· True) (fixed_bind' ..).symm)
  simp only [comp_apply, Model.unanswered, Model.forged, Model.valid, bind, pure, fixed_bind', fixed, PMF.bind_bind, PMF.pure_bind]
  refine ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (ENNReal.tsum_le_tsum fun ok => mul_le_mul_right ?_ _) _
  simp only [PMF.pure_apply]
  split_ifs with p q
  · rfl
  · have := of_eq_true p.symm
    exact absurd (eq_true ⟨⟨this.1.1, (agree r.2.log).protects ⟨rfl, rfl⟩ this.1.2⟩, (agree r.2.log).new ⟨rfl, rfl⟩ this.2⟩).symm q
  all_goals exact zero_le
end Block.Middle
namespace Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {g : Table} {Q : Caps}
theorem secondBorn (g Q C A) (hQ : Q.names = 1) : winsBorn g Q C A ≤ fixed g ((Core.game Q).play (toCore Q C A)) true := by
  unfold winsBorn Core.game
  rw [Hop.play_on]
  refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _
  suffices ∀ p : Prog (Move (scheme Q)) Move.Reply (Forgery τ), fixed g ((p.via (toMiddle g Q)).serve (model g Q).answer
      ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨s, default, default, 0⟩), .init _⟩ >>= fun r => (model g Q).bearing.unanswered 4 r.1 r.2) True ≤
    fixed g (((fun r : Forgery τ × _ => (r.1.msg, r.1.sig)) <$> (p.via (toShadow Q)).serve (capped (shadow Q) Q).answer (start Q C s).1).serve
      (Core.answer Q) (start Q C s).2 >>= fun r => Core.wins r.1 r.2.1) true from this _
  intro p
  obtain ⟨a, b⟩ := match_run (g := g) hQ p (fine_start (Q := Q) C s)
  have e : (start Q C s).mid g = ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨s, default, default, 0⟩), .init _⟩ := by
    simp only [Both.mid, start, down, List.map_map]; rfl
  rw [e] at a
  rw [fix_bind, ← a, fix_bind, PMF.bind_map]
  change _ ≤ ((srv g Q _ _).bind _) true
  rw [srv_map, PMF.bind_map]
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases c : srv g Q ((p.via (toShadow Q)).serve (capped (shadow Q) Q).answer (start Q C s).1) (start Q C s).2 r = 0
  · simp only [c, zero_mul, le_refl]
  refine mul_le_mul_right ?_ _
  have F := b r c
  by_cases ok : (down g r.1.2.log).Born r.1.1.origin ∧ (model g Q).New (down g r.1.2.log) (down g r.1.2.log).Answered true 4 r.1.1
  · obtain ⟨key, new⟩ := fresh_of F.log F.inv ok.1 ok.2
    simp only [comp_apply, Model.unanswered, Model.forged, Model.valid, Core.wins, show r.2.1.key = _ from key, Option.elim, fix_bind, fix_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _) _
    simp only [PMF.pure_apply]
    split_ifs with x y
    · rfl
    · exact absurd (decide_eq_true ⟨(of_eq_true x.symm).1.1, new⟩).symm y
    all_goals exact zero_le
  · simp only [comp_apply, Model.unanswered, Model.forged, Model.valid, fix_bind, fix_pure, PMF.bind_bind, PMF.pure_bind]
    refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun v => mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun u =>
      mul_eq_zero_of_right _ ?_)) zero_le
    exact (PMF.pure_apply ..).trans (if_neg fun x => ok ⟨(of_eq_true x.symm).1.2.1, Common.Threshold.Refused.Proof.new_bearing.1 (of_eq_true x.symm).2⟩)
end Block.Middle.OnCore
namespace Block.Refused.Proof
open Common Common.Threshold Moulin Classical
open MoulinTracked.Signer (Kit Loss Holds bound toLattices toForgery lines18)
theorem toCore_le [Kit] (Q C A) (hQ : Q.names = 1) : forgery Q C A ≤ (Core.game Q).chance (toCore Q C A) := by
  have (z : IdealSigner.Oracle) : Countable z.Answer := by cases z <;> infer_instance
  let p := (model Q).game C ((model Q).bearing.unanswered 4) A
  have flip {P : PMF Prop} : (P.map fun x => decide x) true = P True := by
    rw [PMF.map_apply]
    exact (tsum_eq_single True fun x n => if_neg fun (e : true = decide x) => n (eq_true (of_decide_eq_true e.symm))).trans (by simp)
  have h := Hop.lazy_le IdealSigner.Oracle.law ((fun x => decide x) <$> p) ((Core.game Q).play (toCore Q C A)) (pure false) 1 0 fun g => by
    rw [Middle.OnCore.fix_map, flip, one_mul, add_zero]
    exact ((Middle.firstBorn g Q C A).trans (Middle.OnCore.secondBorn g Q C A hQ)).trans le_self_add
  have m : lazy IdealSigner.Oracle.law ((fun x => decide x) <$> p) (fun _ => none) =
      (lazy IdealSigner.Oracle.law p fun _ => none).map fun x => decide x := by rw [← Env.law_random, ← Env.law_random, Env.law_map]
  have z : lazy IdealSigner.Oracle.law (pure false : Prog _ _ Bool) (fun _ => none) true = 0 := by
    show PMF.pure false true = 0
    simp
  rw [m, flip, z, one_mul, add_zero, add_zero] at h
  rw [Hop.chance_law _ _ rfl, forgery, Model.adv, Env.Pr, Env.law_random]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) h
theorem online : Online := fun Q C A => ⟨(((Common.Threshold.Refused.Proof.bearingPlain _ _ _ _ (model Q)).2.2.2 _ C 4).1 A).2.1, fun h =>
  ⟨toCore_le Q C A h, (toCore_le Q C A h).trans (Core.simulated Q _)⟩⟩
theorem secure [Kit] {N : ℕ} {l : Loss} (ideal : Holds (MoulinTracked.Signer.Within N) fun _ => l) : Secure N l := by
  rintro Q C A α n M hb ha ⟨h1, a1, a2, calls, sends, room⟩
  obtain ⟨c, s⟩ := counted Q C A n M calls sends
  obtain ⟨f, t, m⟩ := (ideal Q.signer α ⟨hb, ha⟩ a1 a2).1 _ _ _ c s (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + 462 * M : ℕ) : ℝ) + ((64 * (48 * M + 2) : ℕ) : ℝ) = hashed n M := by
    unfold hashed; push_cast; ring
  simp only [Gains.counted, e, mul_one_div] at f m
  have o := ((online Q C A).2 h1).2
  have r : Q.signer.resharings = Q.resharings := rfl
  rw [r] at f t
  unfold Caps.extra reduction
  exact ⟨by linarith, by linarith⟩
open Block.Quantum in
theorem quantumSecure [Kit] {N : ℕ} {l : Loss} (ideal : Holds (MoulinTracked.Signer.Within N) fun _ => l) : QuantumSecure N l := by
  rintro Q C 𝒜 α q d h M hc ⟨h1, a1, a2, counts, room⟩
  obtain ⟨f, t, m⟩ := (ideal Q.signer α hc a1 a2).2 _ _ _ _ _ (circuit_caps C counts) (circuit_sends C counts) (by omega)
  have o := ((online Q C 𝒜.shadow).2 h1).2
  rw [show Core.simulator Q (toCore Q C 𝒜.shadow) = reduction Q C 𝒜.shadow from rfl,
    MoulinUnaided.Quantum.chance_alike _ (circuit_alike C counts)] at o
  have u : forgery Q C 𝒜.shadow ≤ (MoulinTracked.Signer.game Q.signer .mu).chance (circuit Q C 𝒜 h M).shadow + added Q q d h M := by
    unfold added gains
    linarith
  exact ⟨u.trans (add_le_add t le_rfl), u.trans (add_le_add f le_rfl)⟩
theorem lines : Lines := ⟨⟨@secure lines18 _ _ MoulinTracked.Signer.Main.lines18.1, @secure lines18 _ _ MoulinTracked.Signer.Main.lines18.2⟩,
  @secure wide18 _ _ wideSigner.1, @secure wide18 _ _ wideSigner.2⟩
theorem quantumLines : QuantumLines :=
  ⟨⟨@quantumSecure lines18 _ _ MoulinTracked.Signer.Main.lines18.1, @quantumSecure lines18 _ _ MoulinTracked.Signer.Main.lines18.2⟩,
    @quantumSecure wide18 _ _ wideSigner.1, @quantumSecure wide18 _ _ wideSigner.2⟩
open Block.Quantum _root_.Quantum _root_.Quantum.Lifting in
theorem played : Refused.Played := fun Q C => by
  have pw : Law.Pointwise Move.isOracle (fun _ => true) 1 (Refused.game Q C).host := game_pointwise Q C
  have run (A) : forgery Q C A = (Env.random IdealSigner.Oracle.law).Pr ((Refused.game Q C).run A ()) := by
    have : (Refused.game Q C).run A () = (model Q).game C ((model Q).bearing.unanswered 4) A := by
      simp only [Code.run, Refused.game, Block.Quantum.game, Model.game, Model.play, bind_map_left]
      exact (Law.bind_assoc ..).symm
    rw [this]; rfl
  refine ⟨run, fun 𝒜 q d h T u => ?_⟩
  have meets : (𝒜.inside (Refused.game Q C)).Meets (fun _ => false) (Law.Plain (fun _ => true) · (1 * 1)) q d 0 :=
    ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => plain_served pw v s) _⟩
  have b := born _ _ _ _ _ _ T _ _ _ _ _ _ () (fun p : Prop => if p then 1 else 0) meets
  have same : (Env.random IdealSigner.Oracle.law).law ((Refused.game Q C).run 𝒜.shadow ()) =
      (Env.random IdealSigner.Oracle.law).law ((𝒜.inside (Refused.game Q C)).shadow ()) :=
    congrArg (PMF.bind _) (funext fun s => congrArg _ ((MoulinUnaided.Quantum.inside_alike 𝒜 _ pw u ()).lawWith_eq _ s))
  rw [run, Env.Pr, same]
  refine congrArg ENNReal.toReal (.trans ?_ b)
  rw [tsum_eq_single True fun p hp => by rw [if_neg fun t => hp (eq_true t), mul_zero], if_pos trivial, mul_one]
end Block.Refused.Proof
