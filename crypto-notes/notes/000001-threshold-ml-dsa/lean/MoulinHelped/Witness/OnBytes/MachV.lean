import MoulinHelped.Witness.OnBytes.MachSCore
import MoulinHelped.Witness.OnBytes.MachSStop2
import MoulinHelped.Witness.OnBytes.MachU
import MoulinHelped.Witness.OnBytes.MarkBase
noncomputable section
namespace MoulinHelped.ByteMove.Run
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Witness MoulinHelped.ByteMove.Wit
open MoulinHelped.Approvals (Does)

theorem machv_oraTab (S : Streams) (g : Oracles) (h : Bytes → Dig) : oraTab kit (machTab S g h) = g := rfl

theorem machv_audit (S : Streams) (g : Oracles) (h : Bytes → Dig) (l : Link Tri) (b : Message Tri) (m : Below) : ∃ y m',
    machAct S g h (.audit l b) m y m' ∧ machCore m' = machCore m ∧ machRoom m' = machRoom m ∧ machNamed m ≤ machNamed m' :=
  ⟨_, m, handler_of_vwalk kit (machTab S g h) (.audit l b) m.1.2 m.2 _ _ _
    (machs_vwalk_map _ List.flatten (machs_shows' _ m.1.2 m.2 (fun c => l.seeds.getD c 0) _)), rfl, rfl, le_rfl⟩

theorem machv_repad (tab : Wit.Tab kit) (l : Link Tri) (z : GameState Tri) (lo : (Lows kit).σ) :
    ∃ v, VWalk kit tab (z, lo) (l.repad false) v (z, lo) := by
  have late (n : ℕ) (y : List Bytes) (b : Bool) : ∃ v, VWalk kit tab (z, lo) (safely (.onlinePad n y b)) v (z, lo) :=
    ⟨fun i => (prfV kit tab (lo.1.pairs.getD n []) "pad" (y ++ [le 8 (modulus b)])).draw (modulus b) i, by
      refine (PMF.mem_support_pure_iff _ _).2 ?_
      dsimp only [prfV, funAt, Function.comp]
      rfl⟩
  have one (y : Bytes) (j : Sit) : ∃ v, VWalk kit tab (z, lo) (l.signed y j) v (z, lo) := by
    obtain ⟨a, ha⟩ := late (l.keys j) [y, l.task.part (min l.party j), l.task.part (max l.party j)] false
    obtain ⟨b, hb⟩ := late (l.keys j) [y, l.task.part (min l.party j), l.task.part (max l.party j)] true
    unfold Link.signed
    dsimp only
    rw [seq_eq_bind_map]
    exact ⟨_, machs_vwalk_bind tab (machs_vwalk_map tab _ ha) (machs_vwalk_map tab _ hb)⟩
  have all {f : Sit → Prog (StepCall Tri ⊕ SecretCall Tri) (Beneath Tri) MoulinMajority.Vals} (hf : ∀ j, ∃ v, VWalk kit tab (z, lo) (f j) v (z, lo)) (L : List Sit) :
      ∃ v, VWalk kit tab (z, lo) (L.mapM f) v (z, lo) := by
    induction L with
    | nil => exact ⟨_, vwalk_ret kit tab _ _⟩
    | cons a L ih =>
      obtain ⟨u, hu⟩ := hf a; obtain ⟨v, hv⟩ := ih
      rw [List.mapM_cons]
      exact ⟨_, machs_vwalk_bind tab hu (machs_vwalk_bind tab hv (vwalk_ret kit tab _ _))⟩
  unfold Link.repad
  refine (all (fun j => ?_) _).elim fun v hv => ⟨_, machs_vwalk_map tab _ hv⟩
  obtain ⟨a, ha⟩ := one l.ctx j; obtain ⟨b, hb⟩ := one l.sid j
  rw [if_pos (.inl Bool.false_ne_true)]
  exact ⟨_, machs_vwalk_bind tab ha (machs_vwalk_map tab _ hb)⟩

theorem machv_sec (S : Streams) (g : Oracles) (h : Bytes → Dig) (x : SecretCall Tri) (u : x.kept = false) (m : Below)
    (hr : x matches .enc _ → 0 < machRoom m) : SecOk S g h x u m := by
  cases x with
  | hash y => exact mach_sec_hash S g h y u m
  | tag n y => exact mach_sec_tag S g h n y u m
  | check n y τ => exact mach_sec_check S g h n y τ u m
  | commitHash n key y => exact mach_sec_brief S g h n key y u m
  | run n y => exact mach_sec_run S g h n y u m
  | pair hh ct n x y => exact mach_sec_pair S g h hh ct n x y u m
  | ask f => exact mach_sec_ask S g h f u m
  | hedge y n => exact mach_sec_hedge S g h y n u m
  | source => exact mach_sec_source S g h u m
  | nonce => exact mach_sec_nonce S g h u m
  | seed => exact mach_sec_seed S g h u m
  | enc e => exact mach_sec_enc S g h e u m (hr rfl)
  | outside hh ct y => exact mach_sec_outside S g h hh ct y u m
  | refused n x =>
    refine ⟨words kit (machTab S g h) m.2.1 (n, x), m, ?_, rfl, by simp, le_rfl, trivial⟩
    exact (congrArg (_ ∈ PMF.support ·) (sec_refused kit (machTab S g h) n x u m.1 m.2)).mpr ((PMF.mem_support_pure_iff _ _).2 rfl)
  | onlinePad _ _ _ => exact absurd u (by simp [SecretCall.kept])
  | draws _ _ => exact absurd u (by simp [SecretCall.kept])
  | dither _ _ _ => exact absurd u (by simp [SecretCall.kept])
  | wideMask => exact absurd u (by simp [SecretCall.kept])
  | disclose _ _ => exact absurd u (by simp [SecretCall.kept])

def machLow (S : Streams) (g : Oracles) (h : Bytes → Dig) : Low Below g h where
  act := machAct S g h
  core := machCore
  room := machRoom
  named := machNamed
  picks := False
  ora := mach_ora S g h
  count := mach_count S g h
  look := mach_look S g h
  start := fun j t s y z hd => ⟨(((), z), s.2), machs_start (machTab S g h) g (machv_oraTab S g h) j t s.1.2 s.2 y z hd, rfl, rfl, le_rfl⟩
  wave := fun e ts msg s y z hd => ⟨(((), z), s.2), machs_wave (machTab S g h) g (machv_oraTab S g h) e ts msg s.1.2 s.2 y z hd, rfl, rfl, le_rfl⟩
  audit := machv_audit S g h
  owed := fun l m => let ⟨_, u⟩ := machv_repad (machTab S g h) l m.1.2 m.2
    ⟨_, m, handler_of_vwalk kit (machTab S g h) (.owed l) m.1.2 m.2 _ _ _ u, rfl, rfl, le_rfl⟩
  sec := fun x u s hr => machv_sec S g h x u s hr
  fresh := fun hp => hp.elim
end MoulinHelped.ByteMove.Run
