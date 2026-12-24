import Ml87.Glaze.Game.Witness.WireSigns
import Ml87.Glaze.Game.Witness.All
import Ml87.Glaze.Game.Proof.Parts.Engine
import Ml87.Glaze.Game.Proof.Parts.Fair
-- A copy of `Glaze.Game.Witness.Parts` at the constants of ML-DSA-87.
/-! # The game on parts can be played and won -/
noncomputable section
namespace Glaze.Game.OnParts.Witness
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine
open Finset hiding image
open OnEngine.Witness (task blank mem_map)
open OnWire.Witness (signing network Played)
open MoulinUnaided.EngineWire (Suite Asker Asks unparted)

/-- An adversary that calls `G` for whole values alone, in the game on parts. -/
def asking {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {Φ : Suite G} {α : Type} (A : MoulinUnaided.EngineWire.Attacker F Φ α) : Asker F Φ α :=
  fun x => (A x).via fun y => .ask (.inl y) .ret
/-- **Glaze signs in the game on parts** with a positive chance, at exact draws and with a dealer that reads one key part by part. The network
is that of `OnWire.Witness.SignsAll`. It calls `G` for whole tosses, and it gathers the parts of each other answer. -/
def Signs : Prop := Played fun Γ R Φ n Qr r J => ∀ (ω : Cut Γ.R.Word) last d, ω.Fair Γ.R.law → 0 < d →
  let M := All.partedModel ω (.exact Γ.Δ Γ.R) true d n Qr
  let move (y) := call (MoulinUnaided.EngineWire.Move.base (F := (signing M ∅ R J).face) (Γ := Φ) (.inl y))
  0 < chance (rules r) ((signing M ∅ R J).after layout) (asking (network (M := M) J Φ last fun
    | .oracle z => (gather (All.cuts ω _ true d) (.inl z)).via fun y => (·.getD y.law.support_nonempty.some) <$> move (.oracle y)
    | .step i run x => (·.getD none) <$> move (.step i run x)
    | .corrupt _ => pure none
    | .ideal .. => pure none))
section
variable {Γ : Setting} (ω : Cut Γ.R.Word) (D : Draws Γ.Δ Γ.R) (oneKey : Bool)
/-- The protocol with no deal. -/
abbrev undealt : Above Γ := All.parted ω D oneKey 0
/-- Signs under the key zero with three calls. -/
def zeroSigner (k : Public) : Prog (undealt ω D oneKey).O (undealt ω D oneKey).RO (Forgery (types Γ)) := do
  let hash (y : Bytes) : Prog (undealt ω D oneKey).O (undealt ω D oneKey).RO Out := call (R := (undealt ω D oneKey).RO) ⟨.inl (.inl y), ()⟩
  let y ← hash ((← digest hash k.pk []) ++ w1Encode 0)
  pure ⟨holding k, [], ⟨take 64 y, 0, fun _ => false⟩⟩
end
/-- **Control: with no deal, three calls forge for certain** in the game on parts. -/
def NoDeal : Prop := ∀ (Γ : Setting) (ω : Cut Γ.R.Word) (D : Draws Γ.Δ Γ.R) oneKey R n Qr (Φ : Suite (setup Γ ∅ R)) r, Γ.ρ ∈ rows →
  let A : Attacker (All.partedModel ω D oneKey 0 n Qr) Φ := asking fun x => All.Control.lift _ Φ (zeroSigner ω D oneKey x.1.1.1)
  forgery r A = 1 ∧ Asks A 0 0 ∧ Weighed A 0 ∧ Counted A 3 0

theorem unparted_asking {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {Φ : Suite G} {α : Type} (A : MoulinUnaided.EngineWire.Attacker F Φ α) :
    unparted (asking A) = A := funext fun _ => (via_via ..).trans (via_self _)
theorem map_fixed {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f :=
  Hop.fixed_bind g p _
theorem mem_part {V : Type} {σ : Cut V} {μ : PMF V} (h : σ.Fair μ) {v} (hv : v ∈ μ.support) (i) : σ.e v i ∈ (σ.β i).support := by
  rw [h i] at hv
  obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 hv
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  rwa [Equiv.apply_symm_apply, update_self]
section Tables
variable {τ : Types} {O α : Type} {RO : O → Type} {κ : (z : O) → Cut (RO z)} {g : (z : O) → RO z} {g' : (y : Part κ) → y.Ans}
  (e : ∀ z i, g' ⟨z, i⟩ = (κ z).e (g z) i)
include e
theorem fixed_gather (z : O) : fixed g' (gather κ z) = .pure (g z) := by
  have (l : List (κ z).ι) (v) : fixed g' (l.foldlM (fun v i => update v i <$> call (R := Part.Ans κ) ⟨z, i⟩) v) =
      .pure fun i => if i ∈ l then g' ⟨z, i⟩ else v i := by
    induction l generalizing v with
    | nil => simp only [List.not_mem_nil, if_false]; rfl
    | cons j l ih =>
      refine (ih _).trans (congrArg PMF.pure (funext fun i => ?_))
      by_cases c : i = j
      · subst c; simp
      · simp [c]
  rw [gather, map_fixed, this, PMF.pure_map]
  simp only [mem_toList, mem_univ, if_true, e, Equiv.symm_apply_apply]
theorem fixed_parted (p : Prog O RO α) : fixed g' (p.via (gather κ)) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact (Hop.fixed_bind ..).trans (by rw [fixed_gather e, PMF.pure_bind, ih]; rfl)
variable {S : Scheme τ O RO}
omit e in
/-- The state of the game on whole answers. -/
def back (c : Config (partScheme κ S fun _ _ => none)) : Config S := ⟨wholeLog κ c.log, c.state, c.shared⟩
omit e in
theorem started_eq (w : Log (partScheme κ S fun _ _ => none)) : w.Started = (wholeLog κ w).Started := by
  funext i n t
  simp only [Log.Started, wholeLog, List.mem_map, eq_iff_iff]
  refine ⟨fun ⟨o, m, h⟩ => ⟨o, m, _, h, rfl⟩, fun ⟨o, m, e, h, c⟩ => ?_⟩
  cases e <;> cases c
  exact ⟨_, _, h⟩
omit e in
theorem corrupt_eq (w : Log (partScheme κ S fun _ _ => none)) : w.Corrupt = (wholeLog κ w).Corrupt := by
  funext i
  simp only [Log.Corrupt, wholeLog, List.mem_map, eq_iff_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h⟩
omit e in
theorem link_eq (bad i) (p : Prog (O ⊕ S.Ask) (Two RO S.Ans) α) (z : S.Shared) :
    (p.via fun | .inl z => onOracles (gather κ z) | .inr y => call (R := Two (Part.Ans κ) S.Ans) (.inr y)).serve
      ((partScheme κ S fun _ _ => none).link bad i) z = (p.serve (S.link bad i) z).via (gather κ) := by
  rw [serve_via, via_serve]
  congr 1; funext x s
  rcases x with y | y
  · simp only [onOracles, serve_via, serve_call, Scheme.link, via_map, via_call]
    rw [serve_still (fun x => call x), via_self]
  · simp only [serve_call, Scheme.link]
theorem step_back (M : Model S) (i run x) (c : Config (partScheme κ S fun _ _ => none)) :
    (fixed g' ((partModel (early := fun _ _ => none) κ (fun _ => True) M).answer (.step i run x) c)).map (fun r => (r.1, back r.2)) = fixed g (M.answer (.step i run x) (back c)) := by
  simp only [Model.answer, corrupt_eq, started_eq, partModel, true_and]
  split
  · next h =>
    refine .trans ?_ (congrArg _ (if_pos h).symm)
    rw [← fixed_parted e, ← map_fixed]
    simp only [_root_.map_bind, via_bind, via_sample, via_pure, map_pure]
    refine congrArg _ (congrArg _ (funext fun s => ?_))
    erw [link_eq]; rfl
  · next h => refine .trans ?_ (congrArg _ (if_neg h).symm); exact PMF.pure_map ..
end Tables

theorem chance_of (h : ActAlike) {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {Φ : Suite G} {α : Type} (ρ) (K : Moulin.Engine.After F α)
    (A : MoulinUnaided.EngineWire.Attacker F Φ α) : chance ρ K (asking A) = OnWire.chance ρ K A :=
  (((((show Prog.Same _ _ from (h G α F K ρ Φ (asking A)).1).via _).serve _ _).map _).pr _).trans (by rw [unparted_asking]; rfl)
theorem signs_of (alike : ActAlike) : Signs := by
  intro Γ R Φ n Qr r J row sized spec sound fits cap ok hr ω last d fair hd M move
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨g, sup, y, hy, x, hx, go⟩ := AllPath.later (R := R) (d := d) row sized spec sound fits cap (Nat.pos_of_mul_pos_right ok.1) last
  let κ := All.cuts ω (.exact Γ.Δ Γ.R) true (d + 1)
  let g' (y : Part κ) : y.Ans := (κ y.1).e (g y.1) y.2
  have e : ∀ z i, g' ⟨z, i⟩ = (κ z).e (g z) i := fun _ _ => rfl
  let S := (AllPath.keyed Γ (d + 1)).scheme
  let lift : (y : Move (scheme₃ Γ)) → Prog (Move (partScheme κ S fun _ _ => none)) Move.Reply y.Reply
    | .oracle z => (gather κ (.inl z)).via fun y => call (Q := Move (partScheme κ S fun _ _ => none)) (.oracle y)
    | .step i run x => call (Q := Move (partScheme κ S fun _ _ => none)) (.step i run x)
    | .corrupt _ => pure none
    | .ideal .. => pure none
  let spare : (y : Move (partScheme κ S fun _ _ => none)) → y.Reply
    | .oracle y => y.law.support_nonempty.some
    | .step .. => none | .corrupt _ => none | .ideal .. => none
  obtain ⟨y₀, hy₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 (map_fixed .. ▸ hy)
  have := OnWire.Witness.wire_pos (signing M ∅ R J) Φ g' (fun ⟨z, i⟩ => ?_) row sized hr fits.1 ok hx J.id (mem_map ((fixed_parted e _).symm ▸ hy₀)) trivial
    (fun i => (J.network₃ last (i.1, fun _ => none)).via lift) spare fun o he sums => ?_
  · rw [chance_of alike]
    refine Nat.cast_zero.trans_lt (this.trans_eq (congrArg _ (funext fun x => bind_congr fun _ =>
      (via_via ..).trans (congrArg (Prog.via · _) (funext fun y => ?_)))))
    cases y
    case oracle => exact via_via ..
    all_goals rfl
  · exact mem_part (all_fair fair _ _ _ z) (sup z) i
  obtain ⟨r, hr, win⟩ := go (fun k i => coinAt ((MoulinUnaided.Engine.honestPart o).shares i) k) sums
  let c : Config (partScheme κ S fun _ _ => none) := store J.id (task (C := ∅) (R := R) J.S J.B) (fun k i => coinAt ((MoulinUnaided.Engine.honestPart o).shares i) k)
    (P := All.parted ω (.exact Γ.Δ Γ.R) true (d + 1)) ⟨⟨y₀.1, (∅ : Finset _).toList.map .corrupt⟩, y₀.2.1, y₀.2.2⟩
  have st : back c = store J.id (task (C := ∅) (R := R) J.S J.B) (fun k i => coinAt ((MoulinUnaided.Engine.honestPart o).shares i) k)
      (P := AllPath.keyed Γ (d + 1)) ⟨⟨y₀.1, (∅ : Finset _).toList.map .corrupt⟩, y₀.2.1, y₀.2.2⟩ := by
    simp only [c, store, toList_empty, List.map_nil]
    split <;> rfl
  rw [← st, serve_via, Run.fixed_serve] at hr
  suffices one : ∀ x c, (fixed g' ((lift x).serve (signing M ∅ R J).answer c)).map (fun r => (r.1, back r.2)) =
      fixed g ((AllPath.lift x).serve (rest ∅ R (All.model (.exact Γ.Δ Γ.R) true (d + 1) n Qr)).answer (back c)) by
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 ((lawWith_abs back (h' := fun x c => fixed g ((AllPath.lift x).serve
      (rest ∅ R (All.model (.exact Γ.Δ Γ.R) true (d + 1) n Qr)).answer c)) one _ c).symm ▸ hr)
    refine ⟨(), c, (PMF.mem_support_pure_iff ..).2 (by simp only [c, ← he]; rfl), r',
      (congrArg (r' ∈ ·.support) ((congrArg _ (serve_via ..)).trans (Run.fixed_serve ..))).mpr hr',
      (congrArg (· ∈ _) (by simp)).mp (mem_map (a := True) ?_)⟩
    rcases r' with ⟨_ | σ, c'⟩
    · exact win
    · exact ((map_fixed ..).trans ((congrArg _ (fixed_parted e _)).trans (map_fixed ..).symm)).symm ▸ win
  rintro (z | ⟨i, run, x⟩ | i | ⟨a, x⟩) c
  · have : (lift (.oracle z)).serve (signing M ∅ R J).answer c = (·, c) <$> gather κ (.inl z) :=
      (serve_via ..).trans ((serve_still (fun y => call y) _ c).trans (congrArg _ (via_self _)))
    rw [this, map_fixed, fixed_gather e, PMF.pure_map, PMF.pure_map]; rfl
  · exact (congrArg (fun p => (fixed g' p).map _) (serve_call ..)).trans ((step_back (S := S) e (All.model _ true (d + 1) n Qr) i run x c).trans
      (congrArg _ (serve_call ..).symm))
  · exact PMF.pure_map ..
  · exact PMF.pure_map ..

section
variable {Γ : Setting} {ω : Cut Γ.R.Word} {D : Draws Γ.Δ Γ.R} {oneKey : Bool} {R : ℕ} {n : Numbers} {Qr : ℕ} (Φ : Suite (setup Γ ∅ R))
set_option maxRecDepth 8000 in
theorem wins (row : Γ.ρ ∈ rows) (r : ℕ) : OnWire.forgery r (P := undealt ω D oneKey) (M := All.partedModel ω D oneKey 0 n Qr)
    (fun x => All.Control.lift _ Φ (zeroSigner ω D oneKey x.1.1.1)) = 1 := by
  have T0 : 0 < Γ.ρ.T := (by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.T) _ row
  refine All.Control.sure _ Φ r (fun x => zeroSigner ω D oneKey x.1.1) fun g' => ?_
  let κ := All.cuts ω D oneKey 0
  let g (z) := (κ z).e.symm fun i => g' ⟨z, i⟩
  have e (z i) : g' ⟨z, i⟩ = (κ z).e (g z) i := by rw [Equiv.apply_symm_apply]
  have win (M : Model (undealt ω D oneKey).scheme) (f c) : fixed g' (M.unapproved 0 f c) = ((fixed g ((All.protocol D oneKey 0).scheme.verify c.log.pub
      f.origin.key f.msg f.sig)).map fun v => (v ∧ M.Protects c.log (strictAt 0) f.origin) ∧ M.New c.log c.log.Approved false 0 f) := by
    rw [← fixed_parted e, ← map_fixed]
    simp only [Model.unapproved, Model.forged, Model.valid, bind_pure_comp, Functor.map_map]
  refine ⟨_, _, _, Common.Channels.Witness.fixed_map g' ((fixed_parted e _).trans rfl) _, rfl, ?_⟩
  refine (Common.Channels.Witness.fixed_map g' ((win ..).trans (PMF.pure_map ..)) _).trans
    (congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) ?_))
  have z (A : Mat) : image A (Deal.secret (ρ := Γ.ρ) ⟨0, 0⟩) = 0 := by
    funext i
    simp [Deal.secret, image, Mat.app, modq, ringMul]
  dsimp only
  rw [z]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, .inl rfl, fun h rr => ?_⟩, fun h _ ⟨_, _, _, _, _, _, _, _, _, st⟩ => ?_⟩
  · show size (centred (0 : Common.Vec 7 Fq)) < _
    have : centred (0 : Common.Vec 7 Fq) = 0 := by funext i; simp [centred]
    rw [this]; simp [size]
  · exact congrArg (fun w => take 64 (g (.inl (.inl (_ ++ w1Encode w))))) (All.Control.w0 (_, _) _).symm
  · show Common.weight (fun _ => false) ≤ 75
    simp [Common.weight]
  · cases rr with
    | first =>
      have e : ∀ (w : Log (undealt ω D oneKey).scheme) (h : Holding (types Γ)), w.events = [] →
          ({c ∈ h.com.parties | ¬ (All.partedModel ω D oneKey 0 n Qr).Honest w h c} : Finset _) = ∅ := by
        intro w h e
        ext i
        simp [Model.Honest, Log.Party, Log.Corrupt, e]
      unfold Model.Fit
      rw [e _ _ (by simp only [Finset.toList_empty]; rfl)]
      exact ⟨T0, Nat.zero_le _⟩
    | next _ a => obtain ⟨_, _, _, _, _, _, _, _, st⟩ := a; rw [Finset.toList_empty] at st; exact nomatch st
  · rw [Finset.toList_empty] at st; exact nomatch st
end
theorem noDeal_of (alike : ActAlike) : NoDeal := fun _ _ _ _ _ _ _ Φ r row =>
  ⟨(chance_of alike ..).trans (wins Φ row r),
    ⟨fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
      fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, Nat.zero_le _⟩,
    fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun _ => ⟨⟨by show 1 ≤ 3; omega, fun _ => ⟨by show 1 ≤ 2; omega, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
      ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩
theorem signs : Signs := signs_of actAlike
theorem noDeal : NoDeal := noDeal_of actAlike

end Glaze.Game.OnParts.Witness
