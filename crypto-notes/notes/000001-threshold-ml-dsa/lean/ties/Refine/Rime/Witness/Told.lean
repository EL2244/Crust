import Refine.Rime.Proof.ReasonsTop
import Refine.Rime.Proof.KeygenForms
import Refine.Rime.Witness.AdaptiveForges
import Refine.Rime.Witness.Whole
import Refine.Rime.Proof.GroupBytes
/-! # Reasons are shown: controls read one and win, and a run names a party -/
noncomputable section
namespace Rime.Tie.Witness.Told
open Classical Function Aeneas Aeneas.Std Result Rust rime Rime.Encoding Common.Hop Forges
open Common hiding fixed
attribute [local instance] mode
/-- It sends empty recovery data. Unless the call refuses them as data of another description, its context is too long to win. -/
def seer : Told.Player fns caps (Model.Output row (fns.world caps)) := fun _ => .ask (.inr (.name desc)) fun _ =>
  .ask (.inr (.recover (0 : Fin 2) (alloc.vec.Vec.new U8).deref)) fun r =>
    .ret (if r = (none, some .refused) then out else { out with ctx := List.replicate 256 0 })
/-- At functions and counts that meet the premises of Bounded, this control wins with no call of a hash and two messages. -/
def Wins : Prop := ∃ code : Tables fns caps → rime.Ext, (∀ g, Computes (X := code g) fns g.oracles) ∧
  ∃ U i k, Premises (W := fns.world caps) U i (wire fns caps) k ∧ Capped (fns.world caps) ∧ GivesUp (fns.world caps) 0 ∧
    (∀ vk, Law.Calls Sum.isLeft (seer vk) 0) ∧ Sends Sum.isLeft seer 2 ∧ ∀ weak, 0 < Told.chance code k True weak seer
def second : Caps row.n := ⟨{0}, 1, 1, 1, 1, 0, 0⟩
def turned : Description (G fns second) := ⟨[], fun j _ => .ofNat 256 (1 - j.val)⟩
/-- Party 2 starts a run. Reply 1 holds an entry of party 1 before its own, with a digest that the signed coin of party 1 in
reply 2 does not open. It names party 1. -/
def Names : Prop := ∃ (O : Oracles fns second) (_ : rime.Ext), Computes fns O ∧ ∀ vk kept, ∃ out s b out' s' b' digest,
  serve O 0 0 (.start (1 : Fin 2)) ⟨0, vk, turned, [], [], kept, [], false⟩ = ok (some out, s) ∧
  bytes b.val = messageBytes (φ := fns) (κ := second) (.one ⟨0, 1, [digest]⟩) ++ out ∧ serve O 0 0 (.deliver 0 b) s = ok (some out', s') ∧
  bytes b'.val = messageBytes (φ := fns) (κ := second) (.two (⟨0, 0⟩, 0)) ++ out' ∧ Told.reason 0 0 (.deliver 0 b') s' = ok (some (.party 1))
theorem forged (hR : Refines) (code : Tables fns caps → rime.Ext) (hc : ∀ g, Computes (X := code g) fns g.oracles) (weak : Bool) :
    0 < Told.chance code ⟨0, 0, 0, 0, 0, 0⟩ True weak seer := by
  have hρ : row ∈ served := List.mem_append_left _ (.head _)
  rw [(Told.carries_of hR fns row hρ caps code hc _ _ _ nofun seer).2 fun _ => rfl]
  show 0 < Game.chance _ _
  rw [Reasons.game, chance_on]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  refine lazy_pos _ zeros (fun z => ?_) true _ _ (fun _ _ e => by cases e) ?_
  · rcases z with p | y | r
    · exact ((face fns caps).ν _).support_nonempty.some_mem
    · exact PMF.mem_support_uniformOfFintype (α := B (coding fns caps).L) _
    · exact PMF.mem_support_uniformOfFintype (α := Mat) _
  have e := Told.wins_le hR hρ code hc ⟨0, 0, 0, 0, 0, 0⟩ True weak nofun seer zeros (· = ·) (fun _ => rfl) (fun _ _ _ h => by simp only [h])
    (.inl fun _ => rfl)
  refine (PMF.mem_support_iff _ _).2 (ne_of_eq_of_ne e.symm ?_)
  let _ := code zeros
  have id := (hR fns row hρ caps zeros.oracles (hc zeros)).1
  obtain ⟨D, L, M⟩ := meets hR hρ (hc zeros)
  obtain ⟨d, K, -⟩ := M desc names
  have ids (seed : Fin row.n → Key) : identities (κ := caps) seed = ok fun j => if j ∈ caps.C then none else some 0 :=
    each_ok _ _ fun j => by
      split
      · rfl
      · obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (id (arr 32#usize (seed j)))
        dsimp only at hr
        rw [if_pos (show fns.made _ = true from rfl)] at hr
        obtain ⟨y, rfl, a⟩ := hr
        rw [e, bind_tc_ok]
        simp only [fixed, a, fix_B]; rfl
  unfold Told.wins
  rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff]
  refine ⟨0, PMF.mem_support_uniformOfFintype _, ?_⟩
  rw [ids, returned_ok, Option.elim_some, if_neg (fun ⟨j, a, b⟩ => by simp [a] at b)]
  have keys : ∀ j ∉ caps.C, (if j ∈ caps.C then none else some (0 : B 2592)) = some (desc.keys j) := fun j hj => by
    rw [if_neg hj]
    obtain rfl : j = (0 : Fin 2) := by revert j; decide
    rfl
  obtain ⟨r, er, h0, -⟩ := WP.spec_imp_exists (K.recover (arr 32#usize 0) (alloc.vec.Vec.new U8).deref)
  obtain ⟨a, rfl, ha⟩ := h0 fun h => by
    have := h.length_le
    simp [headBytes, alloc.vec.Vec.deref, Rust.le] at this
  have c : (0 : Fin 2) ∉ caps.C := by decide
  simp only [seer, lawWith, Told.host, serve, Told.reason, bind_tc_ok, returned_ok, Option.getD_some]
  rw [if_pos ⟨trivial, names, keys⟩, PMF.mem_support_map_iff]
  refine ⟨(out, ⟨0, fun j => if j ∈ caps.C then none else some 0, some desc, [], [],
    fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, [], false⟩), (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨(0, 0), PMF.mem_support_uniformOfFintype _, rfl⟩,
    (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨(0, 0), PMF.mem_support_uniformOfFintype _, rfl⟩,
    (PMF.mem_support_pure_iff ..).2 ?_⟩⟩, ?_⟩
  · simp only [Option.elim_some, if_neg c, d, bind_tc_ok, Pi.zero_apply]
    erw [er]
    simp only [bind_tc_ok, map_ok, Told.fault, ha, returned_ok, Option.getD_some, if_true]
  · exact (Bool.false_or _).trans (Forges.judge weak _ rfl rfl rfl)
theorem wins (hR : Refines) : Wins :=
  ⟨fun g => outside fns g.oracles, fun g => outside_computes fns g.oracles,
    ⟨{1}, rfl⟩, (0 : Fin 2), ⟨0, 0, 0, 0, 0, 0⟩, premises fns caps _ _ _ (by decide) (Finset.Subset.refl _)
      (by show (List.finRange 2).find? (· ∉ ({1} : Finset (Fin 2))) = some 0; decide) (fun _ _ _ _ _ _ => rfl) (by simp [caps]) (by simp [caps]),
    by constructor <;> simp [caps], ⟨le_rfl, fun _ _ _ _ => by simp [fns]⟩, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, forged hR _ fun g => outside_computes fns g.oracles⟩
theorem named (hR : Refines) : Names := by
  let O : Oracles fns second := ⟨fun _ => 0, fun _ => 0⟩
  let _ := outside fns O
  have hρ : row ∈ served := List.mem_append_left _ (.head _)
  have nm : Tie.Names turned := ⟨by decide, fun i j h => by
    have := congrArg Fin.val (congrFun h 0)
    have hi : i.val < 2 := i.isLt
    have hj : j.val < 2 := j.isLt
    simp only [turned, Fin.val_ofNat] at this
    exact Fin.ext (by omega)⟩
  obtain ⟨D, L, M⟩ := meets hR hρ (outside_computes fns O)
  obtain ⟨d, K, -⟩ := M turned nm
  refine ⟨O, _, outside_computes fns O, fun vk kept => ?_⟩
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (K.start (1 : Fin 2) (arr 32#usize (0 : Key)) (arr 32#usize (0 : Key)) ⟨rfl, rfl⟩)
  erw [key_arr] at hr
  obtain ⟨dr, rs, n, c, ho⟩ : ∃ dr rs n c, Tie.run O (0 : Key) (Model.round1 turned 0 (1 : Fin 2)) = some (.one ⟨n, c, []⟩, .one dr rs ⟨n, c, []⟩) := by
    have : above (G := G fns second) (1 : Fin 2) = [] := by decide
    simp only [Model.round1, run_bind, run_H, Option.bind_some, run_lift, this, List.mapM_nil, run_pure]
    exact ⟨_, _, _, _, rfl⟩
  rw [ho] at hr
  obtain ⟨⟨a, out⟩, rfl, h1, h2⟩ := hr
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  let dg : Dig := hk O (.dealDigest (pid O turned) (0 : Fin 2) (1 : Fin 2) [])
  let y : Party (G fns second) → FirstEntry := fun j => if j = (1 : Fin 2) then ⟨n, c, []⟩ else ⟨0, 1, [dg]⟩
  have eb : replyBytes (φ := fns) (κ := second) (1 : Fin 2) (.one y) =
      messageBytes (φ := fns) (κ := second) (.one ⟨0, 1, [dg]⟩) ++ messageBytes (φ := fns) (κ := second) (.one ⟨n, c, []⟩) := by
    show ([(0 : Fin 2), 1].flatMap _) = _
    simp [y, messageBytes]
  obtain ⟨b, -, hb⟩ := slice_ok (replyBytes (φ := fns) (κ := second) (1 : Fin 2) (.one y)) (by
    have l (e : FirstEntry) : (messageBytes (φ := fns) (κ := second) (.one e)).length ≤ 128 + 64 * e.deals.length := by
      simp only [messageBytes, entryBytes, digs, List.length_append, List.length_flatMap, length_B, List.map_const', List.sum_replicate,
        smul_eq_mul]; omega
    have l1 := l ⟨0, 1, [dg]⟩; have l2 := l ⟨n, c, []⟩
    rw [eb, List.length_append]; simp only [List.length_cons, List.length_nil] at l1 l2; omega)
  obtain ⟨r', e', -, h3⟩ := WP.spec_imp_exists (K.reply (1 : Fin 2) _ a _ b h2)
  have h3 := h3 (.one y) ⟨⟨rfl, fun j => by fin_cases j <;> rfl⟩, hb.symm⟩
  have fb : firstBlame O turned y = none := unnamed_none.2 fun j _ ⟨k, hk, _, ne⟩ => by
    fin_cases j <;> fin_cases k <;> first | exact ne rfl | exact absurd hk (by decide)
  obtain ⟨vw, m, h4⟩ : ∃ vw m, Tie.run O () (Model.round tests turned 0 (1 : Fin 2) (.one dr rs ⟨n, c, []⟩) (.one y)) =
      some (.two m, some (.two dr rs vw y m)) :=
    ⟨_, _, (run_one O turned 0 (1 : Fin 2) dr rs _ y fun j => by fin_cases j <;> rfl).trans ((if_pos ⟨by simp [y], fb⟩).trans rfl)⟩
  rw [h4] at h3
  obtain ⟨nx, rfl, h5⟩ := h3
  obtain ⟨a', out'⟩ | _ := nx
  swap; · exact h5.elim
  let z : Party (G fns second) → SecondEntry (G fns second) × B 4627 := fun j => if j = (1 : Fin 2) then m else (⟨0, 0⟩, 0)
  have ez : replyBytes (φ := fns) (κ := second) (1 : Fin 2) (.two z) =
      messageBytes (φ := fns) (κ := second) (.two (⟨0, 0⟩, 0)) ++ messageBytes (φ := fns) (κ := second) (.two m) := by
    show ([(0 : Fin 2), 1].flatMap _) = _
    simp [z, messageBytes]
  obtain ⟨b', -, hb'⟩ := slice_ok (replyBytes (φ := fns) (κ := second) (1 : Fin 2) (.two z)) (by
    have l (e : SecondEntry (G fns second) × B 4627) : (messageBytes (φ := fns) (κ := second) (.two e)).length ≤ 2 ^ 13 := by
      simp [messageBytes, signedBytes, entryBytes]
    have l1 := l (⟨0, 0⟩, 0); have l2 := l m
    rw [ez, List.length_append]; omega)
  obtain ⟨r'', e'', -, h6⟩ := WP.spec_imp_exists (K.reply (1 : Fin 2) _ a' _ b' h5.2)
  have h6 := Told.fault_matches (h6 (.two z) ⟨rfl, hb'.symm⟩)
  have bad : hk O (.coin (pid O turned) (0 : Fin 2) 0) ≠ (⟨0, 1, []⟩ : FirstEntry).coin :=
    fun h => absurd (congrFun h 0) (by decide)
  have sb : secondBlame O turned vw y z = some (.party 1) := by
    rw [secondBlame, unnamed_none.2 fun _ _ h => h rfl, naming_none.2 fun _ _ h => h rfl, naming]
    show Option.map _ (List.find? _ [(0 : Fin 2), 1]) = _
    rw [List.find?_cons_of_pos]
    exacts [rfl, @decide_eq_true _ (propDecidable _) bad]
  have blame : roundBlame O turned (1 : Fin 2) (.two dr rs vw y m) (.two z) = .party 1 := by
    rw [roundBlame, if_neg (by simp [z]), sb]; rfl
  have dead : Tie.run O () (Model.round tests turned 0 (1 : Fin 2) (.two dr rs vw y m) (.two z)) = none :=
    (run_two O turned 0 (1 : Fin 2) dr rs vw y m z).trans (if_neg fun a => by rw [sb] at a; cases a.2)
  refine ⟨bytes out.val, ⟨0, vk, turned, [((1 : Fin 2), some a)], [], kept, [], false⟩, b, bytes out'.val,
    ⟨0, vk, turned, [((1 : Fin 2), some a')], [], kept, [], false⟩, b', dg, ?_, by rw [hb, eb, h1], ?_, by rw [hb', ez, h5.1], ?_⟩
  · have c1 : (1 : Fin 2) ∉ second.C := by decide
    simp only [serve, Option.elim_some, if_neg c1, d, bind_tc_ok, Pi.zero_apply]
    erw [e]; simp only [bind_tc_ok]; rfl
  · simp only [serve, List.getElem?_cons_zero, e', bind_tc_ok]; rfl
  · rw [dead, blame] at h6
    simp only [Told.reason, List.getElem?_cons_zero, e'', map_ok, h6]; rfl

/-! ## The adaptive game -/
/-- It corrupts party 2, names a key of its own for it, and reads the reason of party 1 as the control above does. -/
def seizer : Told.Seizing.Player fns Adaptive.caps (Model.Output row (fns.world Adaptive.caps)) := fun _ =>
  .ask (.inr (.corrupt 1)) fun _ => .ask (.inr (.call (.name Adaptive.desc))) fun _ =>
    .ask (.inr (.call (.recover (0 : Fin 2) (alloc.vec.Vec.new U8).deref))) fun r =>
      .ret (if r = (none, some .refused) then Adaptive.out else { Adaptive.out with ctx := List.replicate 256 0 })
/-- This control wins the adaptive game with reasons at c = T. -/
def Seizes : Prop := ∃ code : Tables fns Adaptive.caps → rime.Ext, (∀ g, Computes (X := code g) fns g.oracles) ∧
  Model.Sound (fns.world Adaptive.caps) ∧ ∃ k : Model.Counts, k.Under (fns.world Adaptive.caps) ∧
    (∀ vk, Law.Calls Sum.isLeft (seizer vk) 0) ∧ Sends Sum.isLeft seizer 3 ∧ ∀ weak, 0 < Told.Seizing.chance code row.t k True weak seizer
theorem host_call {φ : Fns} {κ : Caps row.n} (code : Tables φ κ → rime.Ext) (g y s B z w)
    (free : ¬ ∃ j ∈ Tie.Adaptive.party (s.runs.map (·.1)) (s.processes.map (·.2.1)) y, j ∈ B.bad)
    (e : @Tie.Adaptive.serve _ _ _ _ (code g) g.oracles 0 0 y (s, B) = ok z) (e' : @Told.reason _ _ _ _ (code g) 0 0 y s = ok w) :
    ((z.1, w), z.2) ∈ (Told.Seizing.host code g (.inr (.call y)) (s, B)).support :=
  (PMF.mem_support_map_iff ..).2 ⟨(0, 0), PMF.mem_support_uniformOfFintype _, by
    simp only [if_neg free, e, e', bind_tc_ok, returned_ok, Option.getD_some]⟩
theorem seized (hR : Refines) (code : Tables fns Adaptive.caps → rime.Ext) (hc : ∀ g, Computes (X := code g) fns g.oracles) (weak : Bool) :
    0 < Told.Seizing.chance code row.t ⟨0, 0, 0, 0, 0, 0⟩ True weak seizer := by
  have hρ : row ∈ served := List.mem_append_left _ (.head _)
  rw [(Told.Seizing.carries_of hR fns row hρ Adaptive.caps rfl code hc weak nofun _ _ _ seizer).2 fun _ => rfl, Reasons.Adaptive.chance,
    Reasons.Adaptive.game, chance_on]
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  refine lazy_pos _ Adaptive.zeros (fun z => ?_) true _ _ (fun _ _ e => by cases e) ?_
  · rcases z with p | y | r
    · exact ((face fns Adaptive.caps).ν _).support_nonempty.some_mem
    · exact PMF.mem_support_uniformOfFintype (α := B (coding fns Adaptive.caps).L) _
    · exact PMF.mem_support_uniformOfFintype (α := Mat) _
  have e := Told.Seizing.wins_le hR hρ rfl code hc row.t ⟨0, 0, 0, 0, 0, 0⟩ True weak nofun seizer Adaptive.zeros (· = ·) (fun _ => rfl)
    (fun _ _ _ h => by simp only [h]) (.inl fun _ => rfl)
  refine (PMF.mem_support_iff _ _).2 (ne_of_eq_of_ne e.symm ?_)
  let _ := code Adaptive.zeros
  have id := (hR fns row hρ Adaptive.caps Adaptive.zeros.oracles (hc Adaptive.zeros)).1
  obtain ⟨D, L, M⟩ := meets hR hρ (hc Adaptive.zeros)
  obtain ⟨d, K, -⟩ := M Adaptive.desc Adaptive.names
  have ids (seed : Fin row.n → Key) : identities (κ := Adaptive.caps) seed = ok fun _ => some 0 :=
    each_ok _ _ fun j => by
      obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (id (arr 32#usize (seed j)))
      dsimp only at hr
      rw [if_pos (show fns.made _ = true from rfl)] at hr
      obtain ⟨y, rfl, a⟩ := hr
      rw [if_neg (show j ∉ Adaptive.caps.C from Finset.notMem_empty j), e, bind_tc_ok]
      simp only [fixed, a, fix_B]; rfl
  unfold Told.Seizing.wins
  rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff]
  refine ⟨0, PMF.mem_support_uniformOfFintype _, ?_⟩
  rw [ids, returned_ok, Option.elim_some, if_neg (fun ⟨j, b⟩ => by cases b)]
  have keys : ∀ j ∉ (insert 1 ∅ : Finset (Fin row.n)), some (0 : B 2592) = some (Adaptive.desc.keys j) := fun j hj => by
    obtain rfl : j = (0 : Fin 2) := by revert j; decide
    rfl
  obtain ⟨r, er, h0, -⟩ := WP.spec_imp_exists (K.recover (arr 32#usize 0) (alloc.vec.Vec.new U8).deref)
  obtain ⟨a, rfl, ha⟩ := h0 fun h => by
    have := h.length_le
    simp [headBytes, alloc.vec.Vec.deref, Rust.le] at this
  have c : (0 : Fin 2) ∉ Adaptive.caps.C := Finset.notMem_empty _
  let s₀ (p : Option (Description (G fns Adaptive.caps))) : State fns Adaptive.caps := ⟨0, fun _ => some 0, p, [], [],
    fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, [], false⟩
  let B : Model.Adaptive.Side row := ⟨insert 1 ∅, fun _ => []⟩
  have free : ¬ ∃ j ∈ (some 0 : Option (Fin row.n)), j ∈ B.bad := by decide
  have one := host_call code Adaptive.zeros (.name Adaptive.desc) (s₀ none) B (none, s₀ (some Adaptive.desc), B) none (by simp [Tie.Adaptive.party])
    (by simp only [Tie.Adaptive.serve]; rw [if_pos ⟨rfl, Adaptive.names, keys⟩]) rfl
  have two := host_call code Adaptive.zeros (.recover (0 : Fin 2) (alloc.vec.Vec.new U8).deref) (s₀ (some Adaptive.desc)) B
    (none, s₀ (some Adaptive.desc), B.note (0 : Fin 2) []) (some .refused) free
    (by simp only [Tie.Adaptive.serve]
        refine (if_neg free).trans ?_
        simp only [serve, s₀, Option.elim_some, if_neg c, d, bind_tc_ok, Pi.zero_apply]
        erw [er]; simp only [bind_tc_ok, map_ok]; rfl)
    (by simp only [Told.reason, s₀, Option.elim_some, if_neg c, d, bind_tc_ok, Pi.zero_apply]
        erw [er]; simp only [map_ok, Told.fault, ha])
  rw [PMF.mem_support_map_iff]
  refine ⟨(Adaptive.out, s₀ (some Adaptive.desc), B.note (0 : Fin 2) []), (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl,
    (PMF.mem_support_bind_iff ..).2 ⟨_, one, (PMF.mem_support_bind_iff ..).2 ⟨_, two, (PMF.mem_support_pure_iff ..).2 (by simp)⟩⟩⟩, ?_⟩
  exact (Bool.false_or _).trans (Adaptive.judge weak _ rfl rfl rfl rfl)
theorem seizes (hR : Refines) : Seizes :=
  ⟨fun g => outside fns g.oracles, fun g => outside_computes fns g.oracles, fun _ _ _ _ _ _ => rfl, ⟨0, 0, 0, 0, 0, 0⟩,
    by simp [Model.Counts.Under, Adaptive.caps], fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun _ => ⟨by decide, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, seized hR _ fun g => outside_computes fns g.oracles⟩
end Rime.Tie.Witness.Told

/-! ## A refusal after the box has opened -/
namespace Rime.Tie.Witness.Told.Secret
variable [Form]
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Whole
open Common hiding fixed
/-- Check accepts the data. Party 2 opens its box under its seed, and Load then refuses and names nobody. The claim does not
say which check fails, and no run shows a reason whose value depends on a secret. -/
def Opens (ρ : Row) : Prop := ρ ∈ served ∧ ∃ (_ : rime.Ext) (φ : Fns) (κ : Caps ρ.n) (O : Oracles φ κ) (p : Description (G φ κ))
  (d b : Slice U8) (i : Fin ρ.n) (s : State φ κ) (y : RecoveryData (G φ κ)), Computes φ O ∧ Tie.Names p ∧ bytes d.val = paramsBytes (wire φ κ) p ∧
    s.description = some p ∧ i.val = 1 ∧ Lists O p i (s.seed i) ∧ IsRecord p (bytes b.val) y ∧ (∃ x, group.group d b = ok (.Ok x)) ∧
    (∃ g ∈ run O () (check p y), (run O () (unbox (s.seed i) g.gid (number (G := G φ κ) i) (y.certifications i).1)).isSome) ∧
    serve O 0 0 (.recover i b) s = ok (none, s) ∧ Told.reason 0 0 (.recover i b) s = ok (some .nobody)
attribute [local irreducible] keyCheck gaussianSample cells choose Wide.intt
variable {ρ : Row} {a b : ℤ} {w v : ℕ} (toy : Toy ρ a b w v)
def publics : Public (G (fns ρ) (caps toy)) := ⟨0, 0, fun j => (fun _ => 255, (above j).map fun _ _ => 0, none), 0⟩
def data : RecoveryData (G (fns ρ) (caps toy)) := ⟨0, publics toy, fun i => (boxAt (oracles toy) (seedOf i) i
  (keyNameAt (oracles toy) (description toy) 0 (publics toy)) (flat (secret toy 0 i)), 0)⟩
theorem isRecord : IsRecord (description toy) (recordBytes (description toy) (data toy)) (data toy) :=
  ⟨fun j => ⟨⟨List.length_map _, by simp [data, publics]⟩, by
    have := secretLength_le (G := G (fns ρ) (caps toy)) j
    simp only [data, boxAt, xorBytes_length, flat_length, secret, secretAt_length, length_B]; omega⟩, rfl⟩
theorem checks : run (oracles toy) () (check (description toy) (data toy)) =
    some (groupOf (oracles toy) (gidAt (oracles toy) (description toy) (data toy)) (publics toy)) := by
  rw [run_check _ () _ _ (isRecord toy), if_pos fun j => show Certified (oracles toy) (description toy) (data toy) j from rfl]; rfl
theorem box (i : Fin ρ.n) : run (oracles toy) () (unbox (seedOf i) (gidAt (oracles toy) (description toy) (data toy))
    (number (G := G (fns ρ) (caps toy)) i) ((data toy).certifications i).1) = some (flat (secret toy 0 i)) :=
  unbox_boxAt _ _ _ _ _ (by
    have := secretLength_le (G := G (fns ρ) (caps toy)) i
    rw [flat_length, secret, secretAt_length]; omega)
variable {i : Fin ρ.n} (lt : (⟨0, toy.pos⟩ : Fin ρ.n) < i)
include lt
theorem bad (k) : ¬ PairListed (oracles toy) (publics toy) i k ⟨0, toy.pos⟩ := fun h => by
  rw [PairListed, min_eq_right lt.le, max_eq_left lt.le, publics] at h
  dsimp only at h
  rw [above_map, if_pos lt] at h
  have : (0 : Fin 256) = 255 := congrFun (Option.some.inj h) 0
  exact absurd this (by decide)
theorem dead : run (oracles toy) () (recover (description toy) (seedOf i) i (data toy)) = none := by
  have no : ¬ Loads (oracles toy) (publics toy) i (keys (flat (secret toy 0 i))) := fun h => bad toy lt _ (h.2.1 _ ((mem_others _ _).2 lt.ne))
  unfold recover
  rw [run_bind, checks, Option.bind_some, run_bind]
  erw [box]
  rw [Option.bind_some, run_bind, run_load]
  erw [if_neg no]; rfl
theorem named : recoverBlame (oracles toy) (description toy) (seedOf i) i (data toy) = .nobody := by
  have own (k) : OwnListed (oracles toy) (publics toy) i k := rfl
  have e : recoverBlame (oracles toy) (description toy) (seedOf i) i (data toy) =
      loadBlame (oracles toy) (publics toy) i (keys (flat (secret toy 0 i))) := by
    rw [recoverBlame, checks, Option.bind_some]
    erw [box]; rfl
  obtain ⟨l, el⟩ : ∃ l, parties (G (fns ρ) (caps toy)) = ⟨0, toy.pos⟩ :: l := by
    have : ∀ n (h : 0 < n), ∃ l, List.finRange n = ⟨0, h⟩ :: l := fun | n + 1, _ => ⟨_, List.finRange_succ⟩
    exact this _ toy.pos
  have first (P : Party (G (fns ρ) (caps toy)) → Prop) (h : P ⟨0, toy.pos⟩) : unnamed (parties _) P = some .nobody := by
    rw [unnamed, el, List.find?_cons_of_pos]
    · rfl
    · exact @decide_eq_true _ (propDecidable _) h
  rw [e, loadBlame_eq, if_neg (not_not.2 (own _)), first _ ⟨lt.ne, bad toy lt _⟩]; rfl
omit lt
include toy in
theorem opens (R : Refines) (hρ : ρ ∈ served) (two : 2 ≤ ρ.n) : Opens ρ := by
  let X := outside (fns ρ) (oracles toy)
  have hX : Computes (fns ρ) (oracles toy) := outside_computes ..
  obtain ⟨d, ed, hd⟩ := slice_ok (paramsBytes (wire (fns ρ) (caps toy)) (description toy)) (description_room hρ (names toy))
  obtain ⟨L, K, -, blame⟩ := Told.blames R _ ρ hρ _ _ hX _ d (names toy) hd
  obtain ⟨-, -, L', K', Y, -⟩ := (R _ ρ hρ _ _ hX).2.2.2 _ d (names toy) hd
  obtain ⟨fresh, made, -, hm⟩ := Whole.made toy hρ K' Y
  obtain ⟨b, -, hb⟩ := slice_ok (recordBytes (description toy) (data toy)) (by
    obtain ⟨c, e, ⟨l, -⟩, -⟩ := (isRecord toy).parts
    obtain ⟨c', e', ⟨l', -⟩, -⟩ := (Whole.isRecord toy fresh).parts
    have := congrArg List.length hm
    rw [e', List.length_append, l', Rust.bytes_length] at this
    rw [e, List.length_append, l, ← this]; exact made.property)
  let i : Fin ρ.n := ⟨1, two⟩
  have lt : (⟨0, toy.pos⟩ : Fin ρ.n) < i := Nat.one_pos
  let s : State (fns ρ) (caps toy) := ⟨seedOf, fun _ => none, some (description toy), [], [],
    fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, [], false⟩
  have rec' : IsRecord (description toy) (bytes b.val) (data toy) := hb ▸ isRecord toy
  have why := (blame s 0 0 0 b).2.1 i _ rfl (Finset.notMem_empty _) (lists toy i) rec' (dead toy lt)
  rw [show s.seed i = seedOf i from rfl, named toy lt] at why
  obtain ⟨r, eg, -, -, hg⟩ := spec_imp_exists (K.check b)
  obtain ⟨x, rfl, -⟩ := gives (hg _ rec') (checks toy)
  obtain ⟨r, er, -, -, hr⟩ := spec_imp_exists (K.recover (arr 32#usize (seedOf i)) b)
  have hr := (hr _ rec').2 i (by rw [key_arr]; exact lists toy i)
  rw [key_arr, dead toy lt] at hr
  obtain ⟨_, rfl, -⟩ := hr
  refine ⟨hρ, X, _, _, _, _, d, b, i, s, _, hX, names toy, hd, rfl, rfl, lists toy i, rec', ⟨x, eg⟩,
    ⟨_, checks toy, (congrArg Option.isSome (box toy i)).trans rfl⟩, ?_, why⟩
  simp only [serve, s, Option.elim_some, if_neg (show i ∉ (caps toy).C from Finset.notMem_empty _), ed, bind_tc_ok, er]
omit [Form] in
/-- Such runs in suite 1 at 2 of 2, in suite 2 at 2 of 3 and under wanted attempts at 3 of 4. -/
def Runs : Prop := @Opens { mode := .plain } (rowAt 12) ∧ @Opens { mode := .flags } (rowFew 6) ∧ @Opens { mode := .wanted } rowThree
omit [Form] in
theorem runs (h : ∀ [Form], Form.bound = false → Refines) : Runs :=
  ⟨@opens { mode := .plain } _ _ _ _ _ (toyAt 12) (@h { mode := .plain } rfl) (Whole.runs @h).1.1 le_rfl,
    @opens { mode := .flags } _ _ _ _ _ (toyFew 6) (@h { mode := .flags } rfl) (Whole.runs @h).2.2.2.1.1 (by decide),
    @opens { mode := .wanted } _ _ _ _ _ toyThree (@h { mode := .wanted } rfl) (Whole.runs @h).2.2.2.2.1.1 (by decide)⟩
end Rime.Tie.Witness.Told.Secret
