import Refine.ChainLocked.Main
import Refine.ChainRelay.Proof.Layout
import Rust.ChainLockedExt.Funs
import Rust.ChainLockedDrops.Funs
/-! # Premises of the claims, proved of the translated code -/
namespace Refine.ChainLocked.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP chain_locked Spec Refine.Maps prepare

/-- For up to 2^16 members, ext::frame returns on a body of up to 2^50 bytes, and keeps the bound of the relay's premise Layout.Sane. -/
theorem ext_frame (w : RangeKeys.Wide) (n : Usize) (x : Slice U8) (lo : 1 ≤ n.val) (hi : n.val ≤ 2 ^ 16) (l : x.val.length ≤ 2 ^ 50) :
    chain_locked_ext.ext.frame n x ⦃ r => ∀ f ∈ r, x.val.length ≤ 2 ^ 40 → f.val.length ≤ 2 ^ 40 ⦄ := by
  obtain ⟨c, s, -⟩ := (ChainRelay.layouts_hold (System.Platform.numBits_eq.resolve_left fun e => by
    simp [RangeKeys.Wide, Usize.max, Usize.numBits, e] at w)).1 chain_locked_ext.ext.LISTS n lo hi
    (by simp [chain_locked_ext.ext.LISTS]) (by simp [chain_locked_ext.ext.LISTS]) (by simp [chain_locked_ext.ext.LISTS])
    (by simp [chain_locked_ext.ext.LISTS]) (by simp [chain_locked_ext.ext.LISTS, chain_core.SIGNATURE]) (by simp [chain_locked_ext.ext.LISTS])
  exact spec_mono (c.frame x l) fun r e f m => s.frame _ _ (by cases m; exact e.symm)

/-- With the crate's own ext::frame and up to 2^16 members, the cut of certificates keeps the bound of Layout.Sane on frames. It keeps
the bound on parts for votes under 2^60 bytes. -/
theorem cut_bounded {S O R} [X : Ext] (h : Runs X S O R) (own : X.ext_frame = chain_locked_ext.ext.frame) (n : Usize) (x : Slice U8)
    (lo : 1 ≤ n.val) (hi : n.val ≤ 2 ^ 16) :
    cut.frame n x ⦃ r => ∀ f ∈ r, x.val.length ≤ 2 ^ 40 → f.val.length ≤ 2 ^ 40 ⦄ ∧
    (Small x.val → cut.part x ⦃ r => ∀ p ∈ r, p.val.length ≤ x.val.length ⦄) := by
  have lists (b f) (e : R.frame n.val b = some f) (l : b.length ≤ 2 ^ 40) : f.length ≤ 2 ^ 40 := by
    have : 2 ^ 62 ≤ Usize.max := h.wide
    obtain ⟨y, hy⟩ : ∃ y : Slice U8, y.val = Rust.unbytes b := ⟨.from (Rust.unbytes b) (by simp; omega), by simp⟩
    obtain ⟨r, e1, a⟩ := spec_imp_exists (h.frame n y lo (by omega))
    obtain ⟨r', e2, c⟩ := spec_imp_exists (ext_frame h.wide n y lo hi (by simp [hy]; omega))
    obtain rfl : r' = r := by simpa [own, e2] using e1
    obtain ⟨g, m, rfl⟩ := Option.map_eq_some_iff.1 (a.trans (by simpa [hy, bytesOf] using e))
    simpa [ownedOf] using c g m (by simpa [hy] using l)
  replace hi : n.val < 2 ^ 32 := by omega
  refine ⟨spec_mono (cuts S O R h n x lo hi).1 fun r e f m l => ?_, fun s => spec_mono ((forms h.wide).2.2.2.2.2.2.2 x s).2.2 fun r e p m => ?_⟩
  · cases m
    have len : (ownedOf f).length = f.val.length ∧ (bytesOf x).length = x.val.length := by simp [ownedOf, bytesOf]
    rw [← len.1]
    unfold Relay.frameOf at e
    split_ifs at e
    · cases e
    · rw [Option.some.inj e]; decide
    · cases e
    · exact lists _ _ e.symm (by simp only [List.length_take]; omega)
    · exact lists _ _ e.symm (by omega)
  · cases m
    unfold part at e
    split at e; swap; · cases e
    have := congrArg List.length (Option.some.inj e)
    simp [bytesOf, RangeKeys.Spec.cut] at *; omega

/-- The three calls of the private Pipe::retain pass tests that return and read the kind of a head alone. -/
theorem drops [Ext] (w : RangeKeys.Wide) (p) (g : PipeGood p) (l : ∀ q ∈ p.out.val, q.items.length < 2 ^ 60) :
    p.drop_run ⦃ q => pipeOf q = (pipeOf p).retain (34 ≤ ·.kind) ∧ PipeGood q ⦄ ∧
    p.drop_calls ⦃ q => pipeOf q = (pipeOf p).retain (·.kind ≠ 35) ∧ PipeGood q ⦄ ∧
    p.clear ⦃ q => pipeOf q = (pipeOf p).retain (fun _ => false) ∧ PipeGood q ⦄ := by
  refine ⟨retain_spec w _ _ _ (fun h => ?_) p g l, retain_spec w _ _ _ (fun h => ?_) p g l, retain_spec w _ _ _ (fun _ => rfl) p g l⟩
  · exact congrArg Result.ok (decide_eq_decide.2 (by simp [headOf, wire.CARD]))
  · exact congrArg Result.ok (Bool.eq_iff_iff.2 (by simp [headOf, wire.RETIRE, UScalar.eq_equiv]; exact decide_eq_true_iff.symm))

/-- No certificate waits to be handed over again. -/
def Quiet [Freshet.Lock] (x : State) : Prop := ∀ y ∈ x.gathers, ∀ g ∈ y.2, ∀ k, (g.kind k).unseen = none
section
variable [Freshet.Lock] {O : Freshet.Spec.Oracles} {C : Scope} {x : State} (q : Quiet x)
include q
theorem Quiet.held {v g} (m : g ∈ x.held v) (k) : (g.kind k).unseen = none := by
  unfold State.held at m
  rcases e : look x.gathers v with _ | l <;> rw [e] at m
  · cases m
  · exact q _ (mem_of_look (k := v) e) g m k
theorem Quiet.write {v g} (h : ∀ k, (g.kind k).unseen = none) : Quiet (x.write v g) := fun y m a ma => by
  rcases mem_put.1 m with rfl | m
  · obtain ⟨b, mb, rfl⟩ := List.mem_map.1 ma
    split; exacts [h, q.held mb]
  · exact q y m.1 a ma
theorem Quiet.admit {v M y g} (e : x.admit O C v M = some (y, g)) : Quiet y ∧ ∀ k, (g.kind k).unseen = none := by
  have new (k) : (((x.find v M).getD (.new O C M)).kind k).unseen = none := by
    rcases f : x.find v M with _ | a
    exacts [rfl, q.held (List.mem_of_find?_eq_some f) k]
  unfold State.admit at e
  dsimp only at e
  split at e <;> cases e
  refine ⟨fun y m a ma => ?_, new⟩
  rcases mem_put.1 m with rfl | ⟨m, -⟩
  · split at ma
    · exact q.held ma
    · rcases List.mem_append.1 ma with ma | ma
      exacts [q.held (List.mem_of_mem_take ma), List.mem_singleton.1 ma ▸ new]
  · split at m
    exacts [q y (List.mem_of_mem_tail m) a ma, q y m a ma]
omit q
theorem add_quiet {g : Gather} (h : ∀ k, (g.kind k).unseen = none) (k i v j) : ((g.add C k i v).2.kind j).unseen = none := by
  cases v <;> unfold Gather.add <;> dsimp only
  · by_cases e : j = k <;> simp [Gather.set, e, h]
  all_goals split <;> exact h j
end

/-- In a scope that forms nothing, as that of a node with no outbox, no call of the holder of votes hands a message to the engine,
on votes of each form. -/
theorem no_outbox [Freshet.Lock] {S O R} [X : Ext] (h : Runs X S O R) (K x) (hx : ScopeGood K x) (off : x.forms = false) :
    let C := scopeOf K x
    held.State.new x.session.val.setting.n ⦃ y => Quiet (stateOf y) ⦄ ∧
    ∀ y (e : Node), StateGood O C.s y → NodeGood C.s.n e → Quiet (stateOf y) →
      held.State.again host y e ⦃ e' => e'.out = e.out ⦄ ∧ (∀ view M k c, y.knows view M k c ⦃ _ z => Quiet (stateOf z) ⦄) ∧
      ∀ κ (i : ext.Keys κ) keys sign p (head : Slice U8) k, KeysAre i keys S K C.d sign → Calm y → p.view.val < 2 ^ 61 →
        Small p.payload.val → Small head.val →
        (∀ votes : Slice (Usize × held.Held), (∀ v ∈ votes.val, v.1.val < C.s.n ∧ HeldGood v.2) →
          held.Scope.hold i host x y keys e p head k votes ⦃ _ z e' => e'.out = e.out ∧ Quiet (stateOf z) ⦄) ∧
        ∀ c opened, CertGood c → (∀ o ∈ opened, OpenedGood C.s.n o.2) →
          held.Scope.passed i host x y keys e p head k c opened ⦃ z e' => e'.out = e.out ∧ Quiet (stateOf z) ⦄ := by
  intro C
  have off : C.forms = false := off
  obtain ⟨new, H⟩ := holds S O R h K x hx
  refine ⟨spec_mono new fun y a => a.1 ▸ nofun, fun y e a b q => ?_⟩
  obtain ⟨again, knows, H⟩ := H y e a b
  refine ⟨spec_mono again fun e' a => ?_, fun v M k c => spec_mono (knows v M k c) fun ⟨_, z⟩ a => ?_, fun κ i keys sign p head k a b c d f => ?_⟩
  · refine (congrArg Env.out a.1).trans (List.append_right_eq_self.2 ?_)
    simp only [List.flatMap_eq_nil_iff]
    exact fun y m g mg => by simp [q y m g mg]
  · show Quiet (stateOf z)
    rw [show stateOf z = _ from congrArg Prod.snd a.1]
    unfold State.knows
    split
    · exact q
    · rename_i g f
      exact q.write fun j => by
        by_cases e : j = k <;> simp [Gather.set, e, q.held (List.mem_of_find?_eq_some (Option.filter_eq_some_iff.1 f).1)]
  obtain ⟨hold, passed⟩ := H κ i keys sign p head k a b c d f
  refine ⟨fun votes v => spec_mono (hold votes v) fun ⟨_, z, e'⟩ a => ?_, fun c o u v => spec_mono (passed c o u v) fun ⟨z, e'⟩ a => ?_⟩
  · have a := a.2.2
    unfold State.hold at a
    split at a
    · exact ⟨congrArg (·.2.2.out) a, (show stateOf z = _ from congrArg (·.2.1) a) ▸ q⟩
    · rename_i t
      simp only [State.form, show (scopeOf K x).forms = false from off, show ∀ o : Option Gather, o.filter (fun _ => false) = none from
        fun o => by cases o <;> rfl] at a
      refine ⟨congrArg (·.2.2.out) a, (show stateOf z = _ from congrArg (·.2.1) a) ▸ (q.admit t).1.write ?_⟩
      exact List.foldlRecOn (motive := fun r : List ℕ × Gather => ∀ j, (r.2.kind j).unseen = none) _ _ (q.admit t).2
        fun r hr v _ => add_quiet hr k _ _
  · have a := a.2.2
    rw [State.passed, if_pos off] at a
    exact ⟨congrArg (·.2.out) a, (show stateOf z = _ from congrArg (·.1) a) ▸ q⟩
end Refine.ChainLocked.Laws
