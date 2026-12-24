import Refine.Seed.Proof.BatchTop.Machine.LateTools

/-! # The steps after the digits, on both sides -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Plan Env Member Body Ctx Step Inbox Got Post Part Point Dealing Slot Host Scene Act active nameOf
  runOf frameOf countedOf seedOf context view under catchUp recorded seedsIn joinsIn trueDeal trueShare trueSlices trueRead
  keyPair capsule streamTo sharing parts dealing checked nodes valuesOf maskedOf extract slices note late)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (Wide rising parties present following packF unpackF setOfPoints words octets numbers sourceOf)
open _root_.Refine.Seed.SessionTop (Block ofBlock toBlock Posts fit vec ringOf ran Ct Vk Msg ctBytes tabled decoded)
open _root_.Refine.Seed.SessionTop.Proof.Machine (Bytes)
open _root_.Refine.Seed.Batch.Proof (Inv Core Many Joined Noted Under)
attribute [local irreducible] rising ofBlock toBlock List.ofFn vec keysWidth ranks squaresList

variable {st : setup.Setup} {G : Given st}

namespace Setting
open Late
variable {S : Setting G} (f : S.Fine) (calm : S.Calm)
include f calm

theorem spreadKeys_rel (hl : S.m.last = some .digits) :
    S.Rel (_root_.Seed.Phase.spreadKeys S.qA (env S.H st S.π) S.d S.XA) (_root_.Seed.Phase.spreadKeys S.q S.e S.m S.X) := by
  have hr : S.m.last ≠ some .reveal := by simp [hl]
  obtain ⟨ρ, e⟩ := S.H_eq
  have key : ∀ (gA gB : F → Option (Fin (keys st * 44) → F)), gA = gB →
      S.Rel ((decDigits st gA).bind fun W => S.m.values.bind fun a => S.m.squares.bind fun u =>
        let sl := (S.e.tails.map fun t => slices (τ := τ G) S.A (S.q.lin u (W 0) (a, t) + S.q.const u (W 0))).getD fun _ => none
        _root_.Seed.Phase.post S.qA { S.d with digits := some (W 0) } .spreadKeys
          (.spreadKeys (S.e.tails.map fun _ l => S.qA.slice (sl l))) (fun _ => none) sl)
      ((decDigits st gB).bind fun W => S.m.values.bind fun a => S.m.squares.bind fun u =>
        let sl := (S.e.tails.map fun t => slices (τ := τ G) S.A (S.q.lin u (W 0) (a, t) + S.q.const u (W 0))).getD fun _ => none
        _root_.Seed.Phase.post S.q { S.m with digits := some (W 0) } .spreadKeys
          (.spreadKeys (S.e.tails.map fun _ l => S.q.slice (sl l))) (fun _ => none) sl) := by
    rintro g _ rfl
    rcases decDigits st g with _ | W
    · rfl
    rcases S.m.values with _ | a
    · rfl
    rcases S.m.squares with _ | u
    · rfl
    refine rel_posted (by simp) ?_ rfl rfl (context_last f hr hl) (by simp [context]) rfl ?_
    · refine Eq.symm ((dn_d f ?_ ?_ ?_).trans ?_) <;> rfl
    · rcases S.e.tails with _ | t <;> rfl
  unfold _root_.Seed.Phase.spreadKeys
  rw [activeD, actB S.m rfl, tails_is e f.ok, show S.qA.lin = S.q.lin from lin_is e,
    show S.qA.const = S.q.const from const_is e]
  refine key _ _ (funext fun l => ite_both fun _ => ?_)
  rcases bodies f hr (reads_it hl) l with ⟨e1, e2⟩ | ⟨x, a, c, a', c', -, e1, e2⟩ <;> rw [e1, e2]
  cases bodyA S.T S.y S.m S.j .digits l x <;> rfl

omit calm in
theorem went_late {s} (hl : S.m.last = some s) (hs : 24 ≤ number s) : S.m.went = true ∧ 0 < keysWidth (st := st) (S.m.squares.getD 0) := by
  have w : S.m.went = decide (24 ≤ last st (down S.h S.T S.Nm [] S.m S.t S.j)) := (core f).went
  rw [Batch.Proof.last_some (m := down S.h S.T S.Nm [] S.m S.t S.j) hl, decide_eq_true hs] at w
  refine ⟨w, ?_⟩
  have : ranks (st := st) (S.m.squares.getD 0) ≠ [] := fun e => f.live (.inr (.inr (.inr (.inr ⟨w, e⟩))))
  have := List.length_pos_iff.2 this
  have := f.ok.2.1.2.1
  have := f.ok.2.1.2.2.1
  unfold keysWidth columnsOf
  exact Nat.div_pos (by omega) (by omega)

/-- A slice of the keys that came has the digest at the reader's place, on both sides. -/
theorem keys_came (hl : S.m.last = some .spreadKeys) {l x} (hx : S.P .spreadKeys l = some x) {z}
    (hz : (bodyOf S.H st S.π S.d .spreadKeys l x).2.2 = some z) :
    S.qA.slice (some z) = .inl (Batch.digestsOf S.H st x.parts S.j) ∧
      S.q.slice (some z) = sliceUp S.h (Batch.digestsOf S.H st x.parts S.j) := by
  have hn : S.m.last ≠ some .join ∧ S.m.last ≠ some .reveal := by simp [hl]
  obtain ⟨ρ, e⟩ := S.H_eq
  obtain ⟨w1, w2⟩ := went_late f hl (by decide)
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hz
  obtain ⟨p, hp, hu⟩ := Option.bind_eq_some_iff.1 hu
  have pa : S.PA .spreadKeys l = some x :=
    (posts_same f hn (reads_it hl) (context_digest f (reads_it hl)) l).trans hx
  have fit := (fitted f calm.clashes hl (by decide) pa hp).2
  have hb := (P_bytes f.bytes hx).2 p hp
  have h1 : S.H.S.part p = S.h (.slice (some (columns st u))) := by
    have ne : p ≠ [] := fun n => by
      have := (Session.Proof.unpackF_some hu).1
      rw [n, packedLen] at this
      simp only [List.length_nil] at this
      have : 0 < keysWidth (st := st) (S.d.squares.getD 0) := w2
      omega
    rw [part_late e (by simp [hl]), if_neg ne, w1, if_pos rfl, show unpackF p (keysWidth (S.m.squares.getD 0)) = _ from hu]
    rfl
  have mk := calm.came .spreadKeys l (S.K .spreadKeys, gotUp S.h S.T S.g.known S.m S.j .spreadKeys l x)
    (Option.map_eq_some_iff.2 ⟨x, hx, rfl⟩) (columns st u) (by
      rw [bodyOf_known hn] at hz
      unfold gotUp
      dsimp only
      rw [if_neg (by simp [hl])]
      exact hz)
  simp only [marks, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false, not_or] at mk
  refine ⟨?_, ?_⟩
  · show Sum.inl (S.H.S.part (sliceBytes (if S.d.went then keysWidth (S.d.squares.getD 0) else width st) _)) = _
    rw [show S.d.went = true from w1, if_pos rfl, Batch.Proof.sliceBytes_columns (Batch.Proof.keysWidth_le _) hb hu, fit]
  · rw [fit, h1, sliceUp, if_neg (not_or.2 ⟨mk.1, mk.2.1⟩), if_neg mk.2.2]; rfl

theorem gatherKeys_rel (hl : S.m.last = some .spreadKeys) :
    S.Rel (_root_.Seed.Phase.gatherKeys S.qA (env S.H st S.π) S.d S.XA) (_root_.Seed.Phase.gatherKeys S.q S.e S.m S.X) := by
  have hn : S.m.last ≠ some .join ∧ S.m.last ≠ some .reveal := by simp [hl]
  have key : ∀ (gA gB : F → Option (Columns st → F)), gA = gB →
      S.Rel (if ¬ st.plan.timely ∧ decCol st S.m.squares gA = none then none else
        _root_.Seed.Phase.post S.qA S.d .gatherKeys (.gatherKeys ((decCol st S.m.squares gA).map (· 0))))
      (if ¬ st.plan.timely ∧ decCol st S.m.squares gB = none then none else
        _root_.Seed.Phase.post S.q S.m .gatherKeys (.gatherKeys ((decCol st S.m.squares gB).map (· 0)))) := by
    rintro g _ rfl
    split
    · rfl
    refine rel_posted (by simp) ?_ rfl rfl (context_last f hn.2 hl) (by simp [context]) rfl rfl
    refine Eq.symm ((dn_d f ?_ ?_ ?_).trans ?_) <;> rfl
  unfold _root_.Seed.Phase.gatherKeys
  rw [activeD, actB S.m rfl, meA]
  refine key _ _ (funext fun l => ite_both fun _ => ?_)
  rw [view_same f hn (reads_it hl), view_up f hn.2]
  rcases hx : S.P .spreadKeys l with _ | x
  · rfl
  have k := fun z => keys_came f calm hl hx (z := z)
  have hj : S.j ∈ committee st := (mem_sdiff.1 (mine_in f (by simp [hl]))).1
  simp only [Option.map_some, gotUp, if_neg (show ¬ S.m.last ≠ some .spreadKeys by simp [hl]), ← bodyOf_known hn]
  unfold bodyOf at k ⊢
  dsimp only at k ⊢
  generalize Option.map (columns st) _ = c at k ⊢
  by_cases hp : x.parts = []
  · rw [if_pos hp]; rfl
  rw [if_neg hp]
  rcases c with _ | z
  · rfl
  show Option.filter _ (some z) = Option.filter _ (some z)
  rw [Option.filter_some, Option.filter_some]
  exact (if_pos (@decide_eq_true _ (_) (k z rfl).1)).trans
    (if_pos (@decide_eq_true _ (_) ((k z rfl).2.trans (if_neg (not_not.2 hj)).symm))).symm

theorem show_rel (hl : S.m.last = some .gatherKeys) :
    S.Rel (_root_.Seed.Phase.«show» S.qA S.d S.XA) (_root_.Seed.Phase.«show» S.q S.m S.X) := by
  have hr : S.m.last ≠ some .reveal := by simp [hl]
  obtain ⟨ρ, e⟩ := S.H_eq
  have key : ∀ (gA gB : F → Option (Columns st → F)), gA = gB →
      S.Rel ((decCol st S.m.squares gA).bind fun W => S.m.squares.bind fun u => S.m.digits.bind fun w =>
        _root_.Seed.Phase.post S.qA { S.d with opened := some (_root_.Seed.Phase.listOf (τ := τ G) W) } .show
          (.show (S.q.root u w (_root_.Seed.Phase.listOf (τ := τ G) W))))
      ((decCol st S.m.squares gB).bind fun W => S.m.squares.bind fun u => S.m.digits.bind fun w =>
        _root_.Seed.Phase.post S.q { S.m with opened := some (_root_.Seed.Phase.listOf (τ := τ G) W) } .show
          (.show (S.q.root u w (_root_.Seed.Phase.listOf (τ := τ G) W)))) := by
    rintro g _ rfl
    rcases decCol st S.m.squares g with _ | W
    · rfl
    rcases S.m.squares with _ | u
    · rfl
    rcases S.m.digits with _ | w
    · rfl
    refine rel_posted (by simp) ?_ rfl rfl rfl (by simp [context]) rfl rfl
    refine Eq.symm ((dn_d f ?_ ?_ ?_).trans ?_) <;> rfl
  unfold _root_.Seed.Phase.«show»
  rw [activeD, actB S.m rfl, show S.qA.root = S.q.root from root_is e]
  refine key _ _ (funext fun l => ite_both fun _ => ?_)
  rcases bodies f hr (reads_it hl) l with ⟨e1, e2⟩ | ⟨x, a, c, a', c', -, e1, e2⟩ <;> rw [e1, e2]
  cases bodyA S.T S.y S.m S.j .gatherKeys l x <;> rfl
end Setting

end Refine.Seed.BatchTop.Proof.Machine
