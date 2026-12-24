import Refine.PingoHelped.Proof.Dealt.Steps.AnswerKeys
import Refine.PingoHelped.Proof.Dealt.Steps.Frame
import Refine.Pingo.Proof.Steps.Prove.Parts
import Refine.PingoHelped.Proof.Dealt.Points
/-! # Answer on dealt masks: the check of each proof -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open AdjoinRoot (of)
open dealt.session.block
namespace An
open Refine.Pingo.An

theorem bind_ok {β δ : Type} {p : P β} {f : β → P δ} {s v} (h : ((p >>= f) s).run = some (.ok v)) :
    ∃ a s', (p s).run = some (.ok (a, s')) ∧ (f a s').run = some (.ok v) := by
  rw [run_bind] at h
  rcases e : (p s).run with _ | _ | ⟨a, s'⟩ <;> rw [e] at h
  · cases h
  · cases h
  · exact ⟨a, s', rfl, h⟩
theorem mapM_length {α β : Type} {f : α → Option β} {l : List α} {v} (h : l.mapM f = some v) : v.length = l.length := by
  induction l generalizing v with
  | nil => cases h; rfl
  | cons a l ih =>
    rw [List.mapM_cons] at h
    rcases e : f a with _ | x <;> rw [e] at h <;> try cases h
    rcases e' : l.mapM f with _ | y <;> rw [e'] at h <;> cases h
    simp [ih e']
theorem body_out {s y r} (h : (proofBody s).run = some (.ok (y, r))) : r = [] ∧ y.masked.length = 405 := by
  unfold proofBody body at h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  obtain ⟨m, _, hm, h⟩ := bind_ok h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  obtain ⟨_, s1, hd, h⟩ := bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  obtain ⟨_, _, -, hm⟩ := bind_ok hm
  rw [run_done] at hd; rw [run_orElse] at h2 hm; rw [run_need] at h3
  split at hd <;> cases hd
  split at h3 <;> cases h3
  cases h
  generalize getBits _ _ = g at h2
  cases g <;> cases h2
  generalize e : getAll _ _ = g at hm
  cases g <;> cases hm
  exact ⟨‹_›, by simpa using mapM_length e⟩

abbrev Parsed := Bytes × List Bytes × Bytes × ℕ × Body
def parse (S : Signer) : P Parsed := do pure (← take 32, ← many S.depth (take 64), ← take 64, ← score', ← within (← take 4980) proofBody)
def ProofIs (S : Signer) (pr : session.block.Proof) (y : Parsed) : Prop := bytes pr.salt.val = y.1 ∧ pr.path.val.map (bytes ·.val) = y.2.1 ∧ y.2.1.length = S.depth ∧
  bytes pr.root.val = y.2.2.1 ∧ pr.chi.val = y.2.2.2.1 ∧ IsBody pr.body y.2.2.2.2
/-- The drafts that were formed ahead and wait for the places from q on, last place first. -/
def AheadAt (S : Signer) (O : Outside) (pid : Bytes) (b q : ℕ) (v : List deal.Drafts) : Prop := v = [] ∨
  List.Forall₂ (fun d p => ∃ y ∈ O.drafts (S.blockDeal pid b p), IsDrafts S.j d y) v.reverse (S.others.filter (q ≤ ·))
theorem others_from : ∀ j < 25, ∀ q < 25, ((List.range 25).filter (· ≠ j)).filter (q ≤ ·) =
    (if q = j then [] else [q]) ++ ((List.range 25).filter (· ≠ j)).filter (q + 1 ≤ ·) := by decide +kernel
/-- The call after one more place: it keeps all but drafts and blinds. -/
def Moved (S : Signer) (O : Outside) (pid : Bytes) (q : ℕ) (call call' : Call) (bl : List (K × L)) (w : Drafts) : Prop :=
  call' = { call with ahead := call'.ahead, blinds := call'.blinds } ∧ AheadAt S O pid call.b.val (q + 1) call'.ahead.val ∧
  AreKL call'.blinds.val.val (bl ++ if q ≤ 12 then [(kAt w.1 462, lOf w.2)] else [])

theorem keep_spec (hw : Words64) (call : Call) (bl) (hb : AreKL call.blinds.val.val bl) (hl : bl.length ≤ 25) (q : ℕ) (x : Slice fp.Fp) (z : Slice U8) (w : Drafts)
    (hx : AreFp x.val w.1) (hz : nats z.val = w.2) (l1 : w.1.length = if q ≤ 12 then 465 else 462) (l2 : w.2.length = if q ≤ 12 then 51 else 0) :
    keep_blinds call x z ⦃ r => r = { call with blinds := r.blinds } ∧ AreKL r.blinds.val.val (bl ++ if q ≤ 12 then [(kAt w.1 462, lOf w.2)] else []) ⦄ := by
  have xl := hx.length_eq
  have zl : z.val.length = w.2.length := by rw [← hz]; simp
  have := hb.length_eq
  unfold keep_blinds
  step with masks_is as ⟨i, hi⟩
  split
  · rename_i up
    have le : q ≤ 12 := by by_contra h; rw [if_neg h] at l1; scalar_tac
    rw [if_pos le] at l1 l2 ⊢
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
    step with masks_is as ⟨i2, hi2⟩
    step with (elements hw).2.2.1 x _ i2 hx (by scalar_tac) as ⟨e, he⟩
    step with (binary hw).2.2.2.1 z (by scalar_tac) as ⟨b, hb'⟩
    refine spec_bind (alloc.vec.Vec.push_spec call.blinds.val (e, b) (by have := @usize_big; omega)) fun v hv => (spec_ok _).2 ⟨rfl, ?_⟩
    show AreKL v.val _
    rw [hi2] at he
    rw [hz] at hb'
    rw [hv]
    exact List.rel_append hb (.cons ⟨he, hb'⟩ .nil)
  · rename_i up
    have le : ¬ q ≤ 12 := fun h => up (show i.val < x.val.length by split at l1 <;> omega)
    rw [if_neg le, List.append_nil]
    exact (spec_ok _).2 ⟨rfl, hb⟩

variable [Dealing] {key : key.dealt.Key} {S : Signer} {O : Outside} {live ℓ} (c : Ctx key S O live ℓ)
include c
theorem depth_le : S.depth ≤ 16 := (Nat.clog_le_iff_le_pow (by norm_num)).2 c.layout.2.2.2.1.le
theorem decode_does (x : Slice U8) : Doing (ProofIs S) (decode ℓ x) (within (bytes x.val) (parse S)) := by
  intro s
  rw [Refine.Pingo.run_within, Option.map_eq_bind]
  unfold decode parse
  refine rs (reader_new_spec x) fun r ⟨_, h0⟩ => ?_
  rw [run_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine (array_reads h0 32#usize).bind (fun salt r1 v1 s1 _ a1 h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine rs (depth_spec c.words ℓ.attempts (by have := c.layout.2.1; have := c.layout.2.2.2.1; omega)) fun d hd => ?_
  rw [run_bind, Option.bind_eq_bind, Option.bind_assoc, show S.depth = d.val by rw [hd, c.layout.2.1]; rfl]
  refine (arrays_reads h1 64#usize d).bind (fun path r2 v2 s2 _ a2 h2 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [run_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine (array_reads h2 64#usize).bind (fun root r3 v3 s3 _ a3 h3 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [run_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine (score_reads h3).bind (fun chi r4 v4 s4 _ a4 h4 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine rs body_is fun n hn => ?_
  rw [run_bind, Option.bind_eq_bind, Option.bind_assoc, ← hn]
  refine (take_reads h4 n).bind (fun z r5 v5 s5 _ a5 h5 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [run_bind, Refine.Pingo.run_within, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc, Option.bind_assoc, ← a5.1]
  refine Runs.bind (bodies c.words z).1 ?_
  rintro (b | e) (e' | ⟨y, rest⟩) hy hb <;> simp only [Res] at hb
  · obtain ⟨rfl, -⟩ := body_out hy
    simp only [branch_ok, bind_tc_ok]
    refine rs (done_spec h5) ?_
    rintro _ rfl
    by_cases q : s5 = []
    · subst q
      have : ProofIs S ⟨salt, path, root, chi, b⟩ (v1, v2, v3, v4, y) := ⟨a1, a2.1, by rw [a2.2, hd, c.layout.2.1]; rfl, a3, a4.1, hb⟩
      simp only [if_true, branch_ok, bind_tc_ok, Function.comp, Option.bind_some, run_pure]
      exact Runs.ok (And.intro this rfl)
    · simp only [if_neg q, branch_err, bind_tc_ok, residual_err, Function.comp, if_true, Option.bind_some, run_pure]
      exact Runs.ok rfl
  · subst hb
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl

end An

end Refine.PingoHelped.Dealt
