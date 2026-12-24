import Refine.Nunatak.Proof.Signer.OpenSecond
import Refine.Nunatak.Proof.Signer.All
/-! # The start of a run, and round 0 -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open _root_.Nunatak.Adder (Bit bit Slot carryAt)

theorem begun : Begun := fun W _ _ _ _ _ R B =>
  ⟨fun me => open_first_spec W proofs.laws proofs.proves R (fun _ => methods W R proofs) B me,
    fun me => open_second_spec W proofs.laws proofs.proves R (fun _ => methods W R proofs) B me⟩

theorem eq_of_spec {α : Type} {m : Result α} {a : α} (h : m ⦃ r => r = a ⦄) : m = ok a := by
  obtain ⟨_, e, rfl⟩ := WP.spec_imp_exists h; exact e
theorem read_begin_spec [nunatak.Ext] (W : Words64) (y : Slice U8) (hy : y.val.length < 2 ^ 30) :
    nunatak.engine.read_begin y ⦃ r => match r with
      | .Ok (r, n) => ∃ p, IsPlan r p ∧ p.Ok ∧ bytes y.val = planBytes p ++ bytes n.val
      | .Err e => e = .Malformed ∧ ∀ (p : Plan) (n : Bytes), p.Ok → p.old.Nodup → n.length = 32 → bytes y.val ≠ planBytes p ++ n ⦄ := by
  have room := wide_words W
  have ly : (bytes y.val).length = y.val.length := by simp [bytes]
  unfold nunatak.engine.read_begin
  step with forms.decode y 0#usize hy (by simp) as ⟨o, ho⟩
  rcases o with _ | ⟨r, a⟩
  · simp only [core.option.Option.ok_or, res_branch_err, res_back, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨rfl, fun p n ok o _ e => ho p ok o ⟨n, e.symm⟩⟩
  obtain ⟨p, h, ok, ⟨rest, pre⟩, ha⟩ := ho
  replace pre : planBytes p ++ rest = bytes y.val := pre
  have len := congrArg List.length pre
  rw [List.length_append] at len
  replace ha : a.val = (planBytes p).length := by simpa using ha
  simp only [core.option.Option.ok_or, res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
  step as ⟨b, hb⟩
  split
  · refine (WP.spec_ok _).2 ⟨rfl, fun p' n ok' _ ln e => ?_⟩
    rw [e, planBytes_eq, planBytes_eq] at pre
    have := congrArg List.length (Raw.enc_inj (rawOf_fits ok) (rawOf_fits ok') pre).2
    scalar_tac
  have lr : rest.length = 32 := by scalar_tac
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut, Std.uncurry_apply_pair]
  step as ⟨s, hs, hs'⟩
  have ls : s.val.length = 32 := by rw [hs]; simp; omega
  step as ⟨t, ht⟩
  refine ⟨p, h, ok, ?_⟩
  rw [ht, Array.from_slice_val _ _ ls, hs, ← pre, ha]
  congr 1
  rw [show ∀ n, bytes (y.val.drop n) = (bytes y.val).drop n by simp [bytes, List.map_drop], ← pre, List.drop_left]
theorem rounded : Rounded := fun W _ => {
  begin := fun r p n h ok => by
    have room := wide_words W
    unfold nunatak.engine.begin
    step with forms.encode r p h ok as ⟨out, ho⟩
    have l : out.val.length < 2 ^ 20 := by
      have := requestBytes_length (rq := ⟨p, 0, 0⟩) (Array.repeat 64#usize 0#u8) ok
      have e := congrArg List.length ho
      simp only [requestBytes, List.length_append, bytes, List.length_map] at this e; omega
    simp only [Std.lift, bind_tc_ok]
    step as ⟨z, hz⟩
    rw [← ho, hz]; simp [bytes]
  readBegin := read_begin_spec W
  tag := fun k sid _ s seed i a b e => e ▸ forms.tag k sid s seed i b a
  noRequest := fun keys x old y w short no => eq_of_spec (by
    unfold nunatak.engine.open_first
    simp only [zeroize.Zeroizing.new, bind_tc_ok]
    step with forms.readRequest keys.tr x short as ⟨o, ho⟩
    rcases o with _ | ⟨r, n₁, n₂⟩
    · simp [core.option.Option.ok_or]
    · obtain ⟨rq, ip, ok, -, -, e⟩ := ho
      exact absurd e (no rq ok ip.once))
  notFirst := fun keys x old y w rq ok once hx no => eq_of_spec (by
    have short : x.val.length < 2 ^ 30 := by
      have := requestBytes_length keys.tr ok; rw [← hx] at this; simp [bytes] at this; omega
    unfold nunatak.engine.open_first
    simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step with forms.readRequest keys.tr x short as ⟨o, ho⟩
    rcases o with _ | ⟨r, n₁, n₂⟩
    · exact absurd hx (ho rq ok once)
    obtain ⟨rq', h, ok', -, -, e⟩ := ho
    obtain rfl : rq = rq' := requestBytes_inj ok ok' (hx.symm.trans e)
    simp only [core.option.Option.ok_or, res_branch_ok, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · exact (WP.spec_ok _).2 rfl
    rename_i same
    have one := h.roles.2.1
    have two := h.lengths.1
    rw [if_pos (by rcases no with no | no <;> scalar_tac)]
    exact (WP.spec_ok _).2 rfl)
  notSecond := fun keys plan n₁ n₂ old y no => by
    rw [open_second_eq]
    simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    split
    · rfl
    rename_i same
    rw [if_pos (no.elim (fun no => absurd (by simpa using no.symm) same) fun no => by scalar_tac)] }

end Refine.Nunatak.Engine.Exchange
