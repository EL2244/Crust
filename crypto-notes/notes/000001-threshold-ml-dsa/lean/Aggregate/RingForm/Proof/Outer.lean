import Aggregate.Outer.Proof.Built
import Aggregate.Outer.Proof.Reader.Sound
import Aggregate.RingForm.Statement.Outer
open Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.Fields

/-!
# The outer proof of the ring form extracts, for classical and quantum provers
-/

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 300

noncomputable section
namespace Aggregate.RingForm.Outer
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.KeyLists Aggregate.Reader Aggregate.Outer
open Compressed (DB)
open Aggregate.Iop.CompileOuter (Words wordGame kindOf)
open Aggregate.Iop.Entries (Bytes Entry Call classOf)

variable (F : Fixed Nw)

theorem calls_check (x : Claim) : (prog (check F x)).Calls (fun _ => true) 1691 :=
  ⟨by simp, fun i₀ => by simpa [cc] using calls_prog (parse_calls F i₀ ⟨x.shown, x.call, x.bytes⟩)⟩

theorem parse_parts {g : Cell Srt → Val} {i₀ : Val} {o : Given (X F)} {r} (h : (parse F i₀ o).on g = some r) :
    r.1 = (fun c => entryOf ((o.bytes.drop (1 + c * entryLen (listSize o.com))).take (entryLen (listSize o.com)))) ∧
      r.2.1 = pt (wordsOf (o.bytes.drop (1 + (X F).k (o.bytes.headD 0) * entryLen (listSize o.com)))) := by
  unfold parse at h
  simp only [Calls.on] at h
  split_ifs at h with h1
  · cases hk : kindOf (o.bytes.headD 0) with
    | none => rw [hk] at h; cases h
    | some kd =>
      rw [hk, Option.elim_some, on_bind] at h
      obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ch, -, h⟩ := Option.map_eq_some_iff.1 h
      subst h
      exact ⟨rfl, rfl⟩
  · cases h

theorem roll_short {call : Call} (h : Short207 call) (s : Shape) (e : Entry) :
    ∀ M ∈ call.msgList s e, M.length ≤ 207 := fun M hM => by
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hM
  exact message_short (call := call) (by revert h; cases call <;> exact id) _ _

theorem passes_of (hF : Fid F (X F)) {i₀ : Fin 110 → Word} {a : Seen (X F)} (h : Tested F (X F) i₀ a)
    {w : ℕ → Fields.K} (hw : (sysOf F a.cls (a.stmt F)).Witness w) :
    Passes F (X F) a.com ⟨a.cls, a.nm, a.acc, w⟩ := by
  obtain ⟨-, hs, hst, -, -, -, hacc⟩ := h
  obtain ⟨r1, r2⟩ := hF a.com a.cls a.nm a.acc w hs.1 hw
  refine ⟨hs, fun c hc => ⟨hst.2.2.1 c hc, show (a.call.msgList _ (a.part c)).length = #(a.part c).bm by
    simp [Call.msgList], roll_short hst.2.1 _ _⟩,
    fun i hi => (hw.2.1.2.2 i hi).trans (getD_word _ _), r1, r2, hacc⟩

/-- An accepting check whose extracted witness fails the relation shows a lost run of the game of Theorem OB, or two
cells of one label with one key. -/
theorem lost_of (hF : Fid F (X F)) (hE : ExtOk F (X F)) {x : Claim} {R D L : Log} {r}
    (hr : (check F x).Ends R (some r)) (hD : R.Within D)
    (hL : ∀ c p, c.label = .pos p → p.tree = 1 → L c = D c) (hno : ¬ Relation F x (extract F R L x)) :
    Lost (wordGame Nw F.e F.e4 F.Ms (X F).len) (reading F (X F)).check Fields.cm R D ∨
      (oracle F (X F)).system.sys.ST D := by
  obtain ⟨i₀, hid, hp⟩ := hr
  set o : Given (X F) := ⟨x.shown, x.call, x.bytes⟩
  have hon : (parse F i₀ o).on (fillZero R) = some r := on_of_ends hp
  have hcheck : (check F x).on (fillZero R) = some r := by
    show (parse F (fillZero R (.keys x.com)) o).on _ = _
    rw [show fillZero R (.keys x.com) = i₀ by simp [fillZero, hid]]
    exact hon
  obtain ⟨ht, -, hcls⟩ := parse_sound F (fillZero R) i₀ o r hon
  obtain ⟨he, ha⟩ := parse_parts F hon
  have hlog : (seen F (fillZero R) i₀ o r).log.Within R := log_within hp _ fun _ _ h => by cases h
  refine miss_lost F (X F) hE ht hlog hid hD hL fun ⟨hc, w, hw, hwit⟩ => hno ?_
  have hx : extract F R L x = w := by
    unfold extract
    rw [show (check F x).on (fun c => (R c).getD 0) = some r from hcheck]
    simp only [Option.elim_some]
    rw [show x.cls = r.2.2.chain.cls from hcls.symm]
    have hw' : F.ext r.2.2.chain.cls x.shown r.2.2.chain.start.msg
        (firstWord F (X F) ⟨⟨x.shown, x.call, x.bytes⟩, r.1, r.2.1, r.2.2, R⟩ L) = some w := hw
    rw [hw']
    rfl
  rw [hx]
  have hcom : x.shown = x.com := hc
  have hcl : x.cls = (seen F (fillZero R) i₀ o r).cls := hcls.symm
  have hes : x.entries = (seen F (fillZero R) i₀ o r).part := he.symm
  have hacc : x.acc F = (seen F (fillZero R) i₀ o r).acc := ha.symm
  refine ⟨hcom, ?_, ?_⟩
  · rw [hcl, hes, ← hcom]
    exact ht.2.2.1
  · have := passes_of F hF ht hwit
    have hsh : (X F).shape (seen F (fillZero R) i₀ o r).cls = classOf (listSize x.shown) := ht.2.1.2.1
    unfold Seen.nm at this
    rw [hsh] at this
    unfold Claim.bundle Claim.names
    rw [hcl, hes, hacc, ← hcom]
    exact this

theorem fails (hF : Fid F (X F)) (hE : ExtOk F (X F)) :
    (core F).plain.Fails 1691 fun R D => (oracle F (X F)).Err R D ∨ (oracle F (X F)).system.sys.ST D := by
  refine ⟨fun x π => Aggregate.calls_bind (b := 0) (f := fun a => .ret (a ≠ none)) (calls_check F x) fun _ => trivial,
    fun x π R D hacc hw hno => ?_⟩
  obtain ⟨a, ha, hb⟩ := ends_bind (p := prog (check F x)) (f := fun a => .ret (a ≠ none)) hacc
  cases a with
  | none => exact absurd rfl (of_eq_true hb)
  | some r =>
    rw [← lost_eq]
    exact lost_of F hF hE (ends_prog ha) hw (fun _ _ _ _ => rfl) hno

theorem fits : ∀ b, ∀ kd ∈ kindOf b, (X F).len b ≤ 2 ^ kd.sl := (each_ok F).fits

theorem bounds (hF : Fid F (X F)) (hE : ExtOk F (X F)) : ((core F).keyed cv).Bounds (nums 241) 1692 :=
  Proof.compile Srt _ (oracle F (X F)) _ _ (core F) cv 1691 (pinned_rules
    (word_uniform Nw F.e F.e4 F.Ms (X F).len) (word_ok Nw F.e F.e4 F.Ms (X F).len (fits F)))
    (nums_ok 241) (fails F hF hE)

theorem extracts (hF : Fid F (X F)) (hE : ExtOk F (X F)) : (system F).Extracts error := fun n P hP =>
  ((bounds F hF hE).1 n P hP).trans (le_of_eq (by simp [error, nums]; ring))

theorem _root_.Aggregate.RingForm.Proof.extracts_all : Extracts := fun F hF hE => extracts F hF hE

theorem _root_.Aggregate.RingForm.Proof.extracts_quantum : ExtractsQuantum := by
  intro F hF hE i g a e ha he
  obtain rfl : i = inferInstanceAs (Fintype (Option (Fin 8 → Word) × Cell Srt)) := Subsingleton.elim _ _
  intro W _ K P ψ q d n hP hψ
  refine (@(bounds F hF hE).2 g a e ha he W _ K P ψ q d n hP hψ).trans (le_of_eq ?_)
  simp [quantumError, nums, div_eq_mul_inv]

theorem fid_pinned (sol : Solver) : Fid (pinned F (X F) sol) (X (pinned F (X F) sol)) :=
  fun _ _ _ _ _ _ hw => ⟨⟨hw.1, hw.2.1.1, hw.2.1.2.1, hw.2.2⟩, trivial⟩

theorem _root_.Aggregate.RingForm.Proof.extracts_closed : ExtractsClosed :=
  ⟨solver_exists, fun F sol hs => ⟨extracts _ (fid_pinned F sol) (extOk_pinned F (X F) hs),
    Proof.extracts_quantum _ (fid_pinned F sol) (extOk_pinned F (X F) hs)⟩⟩

end Aggregate.RingForm.Outer
