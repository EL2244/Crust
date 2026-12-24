import Aggregate.Outer.Proof.Compile
import Aggregate.Outer.Proof.KeyLists.Top
import Aggregate.Outer.Proof.PinnedReading.Run
import Aggregate.Outer.Proof.Reader.ModCaps
import Aggregate.Outer.Proof.Reader.ModSound
import Aggregate.Outer.Statement.Built
open Aggregate.Iop.CompileOuter Aggregate.Iop.KeyLists Aggregate.Iop.Mod.Compiled Aggregate.Reader.Mod

/-!
# The built outer proof extracts, for classical provers
-/

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 300

noncomputable section
namespace Aggregate.Outer
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme Aggregate.Reader Aggregate.Reader.Mod Aggregate.Bridge
open Compressed (DB)
open Aggregate.Iop.CompileOuter (Words wordGame)
open Aggregate.Iop.Entries (Bytes Entry Call)
open Aggregate.Iop.KeyLists (Solver getD_word)
open Aggregate.Iop.Mod.Indices (classOf)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open scoped ENNReal

noncomputable instance cellsFintype : Fintype (Cell Srt) := @Fintype.ofFinite _ (finite_cells _)

/-! ## Programs of hash calls -/

/-- The logged value at each cell, and zero elsewhere. -/
def fillZero (R : Log) : Cell Srt → Val := fun c => (R c).getD 0

theorem on_of_ends {O : Type} {R : Log} : ∀ {p : Calls O} {o : O}, p.Ends R o → p.on (fillZero R) = o
  | .ret _, _, h => h
  | .call c n, _, ⟨u, hu, h⟩ => by
    show (n (fillZero R c)).on _ = _
    rw [show fillZero R c = u by simp [fillZero, hu]]
    exact on_of_ends h

theorem log_within {O : Type} {R : Log} : ∀ {p : Calls O} {o : O}, p.Ends R o → ∀ D₀ : Log, D₀.Within R →
    (p.log (fillZero R) D₀).Within R
  | .ret _, _, _, _, h => h
  | .call c n, _, ⟨u, hu, h⟩, D₀, h₀ => by
    show ((n (fillZero R c)).log _ (D₀.put c (fillZero R c))).Within R
    rw [show fillZero R c = u by simp [fillZero, hu]]
    refine log_within h _ fun c' v hv => ?_
    unfold DB.put at hv
    by_cases e : c' = c
    · subst e; simp at hv; rw [← hv]; exact hu
    · rw [Function.update_of_ne e] at hv; exact h₀ _ _ hv

theorem calls_prog {O : Type} : ∀ {p : Calls O} {k : ℕ} {P : O → Prop}, p.Costs (wt 1) P k →
    (prog p).Calls (fun _ => true) k
  | .ret _, _, _, _ => trivial
  | .call c _, k, _, h => by
    have e : wt 1 c = 1 := by cases c <;> rfl
    rw [Calls.Costs, e] at h
    exact ⟨by simpa using h.1, fun v => by simpa using calls_prog (h.2 v)⟩

theorem calls_check (F : Mod.Scheme.Fixed Nw) (x : Claim) :
    (prog (check F x)).Calls (fun _ => true) 1691 :=
  ⟨by simp, fun i₀ => by simpa [cc] using calls_prog (Mod.parse_calls F i₀ ⟨x.shown, x.call, x.bytes⟩)⟩

/-! ## What an accepting check shows -/

variable (F : Mod.Scheme.Fixed Nw)

theorem on_bind {O O' : Type} (g : Cell Srt → Val) (k : O → Calls O') :
    ∀ p : Calls O, (p.bind k).on g = (k (p.on g)).on g
  | .ret _ => rfl
  | .call _ n => on_bind g k (n _)

theorem parse_parts {g : Cell Srt → Val} {i₀ : Val} {o : Mod.Scheme.Given Nw} {r}
    (h : (Mod.parse F i₀ o).on g = some r) :
    r.1 = (fun c => entryOf ((o.bytes.drop (1 + c * Mod.entryLen (listSize o.com))).take (Mod.entryLen (listSize o.com)))) ∧
      r.2.1 = pt (wordsOf (o.bytes.drop (1 + innerCount (o.bytes.headD 0) * Mod.entryLen (listSize o.com)))) := by
  unfold Mod.parse at h
  simp only [Calls.on] at h
  split_ifs at h with h1
  · cases hk : Mod.Compiled.kindOf own (o.bytes.headD 0) with
    | none => rw [hk] at h; cases h
    | some kd =>
      rw [hk, Option.elim_some, on_bind] at h
      obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ch, -, h⟩ := Option.map_eq_some_iff.1 h
      subst h
      exact ⟨rfl, rfl⟩
  · cases h

theorem passes_of (hF : Fidelity F) {i₀ : Val} {a : Mod.Scheme.Seen Nw} (h : Mod.Scheme.Tested F i₀ a) {w : ℕ → Fields.K}
    (hw : (Mod.Scheme.sysOf F a.cls (a.stmt F)).Witness w) : Mod.Scheme.Passes F a.com ⟨a.cls, a.nm, a.acc, w⟩ := by
  obtain ⟨-, hs, hst, -, -, -, hacc⟩ := h
  refine ⟨hs, fun c hc => ⟨hst.2.2.1 c hc, by simp [Mod.Scheme.Seen.nm, Mod.Indices.Class.msgList], fun M hM => ?_⟩,
    fun i hi => (hw.2.1.2.2 i hi).trans (getD_word _ _), hF a.com a.cls a.nm a.acc w hs.1 hw, hacc⟩
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hM
  have hs := hst.2.1
  exact Entries.message_short (call := a.call) (by revert hs; cases a.call <;> exact id) _ _

/-- An accepting check whose extracted witness fails the relation shows a lost run of the game of Theorem OB, or two
cells of one label with one key. -/
theorem lost_of (hF : Fidelity F) (hE : Mod.Scheme.ExtOk F) {x : Claim} {R D L : Log} {r}
    (hr : (check F x).Ends R (some r)) (hD : R.Within D)
    (hL : ∀ c p, c.label = .pos p → p.tree = 1 → L c = D c) (hno : ¬ Relation F x (extract F R L x)) :
    Mod.Compiled.Lost own (wordGame Nw F.e F.e4 F.Ms len) (Mod.Scheme.reading F) R D ∨ (Mod.Scheme.oracle F).system.sys.ST D := by
  obtain ⟨i₀, hid, hp⟩ := hr
  set o : Mod.Scheme.Given Nw := ⟨x.shown, x.call, x.bytes⟩
  have hon : (Mod.parse F i₀ o).on (fillZero R) = some r := on_of_ends hp
  have hcheck : (check F x).on (fillZero R) = some r := by
    show (Mod.parse F (fillZero R (.keys x.com)) o).on _ = _
    rw [show fillZero R (.keys x.com) = i₀ by simp [fillZero, hid]]
    exact hon
  obtain ⟨ht, -, hcls⟩ := parse_sound F (fillZero R) i₀ o r hon
  obtain ⟨he, ha⟩ := parse_parts F hon
  have hlog : (seen F (fillZero R) i₀ o r).log.Within R := log_within hp _ fun _ _ h => by cases h
  refine Mod.Scheme.miss_lost F hE ht hlog hid hD hL fun ⟨hc, w, hw, hwit⟩ => hno ?_
  have hx : extract F R L x = w := by
    unfold extract
    rw [show (check F x).on (fun c => (R c).getD 0) = some r from hcheck]
    simp only [Option.elim_some]
    rw [show x.cls = r.2.2.chain.cls from hcls.symm]
    have hw' : F.ext r.2.2.chain.cls x.shown r.2.2.chain.start.msg
        (Mod.Scheme.firstWord F ⟨⟨x.shown, x.call, x.bytes⟩, r.1, r.2.1, r.2.2, R⟩ L) = some w := hw
    rw [hw']
    rfl
  rw [hx]
  have hcom : x.shown = x.com := hc
  have hcl : x.cls = (seen F (fillZero R) i₀ o r).cls := hcls.symm
  have hes : x.entries = (seen F (fillZero R) i₀ o r).es := he.symm
  have hacc : x.acc = (seen F (fillZero R) i₀ o r).acc := ha.symm
  refine ⟨hcom, ?_, ?_⟩
  · rw [hcl, hes, ← hcom]
    exact ht.2.2.1
  · have := passes_of F hF ht hwit
    unfold Claim.bundle
    rw [hcl, hes, hacc, ← hcom]
    exact this

/-! ## The bound -/

theorem ends_prog {O : Type} {R : Log} : ∀ {p : Calls O} {o : O}, Ends R (prog p) o → p.Ends R o
  | .ret _, _, h => h
  | .call _ _, _, ⟨v, hv, h⟩ => ⟨v, hv, ends_prog h⟩

theorem ends_bind {Q V α β : Type} {R : Q → Option V} {f : α → Common.Prog Q (fun _ => V) β} {b : β} :
    ∀ {p : Common.Prog Q (fun _ => V) α}, Ends R (p.bind f) b → ∃ a, Ends R p a ∧ Ends R (f a) b
  | .ret a, h => ⟨a, rfl, h⟩
  | .draw _ _, ⟨x, h⟩ => let ⟨a, h1, h2⟩ := ends_bind h; ⟨a, ⟨x, h1⟩, h2⟩
  | .ask _ _, ⟨v, hv, h⟩ => let ⟨a, h1, h2⟩ := ends_bind h; ⟨a, ⟨v, hv, h1⟩, h2⟩

theorem fails (hF : Fidelity F) (hE : Mod.Scheme.ExtOk F) :
    (core F).plain.Fails 1691 fun R D => (Mod.Scheme.oracle F).Err R D ∨ (Mod.Scheme.oracle F).system.sys.ST D := by
  refine ⟨fun x π => Aggregate.calls_bind (b := 0) (f := fun a => .ret (a ≠ none)) (calls_check F x) fun _ => trivial,
    fun x π R D hacc hw hno => ?_⟩
  obtain ⟨a, ha, hb⟩ := ends_bind (p := prog (check F x)) (f := fun a => .ret (a ≠ none)) hacc
  cases a with
  | none => exact absurd rfl (of_eq_true hb)
  | some r =>
    rw [← Mod.Compiled.lost_eq]
    exact lost_of F hF hE (ends_prog ha) hw (fun _ _ _ _ => rfl) hno

theorem bounds (hF : Fidelity F) (hE : Mod.Scheme.ExtOk F) : ((core F).keyed cv).Bounds (nums 241) 1692 :=
  Proof.compile Srt _ (Mod.Scheme.oracle F) _ _ (core F) cv 1691 (Mod.Compiled.pinned_rules own_sub
    (word_uniform Nw F.e F.e4 F.Ms len) (Mod.Compiled.word_ok Nw F.e F.e4 F.Ms len own_sub fits))
    (nums_ok 241) (fails F hF hE)

theorem extracts (hF : Fidelity F) (hE : Mod.Scheme.ExtOk F) : (system F).Extracts error := fun n P hP =>
  ((bounds F hF hE).1 n P hP).trans (le_of_eq (by simp [error, nums]; ring))

theorem Proof.extracts_all : Extracts := fun F hF hE => extracts F hF hE

theorem Proof.extracts_quantum : ExtractsQuantum := by
  intro F hF hE i g a e ha he
  obtain rfl : i = inferInstanceAs (Fintype (Option (Fin 8 → Word) × Cell Srt)) := Subsingleton.elim _ _
  intro W _ K P ψ q d n hP hψ
  refine (@(bounds F hF hE).2 g a e ha he W _ K P ψ q d n hP hψ).trans (le_of_eq ?_)
  simp [quantumError, nums, div_eq_mul_inv]

theorem Proof.closed : Closed :=
  ⟨Mod.Scheme.solver_exists, fun F _ hs => ⟨fun _ _ _ _ _ _ hw => ⟨hw.1, hw.2.1.1, hw.2.1.2.1, hw.2.2⟩, extOk_closed F hs⟩⟩

theorem Proof.extracts_closed : ExtractsClosed :=
  ⟨Mod.Scheme.solver_exists, fun F sol hs => extracts _ (closed.2 F sol hs).1 (closed.2 F sol hs).2⟩

end Aggregate.Outer
