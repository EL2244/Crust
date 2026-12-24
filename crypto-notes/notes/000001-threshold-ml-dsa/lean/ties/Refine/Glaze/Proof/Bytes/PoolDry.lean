import Refine.Glaze.Proof.Bytes.Count
import Refine.Glaze.Proof.Bytes.Tapes
/-! # The reduction calls no typed oracle of Pool1 -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open Common.Threshold.Witness (lazy_eq_lintegral measurable_fixed)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {α β : Type}
open scoped ENNReal
open Common.Hop (calls_add calls_le calls_each)
open Common.Law (calls_mono)

def poolCall : Y.Point ⊕ Move Y → Bool | .inl z => atPool z | _ => false
def Dry {A : Y.Point ⊕ Move Y → Type} (p : Prog (Y.Point ⊕ Move Y) A α) : Prop := Common.Law.Calls poolCall p 0
theorem Dry.bind {p : Above₅ Y α} {f : α → Above₅ Y β} (h : Dry p) (k : ∀ a, Dry (f a)) : Dry (p >>= f) := calls_add (m := 0) h k
theorem Dry.map {p : Above₅ Y α} (f : α → β) (h : Dry p) : Dry (f <$> p) := h.bind fun _ => trivial
theorem Dry.each {k} {f : Fin k → Above₅ Y α} (h : ∀ j, Dry (f j)) : Dry (Common.each k f) := calls_each (n := 0) h
theorem Dry.members {S : Finset (Party Y.ρ)} {d : α} {f : Party Y.ρ → Above₅ Y α} (h : ∀ j, Dry (f j)) :
    Dry (forMembers (Γ := Y.G) S d f) := Dry.each fun j => by split <;> [exact h j; trivial]
theorem Dry.look {z} : Dry (look (Y := Y) (.inl z)) := ⟨le_rfl, fun _ => trivial⟩
theorem Dry.via (p : Code₃ Y.G α) : Dry (p.via fun z => Play.look (Y := Y) (.inl (.inr (.inr z)))) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask z k ih => exact ⟨le_rfl, ih⟩
variable (φ : Form) (k : Public) (S : Finset (Party Y.ρ)) (p : Pool) (i : Party Y.ρ)
theorem dry_reason (x : Request) : Dry (reason φ S p i x) := by
  have miss (made : Party Y.ρ → Above₅ Y Dig) (h : ∀ j, Dry (made j)) (c) : Dry (missed S p made c) := (Dry.members h).map _
  cases x <;> unfold reason <;> (try dsimp only) <;> (repeat' split) <;> first | exact trivial | exact miss _ (fun _ => .look) _ | skip
  refine (Dry.members fun j => ?_).map _
  unfold spoilt
  split
  · trivial
  cases heard φ p.blocks _
  · trivial
  · exact (Dry.look).bind fun _ => (Dry.via _).bind fun _ => trivial
theorem dry_watched (x : Request) (y : Except Abort Bytes) : Dry (watched k S p x y) := by
  unfold watched
  split <;> first | exact trivial | skip
  · exact (Dry.look).bind fun _ => (Dry.look).bind fun _ => (Dry.look).bind fun _ => trivial
  · exact Dry.bind ((Dry.look).bind fun _ => (Dry.look).bind fun _ => trivial) fun _ => (Dry.look).bind fun _ => trivial
  · split
    swap; · trivial
    refine (Dry.each fun a => ?_).bind fun _ => trivial
    refine (Dry.members fun j => ?_).bind fun _ => (Dry.each fun j => ?_).bind fun _ => (Dry.each fun j => ?_).map _
    exacts [.look, .look, (Dry.look).map _]
theorem listen_dry (y : Y.Point ⊕ Move Y) (w : Watch Y) : Common.Law.Calls poolCall (listen φ k y w) (1 * (poolCall y).toNat) := by
  rcases y with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · exact ⟨by rw [Nat.one_mul], fun _ => trivial⟩
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  unfold listen
  dsimp only
  split
  · trivial
  refine ⟨le_rfl, fun y => ?_⟩
  show Dry (_ : Above₅ Y _)
  dsimp only
  split
  · trivial
  split
  · trivial
  cases w.pool i S
  · trivial
  simp only [Prog.bind, Option.elim_some]
  refine Dry.bind ?_ fun _ => (dry_watched ..).bind fun _ => by exact trivial
  cases y
  exacts [(dry_reason ..).map _, trivial]
theorem carried_on {t : Notes Y} {id B x y} (n : ∀ m, x ≠ .start m) (e : carried φ t i S id B x = some y) (run) :
    offTape (.step i run (.inr y) : Common.Threshold.Move Y.S) = false := by
  obtain ⟨y, os⟩ := y
  cases y <;> try rfl
  unfold carried at e
  dsimp only at e
  split at e
  · split at e <;> cases e
  obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  have := (anyOf_some hz).1
  cases x <;> first | exact this.elim | exact (n _ rfl).elim
theorem front_dry (y : Y.Point ⊕ Move Y) (t) : Common.Law.Calls offTape (front φ k y t) (1 * (poolCall y).toNat) := by
  rcases y with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · exact ⟨by rw [Nat.one_mul]; rfl, fun _ => trivial⟩
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  have step {run x} (h : offTape (.step i run x : Common.Threshold.Move Y.S) = false) : Common.Law.Calls offTape (stepAt i run x) 0 :=
    ⟨by rw [h]; rfl, fun _ => trivial⟩
  unfold front
  dsimp only
  split
  · trivial
  split
  · rename_i m
    cases e : opening₁ S m with
    | none => exact trivial
    | some v =>
      have l : v.2 < 2 ^ 16 := (anyOf_some e).1
      exact calls_add (m := 0) (step (x := .inr (.pool1 v.1 S v.2, fun _ => none)) (decide_eq_false (by omega))) fun _ => trivial
  · exact trivial
  · rename_i x _ _ id B n _ _
    cases e : carried φ t i S id B x with
    | none => exact trivial
    | some y =>
      have ok := carried_on φ S i n e
      dsimp only [Option.elim]
      split
      · exact calls_add (m := 0) (step rfl) fun _ => calls_add (m := 0) (step (ok _)) fun _ => trivial
      · exact calls_add (m := 0) (step (ok _)) fun _ => trivial
  · exact trivial
theorem filling_dry (y : Asked Y) (t) : Common.Law.Calls poolCall (filling y t) 0 :=
  fill_calls poolCall (fun _ => 0) (fun z => by show (atPool z.1).toNat ≤ 0; rw [z.2.2]; rfl) (fun y z m => by
    show (atPool z).toNat ≤ 0
    unfold atPool
    split
    exacts [(nomatch m), le_rfl]) (fun _ => .inl fun _ => rfl) (fun _ => le_rfl) y t

end Refine.Glaze.Play
