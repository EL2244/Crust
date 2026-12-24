import MoulinUnaided.Requests.Witness
import MoulinUnaided.Requests.Proof.Path.Opened
import MoulinUnaided.Requests.Proof.Path.Run
import MoulinUnaided.Proof.Played.Whole
import MoulinUnaided.Proof.Played.ValuesCounts
/-! # The parts of the path through the game with lists -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Played
open MoulinUnaided.Lists (τ' rounds' State wide)
open OneKey.Played
set_option linter.unusedSectionVars false
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open Moulin.Engine (Crs Tossed scene)
open EngineWire.Played (Ends Holds)
open IdealSigner (Oracle)
open Middle (Table)
open _root_.MoulinUnaided.Keyed (Fine sig)
open _root_.MoulinUnaided.Joined.Path (upto)

/-- The shares of the two parties sum to the values of X, whose first four attempts have the nonce 0, and pads clear the nonces of party 1. -/
structure Tried (g : ℕ → Fetched) (X : Batch) : Prop where
  load : (g 0).batch.1 + (g 1).batch.1 = X.M
  rows : (g 0).batch.2.1 + (g 1).batch.2.1 = (X.total Size.small.row).2.1
  first : ∀ a : Slot, a.1 = 0 → (g 0).batch.2.2 a + (g 1).batch.2.2 a = (X.total Size.small.row).2.2 a
  vals : ∀ a, (X.tries a).x = 0 ∧ (X.tries a).E = 2 ^ 41 ∧ (X.tries a).r = 0
  pub : (g 1).pub = (g 0).pub
  nonce : ∀ a : Slot, a.1 = 0 → (g 0).nonce true a = -(g 0).pub a ∧ (g 1).nonce false a = 0
  rest : ∀ i ≤ 1, (∀ a : Slot, a.1 = 0 → (g i).dithers a = 0) ∧ (g i).pads.2 = 0
/-- What the two sessions of the engine hand to the parties, on the string `str` that gives the key `s`. -/
def Values (str : Crs G₃) (s : Pair) : Prop :=
  Ends (scene (rules 4) str made) (fun a out => ∀ e, Holds (scene (rules 4) str made) a out e → ∀ (v : Entry) A,
    ∃ f ∈ (handed v (Engine.honestPart e)).support, ∃ x, OneKey.Played.Keyed f (mine str (some (a 2))) ⟨x, A, s⟩) ∧
  ∀ old, Ends (scene (rules 4) str (loaded old)) fun a out => ∀ e, Holds (scene (rules 4) str (loaded old)) a out e → ∀ x sid,
    (∀ a : Slot, a.1 = 0 → Live (loaded old) (Layout.unlisted e.told) a) ∧ ∃ g ∈ (handed ⟨sid, keyOn x, 0, 0⟩ (Engine.honestPart e)).support,
      (∀ a : Slot, a.1 = 0 → (g 0).pub a = pubOf (loaded old) (Layout.unlisted e.told) a) ∧ ∃ X, Tried g X
section
open Moulin.Engine (Outputs)
open MoulinUnaided.Layout (unlisted)
open MoulinUnaided.Witness (mem_bind mem_map mem_pure mem_unif mem_each zero_dither)
open Moulin.Proof.Wit (entryOf MadeAt TriedAll padded_all pathString)
variable {e : Outputs G₃}
theorem tried (x : Draw) (sid) {old} (he : e.t = loaded old) (M : TriedAll (G := box trio {2} 256) e {0, 1} (rowOf .small)) :
    (∀ a : Slot, a.1 = 0 → Live (loaded old) (unlisted e.told) a) ∧ ∃ g ∈ (handed ⟨sid, keyOn x, 0, 0⟩ (Engine.honestPart e)).support,
      (∀ a : Slot, a.1 = 0 → (g 0).pub a = pubOf (loaded old) (unlisted e.told) a) ∧ ∃ X, Tried g X := by
  obtain ⟨y, m, α, sum, f₁, all⟩ := M
  choose tk mw n f₂ using all
  have att (f) (j : Fin 4) : attemptsOf (loaded old) (unlisted e.told) f (0, j) = some (Layout.liveFrom (unlisted e.told) f (0, j)) := by
    show (Layout.batchFrom _ f 1).attempts (0, j) = _
    rw [Layout.batchFrom]; dsimp only; rw [if_pos (show ((0 : Fin 8) : ℕ) < 1 from Nat.one_pos), tk]; rfl
  have lv (a : Slot) (h : a.1 = 0) : Live (loaded old) (unlisted e.told) a := by obtain ⟨i, j⟩ := a; obtain rfl : i = 0 := h; rw [Live, att]; rfl
  let B (j : Fin 3) : BatchShare := batchOf (decide (j = 0)) (loaded old) (unlisted e.told) (unlisted (e.shares j))
  let p : Pads := (fun a => -(fun j => ((B 1).2.2 a).2.1 (.inl (.inl j)), fun j => ((B 1).2.2 a).2.1 (.inl (.inr j))), 0)
  let Y (j : Fin 4) : Try := ⟨0, 2 ^ 41, 0, 0, fun i => mw j ⟨i / 3, by omega⟩ ⟨i % 3, by omega⟩,
    (fun | .digit g => (n j).2.2.1 g | .test => (n j).1 | .cell => (n j).2.1, (n j).2.2.2.2, (n j).2.2.2.1)⟩
  let X : Batch := ⟨auth m, α, fun a => Y a.2⟩
  have sum' : y = unlisted (e.shares 0) + unlisted (e.shares 1) := funext fun o => by rw [← sum o, sum_pair (by decide)]; rfl
  have tot : B 0 + B 1 = batchOf true (loaded old) (unlisted e.told) y := by rw [sum', batchOf_add]; rfl
  have en := entry_row (unlisted e.told) m α
  dsimp only at en
  rw [← f₁] at en
  have t₀ (a : Slot) (h : a.1 = 0) : (B 0).2.2 a + (B 1).2.2 a = (X.total Size.small.row).2.2 a := (congrArg (·.2.2 a) tot).trans (by
    obtain ⟨i, j⟩ := a; obtain rfl : i = 0 := h
    simp only [batchOf, att, Option.elim_some]
    rw [f₂]; exact attempt_plus .small _ _ _ _ m 0 (2 ^ 41) 0 0 (mw j) (n j))
  have mem {j : Fin 3} (h : j ∈ ({0, 1} : Finset (Fin 3))) : j ∈ e.t.old := he ▸ h
  obtain ⟨g, hg, at'⟩ := handed_mem ⟨sid, keyOn x, 0, 0⟩ (mem (by decide))
    (by rw [he, task_loaded]; exact mem_map 0 (mem_each fun _ => mem_each fun _ => zero_dither _) rfl) fun _ => p
  have a₀ := at' 0 (mem (by decide)) (by decide); have a₁ := at' 1 (mem (by decide)) (by decide)
  have lead : (bat x old).lead (· ∈ ({2} : Finset ℕ)) = 0 := Nat.sInf_eq_zero.2 (.inl (by simp [Task.S]))
  simp only [he, task_loaded, deliver, lead] at a₀ a₁
  have g₀ : g 0 = trim (bat x old) (Live (loaded old) (unlisted e.told)) False ⟨0, B 0, 0, -p, 0, 0, pubOf (loaded old) (unlisted e.told)⟩ :=
    a₀.trans (by simp [Task.S, Task.receivers, keyingOf, B, trim, Engine.Task.to, Engine.Task.new])
  have g₁ : g 1 = trim (bat x old) (Live (loaded old) (unlisted e.told)) False ⟨0, B 1, 0, p, 0, 0, pubOf (loaded old) (unlisted e.told)⟩ :=
    a₁.trans (by simp [Task.S, Task.receivers, keyingOf, B, trim, Engine.Task.to, Engine.Task.new])
  refine ⟨lv, g, hg, fun a h => by rw [g₀]; exact if_pos (lv a h), X, by rw [g₀, g₁]; exact (congrArg (·.1) tot).trans en.1, by rw [g₀, g₁]; exact (congrArg (·.2.1) tot).trans en.2,
    fun a h => by simpa only [g₀, g₁, trim, if_pos (lv a h)] using t₀ a h, fun _ => ⟨rfl, rfl, rfl⟩, by rw [g₀, g₁]; rfl, fun a h => ?_, fun i hi => ?_⟩
  · have z := congrArg (·.2.1) (t₀ a h)
    simp only [g₀, g₁, trim, Fetched.nonce, if_true, if_pos (lv a h), if_false, Bool.false_eq_true, p, Prod.fst_neg, Pi.neg_apply, neg_neg, sub_zero,
      add_neg_cancel, and_true]
    rw [sub_add_eq_add_sub, ← zero_sub]
    refine congrArg (· - _) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
    · exact (congrFun z (.inl (.inl j))).trans Int.cast_zero
    · exact (congrFun z (.inl (.inr j))).trans Int.cast_zero
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp [g₀, g₁, trim, p]
attribute [local irreducible] handed in
theorem values_of {str s} (run : ∀ t : Job trio {2} 256, t.Ok → Layout.kindOf t ∈ [Layout.Kind.keygen, .batch 1] → ∀ r,
    (rules 4 : Engine.Rules G₃).lay t = (Layout.placing (Layout.kindOf t)).layout (Layout.kindOf t) r t.to → let D := scene (rules 4) str t
    EngineWire.Played.Ends D fun a out => (∀ j, t = ⟨.make j⟩ → r = ((box trio {2} 256).cls j).row →
      MadeAt (G := box trio {2} 256) (entryOf (G := box trio {2} 256) D a out) j s) ∧
      ∀ P j no, t = ⟨.batch P j no 4⟩ → TriedAll (G := box trio {2} 256) (entryOf (G := box trio {2} 256) D a out) P r) : Values str s := by
  refine ⟨fun v hv => ?_, fun old v hv => ?_⟩
  · obtain ⟨a, out, m, o, M, -⟩ := run made made_ok (by simp [Layout.kindOf]) (rowOf .large) rfl v hv
    refine ⟨a, out, m, o, fun e he w A => ?_⟩
    have c {j : Fin 3} (h : j ≠ 2) : j ∈ G₃.on 0 \ G₃.C := mem_sdiff.2 ⟨on_eq ▸ mem_univ _, clean h⟩
    have := keyed w he.1 he.2.1 (fun j h => ⟨(he.2.2.1 j (c h)).1, (he.2.2.1 j (c h)).2, he.2.2.2 j (c h)⟩) (M 0 rfl rfl) A
    rwa [mine, Option.bind_some, o 2 (show 2 ∈ G₃.on 0 from on_eq ▸ mem_univ _)]
  · obtain ⟨a, out, m, o, -, M⟩ := run (loaded old) (loaded_ok old) (by simp [Layout.kindOf]) (rowOf .small) rfl v hv
    refine ⟨a, out, m, o, fun e he x sid => tried x sid he.1 ?_⟩
    obtain ⟨y, k, α, sum, r⟩ := M _ 0 old rfl
    refine ⟨y, k, α, fun u => (sum_congr rfl fun j hj => ?_).trans (sum u), he.2.1 ▸ r⟩
    exact congrArg (unlisted · u) (he.2.2.1 j (mem_sdiff.2 ⟨hj, clean (by rintro rfl; exact absurd hj (by decide))⟩)).1
theorem values : Values (pathString (box trio {2} 256)) 0 :=
  values_of fun _ ht hk _ hρ => padded_all (G := box trio {2} 256) (box_ok trio_ok) (setup_ok trio_ok) ht hk hρ
end

variable (T : Tools G₃)
abbrev Opened := OneKey.Ora G₃ ⊕ T.suite.Handle × T.suite.Input
abbrev Opened.Ans : Opened T → Type := Two (OneKey.Ora.Ans _) fun _ => T.suite.Stream
/-- The protocol on real messages, with all streams of honest pairs left open. -/
abbrev Wired : Scheme τ' (Opened T) (Opened.Ans T) := (Bare.opened caps T limits 4).onWire T.suite (fun x => .ask (.inl x) .ret)
  ⟨Unit, (), fun h x _ => .ask (.inr (h, x)) fun y => .ret (y, ())⟩
abbrev model : Model (Wired T) := wired (τ := τ') (Bare.board caps T limits 4)
abbrev Cfg := Config (Wired T)
variable {T}
/-- How the game answers a move of the relay. -/
def host (x : Move (Real (closed caps T limits 4) T.suite)) (c : Cfg T) : Prog (Opened T) (Opened.Ans T) (x.Reply × Cfg T) :=
  ((Bare.up x).via (carry (τ := τ'))).serve (model T).answer c
variable (T) in
/-- The table of the oracles, the streams on the path, and the handles under which they may be read. -/
structure Streams where
  (tab : Table)
  (g : EngineWire.Handle G₃ × OneKey.Early G₃ → (Octets 32 × Engine.Dealt) × EngineWire.Pad) (ok : EngineWire.Handle G₃ → Prop)
  (fl : T.suite.Handle × T.suite.Input → T.suite.Stream) (ok' : T.suite.Handle → Prop)
variable (σ : Streams T)
def rel : Host (Opened.Ans T) Unit
  | .inl (.inl z), _, r, _ => r = σ.tab z
  | .inl (.inr y), _, r, _ => σ.ok y.1 ∧ r = σ.g y
  | .inr y, _, r, _ => σ.ok' y.1 ∧ r = σ.fl y
def Can {α : Type} (p : Moves T α) (c : Cfg T) (P : α → Cfg T → Prop) : Prop := ∃ a c', Walk (rel σ) (p.serve host c) () (a, c') () ∧ P a c'
/-- The same for a relay that may stop, and does not. -/
def Gets {α : Type} (p : Net T α) (c : Cfg T) (P : α → Cfg T → Prop) : Prop := Can σ p.run c fun r c' => ∃ a, r = some a ∧ P a c'
/-- The log: party 2 is corrupt, party `i` started the runs below `k i` on the commands `cmd`, and the notes. -/
structure Told (cmd : ℕ → Command τ') (w : Log (Wired T)) (k : ℕ → ℕ) (notes : List (ℕ × ℕ × Note τ')) : Prop where
  corrupt : w.Corrupt = (· = 2)
  started : ∀ i n t, w.Started i n t ↔ n < k i ∧ t = cmd n
  noted : ∀ i n y, w.Noted i n y ↔ (i, n, y) ∈ notes
def cmd (x : Draw) (old sid : ℕ) (msg : Bytes) (l : List Slot) : ℕ → Command τ'
  | 0 => .keygen crew (.inl (.keygen old)) | 1 => .other (.inl (.batch sid old {0, 1} .small)) | 2 => .sign (request (keyOn x) sid msg l)
  | _ => .coordinate (request (keyOn x) sid msg l)
end MoulinUnaided.Requests.Played
