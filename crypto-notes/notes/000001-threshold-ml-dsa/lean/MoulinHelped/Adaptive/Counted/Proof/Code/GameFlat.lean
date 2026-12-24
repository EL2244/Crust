-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.GameFlat`.
import MoulinHelped.Adaptive.Counted.Proof.Code.GameRel
import MoulinHelped.Adaptive.Static.Proof.Packed.FlowSteps
open MoulinHelped.Adaptive.Packed
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {γ γ' O Q A : Type} {R : Q → Type} {get : (x : Q) → A → R x}

theorem play_keeps {I : PartySteps G O Q R γ → Prop} (hf : ∀ s k, I (.send s k) → ∀ r l, I (k r l)) (ha : ∀ x k, I (.ask x k) → ∀ y, I (k y)) :
    ∀ (h : List (Event G A)) {p : PartySteps G O Q R γ}, I p → I (play get h p).1
  | [], p, e => by rwa [play_nil]
  | _ :: _, .done _, e => by rwa [play_done] | _ :: _, .fail, e => by rwa [play_fail]
  | .reply x l :: h, .send s k, e => play_keeps hf ha h (hf s k e x l) | .answer y :: h, .ask x k, e => play_keeps hf ha h (ha x k e _)
  | .answer _ :: _, .send .., e => e | .reply .. :: _, .ask .., e => e
theorem play_left {I : PartySteps G O Q R γ → Prop} (hf : ∀ s k, I (.send s k) → ∀ r l, I (k r l)) (ha : ∀ x k, I (.ask x k) → ∀ y, I (k y))
    {h : List (Event G A)} {p₀ p : PartySteps G O Q R γ} (e : play get h p₀ = (p, [])) (g : I p₀) : I p := by
  have := play_keeps (get := get) hf ha h g; rwa [e] at this
def Unspread : PartySteps G O Q R γ → Prop
  | .send s k => s.spread = false ∧ ∀ r l, Unspread (k r l) | .ask _ k => ∀ y, Unspread (k y) | _ => True
theorem Unspread.bind {f : γ → PartySteps G O Q R γ'} (hf : ∀ x, Unspread (f x)) : ∀ {p : PartySteps G O Q R γ}, Unspread p → Unspread (p.bind f)
  | .done x, _ => hf x | .fail, _ => trivial
  | .send .., h => ⟨h.1, fun r l => Unspread.bind hf (h.2 r l)⟩ | .ask .., h => fun y => Unspread.bind hf (h y)
theorem Unspread.seq {p : PartySteps G O Q R γ} {f : γ → PartySteps G O Q R γ'} (h : Unspread p) (hf : ∀ x, Unspread (f x)) : Unspread (p >>= f) := h.bind hf
theorem flat_flight {s : Outgoing G O} (e : s.spread = false) : Unspread (exchange s : PartySteps G O Q R _) := ⟨e, fun _ _ => trivial⟩
theorem flat_require (p : Prop) : Unspread (require p : PartySteps G O Q R _) := by unfold require; split_ifs <;> trivial
theorem flat_fitted (s f l) : Unspread (fitted s f l : PartySteps G O Q R _) := by unfold fitted; cases MoulinMajority.fit G.point s f l <;> trivial
theorem flat_listing (i s e x y) : Unspread (listing i s e x y : PartySteps G O Q R _) := ⟨rfl, fun _ _ => trivial⟩
variable (t : Task G) (i : Party G)
theorem flat_coin (x) : Unspread (openCoin t i x) := (flat_listing ..).seq fun _ => (flat_fitted ..).seq fun _ => trivial
theorem flat_summing (n R x) : Unspread (foldRound t i n R x) := (flat_flight rfl).seq fun _ => trivial
theorem flat_packSumming (n R σ x y m) : Unspread (Packed.foldRound t i n R σ x y m) := (flat_flight rfl).seq fun _ => trivial
theorem flat_shows (P : Plan) : ∀ (p : Program Affine γ) a l n x, Unspread (P.openings t i p a l n x)
  | .done _, _, _, _, _ => trivial | .fail, _, _, _, _ => trivial
  | .step _ _, _, _, _, _ => ⟨rfl, fun _ _ => flat_shows P _ _ _ _ _⟩
theorem flat_check (P : Plan) (l n) : Unspread (P.check t i l n) :=
  (flat_coin ..).seq fun _ => (flat_summing ..).seq fun _ => (flat_coin ..).seq fun _ => (flat_summing ..).seq fun _ =>
    (flat_coin ..).seq fun _ => (flat_require _).seq fun _ => (flat_listing ..).seq fun _ => (flat_fitted ..).seq fun _ =>
      (flat_require _).seq fun _ => (flat_fitted ..).seq fun _ => trivial
theorem flat_packShows (r) : ∀ (p : Program Affine γ) n l u, Unspread (openings t i r p n l u)
  | .done _, _, _, _ => trivial | .fail, _, _, _ => trivial
  | .step _ _, n, _, _ => by
    rw [openings]
    by_cases e : n < 11
    · rw [if_pos e]; exact ⟨rfl, fun _ _ => flat_packShows r _ _ _ _⟩
    · rw [if_neg e]; exact ⟨rfl, fun _ _ => by dsimp only; split_ifs <;> trivial⟩
theorem flat_packCheck (l l') : Unspread (check t i l l') :=
  (flat_listing ..).seq fun _ => (flat_fitted ..).seq fun _ => (flat_require _).seq fun _ => (flat_packSumming ..).seq fun _ =>
    (flat_coin ..).seq fun _ => (flat_packSumming ..).seq fun _ => (flat_coin ..).seq fun _ => (flat_require _).seq fun _ =>
      (flat_listing ..).seq fun _ => (flat_fitted ..).seq fun _ => (flat_fitted ..).seq fun _ => flat_require _
theorem flat_member (P : Plan) : Unspread (P.party t i) := (flat_flight rfl).seq fun _ => by
  split_ifs
  · exact (flat_flight rfl).seq fun _ => (flat_flight rfl).seq fun _ => (flat_require _).seq fun _ => (flat_packShows ..).seq fun _ =>
      (flat_packCheck ..).seq fun _ => (flat_flight rfl).seq fun _ => (flat_require _).seq fun _ => trivial
  · refine (flat_flight rfl).seq fun _ => (flat_flight rfl).seq fun _ => (flat_require _).seq fun _ => (flat_shows ..).seq fun _ =>
      (flat_check ..).seq fun _ => (flat_flight rfl).seq fun _ => trivial
  · exact (flat_flight rfl).seq fun _ => (flat_flight rfl).seq fun _ => trivial
def ResultsMeet (P : γ → Prop) : PartySteps G O Q R γ → Prop
  | .done b => P b | .fail => True | .send _ k => ∀ r l, ResultsMeet P (k r l) | .ask _ k => ∀ y, ResultsMeet P (k y)
theorem ResultsMeet.seq {P : γ' → Prop} {f : γ → PartySteps G O Q R γ'} (hf : ∀ x, ResultsMeet P (f x)) : ∀ p : PartySteps G O Q R γ, ResultsMeet P (p >>= f)
  | .done x => hf x | .fail => trivial | .send _ k => fun r l => ResultsMeet.seq hf (k r l) | .ask _ k => fun y => ResultsMeet.seq hf (k y)
theorem member_keeps (P : Plan) (e : ¬ t.slots = 0) : ResultsMeet (fun _ => i ∈ t.holders) (P.party t i) := ResultsMeet.seq (fun _ => by
  rw [if_pos e]
  refine ResultsMeet.seq (fun _ => ResultsMeet.seq (fun _ => ResultsMeet.seq (fun _ => ResultsMeet.seq (fun _ => ResultsMeet.seq (fun _ => ResultsMeet.seq (fun _ => ?_) _) _) _) _) _) _
  unfold require; split_ifs with g; exacts [g, trivial]) _
variable {t i} {β n : ℕ} {d : Transcript G} {w : _root_.Cost.Val}
theorem going.unspread {s : Outgoing G (PartyState G)} {f} (h : going β (earlyKind G) d i n (.send s f) w) : s.spread = false :=
  let ⟨_, l, _, _, e₀, _, e₂, _⟩ := h
  (play_left (I := Unspread) (fun _ _ g => g.2) (fun _ _ g => g) e₂ ((show _ = _ from e₀) ▸ flat_member d.task i _)).1
theorem passedBy.seat {a : PrepRun G} {κ} (h : passedBy β a κ w) (e : a.party ∈ seats a.transcript.task) : a.party ∈ seats a.transcript.task.afterCommit := by
  by_cases g : a.transcript.task.slots = 0
  · rwa [after_zero g]
  · obtain ⟨_, l, _, _, e₀, _, e₂, _⟩ := h
    have : ResultsMeet (fun _ => a.party ∈ a.transcript.task.holders) (PartySteps.done κ : PreCommit G _) :=
      play_left (I := ResultsMeet _) (fun _ _ g => g) (fun _ _ g => g) e₂ ((show _ = _ from e₀) ▸ member_keeps a.transcript.task a.party _ g)
    exact mem_seats.2 (mem_union_left _ (after_old _ ▸ this))
theorem going.twice {p : PostCommit G (Option ReadyBatch)} (h : going β (lateKind β G) d i n p w) : going β (lateKind β G) d i 2 p w := by
  obtain ⟨p₀, l, m, lim, ⟨s, rfl, e₀⟩, e₁, e₂, e₃, e₄, e₅, e₆, e₇, -⟩ := h
  have : Asks 2 p 2 := play_left (I := (Asks 2 · 2)) (fun _ _ g => g) (fun _ _ g y => Late.asks_le (g.2 y) (by decide)) e₂
    (late_twice d.task i s)
  exact ⟨_, l, m, lim, ⟨s, rfl, e₀⟩, e₁, e₂, e₃, e₄, e₅, e₆, e₇, Late.asks_more (by decide) this⟩
theorem going.once {p : PostCommit G Unit} (h : going β (shortKind β G) d i n p w) : going β (shortKind β G) d i 1 p w := by
  obtain ⟨p₀, l, m, lim, ⟨pl, ts, y, a, b, c, rfl, e₀⟩, e₁, e₂, e₃, e₄, e₅, e₆, e₇, -⟩ := h
  have : Asks 1 p 1 := play_left (I := (Asks 1 · 1)) (fun _ _ g => g) (fun _ _ g y => Late.asks_le (g.2 y) (by decide)) e₂ (short_asks ..)
  exact ⟨_, l, m, lim, ⟨pl, ts, y, a, b, c, rfl, e₀⟩, e₁, e₂, e₃, e₄, e₅, e₆, e₇, Late.asks_more (by decide) this⟩
end MoulinHelped.Adaptive.Code
