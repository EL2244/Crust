import Rime.Witness.Live.Sharp
import Rime.Witness.Live.SignBox
noncomputable section
namespace Rime.Live
open Classical Function Common Finset Rime.Live.Sign
open Shared.Games Shared.GamesRime
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept floorRule sumTest pointOf verdict
structure Case (n t l : ℕ) where
  (C S C' : Finset (Fin n)) (h : Fin n) (ms : List (Fin n)) (card : #C = l) (few : l < t) (honest : h ∉ C) (quorum : #S = t)
  (part : #C' = t - 1) (sub : C ⊆ C') (nodup : ms.Nodup) (short : ms.length ≤ 5) (first : h ∈ ms)
  (mem : ∀ i, i ∈ ms ↔ i ∈ S ∧ i ∉ C) (place : ∀ i ∈ ms, ((List.finRange n).filter (· ∉ C))[i.val]? = some i)
theorem Case.fair {n t l} (y : Case n t l) (F Q) : Fair (world n y.C y.h F Q) t l := ⟨y.card, y.few, y.honest, toyScheme_binds⟩
theorem Case.signer {y : Toy} {t l} (x : Case y.n t l) (e : y.C = x.C) (T : Signer y.G) (i) (hi : i ∈ x.ms) :
    (keyState T).signers[i.val]? = some (group0 y, held0 y i) := by
  have := x.place i hi
  rw [← e] at this
  have e' : Live.honest y = (List.finRange y.n).filter (· ∉ y.C) := List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl
  simp only [keyState, st, List.getElem?_map, e', this, Option.map_some]
theorem requests {y : Toy} {T : Signer y.G} (l : List (Move T)) : Requests (l.map Move.whole) := by
  intro c hc; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc; exact ⟨_, _, _, rfl⟩
theorem Case.recovered {y : Toy} {t l} (x : Case y.n t l) (e : y.C = x.C) (T : Signer y.G) (m : List (Move T)) (i) (hi : i ∈ x.ms) :
    (Live.recovered (keyPlay T ++ m.map Move.whole))[i.val]? = some i := by
  have := x.place i hi
  rw [← e] at this
  have e' : Live.honest y = (List.finRange y.n).filter (· ∉ y.C) := List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl
  rw [recovered_key _ (requests m), e', this]
theorem mem_dealt {G : Setting} {T : Signer G} {l : List (Move T)} {i x r n} (h : (⟨i, x, r, n⟩ : Move T) ∈ l) :
    (⟨.request i (0, 0) true x, (r, n)⟩ : (c : Dealt.Call T) × c.Reply) ∈ l.map Move.dealt := List.mem_map.2 ⟨_, h, rfl⟩
namespace Sign.O
open Rime.Open
variable {ℓ : Line} {l : ℕ} (y : Case ℓ.n ℓ.t l) (hp : ∀ i ∈ y.ms, placeOf ℓ i y.S = ℓ.place 0)
include hp
omit hp
def three : Case 3 2 1 := ⟨{2}, {0, 2}, {2}, 0, [0], rfl, by decide, by decide, rfl, rfl, by decide, by decide, by decide,
  by decide, by decide, by decide⟩
def two : Case 2 2 1 := ⟨{1}, {0, 1}, {1}, 0, [0], rfl, by decide, by decide, rfl, rfl, by decide, by decide, by decide,
  by decide, by decide, by decide⟩
def both : Case 2 2 0 := ⟨∅, {0, 1}, {1}, 0, [0, 1], rfl, by decide, by decide, rfl, rfl, by decide, by decide, by decide,
  by decide, by decide, by decide⟩
end Sign.O
namespace Sign.M
open Rime.Masked
structure Rowed (ρ : Row) : Prop where
  (mem : ρ ∈ liveRows) (width : ((32 * ρ.V, 1), ρ.V, 1) ∈ widths) (pos : 0 < ρ.K)
theorem rowed_live : ∀ ρ ∈ liveRows, Rowed ρ := fun ρ m =>
  have := (by decide +kernel : ∀ ρ ∈ liveRows, ((32 * ρ.V, 1), ρ.V, 1) ∈ widths ∧ 0 < ρ.K) ρ m; ⟨m, this.1, this.2⟩
theorem Rowed.listed {ρ} (h : Rowed ρ) : ρ ∈ allowed := live_listed h.mem
theorem Rowed.fit {ρ} (h : Rowed ρ) (C i) : (rowToy ρ C i (F ρ)).Fit :=
  rowToy_live ρ h.mem C i _ (use_piece _ _ _) fun _ _ _ => use_id ..
theorem Rowed.zero {ρ} (h : Rowed ρ) (W : World ρ.n) : Zero (setting ρ W) :=
  let f := h.fit W.C W.h; ⟨⟨_, f.piece 0 0⟩, f.redraw, f.check⟩
variable {ρ : Row} {l : ℕ} (h : Rowed ρ) (y : Case ρ.n ρ.t l)
abbrev W0 := Wd y.C y.h 99
abbrev Y0 := rowToy ρ y.C y.h (F ρ)
def g0 : Group (setting ρ (W0 y)) := group0 (Y0 y)
def a0 (i : Fin ρ.n) : Held (setting ρ (W0 y)) := held0 (Y0 y) i
def s0 : State (signer ρ (W0 y)) := keyState (y := Y0 y) (signer ρ (W0 y))
include h
theorem dealt_run (c) : ∃ x, Plays (dealtGame (signer ρ (W0 y)) c ⟨y.C', y.part⟩) x ∧
    ∃ S : SignerSet (setting ρ (W0 y)), ∃ cms sealed ctx M m, ∀ j ∈ S.1, Honest j →
    ∃ k f u salt sd o n, (∃ r n, ⟨.request j k f (.commit u salt), (some r, n)⟩ ∈ x) ∧
      (∃ r n, ⟨.request j k f (.reveal u S cms sealed ctx M), (some r, n)⟩ ∈ x) ∧
      ⟨.request j k f (.sign u sd), (some o, n)⟩ ∈ x ∧ (o m).isSome := by
  obtain ⟨x, x', L, r, hm, hl, hl', s, u, q⟩ := session₂ (g := group (G := setting ρ (W0 y)) fun _ => none)
    (a := Sign.share (G := setting ρ (W0 y))) y.ms y.nodup
    ⟨y.S, y.quorum⟩ (fun i hi => ⟨((y.mem i).1 hi).1, rfl⟩) h.mem h.width ⟨0, h.pos⟩
  refine ⟨_, plays_dealt _ ⟨rfl, rfl, rfl⟩ (h.zero _) c (fun _ _ => rfl) sess_support _ r
    (fun m t => ((y.mem _).1 (hm m t)).2) (by have := y.short; rw [List.length_append]; omega),
    ⟨y.S, y.quorum⟩, 0, 0, [], msgOf false, ⟨0, h.pos⟩, fun j hj hh => ?_⟩
  obtain ⟨⟨r₁, n₁, s₁, e₁⟩, ⟨r₂, n₂, s₂, e₂⟩, o, n, a, e⟩ := q j ((y.mem j).2 ⟨hj, hh⟩)
  obtain ⟨r₁, rfl⟩ := Option.isSome_iff_exists.1 s₁; obtain ⟨r₂, rfl⟩ := Option.isSome_iff_exists.1 s₂
  exact ⟨_, _, u, 0, 0, o, n, ⟨r₁, n₁, List.mem_append_right _ (mem_dealt (List.mem_append_left _ e₁))⟩,
    ⟨r₂, n₂, List.mem_append_right _ (mem_dealt (List.mem_append_left _ e₂))⟩,
    List.mem_append_right _ (mem_dealt (List.mem_append_right _ e)), a⟩
theorem whole_run (c) : ∃ x, Plays (game (signer ρ (W0 y)) c) x ∧ Keyed x ∧ SessionMasked x := by
  obtain ⟨x, x', L, r, hm, h₁, h₂, s, u, q⟩ := session₂ (g := g0 y) (a := fun i => (a0 y i).toShare)
    y.ms y.nodup ⟨y.S, y.quorum⟩ (fun i hi => ⟨((y.mem i).1 hi).1, rfl⟩) h.mem h.width ⟨0, h.pos⟩
  obtain ⟨s', go⟩ := Runs.whole (T := signer ρ (W0 y)) ⟨rfl, rfl, rfl⟩ (toyTable _ sess hash)
    (a0 y) r (s0 y) (fun m t => ⟨Case.signer (y := Y0 y) y rfl _ _ (hm m t), rfl⟩)
    (fun i x => by rcases x with x | x | x | x <;> rfl) (fun _ => rfl)
    (by have := y.short; change 0 + _ < _; rw [List.length_append]; omega)
  exact ⟨_, plays_key (y := Y0 y) (h.fit ..) sess_support c go, keyed_key (y := Y0 y) _ (requests (y := Y0 y) _),
    sessionMasked_of (fun j a b => (y.mem j).2 ⟨a, b⟩) (Case.recovered (y := Y0 y) y rfl _ (x ++ x')) q⟩
theorem box_run (weak) : ∃ x, Plays (triesMasked ρ (W0 y) ⟨y.C', y.part⟩ weak) x ∧ ∃ m i c o k, ⟨.sign m i c, some o⟩ ∈ x ∧ (o k).2.2.isSome := by
  obtain ⟨x, j, e⟩ := (List.eq_nil_or_concat y.ms).resolve_left (List.ne_nil_of_mem y.first)
  rw [List.concat_eq_append] at e
  exact box_plays _ ⟨y.S, y.quorum⟩ (h.zero _) (Nat.succ_pos 98) h.mem h.width ⟨0, h.pos⟩ x j (e ▸ y.nodup)
    (fun i => e ▸ mem_sdiff.trans (y.mem i).symm) weak
theorem wins : (∀ c, (∃ A, 0 < (game (signer ρ (W0 y)) c).chance A) ∧ ∃ B, 0 < (dealtGame (signer ρ (W0 y)) c ⟨y.C', y.part⟩).chance B) ∧
    ∀ weak, ∃ B, 0 < (triesMasked ρ (W0 y) ⟨y.C', y.part⟩ weak).chance B :=
  ⟨fun c => ⟨game_wins (y := rowToy ρ y.C y.h (F ρ)) (h.fit ..) _ (masked_given _ _) c,
    dealt_wins _ (h.zero _) (masked_given _ _) c⟩, box_wins _ (h.zero _)⟩
end Sign.M
end Rime.Live
