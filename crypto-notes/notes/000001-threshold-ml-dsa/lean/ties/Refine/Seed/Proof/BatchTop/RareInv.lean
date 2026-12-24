import Refine.Seed.Proof.BatchTop.RareCells
import Refine.Seed.Proof.BatchTop.TwinsRead
import Refine.Seed.Proof.BatchTop.TwinsRound

/-! # What each state of the game keeps, whatever the digests -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Dealing Host Scene Ranks active nameOf runOf frameOf
  countedOf context view catchUp recorded seedsIn keyPair trueDeal trueSlices)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (parties present packF unpackF)
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Head ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Cells (Dec Hit withVals)

variable {st : setup.Setup} {G : Given st}

section Machine
open _root_.Seed.Phase
variable {F : Type} [Field F] {τ : Types} {q : Plan F τ} {H : _root_.Seed.Phase.Tables F τ} {e : Env F τ}
  {V : τ.EK → Prop} {m : Member F τ} {x : Inbox F τ}

variable (q V m) in
/-- Sound, for any plan. -/
structure Firm : Prop where
  ranks : Ranks m
  held : ∀ i ∉ active q m, m.held i = none
  joins : ∀ J ∈ m.joins, (∀ i, (J i).isSome ↔ i ∈ active q m) ∧ ∀ i, ∀ ek ∈ J i, V ek
  squared : m.went → m.squares.isSome

theorem Firm.amend (h : Firm q V m) (sn tw) : Firm q V { m with seen := sn, twice := tw } :=
  ⟨⟨h.ranks.1, h.ranks.2, h.ranks.3, h.ranks.4, h.ranks.5, h.ranks.6, h.ranks.7, h.ranks.8, h.ranks.9⟩, h.held, h.joins,
    h.squared⟩
theorem joins_full {y} (hx : ∀ i, ∀ ek ∈ joinsIn q m y i, V ek) (a : ∀ j ∈ active q m, joinsIn q m y j ≠ none) :
    (∀ i, (joinsIn q m y i).isSome ↔ i ∈ active q m) ∧ ∀ i, ∀ ek ∈ joinsIn q m y i, V ek :=
  ⟨fun i => ⟨fun k => let ⟨_, u⟩ := Option.isSome_iff_exists.1 k; (joinsIn_eq u).1,
    fun k => Option.isSome_iff_ne_none.2 (a i k)⟩, hx⟩
/-- Joins that come late list all active parties. -/
theorem catchUp_full (hm : m.joins = none) {J} (h : (catchUp q m x).joins = some J) :
    J = joinsIn q m (view q m x).1 ∧ ∀ j ∈ active q m, joinsIn q m (view q m x).1 j ≠ none := by
  refine ⟨?_, fun j hj k => ?_⟩
  · rcases Twins.catchUp_joins (q := q) (m := m) (x := x) with k | k <;> rw [h] at k
    · rw [hm] at k; cases k
    · exact Option.some.inj k
  obtain ⟨a, b, c⟩ := split_note₂ q m x (.name (nameOf q m)) .join (.name (nameOf q m)) .decide
  unfold catchUp at h
  dsimp only at h
  rw [c, if_pos ⟨hm, .inr ⟨j, hj, k⟩⟩] at h
  rw [show _ = none from hm] at h
  cases h
theorem Firm.round (h : Firm q V m) (hx : ∀ i, ∀ ek ∈ joinsIn q m (view q m x).1 i, V ek) {m' o}
    (r : _root_.Seed.Phase.round q H e m x = some (m', o)) : Firm q V m' := by
  obtain ⟨sn, tw, en⟩ := split_noted q m x
  rcases round_cases r with ⟨-, rfl, -⟩ | ⟨-, ⟨hl, -, rfl⟩ | ⟨t, hl, ht, rfl | ⟨s, hv, -, rfl⟩⟩⟩ | ⟨n, s, b, ps, sl, mv, rfl, -⟩
  · exact ⟨by constructor <;> simp [_root_.Seed.Phase.next, Member.rank], fun _ _ => rfl, nofun, nofun⟩
  · obtain ⟨J, a, b, c, k⟩ := split_catchUp q m x
    have full := fun J (u : m.joins = none) => catchUp_full (q := q) (x := x) (J := J) u
    rw [c] at full ⊢
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h.ranks
    have rk : m.rank = 11 := by rw [Member.rank, hl]; rfl
    have rk' : ({ m with joins := J, seen := a, twice := b } : Member F τ).rank = 11 := rk
    have nj : J = none → m.joins = none := fun u => by
      by_contra w; exact w (u ▸ k (Option.isSome_iff_ne_none.2 w)).symm
    refine ⟨⟨by omega, fun u => g2 (.inl (nj (u.resolve_right (by omega)))), by omega, fun u => ?_, by omega, g6, g7, g8, g9⟩,
      h.held, fun I u => ?_, h.squared⟩
    · exact ⟨(g4 u).1, by rw [show _ = _ from k (g4 u).2]; exact (g4 u).2⟩
    · rcases w : m.joins with _ | I'
      · obtain ⟨rfl, z⟩ := full I w u
        exact joins_full hx z
      · have : J = some I' := (k (by rw [w]; rfl)).trans w
        obtain rfl : I' = I := Option.some.inj (this.symm.trans u)
        exact h.joins _ w
  · rw [en]; exact h.amend sn tw
  · rw [en]
    have g := h.ranks
    exact ⟨⟨g.1, g.2, g.3, g.4, g.5, g.6, g.7, fun _ => hv, g.9⟩, h.held, h.joins, fun _ => rfl⟩
  · rw [en] at mv
    have f := h.amend sn tw
    have hx' : ∀ i, ∀ ek ∈ joinsIn q { m with seen := sn, twice := tw } (view q m x).1 i, V ek := hx
    generalize ({ m with seen := sn, twice := tw } : Member F τ) = u at mv f hx'
    refine ⟨mv.ranks f.ranks, ?_, ?_, ?_⟩
    · cases mv with
      | deal n _ _ _ hn => subst hn; exact f.held
      | state =>
        intro i k
        have : receive q H e u (view q m x).1 i = none := if_pos k
        exact congrArg (Option.map (·.1)) this
      | _ => exact f.held
    · cases mv with
      | deal n _ a _ hn => subst hn; exact fun J k => Option.some.inj k ▸ joins_full hx' a
      | _ => exact f.joins
    · cases mv with
      | deal n _ _ _ hn => subst hn; exact f.squared
      | go => exact fun _ => rfl
      | digits => exact fun _ => rfl
      | _ => exact f.squared
end Machine

variable {T : Posts} {Nm : Names st} {vk : Holder → Vk} {y : Y G} {g : Ghost G}

theorem mem_active {m : Member F (τ G)} {i : F} : i ∈ active (host y).plan m ↔ i ∈ committee st \ m.out :=
  SessionTop.Proof.Machine.in_sdiff.trans SessionTop.Proof.Machine.in_sdiff.symm
theorem sound_iff {m : Member F (τ G)} : Sound m ↔ Firm (host y).plan (fun ek => G.base.S.kemValid (ofBlock ek)) m :=
  ⟨fun h => ⟨h.ranks, fun i k => h.held i fun a => k (mem_active.2 a),
      fun J k => ⟨fun i => ((h.joins J k).1 i).trans mem_active.symm, (h.joins J k).2⟩, h.squared⟩,
    fun h => ⟨h.ranks, fun i k => h.held i fun a => k (mem_active.1 a),
      fun J k => ⟨fun i => ((h.joins J k).1 i).trans mem_active, (h.joins J k).2⟩, h.squared⟩⟩
/-- A round that moves is a round of the machine on the inbox. -/
theorem moves_round {j : F} {b : List ℕ} {m' o} (e : outcome T Nm vk j b y g = .moves m' o) :
    ¬ Closed vk j g.σ ∧ (host y).out (unfiltered g.σ) j (inboxOf T Nm vk j b y g) = some (m', o) ∧
    _root_.Seed.Phase.round (host y).plan ((host y).tablesOf (g.σ.mem j) (inboxOf T Nm vk j b y g)) ((host y).env j)
      (g.σ.mem j) (inboxOf T Nm vk j b y g) = some (m', o) := by
  unfold outcome at e
  split_ifs at e with c
  split at e
  · cases e
  rename_i k
  cases e
  refine ⟨c, k, ?_⟩
  unfold Host.out at k
  dsimp only at k
  rw [show (host y).filtered (unfiltered g.σ) (inboxOf T Nm vk j b y g) = _ from Twins.filtered_inbox _] at k
  exact (Option.ite_none_right_eq_some.1 k).2

theorem sound_start : Sound ({ out := G.first } : Member F (τ G)) :=
  ⟨by constructor <;> simp [Member.rank], fun _ _ => rfl, nofun, nofun⟩
/-- A round that moves keeps the member sound. -/
theorem sound_moves (hs : SetupOk st) {j : F} {b : List ℕ} (hb : ∀ v ∈ b, v < 256) (hg : Sound (g.σ.mem j)) {m' o}
    (e : outcome T Nm vk j b y g = .moves m' o) : Sound m' :=
  (sound_iff (y := y)).2 (((sound_iff (y := y)).1 hg).round
    (fun i ek k => (Twins.valid_joins hb _ i ek k).2) (moves_round e).2.2)
theorem inv_start : Inv ({ σ := .start G.first } : Ghost G) := ⟨fun _ => sound_start, fun _ _ => rfl⟩
/-- A call changes the state of the party whose round moves, and of no other. -/
theorem moved_mem (cert) (c : CCall G) : (moved T Nm vk y g cert c).σ.mem = g.σ.mem ∨
    ∃ j b m' o, c = .round j b ∧ outcome T Nm vk j (Rust.nats b.val) y g = .moves m' o ∧
      (moved T Nm vk y g cert c).σ.mem = Function.update g.σ.mem j m' := by
  cases c with
  | game c =>
    refine .inl ?_
    simp only [moved]
    split_ifs with k
    · rfl
    rcases c with (_ | _ | _ | _) | _ | _ | _ | _
    case act.corrupt =>
      show ((host y).step g.σ (.corrupt _)).mem = _
      simp only [Host.step]
      split_ifs <;> rfl
    case act.round => exact absurd trivial k
    case act.fix => exact absurd trivial k
    all_goals rfl
  | round j b =>
    simp only [moved]
    split
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    rename_i m' o e
    refine .inr ⟨j, b, m', o, rfl, e, ?_⟩
    show ((host y).step (unfiltered g.σ) (.round j _)).mem = _
    simp only [Host.step, (moves_round e).2.1]
    exact congrArg (fun i => @Function.update _ _ i g.σ.mem j m') (Subsingleton.elim _ _)
  | fix k b =>
    refine .inl ?_
    simp only [moved]
    split_ifs <;> rfl
  | _ => exact .inl rfl
theorem inv_moved (hs : SetupOk st) (cert) (c : CCall G) (hg : Inv g) : Inv (moved T Nm vk y g cert c) := by
  unfold Inv
  rcases moved_mem (T := T) (Nm := Nm) (vk := vk) (y := y) (g := g) cert c with k | ⟨j, b, m', o, -, e, k⟩ <;> rw [k]
  · exact hg
  refine ⟨fun l => ?_, fun l a => ?_⟩
  · by_cases c : l = j
    · rw [c, Function.update_self]
      exact sound_moves hs (SessionTop.Proof.Machine.nats_bytes _) (hg.1 j) e
    · rw [Function.update_of_ne c]; exact hg.1 l
  · rw [Function.update_of_ne fun c : l = j => (moves_round e).1 (.inl fun z => a (c ▸ (Finset.mem_sdiff.1 z).1))]
    exact hg.2 l a
theorem inv_play (hs : SetupOk st) (sd) (c : CCall G) (hg : Inv g) : Inv (play T Nm vk y g sd c).2 :=
  inv_moved hs _ c hg

end Refine.Seed.BatchTop.Proof.Cells
