import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreJoinLast
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreRead
import MoulinHelped.Sealed.OnBytes.Proof.CoreTopJoin
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
open MoulinHelped.Approvals (pubs)
open MoulinHelped.Threshold
open scoped ENNReal
open MoulinHelped.Sealed.OnBytes.Core (on_le_dead both_le avg_keys)

/-- The relation at the table g, with room for m more steps. -/
def Linked (g : Fix G) (m : ℕ) (s : Seats W × Mid G) (t : Books W × Under G) : Prop := ∃ fedX opened fedY told,
  Both.Inv ⟨g, s.1, s.2, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, fedX, opened, fedY, told⟩ m ∧
    Both.Fine ⟨g, s.1, s.2, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, fedX, opened, fedY, told⟩
/-- A hash has collided, a ciphertext came early, or the budget or a cap is broken. -/
def Lost (s : Seats W × Mid G) : Prop := ¬ (s.2.Apart ∧ Budget s.1.log ∧ Capped s.1.log)
theorem countable_low : ∀ z, Countable (Below G z) := fun z => by
  rcases z with (c | c) | z
  · rcases c with c | _ | _ | _ | _ | _ | _ | _ | _ | _
    · exact countable_oracle (G := G) (.inl (.inr c))
    all_goals infer_instance
  · rcases c with c | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · cases c <;> infer_instance
    all_goals infer_instance
  · exact OnBytes.Core.countable_below (G := G) (.inr z)
theorem start_inv {g : Fix G} {K : Keys G} {m} (room : Room G m) :
    Both.Inv (W := W) ⟨g, ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, fun _ => {}⟩, { keys := K },
      { log := ⟨([], ()), G.corrupt.toList.map .corrupt⟩, shown := (corruptPairs G).map fun p => (p, K.1 p) }, {}, GameState.init, {}, [], fun _ => [], 0, fun _ => [], 0⟩ m := by
  refine ⟨⟨rfl, fun i => by simp [Log.Corrupt], ?_, ⟨(Nat.zero_add _).trans_le room.2.1, (Nat.zero_add _).trans_le room.2.2.1, (Nat.zero_add _).trans_le room.2.2.2⟩,
    ⟨Nat.zero_le _, Nat.zero_le _⟩, fun i j u => ?_, fun _ => ⟨rfl, nofun⟩, ⟨nofun, nofun⟩, nofun, fun a u => (spoke_init a u).elim, nofun, nofun⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => .inl ⟨rfl, rfl⟩⟩
  · constructor <;> intros <;> simp_all [GameState.init, Approvals.Core.WaitsOk]
  · have : pairOf i j ∈ corruptPairs G := u.elim (pair_opened · j) fun u => pair_swap i j ▸ pair_opened u i
    exact congrArg (Option.getD · 0) (lookup_keys K.1 this)
  all_goals constructor <;> intros <;> simp_all [Mid.Gave, Books.Gave, Both.Spoke, Both.Opened, Stored, GameState.init, Desk.records]
theorem top_map' {g : Fix G} (f : α → β) (p : Deeds G α) (σ) : rights g (f <$> p) σ = (rights g p σ).map fun r => (f r.1, r.2) := by
  rw [← bind_pure_comp, top_bind]
  exact congrArg _ (funext fun r => top_pure ..)
theorem left_oracle {g : Fix G} {S : Seats W} {s : Mid G} {y} {p : Low G _} (n : NoDraw p)
    (e : Law.nest moving' (mid true true true true) (.oracle y) (S, s) = (fun r => (r.1.1, r.1.2, r.2)) <$> (((·, s) <$> p) >>= fun r => .ret ((r.1, S), r.2))) :
    fixed g (Law.nest moving' (mid true true true true) (.oracle y) (S, s)) = .pure (eval g p, S, s) := by
  rw [e, bind_map_left, fixed_map, fixed_bind, fixed_eval g n, PMF.pure_bind]; exact PMF.pure_map ..
theorem left_kem {g : Fix G} {S : Seats W} {s : Mid G} (c x) : fixed g (Law.nest moving' (mid true true true true) (.ideal c x) (S, s)) =
    if ∀ i ∈ c, S.log.Corrupt i then .pure (some (eval g (s.kem c x)).1, S, (eval g (s.kem c x)).2) else .pure (none, S, s) := by
  rw [Law.nest, moving']
  split_ifs
  · show fixed g (_ <$> (s.kem c x >>= _)) = _
    rw [fixed_map, fixed_bind, fixed_eval g (noDraw_kem ..), PMF.pure_bind]; exact PMF.pure_map ..
  · rfl
theorem apart_kem {g : Fix G} {s : Mid G} (c x) : (eval g (s.kem c x)).2.Apart ↔ s.Apart := by
  cases x with
  | encaps => rfl
  | secret => rw [Mid.kem]; split_ifs <;> rfl
theorem right_ora {g : Fix G} {B : Books W} {σ} (y : Ora) : rights g (inFront (.oracle (.inl (.inl y))) B) σ = .pure ((ora g y, B), σ) :=
  top_map _ (top_ora ..)
theorem right_ask {g : Fix G} {B : Books W} {σ} {y : Spot G} {v} (e : rights g (B.ask y) σ = .pure (v, σ)) :
    rights g (inFront (.oracle (.inl (.inr y))) B) σ = .pure ((v, B), σ) := top_map _ e
theorem right_more {g : Fix G} {B : Books W} {σ} {y : More G} {v} (e : rights g (B.more y) σ = .pure (v, σ)) :
    rights g (inFront (.oracle (.inr y)) B) σ = .pure ((v, B), σ) := top_map _ e
theorem right_corrupt {g : Fix G} {B : Books W} {σ} (i) : rights g (inFront (.corrupt i) B) σ = .pure ((none, B), σ) := top_pure ..
theorem right_kem {g : Fix G} {B : Books W} {σ} (c y) : rights g (inFront (.ideal c y) B) σ =
    if ∀ i ∈ c, B.log.Corrupt i then rights g ((fun y => (some y.1, y.2)) <$> B.kem c y) σ else .pure ((none, B), σ) := by
  rw [inFront]; split_ifs
  exacts [rfl, top_pure ..]
theorem right_step {g : Fix G} {B : Books W} {σ} (i run x) : rights g (inFront (.step i run x) B) σ =
    if ¬ B.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ B.log.Started i run t) then
      rights g ((fun y => (some (y.1, []), { y.2 with log := B.log.add (.step i run x y.1 []) })) <$> (stepping i x).run B) σ else .pure ((none, B), σ) := by
  rw [inFront]; split_ifs
  exacts [rfl, top_pure ..]
theorem raw_runs {g : Fix G} (i : Party G) (p : Acts G α) (s : Mid G) (h : (lefts g i p s).2.Apart) : s.Apart :=
  ⟨h.1.mono (grown_runs p s).seen, (grown_runs p s).early h.2⟩
theorem Both.Fine.told {w : Both W} (h : w.Fine) (knows learnt) :
    Both.Fine { w with s := { w.s with knows := knows, learnt := learnt }, B := { w.B with knows := knows, learnt := learnt } } :=
  ⟨h.1, fun a m => (h.2.1 a m).mono (fun _ => id) ⟨rfl, rfl, fun _ _ _ _ => id⟩,
    fun i hi p a u => (h.2.2.1 i hi p a u).mono (fun _ => id) ⟨rfl, rfl, fun _ _ _ _ => id⟩, h.2.2.2⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
