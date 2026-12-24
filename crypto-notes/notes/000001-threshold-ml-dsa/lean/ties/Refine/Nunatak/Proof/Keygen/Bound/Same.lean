import Refine.Nunatak.Proof.Keygen.Bound.Inv
/-! # The crate's step on the bytes of a delivery is the model's step on what the relay gives -/
noncomputable section
namespace Refine.Nunatak.Keygen.Bound
open Classical Function Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Game (Tables Points Takes Rec Phase ev ans Stepped hashesAt seedAt senders broadcast)
open Linked (Outside Identity)
open Engine.Keygen.Bind (Note Checks)

variable {B : Hashes} {Yb : Type} [Fintype Yb] [Nonempty Yb] {C : Outside B} {T : Tables B} {F : Str32 → Name → Rec Yb × KRec field}
  {c : Party} {keys : Identity} {w : World B} {N : List Game.Note} {rs : Runs B Yb} {t : Table B} {n : Game.Note}
  {r : Engine.Keygen.Bind.Run field (kem B) (Rec Yb)} {i : Party}
variable (T F c) in
/-- The model's step on what the relay makes of the bytes x. -/
abbrev stepOn (rs : Runs B Yb) (r : Engine.Keygen.Bind.Run field (kem B) (Rec Yb)) (i : Party) (x : Bytes) (src : Option ℕ) :=
  stepAt T F c rs r i (if (r.run.party i).stage = 1 then (heardIn B c r.run.roles i x).1 else some (boundIn B c r.run.roles i x).1)
    (heardIn B c r.run.roles i x).2 (boundIn B c r.run.roles i x).2 src (senders r.run.roles ((r.run.party i).stage - 1) i x)
/-- The other honest party's reply of round 1 in the run src. -/
abbrev replyIn (c : Party) (w : World B) (i : Party) (src : Option ℕ) : Option Bytes :=
  (src.bind (w.runs[·]?)).bind fun u => u.sent 1 (third i c)
omit [Fintype Yb] [Nonempty Yb] in
theorem stepOf_other {R : Run field (kem B) (Rec Yb)} (s : ¬ ((R.party i).stage = 1 ∨ (R.party i).stage = 2)) (m m' xs) :
    Game.stepOf T F c R i m false xs = Game.stepOf T F c R i m' false xs := by
  unfold Game.stepOf
  split
  · exact congrArg _ (Game.zero_step (H := B) (by omega) _)
  · rfl
omit [Fintype Yb] [Nonempty Yb] in
theorem reply_cases (I : Inv C T c keys w N rs) (z : i ≠ c) (src : Option ℕ) : (replyIn c w i src).elim
    (((Engine.Keygen.Bind.named rs src).bind fun u => u.note.digest (third i c)) = none) fun y =>
      ∃ e ∈ (Engine.Keygen.Bind.named rs src).bind fun u => u.note.digest (third i c), y.take 85 = headOf (third i c) (str64 e) ∧
        (y.drop 85).length = (third i c).val * 1568 ∧ ((Engine.Keygen.Bind.named rs src).bind fun u => u.run.sent 1 (third i c) i) =
          some (.cts (blocksAt (y.drop 85) 0 (third i c).val)) := by
  obtain ⟨n₁, n₂, -⟩ := Game.third_ne z
  rcases src with _ | k
  · rfl
  unfold replyIn Engine.Keygen.Bind.named
  rw [Option.bind_some, Option.bind_some]
  rcases I.cases k with ⟨a, -, d⟩ | ⟨u, _, q, a, -, d, M⟩ <;> rw [a, d]
  · rfl
  have hd := (M.extra _ n₂).head
  have S : (Option.map (·.drop 85) (u.sent 1 (third i c))).elim _ _ := M.game.sent _ n₂ 1 (by omega)
  simp only [Option.bind_some]
  rcases g : u.sent 1 (third i c) with _ | y <;> rw [g] at hd S
  · exact Option.map_eq_none_iff.1 hd.symm
  obtain ⟨e, a, b⟩ := Option.map_eq_some_iff.1 hd.symm
  obtain ⟨l, m, -⟩ := S i n₁.symm
  exact ⟨e, a, b.symm, l.trans (cts_length _ n₁), m⟩
variable (P : Points B T) (K : Takes B) (E : Game.Expands B F) (M : Match C T c keys t n r) (z : i ≠ c)
include P K in
omit [Fintype Yb] [Nonempty Yb] in
theorem hello_eq (u : Game.Table B) (ρ : Roles) (j : Party) (x : Bytes) :
    hello (hashesAt C.toOutside T u i) (seedAt C.toOutside T u i) ρ j i x = broadcast B j ρ 0 i x := by
  unfold hello broadcast
  rw [if_neg (by omega : ¬ 0 = 1)]
  exact if_congr (or_congr_right ⟨fun k => ⟨k.1, K.2 _ _ _ (Game.coins_length C.toOutside P ..) List.length_replicate k.2⟩,
    fun k => ⟨k.1, K.2 _ _ _ List.length_replicate (Game.coins_length C.toOutside P ..) k.2⟩⟩) rfl rfl
include P K E M z
theorem same_other (s : ¬ ((r.run.party i).stage = 1 ∨ (r.run.party i).stage = 2)) (l : (r.run.party i).stage ≤ 9) (x src early) :
    (next (hashesAt C.toOutside T t.bare i) (seedAt C.toOutside T t.bare i) (r.run.party i) early
      (if (r.run.party i).stage = 0 then [] else x)).toOption = stepOn T F c rs r i x src := by
  refine Eq.trans ?_ (if_neg s).symm
  refine Eq.trans ?_ ((Game.same_step E M.game z P K l x false early).trans (stepOf_other s ..))
  refine congrArg (fun y => (next _ _ _ early y).toOption) (if_ctx_congr .rfl (fun _ => rfl) fun a => (if_pos (by omega)).symm)
theorem same_one (s : (r.run.party i).stage = 1) (x src early) :
    (next (hashesAt C.toOutside T t.bare i) (seedAt C.toOutside T t.bare i) (r.run.party i) early x).toOption =
      stepOn T F c rs r i x src := by
  obtain ⟨me, ρ, -, -⟩ := M.game.self i z
  refine (first_step (H := hashesAt C.toOutside T t.bare i) me ρ s z x early).trans ?_
  rw [hello_eq P K, hello_eq P K]
  refine (Game.step_eq E M.game z _).trans (Eq.trans ?_ (if_pos (.inl s)).symm)
  rw [Engine.Keygen.Bind.given, if_pos s, if_pos s]
  rfl
omit P K in
theorem same_two (I : Inv C T c keys w N rs) (s : (r.run.party i).stage = 2) {D : Str64} (hD : r.note.digest i = some D) (x src early) :
    (unbound i (str64 D) (if lower i = c then x else (replyIn c w i src).getD []) (if lower i = c then (replyIn c w i src).getD [] else x) >>=
      next (hashesAt C.toOutside T t.bare i) (seedAt C.toOutside T t.bare i) (r.run.party i) early).toOption =
      stepOn T F c rs r i x src := by
  obtain ⟨me, ρ, -, -⟩ := M.game.self i z
  refine (second_step (H := hashesAt C.toOutside T t.bare i) me ρ s z D x (reply_cases I z src) early).trans ?_
  refine Eq.trans ?_ (if_pos (.inr s)).symm
  refine congrArg₂ Option.bind ?_ (funext (Game.step_eq E M.game z))
  have one : ¬ (r.run.party i).stage = 1 := by omega
  rw [Engine.Keygen.Bind.given, if_neg one, if_neg one]
  refine if_congr (and_congr_left' ?_) rfl rfl
  rw [hD, Option.some.injEq]
  rfl

end Refine.Nunatak.Keygen.Bound
