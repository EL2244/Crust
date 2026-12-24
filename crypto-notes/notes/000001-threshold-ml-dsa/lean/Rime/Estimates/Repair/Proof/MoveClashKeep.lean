import Rime.Estimates.Repair.Proof.MoveClashStep
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Clash
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.MacHop Rime.Estimates.Recorded
open scoped ENNReal
variable {G : Setting} {T : Signer G} [M : Caps] {α : Type} {g : (z : Spot G) → Spot.Ans z}

theorem Keep5.trans {o o' o'' : Over G} (h : Keep5 o o') (h' : Keep5 o' o'') : Keep5 o o'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1, h'.2.2.2.2.trans h.2.2.2.2⟩
theorem leaves_map_all {β : Type} {P : β → Prop} {p : Mid T α} {f : α → β} (h : ∀ a, P (f a)) : LeavesG g P (f <$> p) :=
  (LeavesG.true g p).bind fun a _ => h a
theorem keep_give (s : Over G) (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ) :
    LeavesG g (fun b => Keep5 s b.2) (give (T := T) 1 s n h gid i q ek m k) := by
  unfold give
  split
  · refine LeavesG.any _ fun _ => ?_
    dsimp only
    rw [if_neg (by omega)]
    refine LeavesG.any _ fun _ => LeavesG.any _ fun _ => ?_
    split <;> (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> split <;> rfl)
  · exact keep5_refl _
theorem keep_shut (s : Over G) (k : ℕ) (gid : Dig) (j : ℕ) (secret : Bytes) :
    LeavesG g (fun b => Keep5 s b.2) (shut (T := T) 1 s k gid j secret) := by
  unfold shut
  refine LeavesG.any _ fun _ => LeavesG.any _ fun _ => ?_
  exact ⟨rfl, rfl, rfl, rfl, by simp⟩
theorem keep_cover (s : Over G) (k : ℕ) (gid : Dig) (q : Party G) (n : ℕ) :
    LeavesG g (fun b => Keep5 s b.2) (cover' (T := T) 1 s k gid q n) := by
  unfold cover'
  rw [if_neg (by omega)]
  refine LeavesG.any _ fun _ => (keep_shut s ..).bind fun y hy => ?_
  dsimp only
  split
  · exact hy
  · exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2⟩
theorem keep_labour (s : Over G) (h : Home G) (gid : Dig) (x : Work G) :
    LeavesG g (fun b => Keep5 s b.2) (labour (T := T) 1 s h gid x) := by
  cases x
  · exact leaves_map_all fun _ => keep5_refl _
  · exact LeavesG.map ((keep_shut s ..).bind fun y hy => hy)
  · exact leaves_map_all fun _ => keep5_refl _
theorem keep_join (s : Over G) (ok : Bool) (h : Home G) (gid : Dig) (i : Party G) : Keep5 s (s.join ok h gid i) := by
  unfold Over.join; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Inv.withParams {g : Tab3 T} {o : Over G} {st st' : Still.State T} {L new : Seen (V3 T)} {p : Description G}
    (i : Inv g ((o, st), L)) (hp : o.params = Option.none) (ha : p ∉ o.away) (v : Vals g new) :
    Inv g (({ o with params := some p }, st'), new ++ L) := by
  have i' := i.grow (o' := o) (st' := st') (keep5_refl o) v
  have hn : o.near = [] := i.none hp
  refine ⟨i'.vals, fun h => (Option.some_ne_none p h).elim, fun y hy => ?_, fun gid hg => i'.far gid hg, fun p' hp' => ?_, i'.lost⟩
  · simp only [hn] at hy; exact (List.not_mem_nil hy).elim
  · simp only at hp' ⊢; intro e; injection e with e; subst e; exact ha hp'
theorem Inv.withAway {g : Tab3 T} {o : Over G} {st st' : Still.State T} {L new : Seen (V3 T)} {l : List (Description G)}
    (i : Inv g ((o, st), L)) (hl : ∀ p' ∈ l, o.params ≠ some p') (v : Vals g new) :
    Inv g (({ o with away := l ++ o.away }, st'), new ++ L) := by
  have i' := i.grow (o' := o) (st' := st') (keep5_refl o) v
  refine ⟨i'.vals, i'.none, i'.near, fun gid hg => ?_, fun p' hp' => ?_, i'.lost⟩
  · obtain ⟨z, V, pub, e, m1, m2, m3⟩ := i'.far gid hg
    exact ⟨z, V, pub, e, m1, m2, fun p' e' => List.mem_append_right _ (m3 p' e')⟩
  · rcases List.mem_append.1 hp' with h | h
    · exact hl p' h
    · exact i'.away p' h
end Rime.Estimates.Repair.Moves.Clash
