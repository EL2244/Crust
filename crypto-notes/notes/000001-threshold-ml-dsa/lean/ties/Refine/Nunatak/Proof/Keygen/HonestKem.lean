import Refine.Nunatak.Proof.Keygen.HonestRounds
/-! # The first rounds of an honest run: the broadcasts, the pair keys and the dealing -/
noncomputable section
namespace Refine.Nunatak.Keygen.Honest
open Classical Function Common _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen Session

variable (H : Hashes) (own : Party → Bytes) (ρ : Roles) (fresh : Party → Str32)
def ekOf (i j : Party) : (kem H).EK := ((kem H).keygen (coinsOf H (own i) j)).1
def encOf (i j : Party) : (kem H).CT × Str32 := (kem H).encaps (ekOf H own j i) (coinsOf H (own i) j)
def helloOf (p : Party) : Hello (kem H) := (fresh p, ((List.finRange 3).filter (p < ·)).map (ekOf H own p))
def ctsOf (p : Party) : Cts (kem H) := ((List.finRange 3).filter (· < p)).map fun j => (encOf H own p j).1
def secretOf : Party → Str32 := ![(encOf H own 2 1).2, (encOf H own 2 0).2, (encOf H own 1 0).2]
def sessionOf : Session :=
  let sid : Str64 := oracle H (.sha ρ (helloOf H own fresh) (ctsOf H own))
  ⟨ρ, sid, fun p => (record H (secretOf H own p) sid).pair⟩
def Agree : Prop := ∀ i j : Party, i < j →
  (kem H).decaps ((kem H).keygen (coinsOf H (own i) j)).2 (encOf H own j i).1 = (encOf H own j i).2
def state₁ (p : Party) : State H :=
  { (PState.init p ρ (fresh p) : State H) with stage := 1, heard₀ := update (fun _ => none) p (some (helloOf H own fresh p)) }
def state₂ (p : Party) : State H :=
  { (PState.init p ρ (fresh p) : State H) with
    stage := 2, heard₀ := fun j => some (helloOf H own fresh j), heard₁ := update (fun _ => none) p (some (ctsOf H own p)) }
/-- A broadcast of each party, as party p sends it and as it takes those of the others. -/
def toAll (m : Msg field (kem H)) (p : Party) : Outbox field (kem H) := fun j => if j = p then none else some m
def fromAll (m : Party → Msg field (kem H)) (p : Party) : Outbox field (kem H) := fun j => if j = p then none else some (m j)
theorem expect_all {st : State H} {o : Bytes} {m p} (e : st.me = p) : run H o (st.expect (fromAll H m p) st.others) = some () := by
  subst e
  unfold PState.expect
  rw [run_need, if_pos]
  intro j e
  simp [fromAll, e, PState.others]
theorem round₀_eq (p : Party) : run H (own p) (PState.init p ρ (fresh p)).round₀ =
    some (toAll H (.hello (helloOf H own fresh p)) p, state₁ H own ρ fresh p) := by
  rcases three_cases p with rfl | rfl | rfl <;> rfl
theorem round₁_eq (p : Party) : run H (own p) ((state₁ H own ρ fresh p).round₁ (fromAll H (.hello <| helloOf H own fresh ·) p)) =
    some (toAll H (.cts (ctsOf H own p)) p, state₂ H own ρ fresh p) := by
  unfold PState.round₁
  rw [run_bind, expect_all H (st := state₁ H own ρ fresh p) (p := p) rfl, Option.bind_some]
  extract_lets hs
  have e : hs = fun j => some (helloOf H own fresh j) := by
    funext j
    by_cases e : j = p
    · subst e; simp [hs, state₁, PState.init]
    · simp [hs, state₁, PState.init, e, fromAll]
  clear_value hs
  subst e
  rw [run_bind, run_need, if_pos fun j => ⟨_, rfl, by rcases three_cases j with rfl | rfl | rfl <;> rfl⟩]
  rcases three_cases p with rfl | rfl | rfl <;> rfl
variable {H own}
theorem shared_eq (A : Agree H own) (p j : Party) (e : j ≠ p) :
    run H (own p) ((state₂ H own ρ fresh p).shared (fun j => some (ctsOf H own j)) j) = some (secretOf H own (third p j)) := by
  rcases three_cases p with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;> first
    | exact absurd rfl e
    | exact congrArg some (A _ _ (by decide))
    | rfl
theorem round₂_steps (A : Agree H own) (b : Role) : (sessionOf H own ρ fresh).Steps H (own (ρ b)) 2 b (state₂ H own ρ fresh (ρ b))
    ((state₂ H own ρ fresh (ρ b)).round₂ (fromAll H (.cts <| ctsOf H own ·) (ρ b))) := by
  set W := sessionOf H own ρ fresh
  set p := ρ b with hp
  let st : State H := { state₂ H own ρ fresh p with
    stage := 3, heard₁ := fun j => some (ctsOf H own j), sid := W.sid,
    keys := fun x => if x = third p (p + 1) then W.key (third p (p + 1)) else if x = third p (p + 2) then W.key (third p (p + 2)) else 0 }
  have h : W.Knows H b 2 st := ⟨rfl, hp, rfl, fun x e => by
    have : ∀ p x : Party, x ≠ p → x = third p (p + 1) ∨ x = third p (p + 2) := by decide
    dsimp only [st]
    split
    · rename_i y; rw [← y]
    · rename_i y; rw [if_pos ((this p x e).resolve_left y), ← (this p x e).resolve_left y], fun r hr a x hx => by
      have := (body_some hx).2.1; omega⟩
  refine ⟨st, ?_, h, rfl, fun x => absurd x (by decide)⟩
  unfold PState.round₂
  rw [run_bind, expect_all H (st := state₂ H own ρ fresh p) (p := p) rfl, Option.bind_some]
  extract_lets cs
  have e : cs = fun j => some (ctsOf H own j) := by
    funext j
    by_cases e : j = p
    · subst e; simp [cs, state₂, PState.init]
    · simp [cs, state₂, PState.init, e, fromAll]
  clear_value cs
  subst e
  rw [run_bind, run_need, if_pos fun j => ⟨_, rfl, by rcases three_cases j with rfl | rfl | rfl <;> rfl⟩, Option.bind_some,
    run_bind]
  erw [shared_eq ρ fresh A p (p + 1) (near p).1]
  rw [Option.bind_some, run_bind]
  erw [shared_eq ρ fresh A p (p + 2) (near p).2.1]
  rw [Option.bind_some]
  show run H (own p) (if st.role = 0 then _ else _) = _
  rw [h.role]
  rcases three_cases b with rfl | rfl | rfl
  · rw [if_pos rfl]
    erw [run_bind, h.digits (K := 0) (by decide), Option.bind_some, run_bind, h.digits (K := 1) (by decide), Option.bind_some,
      run_bind, h.dealtOne (by decide), Option.bind_some, run_bind, h.prove, Option.bind_some, run_bind,
      h.sendRoles [(1, .digests (W.g H 0)), (2, .dealt (W.o₂ H) (W.lv H 0))]
        (by intro c; rcases three_cases c with rfl | rfl | rfl <;> rfl) (by simp [body])]
    rfl
  · rw [if_neg (by decide)]
    erw [if_pos h.role, run_bind, h.dealtOne (by decide), Option.bind_some, run_bind, h.digits (K := 2) (by decide),
      Option.bind_some, run_bind, h.seedPiece (K := 0) (by decide), Option.bind_some, run_bind, h.held (K := 0) (by decide),
      Option.bind_some, run_bind, h.prove, Option.bind_some, run_bind,
      h.sendRoles [(0, .digests (W.g H 1)), (2, .signer (W.δ H 1) (W.d₁ H) (W.lv H 1))]
        (by intro c; rcases three_cases c with rfl | rfl | rfl <;> rfl) (by simp [body])]
    rfl
  · rw [if_neg (by decide)]
    erw [if_neg fun x : st.role = 1 => absurd (h.role.symm.trans x) (by decide)]
    rw [← box_none (W := W) (r := 2) (b := 2) (by simp [body])]
    rfl

end Refine.Nunatak.Keygen.Honest
