import ExactSeeds.SlotBatch.Proof.Joined.KeysOne
/-! # The worlds of the game mirror the game for one key -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Keys
open Classical Finset Function Common Setup Suite
open SlotRuns (Engine)

namespace One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair}
  {Y : Option (G.H → G.Wires)} {D : G.H → Prop} {key : G.H → G.Wires}
/-- Neither world has begun, or they differ in the named points only. -/
def Side (Y : Option (G.H → G.Wires)) (D : G.H → Prop) (w u : Option J.World) : Prop :=
  (w = none ∧ u = none) ∨ ∃ z, w = some z ∧ u = some (lift Y z) ∧ Fine Y D z
theorem side_step {w u : Option J.World} {x x' : J.Calls} (g : J.Answers x → J.Answers x') (m : Side Y D w u)
    (ok : Allowed Y D x') (e : ∀ z : J.World, Fine Y D z → host H C a s (reads C z.2) x' (keyed (Y.getD 0) z.1.1) =
      (fun r => (g r.1, keyed (Y.getD 0) r.2)) <$>
        hostOn call H C (a, image a.2 s) key (fun st i _ => pure (reads C z.2 st i)) x z.1.1) :
    Coupled (fun r r' => g r.1 = r'.1 ∧ Side Y D (some r.2) r'.2) 1 0
      ((w.elim World.start pure).bind (World.answer H C (a, image a.2 s) key x))
      (((u.elim World.start pure).bind (oneKey H C a s x')).map fun z => (z.1, some z.2)) := by
  have c : Coupled (fun z z' : J.World => z' = lift Y z ∧ Fine Y D z) 1 0 (w.elim World.start pure) (u.elim World.start pure) := by
    rcases m with ⟨rfl, rfl⟩ | ⟨z, rfl, rfl, f⟩
    · have := coupled_map (p := World.start (J := J)) id (start_fine (Y := Y) (D := D))
      rw [PMF.map_id] at this
      exact this.mono (fun z z' q => ⟨q.1.trans (lift_none Y q.2.2).symm, q.2.1⟩) le_rfl le_rfl
    · exact .pure ⟨rfl, f⟩
  rw [PMF.map_bind]
  have := c.bind (f := World.answer H C (a, image a.2 s) key x)
    (f' := fun z => (oneKey H C a s x' z).map fun z => (z.1, some z.2))
    (Rel₂ := fun r r' => g r.1 = r'.1 ∧ Side Y D (some r.2) r'.2) (k₂ := 1) (ε₂ := 0) (by
      rintro z _ ⟨rfl, f⟩
      have q : oneKey H C a s x' (lift Y z) = (World.answer H C (a, image a.2 s) key x z).map fun r => (g r.1, lift Y r.2) :=
        oneKey_of g (e z f)
      have fine : ∀ r ∈ (World.answer H C (a, image a.2 s) key x z).support, Fine Y D r.2 := fun r hr =>
        fine_lift.1 (oneKey_fine (fine_lift.2 f) ok (g r.1, lift Y r.2) (q ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩))
      rw [q, PMF.map_comp]
      refine (coupled_map _ fine).mono ?_ le_rfl le_rfl
      rintro r _ ⟨rfl, f⟩
      exact ⟨rfl, .inr ⟨_, rfl, rfl, f⟩⟩)
  rwa [one_mul, add_zero] at this
/-- The game for one key, from its first call on. -/
abbrev late (H : Bytes → Out) (C : Finset G.H) (a : Rho × Mat) (s : Pair) (x : J.Calls) (u : Option J.World) :
    PMF (J.Answers x × Option J.World) := ((u.elim World.start pure).bind (oneKey H C a s x)).map fun z => (z.1, some z.2)
theorem hand_step {S : Suite Γ G} {rho : Rho} {w u : Option (S.J (S.K.expandA rho)).World} {x : (S.J (S.K.expandA rho)).Calls}
    (m : Side Y D w u) (t : ∀ y ∈ Y, ∀ i, D i → key i = truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s y i) (ok : Allowed Y D x) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Side Y D (some r.2) r'.2) 1 0
      ((w.elim World.start pure).bind (World.answer H C ((rho, S.K.expandA rho), image (S.K.expandA rho) s) key x))
      (lawWith (late H C (rho, S.K.expandA rho) s) (handOn (S := S) rho rfl (Y.getD 0) x) u) := by
  by_cases fx : ∃ tb st k, x = .inr (.fix tb st k)
  · obtain ⟨tb, st, k, rfl⟩ := fx
    have q : handOn (S := S) rho rfl (Y.getD 0) (.inr (.fix tb st k)) =
      call (R := Setup.Answers _) (.inr (.fix tb st (Y.getD 0))) := rfl
    have c := side_step (H := H) (C := C) (s := s) (key := key) (a := (rho, S.K.expandA rho)) (x := .inr (.fix tb st k))
      (x' := .inr (.fix tb st (Y.getD 0))) (fun z => z) m ok fun z _ => host_fix tb st k
    rw [q]
    exact (congrArg (Coupled _ 1 0 _) (lawWith_call (late H C (rho, S.K.expandA rho) s) _ u)).mpr c
  · have q : handOn (S := S) rho rfl (Y.getD 0) x = call x := by
      rcases x with _ | ask
      · rfl
      · cases ask <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ fx
    rw [q, lawWith_call]
    exact side_step (a := (rho, S.K.expandA rho)) (x' := x) id m ok fun z f =>
      host_same (fun _ _ _ e => fx ⟨_, _, _, e⟩) fun ask i e p => by
        subst e
        by_cases k : z.1.1.known = none
        · exact .inr ⟨((f.cold k).1 i).1, ((f.cold k).1 i).2.2⟩
        · obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 ok.1
          exact .inl ⟨k, t y rfl i (ok.2 i p)⟩
theorem side_wins {y w u cap} {strong : Bool} {m σ} (c : Side (some y) D w u) (t : ∀ i, D i → key i = truePoints J a.2 s y i)
    (h : (w.elim (State.start J) (·.1.1)).attempts C ≤ cap ∧ if strong then
      ¬ (w.elim (State.start J) (·.1.1)).GivenOn H C (a, image a.2 s) key m σ else ¬ (w.elim (State.start J) (·.1.1)).Signed C m) :
    (u.elim (State.start J) (·.1.1)).attempts C ≤ cap ∧ if strong then
      ¬ (u.elim (State.start J) (·.1.1)).Given H C a s m σ else ¬ (u.elim (State.start J) (·.1.1)).Signed C m := by
  obtain ⟨h₂, h₃⟩ := h
  rcases c with ⟨rfl, rfl⟩ | ⟨z, rfl, rfl, f⟩
  · refine ⟨h₂, ?_⟩
    cases strong
    · rwa [if_neg Bool.false_ne_true] at h₃ ⊢
    · rw [if_pos rfl]
      rintro ⟨_, -, _, hu, -⟩
      cases hu
  · have e : (keyed y z.1.1).attempts C = z.1.1.attempts C := by unfold State.attempts; rfl
    refine ⟨e.trans_le h₂, ?_⟩
    cases strong
    · rw [if_neg Bool.false_ne_true] at h₃ ⊢
      exact fun ⟨r, q⟩ => h₃ ⟨r, q⟩
    · rw [if_pos rfl] at h₃ ⊢
      exact fun g => h₃ (given_on f t g)
end One
open One

theorem mirrored : Mirrored := fun Γ G S H C cap strong rho s => ⟨{
  Match _ Y D w u := Side Y D w u
  first _ := .inl ⟨rfl, rfl⟩
  more := by
    rintro _ Y Y' D D' w u (m | ⟨z, rfl, rfl, f⟩) hY hD
    · exact .inl m
    refine .inr ⟨z, rfl, ?_, fun k => ?_, fun j n => f.idle j (mt (hD j) n), f.cold⟩
    · rcases hY with rfl | rfl
      · have k : z.1.1.known = none := by_contra fun k => f.named k rfl
        rw [lift_none _ k, lift_none _ k]
      · rfl
    · rcases hY with rfl | rfl
      exacts [(f.named k rfl).elim, f.named k]
  step _ _ _ _ _ _ _ m t ok := hand_step m t ok
  wins _ _ _ _ _ _ _ _ m t h := And.intro h.1 (side_wins (a := (rho, S.K.expandA rho)) m t h.2) }⟩
end ExactSeeds.SlotBatch.Joined.Proof.Keys
