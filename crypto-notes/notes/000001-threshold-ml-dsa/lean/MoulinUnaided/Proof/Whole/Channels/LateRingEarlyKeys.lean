import MoulinUnaided.Proof.Whole.Channels.LateRingEarlyBook
import MoulinUnaided.Proof.Whole.Channels.LateRingServe
open Common.Coin Common.Hop
noncomputable section

namespace MoulinUnaided.Whole.DigestLayer.Ring
open Classical Finset MoulinUnaided.Whole.Pairwise MoulinUnaided.Whole.Pairwise.Ring
open Common (Game Nothing)
open MoulinUnaided.Whole.BaseView (Can)
variable {G : Moulin.Engine.Setup} {It Pad Share Long I Q α β : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {A : Codes G It Pad Share Long} {nb : ℕ}
variable {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {view : Λ.σ → View G It}
  {Good Has} {N : Hosts G} {f : Prf G (chained G It Pad Share Long)} {level : ℕ}
  {ora : Drawn N → (y : Ora N _) → Above (game A nb Λ B) N (chained G It Pad Share Long) Nothing y.Reply}
  (hG : G.Ok) (hB : B.Lawful Λ Good view Has)
include hB
theorem inner_gated (k : Drawn N) (y : Low (net (I := I) A B) N) (t r)
    (h : Can (sides (game A nb Λ B)) (raise (Pairwise.inner f (game A nb Λ B) (sight A B) level ora k y t)) r) :
    Gated t.2.1.1 → Gated r.2.2.1.1 := by
  obtain ⟨m, ⟨b, s⟩, v⟩ := t
  cases y with
  | aim x =>
    obtain ⟨o, ho, rfl⟩ := (raise_map _ _ ▸ h).map
    obtain ⟨T, T', ho⟩ := can_run (can_inside ho)
    rw [show (net (I := I) A B).aim x m = (fun y : Book G It × View G It => y.1.aim A B y.2 x) <$> call Call.book from rfl,
      run_map, run_call] at ho
    obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact (congrArg (·.2.1) e : r.2.1 = o.2) ▸ gated_stays hB _ _ _ _ hr
  | go x off =>
    obtain ⟨o, ho, rfl⟩ := (raise_map _ _ ▸ h).map
    obtain ⟨T, T', ho⟩ := can_run (can_inside ho)
    rw [show (net (I := I) A B).go x off m = (·, ()) <$> call (Call.pass x off) from rfl, run_map, run_call] at ho
    obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact (congrArg (·.2.1) e : r.2.1 = o.2) ▸ gated_stays hB _ _ _ _ hr
  | ora x =>
    obtain ⟨o, ho, rfl⟩ := (raise_map _ _ ▸ h).map
    obtain ⟨T, T', ho⟩ := can_law (can_inside ho)
    exact gated_stays hB _ _ _ _ ho
  | logged | sealed => cases h.pure; exact id
  | refit x t n π r' =>
    cases h.pure
    simp only [sight]
    split <;> exact id
  | svc y => obtain ⟨o, -, rfl⟩ := (raise_map _ _ ▸ h).map; exact id
theorem host_gated {K nb'} (x s r) (hs : Gated s.2.2.2.1.1)
    (h : Can (sides (game A nb Λ B)) (raise (atopHost K nb' f (game A nb Λ B) (sight A B) level ora x s)) r) :
    Gated r.2.2.2.2.1.1 := by
  obtain ⟨o, ho, rfl⟩ := (raise_map _ _ ▸ h).map
  rw [raise_serve] at ho
  exact Ends.can (step := fun _ w _ w' => Gated w.1.1 → Gated w'.1.1) (P := fun _ w => Gated w.1.1) (·.2) (inner_gated hB s.1)
    (Ends.keeps (I := fun w : (Book G It × Λ.σ) × _ => Gated w.1.1) (fun _ _ _ _ => id) _ hs) ho
end MoulinUnaided.Whole.DigestLayer.Ring
