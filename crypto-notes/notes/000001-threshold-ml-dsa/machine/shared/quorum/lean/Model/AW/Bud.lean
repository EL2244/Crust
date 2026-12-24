import Model.AW.Stmt
import Model.PF2.Count
/-! The calls of twoS. -/
namespace E2E.AW.Ea
open MM Fields Classical Skel Skel.Prog PF2 PW
attribute [local irreducible] unifT tab textOf xorY partAt usePts
variable {N : Nat} {α : Type} (h m : Nat)

/-- A call of H costs h, another call of fun3 costs m. -/
def c2 (q : Q2) : Nat := match q with | .hash _ => h | _ => m
def cL : QS JL → Nat | .hash _ => h | .kg _ => m | .sample .. => m | .job _ _ (.data _) => 0 | .job .. => m | _ => 0
def cS : QS Job → Nat | .hash _ => h | .kg _ => m | .sample .. => m | .job .. => m | _ => 0
def left {Q R : Type} (c : Q → Nat) : Q ⊕ R → Nat | .inl q => c q | .inr _ => 0
theorem b_fail {Q A : Type} {c : Q → Nat} {n} : Budget c (Prog.fail : Prog Q A α) n := fun b _ => b.elim
variable {h m}
theorem b_two {q} {f : A2 → SP N α} {n} (e : c2 h m q ≤ n) (g : ∀ a, Budget (left (left (c2 h m))) (f a) 0) :
    Budget (left (left (c2 h m))) (ask2 q f) n := ⟨e, fun a => by
  dsimp only; split
  · exact (g _).mono (Nat.zero_le _)
  · exact b_fail⟩
theorem b_see {mv o} {f : Ob → SP N α} {n} (g : ∀ a, Budget (left (left (c2 h m))) (f a) n) : Budget (left (left (c2 h m))) (askO mv o f) n :=
  ⟨Nat.zero_le _, fun a => by
    dsimp only; split
    · exact g _
    · exact b_fail⟩
theorem share_bud (E : Env) (s : SL) (q) : Budget (left (left (c2 h m))) (shareS (N := N) E s q) (cL h m q) := by
  have o : ∀ s x a i w v n, Budget (left (left (c2 h m))) (one (N := N) E s x a i w v) n := fun _ _ _ _ _ _ _ => b_see fun _ => trivial
  unfold shareS; split
  case h_9 =>
    refine ⟨Nat.le_refl _, fun a => ?_⟩
    dsimp only; split
    · exact b_see fun _ => trivial
    · exact b_fail
  all_goals try unfold jobS
  all_goals repeat' first | exact o .. | exact b_fail | exact trivial | exact b_see fun _ => trivial | refine b_two (Nat.le_refl _) fun _ => ?_ | split | dsimp only
theorem b_down {q} {f : AS → EP N α} {n} (e : cL h m q ≤ n) (g : ∀ a, Budget (left (cL h m)) (f a) 0) : Budget (left (cL h m)) (down q f) n :=
  ⟨e, fun a => by
    dsimp only; split
    · exact (g _).mono (Nat.zero_le _)
    · exact b_fail⟩
theorem b_spy {p w o} {f : Ob2 → EP N α} {n} (g : ∀ a, Budget (left (cL h m)) (f a) n) : Budget (left (cL h m)) (spy p w o f) n :=
  ⟨Nat.zero_le _, fun a => by
    dsimp only; split
    · exact g _
    · exact b_fail⟩
theorem b_own (s : SE) (x n) : Budget (left (cL h m)) (own (N := N) s x) n := b_spy fun _ _ _ => trivial
theorem b_all : ∀ (l : List Bytes) (s : SE), Budget (left (cL h m)) (ownAll (N := N) l s) 0
  | [], _ => trivial
  | x :: l, s => (b_own s x 0).bind (m := 0) fun r => bud_map (b_all l r.2) _
theorem b_str (s : SE) (r y σ n) : Budget (left (cL h m)) (str (N := N) s r y σ) n := by
  unfold str; dsimp only; split
  · exact b_spy fun _ => b_spy fun _ => bud_map ((b_all ..).mono (Nat.zero_le _)) _
  · split
    · trivial
    · exact b_spy fun _ _ _ => trivial
theorem b_late (s : SE) (r b y i w) : Budget (left (cL h m)) (late (N := N) s r b y i w) m := by
  unfold late; split
  · exact b_str ..
  · exact b_str ..
  · split
    · refine b_spy fun _ => ?_
      dsimp only; split
      · exact b_down (Nat.le_refl _) fun _ => trivial
      · trivial
    · exact b_spy fun _ => trivial
  · exact b_spy fun _ => trivial
  · exact b_spy fun _ => trivial
theorem eta_bud (s : SE) (q) : Budget (left (cL h m)) (eta (N := N) s q) (cS h m q) := by
  unfold eta; split
  all_goals repeat' first | exact b_late .. | exact bud_map (b_own ..) _ | exact b_fail | exact trivial | exact b_spy fun _ => trivial |
    refine b_down (Nat.le_refl _) fun _ => ?_ | split | dsimp only
theorem two_bud (E : Env) {A : AdvS Job α} {n} (a : Budget (cS h m) A n) : Budget (c2 h m) (twoS N E A) n := fun u _ =>
  bud_map (Budget.via (c := left (left (c2 h m))) (fun _ q => by
    rcases q with (q | q) | q
    · exact ⟨Nat.le_refl _, fun _ => trivial⟩
    · trivial
    · trivial) (Budget.via (share_bud E) (T := .coin (unifT (Lt N)) (etaOf · A)) (fun lt _ => bud_map (Budget.via (c := left (cL h m)) (fun _ q => by
      cases q
      · exact ⟨Nat.le_refl _, fun _ => trivial⟩
      · trivial) (Budget.via eta_bud a _) _) _) _) _) _
theorem _root_.E2E.AW.two : StTwo := fun _ _ E _ _ _ a b =>
  ⟨bud_le (fun q => by cases q <;> exact Nat.le_refl _) (two_bud (h := 1) (m := 0) E (bud_le (fun q => by cases q <;> simp [cS, QS.isHash]) a)),
   bud_le (fun q => by cases q <;> exact Nat.le_refl _) (two_bud (h := 0) (m := 1) E (bud_le (fun q => by cases q <;> exact Nat.le_refl _) b))⟩

end E2E.AW.Ea
