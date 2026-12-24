import Sylvanite.Proof.Math.Quantum.G9Glue
import Sylvanite.Proof.Math.Quantum.SearchInst
/-! Collisions of tag hashes and input hashes. -/
open ENNReal
namespace Sylvanite.Suite.G9
open Quantum Params
open Sylvanite.Comp hiding pure
open Hidden (fill show_ Cons)
variable {S : Suite} {M : Reg S.Q} {A : S.WAdv M} {qH qE qV : ℕ}

/-- The tag hashes and input hashes. -/
def Hashed : S.Q → Prop
  | .inl (.ht ..) => True
  | .inl (.h1 ..) => True
  | _ => False

theorem val_le {ε₁ εT : ℝ≥0∞} (hS : S.H.Spread ε₁ εT) (q : S.Q) (v) :
    Pr (unif S.R q) (val q · = some v) ≤ ε₁ + εT := by
  have z : ∀ q, (∀ r, val q r = none) → Pr (unif S.R q) (val q · = some v) ≤ ε₁ + εT :=
    fun q h => (pr_eq_zero fun r _ => by simp [h]).le.trans zero_le
  rcases q with (_ | _ | ⟨k, t, i⟩ | ⟨k, t⟩ | _ | _) | q
  all_goals first | exact z _ fun _ => rfl | skip
  · refine le_add_right (le_trans (Privacy.Pr_mono _ fun r _ e => ?_) (hS.x (v.elim (fun _ => 0) Prod.snd)))
    cases e; rfl
  · by_cases he : S.P.e = 0
    · exact z _ fun _ => if_pos he
    let i : Fin S.P.e := ⟨0, Nat.pos_of_ne_zero he⟩
    refine le_add_left (le_trans (Privacy.Pr_mono _ fun r _ e => ?_)
      (hS.h (Pi.single i 1) (v.elim (· i) fun _ => 0) (by simp)))
    simp only [val, if_neg he, Option.map_eq_some_iff] at e
    obtain ⟨h, a, rfl⟩ := e
    exact ⟨h, a, by simp⟩

open Classical in
/-- Counts reads of those hashes. -/
noncomputable def wHashed (q : S.Q) : ℕ := if Hashed q then 1 else 0

theorem wHashed_le (q : S.Q) : wHashed q ≤ 1 := by unfold wHashed; split_ifs <;> simp

theorem cost_srv (G : S.SymQ → S.P.Mu) (k : S.Pub) (q : S.Q ⊕ S.WitQ) (s) :
    ((witServer k q s).subst (fixG G)).Cost wHashed
      (Sum.elim (fun _ => 1) (fun q => WitQ.wE q + 2 * WitQ.wV q) q) := by
  refine Cost.subst (w := Sum.elim wHashed fun _ => 0) ?_ ?_
  · rintro (q | q)
    exacts [Cost.ask _, .pure _ _]
  have hq : ∀ q : S.HQ, Cost (R := S.HSR) (Sum.elim wHashed fun _ => 0) (liftL (hash q))
      (wHashed (.inl q)) := fun q => Cost.liftL (Cost.ask (w := wHashed) _)
  have h0 : ∀ {α} (c : S.Sym α), Cost (R := S.HSR) (Sum.elim wHashed fun _ => 0) (liftR c) 0 :=
    fun c => Cost.liftR (Cost.zero c)
  rcases q with q | ⟨t, ct, w⟩ | ⟨t, i, o⟩
  · exact ((Cost.liftL (Cost.ask (w := wHashed) q)).mono (wHashed_le q)).map _
  · refine ((hq _).mono (wHashed_le _)).bind (m := 0) fun r => ?_
    split
    · split_ifs
      swap; · exact .pure _ _
      refine (h0 _).bind (m := 0) fun c => Cost.bind (n := 0) (m := 0) ?_ fun _ => .pure _ _
      refine Cost.liftL ?_
      unfold respondSym
      dsimp only
      split_ifs
      · exact .pure _ _
      · exact Cost.bind (n := 0) (m := 0) (Cost.query' (n := 0) (fun _ => .pure _ _)
          (by simp [wHashed, Hashed])) fun _ => .pure _ _
    · exact .pure _ _
  · refine Cost.map (((hq _).mono (wHashed_le _)).bind (m := 1) fun r => ?_) _
    split
    · refine ((hq _).mono (wHashed_le _)).bind (m := 0) fun r => (h0 _).bind (m := 0) fun F => ?_
      split_ifs
      · exact .pure _ _
      · exact ((hq _).mono (by simp [wHashed, Hashed])).map _
    · exact .pure _ _

theorem coll_le {ε₁ εT : ℝ≥0∞} (hS : S.H.Spread ε₁ εT) (hA : A.Bounded qH qE qV) (k : S.Pub)
    (G : S.SymQ → S.P.Mu) (n : ℕ) {L : Log S.Q S.R} (hL : Fresh₀ L) :
    Pr (Sylvanite.out (unif S.R) (den ask (collG G A k n)) L) (fun o => Collide o.1 o.2) ≤
      8 * ((qH + qE + 2 * qV + n : ℕ) : ℝ≥0∞) ^ 3 * (ε₁ + εT) := by
  refine coll_list (f := val) (rel := Hashed) (val_le hS) ?_ (Cost.map ?_ _) n ?_
  · rintro ((_ | _ | _ | _ | _ | _) | q) r h
    all_goals first | exact h rfl | trivial
  · refine Cost.sim ?_ (((hA k).1.add (hA k).2.1).add ((hA k).2.2.smul 2)) _
    rintro ((I | q) | q) s
    · exact (Cost.ask _).map _
    · exact (Cost.ask _).map _
    · refine Cost.liftR ((cost_srv G k q s).mono ?_)
      rcases q with q | q <;> simp [weight]
  · rintro ⟨(_ | _ | _ | _ | _ | _) | q, r⟩ he h
    all_goals first | exact h | simpa using hL _ he _ rfl

end Sylvanite.Suite.G9
