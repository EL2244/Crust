import MoulinUnaided.Proof.Whole.Channels.LateWitStep
open MoulinUnaided.Box MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew echoAt Deaf Keeps together_round)
open MoulinUnaided.Whole.DigestLayer (Book)
open MoulinUnaided.Whole.Pairwise.Path (high walk_keyed)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {ρ₀ : ℕ} {K : ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {sl : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Slot k.N}
  {OK : (z : (W G).K.Z) → (W G).K.V z} {OG : Point (E G) → Val (E G)} {s : Crs (E G)} {X : Board k} {z : (W G).K.σ}
  {c : ℕ} {j h : MoulinUnaided.Box.Party G} {cs : List (Common (E G))} {r : MoulinUnaided.Box.Party G → Halt G} {y : MoulinUnaided.Box.Party G → Said k}

theorem play_roll (f : ℕ → MoulinUnaided.Box.Party G → Hub k (Said k)) (I : ℕ → Board k → Prop) (Q : ℕ → Said k → Board k → Prop)
    (step : ∀ c j X, (seatsOf ρ₀)[c]? = some j → I c X → ∃ y X', Plays K dr OK OG s z (f c j) X y X' ∧
      I (c + 1) X' ∧ Q c y X' ∧ ∀ c' < c, ∀ y', Q c' y' X → Q c' y' X') (h0 : I 0 X) :
    ∃ y X', Plays K dr OK OG s z (roll (task ρ₀) f) X y X' ∧ I (seatsOf (G := G) ρ₀).length X' ∧
      (∀ c j, (seatsOf ρ₀)[c]? = some j → Q c (y j) X') ∧ ∀ j ∉ seatsOf ρ₀, y j = none := by
  have aux : ∀ (l : List (MoulinUnaided.Box.Party G)) n X, (∀ i, l[i]? = (seatsOf ρ₀)[n + i]?) → n + l.length = (seatsOf (G := G) ρ₀).length → I n X →
      ∃ ys X', Plays K dr OK OG s z ((l.zipIdx n).mapM fun x => f x.2 x.1) X ys X' ∧ I (seatsOf (G := G) ρ₀).length X' ∧
        ys.length = l.length ∧ (∀ i y, ys[i]? = some y → Q (n + i) y X') ∧ ∀ c' < n, ∀ y', Q c' y' X → Q c' y' X' := by
    intro l
    induction l with
    | nil => exact fun n X _ e h => ⟨[], X, Under.pure _, e ▸ h, rfl, nofun, fun _ _ _ => id⟩
    | cons a l ih =>
      intro n X hl e h
      obtain ⟨y, X₁, p, i₁, q, kp⟩ := step n a X (hl 0).symm h
      obtain ⟨ys, X₂, p', i₂, len, q', kp'⟩ := ih (n + 1) X₁ (fun i => (hl (i + 1)).trans (by congr 1; omega)) (by simp at e; omega) i₁
      refine ⟨y :: ys, X₂, ?_, i₂, by simp [len], fun i y' hi => ?_, fun c' l y' h => kp' c' (by omega) y' (kp c' l y' h)⟩
      · rw [List.zipIdx_cons, List.mapM_cons]
        exact Under.bind p (Under.bind p' (Under.pure _))
      · rcases i with _ | i
        · cases hi; exact kp' n (by omega) _ q
        · exact (by omega : n + 1 + i = n + (i + 1)) ▸ q' i y' hi
  obtain ⟨ys, X', p, i, len, q, -⟩ := aux _ 0 X (fun i => by rw [Nat.zero_add]) (Nat.zero_add _) h0
  refine ⟨_, X', Under.map _ p, i, fun c j hc => ?_, fun j hj =>
    List.getD_eq_default _ _ (len.trans_le (List.idxOf_eq_length_iff.2 hj).ge)⟩
  obtain ⟨l1, l2⟩ := List.getElem?_eq_some_iff.1 hc
  have e := (show (seatsOf ρ₀).Nodup from Enter.seats_nodup (task ρ₀)).idxOf_getElem c l1
  rw [l2] at e
  have := q c _ (List.getElem?_eq_getElem (len ▸ l1))
  rw [Nat.zero_add] at this
  erw [e, List.getD_eq_getElem _ _ (len ▸ l1)]
  exact this
variable (K dr sl) in
structure Rest (ρ₀ : ℕ) (cs : List (Common (E G))) (giv : MoulinUnaided.Box.Party G → Engine.Dealt) (r : MoulinUnaided.Box.Party G → Halt G) (y : MoulinUnaided.Box.Party G → Said k)
    (X : Board k) : Prop where
  glob : Glob k ρ₀ K dr sl X cs
  seat : ∀ c j, (seatsOf ρ₀)[c]? = some j → Pos k ρ₀ sl X cs (giv j) j (r j) c ∧ Mark k ρ₀ X cs j (r j) ∧ Told k ρ₀ K dr sl cs j (r j) (y j)
  first : cs ≠ [] → ∀ i ∈ (task (G := G) ρ₀).old, cs.getLast?.elim [] (·.aux i) = listing (K i) 0
theorem Rest.all {giv} (B : Rest K dr sl ρ₀ cs giv r y X) (i) (hi : i ∈ (task (G := G) ρ₀).old) :
    Mark k ρ₀ X cs i (r i) ∧ Told k ρ₀ K dr sl cs i (r i) (y i) := (Enter.place_of (mem_all.2 hi)).elim fun c h => (B.seat c i h).2
theorem echo_old (hj : j ∈ (task (G := G) ρ₀).old) (hh : h ∈ (task (G := G) ρ₀).old) (i) :
    echoAt (task ρ₀) 14 j i = echoAt (task ρ₀) 14 h i := by simp only [echoAt, hj, hh]
def Blind (k' : Got (E G) → PartyProg (E G) (Option (Kept (E G)))) : Prop := ∀ x v, k' { x with body.vals := v } = k' x
end Moulin.Proof.Late.Wit
