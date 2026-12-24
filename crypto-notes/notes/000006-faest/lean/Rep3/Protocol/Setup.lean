import Rep3.Protocol.Channels
/-! The set-up and the comparison of identifiers. -/
namespace Faest.Rep3.Three
namespace Nw
open Len (p11 p12 p21 p22)
variable {R : Party → Result → Result → Prop} {Ch : Party → Party → Chan} {E : Setting} {h : List Action}

theorem three : ∀ i j : Party, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
theorem ne12 : ∀ i : Party, i + 1 ≠ i + 2 := by decide
theorem ne1 : ∀ i : Party, i + 1 ≠ i := by decide
theorem ne2 : ∀ i : Party, i + 2 ≠ i := by decide

theorem hidden_honest (E : Setting) : E.corrupt ≠ some E.hidden := fun e => ne2 E.hidden (by
  conv => rhs; rw [Setting.hidden, e]
  rfl)

/-- The string from `i` to `j`. -/
def string (E : Setting) (h : List Action) (i j : Party) : Seed :=
  if E.corrupt = some i then ofBits 256 ((queue h j).getD 0 []) else if j = i + 2 then (E.fresh i).1 else (E.fresh i).2

def seed (E : Setting) (h : List Action) (j : Party) : Seed := string E h j (j + 2) ^^^ string E h (j + 2) j

theorem streamsAfter_eq (σ j) : streamsAfter E σ h j = E.streams σ j (seed E h j) := by
  simp only [streamsAfter, seed, string, p22, ite_true, ite_eq_right (ne1 j).symm]

def withSetup (E : Setting) (h : List Action) (Ch : Party → Party → Chan) (i j : Party) : Chan
  | 0, m, m' => m = m' ∧ ofBits 256 m = string E h i j ∧ (E.corrupt = some i → queue h j ≠ [])
  | 1, m, m' => m = m' ∧ (E.corrupt ≠ some i → (joined h i).isSome ∧ identOf h i = m ∧ (E.corrupt ≠ none → queue h i ≠ []))
  | n + 2, m, m' => Ch i j n m m'

theorem start_like {π π' : Protocol} {ex ex' : Party → Seed → Stream} (hl : ∀ i j n m m', Ch i j n m m' → Looks E.corrupt j m m')
    (hc : ∀ c j n m, E.corrupt = some c → (sentOf h j)[n]? = some m → Ch c j n m m)
    (hm : Ready E h → ∀ i, E.corrupt ≠ some i → Match R Ch i (fun _ _ => 0)
      (π i (identOf h E.hidden) (inputOf h i) (ex i (seed E h i)) (ex (i + 1) (seed E h (i + 1))))
      (π' i (identOf h E.hidden) (inputOf h i) (ex' i (seed E h i)) (ex' (i + 1) (seed E h (i + 1))))) :
    Like R ((netAfter E.corrupt (fun i => π.start ex (E.fresh i) i) h).view E.corrupt)
      ((netAfter E.corrupt (fun i => π'.start ex' (E.fresh i) i) h).view E.corrupt) := by
  refine view_like (Ch := withSetup E h Ch) (fun i j n m m' e => ?_) (fun c j n m e q => ?_) fun i x hi hx => ?_
  · match n, e with
    | 0, e | 1, e => exact e.1 ▸ .refl
    | n + 2, e => exact hl _ _ _ _ _ e
  · match n, q with
    | 0, q => exact ⟨rfl, by simp [string, e, q], fun _ z => by simp [z] at q⟩
    | 1, q => exact ⟨rfl, fun n => absurd e n⟩
    | n + 2, q => exact hc c j n m e (by rwa [sentOf, List.getElem?_drop, Nat.add_comm])
  have s1 : string E h i (i + 2) = (E.fresh i).1 := by rw [string, ite_eq_right hi, ite_eq_left rfl]
  have s2 : string E h i (i + 1) = (E.fresh i).2 := by rw [string, ite_eq_right hi, ite_eq_right (ne12 i)]
  refine Match.round (fun _ _ => some 0) (fun _ => ⟨rfl, by rw [s1, ofBits_toBits], (absurd · hi)⟩)
    (fun _ => ⟨rfl, by rw [s2, ofBits_toBits], (absurd · hi)⟩) fun a a' b b' (ha : _ ∧ _) (hb : _ ∧ _) => ?_
  obtain ⟨rfl, ha, qa⟩ := ha
  obtain ⟨rfl, hb, qb⟩ := hb
  split
  · exact .stop
  have mine : (joined h i).isSome ∧ identOf h i = x.1 ∧ (E.corrupt ≠ none → queue h i ≠ []) := by
    refine ⟨by rw [hx]; rfl, by rw [identOf, hx]; rfl, fun n => ?_⟩
    obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 n
    rcases three i c with rfl | rfl | rfl
    · exact absurd e hi
    · exact qb e
    · exact qa e
  refine Match.round (fun _ _ => some 0) (fun _ => ⟨rfl, fun _ => mine⟩) (fun _ => ⟨rfl, fun _ => mine⟩)
    fun u u' v v' (hu : _ ∧ _) (hv : _ ∧ _) => ?_
  obtain ⟨rfl, hu⟩ := hu
  obtain ⟨rfl, hv⟩ := hv
  split
  · exact .stop
  rename_i same
  obtain ⟨rfl, rfl⟩ : u = x.1 ∧ v = x.1 := by simpa using same
  have all (j) (hj : E.corrupt ≠ some j) : (joined h j).isSome ∧ identOf h j = x.1 ∧ (E.corrupt ≠ none → queue h j ≠ []) := by
    rcases three i j with rfl | rfl | rfl
    · exact mine
    · exact hv hj
    · exact hu hj
  have id := (all _ (hidden_honest E)).2.1
  have m := hm ⟨decide_eq_true fun j hj => (all j hj).1, fun j hj => id ▸ (all j hj).2⟩ i hi
  rw [id, inputOf, hx, seed, seed, p12, s1, s2, ← ha, ← hb, BitVec.xor_comm (ofBits 256 b)] at m
  intro p p' n n' hp hn
  have := m p p' n n' (hp.move fun _ _ _ e => e) (hn.move fun _ _ _ e => e)
  exact ⟨this.1.move fun _ _ _ e => e, this.2.1.move fun _ _ _ e => e, this.2.2⟩

theorem Match.same {i k} {p p' : Proc Result} (e : p = p') : Match (fun _ => Eq) (fun _ _ _ => Eq) i k p p' := by
  intro a a' b b' ha hb
  rw [e, ha.eq fun _ _ _ => id, hb.eq fun _ _ _ => id]
  refine ⟨.refl fun _ _ => rfl, .refl fun _ _ => rfl, ?_⟩
  cases (p'.run a' b').status <;> constructor; rfl

end Nw

open Nw in
theorem setupStep : SetupStep := fun E h => by
  have hl (i j : Party) (n : Nat) (m m') (e : m = m') : Looks E.corrupt j m m' := e ▸ .refl
  refine ⟨fun π σ => ?_, fun b b' e => ?_, fun b => ?_, fun no b b' => ?_⟩
  · exact (start_like hl (fun _ _ _ _ _ _ => rfl) fun _ i _ => .same (by simp only [streamsAfter_eq])).eq fun _ _ _ => id
  · exact (start_like hl (fun _ _ _ _ _ _ => rfl) fun _ i hi => .same (e i hi)).eq fun _ _ _ => id
  · simp only [play, netAfter, List.foldl_map]
    congr 2; funext N a; cases a <;> rfl
  · have l : Like (fun _ _ _ => False) (play E b h) (play E b' h) := start_like hl (fun _ _ _ _ _ _ => rfl) (absurd · no)
    exact ⟨l.eq nofun, fun i out e => (l.output e).elim fun _ => id⟩

end Faest.Rep3.Three
