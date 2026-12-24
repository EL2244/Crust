import Rime.Witness.InnerControls.KeyBase
import Rime.Witness.InnerControls.KeyTri
import Rime.Witness.Live.KeyWin
noncomputable section
namespace Rime.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
theorem noDraw_verdict {G : Setting} (T : Signer G) (c k l ctx M a b) :
    NoDraw (verdict T c (fun y => (call (Ora.f y) : X T Out)) k l ctx M a b) := by
  have h : ∀ y, NoDraw (call (Ora.f (T := T) y) : X T _) := fun _ _ => trivial
  have d : ∀ m, NoDraw (digest (fun y => (call (Ora.f y) : X T Out)) k m) := fun m =>
    noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial
  have r : ∀ m s, NoDraw (recompute (fun y => (call (Ora.f y) : X T Out)) k m s) := fun m s =>
    noDraw_bind (d _) fun _ => noDraw_bind (h _) fun _ => trivial
  have p : ∀ m y, NoDraw (pointOf (fun y => (call (Ora.f y) : X T Out)) k m y) := fun m y => by
    unfold pointOf; cases Strong.sigDecode y
    · trivial
    · exact noDraw_bind (noDraw_bind (r _ _) fun _ => noDraw_bind (h _) fun _ => trivial) fun _ => noDraw_bind (r _ _) fun _ => trivial
  exact noDraw_bind (p _ _) fun _ => noDraw_bind (p _ _) fun _ => trivial
variable {z : Tri} {T : Signer z.y.G} {sess : (x : T.P) → T.A x}
def forgery (z : Tri) (v : Fin 3 → Key) : Forgery z.y.G :=
  ⟨⟨0, pub0 z.y, fun j => ((cert0 z.y j).1, v j, context "certify", (0 : Dig).bytes)⟩, [], [], forged 0, forged 0⟩
theorem gets_false {g : Table T} (f) {s : State T} (h : s.description = none) : Gets g f s false := fun c => by
  simp only [game, h]; rfl
theorem gets_true (hT : ∀ msg x, ¬ T.Released [] msg x) (p : Description z.y.G) {s : State T} (h : s.description = some p) (h' : s.log = []) :
    Gets (toyTable T sess fun _ => 0) (forgery z p.keys) s true := fun c => by
  have e : Live.val (toyTable T sess fun _ => 0) (check p (forgery z p.keys).recoveryData) = some (group0 z.y) := by
    simp [check, val_test, val_all, toyTable, toyH, zeroAns, forgery, pub0, cert0, listed3, group0]
  refine (congrArg₂ fixed (table_eq _) (last_eq T c _ s p h)).trans ((fixed_lower _ _).trans ?_)
  rw [fixed_of_noDraw _ (noDraw_bind (sure_check ..) fun o => by cases o; exacts [trivial, noDraw_verdict ..]), ev_bind]
  rw [Live.val] at e; rw [e, h']
  exact congrArg _ (ev_verdict (toyTable T sess fun _ => 0) (hash := fun y => call (Ora.f y)) (o := 0) T hT c (fun _ => rfl)
    (group0 z.y).pk)
variable (hs : ∀ x, sess x ∈ (T.law x).support) (hy : z.y.Fit) (hT : ∀ msg x, ¬ T.Released [] msg x)
include hs
theorem holds_name (rule : Rule) {l s p} (h : Goes (toyTable T sess fun _ => 0) answer (st0 T) l s)
    (no : ¬ (s.description = none ∧ p ∉ s.away ∧ ∀ i, Honest i → s.vk i = some (p.keys i)))
    (yes : (rule = .again ∨ s.description = none) ∧ (rule = .away ∨ p ∉ s.away) ∧ Injective p.keys ∧
      (rule = .keys ∨ ∀ i, Honest i → s.vk i = some (p.keys i)))
    (b : Break (toyTable T sess fun _ => 0) l s { s with description := p } rule (.name p) ()) : Holds T rule := by
  refine ⟨_, toyTable_support T sess _ hs, l, s, .name p, (), _, reach_of h, fun o ho => ?_, ?_, b⟩
  · rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact if_neg fun x => no ⟨x.1, x.2.1, x.2.2.2⟩
  · exact (PMF.mem_support_pure_iff _ _).2 (congrArg _ (if_pos (by simpa using yes)).symm)
omit hs in
theorem seed_inj : Injective (toySeed 3) := toySeed_inj (by decide)
include hT
theorem holds_keys : Holds T .keys := by
  have ne : ∀ j, vk0 z.y j ≠ some (toySeed 3 j + 1) := fun j => by
    unfold vk0; split <;> simp [key_one]
  exact holds_name hs .keys (.nil _) (p := ⟨[], fun j => toySeed 3 j + 1⟩) (fun x => ne 1 (x.2.2 1 (by simp [honest_iff])))
    ⟨.inr rfl, .inr List.not_mem_nil, (add_left_injective 1).comp seed_inj, .inl rfl⟩
    ⟨rfl, ne, _, gets_false _ rfl, gets_true hT _ rfl rfl⟩
theorem holds_away : Holds T .away := by
  let x (j : Fin 3) : (x : Call T) × x.Reply := ⟨.away j (.certify (.inl (p0 z.y)) 0 0 (number (G := z.y.G) j) (.replicate (32 * secretLength (G := z.y.G) j) 0) [] 0),
    some (0, 1, sig0 z.y j "certify" 0)⟩
  have go : ∀ (j : Fin 3) (a), j ≠ 0 → ev (toyTable T sess fun _ => 0) (answer (x j).1 { st0 T with away := a }) =
      ((x j).2, { st0 T with away := p0 z.y :: a }) := fun j a hj => by
    have e : Live.val (toyTable T sess fun _ => 0) (Away.answer (T := T) (toySeed 3 j)
        (.certify (.inl (p0 z.y)) 0 0 (number (G := z.y.G) j) (.replicate (32 * secretLength (G := z.y.G) j) 0) [] 0)) = some (0, 1, sig0 z.y j "certify" 0) := by
      simp [Away.answer, Root.value, val_hostSign, toyTable, toyH, zeroAns, cert0, sig0, fun_zero]
    rw [Live.val] at e
    simp [x, answer, st0, honest_iff, hj, Away.root, e]
  refine holds_name hs .away (l := [x 1, x 2]) (goes_one (go 1 [] (by simp)) (goes_one (go 2 _ (by simp)) (.nil _))) (p := p0 z.y)
    (fun h => h.2.1 (.head _)) ⟨.inr rfl, .inl rfl, seed_inj, .inr fun i hi => if_pos hi⟩
    ⟨rfl, _, gets_false _ rfl, gets_true hT _ rfl rfl, fun j hj => ⟨.replicate (32 * secretLength (G := z.y.G) j) 0, [], 0, 0, 1, ?_, ?_⟩⟩
  · rw [xor_zeros (Nat.mul_le_mul_left _ (secret_le (G := z.y.G) j)), List.append_nil]; rfl
  · have : j = 1 ∨ j = 2 := by have := (honest_iff z j).1 hj; revert this; fin_cases j <;> simp
    rcases this with rfl | rfl; exacts [.head _, .tail _ (.head _)]
omit hT in
include hy in
theorem holds_again : Holds T .again := by
  have ne : p0 z.y ≠ ⟨[0], toySeed 3⟩ := by simp [p0]
  refine holds_name hs .again (goes5 hy) (p := ⟨[0], toySeed 3⟩) (fun h => nomatch h.1)
    ⟨.inl rfl, .inr List.not_mem_nil, seed_inj, .inr fun i hi => if_pos hi⟩
    ⟨p0 z.y, rfl, 1, 0, pub0 z.y, (cert0 z.y 1).1, (cert0 z.y 1).2, by simp [honest_iff],
      ⟨0, .four (e4 z.y), by simp [play5, steps, honest3]⟩, fun o ho => ?_, fun o ho => ?_⟩
  · simp only [answer] at ho
    rw [if_neg (by simp [Away.root, st])] at ho
    exact congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).1 ho)
  · have s : ∀ d, Sure (Away.answer (T := T) (toySeed 3 1) (.reopen (.inl (p0 z.y)) (0 : Dig) d (number (G := z.y.G) 1)
        (cert0 z.y 1).1 (cert0 z.y 1).2)) := fun _ =>
      (Sure.H _).bind fun _ => (Sure.H _).bind fun _ => (Sure.H _).bind fun _ => (Sure.H _).bind fun _ =>
        (Sure.test _).bind fun _ => .H _
    simp only [answer, st] at ho
    rw [if_pos ⟨by simp [honest_iff], by simp [Away.root, ne]⟩, fixed_of_noDraw _ (noDraw_map _ (s _)), PMF.mem_support_pure_iff] at ho
    rw [ho, ev_map]
    change Live.val _ _ = _
    simp [Away.answer, Root.value, val_test, toyTable, toyH, zeroAns, cert0, sig0]
end Rime.Control
