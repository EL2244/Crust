import NilasRoot.Proof.Families
import MoulinUnaided.Main
/-! # How often a step of Graupel or unaided Moulin calls `H` -/
noncomputable section
namespace NilasRoot
open Classical Function Common Common.Threshold

/-- A bound on calls carries over to the split oracles. -/
theorem works_over {O S : Oracles} (ι : S.Among O) (T : Root O) (c : O.Z → Bool) (hc : ∀ y, c (ι.point y)) {w}
    (f : T.first.Calls c w) (h : ∀ x s, (T.host x s).Calls c w) : (T.over ι).Works true Sum.isLeft w := by
  have pl (x : O.Z) : (ι.place x).Calls Sum.isLeft (1 * (c x).toNat) := by
    unfold Oracles.Among.place; split_ifs with e
    · obtain ⟨y, rfl⟩ := e
      rw [hc]; exact (Prog.Calls.call_one _).map
    · exact Prog.Calls.call_zero rfl _
  exact ⟨fun _ => True, ⟨(Prog.Calls.via pl f).mono (by simp), leaves_true _⟩,
    fun x s _ => ⟨(Prog.Calls.via pl (h x s)).mono (by simp), leaves_true _⟩⟩
/-- The calls in one answer of the threshold game. -/
theorem calls_answer {O : Type} {RO : O → Type} {τ : Types} {S : Scheme τ O RO} (M : Model S) (c : O → Bool) {a b k : ℕ}
    (st₁ : ∀ i r x u s, (S.step i r x u s).Calls (Sum.elim c fun _ => false) a)
    (st₂ : ∀ i r x u s, (S.step i r x u s).Calls Sum.isRight b) (id : ∀ bad i x z, (S.ideal bad i x z).Calls c k)
    (x : Threshold.Move S) (hx : ¬ x.isOracle) (g) (kb : k ≤ a + k * b := by omega) : (M.answer x g).Calls c (a + k * b) := by
  cases x with
  | oracle z => exact absurd rfl hx
  | step i run x =>
    refine Prog.Calls.ite (Prog.Calls.sample_bind fun u => Prog.Calls.bind_le (a := a + k * b) (b := 0) ?_ (fun _ => trivial) (by omega)) trivial
    have := Prog.Calls.serve_sum (o' := c) (Finset.univ : Finset Bool)
      (fun t x => if t then Sum.elim c (fun _ => false) x else Sum.isRight x) (fun t => if t then 1 else k)
      (h := S.link g.log.Corrupt i) (fun y z => by
        rcases y with y | y
        · exact (Prog.Calls.call y).map.mono (by simp)
        · exact (id _ _ y z).mono (by simp))
      (p := S.step i run x u (g.state i)) (m := fun t => if t then a else b) (fun t _ => by cases t; exacts [st₂ .., st₁ ..]) g.shared
    simpa using this
  | corrupt i => trivial
  | ideal c' x => exact Prog.Calls.ite ((id ..).map.mono kb) trivial

theorem moulin_calls (Q C) : let T := Root.threshold (O := moulinOracles) (MoulinUnaided.model Q) C id 4
    T.first.Calls (fun _ => true) 39 ∧ ∀ x s, (T.host x s).Calls (fun _ => true) 39 := by
  refine ⟨Prog.Calls.map (Prog.Calls.map (Prog.Calls.sample_bind fun _ => trivial)), fun x s => ?_⟩
  refine (calls_answer (MoulinUnaided.model Q) (fun _ => true) (a := 39) (b := 2) (k := 0) (fun i r x u s => ?_) (fun i r x u s => ?_)
    (fun bad i x z => ?_) x.1 x.2 s).mono (by omega)
  · have h₀ := MoulinUnaided.Machine.calls_step (c := Sum.elim Sum.isLeft fun _ => false) (a := 1) (b := 0) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) i r s x
    exact (Prog.Calls.via (k := 1) (fun y => by rcases y with (y | y) | y <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) h₀).mono (by omega)
  · have h₀ := MoulinUnaided.Machine.calls_step (c := Sum.elim Sum.isRight fun _ => true) (a := 0) (b := 1) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) i r s x
    exact (Prog.Calls.via (k := 1) (fun y => by rcases y with (y | y) | y <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) h₀).mono (by omega)
  · rcases x with y | y | y
    · refine Prog.Calls.map ?_
      rcases y with ⟨sid, t, N⟩ | ⟨sid, t, new⟩
      · cases i <;> trivial
      · cases i with
        | none => trivial
        | some i =>
          show Prog.Calls _ (Option.elim _ _ _) _
          cases MoulinUnaided.Prep.may z.1.1 bad i sid t new with
          | none => trivial
          | some N =>
            refine Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => trivial
            cases MoulinUnaided.Prep.drawn z.1.1 sid with
            | none => exact fun _ _ => trivial
            | some f => trivial
    · trivial
    · trivial
theorem moulinUnaidedWorks : MoulinUnaidedWorks := fun Q C => works_over _ _ (fun _ => true) (fun _ => rfl) (moulin_calls Q C).1 (moulin_calls Q C).2
theorem allCalls : AllCalls := by
  refine ⟨fun Z₀ L => ⟨fun _ => True, ⟨fun _ _ => trivial, leaves_true _⟩, fun m k _ => ⟨?_, leaves_true _⟩⟩, fun Q C => ?_⟩
  · exact ((Prog.Calls.sign (hash := (World.romWith Z₀.ν).hash) (fun _ => ⟨le_rfl, fun _ => trivial⟩) 55 L k.2.1 k.2.2 m).mono
      (by simp)).map
  · have pl (x) : (moulinHash.place x).Calls (fun _ => true) (1 * true.toNat) := by
      unfold Oracles.Among.place; split_ifs
      exacts [(Prog.Calls.call_one _).map, Prog.Calls.call_one _]
    exact ⟨fun _ => True, ⟨(Prog.Calls.via pl (moulin_calls Q C).1).mono (by simp), leaves_true _⟩,
      fun x s _ => ⟨(Prog.Calls.via pl ((moulin_calls Q C).2 x s)).mono (by simp), leaves_true _⟩⟩

namespace GraupelCalls
open Graupel
variable {E : Evaluator}
abbrev mk : Call E → Bool | .oracle (.H _) => true | _ => false
theorem fe {n β γ} (L : Fin n → Option β) {f : Fin n → β → Code E γ} {a} (h : ∀ k v, (f k v).Calls mk a) : (forEach L f).Calls mk (n * a) :=
  Prog.Calls.each fun k => by cases L k; exacts [trivial, (h k _).map]
theorem fe0 {n β γ} (L : Fin n → Option β) {f : Fin n → β → Code E γ} (h : ∀ k v, (f k v).Calls mk 0) : (forEach L f).Calls mk 0 :=
  by simpa using fe L h
theorem ea0 {n β} {f : Fin n → Code E β} (h : ∀ k, (f k).Calls mk 0) : (each n f).Calls mk 0 := by simpa using Prog.Calls.each h
theorem b0 {α β} {p : Code E α} {f : α → Code E β} {a} (h : p.Calls mk 0) (g : ∀ x, (f x).Calls mk a) : (p >>= f).Calls mk a :=
  Prog.Calls.bind_le h g (by omega)
theorem pad0 (p S m x) : (pad (E := E) p S m x).Calls mk 0 := (ea0 fun _ => by split_ifs; exacts [Prog.Calls.call_zero rfl _, trivial]).map
theorem coins0 (p s u x) : (coins (E := E) p s u x).Calls mk 0 := .call_zero rfl _
theorem hash0 (x) : (Graupel.hash (E := E) x).Calls mk 0 := .call_zero rfl _
theorem open0 {β} (S) {c : Party → Opener → Code E (Digest × β)} (h : ∀ j o, (c j o).Calls mk 0) (L r) : (openAll S c L r).Calls mk 0 :=
  (ea0 fun _ => by split_ifs; exacts [(h _ _).map, trivial]).map
theorem pick32 (A μ w) : (pickChallenge (E := E) A μ w).Calls mk 32 :=
  Prog.Calls.bind_le (Prog.Calls.each (a := 1) fun _ => .call_one _)
    (fun _ => Prog.Calls.bind (Prog.Calls.each (a := 1) fun _ => (Prog.Calls.call_one _).map) fun _ => .pure _ 0) (by omega)
theorem mapM0 {α β} {f : α → Code E β} (h : ∀ a, (f a).Calls mk 0) (l : List α) : (l.mapM f).Calls mk 0 := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact b0 (h x) fun _ => b0 ih fun _ => trivial
theorem step_calls (s : State E) (r x) : (Graupel.step s r x).Calls mk 1792 := by
  unfold Graupel.step; dsimp only; split
  · refine Prog.Calls.ite (Prog.Calls.sample_bind fun _ => ?_) trivial
    exact b0 (hash0 _) fun _ => b0 (coins0 ..) fun _ => b0 (.call_zero rfl _) fun _ => trivial
  · exact Prog.Calls.ite trivial trivial
  · refine Prog.Calls.ite trivial (b0 (open0 _ (fun _ _ => .call_zero rfl _) _ _) ?_)
    rintro (_ | pieces)
    · trivial
    · refine b0 (.call_zero rfl _) fun _ => b0 (ea0 fun _ => b0 (.call_zero rfl _) fun _ => .call_zero rfl _) fun _ =>
        b0 (hash0 _) fun _ => b0 (mapM0 (fun _ => hash0 _) _) fun _ => b0 (hash0 _) fun _ => Prog.Calls.ite
          (b0 (fe0 _ fun _ _ => b0 (coins0 ..) fun _ => b0 (coins0 ..) fun _ => b0 (pad0 ..) fun _ => b0 (coins0 ..) fun _ =>
            b0 (.call_zero rfl _) fun _ => trivial) fun _ => trivial) trivial
  · split
    · exact Prog.Calls.ite ((hash0 _).map.mono (by omega)) trivial
    · trivial
  · split
    · refine Prog.Calls.ite (Prog.Calls.bind_le (Prog.Calls.digest (k := 1) (fun _ => .call_one _) _ _) (b := 0) (fun _ => b0 (hash0 _) fun _ =>
        b0 (b0 (fe0 _ fun _ _ => .call_zero rfl _) fun _ => b0 (fe0 _ fun _ _ => .call_zero rfl _) fun _ =>
          (fe0 _ fun _ _ => (Prog.Calls.call_zero rfl _).map).map) fun _ => trivial) (by omega)) trivial
    · trivial
  · refine Prog.Calls.ite trivial (Prog.Calls.ite trivial (Prog.Calls.bind_le (fe (a := 32) _ fun _ _ =>
      b0 (open0 _ (fun _ _ => .call_zero rfl _) _ _) ?_) (b := 0) (fun _ => Prog.Calls.ite trivial (b0 (hash0 _) fun _ =>
        (fe0 _ fun _ _ => b0 (hash0 _) fun _ => b0 (coins0 ..) fun _ => (pad0 ..).map).map)) (by omega)))
    rintro (_ | st)
    exacts [trivial, (pick32 ..).map]
  · refine Prog.Calls.ite trivial (Prog.Calls.ite trivial (b0 (hash0 _) fun _ => (Prog.Calls.mono (fe0 _ ?_) (by omega)).map))
    rintro a ⟨⟨kept, ct, c⟩, v⟩
    exact b0 (hash0 _) fun _ => b0 (ea0 fun _ => hash0 _) fun _ => b0 (hash0 _) fun _ => b0 (hash0 _) fun _ =>
      b0 (ea0 fun _ => .call_zero rfl _) fun _ => b0 (coins0 ..) fun _ =>
      b0 (coins0 ..) fun _ => b0 (coins0 ..) fun _ => b0 (.call_zero rfl _) fun _ => b0 (pad0 ..) fun _ => b0 (pad0 ..) fun _ => trivial
  · trivial
end GraupelCalls
theorem graupelWorks : GraupelWorks := by
  intro E F T N C
  refine works_over graupelHash _ (fun z : Graupel.Oracle => match z with | .H _ => true | _ => false) (fun _ => rfl) ?_ fun x s => ?_
  · exact fun _ _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
  refine (calls_answer (Graupel.model F T N) _ (a := 1792) (b := 0) (k := 0) (fun i r x u s => ?_) (fun i r x u s => ?_)
    (fun _ _ x _ => x.elim) x.1 x.2 s).mono (by omega)
  · refine (Prog.Calls.via (k := 1) (o := fun z : Graupel.Oracle => match z with | .H _ => true | _ => false) (m := 1792) (fun y => ?_) ?_).mono (by omega)
    · exact ⟨(one_mul _).ge, fun _ => trivial⟩
    cases Graupel.input s.secrets x with
    | none => trivial
    | some y =>
      refine ((Prog.Calls.via (k := 1) (fun z => ?_) (GraupelCalls.step_calls s r y)).mono (by omega)).map
      rcases z with z | z | ⟨j, z⟩
      · cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
      all_goals trivial
  · refine Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun y => ?_) (Prog.Calls.none _ 0)
    exact ⟨le_rfl, fun _ => trivial⟩
end NilasRoot
