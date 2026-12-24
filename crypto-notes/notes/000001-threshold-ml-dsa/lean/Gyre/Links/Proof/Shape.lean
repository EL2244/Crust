import Gyre.Links.Proof.Walk
/-! # Which calls a move makes, and what it keeps of the state -/
noncomputable section
namespace Gyre.Links.Shape
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {π : Primitives}

def _root_.Gyre.Links.Proc.Settled (x : Proc p π) : Prop := x.halted ∨ x.script.isSome
structure Keeps (x y : Proc p π) : Prop where
  party : y.party = x.party
  job : y.job = x.job
  dealt : x.members.isSome → y.members = x.members ∧ y.out = x.out ∧ y.own = x.own
  said : ∀ c ∈ x.said, c ∈ y.said
  settled : x.Settled → y.Settled ∧ y.keys = x.keys
theorem Keeps.refl (x : Proc p π) : Keeps x x := ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ h => h, fun h => ⟨h, rfl⟩⟩
/-- A step of a process that has dealt. -/
structure Steps (x y : Proc p π) : Prop extends Keeps x y where
  members : y.members = x.members
  out : y.out = x.out
  keys : (∀ l, (x.keys l).isSome → x.Settled) → ∀ l, (y.keys l).isSome → y.Settled
theorem Steps.refl (x : Proc p π) : Steps x x := ⟨.refl x, rfl, rfl, id⟩
def Grows (s s' : State p π) : Prop := ∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, s'.procs[n]? = some y ∧ Keeps x y
def Fine (keys : ℕ → Party p → Key) (s : State p π) : Prop := ∀ (n : ℕ) x, s.procs[n]? = some x → x.party ∉ p.C ∧ n < p.procs ∧
  (∀ M ∈ x.members, M.1 x.party = some n ∧ x.out = keys n) ∧ ∀ l, (x.keys l).isSome → x.Settled
theorem Grows.refl (s : State p π) : Grows s s := fun _ x h => ⟨x, h, .refl x⟩
theorem grows_set {s s' : State p π} {n : ℕ} {x y : Proc p π} (hx : s.procs[n]? = some x) (k : Keeps x y)
    (e : s'.procs = s.procs.set n y) : Grows s s' := fun m w hw => by
  rw [e]; by_cases h : n = m
  · subst h; rw [hx] at hw; cases hw
    exact ⟨y, by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1], k⟩
  · exact ⟨w, by rw [List.getElem?_set_ne h]; exact hw, .refl w⟩
theorem fine_set {keys : ℕ → Party p → Key} {s s' : State p π} {n : ℕ} {y : Proc p π} (f : Fine keys s)
    (hy : y.party ∉ p.C ∧ n < p.procs ∧ (∀ M ∈ y.members, M.1 y.party = some n ∧ y.out = keys n) ∧ ∀ l, (y.keys l).isSome → y.Settled)
    (e : s'.procs = s.procs.set n y) : Fine keys s' := fun m w hw => by
  rw [e] at hw; by_cases h : n = m
  · subst h; rw [List.getElem?_set_self'] at hw
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hw; exact hy
  · rw [List.getElem?_set_ne h] at hw; exact f m w hw
theorem dealer_iff {s : State p π} {sid : Batch p π} {i : Party p} {w : ℕ × Proc p π} : s.dealer sid i = some w ↔
    sid.2 i = some w.1 ∧ s.procs[w.1]? = some w.2 ∧ w.2.party = i ∧ w.2.job = sid.1 ∧ w.2.members.map (·.1) = some sid.2 := by
  obtain ⟨n, x⟩ := w
  simp only [State.dealer, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff, Prod.mk.injEq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨m, h1, y, ⟨h2, h3⟩, rfl, rfl⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨n, h1, x, ⟨h2, h3⟩, rfl, rfl⟩
theorem Grows.dealer {s s' : State p π} (g : Grows s s') {sid : Batch p π} {i : Party p} {w : ℕ × Proc p π}
    (h : s.dealer sid i = some w) : ∃ y, s'.dealer sid i = some (w.1, y) ∧ Keeps w.2 y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := dealer_iff.1 h
  obtain ⟨y, hy, k⟩ := g _ _ h2
  have : w.2.members.isSome := by cases e : w.2.members <;> simp_all
  exact ⟨y, dealer_iff.2 ⟨h1, hy, k.party.trans h3, k.job.trans h4, by rw [(k.dealt this).1]; exact h5⟩, k⟩

variable (enc : Text p π → Bytes) (S : Party p × Bytes → Prop)
/-- A verification passes only for a corrupt signer or a text in `S`. -/
def Ans : (x : Service p.N π ⊕ In p π) → Two Service.Reply In.Out x → Prop
  | .inl (.verify i m _), r => r → i ∈ p.C ∨ S (i, m)
  | _, _ => True
/-- The calls of process `x` outside dealing. It tags the claims in `Y`, and tests tags on the claims in `Z`. -/
def Ok (sid : Batch p π) (x : Proc p π) (Y : Claim p π → Prop) (Z : Party p → Claim p π → Prop) : Service p.N π ⊕ In p π → Prop
  | .inl (.sign _ m) => ∃ t, m = enc t ∧ ∀ a h, t ≠ .head a h
  | .inr (.tag k a i l y) => a = sid ∧ (l = x.party ∧ x.keys i = some k ∧ Y y ∨ i = x.party ∧ k = x.out l ∧ Z l y)
  | .inr (.stream _ a i _) => a = sid ∧ (i ∈ p.C ∨ ∃ h, S (i, enc (.head sid h)))
  | _ => True
variable {enc S} {sid : Batch p π} {x : Proc p π} {Y : Claim p π → Prop} {Z : Party p → Claim p π → Prop}
  {ok : Service p.N π ⊕ In p π → Prop}
theorem path_ask {y : In p π} (h : ok (.inr y)) : Path ok (Ans S) (fun _ => True) (ask y) := ⟨h, fun _ _ => trivial⟩
theorem path_use {y : Service p.N π} (h : ok (.inl y)) : Path ok (Ans S) (fun _ => True) (use y) := ⟨h, fun _ _ => trivial⟩
theorem path_signedBy (h : ∀ i m s, ok (.inl (.verify i m s))) (i : Party p) (t : Text p π) (s) :
    Path ok (Ans S) (fun r => r → i ∈ p.C ∨ S (i, enc t)) (signedBy enc i t s) := by
  cases s with
  | none => exact False.elim
  | some s => exact ⟨h .., fun _ a => a⟩
theorem path_tagsOn {y : Claim p π} (h : Y y) : Path (Ok enc S sid x Y Z) (Ans S) (fun _ => True) (tagsOn x sid y) :=
  Path.each' fun l => by
    cases e : x.keys l with
    | none => trivial
    | some k => exact (path_ask ⟨rfl, .inl ⟨rfl, e, h⟩⟩).map fun _ _ => trivial
theorem path_valid {y : Party p → Claim p π} {τ : Proofs p π} (h : ∀ i a, τ i = some (.inl a) → Z i (y i)) :
    Path (Ok enc S sid x Y Z) (Ans S) (fun _ => True) (valid enc x sid y τ) :=
  (Path.each' fun i => by
    split
    · next a e => exact (path_ask ⟨rfl, .inr ⟨rfl, rfl, h i a e⟩⟩).map fun _ _ => trivial
    · exact (path_signedBy (fun _ _ _ => trivial) ..).imp fun _ _ => trivial
    · trivial).map fun _ _ => trivial
theorem path_part (V G v a) : Path (Ok enc S sid x Y Z) (Ans S) (fun _ => True) (part x sid V G v a) :=
  Path.foldlM _ (fun _ _ _ => by
    refine (path_ask ?_).bind fun _ _ => (path_ask ?_).bind fun _ _ => (path_ask ?_).bind fun _ _ => ?_ <;> trivial) _
theorem path_masked (h : ∀ b K ct a i l κ, ok (.inr (.mask b K ct a i l κ))) (b c a i l κ k) :
    Path ok (Ans S) (fun _ => True) (masked b c a i l κ k) := (path_ask (h ..)).map fun _ _ => trivial
theorem path_unmask (i w a) : Path (Ok enc S sid x Y Z) (Ans S) (fun _ => True) (unmask x sid i w a) := by
  unfold unmask
  dsimp only
  split
  all_goals split
  all_goals first
    | exact (path_ask trivial).bind fun _ _ => (path_ask trivial).bind fun _ _ => trivial
    | exact (path_use trivial).bind fun _ _ => (path_ask trivial).bind fun _ _ => (path_ask trivial).bind fun _ _ => trivial
theorem path_test (h1 : ¬ x.halted) (h2 : ¬ x.script.isSome) (D h s a) :
    Path (Ok enc S sid x Y Z) (Ans S) (fun r => Steps x r.2) (test enc x sid D h s a) := by
  have ns : ¬ x.Settled := fun e => e.elim h1 h2
  unfold test
  refine (Path.each (P := fun i r => r → ∀ k, h i = some k → i ∈ p.C ∨ S (i, enc (.head sid k))) fun i => ?_).bind fun ok hok => ?_
  · cases e : h i with
    | none => intro _ _ e; cases e
    | some k => exact (path_signedBy (fun _ _ _ => trivial) ..).imp fun _ hs r k' e' => by cases e'; exact hs r
  dsimp only
  split
  · exact .refl x
  rename_i hc
  have hc : ∀ i, ok i := fun i => not_not.1 fun e => hc ⟨i, e⟩
  refine (Path.each' fun i => ?_).bind fun _ _ => ?_
  · cases h i with
    | none => trivial
    | some k => exact (path_ask trivial).bind fun _ _ => trivial
  split
  · exact ⟨⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ h => h, fun h => (ns h).elim⟩, rfl, rfl, fun _ _ _ => .inl rfl⟩
  refine (Path.each' fun i => ?_).bind fun keys _ => ?_
  · cases (h i).bind (·.wires x.party) with
    | none => trivial
    | some w => exact path_unmask ..
  split
  · refine (Path.each' fun i => ?_).bind fun _ _ => ?_
    · split
      · exact path_use ⟨_, rfl, fun _ _ e => by cases e⟩
      · trivial
    · exact ⟨⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ h => h, fun h => (ns h).elim⟩, rfl, rfl, fun h => h⟩
  refine (Path.each' fun i => ?_).bind fun _ _ => ?_
  · split
    · next k w _ e =>
      obtain ⟨k', e', -⟩ := Option.bind_eq_some_iff.1 e
      exact (path_ask ⟨rfl, (hok i (hc i) k' e').imp id fun h => ⟨_, h⟩⟩).map fun _ _ => trivial
    · trivial
  · rw [Path.pure_iff]; split
    · exact ⟨⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ h => h, fun h => (ns h).elim⟩, rfl, rfl, fun _ _ _ => .inr rfl⟩
    · exact ⟨⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ h => h, fun h => (ns h).elim⟩, rfl, rfl, fun _ _ _ => .inl rfl⟩
/-- The claims on which a move tests tags. -/
def Tested (x : Proc p π) : Move p π → Party p → Claim p π → Prop
  | .pass _ τ, l, y => (∃ a, τ l = some (.inl a)) ∧ ∃ V ∈ x.script, y = .vouch V
  | .take _ P τ, l, y => (∃ a, τ l = some (.inl a)) ∧ ∃ V ∈ x.script, y = .shares V (P.map (·.at l))
  | .disclose _ τ, l, y => (∃ a, τ l = some (.inl a)) ∧ y = .vote
  | _, _, _ => False
/-- After a step the process at place `n` has moved on and has said the claims in `Y`. -/
def After (s : State p π) (n : ℕ) (x : Proc p π) (Y : Claim p π → Prop) (s' : State p π) : Prop :=
  ∃ y, s'.procs = s.procs.set n y ∧ Steps x y ∧ ∀ c, Y c → c ∈ y.said
theorem After.same {s : State p π} {n : ℕ} (hx : s.procs[n]? = some x) : After s n x (fun _ => False) s :=
  ⟨x, by
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    simp, .refl x, fun _ => False.elim⟩
theorem steps_of {y : Proc p π} (h1 : y.party = x.party) (h2 : y.job = x.job) (h3 : y.members = x.members) (h4 : y.out = x.out)
    (h5 : y.own = x.own) (h6 : y.keys = x.keys) (h7 : ∀ c ∈ x.said, c ∈ y.said) (h8 : x.Settled → y.Settled) : Steps x y :=
  ⟨⟨h1, h2, fun _ => ⟨h3, h4, h5⟩, h7, fun h => ⟨h8 h, h6⟩⟩, h3, h4, fun h l e => h8 (h l (h6 ▸ e))⟩
variable {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem path_step {n : ℕ} {s : State p π} (hx : s.procs[n]? = some x) (spares) (mv : Move p π) :
    ∃ Y, Path (Ok enc S sid x Y (Tested x mv)) (Ans S) (fun r => After s n x Y r.2) (step enc Γ H E n x sid spares mv s) := by
  have same := After.same hx
  have next (e : Event p) (V : Script p π) : Steps x { x with script := some (V.push e) } :=
    steps_of rfl rfl rfl rfl rfl rfl (fun _ h => h) fun _ => .inr rfl
  unfold step
  generalize place Γ H E s x = pl
  obtain ⟨c, locked⟩ := pl
  dsimp only
  split
  · refine ⟨fun _ => False, ?_⟩
    cases x.own.bind (·.wires _) with
    | none => exact same
    | some w =>
      refine (path_signedBy (fun _ _ _ => trivial) ..).bind fun _ _ => ?_
      split
      · exact same
      · exact (Path.closed _).bind fun _ _ => (path_masked (fun _ _ _ _ _ _ _ => trivial) ..).bind fun _ _ =>
          ⟨_, rfl, steps_of rfl rfl rfl rfl rfl rfl (fun _ h => h) id, fun _ => False.elim⟩
  · refine ⟨fun _ => False, ?_⟩
    split
    · exact (path_use ⟨_, rfl, fun _ _ e => by cases e⟩).map fun _ _ => same
    · exact same
  · split
    · exact ⟨_, same⟩
    · exact ⟨Eq .vote, (path_tagsOn rfl).map fun _ _ => ⟨_, rfl,
        steps_of rfl rfl rfl rfl rfl rfl (fun _ h => List.mem_cons_of_mem _ h) fun _ => .inl rfl, fun _ e => e ▸ List.mem_cons_self⟩⟩
  · refine ⟨fun _ => False, (path_valid fun i a e => ⟨⟨a, e⟩, rfl⟩).map fun _ _ => ?_⟩
    split <;> exact same
  · refine ⟨fun _ => False, ?_⟩
    split
    · exact same
    · next h => exact (path_test (fun e => h (.inl e)) (fun e => h (.inr e)) ..).map fun r hr => ⟨_, rfl, hr, fun _ => False.elim⟩
  split
  swap
  · exact ⟨_, same⟩
  rename_i V hh hV
  split
  · refine ⟨fun _ => False, ?_⟩
    split
    · refine (Path.mapM _ fun i _ => ?_).map fun _ _ => same
      split
      · split
        · exact path_part ..
        · trivial
      · trivial
    · exact same
  · refine ⟨fun _ => False, ?_⟩
    rw [Path.pure_iff]; split
    · exact ⟨_, rfl, next .., fun _ => False.elim⟩
    · exact same
  · exact ⟨fun _ => False, (path_ask trivial).map fun _ _ => ⟨_, rfl, next .., fun _ => False.elim⟩⟩
  · exact ⟨Eq (.vouch V), (path_tagsOn rfl).map fun _ _ => ⟨_, rfl,
      steps_of rfl rfl rfl rfl rfl rfl (fun _ h => List.mem_cons_of_mem _ h) id, fun _ e => e ▸ List.mem_cons_self⟩⟩
  · refine ⟨fun _ => False, (path_valid fun i a e => ⟨⟨a, e⟩, V, hV, rfl⟩).map fun _ _ => ?_⟩
    dsimp only; split
    · exact ⟨_, rfl, next .., fun _ => False.elim⟩
    · exact same
  · exact ⟨fun _ => False, ⟨_, rfl, next .., fun _ => False.elim⟩⟩
  · rename_i v note _ _ _ _ _ _
    refine ⟨Eq (.shares V v), ?_⟩
    rw [if_pos rfl]
    refine (path_tagsOn rfl).bind fun _ _ => ?_
    refine ⟨{ x with said := .shares V v :: x.said }, ?_,
      steps_of rfl rfl rfl rfl rfl rfl (fun _ h => List.mem_cons_of_mem _ h) id, fun _ e => e ▸ List.mem_cons_self⟩
    dsimp only; split <;> rfl
  · rename_i v _ _ _ _ _ _
    refine ⟨fun _ => False, ?_⟩
    rw [if_neg (by simp)]
    refine ⟨{ x with script := some (V.push .told), said := .shares V v :: x.said }, ?_,
      steps_of rfl rfl rfl rfl rfl rfl (fun _ h => List.mem_cons_of_mem _ h) fun _ => .inr rfl, fun _ => False.elim⟩
    dsimp only; split <;> rfl
  · refine ⟨fun _ => False, (path_valid fun i a e => ⟨⟨a, e⟩, V, hV, rfl⟩).bind fun _ _ => ?_⟩
    rw [Path.pure_iff]; dsimp only; split
    · split
      · exact ⟨_, rfl, next .., fun _ => False.elim⟩
      · exact ⟨_, rfl, next .., fun _ => False.elim⟩
    · exact same
  · exact ⟨_, same⟩
end Gyre.Links.Shape
