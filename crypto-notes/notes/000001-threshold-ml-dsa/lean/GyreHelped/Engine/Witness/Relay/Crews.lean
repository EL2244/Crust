import GyreHelped.Engine.Witness.Relay.Drive
/-! # The steps of a helper's process

What each step does to a helper's process of key generation (`keySteps`) and of a signing batch (`signSteps`), on any table and any
answers of the private oracles, read from the game's `procStep`. -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Polynomial
open Finset hiding image

variable {p : Setup} {L : Layer.LockField}
variable {O : Fix p L} {E : Rho → Mat} {sl : Key.Slots L} {w : Own p L} {ω : Table p L}

/-! ## Key generation -/

variable (sl) in
/-- What helper `j`'s process of key generation sends at a dealing: the forms of its values first, and later its points of random
sharings and covers. -/
def keyDealOut (ω : Table p L) (x : Proc p 1) (j : Fin p.M) (nm : Role p → ℕ → Fq) (c : Deal.Count) : List (List Fq) :=
  if x.dealNamed.length = 0 then (List.finRange p.M).map (formsSent sl ω { x with dealNamed := x.dealNamed ++ [nm] })
  else (List.finRange p.M).map (Deal.sent (Key.geo p.M p.h) c
    (Proc.streams ω { x with dealNamed := x.dealNamed ++ [nm] } (.inr ()) x.dealNamed.length) j)
variable (E sl) in
/-- What it sends at an echo: at its last echo in setting B, its messages to the holders. -/
def keyEchoOut (ω : Table p L) (x : Proc p 1) : List (List Fq) :=
  match x.keyAt E sl ω x.view with
  | .echo (.pass o) => if p.settingA then [] else x.toHolders sl ω o
  | _ => []
/-- What the steps of key generation in run `r` keep: all but the processes of key generation, the log and the runs that count, to
which they add `r` alone. -/
def KeyKeeps (r : Run p) (s s' : State p L) : Prop :=
  s' = { s with keys := s'.keys, said := s'.said, born := s'.born } ∧ (s'.born = s.born ∨ (r ∉ s.born ∧ s'.born = s.born ++ [r]))

variable (E sl) in
/-- The helpers' processes of key generation in the state. -/
def keySeats (r : Run p) (ns : Fin p.M → ℕ) (hold : Fin p.N → Fin p.M → List Fq) :
    Seats (keyCrew (L := L) r ns hold) (KeyOut p L sl) where
  get s := s.keys
  mk' := .inr
  idx := ns
  node ω x := x.keyAt E sl ω x.view
  dealOut := keyDealOut sl
  echoOut := keyEchoOut E sl
  echo := .keyEcho r
  sealOf := .sealed r
  Keeps := KeyKeeps r
  B s := r ∈ s.born
  Last ω j x s := p.settingA = false → (∃ o, x.keyAt E sl ω x.view = .echo (.pass o)) → ∀ i, (j, .toHolder r x.view i) ∈ s.said

section Key
variable {s : State p L} {n : ℕ} {x : Proc p 1} {j : Fin p.M} (hx : s.keys[n]? = some x) (hp : x.party = .inl j)
  (hh : x.halted = false)
include hx hp hh
theorem key_say' {k} (hc : x.keyAt E sl ω x.view = .echo k) : ∃ l, stepOn E sl ω .echo (.inr n) s = pure (keyEchoOut E sl ω x,
      { s with keys := s.keys.set n x, said := (j, .keyEcho x.run x.view) :: l }) ∧
      (∀ e ∈ s.said, e ∈ l) ∧ (p.settingA = false → (∃ o, k = .pass o) → ∀ i, (j, .toHolder x.run x.view i) ∈ l) := by
  by_cases h : p.settingA = false ∧ ∃ o, k = .pass o
  · obtain ⟨hA, o, rfl⟩ := h
    refine ⟨_, by simp only [stepOn, Step.move, procStep, hx, hp, hc, stepPlan, hh, hA, keyEchoOut]; rfl, ?_, ?_⟩
    · intro e he; simp [he]
    · intro _ _ i; simp
  · refine ⟨s.said, ?_, fun _ h => h, fun a b => (h ⟨a, b⟩).elim⟩
    by_cases hA : p.settingA = true
    · cases k <;> (simp only [stepOn, Step.move, procStep, hx, hp, hc, stepPlan, hh, hA, keyEchoOut]; rfl)
    · cases k with
      | pass o => exact (h ⟨by simpa using hA, o, rfl⟩).elim
      | _ => simp only [stepOn, Step.move, procStep, hx, hp, hc, stepPlan, hh, keyEchoOut]; rfl
theorem key_send' {v k} (hc : x.keyAt E sl ω x.view = .sealed v k) : ∃ b, stepOn E sl ω .send (.inr n) s = pure ([v.map (·.1)],
      { s with keys := s.keys.set n x, said := (j, .sealed x.run x.view (v.map (·.1))) :: s.said, born := b }) ∧
      ((x.run ∈ s.born ∧ b = s.born) ∨ (x.run ∉ s.born ∧ b = s.born ++ [x.run])) := by
  by_cases hb : x.run ∈ s.born
  · exact ⟨_, by simp only [stepOn, Step.move, procStep, hx, hp, hc, stepPlan, hh, hb]; rfl, .inl ⟨hb, rfl⟩⟩
  · exact ⟨_, by simp only [stepOn, Step.move, procStep, hx, hp, hc, stepPlan, hh, hb]; rfl, .inr ⟨hb, rfl⟩⟩
end Key

theorem keySteps (r : Run p) {ns : Fin p.M → ℕ} (hi : ∀ i j, i ∉ p.Ch → j ∉ p.Ch → ns i = ns j → i = j)
    (hold : Fin p.N → Fin p.M → List Fq) : (keySeats E sl r ns hold).Steps E sl w := by
  have to_set (s : State p L) (n : ℕ) (x : Proc p 1) : (keySeats E sl r ns hold).To s n x { s with keys := s.keys.set n x } :=
    ⟨rfl, ⟨rfl, .inl rfl⟩, fun _ h => h⟩
  have gen (D : Desk p 1) (j : Fin p.M) : ∃ x, (keyCrew (L := L) r ns hold).proc w D j = x ∧ x.party = .inl j ∧ x.halted = false ∧
      x.view = D.V ∧ x.run = r ∧ x.counts = D.cs := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have next (D : Desk p 1) (j : Fin p.M) (e : Input 1) : (keyCrew (L := L) r ns hold).proc w (D.next e) j =
      { (keyCrew (L := L) r ns hold).proc w D j with view := D.V ++ [e] } := rfl
  refine ⟨fun _ => rfl, hi, fun _ => ⟨rfl, rfl⟩, fun s => ⟨rfl, .inl rfl⟩, fun s s' s'' h h' => ⟨by rw [h'.1, h.1], ?_⟩,
    fun s s' h hb => ?_, fun ω j x s s' h hl hA ho i => h _ (hl hA ho i), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases h.2 with a | ⟨a, a'⟩ <;> rcases h'.2 with b | ⟨b, b'⟩
    · exact .inl (b.trans a)
    · exact .inr ⟨a ▸ b, a ▸ b'⟩
    · exact .inr ⟨a, b.trans a'⟩
    · exact (b (by simp [a'])).elim
  · rcases h.2 with a | ⟨a, -⟩
    · show r ∈ s'.born
      rw [a]; exact hb
    · exact (a hb).elim
  all_goals
    intro O ω s n D j
    obtain ⟨x, e, hp, hh, hv, hr, hc⟩ := gen D j
    try simp only [next]
    rw [e]
    try rw [← hv]
    dsimp only [keySeats]
  · intro nm r c k hx hn
    simp only [stepOn, Step.move, procStep, hx, hp, hn, stepPlan, hh, ← hc, keyDealOut]
    exact ⟨rfl, to_set _ _ _⟩
  · intro nm got k hx hn
    simp only [stepOn, Step.move, procStep, hx, hp, hn, stepPlan, hh]
    exact to_set _ _ _
  · intro v k hx hn
    simp only [stepOn, Step.move, procStep, hx, hp, hn, stepPlan, hh]
    exact ⟨rfl, to_set _ _ _⟩
  · intro v k o hx hn ho
    simp only [stepOn, Step.move, procStep, hx, hp, hn, stepPlan, hh, List.length_map, ho, lanesOf_ofFn]
    exact to_set _ _ _
  · intro k hx hn
    obtain ⟨l, h1, h2, h3⟩ := key_say' hx hp hh hn
    rw [h1, hr]
    exact ⟨rfl, ⟨rfl, ⟨rfl, .inl rfl⟩, fun e he => List.mem_cons_of_mem _ (h2 e he)⟩, List.mem_cons_self,
      fun hA ⟨o, ho⟩ i => List.mem_cons_of_mem _ (hr ▸ h3 hA ⟨o, Plan.echo.inj (hn.symm.trans ho)⟩ i)⟩
  · intro k hx hn hs
    simp only [stepOn, Step.move, procStep, hx, hp, hn, stepPlan, hh, hr, if_pos hs]
    exact to_set _ _ _
  · intro v k hx hn
    simp only [stepOn, Step.move, procStep, hx, hp, hn, stepPlan, hh]
    exact ⟨rfl, to_set _ _ _⟩
  · intro v k Ls hx hn hL
    simp only [stepOn, Step.move, procStep, hx, hp, hn, stepPlan, hh, hL]
    exact to_set _ _ _
  · intro t k hx hn
    simp only [stepOn, Step.move, procStep, hx, hp, hn, stepPlan, hh, hr]
    refine goes_map.2 (goes_map.2 ((goes_ask _).2 ?_))
    rw [hr]
    exact to_set s n _
  · intro v k hx hn
    obtain ⟨b, h1, h2⟩ := key_send' hx hp hh hn
    rw [h1, hr] at *
    refine ⟨rfl, ⟨rfl, ⟨rfl, h2.imp_left And.right⟩, fun e he => List.mem_cons_of_mem _ he⟩, List.mem_cons_self, ?_⟩
    rcases h2 with ⟨a, rfl⟩ | ⟨-, rfl⟩
    · exact a
    · exact List.mem_append_right _ List.mem_cons_self
  · intro v k Ls hx hn hL hs
    simp only [stepOn, Step.move, procStep, hx, hp, hn, stepPlan, hh, zip_fst_snd, hr, if_pos (And.intro hL hs)]
    exact to_set _ _ _

/-! ## A signing batch -/

variable (E) in
/-- The helpers' processes of a signing batch in the state. -/
def signSeats (rid : Rid p) (pk : Rho × Vec 6 Fq) :
    Seats (signCrew (L := L) rid pk) (Fin rid.task.val → Circuit.Out p.κ Fq) where
  get s := s.batches
  mk' := .inl
  idx j := (rid.nonces j).val
  node ω x := if h : x.task = rid.task then h ▸ x.signAt E ω x.view else .stop
  dealOut ω x j nm c := (List.finRange p.M).map (Deal.sent p.toGeometry c
    (Proc.streams ω { x with dealNamed := x.dealNamed ++ [nm] } (ridDealing rid) x.dealNamed.length) j)
  echoOut _ _ := []
  echo := .echo rid
  sealOf _ _ := .echo rid []
  Keeps s s' := s' = { s with batches := s'.batches, said := s'.said }
  B _ := True
  Last _ _ _ _ := True

theorem signSeats_node (rid : Rid p) (pk : Rho × Vec 6 Fq) (D : Desk p p.κ) (j : Fin p.M) :
    (signSeats E rid pk).node ω ((signCrew rid pk).proc w D j) = ((signCrew rid pk).proc w D j).signAt E ω D.V := dif_pos rfl

theorem signSteps {rid : Rid p} (hi : ∀ i j, i ∉ p.Ch → j ∉ p.Ch → rid.nonces i = rid.nonces j → i = j) (pk : Rho × Vec 6 Fq) :
    (signSeats E rid pk).Steps E sl w := by
  have to_set (s : State p L) (n : ℕ) (x : Proc p p.κ) (l : Log p) (h : ∀ e ∈ s.said, e ∈ l) :
      (signSeats E rid pk).To s n x { s with batches := s.batches.set n x, said := l } := ⟨rfl, rfl, h⟩
  have hp (D : Desk p p.κ) (j : Fin p.M) : ((signCrew (L := L) rid pk).proc w D j).party = .inl j := rfl
  have hh (D : Desk p p.κ) (j : Fin p.M) : ((signCrew (L := L) rid pk).proc w D j).halted = false := rfl
  have hns (D : Desk p p.κ) (j : Fin p.M) : ((signCrew (L := L) rid pk).proc w D j).nonces = some rid.nonces := rfl
  have hv (D : Desk p p.κ) (j : Fin p.M) : ((signCrew (L := L) rid pk).proc w D j).view = D.V := rfl
  have ns {ω : Table p L} {D : Desk p p.κ} {j : Fin p.M} {v k} (h : ((signCrew rid pk).proc w D j).signAt E ω D.V = .sealed v k) :
      False := Shape.batch_not_sealed _ _ _ _ _ _ _ h
  refine ⟨fun _ => rfl, fun i j a b h => hi i j a b (Fin.ext h), fun _ => ⟨rfl, rfl⟩, fun s => rfl,
    fun s s' s'' h h' => h'.trans (by rw [h]), fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro O ω s n D j
    rw [signSeats_node]
    dsimp only [signSeats]
  · intro nm r c k hx hn
    simp only [stepOn, Step.move, procStep, hx, hp, hns, hv, hn, stepPlan, hh]
    exact ⟨rfl, to_set _ _ _ _ fun _ h => h⟩
  · intro nm got k hx hn
    simp only [stepOn, Step.move, procStep, hx, hp, hns, hv, hn, stepPlan, hh]
    exact to_set _ _ _ _ fun _ h => h
  · intro v k hx hn
    simp only [stepOn, Step.move, procStep, hx, hp, hns, hv, hn, stepPlan, hh]
    exact ⟨rfl, to_set _ _ _ _ fun _ h => h⟩
  · intro v k o hx hn ho
    simp only [stepOn, Step.move, procStep, hx, hp, hns, hv, hn, stepPlan, hh, List.length_map, ho, lanesOf_ofFn]
    exact to_set _ _ _ _ fun _ h => h
  · intro k hx hn
    simp only [stepOn, Step.move, procStep, hx, hp, hns, hv, hn, stepPlan, hh]
    exact ⟨rfl, to_set _ _ _ _ fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self, trivial⟩
  · intro k hx hn hs
    have hs' : ∀ a, a ∉ p.Ch → (a, Said.echo ⟨((signCrew (L := L) rid pk).proc w D j).run,
      ((signCrew (L := L) rid pk).proc w D j).task, rid.nonces⟩ D.V) ∈ s.said := hs
    simp only [stepOn, Step.move, procStep, hx, hp, hns, hv, hn, stepPlan, hh, if_pos hs']
    exact to_set _ _ _ _ fun _ h => h
  · intro v k hx hn
    simp only [stepOn, Step.move, procStep, hx, hp, hns, hv, hn, stepPlan, hh]
    exact ⟨rfl, to_set _ _ _ _ fun _ h => h⟩
  · intro v k Ls hx hn hL
    simp only [stepOn, Step.move, procStep, hx, hp, hns, hv, hn, stepPlan, hh, hL]
    exact to_set _ _ _ _ fun _ h => h
  · intro t k hx hn
    simp only [stepOn, Step.move, procStep, hx, hp, hns, hv, hn, stepPlan, hh]
    exact goes_map.2 (goes_map.2 ((goes_ask _).2 (to_set s n _ _ fun _ h => h)))
  · exact fun _ _ _ hn => (ns hn).elim
  · exact fun _ _ _ _ hn => (ns hn).elim
end GyreHelped.Engine.Witness
