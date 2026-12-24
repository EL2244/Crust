import Gyre.Records.Quantum.Proof.FollowPass
/-! # The moves sums, coin, vouch, message and vote, in game 3 and under the simulator

The simulator plays each of these moves on its shadow, and then in the late game if the shadow has moved. The shadow stands at a
node of the same shape as the process of game 3, and the process of the late game stands at the same node. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {enc : Use × Digest → Bytes} {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- The moves of this file, and their moves in the late game. -/
def Twice : Move p π → Prop | .sums .. | .coin _ | .vouch _ | .message .. | .vote _ => True | _ => False
def lateMove : Move p π → Late.Move (kinds p π)
  | .sums n o => .sums n o | .coin n => .coin n | .vouch n => .vouch n | .message n a _ => .message n a | mv => .vote mv.proc
theorem drive_step [Inhabited π.kem.EK] (keys : Public p.N π) {mv : Move p π} (hm : Twice mv) {s : State p π} {x b}
    (hx : s.procs[mv.proc]? = some x) (hb : x.batch = some b) : drive enc mat Γ H E keys mv s = step enc mat Γ H E mv.proc x b mv s := by
  cases mv <;> first | exact hm.elim | simp only [drive, hx, hb, Option.elim]
theorem drive_idle [Inhabited π.kem.EK] (keys : Public p.N π) {mv : Move p π} (hm : Twice mv) {s : State p π}
    (h : ∀ x b, s.procs[mv.proc]? = some x → x.batch = some b → step enc mat Γ H E mv.proc x b mv s = pure ({}, s)) :
    drive enc mat Γ H E keys mv s = pure ({}, s) := by
  cases hx : s.procs[mv.proc]? with
  | none => cases mv <;> first | exact hm.elim | simp only [drive, hx]
  | some x =>
    cases hb : x.batch with
    | none => cases mv <;> first | exact hm.elim | simp only [drive, hx, hb, Option.elim]
    | some b => rw [drive_step keys hm hx hb, h x b hx hb]
theorem step_idle {mv : Move p π} (hm : Twice mv) (hv : ∀ n, mv ≠ .vote n) {n} {x : Proc p π} {b} {s : State p π}
    (h : ∀ V, x.halted = false → x.seen = some V → False) : step enc mat Γ H E n x b mv s = pure ({}, s) := by
  cases hh : x.halted <;> cases hs : x.seen <;> first | exact (h _ hh hs).elim | skip
  all_goals cases mv <;> first | exact hm.elim | exact (hv _ rfl).elim | simp only [step, hh, hs]
variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)}
section
variable [Inhabited π.kem.EK]
theorem mimic_twice {mv : Move p π} (hm : Twice mv) (m : Mem p π) : mimic z enc mat Γ H E mv m = (do
    let ((o, s), book) ← run z m (do drive enc mat Γ H E z.public (← sieve Γ H E m mv) m.state) 0
    let y : Sent p π × Mem p π := (o, { m with state := s, book })
    if y.2.state.procs ≠ m.state.procs then (fun _ => y) <$> ideal (lateMove mv) else pure y) := by
  cases hp : m.state.procs[mv.proc]? <;> cases mv <;>
    first | exact hm.elim | simp only [mimic, lateMove, Move.proc, LawfulMonad.bind_assoc, pure_bind]
variable {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}
/-- The frame of these moves, given the results of the typed code in game 3 and on the shadow. -/
theorem twice_frame {mv : Move p π} (hm : Twice mv) (hc : ¬ Clash u.2) (ht : ¬ Touch z u.1.book) {r r' : Sent p π × State p π} {A A'}
    (g : Gives T z (nth ω.2) True u.1 u.1.book (drive enc mat Γ H E z.public mv u.1.state) r A)
    (g' : Gives (cut T v.2) z 0 True v.1 v.1.book (drive enc mat Γ H E z.public mv v.1.state) r' A')
    (h : ∀ l₁, After T u.2 l₁ A → ¬ Clash l₁ → r.1 = r'.1 ∧
      (r'.2.procs = v.1.state.procs ∧ Rel T z ω ({ u.1 with state := r.2 }, l₁) ({ v.1 with state := r'.2 }, v.2) ∨
      r'.2.procs ≠ v.1.state.procs ∧ ∃ o t, LQuiet T z mat (Late.drive (format mat z.public) Γ H E plainHook ω (lateMove mv) v.2 ()) (o, t, ()) ∧
        ∀ ll, Rel T z ω ({ u.1 with state := r.2 }, l₁) ({ v.1 with state := r'.2 }, { t with log := ll }))) :
    Coupled (Alike T z ω) 1 0 (fixed T (host 3 z ω enc mat Γ H E (.inr mv) u)) (fixed T (simHost z ω enc mat Γ H E (.inr mv) v)) := by
  refine mirrors_of T z ω enc mat Γ H E mv hc ht ?_
  obtain ⟨l₁, e₁, af⟩ := g u.2
  obtain ⟨l₂, e₂, -⟩ := g' []
  rw [moveAt_plain mv (by cases mv <;> first | trivial | exact hm.elim), e₁, mimic_twice hm,
    shadowed_plain mv (by cases mv <;> first | trivial | exact hm.elim) v.1 0 v.2 [], e₂]
  simp only [map_pure, pure_bind]
  exact after_cp mat Γ H E _ _ _ l₁ (h l₁ af)
/-- Neither side moves. -/
theorem twice_still {mv : Move p π} (hm : Twice mv) (hc : ¬ Clash u.2) (ht : ¬ Touch z u.1.book) (R : Rel T z ω u v) {A A'}
    (g : Gives T z (nth ω.2) True u.1 u.1.book (drive enc mat Γ H E z.public mv u.1.state) ({}, u.1.state) A)
    (g' : Gives (cut T v.2) z 0 True v.1 v.1.book (drive enc mat Γ H E z.public mv v.1.state) ({}, v.1.state) A') :
    Coupled (Alike T z ω) 1 0 (fixed T (host 3 z ω enc mat Γ H E (.inr mv) u)) (fixed T (simHost z ω enc mat Γ H E (.inr mv) v)) :=
  twice_frame hm hc ht g g' fun _ af _ => ⟨rfl, .inl ⟨rfl, R.mono_log af.1.subset⟩⟩
theorem twice_idle {mv : Move p π} (hm : Twice mv) (hv : ∀ n, mv ≠ .vote n) (hc : ¬ Clash u.2) (ht : ¬ Touch z u.1.book) (R : Rel T z ω u v)
    (idle : ∀ m : Mem p π, m = u.1 ∨ m = v.1 → ∀ x b V, m.state.procs[mv.proc]? = some x → x.batch = some b →
      x.halted = false → x.seen = some V → False) :
    Coupled (Alike T z ω) 1 0 (fixed T (host 3 z ω enc mat Γ H E (.inr mv) u)) (fixed T (simHost z ω enc mat Γ H E (.inr mv) v)) := by
  refine twice_still (A := ∅) (A' := ∅) hm hc ht R ?_ ?_
  · rw [drive_idle _ hm fun x b h₂ h₃ => step_idle hm hv fun V => idle _ (.inl rfl) x b V h₂ h₃]; exact .pure _
  · rw [drive_idle _ hm fun x b h₂ h₃ => step_idle hm hv fun V => idle _ (.inr rfl) x b V h₂ h₃]; exact .pure _
end
variable {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}

/-! ## One more event in the view -/
def nexted (T : Table p π) (x : Proc p π) (V : Seen p) (e : Event p) : Proc p π :=
  { x with seen := some ⟨V.D, V.rest ++ [e], T.hash (.next V.V e)⟩ }
def lnexted (T : Table p π) (y : Late.Proc (kinds p π)) (V : Late.Seen (kinds p π)) (e : Event p) : Late.Proc (kinds p π) :=
  { y with seen := some { V with rest := V.rest ++ [e], V := T.hash (.next V.V e) } }
/-- The process of the late game, with its view and place. -/
theorem Rel.twin (R : Rel T z ω u v) {n : ℕ} {x b V} (hx : u.1.state.procs[n]? = some x) (hb : x.batch = some b) (hh : x.halted = false)
    (hs : x.seen = some V) : ∃ y VL, v.2.procs[n]? = some y ∧ Twins u.2 v.2 x y ∧ y.batch = some (b.sid, b.M) ∧
      y.halted = false ∧ y.seen = some VL ∧ VL.V = V.V ∧ Late.place Γ H E v.2 y = place Γ H E x := by
  obtain ⟨y, hy, tw⟩ := R.procs n x hx
  have hsee := tw.seen
  rw [hs] at hsee
  obtain ⟨VL, hys, eV⟩ := Option.map_eq_some_iff.1 hsee
  exact ⟨y, VL, hy, tw, by rw [tw.batch, hb]; rfl, tw.halted.trans hh, hys, (Prod.mk.inj (Prod.mk.inj eV).2).2,
    place_twin Γ H E tw fun _ => by rw [hb]; rfl⟩
theorem Rel.nexted (R : Rel T z ω u v) {n : ℕ} {x a bb cc y V VL l₁} (hx : u.1.state.procs[n]? = some x)
    (hx' : v.1.state.procs[n]? = some { x with s1 := a, mine := bb, points := cc }) (hy : v.2.procs[n]? = some y)
    (tw : Twins u.2 v.2 x y) (hs : x.seen = some V) (hys : y.seen = some VL) (ap : Option Digest) (e : Event p)
    (sub : u.2 ⊆ l₁) (hback : ∀ msg, e = .message msg → Backed u.1.state.approved x msg) :
    v.1.state.procs.set n (nexted T { x with s1 := a, mine := bb, points := cc, approved := ap } V e) ≠ v.1.state.procs ∧
    ∀ ll, Rel T z ω ({ u.1 with state := { u.1.state with procs := u.1.state.procs.set n (nexted T { x with approved := ap } V e) } }, l₁)
      ({ v.1 with state := { v.1.state with
          procs := v.1.state.procs.set n (nexted T { x with s1 := a, mine := bb, points := cc, approved := ap } V e) } },
        { v.2 with procs := v.2.procs.set n (lnexted T y VL e), log := ll }) := by
  refine ⟨set_ne hx' fun h => ?_, fun ll => ?_⟩
  · have := congrArg (fun w : Proc p π => w.seen.map (·.rest.length)) h
    simp [Lifted.nexted, hs] at this
  have hsee := tw.seen
  rw [hs, hys] at hsee
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsee
  obtain ⟨e₁, e₂, e₃⟩ := hsee
  refine R.advance (x₁ := Lifted.nexted T { x with approved := ap } V e) (x' := { x with s1 := a, mine := bb, points := cc }) hx hx' hy sub rfl rfl rfl rfl
    (told_append hs rfl (List.subset_append_left ..)) { tw.mono sub with seen := ?_, views := ?_ }
    (fun b' hb' W hW => by cases hW; exact R.pads n x y hx hy b' hb' V hs) fun W hW msg hm => ?_
  · simp only [lnexted, Lifted.nexted, Option.map_some, e₁, e₂, e₃]
  · intro w hw
    have := tw.views w hw
    rw [hys] at this
    exact this.trans (List.prefix_append _ _)
  · cases hW
    rcases List.mem_append.1 hm with h | h
    · exact R.backed x (List.mem_of_getElem? hx) V hs msg h
    · exact hback msg (List.mem_singleton.1 h).symm

/-! ## Shapes of nodes -/
section Shapes
variable {c c' : Plan Fq} (h : c.map (fun _ => PUnit.unit) = c'.map fun _ => PUnit.unit)
include h
theorem sum_iff (k : ℕ) : (∃ w f, c = .sum w f ∧ k = w.length) ↔ ∃ w f, c' = .sum w f ∧ k = w.length := by
  cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq, false_and, exists_false, Plan.sum.injEq] at h ⊢
  have := congrArg List.length h.1
  simp only [List.length_map] at this
  exact ⟨fun ⟨_, _, ⟨a, _⟩, b⟩ => ⟨_, _, ⟨rfl, rfl⟩, by rw [b, ← a, this]⟩, fun ⟨_, _, ⟨a, _⟩, b⟩ => ⟨_, _, ⟨rfl, rfl⟩, by rw [b, ← a, this]⟩⟩
theorem coin_iff : (∃ f, c = .coin f) ↔ ∃ f, c' = .coin f := by
  cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq, exists_false, Plan.coin.injEq, exists_eq'] at h ⊢
theorem ask_iff : (∃ f, c = .ask f) ↔ ∃ f, c' = .ask f := by
  cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq, exists_false, Plan.ask.injEq, exists_eq'] at h ⊢
end Shapes

theorem Gives.eqn {α : Type} {ν inlaid m bk} {c c' : Code p π α} {a A} (e : c = c') (h : Gives T z ν inlaid m bk c' a A) :
    Gives T z ν inlaid m bk c a A := e ▸ h
section Values
variable {ν : ℕ → Digest} {inlaid : Prop} {m : Mem p π} {bk : Book p.N π} {n : ℕ} {x : Proc p π} {b : Batch p π}
  {V : Seen p} {s : State p π} (hh : x.halted = false) (hs : x.seen = some V)
include hh hs
theorem gives_sums {o w f} (hk : (place Γ H E x).1 = .sum w f) (hl : List.length o = w.length) :
    Gives T z ν inlaid m bk (step enc mat Γ H E n x b (.sums n o) s) ({}, { s with procs := s.procs.set n (nexted T x V (.sums o)) }) ∅ := by
  simp only [step, hh, hs, hk, hl, if_true]
  exact (((Gives.hash _).map _).map _).mono (by simp only [nexted, hh]) (by simp)
theorem gives_sums_no {o} (hk : ¬ ∃ w f, (place Γ H E x).1 = .sum w f ∧ List.length o = w.length) :
    Gives T z ν inlaid m bk (step enc mat Γ H E n x b (.sums n o) s) ({}, s) ∅ := by
  cases e : (place Γ H E x).1 <;> simp only [step, hh, hs, e] <;> try exact .pure _
  rw [if_neg fun h => hk ⟨_, _, e, h⟩]; exact .pure _
theorem gives_coin {f} (hk : (place Γ H E x).1 = .coin f) :
    Gives T z ν inlaid m bk (step enc mat Γ H E n x b (.coin n) s)
      ({}, { s with procs := s.procs.set n (nexted T x V (.coin (T (.inl (.challenge V.V))))) }) ∅ := by
  simp only [step, hh, hs, hk]
  exact .next (.ask _) ((((Gives.hash _).map _).map _).mono (by simp only [nexted, hh]; rfl) (by simp))
theorem gives_coin_no (hk : ¬ ∃ f, (place Γ H E x).1 = .coin f) :
    Gives T z ν inlaid m bk (step enc mat Γ H E n x b (.coin n) s) ({}, s) ∅ := by
  cases e : (place Γ H E x).1 <;> first | exact (hk ⟨_, e⟩).elim | (simp only [step, hh, hs, e]; exact .pure _)
theorem gives_vouch {f} (hk : (place Γ H E x).1 = .echo f) :
    Gives T z ν inlaid m bk (step enc mat Γ H E n x b (.vouch n) s)
      ({ tags := tagsV T z ν inlaid m x b.sid (T.hash (vouchNode Γ H E x b V)) },
        { s with procs := s.procs.set n { x with said := T.hash (vouchNode Γ H E x b V) :: x.said } }) {vouchNode Γ H E x b V} := by
  simp only [step, hh, hs, hk]
  exact .next (gives_vouching _ _ _) (((gives_tagsOn _ _ _).map _).mono rfl (by simp [vouchNode]))
theorem gives_vouch_no (hk : ¬ ∃ f, (place Γ H E x).1 = .echo f) :
    Gives T z ν inlaid m bk (step enc mat Γ H E n x b (.vouch n) s) ({}, s) ∅ := by
  cases e : (place Γ H E x).1 <;> first | exact (hk ⟨_, e⟩).elim |
    (simp only [step, hh, hs, e]; exact .next (gives_vouching _ _ _) (.done rfl (by simp)))
theorem gives_message {t σ f} (hk : (place Γ H E x).1 = .ask f) (ok : allowedV T z enc bk x.duty.who x.approved (x.duty.committee, x.duty.key.2.2) t σ) :
    Gives T z ν inlaid m bk (step enc mat Γ H E n x b (.message n t σ) s)
      ({}, { s with procs := s.procs.set n (nexted T { x with approved := σ.bind fun _ => x.approved } V (.message t)) })
      {σ.elim (.message t) fun _ => .approval (x.duty.committee, x.duty.key.2.2) t} := by
  simp only [step, hh, hs, hk]
  refine .next (gives_allowed enc _ _ _ _ _) ?_
  rw [if_pos ok]
  exact (((Gives.hash _).map _).map _).mono (by simp only [nexted]) (by simp)
theorem gives_message_no {t σ} (hk : ¬ ((∃ f, (place Γ H E x).1 = .ask f) ∧ allowedV T z enc bk x.duty.who x.approved (x.duty.committee, x.duty.key.2.2) t σ)) :
    Gives T z ν inlaid m bk (step enc mat Γ H E n x b (.message n t σ) s) ({}, s) ∅ := by
  cases e : (place Γ H E x).1 <;> simp only [step, hh, hs, e] <;> refine .next (gives_allowed enc _ _ _ _ _) ?_ <;>
    try exact .done rfl (by simp)
  rw [if_neg fun h => hk ⟨⟨_, e⟩, h⟩]; exact .done rfl (by simp)
omit hh hs in
theorem gives_vote (hk : (place Γ H E x).2 = false) : Gives T z ν inlaid m bk (step enc mat Γ H E n x b (.vote n) s)
      ({ tags := tagsV T z ν inlaid m x b.sid (T.hash (.statement 7 b.sid 0 0)) },
        { s with procs := s.procs.set n { x with halted := true, said := T.hash (.statement 7 b.sid 0 0) :: x.said } })
      {.statement 7 b.sid 0 0} := by
  simp only [step, hk, Bool.false_eq_true, if_false]
  exact .next (.hash _) (((gives_tagsOn _ _ _).map _).mono rfl (by simp))
omit hh hs in
theorem gives_vote_no (hk : (place Γ H E x).2 = true) : Gives T z ν inlaid m bk (step enc mat Γ H E n x b (.vote n) s) ({}, s) ∅ := by
  simp only [step, hk, if_true]
  exact .next (.hash _) (.done rfl (by simp))
end Values

section LateValues
variable [Inhabited π.kem.EK] {s : Late.State (kinds p π)} {n : ℕ} {y : Late.Proc (kinds p π)} {sid M} {V : Late.Seen (kinds p π)} (hy : s.procs[n]? = some y)
  (hb : y.batch = some (sid, M)) (hh : y.halted = false) (hs : y.seen = some V)
include hy hb hh hs
theorem lq_sums {o w f} (hk : (Late.place Γ H E s y).1 = .sum w f) (hl : List.length o = w.length) :
    LQuiet T z mat (Late.drive (format mat z.public) Γ H E plainHook ω (.sums n o) s ())
      (([] : List Fq), { s with procs := s.procs.set n (lnexted T y V (.sums o)) }, ()) := by
  simp only [Late.drive, Late.Move.proc, hy, hb, Option.elim]
  simp only [Late.step, hh, hs, hk, hl, if_true]
  refine (((LQuiet.hash _).map _).map _).congr ?_
  obtain ⟨⟨⟩, _, _⟩ := y; simp only at hh; subst hh; rfl
theorem lq_coin {f} (hk : (Late.place Γ H E s y).1 = .coin f) :
    LQuiet T z mat (Late.drive (format mat z.public) Γ H E plainHook ω (.coin n) s ())
      (([] : List Fq), { s with procs := s.procs.set n (lnexted T y V (.coin (T (.inl (.challenge V.V))))) }, ()) := by
  simp only [Late.drive, Late.Move.proc, hy, hb, Option.elim]
  simp only [Late.step, hh, hs, hk]
  refine ((LQuiet.look _).bind (((LQuiet.hash _).map _).map _)).congr ?_
  obtain ⟨⟨⟩, _, _⟩ := y; simp only at hh; subst hh; rfl
theorem lq_message {t f} (hk : (Late.place Γ H E s y).1 = .ask f) :
    LQuiet T z mat (Late.drive (format mat z.public) Γ H E plainHook ω (.message n t) s ())
      (([] : List Fq), { s with procs := s.procs.set n (lnexted T y V (.message t)) }, ()) := by
  simp only [Late.drive, Late.Move.proc, hy, hb, Option.elim]
  simp only [Late.step, hh, hs, hk]
  refine (((LQuiet.hash _).map _).map _).congr ?_
  obtain ⟨⟨⟩, _, _⟩ := y; simp only at hh; subst hh; rfl
theorem lq_vouch {f} (hk : (Late.place Γ H E s y).1 = .echo f) :
    LQuiet T z mat (Late.drive (format mat z.public) Γ H E plainHook ω (.vouch n) s ())
      (([] : List Fq), { s with procs := s.procs.set n { y with said := (.vouch V.V, V.rest) :: y.said } }, ()) := by
  simp only [Late.drive, Late.Move.proc, hy, hb, Option.elim]
  simp only [Late.step, hh, hs, hk]
  refine (LQuiet.pure _).congr ?_
  obtain ⟨⟨⟩, _, _⟩ := y; simp only at hh hs hb; subst hh hs hb; rfl
omit hh hs in
theorem lq_vote (hk : (Late.place Γ H E s y).2 = false) :
    LQuiet T z mat (Late.drive (format mat z.public) Γ H E plainHook ω (.vote n) s ())
      (([] : List Fq), { s with procs := s.procs.set n { y with halted := true, said := (.vote, y.seen.elim [] (·.rest)) :: y.said } }, ()) := by
  simp only [Late.drive, Late.Move.proc, hy, hb, Option.elim]
  simp only [Late.step, hk, Bool.false_eq_true, if_false]
  refine (LQuiet.pure _).congr ?_
  obtain ⟨⟨⟩, _, _⟩ := y; simp only at hb; subst hb; rfl
end LateValues

theorem tagsV_shadow (s) (m m' : Mem p π) (hd : m'.dealt = m.dealt) (ν ν') (x : Proc p π) (a bb cc sid y) :
    tagsV T z ν True m x sid y = tagsV (cut T s) z ν' True m' { x with s1 := a, mine := bb, points := cc } sid y := by
  funext l; simp only [tagsV, tagV_cut s m m' hd ν' ν]; rfl

theorem step_sums : Step.Sums := by
  intro p π _ T z ω enc mat Γ G H E _ _ _ n o u v hc ht _ R
  rcases R.active n with ⟨x, a, bb, cc, b, V, hx, hx', hb, hh, hs⟩ | idle
  swap
  · exact twice_idle (mv := .sums n o) trivial nofun hc ht R idle
  have iff := sum_iff (place_shadow G H E x a bb cc).2 o.length
  have d₁ := drive_step (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) z.public (mv := .sums n o) trivial hx hb
  have d₂ := drive_step (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) z.public (mv := .sums n o) trivial hx' hb
  by_cases ok : ∃ w f, (place Γ H E x).1 = .sum w f ∧ o.length = w.length
  swap
  · exact twice_still (mv := .sums n o) trivial hc ht R (.eqn d₁ (gives_sums_no hh hs ok))
      (.eqn d₂ (gives_sums_no (x := { x with s1 := a, mine := bb, points := cc }) hh hs (mt iff.1 ok)))
  obtain ⟨w', f', hk', hl'⟩ := iff.2 ok
  obtain ⟨w, f, hk, hl⟩ := ok
  obtain ⟨y, VL, hy, tw, b₁, b₂, b₃, -, b₅⟩ := R.twin (Γ := Γ) (H := H) (E := E) hx hb hh hs
  refine twice_frame (mv := .sums n o) trivial hc ht (.eqn d₁ (gives_sums hh hs hk hl))
      (.eqn d₂ (gives_sums (x := { x with s1 := a, mine := bb, points := cc }) hh hs hk' hl')) fun l₁ af _ => ?_
  have N := R.nexted hx hx' hy tw hs b₃ x.approved (.sums o) af.1.subset nofun
  exact ⟨rfl, .inr ⟨N.1, _, _, lq_sums hy b₁ b₂ b₃ ((congrArg Prod.fst b₅).trans hk) hl, N.2⟩⟩
theorem step_coin : Step.Coin := by
  intro p π _ T z ω enc mat Γ G H E _ _ _ n u v hc ht _ R
  rcases R.active n with ⟨x, a, bb, cc, b, V, hx, hx', hb, hh, hs⟩ | idle
  swap
  · exact twice_idle (mv := .coin n) trivial nofun hc ht R idle
  have iff := coin_iff (place_shadow G H E x a bb cc).2
  have d₁ := drive_step (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) z.public (mv := .coin n) trivial hx hb
  have d₂ := drive_step (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) z.public (mv := .coin n) trivial hx' hb
  by_cases ok : ∃ f, (place Γ H E x).1 = .coin f
  swap
  · exact twice_still (mv := .coin n) trivial hc ht R (.eqn d₁ (gives_coin_no hh hs ok))
      (.eqn d₂ (gives_coin_no (x := { x with s1 := a, mine := bb, points := cc }) hh hs (mt iff.1 ok)))
  obtain ⟨f', hk'⟩ := iff.2 ok
  obtain ⟨f, hk⟩ := ok
  obtain ⟨y, VL, hy, tw, b₁, b₂, b₃, b₄, b₅⟩ := R.twin (Γ := Γ) (H := H) (E := E) hx hb hh hs
  refine twice_frame (mv := .coin n) trivial hc ht (.eqn d₁ (gives_coin hh hs hk))
      (.eqn d₂ (gives_coin (x := { x with s1 := a, mine := bb, points := cc }) hh hs hk')) fun l₁ af _ => ?_
  have N := R.nexted hx hx' hy tw hs b₃ x.approved (.coin (T (.inl (.challenge V.V)))) af.1.subset nofun
  have q := lq_coin (T := T) (z := z) (mat := mat) (ω := ω) hy b₁ b₂ b₃ ((congrArg Prod.fst b₅).trans hk)
  rw [b₄] at q
  exact ⟨rfl, .inr ⟨N.1, _, _, q, N.2⟩⟩
theorem step_message : Step.Message := by
  intro p π _ T z ω enc mat Γ G H E ⟨_, _, _, he⟩ _ _ n t σ u v hc ht S R
  rcases R.active n with ⟨x, a, bb, cc, b, V, hx, hx', hb, hh, hs⟩ | idle
  swap
  · exact twice_idle (mv := .message n t σ) trivial nofun hc ht R idle
  have iff := ask_iff (place_shadow G H E x a bb cc).2
  have al : allowedV (cut T v.2) z enc v.1.book x.duty.who x.approved (x.duty.committee, x.duty.key.2.2) t σ ↔
      allowedV T z enc u.1.book x.duty.who x.approved (x.duty.committee, x.duty.key.2.2) t σ := by
    rw [R.book]; cases σ <;> rfl
  have d₁ := drive_step (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) z.public (mv := .message n t σ) trivial hx hb
  have d₂ := drive_step (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) z.public (mv := .message n t σ) trivial hx' hb
  by_cases ok : (∃ f, (place Γ H E x).1 = .ask f) ∧ allowedV T z enc u.1.book x.duty.who x.approved (x.duty.committee, x.duty.key.2.2) t σ
  swap
  · exact twice_still (mv := .message n t σ) trivial hc ht R (.eqn d₁ (gives_message_no hh hs ok))
      (.eqn d₂ (gives_message_no (x := { x with s1 := a, mine := bb, points := cc }) hh hs fun h => ok ⟨iff.1 h.1, al.1 h.2⟩))
  obtain ⟨f', hk'⟩ := iff.2 ok.1
  obtain ⟨⟨f, hk⟩, ok⟩ := ok
  obtain ⟨y, VL, hy, tw, b₁, b₂, b₃, -, b₅⟩ := R.twin (Γ := Γ) (H := H) (E := E) hx hb hh hs
  refine twice_frame (mv := .message n t σ) trivial hc ht (.eqn d₁ (gives_message hh hs hk ok))
      (.eqn d₂ (gives_message (x := { x with s1 := a, mine := bb, points := cc }) hh hs hk' (al.2 ok)))
    fun l₁ af hc' => ?_
  have N := R.nexted hx hx' hy tw hs b₃ (σ.bind fun _ => x.approved) (.message t) af.1.subset fun msg e hj => by
    cases e
    exact S.allowed he af hc' (List.mem_of_getElem? hx) hj rfl ok
  exact ⟨rfl, .inr ⟨N.1, _, _, lq_message hy b₁ b₂ b₃ ((congrArg Prod.fst b₅).trans hk), N.2⟩⟩
theorem step_vouch : Step.Vouch := by
  intro p π _ T z ω enc mat Γ G H E _ _ _ n u v hc ht _ R
  rcases R.active n with ⟨x, a, bb, cc, b, V, hx, hx', hb, hh, hs⟩ | idle
  swap
  · exact twice_idle (mv := .vouch n) trivial nofun hc ht R idle
  have iff := echo_iff (place_shadow G H E x a bb cc).2
  have d₁ := drive_step (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) z.public (mv := .vouch n) trivial hx hb
  have d₂ := drive_step (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) z.public (mv := .vouch n) trivial hx' hb
  by_cases ok : ∃ f, (place Γ H E x).1 = .echo f
  swap
  · exact twice_still (mv := .vouch n) trivial hc ht R (.eqn d₁ (gives_vouch_no hh hs ok))
      (.eqn d₂ (gives_vouch_no (x := { x with s1 := a, mine := bb, points := cc }) hh hs (mt iff.1 ok)))
  obtain ⟨f', hk'⟩ := iff.2 ok
  obtain ⟨f, hk⟩ := ok
  obtain ⟨y, VL, hy, tw, b₁, b₂, b₃, b₄, b₅⟩ := R.twin (Γ := Γ) (H := H) (E := E) hx hb hh hs
  refine twice_frame (mv := .vouch n) trivial hc ht (.eqn d₁ (gives_vouch hh hs hk))
      (.eqn d₂ (gives_vouch (x := { x with s1 := a, mine := bb, points := cc }) hh hs hk')) fun l₁ af _ => ?_
  rw [vouchNode_shadow Γ H E G x a bb cc]
  refine ⟨congrArg (fun τ => ({ tags := τ } : Sent p π)) (tagsV_shadow _ _ _ R.dealt ..), .inr ⟨set_ne hx' fun e => ?_, _, _,
    lq_vouch hy b₁ b₂ b₃ ((congrArg Prod.fst b₅).trans hk), fun ll => ?_⟩⟩
  · simpa using congrArg (fun w : Proc p π => w.said.length) e
  refine R.advance (x₁ := { x with said := T.hash (vouchNode Γ H E x b V) :: x.said }) (x' := { x with s1 := a, mine := bb, points := cc })
    hx hx' hy af.1.subset rfl rfl rfl rfl id { tw.mono af.1.subset with said := ?_, views := ?_, gave := ?_ }
    (R.pads n x y hx hy) fun W hW msg hm => R.backed x (List.mem_of_getElem? hx) W hW msg hm
  · refine .cons ⟨b, hb, if (place Γ H E x).2 then 3 else 1, by rw [b₄]; exact af.2.1 _ rfl, ?_⟩ (tw.mono af.1.subset).said
    split <;> decide
  · intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · simp only [b₃, Option.elim]; exact List.prefix_rfl
    · exact tw.views w hw
  · exact fun a ha b hb V d hd => tw.gave a ha b hb V d ((List.mem_cons.1 hd).resolve_left nofun)
theorem step_vote : Step.Vote := by
  intro p π _ T z ω enc mat Γ G H E _ _ _ n u v hc ht _ R
  by_cases act : ∃ x b, u.1.state.procs[n]? = some x ∧ x.batch = some b
  swap
  · refine twice_still (mv := .vote n) (A := ∅) (A' := ∅) trivial hc ht R ?_ ?_
    · rw [drive_idle (mv := .vote n) _ trivial fun x b h₂ h₃ => (act ⟨x, b, h₂, h₃⟩).elim]; exact .pure _
    · rw [drive_idle (mv := .vote n) _ trivial fun x b h₂ h₃ => (act ?_).elim]; · exact .pure _
      obtain ⟨x₀, hx₀⟩ : ∃ x₀, u.1.state.procs[n]? = some x₀ :=
        ⟨_, List.getElem?_eq_getElem (R.shadows.length_eq ▸ (List.getElem?_eq_some_iff.1 h₂).1)⟩
      obtain ⟨a, bb, cc, hx'⟩ := R.shadow hx₀
      cases h₂.symm.trans hx'
      exact ⟨x₀, b, hx₀, h₃⟩
  obtain ⟨x, b, hx, hb⟩ := act
  obtain ⟨a, bb, cc, hx'⟩ := R.shadow hx
  have lock := (place_shadow G H E x a bb cc).1
  have d₁ := drive_step (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) z.public (mv := .vote n) trivial hx hb
  have d₂ := drive_step (enc := enc) (mat := mat) (Γ := Γ) (H := H) (E := E) z.public (mv := .vote n) trivial hx' hb
  cases hk : (place Γ H E x).2
  swap
  · exact twice_still (mv := .vote n) trivial hc ht R (.eqn d₁ (gives_vote_no hk))
      (.eqn d₂ (gives_vote_no (x := { x with s1 := a, mine := bb, points := cc }) (lock.trans hk)))
  obtain ⟨y, hy, tw⟩ := R.procs n x hx
  refine twice_frame (mv := .vote n) trivial hc ht (.eqn d₁ (gives_vote hk))
      (.eqn d₂ (gives_vote (x := { x with s1 := a, mine := bb, points := cc }) (lock.trans hk))) fun l₁ af _ => ?_
  refine ⟨congrArg (fun τ => ({ tags := τ } : Sent p π)) (tagsV_shadow _ _ _ R.dealt ..), .inr ⟨set_ne hx' fun e => ?_, _, _,
    lq_vote (sid := b.sid) (M := b.M) hy (by rw [tw.batch, hb]; rfl) (by rw [place_twin Γ H E tw fun _ => by rw [hb]; rfl]; exact hk),
    fun ll => ?_⟩⟩
  · simpa using congrArg (fun w : Proc p π => w.said.length) e
  refine R.advance (x₁ := { x with halted := true, said := T.hash (.statement 7 b.sid 0 0) :: x.said })
    (x' := { x with s1 := a, mine := bb, points := cc }) hx hx' hy af.1.subset rfl rfl rfl rfl id
    { tw.mono af.1.subset with halted := rfl, said := ?_, views := ?_, gave := ?_ }
    (R.pads n x y hx hy) fun W hW msg hm => R.backed x (List.mem_of_getElem? hx) W hW msg hm
  · exact .cons ⟨b, hb, af.2.1 _ rfl⟩ (tw.mono af.1.subset).said
  · intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact List.prefix_rfl
    · exact tw.views w hw
  · exact fun a ha b hb V d hd => tw.gave a ha b hb V d ((List.mem_cons.1 hd).resolve_left nofun)
end Gyre.Records.Typed.Lifted
