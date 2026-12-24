import RangeKeys.Statement.Once
import RangeKeys.Proof.OuterBase
import Common.Hops.Proof.Eval
/-! # Where a charged challenge comes from -/
noncomputable section
namespace RangeKeys.Once
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {Z α : Type} {V : Z → Type}

theorem leaves_eval (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : P (eval g p) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact ih _ (h _)
  | ask z k ih => exact ih _ (h _)
theorem asked_each (g : (z : Z) → V z) {n : ℕ} {f : Fin n → Prog Z V α} {z : Z} (i : Fin n) (h : z ∈ asked g (f i)) :
    z ∈ asked g (each n f) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [each_succ, asked_bind, asked_bind]
    refine Fin.cases (fun h => List.mem_append_right _ h) (fun j h => ?_) i h
    exact List.mem_append_left _ (List.mem_append_right _ (ih j h))

/-! ## The steps draw nothing -/
theorem noDraw_shares (κ l) (π : Plan G) (w) : NoDraw (shares κ l π w) := noDraw_each fun i => by
  split
  · trivial
  · exact fun _ => trivial
theorem noDraw_real (A : Mat) (x : Need G) : NoDraw (real A x) := by
  cases x with
  | sealed e => exact fun _ _ => trivial
  | openings κ π w l => exact noDraw_map _ (noDraw_shares ..)
  | response κ π v l c => exact noDraw_bind (noDraw_shares ..) fun _ => noDraw_bind (noDraw_shares ..) fun _ => trivial
  | _ => exact fun _ => trivial
theorem noDraw_pads (κ) (π : Plan G) (w ops) : NoDraw (pads κ π w ops) :=
  noDraw_bind (noDraw_each fun _ _ => trivial) fun _ => trivial
theorem noDraw_respond (s : State G) (κ l π v c) : NoDraw (respond s κ l π v c) := by
  unfold respond; split
  · exact fun _ => trivial
  · trivial
theorem noDraw_act (s : State G) (κ l a) (x : Ask G) : NoDraw (act s κ l a x) := by
  cases x with
  | deal =>
    simp only [act]; split
    · trivial
    · exact noDraw_bind (noDraw_each fun _ _ => trivial) fun _ => noDraw_bind (noDraw_each fun _ _ => trivial) fun _ => trivial
  | take i =>
    simp only [act]; split
    · exact noDraw_bind (noDraw_each fun _ _ => trivial) fun _ => trivial
    · trivial
  | give | echoDeal | echoPlan => trivial
  | spares =>
    simp only [act]; split
    · split
      · refine noDraw_bind (noDraw_each fun _ => noDraw_each fun _ => ?_) fun _ => trivial
        split
        · exact fun _ => trivial
        · trivial
      · trivial
    · trivial
  | openKey | «open» =>
    simp only [act]; split
    · split
      · exact fun _ => trivial
      · trivial
    · trivial
  | vouch =>
    simp only [act]; split
    · split
      · exact noDraw_bind (noDraw_pads _ _ _ _) fun _ => trivial
      · trivial
    · trivial
  | request =>
    simp only [act]; split
    · split
      · exact fun _ _ => trivial
      · trivial
    · trivial
  | answer v ops =>
    simp only [act]; split
    · split
      · cases (s.proc κ l).known v with
        | some c => exact noDraw_respond ..
        | none =>
          refine noDraw_bind (noDraw_pads _ _ _ _) fun o => ?_
          cases o with
          | none => trivial
          | some pad =>
            refine noDraw_bind (fun _ _ => trivial) fun _ => ?_
            split
            · exact noDraw_respond ..
            · trivial
      · trivial
    · trivial

/-! ## Only an answer charges a challenge -/
def SameKnown (s s' : State G) : Prop := ∀ κ l, (s'.proc κ l).known = (s.proc κ l).known
theorem put_known {s : State G} {κ l} {p : Process G} (h : p.known = (s.proc κ l).known) : SameKnown s (s.put κ l p) :=
  fun κ' l' => by
    rw [put_proc]; split
    · rename_i e; rw [e.1, e.2, h]
    · rfl
theorem act_known (s : State G) (κ l a) {x : Ask G} (hx : ∀ v ops, x ≠ .answer v ops) :
    Leaves (fun r => SameKnown s r.2) (act s κ l a x) := by
  have same : SameKnown s s := fun _ _ => rfl
  cases x with
  | deal =>
    simp only [act]; split
    · exact same
    · exact leaves_any _ fun _ => leaves_any _ fun _ => same
  | take i =>
    simp only [act]; split
    · exact leaves_any _ fun _ => put_known rfl
    · exact same
  | give | echoDeal | echoPlan =>
    simp only [act]; show SameKnown _ _; split
    · exact put_known rfl
    · exact same
  | spares | openKey | «open» =>
    simp only [act]; split
    · split
      · exact leaves_any _ fun _ => same
      · exact same
    · exact same
  | vouch =>
    simp only [act]; split
    · split
      · refine leaves_any _ fun o => ?_
        cases o with
        | none => exact same
        | some pad => exact put_known (s := s) rfl
      · exact same
    · exact same
  | request =>
    simp only [act]; split
    · split
      · exact leaves_any _ fun _ => put_known rfl
      · exact same
    · exact same
  | answer v ops => exact absurd rfl (hx v ops)

variable (g : (z : Point G) → z.Ans) (a : Rho × Mat)
def at' (e : Label G) (op : Op) : Dig × Cover G := g (.g e op)
/-- The challenge of a request, given the sum of the pads. -/
def challengeAt (r : Request G) (pad : Cover G) : Fin 256 → ℤ :=
  sampleInBall (g (.h (take 48 (g (.h (r.mu ++ w1Encode (steered G.R a.2 (dec (r.sum - pad.2)))))))))
/-- The challenge `c` comes from a held request and from openings that passed their tests, at points that meet `seen`. -/
def From (seen : Point G → Prop) (s : State G) (κ : Fin G.U) (l : Party G) (v : ℕ) (c : Fin 256 → ℤ) : Prop :=
  ∃ π r, ∃ ops : Fin G.D → Op, s.HoldsRequest κ l π v r ∧
    (∀ i, seen (.g (κ, π.place (some v) i) (ops i)) ∧
      (at' g (κ, π.place (some v) i) (ops i)).1 = π.deal.cm (π.place (some v) i).1 (π.place (some v) i).2) ∧
    c = challengeAt g a r (∑ i, (at' g (κ, π.place (some v) i) (ops i)).2)
theorem eval_pads (κ) (π : Plan G) (w ops) : eval g ((pads κ π w ops).via (real a.2)) =
    if ∀ i, (at' g (κ, π.place w i) (ops i)).1 = π.deal.cm (π.place w i).1 (π.place w i).2 then
      some (∑ i, (at' g (κ, π.place w i) (ops i)).2) else none := by
  simp only [pads, Common.via_bind, Common.via_each, Common.via_pure, eval_bind, eval_each, eval_pure]
  exact if_congr (forall_congr' fun i => Option.some_inj) rfl rfl
theorem asked_pads (κ) (π : Plan G) (w ops i) :
    Point.g (κ, π.place w i) (ops i) ∈ asked g ((pads κ π w ops).via (real a.2)) := by
  simp only [pads, Common.via_bind, Common.via_each, asked_bind]
  exact List.mem_append_right _ (asked_each g i (List.mem_singleton_self _))
theorem eval_challenge (mu w1) : (eval g ((challengeOf needHash mu w1).via (real a.2))).2 =
    sampleInBall (g (.h (take 48 (g (.h (mu ++ w1Encode w1)))))) := by
  have (x : Bytes) : eval g ((needHash x).via (real a.2)) = g (.h x) := rfl
  simp only [challengeOf, Common.via_bind, Common.via_pure, eval_bind, eval_pure, this]
theorem act_from (s : State G) (κ l) (x : Ask G) (κ' l' u c) (p : O G (Option x.Value × State G))
    (hp : p = (act s κ l a x).via (real a.2)) (h : ((eval g p).2.proc κ' l').known u = some c) :
    (s.proc κ' l').known u = some c ∨ From g a (· ∈ asked g p) s κ' l' u c := by
  by_cases hx : ∀ v ops, x ≠ .answer v ops
  · exact .inl (by rw [← leaves_eval g (leaves_via (act_known s κ l a hx) _) κ' l', ← hp]; exact h)
  push Not at hx
  obtain ⟨v, ops, rfl⟩ := hx
  have still {q : Step G (Option (Vec 5 Fq) × State G)} {s'} (e : Leaves (fun r => r.2 = s') q) :
      (eval g (q.via (real a.2))).2 = s' := leaves_eval g (leaves_via e _)
  simp only [act] at hp
  split at hp
  · rename_i π r _ _
    split at hp
    · rename_i held
      cases hk : (s.proc κ l).known v with
      | some c' => rw [hk, Option.elim] at hp; rw [hp, still (respond_state ..)] at h; exact .inl h
      | none =>
        rw [hk, Option.elim, Common.via_bind] at hp
        have seen (i) : Point.g (κ, π.place (some v) i) (ops i) ∈ asked g p := by
          rw [hp, asked_bind]; exact List.mem_append_right _ (asked_pads g a κ π _ ops i)
        rw [hp, eval_bind, eval_pads] at h
        split at h
        · rename_i pass
          rw [Option.elim, Common.via_bind, eval_bind, Common.via_ite] at h
          split at h
          · rw [still (respond_state ..), put_proc] at h
            split at h
            · rename_i e
              obtain ⟨rfl, rfl⟩ := e
              by_cases e : u = v
              · subst e
                refine .inr ⟨π, r, ops, held, fun i => ⟨seen i, pass i⟩, ?_⟩
                simp only [update_self, eval_challenge] at h
                exact (Option.some.inj h).symm
              · exact .inl ((update_of_ne e ..).symm.trans h)
            · exact .inl h
          · exact .inl h
        · exact .inl h
    · rw [hp] at h; exact .inl h
  · rw [hp] at h; exact .inl h
end RangeKeys.Once
