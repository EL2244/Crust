import Gyre.Links.Proof.Walk
import Gyre.Links.Witness.Toys
import Gyre.Links.Proof.Inv
import Gyre.Engine.Proof.OnPoly
import Gyre.Engine.Witness.Controls
/-! # Witness: honest dealings pass the test of the real party -/
noncomputable section
namespace Gyre.Links.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {π : Primitives} (enc : Text p π → Bytes) (z : Seeds p.N π) (g : (x : In p π) → x.Out)

theorem through_zero (ok : p.Ok) {M : Members p} (hM : p.f + 1 ≤ #{i | (M i).isSome}) (i j : Party p) :
    (through M i fun _ => 0).at j = 0 := by
  have fit : ∀ l ∈ seeded M i, (through M i fun _ => 0).at l = 0 := epsilon_spec (p := fun c : Engine.Poly p => ∀ l ∈ seeded M i, c.at l = 0) ⟨0, fun _ _ => by simp [Poly.at]⟩
  have nd : (((List.finRange p.N).rotate (i.val + 1)).filter fun l => (M l).isSome).Nodup :=
    (List.nodup_rotate.2 (List.nodup_finRange _)).filter _
  have len : (seeded M i).length = p.f + 1 := by
    rw [seeded, List.length_take, min_eq_left]
    rw [← List.toFinset_card_of_nodup nd]
    exact hM.trans (card_le_card fun l hl => by simpa using hl)
  have : (through M i fun _ => 0).poly = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((seeded M i).toFinset.image point) (fun x hx => ?_) ?_
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 hx; rw [Poly.eval_poly]; exact fit l (List.mem_toFinset.1 hl)
    · rw [card_image_of_injective _ (point_injective ok.1), List.toFinset_card_of_nodup (l := seeded M i) (nd.sublist (List.take_sublist ..)), len]
      exact Nat.lt_succ_of_le (Poly.natDegree_poly _)
  rw [← Poly.eval_poly, this, eval_zero]

/-- The answers in an honest run: the oracle is the table `g`, signatures pass, and links are those of the seeds. -/
def Plain : (x : Service p.N π ⊕ In p π) → Two Service.Reply In.Out x → Prop
  | .inr x, r => r = g x
  | .inl (.verify ..), r => r
  | .inl (.link i l), r => r = some (z.link i l)
  | .inl (.decaps l c), r => r = π.opens (z.kem l).2 c
  | _, _ => True
abbrev Ends {α : Type} (P : α → Prop) (c : Code p π α) : Prop := Path (fun _ => True) (Plain z g) P c
/-- The header of dealer `i` on the keys `k`. -/
def headOf (sid : Batch p π) (i : Party p) (k : Party p → Key) : Head p π :=
  let s (l : Party p) : Rows p Fq := trim sid.rows (g (.stream (k l) sid i l))
  let c : Rows p (Poly p) := fun t => through sid.2 i (s · t)
  let κ (l : Party p) : Digest := g (.kappa (k l) sid i l)
  let w : Wires p π := fun l => (sid.2 l).map fun _ => ⟨false, (z.link i l).1,
    k l + g (.mask false (z.link i l).2 (z.link i l).1 sid i l (κ l)), κ l, fun t => (c t).at l - s l t⟩
  ⟨w, (header sid.rows c (g (.deal sid i w))).sigma, g (.deal sid i w)⟩
variable {z g}
theorem ends_ask (x : In p π) : Ends z g (· = g x) (ask x) := ⟨trivial, fun _ h => h⟩
/-- A process on a good list deals this header, whatever keys it draws. -/
theorem deals {n : ℕ} {x : Proc p π} {M : Members p} (h1 : x.members = none) (h2 : M x.party = some n)
    (h3 : p.T ≤ #{i | (M i).isSome}) (h4 : #{i | (M i).isSome} ≤ p.T + p.f) (e) (σ : π.sig.Sig) :
    Ends z g (fun r => r.2.members = some (M, e) ∧ r.2.own = some (headOf z g (x.job, M) x.party r.2.out) ∧ r.1.head = r.2.own ∧
      r.2.objected = x.objected ∧ r.2.party = x.party) (deal enc n x M e (fun _ => some σ) fun _ => none) := by
  have adm : Ends z g (· = some fun l => (M l).map fun _ => (false, z.link x.party l))
      (checkList enc n x M e (fun _ => some σ) fun _ => none) := by
    refine (Path.each (P := fun _ r => r) fun i => ?_).bind fun ok hok => (Path.each (P := fun _ r => ¬ r) fun _ => id).bind
      fun ob hob => (Path.each (P := fun l r => r = some (z.link x.party l)) fun l => ?_).bind fun lk hlk => ?_
    · cases M i with
      | none => trivial
      | some m => exact ⟨trivial, fun _ h => h⟩
    · rw [if_neg (hob l)]; exact ⟨trivial, fun _ h => h⟩
    · rw [Path.pure_iff, if_pos ⟨h1, h2, h3, h4, hok, fun l _ => by simp [hlk]⟩]
      congr 1; funext l; cases M l <;> simp [hlk, hob]
  refine adm.bind fun _ h => ?_
  subst h
  refine (Path.sample _).bind fun k _ => (Path.each (P := fun l (r : Digest) => r = g (.kappa (k l) (x.job, M) x.party l))
    fun l => ends_ask _).bind fun κ hκ =>
    (Path.each (P := fun l r => r = trim (Batch.rows (x.job, M)) (g (.stream (k l) (x.job, M) x.party l)))
      fun l => (ends_ask _).map fun _ h => by rw [h]).bind fun s hs => ?_
  obtain rfl := funext hκ; obtain rfl := funext hs
  refine (Path.each (P := fun l r => r = (headOf z g (x.job, M) x.party k).wires l) fun l => ?_).bind fun w hw => ?_
  · simp only [headOf]
    cases M l with
    | none => rfl
    | some m => exact Path.map (Path.map (ends_ask _) (mid := (· = _)) (post := (· = _)) fun _ h => by rw [h]) fun _ h => by rw [h]; rfl
  obtain rfl := funext hw
  exact (ends_ask _).bind fun γ h => h ▸ ⟨trivial, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
/-- If no link fails, a member accepts the headers of any `T` listed dealers, its own among them. -/
theorem passes (ok : p.Ok) (sound : ∀ i l, π.opens (z.kem l).2 (z.link i l).1 = (z.link i l).2) {sid : Batch p π}
    {D : Finset (Party p)} (hD : ∀ i ∈ D, (sid.2 i).isSome) (hT : p.T ≤ #D) (k : Party p → Party p → Key) {x : Proc p π}
    (hx : x.party ∈ D) (own : x.own = some (headOf z g sid x.party (k x.party))) (clean : x.objected = ∅) (σ : π.sig.Sig) :
    let h : Party p → Option (Head p π) := fun i => if i ∈ D then some (headOf z g sid i (k i)) else none
    Ends z g (fun r => r.2.script = some ⟨D, h, []⟩) (test enc x sid D h (fun _ => some σ) fun _ => none) := by
  intro h
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (hD _ hx)
  have wire (i) : (h i).bind (·.wires x.party) = if i ∈ D then (headOf z g sid i (k i)).wires x.party else none := by
    simp only [h]; split <;> rfl
  refine (Path.each (P := fun _ r => r) fun i => ?_).bind fun a ha => ?_
  · cases h i with
    | none => trivial
    | some y => exact ⟨trivial, fun _ h => h⟩
  rw [if_neg (by simpa using ha)]
  refine (Path.each (P := fun _ r => r) fun i => ?_).bind fun b hb => ?_
  · by_cases c : i ∈ D
    · simp only [h, if_pos c, Option.elim]
      exact (ends_ask _).bind fun _ e => ⟨c, hD i c, by simp [headOf, hm], e.symm⟩
    · simp only [h, if_neg c, Option.elim]; exact c
  rw [if_neg (not_not.2 ⟨hx, hT, by simp only [h, if_pos hx, own], hb⟩)]
  refine (Path.each (P := fun i r => r = if i ∈ D then some (k i x.party) else none) fun i => ?_).bind fun ks hk => ?_
  · beta_reduce; rw [wire]; split; swap; · rfl
    simp only [headOf, hm, Option.map_some, Option.elim]
    rw [unmask_link _ (by simp [clean]) rfl]
    simp only [unmaskAt, Bool.false_eq_true, if_false]
    refine ⟨trivial, fun K e => (ends_ask _).bind fun _ e' => (ends_ask _).bind fun _ e'' => ?_⟩
    have eK : K = (z.link i x.party).2 := Eq.trans e (sound ..)
    subst e' e'' eK
    rw [Path.pure_iff, add_sub_cancel_right (k i x.party), if_pos rfl]
  obtain rfl := funext hk
  rw [if_neg (by
    rintro ⟨i, hi⟩
    obtain ⟨a, w, hw, -⟩ := (mem_filter.1 hi).2
    beta_reduce at a hw; rw [wire] at hw; split at a <;> simp_all)]
  refine (Path.each (P := fun i r => i ∈ D → r = fun t => (through sid.2 i fun l =>
    trim sid.rows (g (.stream (k i l) sid i l)) t).at x.party) fun i => ?_).bind fun pts hp => ?_
  · beta_reduce; rw [wire]
    by_cases c : i ∈ D
    · simp only [if_pos c, headOf, hm, Option.map_some]
      exact (ends_ask _).map fun _ e _ => by subst e; funext t; simp
    · simp only [if_neg c]; exact fun d => absurd d c
  rw [Path.pure_iff, if_pos]
  refine fun i hi => ⟨by simp [hi], fun y hy => ?_⟩
  simp only [h, if_pos hi, Option.mem_def, Option.some.injEq] at hy
  subst hy
  rw [hp i hi]
  refine (Engine.Witness.total_at _ _ _).trans (congrArg _ (funext fun t => ?_))
  simp only [trim]; split
  · rw [through_zero ok ((by have := ok.2.1; omega : p.f + 1 ≤ #D).trans (card_le_card fun i hi => by simpa using hD i hi))]
    simp [Poly.at]
  · rfl
/-- The parties in `D` deal on one list, and one of them tests the headers that they sent. -/
def dealAndTest (D : Finset (Party p)) (M : Members p) (e : π.kem.EK × π.kem.DK) (σ : π.sig.Sig) (j : Party p) :
    Code p π (Sent p π × Proc p π) := do
  let x (i : Party p) : Proc p π := ⟨i, .keygen, e, none, 0, none, [], ∅, fun _ => none, 0, none, false, []⟩
  let r ← each p.N fun i => if i ∈ D then deal enc i (x i) M (fun _ => e.1) (fun _ => some σ) fun _ => none else pure ({}, x i)
  test enc (r j).2 (.keygen, M) D (fun i => if i ∈ D then (r i).1.head else none) (fun _ => some σ) fun _ => none
theorem honest_run (ok : p.Ok) (sound : ∀ i l, π.opens (z.kem l).2 (z.link i l).1 = (z.link i l).2) {D : Finset (Party p)}
    (hT : p.T ≤ #D) (hf : #D ≤ p.T + p.f) (e σ) {j} (hj : j ∈ D) :
    Ends z g (·.2.script.isSome) (dealAndTest enc D (fun i => if i ∈ D then some i else none) e σ j) := by
  have card : #{i | (if i ∈ D then some i.val else none).isSome} = #D := congrArg card (by ext i; by_cases i ∈ D <;> simp [*])
  refine (Path.each (P := fun i r => i ∈ D → r.2.own = some (headOf z g (.keygen, fun i => if i ∈ D then some i else none) i r.2.out) ∧
    r.1.head = r.2.own ∧ r.2.objected = ∅ ∧ r.2.party = i) fun i => ?_).bind fun r hr => ?_
  · split <;> rename_i c
    · exact (deals enc rfl (if_pos c) (card ▸ hT) (card ▸ hf) _ σ).imp fun _ h _ => h.2
    · exact fun d => absurd d c
  · obtain ⟨a, -, b, c⟩ := hr j hj
    rw [show (fun i => if i ∈ D then (r i).1.head else none) = fun i => if i ∈ D then some (headOf z g
      (.keygen, fun i => if i ∈ D then some i else none) i (r i).2.out) else none from funext fun i => by
        split <;> rename_i c; exacts [(hr i c).2.1.trans (hr i c).1, rfl]]
    exact (passes enc ok sound (fun i hi => by simp [hi]) hT (fun i => (r i).2.out) (c.symm ▸ hj) (by rw [c]; exact a) b σ).imp
      fun _ h => by rw [h]; rfl
/-- The run at 3 of 4 with one corrupt party. -/
theorem honest_four {π : Primitives} (enc) {z : Seeds 4 π} {g} (sound : ∀ i l, π.opens (z.kem l).2 (z.link i l).1 = (z.link i l).2) (e σ) :
    Ends (p := Engine.Witness.four) z g (·.2.script.isSome)
      (dealAndTest enc {3}ᶜ (fun i => if i ∈ ({3}ᶜ : Finset (Fin 4)) then some i else none) e σ 0) :=
  honest_run enc Engine.Witness.roomy_four.1 sound (by decide) (by decide) e σ (by decide)
/-- On the toy primitives the real service gives these answers to calls that name honest parties. -/
theorem real_answers (z : Seeds p.N (toy True 0)) (g) (x : Service p.N (toy True 0)) (b)
    (h : match x with | .verify i .. | .decaps i _ => i ∉ p.C | .link i l => i ∉ p.C ∧ l ∉ p.C | _ => True) :
    Leaves (fun r => Plain z g (.inl x) r.1) (service (Q := Empty) (R := Nil) p.C False False z x b) := by
  have none l c : uniformKey p.C False z l c = none := by simp [uniformKey]
  cases x <;> simp only [service, serveWith, none]
  case verify => rw [if_neg h]; exact ⟨trivial, False.elim⟩
  case link => rw [if_neg h.1, if_pos h.2]; rfl
  case decaps => rw [if_neg h]; rfl
  all_goals exact lv_mono (lv_true _) fun _ _ => trivial
end Gyre.Links.Witness
