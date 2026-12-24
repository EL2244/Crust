import Gyre.Keyed.Proof.Walk
import Gyre.Keyed.Witness.Toys
import Gyre.Keyed.Proof.Inv
import Gyre.Engine.Proof.OnPoly
import Gyre.Engine.Witness.Controls
/-! # Witness: honest dealings pass the test of the real party -/
noncomputable section
namespace Gyre.Keyed.Witness
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {π : Primitives} (enc : Text p π → Bytes) (z : Seeds p.N π) (g : (x : In p π) → x.Out)

theorem through_zero {M : Members p} (i j : Party p) : (through M i fun _ => 0).at j = 0 := by
  simp [through, Poly.at]

/-- The answers in an honest run: the oracle is the table `g`, signatures of honest parties pass, and their links are those of the seeds. -/
def Plain : (x : Service p.N π ⊕ In p π) → Two Service.Reply In.Out x → Prop
  | .inr x, r => r = g x
  | .inl (.verify i ..), r => i ∉ p.C → r
  | .inl (.link i l), r => i ∉ p.C → l ∉ p.C → r = some (z.link i l)
  | .inl (.decaps l c), r => l ∉ p.C → r = π.opens (z.kem l).2 c
  | _, _ => True
abbrev Ends {α : Type} (P : α → Prop) (c : Code p π α) : Prop := Path (fun _ => True) (Plain z g) P c
/-- The header of dealer `i` on the keys `k`, and its own points. -/
def pointsOf' (sid : Batch p π) (i : Party p) (k : Party p → Key) : Rows p (Poly p) :=
  fun t => through sid.2 i fun l => spread sid.rows (g (.stream (k l) sid i l)) t
def headOf (sid : Batch p π) (i : Party p) (k : Party p → Key) : Head p π :=
  let s (l : Party p) : Rows p Fq := spread sid.rows (g (.stream (k l) sid i l))
  let c := pointsOf' g sid i k
  let κ (l : Party p) : Digest := g (.kappa (k l) sid i l)
  let w : Wires p π := fun l => ((sid.2 l).filter fun _ => l ≠ i).map fun _ => ⟨false, (z.link i l).1,
    k l + g (.mask false (z.link i l).2 (z.link i l).1 sid i l (κ l)), κ l, fun t => (c t).at l - s l t⟩
  ⟨w, (header sid.rows c (g (.deal sid i w))).sigma, g (.deal sid i w)⟩
variable {z g}
theorem ends_ask (x : In p π) : Ends z g (· = g x) (ask x) := ⟨trivial, fun _ h => h⟩
/-- A process on a good list deals this header, whatever keys it draws. -/
theorem deals {n : ℕ} {x : Proc p π} {M : Members p} (h1 : x.members = none) (h2 : M x.party = some n)
    (h3 : p.T ≤ #{i | (M i).isSome}) (h4 : #{i | (M i).isSome} ≤ p.T + p.f) (hC : ∀ i, (M i).isSome → i ∉ p.C) (e) (σ : π.sig.Sig) :
    Ends z g (fun r => r.2.members = some (M, e) ∧ r.2.own = some (headOf z g (x.job, M) x.party r.2.out) ∧ r.1.head = r.2.own ∧
      r.2.objected = x.objected ∧ r.2.party = x.party ∧ r.2.mine = (fun t => (pointsOf' g (x.job, M) x.party r.2.out t).at x.party) ∧
      r.2 = { x with members := some (M, e), out := r.2.out, coins := r.2.coins, own := r.2.own, mine := r.2.mine })
      (deal enc n x M e (fun _ => some σ) fun _ => none) := by
  have adm (coins) : Ends z g (· = some fun l => ((M l).filter fun _ => l ≠ x.party).map fun _ => (false, z.link x.party l))
      (checkList enc n x M e (fun _ => some σ) (fun _ => none) coins) := by
    refine (Path.each (P := fun _ r => r) fun i => ?_).bind fun ok hok => (Path.each (P := fun _ r => ¬ r) fun _ => id).bind
      fun ob hob => (Path.each (P := fun l r => (M l).isSome → r = some (z.link x.party l)) fun l => ?_).bind fun lk hlk => ?_
    · cases e : M i with
      | none => trivial
      | some m => exact ⟨trivial, fun _ h => h (hC i (by simp [e]))⟩
    · rw [if_neg (hob l)]; exact ⟨trivial, fun _ h hl => h (hC _ (by simp [h2])) (hC l hl)⟩
    · rw [Path.pure_iff, if_pos ⟨h1, h2, h3, h4, hok, fun l hl => by simp [hlk l hl]⟩]
      congr 1; funext l
      cases e : M l with
      | none => rfl
      | some m => simp only [hlk l (by simp [e]), hob, Option.filter, Option.bind, Option.map]; split_ifs <;> simp
  refine (Path.sample _).bind fun kc _ => (adm kc.2).bind fun _ h => ?_
  subst h
  obtain ⟨k, coins⟩ := kc
  refine (Path.each (P := fun l (r : Digest) => r = g (.kappa (k l) (x.job, M) x.party l))
    fun l => ends_ask _).bind fun κ hκ =>
    (Path.each (P := fun l r => r = spread (Batch.rows (x.job, M)) (g (.stream (k l) (x.job, M) x.party l)))
      fun l => (ends_ask _).map fun _ h => by rw [h]).bind fun s hs => ?_
  obtain rfl := funext hκ; obtain rfl := funext hs
  refine (Path.each (P := fun l r => r = (headOf z g (x.job, M) x.party k).wires l) fun l => ?_).bind fun w hw => ?_
  · simp only [headOf]
    cases M l with
    | none => rfl
    | some m =>
      by_cases c : l = x.party
      · subst c; simp
      · simp only [Option.filter, Option.map, c, ne_eq, not_false_eq_true, decide_true, Option.elim]
        exact Path.map (Path.map (ends_ask _) (mid := (· = _)) (post := (· = _)) fun _ h => by rw [h]) fun _ h => by rw [h]; rfl
  obtain rfl := funext hw
  exact (ends_ask _).bind fun γ h => h ▸ ⟨trivial, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
/-- The wire of dealer `i` to member `j` in its header. -/
def wireOf (z : Seeds p.N π) (g : (x : In p π) → x.Out) (sid : Batch p π) (k : Party p → Party p → Key) (i j : Party p) : Wire p π :=
  ⟨false, (z.link i j).1, k i j + g (.mask false (z.link i j).2 (z.link i j).1 sid i j (g (.kappa (k i j) sid i j))),
    g (.kappa (k i j) sid i j), fun t => (pointsOf' g sid i (k i) t).at j - spread sid.rows (g (.stream (k i j) sid i j)) t⟩
/-- A member accepts the headers of any `T` listed dealers, its own among them, once it unmasks every other dealer's key. -/
theorem passes_with (ok : p.Ok) {sid : Batch p π}
    {D : Finset (Party p)} (hD : ∀ i ∈ D, (sid.2 i).isSome) (hC : ∀ i ∈ D, i ∉ p.C) (hT : p.T ≤ #D) (k : Party p → Party p → Key) {x : Proc p π}
    (hx : x.party ∈ D) (own : x.own = some (headOf z g sid x.party (k x.party)))
    (mine : x.mine = fun t => (pointsOf' g sid x.party (k x.party) t).at x.party) (σ : π.sig.Sig) (ans : Party p → Option (π.kem.CT × Key))
    (unm : ∀ i ∈ D, i ≠ x.party → Ends z g (· = some (k i x.party)) (unmask x sid i (wireOf z g sid k i x.party) (ans i))) :
    let h : Party p → Option (Head p π) := fun i => if i ∈ D then some (headOf z g sid i (k i)) else none
    Ends z g (fun r => r.2.script = some ⟨D, h, []⟩ ∧ (∀ i ∈ D, r.2.points i = fun t => (pointsOf' g sid i (k i) t).at x.party) ∧
      r.2 = { x with keys := r.2.keys, points := r.2.points, script := r.2.script }) (test enc x sid D h (fun _ => some σ) ans) := by
  intro h
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (hD _ hx)
  have wire (i) : (h i).bind (·.wires x.party) = if i ∈ D ∧ i ≠ x.party then (headOf z g sid i (k i)).wires x.party else none := by
    simp only [h]; split_ifs with c1 c2 c2 <;> try rfl
    · obtain rfl : i = x.party := by by_contra e; exact c2 ⟨c1, e⟩
      simp [headOf, Option.filter, hm]
    · exact absurd c2.1 c1
  have wire' (i) (hi : i ∈ D) (ne : i ≠ x.party) : (headOf z g sid i (k i)).wires x.party = some (wireOf z g sid k i x.party) := by
    simp [headOf, wireOf, hm, Option.filter, Ne.symm ne]
  refine (Path.each (P := fun _ r => r) fun i => ?_).bind fun a ha => ?_
  · simp only [h]; split
    · exact ⟨trivial, fun _ h => h (hC i ‹_›)⟩
    · trivial
  rw [if_neg (by simpa using ha)]
  refine (Path.each (P := fun _ r => r) fun i => ?_).bind fun b hb => ?_
  · by_cases c : i ∈ D
    · simp only [h, if_pos c, Option.elim]
      exact (ends_ask _).map fun _ e => by rw [e]; rfl
    · simp only [h, if_neg c, Option.elim]; trivial
  rw [if_neg (by simpa using hb)]
  have oks : ∀ i, (if (h i).isSome then i ∈ D ∧ (sid.2 i).isSome ∧ (((h i).bind (·.wires x.party)).isSome ∨ i = x.party) else i ∉ D) := by
    intro i
    by_cases c : i ∈ D
    · have : (h i).isSome := by simp [h, c]
      rw [if_pos this, wire]
      refine ⟨c, hD i c, ?_⟩
      by_cases e : i = x.party
      · exact .inr e
      · rw [if_pos ⟨c, e⟩, wire' i c e]; exact .inl rfl
    · have : ¬ (h i).isSome := by simp [h, c]
      rw [if_neg this]; exact c
  rw [if_neg (not_not.2 ⟨hx, hT, by simp only [h, if_pos hx, own], oks⟩)]
  refine (Path.each (P := fun i r => r = if i ∈ D ∧ i ≠ x.party then some (k i x.party) else none) fun i => ?_).bind fun ks hk => ?_
  · beta_reduce; rw [wire]; split; swap; · rfl
    rename_i c
    rw [wire' i c.1 c.2]
    exact unm i c.1 c.2
  obtain rfl := funext hk
  rw [if_neg (by
    rintro ⟨i, hi⟩
    obtain ⟨a, w, hw, -⟩ := (mem_filter.1 hi).2
    beta_reduce at a hw; rw [wire] at hw; split at a <;> simp_all)]
  refine (Path.each (P := fun i r => i ∈ D → r = fun t => (pointsOf' g sid i (k i) t).at x.party) fun i => ?_).bind fun pts hp => ?_
  · beta_reduce; rw [wire]
    by_cases c : i ∈ D
    · by_cases e : i = x.party
      · subst e; simp only [if_false, ne_eq, not_true_eq_false, and_false]
        exact fun _ => by rw [if_pos trivial, mine]
      · simp only [if_pos (⟨c, e⟩ : i ∈ D ∧ i ≠ x.party), wire' i c e]
        exact (ends_ask _).map fun _ e' _ => by subst e'; funext t; simp [wireOf]
    · simp only [show ¬ (i ∈ D ∧ i ≠ x.party) from fun d => c d.1, if_false]; exact fun d => absurd d c
  rw [Path.pure_iff, if_pos]
  · exact ⟨rfl, fun i hi => hp i hi, rfl⟩
  refine fun i hi => ⟨by by_cases e : i = x.party <;> simp [hi, e], fun y hy => ?_⟩
  simp only [h, if_pos hi, Option.mem_def, Option.some.injEq] at hy
  subst hy
  rw [hp i hi]
  refine (Engine.Witness.total_at _ _ _).trans (congrArg _ (funext fun t => ?_))
  simp only [trim]; split
  · rename_i d
    have : pointsOf' g sid i (k i) t = 0 := by
      have e : (fun l => spread sid.rows (g (.stream (k i l) sid i l)) t) = fun _ => 0 := funext fun l => by
        unfold spread; rw [if_neg (by omega), if_neg (by omega)]
      unfold pointsOf'; rw [e]; funext k'; simp [through]
    rw [this]
  · rfl
/-- If no link fails, a member accepts the headers of any `T` listed dealers, its own among them. -/
theorem passes (ok : p.Ok) (sound : ∀ i l, π.opens (z.kem l).2 (z.link i l).1 = (z.link i l).2) {sid : Batch p π}
    {D : Finset (Party p)} (hD : ∀ i ∈ D, (sid.2 i).isSome) (hC : ∀ i ∈ D, i ∉ p.C) (hT : p.T ≤ #D) (k : Party p → Party p → Key) {x : Proc p π}
    (hx : x.party ∈ D) (own : x.own = some (headOf z g sid x.party (k x.party))) (clean : x.objected = ∅)
    (mine : x.mine = fun t => (pointsOf' g sid x.party (k x.party) t).at x.party) (σ : π.sig.Sig) :
    let h : Party p → Option (Head p π) := fun i => if i ∈ D then some (headOf z g sid i (k i)) else none
    Ends z g (fun r => r.2.script = some ⟨D, h, []⟩ ∧ (∀ i ∈ D, r.2.points i = fun t => (pointsOf' g sid i (k i) t).at x.party) ∧
      r.2 = { x with keys := r.2.keys, points := r.2.points, script := r.2.script }) (test enc x sid D h (fun _ => some σ) fun _ => none) :=
  passes_with enc ok hD hC hT k hx own mine σ _ fun i _ _ => by
    simp only [wireOf]
    rw [unmask_link _ (by simp [clean]) rfl]
    simp only [unmaskAt, Bool.false_eq_true, if_false]
    refine ⟨trivial, fun K e => (ends_ask _).bind fun _ e' => (ends_ask _).bind fun _ e'' => ?_⟩
    have eK : K = (z.link i x.party).2 := Eq.trans (e (hC _ hx)) (sound ..)
    subst e' e'' eK
    rw [Path.pure_iff, add_sub_cancel_right (k i x.party), if_pos rfl]
/-- The parties in `D` deal on one list, and one of them tests the headers that they sent. -/
def dealAndTest (D : Finset (Party p)) (M : Members p) (e : π.kem.EK × π.kem.DK) (σ : π.sig.Sig) (j : Party p) :
    Code p π (Sent p π × Proc p π) := do
  let x (i : Party p) : Proc p π := ⟨i, .keygen, e, none, 0, 0, none, 0, ∅, fun _ => none, 0, none, false, []⟩
  let r ← each p.N fun i => if i ∈ D then deal enc i (x i) M (fun _ => e.1) (fun _ => some σ) fun _ => none else pure ({}, x i)
  test enc (r j).2 (.keygen, M) D (fun i => if i ∈ D then (r i).1.head else none) (fun _ => some σ) fun _ => none
theorem honest_run (ok : p.Ok) (sound : ∀ i l, π.opens (z.kem l).2 (z.link i l).1 = (z.link i l).2) {D : Finset (Party p)}
    (hC : ∀ i ∈ D, i ∉ p.C) (hT : p.T ≤ #D) (hf : #D ≤ p.T + p.f) (e σ) {j} (hj : j ∈ D) :
    Ends z g (·.2.script.isSome) (dealAndTest enc D (fun i => if i ∈ D then some i else none) e σ j) := by
  have card : #{i | (if i ∈ D then some i.val else none).isSome} = #D := congrArg card (by ext i; by_cases i ∈ D <;> simp [*])
  refine (Path.each (P := fun i r => i ∈ D → r.2.own = some (headOf z g (.keygen, fun i => if i ∈ D then some i else none) i r.2.out) ∧
    r.1.head = r.2.own ∧ r.2.objected = ∅ ∧ r.2.party = i ∧
    r.2.mine = fun t => (pointsOf' g (.keygen, fun i => if i ∈ D then some i else none) i r.2.out t).at i) fun i => ?_).bind fun r hr => ?_
  · split <;> rename_i c
    · exact (deals enc rfl (if_pos c) (card ▸ hT) (card ▸ hf) (fun i hi => hC i (by by_contra d; simp [d] at hi)) _ σ).imp fun _ h _ => ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
    · exact fun d => absurd d c
  · obtain ⟨a, -, b, c, d⟩ := hr j hj
    rw [show (fun i => if i ∈ D then (r i).1.head else none) = fun i => if i ∈ D then some (headOf z g
      (.keygen, fun i => if i ∈ D then some i else none) i (r i).2.out) else none from funext fun i => by
        split <;> rename_i c; exacts [(hr i c).2.1.trans (hr i c).1, rfl]]
    exact (passes enc ok sound (fun i hi => by simp [hi]) hC hT (fun i => (r i).2.out) (c.symm ▸ hj) (by rw [c]; exact a) b
      (by rw [c]; exact d) σ).imp fun _ h => by rw [h.1]; rfl
/-- The run at 3 of 4 with one corrupt party. -/
theorem honest_four {π : Primitives} (enc) {z : Seeds 4 π} {g} (sound : ∀ i l, π.opens (z.kem l).2 (z.link i l).1 = (z.link i l).2) (e σ) :
    Ends (p := Engine.Witness.four) z g (·.2.script.isSome)
      (dealAndTest enc {3}ᶜ (fun i => if i ∈ ({3}ᶜ : Finset (Fin 4)) then some i else none) e σ 0) :=
  honest_run enc Engine.Witness.roomy_four.1 sound (by decide) (by decide) (by decide) e σ (by decide)
/-- On the toy primitives the real service gives these answers. -/
theorem real_answers (z : Seeds p.N (toy True 0)) (g) (x : Service p.N (toy True 0)) (b) :
    Leaves (fun r => Plain z g (.inl x) r.1) (service (Q := Empty) (R := Nil) p.C False False z x b) := by
  have none l c : uniformKey p.C False z l c = none := by simp [uniformKey]
  cases x <;> simp only [service, serveWith, none]
  case verify => split; exacts [fun h => absurd ‹_› h, fun _ => ⟨trivial, False.elim⟩]
  case link => split; exact fun h => absurd ‹_› h; split; exacts [fun _ _ => rfl, fun _ h => absurd h ‹_›]
  case decaps => split; exacts [fun h => absurd ‹_› h, fun _ => rfl]
  all_goals exact lv_mono (lv_true _) fun _ _ => trivial
end Gyre.Keyed.Witness
