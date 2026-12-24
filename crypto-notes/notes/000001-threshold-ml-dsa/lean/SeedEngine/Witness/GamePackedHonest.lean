import SeedEngine.Witness.GamePacked
import SeedEngine.Proof.Honest
/-! # An honest batch with a bundle

Holders 1 and 2 each input a value in each slot. One bundle carries the two kept products. The premises of the theorem hold, and
an honest batch ends with sharings of both products. -/
noncomputable section
namespace SeedEngine.Witness.Bundle
open Common Finset Function Classical Setting
open Small (Z Dg)
open scoped ENNReal

/-- The owners of the inputs. -/
def owner (b : Bool) : Fin 4 := if b then 2 else 1

/-- The wire of an input. -/
def inWire (b s : Bool) : G.Wire res := wire s (fun U t => if owner b ∈ U.1 then 0 else t (some b, s)) fun e => e (some b, s)

/-- The wire of a kept product. -/
def outWire (s : Bool) : G.Wire res := wire s (fun _ t => t (none, s)) fun e => e (none, s)

/-- Inputs in round 1, and kept products in round 2. -/
@[reducible] def role : Place → G.Role res
  | (some b, s) => .input (owner b) fun o _ => o.priv s
  | (none, s) => .kept univ ⟨[(inWire false s, inWire true s)], []⟩

/-- The rounds. -/
def round (p : Place) : ℕ := if p.1 = none then 2 else 1

/-- The program. -/
abbrev products : G.Program := prog role round fun s => some ⟨outWire s, none, ∅⟩

/-- Each place has its own mask. -/
def masks : G.Matching := ⟨fun t p => t G.plus p, 0, round, 0⟩

/-- The mask of an input. -/
def inMask (h : G.Hand) (b s : Bool) : Z := ∑ U : G.Sets, if owner b ∈ U.1 then 0 else h.t U (some b, s)

theorem owner_ne (b : Bool) : owner b ∉ G.plus.1 := by cases b <;> decide

theorem matched (p : Place) : products.Matched p := by
  obtain ⟨_ | b, s⟩ := p
  exacts [trivial, owner_ne b]

theorem formed (p : Place) : products.Formed p := by
  obtain ⟨_ | b, s⟩ := p
  exacts [trivial, owner_ne b]

theorem truth_input (h : G.Hand) (x e b s) : products.truth h x e (some b, s) = x (owner b) s - inMask h b s := by
  simp [Program.truth, Program.masked, Program.own, Points.at, without, inMask]

theorem truth_kept (h : G.Hand) (x e s) : products.truth h x e (none, s) =
    (inMask h false s + e (some false, s)) * (inMask h true s + e (some true, s)) - ∑ U, h.t U (none, s) := by
  have : ∀ b e, products.wire (inWire b s) none h e = inMask h b s + e (some b, s) := fun _ _ => wire_none ..
  simp [Program.truth, Program.masked, Program.form, Program.linear, Points.at, this, Program.before, round]

theorem run_succ (h : G.Hand) (x named n p) : products.run h x named (n + 1) p =
    if round p = n + 1 then products.truth h x (products.run h x named n) p else products.run h x named n p := by
  simp only [Program.run, if_pos (formed p)]

theorem run_two (h : G.Hand) (x named) (s) : products.run h x named 2 (none, s) = x 1 s * x 2 s - ∑ U, h.t U (none, s) := by
  have one (b) : products.run h x named 1 (some b, s) = x (owner b) s - inMask h b s := by
    rw [run_succ, if_pos (by simp [round]), truth_input]
  rw [run_succ, if_pos (by simp [round]), truth_kept, one, one]
  simp [owner]

theorem run_late (h : G.Hand) (x named s n) : products.run h x named (n + 2) (none, s) = products.run h x named 2 (none, s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← ih, show n + 1 + 2 = n + 2 + 1 from rfl, run_succ, if_neg (by simp [round])]

/-- The output holds the product. -/
theorem out_value (h : G.Hand) (x named s n) :
    products.wire (outWire s) none h (products.run h x named (n + 2)) = x 1 s * x 2 s := by
  rw [outWire, wire_none, run_late, run_two, add_sub_cancel]

theorem sum_split {f f' : G.Sets → Z} (k : ∀ U, U ≠ G.plus → f U = f' U) : ∑ U, f U = ∑ U, f' U ↔ f G.plus = f' G.plus := by
  rw [← add_sum_erase _ _ (mem_univ G.plus), ← add_sum_erase _ f' (mem_univ G.plus),
    sum_congr rfl fun U hU => k U (ne_of_mem_erase hU), add_left_inj]

theorem inMask_iff {h h' : G.Hand} (k : known h.t = known h'.t) (b s) :
    inMask h b s = inMask h' b s ↔ h.t G.plus (some b, s) = h'.t G.plus (some b, s) := by
  rw [inMask, inMask, sum_split fun U hU => by rw [known_eq k hU], if_neg (owner_ne b), if_neg (owner_ne b)]

theorem sealed : products.Sealed := fun ⟨a, _⟩ => by cases a <;> trivial

/-- **The rules hold,** with the rule on spare parties. -/
theorem good : products.Good masks (profile products) := by
  refine ⟨shape (n := 2) (fun _ => rfl) (fun p => ?_) (fun o u k => by cases k; rfl) fun s => ⟨_, .inl rfl, ?_⟩,
    separates fun _ _ => ⟨nofun, fun _ => nofun⟩, fun _ _ _ c => c.elim, fun t => ?_, fun h h' x e p _ k _ _ low => ?_,
    ⟨fun h h' _ k => ?_, fun _ _ => sealed⟩, fun h h' x named r _ k _ => ?_, fun k => absurd sealed k, fun k => absurd k not_linked⟩
  · obtain ⟨_ | b, s⟩ := p
    · refine ⟨⟨one_le_two, ⟨Subset.refl _, by simp, fun _ => by simp⟩, ⟨fun t ht => ?_, nofun⟩, .odd (), rfl⟩, le_rfl⟩
      obtain rfl := List.mem_singleton.1 ht
      exact ⟨placed _, placed _, rfl⟩
    · exact ⟨⟨le_rfl, mem_univ _⟩, one_le_two⟩
  · exact ⟨fun t ht => by obtain rfl := List.mem_singleton.1 ht; exact ⟨rfl, rfl, rfl⟩, nofun⟩
  · exact ⟨fun a _ k => funext fun p => by simpa [masks, pick] using k p (matched p),
      fun m => ⟨m, rfl, fun _ _ => by simp [masks, pick]⟩⟩
  · obtain ⟨_ | b, s⟩ := p
    · have : ∀ b, inMask h b s = inMask h' b s := fun b => (inMask_iff k.1 b s).2 (low _ (matched _) (by simp [masks, round]))
      rw [truth_kept, truth_kept, this, this, sub_right_inj, sum_split fun U hU => by rw [known_eq k.1 hU]]
      rfl
    · rw [truth_input, truth_input, sub_right_inj, inMask_iff k.1]
      rfl
  · refine ⟨fun _ _ _ _ ⟨a, _⟩ ⟨_, _, k⟩ => ?_, fun _ _ ⟨a, _⟩ _ _ _ _ k => ?_, fun _ _ _ _ ⟨a, _⟩ => ?_,
      fun ⟨a, _⟩ _ _ _ _ _ k => ?_, fun _ => rfl⟩ <;> cases a <;> first | rfl | cases k
  · refine fun _ => ⟨fun ⟨a, _⟩ _ => ⟨fun ⟨_, _, k⟩ => ?_, ?_⟩, fun d => ⟨fun c => c.elim, funext fun ι => ι.2.elim, fun _ => rfl,
      fun _ s o u k => ?_⟩⟩
    · cases a <;> cases k
    · cases a <;> rfl
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' d
      cases k
      exact (out_value ..).trans (out_value ..).symm

/-- The plan with any known streams and private values. -/
def plan (known : G.Table) (x : Fin 4 → Bool → Z) : G.Plan where
  prog := products
  known := known
  lasting _ l := l.elim
  priv := x
  salt _ := default
  name ν := ν
  source _ c := c.elim
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ m p := m (.prog p)
  lead := 0
  back _ _ t := t

theorem plan_fits (known x) : (plan known x).Fits (profile products) where
  parse _ _ := rfl
  fresh _ c := c.elim
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read r m _ _ := fun ⟨k, _⟩ => congrArg some (funext fun y => by
    cases y with
    | prog p => rfl
    | nbit j t _ => exact t.2.elim0
    | note j t => exact t.2.elim0
    | kbit j t _ => exact t.2.elim0
    | part j i => exact i.elim0
    | level c i _ => exact i.elim0
    | coin b =>
      rw [← k]
      exact (if_neg fun c => c.2.1 (c.1.symm.trans (if_neg Finset.not_nonempty_empty))).symm
    | opened c s =>
      rw [← k]
      exact (if_neg fun c => c.2.1 (c.1.symm.trans (if_neg fun f => f rfl))).symm
    | bundle b =>
      rw [← k]
      exact (if_neg fun c => c.2.2.1 ⟨b, rfl⟩).symm)
  back p b k τ := by
    obtain ⟨a, s⟩ := p
    obtain rfl : a = none := by simpa [plan] using k
    show products.joined b _ s = _
    unfold Program.joined
    refine (sum_eq_single_of_mem (none, s) ?_ fun (p : Place) h ne => absurd ?_ ne).trans rfl
    · simp only [mem_filter, mem_univ, true_and]; exact ⟨rfl, trivial⟩
    · simp only [mem_filter, mem_univ, true_and] at h
      exact Prod.ext (by simpa [plan] using h.1) h.2

theorem not_refused (known x t a) : ¬ (plan known x).Refused t a := by
  rintro (⟨_, _, _, _, k⟩ | ⟨_, k, _⟩)
  exacts [k trivial, Finset.not_nonempty_empty k]

/-- **The premises can be met with a bundle.** Both products are packed, and the bundle is sent in round 2. -/
theorem premises : G.Ok ∧ (profile products).Ok (fun _ => masks) ∧ (∀ s, products.Bundled (.prog (none, s))) ∧
    products.when (.bundle ()) = 2 :=
  ⟨ok, profile_ok good, fun _ => ⟨_, rfl, .inl ⟨_, _, rfl⟩, rfl⟩, when_bundle fun _ => rfl⟩

/-- **An honest batch with a bundle passes.** All honest holders get a result, and their points of the output in each slot share
the product of the private values of holders 1 and 2 with degree 1. -/
theorem honest_products (known hid : G.Table) (x : Fin 4 → Bool → Z) :
    ∀ r ∈ (lawWith (real (profile products)).answer ((plan known x).run (profile products))
      (Real.first hid, fun _ => none)).support, ∀ s, ∃ y : Fin 4 → Z,
      spotsQ.points.Shares (spotsQ.slots.a s) Set.univ 1 y (x 1 s * x 2 s) ∧
      ∀ j ≠ 0, ((r.1.2.2 j).bind fun o => (o.held () s).map (·.point)) = some (y j) := by
  have := Proof.Honest.passes G ok _ _ (plan known x) good (plan_fits known x) hid
  rw [show (plan known x).prog.nodeChance = 0 by simp [Program.nodeChance, plan], nonpos_iff_eq_zero,
    mean_ind_eq_zero] at this
  intro r hr s
  obtain ⟨-, -, g, y, sh, out⟩ := (not_not.1 (this r hr)).resolve_right (not_refused _ _ _ _)
  refine ⟨y () s, out_value _ x _ s 0 ▸ sh () s _ rfl, fun j hj => ?_⟩
  rw [out j ⟨mem_univ j, by simpa using hj⟩]
  rfl

end SeedEngine.Witness.Bundle
