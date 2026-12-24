import RobustTables.Witness.BothPlayed
import RobustTables.Witness.BothAccount
import RobustTables.Witness.BothRecords

/-! # Accounts beside the run: three limits of the game

The account of a run does not join its products, so small caps refuse it. Step 4 waits for named values. A check can fail while all accounts are true. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTools (Quad Claim Checks)
open RobustTables.Both (Fns Hid)
open RobustTables.Sworn (Keys)
open Joined Falsely
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Limits

/-- Each value of round 1 has 2,816 products of its own. -/
theorem row_products (b : Name) (j : p.Party) (u : J.R.Sight) (m : J.R.Msg) (x : Fin J.R.most × Fin 256) :
    (onElement b j u m (.inl x)).prods.length = ((X.attempts b).filter fun a => decide (J.R.group a = x.1)).length * 2816 := by
  have key {T T' : Type} (l : List T) (f : T → List T') (n : ℕ) (h : ∀ y, (f y).length = n) : (l.flatMap f).length = l.length * n := by
    induction l with
    | nil => simp
    | cons y l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons]; ring
  exact key _ _ 2816 fun a => by rw [List.length_append, List.length_ofFn, List.length_ofFn]
/-- The rows on a message of round 1. -/
theorem first_products (ok : J.R.Ok) {b a : Name} {j : p.Party} (ha : a ∈ X.attempts b) (hj : j ∈ X.crew b) {u : J.R.Sight} (new : u.said = []) (m : J.R.Msg) :
    256 * 2816 ≤ (((univ.toList.filter fun x => decide (j ∈ (u.frame b x).P)).map (onElement b j u m)).map (·.prods.length)).sum := by
  let f (x : J.R.Pos) := (onElement b j u m x).prods.length
  let P (x : J.R.Pos) : Bool := decide (j ∈ (u.frame b x).P)
  have e : ((univ.toList.filter P).map f).sum = ∑ x ∈ univ.filter (P · = true), f x := by
    rw [← List.sum_toFinset f ((nodup_toList _).filter _)]
    congr 1; ext x; simp
  rw [List.map_map]
  refine le_of_le_of_eq ?_ e.symm
  let ι (c : Fin 256) : J.R.Pos := .inl (J.R.group a, c)
  have inj : Injective ι := fun c c' h => by simpa [ι] using h
  calc 256 * 2816 = ∑ _c : Fin 256, 2816 := by simp
    _ ≤ ∑ c, f (ι c) := sum_le_sum fun c _ => by
        show 2816 ≤ (onElement b j u m (.inl (J.R.group a, c))).prods.length
        rw [row_products]
        exact Nat.le_mul_of_pos_left _ (List.length_pos_of_mem (List.mem_filter.2 ⟨ha, by simp⟩))
    _ = ∑ x ∈ univ.image ι, f x := (sum_image fun c _ c' _ h => inj h).symm
    _ ≤ _ := sum_le_sum_of_subset fun x hx => by
        obtain ⟨c, -, rfl⟩ := mem_image.1 hx
        have w := ((ok.layout b).2 a ha).2.1
        simp [P, ι, Course.Sight.frame, new, w, hj]
/-- Each record holds a message of round 1. -/
def Begun (K : Both.Records J) : Prop := ∀ j b r, K j b = some r → ∃ y ∈ r.said, y.1.said = []
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem Begun.put {K : Both.Records J} (h : Begun K) {j b r} (n : ∃ y ∈ r.said, y.1.said = []) : Begun (update K j (update (K j) b (some r))) := fun l a v e => by
  by_cases c : l = j
  · subst c
    by_cases c' : a = b
    · subst c'; rw [update_self, update_self] at e; cases e; exact n
    · rw [update_self, update_of_ne c'] at e; exact h _ _ _ e
  · rw [update_of_ne c] at e; exact h _ _ _ e
theorem recorded_begun {Q : Type} {A : Q → Type} (E : Ports J C Q A) (B : J.Board) (h : Begun B.records) (x : J.R.Turn C) (r : x.Reply) :
    Leaves Begun (Joint.recorded E B x r) := by
  cases x with
  | start j b x =>
    obtain _ | m := r
    · exact h
    refine Recording.lv_any _ ?_
    rintro (_ | d)
    exacts [h, h.put ⟨_, List.mem_singleton_self _, rfl⟩]
  | reply j b y =>
    obtain _ | m := r
    · exact h
    rw [Joint.recorded]; dsimp only
    cases e : B.records j b with
    | none => exact h
    | some v =>
      refine Recording.lv_any _ ?_
      rintro (_ | a)
      exacts [h, h.put (let ⟨y, k, n⟩ := h j b v e; ⟨y, List.mem_append_left _ k, n⟩)]
  | root j b ρ =>
    obtain _ | m := r
    · exact h
    rw [Joint.recorded]; dsimp only
    cases e : B.records j b with
    | none => exact h
    | some v => refine h.put ?_; exact h j b v e
  | _ => exact h
end Limits
open Limits

/-- **Small caps refuse the account of a run.** Take a batch with an attempt, and a record of a preparer that holds a message of round 1. Its account
has `256 · 2,816` products or more, which pass six levels of 8 blocks. So under a cap of six levels or fewer it is not admitted, and the party gives no account on a first request,
whatever the ports answer. Five levels fold 25,363 products, the cap on the joined account among 25 holders (`JoinedAdmitted`), and 36 attempts need nine levels here. -/
theorem unjoined_refused (ok : J.R.Ok) {b a : Name} {j : p.Party} (ha : a ∈ X.attempts b) (hj : j ∈ X.crew b) (r : J.Record) {y} (hy : y ∈ r.said) (new : y.1.said = [])
    (deep : J.Y.deep ≤ 6) : ¬ Admitted C (onRun b j r) ∧
    (∀ (U : Sets p.Party p.f) (Q : Type) (A : Q → Type) (E : Ports J C Q A) (B : J.Board) (O : J.Oath C), O.proved j (.inr (b, r)) = none →
      proving U E B O j (.inr (b, r)) = pure (none, O)) ∧ 25363 < 8 ^ 5 ∧ 8 ^ 8 < 36 * 256 * 2816 := by
  have no : ¬ Admitted C (onRun b j r) := by
    rintro ⟨valid, -, depth, -⟩
    have len : 256 * 2816 ≤ (onRun b j r .word).products.length := by
      obtain ⟨l, l', e⟩ := List.append_of_mem hy
      have := first_products ok ha hj new y.2
      rw [Rowing.length_products]
      simp only [onRun, e, List.flatMap_append, List.flatMap_cons, List.map_append, List.sum_append, List.map_map, comp_def, List.length_map] at this ⊢
      omega
    generalize onRun b j r = S at valid depth len
    have np : ¬ (S .word).Plain := fun h => by rw [Claim.Plain] at h; rw [h] at len; simp at len
    have hv := (valid .word).2
    rw [if_neg np] at hv
    have hl : (S .word).blocks.length ≤ 6 := (le_sup (f := fun c => (S c).blocks.length) (mem_univ Ring.word)).trans (depth.trans deep)
    have h1 : (S .word).blocks.prod ≤ 8 ^ (S .word).blocks.length := List.prod_le_pow_card _ _ fun x hx => (hv.1 x hx).2
    have h2 : 8 ^ (S .word).blocks.length ≤ 8 ^ 6 := Nat.pow_le_pow_right (by decide) hl
    have h3 := hv.2
    omega
  refine ⟨no, fun U Q A E B O new => ?_, by decide, by decide⟩
  unfold proving
  cases O.fixed with
  | none => rfl
  | some k =>
    simp only [Option.elim, new]
    split_ifs
    · rfl
    · by_cases e : B.records j b = some r <;> simp [stated, e, no, port, lift, Option.filter]
/-- **Under such caps no record of the game is admitted.** At each end of each adversary that starts from the first state, whatever answers its calls, the account on the record of a
preparer of a batch with an attempt is refused under a cap of six levels or fewer. -/
theorem unjoined_never (ok : J.R.Ok) (deep : J.Y.deep ≤ 6) (U : Sets p.Party p.f) (w t N key) {α : Type} (A : J.Player C α) :
    Leaves (fun y => ∀ j b r, y.2.2.1 j b = some r → j ∈ X.crew b → X.attempts b ≠ [] → ¬ Admitted C (onRun b j r))
      (A.serve (host U w t N key) (Both.first J C, fun _ _ => none, {})) :=
  Recording.lv_mono (Recording.lv_stays (B := fun s => Begun s.2.1) (fun x s h => Recording.host_leaves U w t N key (P := fun _ K => Begun K) x s h
    fun y _ B _ r e _ _ => recorded_begun _ B (e ▸ h) y r) A nofun) fun _ h j b r e hj hb =>
      let ⟨_, k, n⟩ := h j b r e; let ⟨_, ha⟩ := List.exists_mem_of_ne_nil _ hb; (unjoined_refused ok ha hj r k n deep).1
/-- **The replies of the honest coordinator are those of `RunCleared`,** on all messages, also on messages that decode outside the values modulo `2^17`. -/
theorem collect_adds (b : Name) (u : J.R.Sight) (K : Finset Name) (m : p.Party → J.R.Msg) (more : u.said.length < Course.Sight.rounds J.R b)
    (hK : K ⊆ (X.attempts b).toFinset) : let y := Run.collect J.R b u.said.length K m; u.Takes b y ∧ Adds b u m y := by
  refine ⟨Run.takes_collect more hK m, ?_⟩
  unfold Run.collect
  split_ifs
  exacts [fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl]
/-- **Step 4 waits for named values.** A holder refuses each summary before the known streams of words are named, and one that lists a run before its offer. Masks, `x₀` and blinds of a
run that is not listed are zero. -/
theorem step_four_waits (U : Sets p.Party p.f) :
    (∀ (Q : Type) (A : Q → Type) (E : Ports J C Q A) (B : J.Board) (O : J.Oath C) l s σ, (B.known = none ∨ ∃ b ∈ s.runs, B.offers b = none) →
      answering U E B O l s σ = pure none) ∧
    ∀ (S : J.Stage C) l b, S.offers b = none → ∀ n m g i s, S.point U l (.mask b n m) = 0 ∧ S.point U l (.last b s) = 0 ∧ S.point U l (.blind b g i s) = 0 := by
  refine ⟨fun Q A E B O l s σ h => ?_, fun S l b h n m g i s => ?_⟩
  · unfold answering
    cases O.fixed with
    | none => rfl
    | some k => exact if_neg fun x => h.elim x.2.1.2.1 fun ⟨b, hb, e⟩ => x.2.1.2.2 b hb e
  · unfold Stage.point
    cases S.known <;> simp [h]
/-- **On a false reply a check fails while all accounts are true.** Under the premises of `false_tally_accounted` on the run, the script ends with a fail of `j`, whose record holds its
entry, and the rows of the account on each stored record of this run are zero on the true points of its party. -/
theorem failed_and_true {U : Sets p.Party p.f} {ε : ℝ} (fine : X.Fine C U.1 ε) (ok : J.Ok C) {key : Key} (hk : KeyTest key.2) (w : Hid J C) (Q : ℕ) (g : Fns J C)
    (t : J.Streams C) (k : Keys J.Y) {b a : Name} {c : Fin 256} {j : p.Party} (flat : J.R.blocks b = none) (free : ∀ i ∈ X.crew b, i ∉ C) (hj : j ∈ X.crew b)
    (ha : a ∈ X.attempts b) (heavy : Weighty (fixedOf w g) b a c) : ∀ y ∈ (run U w Q key g t (opening b j a c) (State.first J C) k).support,
      let r := y.1.1; let s := y.1.2.1; let K := y.1.2.2.1
      r.2 = some False ∧ K j b = some r.1 ∧ r.1.entry ≠ none ∧ ∀ i ρ, K i b = some ρ → ∀ side, Zero U w key g s side i (.inr (b, ρ)) (onRun b i ρ) := by
  intro y hy
  have f := (opening_ends fine ok.course hk flat free hj ha heavy y hy).1
  have kept := ends_kept fine (opening b j a c) (first_kept fine) y hy
  obtain ⟨x, -, e, -⟩ := f.shown
  refine ⟨f.verdict, f.record.1, by rw [e]; nofun, fun i ρ h => ?_⟩
  have known : y.1.2.1.1.2.1.known ≠ none := by
    obtain ⟨-, -, -, G, hG, -⟩ := kept.records i b ρ h
    intro n
    simp [Both.groundOf, n] at hG
  exact (kept_zero fine ok kept known (c := .inr (b, ρ)) (if_pos h)).2

end RobustTables.Witness
