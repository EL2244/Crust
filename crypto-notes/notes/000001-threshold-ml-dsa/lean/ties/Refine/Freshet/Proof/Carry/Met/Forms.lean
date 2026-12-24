import Refine.Freshet.Statement.Prepare.Relay
import Refine.Freshet.Proof.Bridge.Records
/-! # The shape that each state keeps, and the digest of the table at a vouch -/
noncomputable section
namespace Refine.Freshet.Whole.Met
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label byteList)
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Laying (bind_ok bytesG_length vouch_ok keys_length)

/-! ## Shapes -/

theorem shape_eq (ok : Y.Ok) (κ : Fin Y.U) : let sh := shapeOf (Y.sh κ); sh.views = Y.K * Y.row.L ∧ sh.span = Y.row.L ∧ sh.keys = Y.K := by
  have e := (ok.shapes κ).2.1
  have v : (shapeOf (Y.sh κ)).views = Y.K * Y.row.L := congrArg Shape.views e
  have s : (shapeOf (Y.sh κ)).span = Y.row.L := congrArg Shape.span e
  refine ⟨v, s, ?_⟩
  have := ok.keys.2
  rw [Shape.keys, v, s]
  exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul]; omega)
/-- The place that the terms of a session give to a message is the view of the model. -/
theorem view_eq (ok : Y.Ok) {κ : Fin Y.U} {keys M : Bytes} {v p : ℕ} (hv : ((shapeOf (Y.sh κ)).terms keys).viewOf M = .ok v)
    (hp : ((shapeOf (Y.sh κ)).terms keys).place v = .ok p) : Y.view M = p := by
  have h : ∃ e : Fin Y.U × ℕ, let τ := (shapeOf (Y.sh e.1)).terms []; τ.viewOf M >>= τ.place = .ok e.2 :=
    ⟨(κ, p), (congrArg (· >>= _) hv).trans hp⟩
  rw [Setting.view, dif_pos h]
  obtain ⟨v', hv', hp'⟩ := bind_ok h.choose_spec
  generalize h.choose = e at hv' hp' ⊢
  have read {τ : Terms} {v} (h : τ.viewOf M = .ok v) : cut M 9 M[8]!.val = τ.note ∧ v = numberAt M 0 8 := by
    unfold Terms.viewOf at h
    split at h <;> cases h
    rename_i c
    simp only [not_or, not_not] at c
    exact ⟨c.2.1 ▸ c.2.2, rfl⟩
  have place {τ : Terms} {v p} (h : τ.place v = .ok p) : p = v - τ.first := by
    unfold Terms.place at h
    split at h <;> cases h
    rfl
  rw [place hp, place hp', (read hv).2, (read hv').2]
  exact congrArg (_ - ·) ((ok.shapes κ).2.2 _ ((read hv').1.symm.trans (read hv).1))

variable (κ : Fin Y.U)
/-- A plan names f + 1 makers and one sum for each key, and its digest has 64 bytes. -/
def Planned (π : Plan) (d : Bytes) : Prop := π.makers.length = Y.s.f + 1 ∧ π.sums.length = Y.K ∧ d.length = 64
/-- The state has the shape of session κ. -/
def Formed : Local → Prop := let sh := shapeOf (Y.sh κ); fun
  | .joined x => x.session.shape = sh | .dealt x => x.session.shape = sh | .checked x => x.session.shape = sh
  | .echoed x => x.session.shape = sh | .spared x => x.earlier.session.shape = sh
  | .planned x => x.earlier.earlier.session.shape = sh ∧ Planned (Y := Y) x.plan x.digest
  | .opened x => x.session.shape = sh ∧ Planned (Y := Y) x.plan x.digest
  | .voter τ _ => ∃ keys, τ.terms = sh.terms keys
  | _ => True
variable {κ}
theorem next_fst {α : Type} {P : Local → Prop} {p : Local} {r : Except Spec.Abort α} {f} (hp : P p) (hf : ∀ y, r = .ok y → P (f y).1) :
    P (next p r f).1 := by
  cases r with
  | error => exact hp
  | ok y => exact hf y rfl
theorem spares_earlier {O g} {x : DealEchoed} {tags y} (h : x.spares O g tags = .ok y) : y.1.earlier = x := by
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h; rfl
/-- The table of a vouch has the terms of the session, and its digest is that of its bytes. -/
theorem table_read (ok : Y.Ok) {O : Oracles} {g : Group} (hg : g.s = Y.s) {plan keys entries : Bytes} {base : List ℕ} {T : Table}
    (hp : plan.length = 64) (hk : keys.length = 1952 * Y.K) (h : tableFrom O g (shapeOf (Y.sh κ)) plan keys base entries = .ok T) :
    T.terms = (shapeOf (Y.sh κ)).terms keys ∧
      T.tab = bytesG O "freshet/table" (le 1 Y.s.n ++ (plan ++ ((shapeOf (Y.sh κ)).terms keys).bytes ++ byteList base ++ entries)) 64 := by
  obtain ⟨⟨k, kc⟩, n1, n2, -⟩ := (ok.shapes κ).1
  have ks := (shape_eq ok κ).2.2
  generalize shapeOf (Y.sh κ) = sh at *
  have count : (sh.terms keys).count = sh.keys := by simp [Terms.count, Shape.terms, hk, ks]
  have good : (sh.terms keys).Ok Y.s := ⟨List.length_pos_iff.2 n1, n2, by
    rw [count]; exact kc.trans (congrArg _ (keyCount_ok kc).2.2.2.2.1), by rw [count, ks]; exact hk⟩
  have rd := readTerms_bytes good ok.size plan (byteList base ++ entries)
  rw [tableFrom, readTable, hg] at h
  rw [hp, ← List.append_assoc] at rd
  obtain ⟨y, e, h⟩ := bind_ok h
  cases rd.symm.trans e
  dsimp only at h
  split_ifs at h
  cases h
  exact ⟨rfl, rfl⟩
theorem step_formed (ok : Y.Ok) (O : Oracles) {g : Group} (hg : g.s = Y.s) (me seed lasting) {x : Local} (c : Ask) (h : Formed κ x) :
    Formed κ (step O g (shapeOf (Y.sh κ)) me seed lasting x c).1 := by
  unfold step
  split
  · exact next_fst trivial fun _ _ => trivial
  · refine next_fst trivial fun y e => ?_
    unfold Greeted.join at e
    split_ifs at e
    cases e; rfl
  · refine next_fst trivial fun y e => ?_
    obtain ⟨d, e₁, e⟩ := bind_ok e
    obtain ⟨_, -, e₁⟩ := bind_ok e₁
    obtain ⟨_, -, e₁⟩ := bind_ok e₁
    cases e₁
    obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨_, -, e⟩ := bind_ok e
    split at e <;> cases e
    exact h
  · refine next_fst h fun y e => ?_
    obtain ⟨_, -, e⟩ := bind_ok e
    split_ifs at e
    · split at e <;> cases e <;> exact h
    · cases e; exact h
  · exact h
  · refine next_fst trivial fun y e => ?_
    obtain ⟨_, -, e⟩ := bind_ok e
    split at e
    · cases e
    dsimp only at e
    split at e <;> cases e
    exact h
  · exact next_fst trivial fun y e => (congrArg (fun x : DealEchoed => x.session.shape) (spares_earlier e)).trans h
  · exact next_fst h fun _ _ => h
  · refine next_fst trivial fun y e => ?_
    obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨π, r, e⟩ := bind_ok e
    cases e
    refine ⟨h, ?_⟩
    unfold readPlan at r
    dsimp only at r
    split_ifs at r with c₁ c₂
    cases r
    refine ⟨?_, ?_, bytesG_length ..⟩
    · simp only [Refine.RangeKeys.Spec.numbers, cut, List.length_map, List.length_take, List.length_drop, ← hg]; omega
    · rw [List.length_map, List.length_range, show Session.shape _ = _ from h, (shape_eq ok κ).2.2]
  · refine next_fst trivial fun y e => ?_
    obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨_, -, e⟩ := bind_ok e
    cases e; exact h
  · refine next_fst trivial fun y e => ?_
    obtain ⟨z, e, e'⟩ := bind_ok e
    obtain ⟨keys, -, -, k, t, -⟩ := vouch_ok e
    obtain rfl : z = y.1 := by revert e'; cases load z.table z.holding <;> intro e' <;> cases e'; rfl
    rw [h.1] at t
    exact ⟨keys, (table_read ok hg h.2.2.2 (h.2.2.1 ▸ keys_length k) t).1⟩
  · exact next_fst h fun _ _ => h
  · exact next_fst h fun _ _ => h
  · exact next_fst h fun _ _ => h
  · exact h

/-! ## The oracles of a vouch -/

omit [Lock] in
theorem marked_at {O : Oracles} {k : Mark} {s : String} {x : Bytes} (hs : ∀ s', label s' = label s → (k s' x).isSome → s' = s) :
    (marked O k).g (label s) x = ((k s x).elim (O.g (label s) x) fun e => (e.1[·]!)) ∧
    (marked O k).gq (label s) x = ((k s x).elim (O.gq (label s) x) fun e => (fix 64 e.1, fun i => e.2[i.val]!)) := by
  have : (if h : ∃ s', label s' = label s ∧ (k s' x).isSome then k h.choose x else none) = k s x := by
    split
    · rename_i h; rw [hs _ h.choose_spec.1 h.choose_spec.2]
    · rename_i h; exact (Option.not_isSome_iff_eq_none.1 fun c => h ⟨s, rfl, c⟩).symm
  simp only [marked, this, and_self]
theorem pad_label {k pads s x} (h : (padMark (Y := Y) k pads s x).isSome) : s = "freshet/column" := by
  simp only [padMark, Mark.any, List.findSome?_isSome_iff, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨_, ⟨_, -, _, -, rfl⟩, h⟩ := h
  unfold Mark.on at h
  split at h
  · rename_i c; exact c.1
  · cases h
variable {a : Rho × Mat} {T : Y.Table} {sid own : Bytes} {pd : Dig} {k : Mark}
theorem form_label {z s x} (h : form κ sid own pd z = some (s, x)) : s ∈ ["freshet/commit", "freshet/draw", "freshet/table",
    "freshet/digest", "freshet/multipliers", "freshet/tag", "freshet/check", "freshet/key", "freshet/salt", "freshet/pad"] := by
  unfold form at h
  split at h <;> (try split_ifs at h) <;> cases h <;> simp
theorem tabled_at (hk : ∀ s x, (k s x).isSome → s = "freshet/column") {s : String} (hs : s = "freshet/commit" ∨ s = "freshet/table")
    (x : Bytes) : let y := if h : ∃ z, form κ sid own pd z = some (s, x) then some (shown h.choose (T h.choose)) else none
    (tabled a T κ sid own pd k).g (label s) x = (y.elim ((based Y a).g (label s) x) fun e => (e.1[·]!)) ∧
    (tabled a T κ sid own pd k).gq (label s) x = (y.elim ((based Y a).gq (label s) x) fun e => (fix 64 e.1, fun i => e.2[i.val]!)) := by
  intro y
  have off : k s x = none := Option.not_isSome_iff_eq_none.1 fun c => by rcases hs with rfl | rfl <;> exact absurd (hk _ _ c) (by decide)
  have := marked_at (O := based Y a) (s := s) (x := x)
    (k := k.or fun s x => if h : ∃ z, form κ sid own pd z = some (s, x) then some (shown h.choose (T h.choose)) else none) fun s' e c => by
      rw [Mark.or, Option.isSome_or, Bool.or_eq_true] at c
      rcases c with c | c
      · cases hk _ _ c
        rcases hs with rfl | rfl <;> exact absurd e (by decide)
      · split at c
        · rename_i h
          have := form_label h.choose_spec
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases hs with rfl | rfl <;> rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | rfl | exact absurd e (by decide)
        · cases c
  simp only [Mark.or, off, Option.none_or] at this
  exact this
/-- The digest of a table is the answer at its point. -/
theorem tabled_table (hk : ∀ s x, (k s x).isSome → s = "freshet/column") (tb : Bytes) :
    bytesG (tabled a T κ sid own pd k) "freshet/table" (le 1 Y.s.n ++ tb) 64 =
      .ofFn (T (.g (.table (.ofFn pd ++ tb) (Y.G.ents κ (entriesIn Y tb)))) : Dig) := by
  have sole (z) (h : form κ sid own pd z = some ("freshet/table", le 1 Y.s.n ++ tb)) :
      z = .g (.table (.ofFn pd ++ tb) (Y.G.ents κ (entriesIn Y tb))) := by
    unfold form at h
    split at h <;> (try split_ifs at h with c) <;> simp only [Option.some.injEq, Prod.mk.injEq, List.append_cancel_left_eq, reduceCtorEq] at h <;>
      first | exact absurd h.1 (by decide) | skip
    rw [c.2, h.2, ← h.2, ← c.1, List.take_append_drop]
  have h : ∃ z, form κ sid own pd z = some ("freshet/table", le 1 Y.s.n ++ tb) :=
    ⟨.g (.table (.ofFn pd ++ tb) (Y.G.ents κ (entriesIn Y tb))), by
      have d : (List.ofFn pd ++ tb).drop 64 = tb := List.drop_left' List.length_ofFn
      simp only [form, d]; exact if_pos ⟨List.take_left' List.length_ofFn, rfl⟩⟩
  rw [bytesG, (tabled_at hk (.inr rfl) _).1, dif_pos h]
  have e := sole _ h.choose_spec
  generalize h.choose = z at e
  subst e
  refine congrArg List.ofFn (funext fun i => ?_)
  show (List.ofFn (n := 64) _)[i.val]! = _
  rw [getElem!_pos _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]
/-- Commitments read only the points of commitments. -/
theorem tabled_commit {T' : Y.Table} {pd' : Dig} {k' : Mark} (hk : ∀ s x, (k s x).isSome → s = "freshet/column")
    (hk' : ∀ s x, (k' s x).isSome → s = "freshet/column") (hT : ∀ e op, T (.commit e op) = T' (.commit e op)) (sid' i b op) :
    commit (tabled a T κ sid own pd k) sid' i b op = commit (tabled a T' κ sid own pd' k') sid' i b op := by
  have key (x : Bytes) : (fun z => form κ sid own pd z = some ("freshet/commit", x)) =
      fun z => form κ sid own pd' z = some ("freshet/commit", x) := funext fun z => by
    unfold form
    split <;> first | rfl | skip
    simp
  have sole {pd x z} (h : form κ sid own pd z = some ("freshet/commit", x)) : T z = T' z := by
    unfold form at h
    split at h <;> (try split_ifs at h) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      first | exact absurd h.1 (by decide) | exact hT _ _
  have pick {P P' : Point Y.G → Prop} (e : P = P') (h : ∀ z, P z → T z = T' z) :
      (if h : ∃ z, P z then some (shown h.choose (T h.choose)) else none) =
        if h : ∃ z, P' z then some (shown h.choose (T' h.choose)) else none := by
    subst e
    split
    · rename_i c; rw [h _ c.choose_spec]
    · rfl
  rw [commit, commit, (tabled_at hk (.inl rfl) _).2, (tabled_at hk' (.inl rfl) _).2, pick (key _) fun _ => sole]

end Refine.Freshet.Whole.Met
