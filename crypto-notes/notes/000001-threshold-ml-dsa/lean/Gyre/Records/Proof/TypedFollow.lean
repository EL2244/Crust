import Gyre.Records.Proof.TypedTail
import Gyre.Records.Proof.TypedRouteTools
import Gyre.Engine.Proof.Formed
/-! # From single moves to whole runs

If each move keeps the relation, then so does each run of an adversary, and a win against the parties with typed inputs is a win of
the extractor in the game below. -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal

section Lists
variable {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
theorem twin_of_left (h : List.Forall₂ R l l') {a} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => cases ha
  | cons r _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, r⟩
    · exact (ih ha).imp fun _ k => ⟨List.mem_cons_of_mem _ k.1, k.2⟩
theorem twin_of_right (h : List.Forall₂ R l l') {b} (hb : b ∈ l') : ∃ a ∈ l, R a b :=
  twin_of_left (R := flip R) h.flip hb
end Lists

variable {p : Setup} {α : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {u : Book p.N π × Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare}

/-! ## The rule for winning -/
theorem fit_com {a : Label p π.bare} (h : a.bare.Fit) : a.record.com.Fit := by cases a; exacts [h, h.2]
theorem fit_root {a : Label p π.bare} (h : a.bare.Fit) : a.root.bare.Fit := by
  induction a with
  | born => exact h
  | moved old _ _ _ _ ih => exact ih h.1
theorem Rel.label_inj (h : Rel mat Γ H E g z enc enc₀ s u d t b₀) {e e' a} (k : u.2.1.label e = some a) (k' : u.2.1.label e' = some a) : e = e' :=
  h.good.wf.inj _ _ (.label a) trivial (label_get.1 k) (label_get.1 k')
/-- A process below that has echoed a message has a twin above, which signs under the same name and is backed. -/
theorem Rel.echoed (h : Rel mat Γ H E g z enc enc₀ s u d t b₀) {y a w B n M V m} (hy : y ∈ t.procs) (job : y.job = .sign a w B n)
    (members : y.members.map (·.1) = some M) (said : .vouch (Script.push V (.message m)) ∈ y.said) :
    (t.stored y.party a).isSome ∧ ∃ x : Proc p π, x.party = y.party ∧ x.party ∈ a.record.com.members ∧ x.duty.who.com = a.record.com ∧
      u.2.1.record x.duty.committee = some (a.purpose, a.record) ∧ (x.duty.key.1, x.duty.key.2.1) = a.bare.key ∧
      (x.duty.job matches .sign ..) ∧ Backed s.approved x m := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hy
  have lt : n < s.procs.length := h.length.1 ▸ (List.getElem?_eq_some_iff.1 hn).1
  obtain ⟨y', f, hy', -, T, share⟩ := h.procs n _ (List.getElem?_eq_getElem lt)
  obtain rfl : y = y' := Option.some.inj (hn.symm.trans hy')
  rcases hb : s.procs[n].batch with _ | B'
  · simp [(T.idle hb).1] at members
  obtain ⟨b, J⟩ := T.joined B' hb
  obtain ⟨_, -, -, backed⟩ := twin_of_right J.said said
  have D := T.duty
  have com := T.com
  rw [job] at D com
  refine ⟨by simp only [shareOf, job] at share; exact Option.isSome_iff_exists.2 ⟨_, share⟩, _, T.party.1.symm, ?_, com.symm, D.who.2.1,
    (D.key a rfl).1, ?_, backed V m rfl⟩
  · rw [show a.record.com = _ from com]; exact T.member.1
  · have := D.job
    rcases e : s.procs[n].duty.job with _ | _ | _ <;> rw [e] at this
    · obtain ⟨_, _, q⟩ := this; cases q
    · obtain ⟨_, _, _, -, q⟩ := this; cases q
/-- An excuse below gives an excuse above. -/
theorem Rel.excused (h : Rel mat Γ H E g z enc enc₀ s u d t b₀) {a root m} (hr : u.2.1.label root = some a) (e : t.Excused a m) :
    s.Excused root m := by
  obtain ⟨name, w, B, n, M, V, top, ok, fit, e⟩ := e
  have few : #(p.C ∩ name.record.com.members) < name.record.com.T :=
    lt_of_le_of_lt (fit_com fit) (lt_of_lt_of_le (by omega) ok.2.1)
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.pos_of_lt_add_right (few.trans_le e))
  obtain ⟨y, hy, -, job, members, said⟩ := (mem_filter.1 hj).2
  obtain ⟨a₀, mem⟩ := Option.isSome_iff_exists.1 (Option.isSome_map.symm.trans (h.echoed hy job members said).1)
  obtain ⟨k, hk, -, -, key, -, names, up, same, -⟩ := twin_of_right h.disk (List.mem_of_find?_eq_some mem)
  have named : a₀.2.1 = name := by have := List.find?_some mem; exact (of_decide_eq_true this).2
  rw [named] at key names up same
  refine ⟨k, hk, h.label_inj (top ▸ up) hr, same.2 fit, ?_⟩
  rw [← names.2.2.1]
  by_contra short
  refine short (e.trans (Nat.add_le_add_left (card_le_card fun j hj => ?_) _))
  obtain ⟨y, hy, rfl, job, members, said⟩ := (mem_filter.1 hj).2
  obtain ⟨-, x, party, member, com, rec, key', sign, backed⟩ := h.echoed hy job members said
  have := backed sign
  rw [h.good.wf.inj _ _ (.record _ _) trivial (record_get.1 rec) (record_get.1 names.2.1), key', ← key, com] at this
  exact mem_filter.2 ⟨party ▸ member, party ▸ this.resolve_right short⟩
/-- No more keys are born below. -/
theorem Rel.born_le (h : Rel mat Γ H E g z enc enc₀ s u d t b₀) : t.born.length ≤ s.born.length := by
  rw [← List.length_map u.2.1.batch, ← List.length_map (as := t.born) some]
  refine (List.subperm_of_subset ((Engine.nodup_eraseDups _).map (Option.some_injective _)) fun M hM => ?_).length_le
  simp only [State.born, Records.State.born, List.mem_eraseDups, List.mem_filterMap, List.mem_reverse, List.mem_map] at hM ⊢
  obtain ⟨a, ⟨⟨⟨job₀, M₀⟩, W, k₀⟩, mem, e⟩, rfl⟩ := hM
  obtain ⟨⟨job, sid, V, k, root, br⟩, mem', hj, hb, -⟩ := twin_of_right h.first mem
  cases job₀ <;> simp only [Option.some.injEq, reduceCtorEq] at e
  subst e
  cases job
  · exact ⟨sid, ⟨_, mem', rfl⟩, hb⟩
  · obtain ⟨_, _, -, e⟩ := hj; cases e
  · obtain ⟨_, _, _, -, e⟩ := hj; cases e
theorem Rel.attempts (h : Rel mat Γ H E g z enc enc₀ s u d t b₀) : t.first.map (·.2.2) = s.first.map (·.count) := by
  have := h.first
  generalize s.first = l, t.first = l' at this
  induction this with
  | nil => rfl
  | cons r _ ih => rw [List.map_cons, List.map_cons, ih, r.2.2.2.1]
/-- A win against the parties with typed inputs is a win below, under the label that the name means. -/
theorem Rel.won (h : Rel mat Γ H E g z enc enc₀ s u d t b₀) {NG N : ℕ} {y : Digest × Bytes × Sig} (a₀ : Label p π.bare)
    (w : Won H E NG N y s) : WonBelow H E NG N ((d.core.label y.1).getD a₀, y.2) t := by
  obtain ⟨k, hk, acc, fit, safe, free, born, count⟩ := w
  obtain ⟨⟨i, a, s1⟩, mem, -, label, key, -, -, root, same, -⟩ := twin_of_left h.disk (List.mem_of_find?_eq_some hk)
  have name : k.1.name = y.1 := by simpa using List.find?_some hk
  simp only [name] at label key root same
  rw [h.core, label]
  refine ⟨by simpa only [Option.getD_some, ← key] using acc, ⟨i, ?_⟩, same.1 fit, ⟨fit_root (same.1 fit), fun x hx old R n e top fo => ?_⟩,
    fun e => free (h.excused root e), h.born_le.trans born, h.attempts ▸ count⟩
  · simp only [Records.State.stored, Option.isSome_map, List.find?_isSome]
    exact ⟨_, mem, by simp⟩
  · obtain ⟨x', mem', -, -, -, -, q⟩ := twin_of_right h.first hx
    obtain ⟨q₁, q₂⟩ := q old R n e
    by_contra unfit
    exact safe x' mem' (h.label_inj (top ▸ q₁) root) (q₂.2 ⟨fo, unfit⟩)

/-! ## Runs -/
/-- A call of the oracle by the adversary keeps the relation. -/
theorem alike_ask (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s u d t b₀) (x : In p π) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (answer enc mat Γ H E z.public (.inl x) s) u) (law2 Γ H E g z enc₀ (respond z' enc mat Γ H E (.inl x)) d (t, b₀)) := by
  obtain ⟨b, r⟩ := u
  by_cases hx : ∀ n i j e, x ≠ .nonce n i j e
  · have calm : Calm false (ask x) := calm_ask hx
    have e1 : answer enc mat Γ H E z.public (.inl x) s = (·, s) <$> ask x := by cases x <;> first | rfl | exact absurd rfl (hx _ _ _ _)
    have e2 : respond z' enc mat Γ H E (.inl x) = own z' mat Γ H E (ask x) := by cases x <;> first | rfl | exact absurd rfl (hx _ _ _ _)
    rw [e1, e2, law1_calm (calm.map _), ev_map, law2_own F calm h.books h.core]
    exact alike_pure fun nb => ⟨rfl, h.ev F calm nb⟩
  · simp only [not_forall, not_not] at hx
    obtain ⟨n, i, j, e, rfl⟩ := hx
    exact Coupled.pure (.inr ⟨rfl, h⟩)
/-- Each run of an adversary keeps the relation. -/
theorem alike_run (F : Fine Γ z z' enc enc₀) (moves : ∀ mv, Mirrors mat Γ H E g z z' enc enc₀ mv) (A : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α) (h : Rel mat Γ H E g z enc enc₀ s u d t b₀) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (A.serve (answer enc mat Γ H E z.public) s) u)
      (lawWith (host2 Γ H E enc₀ g z) (A.serve (respond z' enc mat Γ H E) d) (t, b₀)) := by
  induction A generalizing s u d t b₀ with
  | ret a => exact Coupled.pure (.inr ⟨rfl, h⟩)
  | draw l k ih =>
    have := (Coupled.refl l).bind (Rel₂ := Alike mat Γ H E g z enc enc₀) (f := fun v => law1 mat Γ H E g z ((k v).serve (answer enc mat Γ H E z.public) s) u)
      (f' := fun v => lawWith (host2 Γ H E enc₀ g z) ((k v).serve (respond z' enc mat Γ H E) d) (t, b₀)) fun v _ e => by subst e; exact ih v h
    rwa [one_mul, add_zero] at this
  | ask x k ih =>
    have step : Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (answer enc mat Γ H E z.public x s) u) (law2 Γ H E g z enc₀ (respond z' enc mat Γ H E x) d (t, b₀)) := by
      rcases x with x | mv
      · exact alike_ask F h x
      · exact moves mv s u d t b₀ h
    rw [← add_zero (0 : ℝ≥0∞)]
    refine coupled_seq step ?_
    rintro ⟨⟨v, s'⟩, b, r⟩ ⟨⟨v', d'⟩, t', b₀'⟩ (bad | ⟨e, rel⟩)
    · exact bad_alike F bad _ _
    · obtain rfl : v = v' := e
      exact ih v rel
theorem rel_empty (hc : Countable π.sig.PK) : Rel mat Γ H E g z enc enc₀ ⟨[], [], [], [], []⟩ (.empty, Rec.empty) ⟨⟨[], [], []⟩, .empty, [], [], []⟩ ⟨[], [], [], []⟩ enrolled :=
  ⟨rfl, ⟨wf_empty, nofun, nofun, nofun, hc⟩, ⟨rfl, rfl, ⟨rfl, rfl⟩, fun _ h => if_pos h, nofun⟩, ⟨rfl, rfl⟩, nofun, nofun, .nil, nofun, ⟨.nil, nofun⟩, .nil, .nil,
    ⟨rfl, rfl⟩⟩
theorem follows_of (hK : Keeps) (hO : OneToOne) (hS : Shaped Γ)
    (moves : ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.kem.EK] mat H E (g : Tables p π) (z z' : Seeds p.N π) enc enc₀,
      Fine Γ z z' enc enc₀ → ∀ mv, Mirrors mat Γ H E g z z' enc enc₀ mv) : Follows Γ := by
  intro p π _ _ enc enc₀ mat H E 𝒜 NG N g z z' blind hc inj inj₀ id
  have F : Fine Γ z z' enc enc₀ := ⟨hK, hO, blind, hS, inj, inj₀, id, hc⟩
  refine ((alike_run F (moves p π mat H E g z z' enc enc₀ F) (𝒜 z.public) (rel_empty hc)) _ _ (fun _ => ind_le_one _)
    fun r r' alike => ind_mono fun ⟨won, good⟩ => ?_).trans_eq (by rw [one_mul, add_zero])
  obtain ⟨e, rel⟩ := alike.resolve_left good
  exact e ▸ rel.won _ won
end Gyre.Records.Typed
