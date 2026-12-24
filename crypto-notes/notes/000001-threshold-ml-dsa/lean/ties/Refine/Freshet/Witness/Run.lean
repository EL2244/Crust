import Refine.Freshet.Statement.Run
import Refine.Freshet.Witness.Run.Facts
import Refine.Freshet.Witness.Run.Same
import Refine.Freshet.Proof.Card
import Refine.Freshet.Proof.Members
/-! # One whole view on the translated calls -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Case
open Refine.RangeKeys (A32 A64 Wide Gives)
open Code (slice)

namespace Run
variable {α β σ τ ι : Type}
theorem eq_ok {x : Result α} {a : α} (h : x ⦃ r => r = a ⦄) : x = ok a := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists h; exact e
theorem value_of {x : Result (core.result.Result α freshet.Abort)} {f : α → β} {I : α → Prop} {s b}
    (h : x ⦃ r => Gives id f I r s ⦄) (e : s = .ok b) : value x ⦃ a => f a = b ∧ I a ⦄ := by
  refine spec_bind h ?_
  rintro (a | k) h
  · exact (spec_ok _).2 ⟨Except.ok.inj (h.1.symm.trans e), h.2⟩
  · cases e.symm.trans h
theorem step_of {x : Result (core.result.Result α freshet.Abort × σ)} {f : α → β} {g : σ → τ} {I : σ → Prop} {y s b z}
    (h : x ⦃ r u => Steps f g I y r u s ⦄) (e : s = .ok (b, z)) : step x ⦃ a => f a.1 = b ∧ g a.2 = z ∧ I a.2 ⦄ := by
  refine spec_bind h ?_
  rintro ⟨a | k, u⟩ h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (Except.ok.inj (h.1.symm.trans e))
    exact (spec_ok _).2 ⟨h1, h2, h.2⟩
  · cases e.symm.trans h.1
theorem each {R : ι → α → Prop} {S : ι → β → Prop} {f : α → Result β} {I l} (hl : List.Forall₂ R I l)
    (h : ∀ i ∈ I, ∀ a, R i a → f a ⦃ S i ⦄) : l.mapM f ⦃ r => List.Forall₂ S I r ⦄ := by
  induction hl with
  | nil => exact (spec_ok _).2 .nil
  | cons r _ ih =>
    rw [List.mapM_cons]
    exact spec_bind (h _ (by simp) _ r) fun _ a => spec_bind (ih fun i hi => h i (by simp [hi])) fun _ b => (spec_ok _).2 (.cons a b)
theorem map_of {f : α → β} {g : ι → β} {S : ι → α → Prop} {I l} (h : List.Forall₂ (fun i a => f a = g i ∧ S i a) I l) :
    l.map f = I.map g := by
  induction h with
  | nil => rfl
  | cons r _ ih => rw [List.map_cons, List.map_cons, r.1, ih]
theorem map_four (n : ℕ) {l : List ℕ} (h : l.length = 4) : (List.range 4).map (fun i => be n l[i]!) = l.map (be n) := by
  obtain ⟨a, b, c, d, rfl⟩ := list_four h; rfl
theorem gather_of {add : σ → Usize → Slice U8 → Result (core.result.Result Unit freshet.Abort × σ)} {g : σ → τ} {I : σ → Prop}
    {f : τ → ℕ → Bytes → Except Spec.Abort τ}
    (h : ∀ y, I y → ∀ i v, add y i v ⦃ r z => Changes g I y r z (f (g y) i.val (bytes v.val)) ⦄) {y z votes} (hy : I y)
    (e : ([1, 2, 3, 4].zip (votes.map (bytes ·.1.val))).foldlM (fun x v => f x v.1 v.2) (g y) = .ok z) :
    gather add y votes ⦃ u => g u = z ∧ I u ⦄ := by
  rw [show [1, 2, 3, 4] = order.val.map (·.val) by simp [order], List.zip_map, List.foldlM_map] at e
  unfold gather
  generalize order.val.zip votes = l at e
  induction l generalizing y with
  | nil => exact (spec_ok _).2 ⟨Except.ok.inj e, hy⟩
  | cons v l ih =>
    rw [List.foldlM_cons] at e ⊢
    cases e1 : f (g y) v.1.val (bytes v.2.1.val) with
    | error _ => cases (congrArg (· >>= _) e1).symm.trans e
    | ok w =>
      rw [map_eq_pure_bind, LawfulMonad.bind_assoc]
      refine spec_bind (step_of (b := ()) (z := w) (h y hy v.1 v.2.1.deref) (by rw [deref_val, e1]; rfl)) fun u ⟨_, u1, u2⟩ => ?_
      rw [LawfulMonad.pure_bind]
      exact ih u2 (u1 ▸ (congrArg (· >>= _) e1).symm.trans e)
theorem slice_is (hw : Wide) {b : Bytes} (h : b.length < 2 ^ 61) : bytes (slice b).val = b ∧ Short (slice b).val := by
  have : bytes (slice b).val = b := by rw [slice, dif_pos (h.le.trans (le_trans (by norm_num) hw))]; simp
  exact ⟨this, by rw [Short, ← bytes_length, this]; exact h⟩
end Run
open Run

theorem reaches : Reaches := fun hw K Q coins => by
  obtain ⟨⟨_⟩, -⟩ := fieldExists
  have hO := oracles_real
  obtain ⟨z1, ex, z2⟩ := shares_eq hO
  obtain ⟨r₀, r1, r2, r3, r4⟩ := rows_eq hO
  obtain ⟨eM, sM⟩ := slice_is hw (b := message) ((be_length ..).trans_lt (by norm_num))
  have eo : nats order.val = [1, 2, 3, 4] := by simp [order, nats]
  refine eq_ok ?_
  unfold view
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := others_same K Q
  rw [d1, d2, d3, d4, d5, d6, d7]
  generalize slice message = M at eM sM ⊢
  apply spec_bind (Pₘ := (SettingIs · four))
  · refine spec_bind (settings.1 4#usize) fun r h => ?_
    obtain ⟨x, rfl, hx⟩ := (if_pos four_ok).mp h
    exact (spec_ok _).2 hx
  intro s hs
  have U : Under total oracles s four := ⟨hw, total_runs, hs⟩
  apply spec_bind (value_of ((lists oracles four (X := total) s U).1 _ _) (b := m₀) (by
    rw [(slice_is hw (b := keys) ((be_length ..).trans_lt (by norm_num))).1, ← members_eq hO]; simp [frame, bytes]; rfl))
  rintro m ⟨hm, -⟩
  have fit : (membersOf m).Fit four := hm ▸ fit_of (members_eq hO)
  obtain ⟨eT, sT⟩ := slice_is hw (b := table) (l_table.trans_lt (by norm_num))
  apply spec_bind (value_of ((tables oracles four).1 (X := total) s _ U sT) (eT.symm ▸ table_eq hO ex))
  rintro T ⟨hT, gT⟩
  have tT : bytes T.tab.val = tab := congrArg Table.tab hT
  have V := (votes oracles).2.2 (X := total) T hw total_runs gT
  apply spec_bind (each (I := List.range 4) (R := fun i b => b = held i) (S := fun i h =>
      holdingOf h = ⟨i + 1, tab, held i, blank, blank⟩ ∧ HoldingGood (tableOf T) h)
    (by rw [holdings, ← map_four _ l_four.1, List.forall₂_map_right_iff]; exact List.forall₂_same.2 fun _ _ => rfl) fun i hi b hb =>
      value_of (V.1 _) (by
        rw [hT, hb, vec_mk_val, (slice_is hw (b := held i) ((be_length ..).trans_lt (by norm_num))).1, load_eq (List.mem_range.1 hi)]))
  intro H hH
  apply spec_bind (each hH (S := fun i v => bytes v.1.val = be 140 Hex.first[i]! ∧
      holdingOf v.2 = ⟨i + 1, tab, held i, blank.set 1 dg, blank⟩ ∧ Own T v.2) fun i hi h ⟨h1, h2⟩ => by
    obtain ⟨a, b, -⟩ := votes_eq hO (List.mem_range.1 hi)
    rw [notarize_same K Q hw h T sM (by rwa [show bytes h.tab.val = tab from congrArg Holding.tab h1, eM, (hashed hO).2.2.1])]
    exact step_of (((V.2 h fun _ => h2).2 M sM).1) (by rw [h1, hT, eM, b]))
  intro A hA
  have eA : A.map (bytes ·.1.val) = first := (map_of hA).trans (map_four _ l_four.2.1)
  have G := gathers oracles four (X := total) s U
  apply spec_bind (G.2.2.2.1 T.tab M sM)
  rintro y ⟨y1, y2⟩
  apply spec_bind (gather_of (fun y hy => (G.2.2.2.2 y hy).1) y2 (by rw [eA, y1, tT, eM, r1]))
  rintro y ⟨y1, y2⟩
  apply spec_bind (Pₘ := fun a => bytes a.1.val = head ∧ nats a.2.val = [1, 2, 3])
  · refine spec_bind ((G.2.2.2.2 y y2).2 order (((congrArg (·.tally.tests) y1).trans r2).trans_lt (by norm_num))) ?_
    rintro ⟨r, u⟩ ⟨h, -⟩
    rw [y1, eo] at h
    obtain ⟨a, rfl, e⟩ := Option.map_eq_some_iff.1 ((congrArg Prod.fst h).trans r3)
    exact (spec_ok _).2 (Prod.mk.inj e)
  rintro ⟨hd, who⟩ ⟨e1, e2⟩
  simp only [uncurry_apply_pair]
  apply spec_bind ((lists oracles four (X := total) s U).2.2.2.1 who.deref (by rw [deref_val, e2]; decide))
  intro list hl
  rw [deref_val, e2] at hl
  have N := notarizations oracles four (X := total) s U
  apply spec_bind (value_of ((N.1 M _ sM).2.1 m fit) (b := o₀) (by
    rw [e1, hl, hm, eM, (slice_is hw (by
      rw [List.length_append, List.length_append, head, signatures, be_length, be_length]; decide)).1, r4]))
  rintro o ⟨ho, no⟩
  replace no : o.n.val = (tableOf T).s.n := no.trans (congrArg (·.s.n) hT).symm
  have so : Short o.message.val := by
    rw [Short, ← bytes_length, show bytes o.message.val = message from congrArg Opened.message ho, message, be_length]; norm_num
  apply spec_bind (each hA (S := fun i v => bytes v.1.val = be 2340 Hex.second[i]! ∧ True) fun i hi v ⟨_, h1, h2⟩ => by
    obtain ⟨-, -, a, b⟩ := votes_eq hO (List.mem_range.1 hi)
    rw [finalize_same K Q hw gT (h2 (Std.Array.ext _ _ (bytes_injective ((congrArg Holding.tab h1).trans tT.symm)))) M so no
      fun ch row column c1 c2 => ?_]
    · exact spec_mono (step_of (((V.2 _ h2).2 M sM).2 o no) (by rw [h1, hT, eM, ho, a])) fun _ h => ⟨h.1, trivial⟩
    rw [ho, hT, (challenge_eq hO).1] at c1
    cases c1
    rw [h1, hT] at c2
    rw [hT, show bytes o.dig.val = dg from congrArg Opened.dig ho, show v.2.me.val = i + 1 from congrArg Holding.me h1]
    exact b _ _ c2)
  intro B hB
  have eB : B.map (bytes ·.1.val) = second := (map_of hB).trans (map_four _ l_four.2.2)
  have S := assembles oracles four (X := total) s U
  apply spec_bind (S.1 T.tab M sM)
  rintro y ⟨y1, y2⟩
  apply spec_bind (gather_of (fun y hy => (S.2 y hy).1) y2 (by rw [eB, y1, tT, eM, z1]))
  rintro y ⟨y1, y2⟩
  apply spec_bind (Pₘ := fun a => bytes a.1.val = Case.finalization ∧ a.2.val = [])
  · refine spec_bind (assemble_first K Q hw y2 o coins order gT (congrArg Table.s hT) so no
      ((congrArg (·.tally.tests) y1).trans_lt (Nat.two_pow_pos _)) (by rwa [y1, hT, ho, eo])) ?_
    rintro ⟨_, u⟩ ⟨a, b, rfl, h⟩
    exact (spec_ok _).2 h
  rintro ⟨fin, missed⟩ ⟨e3, e4⟩
  simp only [uncurry_apply_pair]
  have C := cards oracles four (X := total) s U
  have eτ : termsOf T.terms = T₀.terms := congrArg Table.terms hT
  apply spec_bind (C.2.2.1 m T.tab T.terms (by
    rw [← bytes_length, ← bytes_length, show bytes T.terms.note.val = _ from congrArg Terms.note eτ,
      show bytes T.terms.keys.val = T₀.terms.keys from congrArg Terms.keys eτ, terms_ok.2.2.2, Run.count_eq]
    exact (Nat.add_le_add_right terms_ok.2.1 _).trans_lt (by norm_num))).1
  intro front hf
  obtain ⟨eC, sC⟩ := slice_is hw (b := bytes front.val ++ vouches) (by
    rw [hf, eτ, tT, List.length_append, List.length_append, l_terms, tab, vouches, be_length, be_length]; norm_num)
  apply spec_bind (value_of ((C.1 _ sC).2 m 2#usize fit) (by rw [eC, hf, eτ, tT, hm]; exact card_eq hO ex))
  rintro k ⟨hk, gk⟩
  apply spec_bind (C.2.1 k M fin.deref gk sM)
  intro b hb
  obtain ⟨-, -, -, -, -, ch, c1, c2⟩ := z2
  obtain ⟨σ, a, e⟩ := Option.map_eq_some_iff.1 (c2 [])
  obtain ⟨p1, p2⟩ := Progress.challenge_ok hO.real c1
  have v := Progress.signed_verifies a
  have ls : o₀.salt.length = 48 := be_length ..
  obtain rfl : b = true := hb.2 (by
    rw [hk, eM, deref_val, e3, ← e]
    refine ⟨ch.place, p1, by rw [List.length_append, ls, Progress.verified_length v], ?_⟩
    rw [List.take_left' ls, List.drop_left' ls]
    exact congrArg (some <$> ·) (p2 ▸ v))
  exact (spec_ok _).2 (by rw [eA, eB, e1, e2, e3, e4]; rfl)

end Refine.Freshet
