import RobustTables.Proof.After.Plan
import MoulinTables.Proof.Wire.Ends.Real.Tools

/-! # Terms and points do not move, sketches are symmetric, and the row of an honest party is zero -/
noncomputable section
namespace RobustTables.Pairs
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire MoulinTables.Wire.Ends Finset Function Classical Firm After
open MoulinCores (Chal)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {key : Key} {D D' : Desk X.R} {V V' : Vault p} {j : p.Party}

/-! ## What does not move -/
theorem grows_refl (D : Desk X.R) (V : Vault p) : Grows D V D V :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, subset_rfl, fun _ _ e => e⟩
theorem stands_grow (t : Grows D V D' V') {v} (h : Stands D j v) : Stands D' j v := ⟨h.signs, fun y e => t.marks j y (h.marked y e), h.total, h.short⟩
theorem at_stay (t : Grows D V D' V') {y} (e : D.named y ≠ none) : D'.at' y = D.at' y := by rw [Desk.at', Desk.at', t.named y e]
/-- The points of a response at a position whose attempt is marked. -/
theorem places_stay (t : Grows D V D' V') (k : Marked C D) {v : View p} {i} (e : D.book.mark j (.attempt (position v i).attempt) ≠ none) (c) :
    placesAt C' key D' V' v i c j = placesAt C' key D V v i c j := by
  obtain ⟨-, a, b, c, -⟩ := k j _ e
  simp only [placesAt, at_stay t b, at_stay t c, t.nonces _ a]
theorem total_upTo (v : View p) (n) : (upTo v n).total ≤ v.total := ((List.take_sublist n v.steps).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem sent_le (v : View p) : sent v ≤ done v := by
  rw [sent, done]; exact ((List.dropLast_sublist _).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem term_list (t : Grows D V D' V') (k : Marked C D) {l : Listing p} (e : D.book.mark j (.coin l.coin) ≠ none) (chals s O) :
    term C' (D'.setting chals) (values key V') 0 s j (.list l) O = term C' (D.setting chals) (values key V) 0 s j (.list l) O := by
  obtain ⟨-, a, b, -⟩ := k j _ e
  simp only [term, Desk.setting, values, at_stay t b, t.coins _ a]
theorem term_step (t : Grows D V D' V') (k : Marked C D) {v : View p} (h : Stands D j v) (chals s) :
    Label.gather j (.step v) (term C' (D'.setting chals) (values key V') 0 s j (.step v)) =
      Label.gather j (.step v) (term C' (D.setting chals) (values key V) 0 s j (.step v)) := by
  set σ' := D'.setting chals
  set σ := D.setting chals
  have d := done_le v
  have fit := h.total
  obtain ⟨-, c₁, c₂, c₃, -⟩ := k j _ (h.marked _ (.inl rfl))
  have m {i} (hi : i < v.list.positions.length) := And.intro (k j _ (h.marked _ (Real.names_at hi).1)) (k j _ (h.marked _ (Real.names_at hi).2))
  have coin : σ'.coin v = σ.coin v := at_stay t c₂
  have toss : (values (R := X.R) key V').toss v.list.coin = (values key V).toss v.list.coin := congrArg X.R.enc (t.coins _ c₁)
  have kit {i} (hi : i < v.list.positions.length) : σ'.kit v i = σ.kit v i := at_stay t (m hi).2.2.2.1
  have att {i} (hi : i < v.list.positions.length) : σ'.attempt v i = σ.attempt v i := at_stay t (m hi).1.2.2.1
  have msk {i} (hi : i < v.list.positions.length) (l) : σ'.masked C' v (values key V') i l = σ.masked C' v (values key V) i l := by
    simp only [Setting.masked, kit hi, att hi]
    simp only [σ, σ', values, Desk.setting, at_stay t c₃, t.nonces _ (m hi).1.2.1, t.kits _ (m hi).2.2.1]
  have bit {i} (hi : i < v.list.positions.length) : (values (R := X.R) key V').bit (position v i).kit = (values key V).bit (position v i).kit := by
    simp only [values, t.kits _ (m hi).2.2.1]
  simp only [Label.gather]
  refine Prod.ext (funext fun l => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun l => ?_) (funext₂ fun i l => ?_))) <;>
    dsimp only <;> split <;> try rfl
  all_goals rename_i hh; simp only [term]
  · rw [coin, toss]
  · rw [msk (hh.2.trans_le fit)]
  · rw [kit (by omega), sum_congr rfl fun i hi => ?_]
    have := (mem_filter.1 hi).2.2
    rw [kit (by omega), msk (by omega)]
  · have := hh.1.2
    rw [kit (by omega), bit (by omega)]
/-- The terms of a party on a view that rests on its marks. -/
theorem terms_stay (t : Grows D V D' V') (k : Marked C D) {v : View p} (h : Stands D j v) (chals s) :
    terms C' D' (values key V') s v chals j = terms C' D (values key V) s v chals j := by
  simp only [terms, gathered, trail, List.map_cons, List.map_map]
  congr 2
  · exact congrArg _ (term_list t k (h.marked _ (.inl rfl)) chals s _)
  · exact List.map_congr_left fun n _ => congrArg _ (term_step t k (v := upTo v n) ⟨h.signs, h.marked, (total_upTo v n).trans h.total, h.short⟩ ..)

/-! ## Sums -/
theorem below_add (h : ℕ) (x y : X.Opens) : below h (x + y) = below h x + below h y := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))))
  simp only [below, Prod.snd_add, Pi.add_apply]; split_ifs <;> simp
theorem below_below (h : ℕ) (x : X.Opens) : below h (below h x) = below h x := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))))
  simp only [below]; split_ifs <;> rfl
theorem dot_add (ω : X.Weights) (x y : X.Opens) : dot ω (x + y) = dot ω x + dot ω y := by
  refine Prod.ext ?_ ?_ <;> simp only [dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, mul_add, sum_add_distrib] <;> ring
/-- The weighted sum of the open elements, as an additive map. -/
def opened (ω : X.Weights) (h : ℕ) : X.Opens →+ X.Both := .mk' (fun x => dot ω (below h x)) fun x y => by rw [below_add, dot_add]
theorem map_signed {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (j l : p.Party) (x : A) : f (signed j l x) = signed j l (f x) := by
  unfold signed; split_ifs <;> simp
/-- The row of a party that answers with its true open elements and sketches is zero. -/
theorem row_zero (d : X.Dispute) (ω : X.Weights) (t : X.Opens) (π : p.Party → X.Opens) (r : Sym2 p.Party → X.Both) :
    rowSum d ω j t (below d.height (t + ∑ l ∈ d.view.list.signers.erase j, signed j l (π l)))
      (fun l => if l ∈ d.view.list.signers.erase j then sketch d ω (π l) (r s(j, l)) else 0) r = 0 := by
  have e (x : X.Opens) : opened ω d.height (below d.height x) = opened ω d.height x := congrArg (dot ω) (below_below ..)
  have : ∑ l ∈ d.view.list.signers.erase j, signed j l ((if l ∈ d.view.list.signers.erase j then sketch d ω (π l) (r s(j, l)) else 0) + r s(j, l)) =
      opened ω d.height (∑ l ∈ d.view.list.signers.erase j, signed j l (π l)) := by
    rw [map_sum]
    exact sum_congr rfl fun l hl => by rw [if_pos hl, map_signed, sketch, sub_add_cancel]; rfl
  rw [rowSum, this]
  show opened ω d.height _ + _ = 0
  rw [map_sub, e, map_add]; abel

/-! ## Values under fixed tables -/
variable {τ : Type} (G : Hasher τ) (γ : Wires X) (α : Lates X)
theorem padSum_eq (v : View p) (j : p.Party) (e : Sym2 p.Party) : padSum C γ α v e = gathered j v fun l _ => pad C γ α l e :=
  congrArg List.sum (List.map_congr_left fun u _ => by cases u <;> rfl)
section Gives
variable {Q σ β δ : Type} {A : Q → Type} {H : (x : Q) → σ → PMF (A x × σ)}
theorem gives_seq {c : Prog Q A β} {v} (h : Gives H c v) (f : β → Prog Q A δ) (t) : lawWith H (c >>= f) t = lawWith H (f v) t := by
  rw [lawWith_seq, h t, PMF.pure_bind]
theorem gives_map {c : Prog Q A β} {v} (h : Gives H c v) (f : β → δ) : Gives H (f <$> c) (f v) := fun t => by rw [lawWith_map, h t, PMF.pure_map]
theorem gives_each {n : ℕ} {f : Fin n → Prog Q A β} {v : Fin n → β} (h : ∀ i, Gives H (f i) (v i)) : Gives H (each n f) v := fun t => by
  induction n with
  | zero => exact congrArg (fun w => PMF.pure (w, t)) (Subsingleton.elim _ _)
  | succ n ih => rw [each, gives_seq (h 0), lawWith_seq, ih fun i => h i.succ, PMF.pure_bind]; exact congrArg (fun w => PMF.pure (w, t)) (Fin.cons_self_tail v)
theorem gives_mapM {f : β → Prog Q A δ} {v : β → δ} (h : ∀ a, Gives H (f a) (v a)) (l : List β) : Gives H (l.mapM f) (l.map v) := fun t => by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, gives_seq (h a), lawWith_seq, ih, PMF.pure_bind]; rfl
theorem law_lift {Z : Type} {Y : Z → Type} (g : (z : Z) → Y z) (c : Prog Q A β) (t) : lawWith (After.beside H g) (lift c) t = lawWith H c t := by
  rw [lift, lawWith_via]
  exact congrArg (lawWith · c t) (funext₂ fun x s => lawWith_call ..)
theorem gives_own {Z : Type} {Y : Z → Type} (g : (z : Z) → Y z) (z : Z) : Gives (After.beside H g) (own z) (g z) := fun _ => lawWith_call ..
end Gives
theorem gives_look (z : Table X.R) : Gives (wireBy G γ) (look z) (γ z) := fun _ => lawWith_call ..
theorem gives_table (z : Table X.R) : Gives (rearBy G γ α) (lift (look z)) (γ z) := fun t => (law_lift ..).trans (gives_look G γ z t)
theorem gives_asked (z : X.Late) : Gives (rearBy G γ α) (asked z) (α (.inl z)) := gives_own α (.inl z)
theorem gives_masks (d : X.Dispute) : Gives (rearBy G γ α) (masksOf d) (α (.inr d)) := gives_own α (.inr d)
theorem gives_secrets (v : View p) : Gives (rearBy G γ α) (secrets v) (secs γ v) := fun t => by
  rw [secrets, law_lift, secretsOf, gives_seq (gives_look G γ _)]
  exact gives_seq (gives_each fun i : Fin 16 => gives_look G γ (.kitKeys (position v i).kit)) _ _
theorem gives_pads (l : Label p) : Gives (rearBy G γ α) (padsAt C l) (pad C γ α l) := fun t => by
  rw [padsAt, gives_seq (gives_table G γ α _), gives_seq (gives_asked G γ α _)]; rfl
theorem gives_pair (j : p.Party) (v : View p) : Gives (rearBy G γ α) (pairPads C j v) fun l => padSum C γ α v s(j, l) := by
  have := gives_map (gives_mapM (fun u => gives_map (gives_pads (C := C) G γ α u) fun π i => spread u (u.gather j fun _ => π s(j, i))) (trail v)) List.sum
  refine fun t => (this t).trans (congrArg (fun w => PMF.pure (w, t)) (funext fun l => ?_))
  rw [Pi.list_sum_apply, List.map_map, padSum_eq γ α v j]; rfl
/-- The test of a statement gives its truth. -/
theorem gives_holds (W : Desk X.R) (V : Vault p) (j : p.Party) (c : X.Aft) : Gives (rearBy G γ α) (c.holds C' key W V j) (Holds C' key γ α W V j c) := by
  cases c with
  | lanes v i c s y => exact gives_map (gives_asked G γ α _) _
  | row d mine ψ => intro t; rw [Aft.holds, gives_seq (gives_secrets G γ α _), gives_seq (gives_asked G γ α _), gives_seq (gives_masks G γ α _)]; rfl
/-- A statement on marked items keeps its truth. -/
theorem holds_stay (t : Grows D V D' V') (k : Marked C D) {c : X.Aft} (a : About D j c) (h : Holds C' key γ α D V j c) :
    About D' j c ∧ Holds C' key γ α D' V' j c := by
  cases c with
  | lanes v i c s y => exact ⟨t.marks _ _ a, by rw [Holds, places_stay t k a]; exact h⟩
  | row d mine ψ => exact ⟨stands_grow t a, by rw [Holds, terms_stay t k a]; exact h⟩

end RobustTables.Pairs
