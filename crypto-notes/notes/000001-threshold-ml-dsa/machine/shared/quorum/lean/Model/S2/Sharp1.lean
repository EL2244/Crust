import Model.S2.Box
import Model.S2.SharpD
import Model.SK.Tab
namespace E2E.S2.Sx
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2 E2E.S2.Bx
open E2E.SK (All)
set_option linter.unusedSectionVars false
variable {K : Kem1} {R : OReg K} {zs : List (Call K)} {cd : Codec} {nk cm : Nat}

/-- A pairwise key with the half n and call c has a name. -/
def HalfIn (s : ISt K) (n : KN K) (c : KCall K) : Prop := ∃ w i j cx lo hi,
  (KN.pair n w i j cx lo hi ∈ s.names ∧ c = .pair i j cx lo hi) ∨ (KN.pair w n i j cx lo hi ∈ s.names ∧ c = .pair j i cx lo hi)
/-- The call c has been read under the key whose ciphertext it names. -/
def Cons (s : ISt K) (c : KCall K) : Prop := ∃ e ∈ s.made, ctOf c = some e.2.1 ∧ HalfIn s e.2.2 c
def callOf : Call K → Option (KCall K) | .key _ c => some c | .pub _ => none
def Used (s : ISt K) (x : Call K) : Prop := ∃ c, callOf x = some c ∧ Cons s c
/-- The table of s, and an entry for each cell whose call is used up. -/
noncomputable def blk (zs : List (Call K)) (b : Big) (s : ISt K) : Table (Call K) Big :=
  s.ro ++ (zs.filter fun x => Used s x).map fun x => (x, b)

theorem look_diag {X Z : Type} [DecidableEq X] (l : List X) (b : Z) (x : X) : look (l.map fun x => (x, b)) x = none ↔ x ∉ l := by
  induction l with
  | nil => exact ⟨fun _ h => (nomatch h), fun _ => rfl⟩
  | cons z l ih =>
    rw [List.map_cons, SB.look_cons]
    by_cases e : z = x
    · rw [if_pos e]; exact ⟨nofun, fun h => absurd (e ▸ List.mem_cons_self) h⟩
    · rw [if_neg e, ih]
      exact ⟨fun h m => (List.mem_cons.1 m).elim (fun c => e c.symm) h, fun h m => h (List.mem_cons_of_mem _ m)⟩
theorem blk_none {b : Big} {s : ISt K} {x : Call K} : look (blk zs b s) x = none ↔ look s.ro x = none ∧ ¬ (x ∈ zs ∧ Used s x) := by
  unfold blk
  rw [look_append]
  cases e : look s.ro x with
  | some z => exact ⟨nofun, fun h => nomatch h.1⟩
  | none =>
    refine Iff.trans (look_diag _ b x) ?_
    simp only [List.mem_filter, decide_eq_true_eq, true_and]
theorem blk_record (b : Big) (s : ISt K) (x : Call K) (z : Big) : blk zs b (record s x z) = (x, z) :: blk zs b s := by
  obtain ⟨l, e⟩ := record_eq s x z; rw [e]; rfl

def Gr (s t : ISt K) : Prop := (∀ n ∈ s.names, n ∈ t.names) ∧ ∀ e ∈ s.made, e ∈ t.made
theorem Gr.used {s t : ISt K} (g : Gr s t) {x : Call K} (h : Used s x) : Used t x :=
  let ⟨c, a, e, he, b, w, i, j, cx, lo, hi, d⟩ := h
  ⟨c, a, e, g.2 e he, b, w, i, j, cx, lo, hi, d.imp (fun z => ⟨g.1 _ z.1, z.2⟩) fun z => ⟨g.1 _ z.1, z.2⟩⟩
def Kp (s t : ISt K) : Prop := t.names = s.names ∧ t.made = s.made
section
variable {α : Type} {p : α → Prop} {s t : ISt K} (h : Kp s t)
abbrev C1 (s : ISt K) (p : α → Prop) (f : ISt K → KP K α) : Prop := ∀ u, Kp s u → All p (f u)
abbrev C2 {X : Type} (s : ISt K) (p : α → Prop) (f : ISt K → X → KP K α) : Prop := ∀ u x, Kp s u → All p (f u x)
theorem ite_all {c : Prop} [Decidable c] {a b : KP K α} (x : All p a) (y : All p b) : All p (if c then a else b) := by split <;> assumption
include h
theorem a_under (n c) {f} (hf : C2 s p f) : All p (t.under n c f) := fun _ => hf _ _ h
theorem a_call (c) {f} (hf : C2 s p f) : All p (t.call c f) := by
  unfold ISt.call
  split
  · exact a_under h _ _ hf
  · exact hf _ _ h
  · exact fun _ => ite_all (All.fail _) (hf _ _ h)
  · exact fun _ => ite_all (All.fail _) (hf _ _ h)
  · exact fun _ => hf _ _ h
theorem a_half (n c) {f : ISt K → KN K → KP K α} (hf : ∀ u m, Kp s u → (isBase n → m = n) → All p (f u m)) : All p (t.half n c f) := by
  unfold ISt.half
  split
  · exact a_call h _ fun u b a => hf u _ a fun z => z.elim
  · exact hf t _ h fun _ => rfl
theorem a_reveal (l) {f} (hf : C1 s p f) : All p (ISt.reveal l t f) := by
  induction l generalizing t with
  | nil => exact hf _ h
  | cons x l ih => exact ite_all (All.fail _) (ih (t := { t with opened := x :: t.opened }) h)
theorem a_expose (n) {f} (hf : C1 s p f) : All p (t.expose n f) := ite_all (hf _ h) fun _ => a_reveal h _ hf
theorem a_exposeAll (l) {f} (hf : C1 s p f) : All p (ISt.exposeAll l t f) := by
  induction l generalizing t with
  | nil => exact hf _ h
  | cons x l ih => exact a_expose h x fun u a => ih a
theorem a_tie (a b) {f} (hf : C2 s p f) : All p (t.tie a b f) :=
  ite_all (hf _ _ h) (ite_all (fun _ => hf _ _ h) (a_expose h a fun _ x => a_expose x b fun _ y => hf _ _ y))
theorem a_tieAll (l) {f} (hf : C2 s p f) : All p (ISt.tieAll l t f) := by
  induction l generalizing t f with
  | nil => exact hf _ _ h
  | cons x l ih => exact a_tie h _ _ fun u d a => ih a fun _ _ b => hf _ _ b
theorem a_comps (th i w l) {f} (hf : C2 s p f) : All p (ISt.comps th i w l t f) := by
  induction l generalizing t f with
  | nil => exact hf _ _ h
  | cons x l ih =>
    obtain ⟨j, m⟩ := x
    cases m <;> first
      | exact a_call h _ fun u a b => ih b fun _ _ c => hf _ _ c
      | exact ih h fun _ _ c => hf _ _ c
theorem a_unlock (n) {f} (hf : C1 s p f) : All p (t.unlock cd n f) := by
  cases n with
  | vk th i w ids l => exact a_exposeAll h _ fun u a => ite_all (All.fail _) (hf _ a)
  | _ => exact hf _ h
theorem a_unlockAll (l) {f} (hf : C1 s p f) : All p (ISt.unlockAll cd l t f) := by
  induction l generalizing t with
  | nil => exact hf _ h
  | cons x l ih => exact a_unlock h x fun u a => ih a
theorem a_send (n c) {f} (hf : C2 s p f) : All p (t.send cd n c f) := by
  unfold ISt.send
  split
  · exact hf _ _ h
  · exact fun x => a_reveal (t := { t with priv := ((n, c), x) :: t.priv }) h _ fun u a => a_unlockAll a _ fun v b => hf _ _ b
theorem a_sendAll (l) {f} (hf : C1 s p f) : All p (ISt.sendAll cd l t f) := by
  induction l generalizing t with
  | nil => exact hf _ h
  | cons x l ih => exact a_send h _ _ fun u _ a => ih a
end
theorem gr_of {s t : ISt K} (a : Kp s t) : Gr s t := ⟨fun _ h => a.1 ▸ h, fun _ h => a.2 ▸ h⟩
theorem gr_push {s t : ISt K} (a : Kp s t) (n) : Gr s (t.push n) := ⟨fun _ h => List.mem_append_left _ (a.1 ▸ h), fun _ h => a.2 ▸ h⟩
theorem boxI_gr (s : ISt K) (q : BQ K) : All (fun r => Gr s r.2) (boxI cd true s q) := by
  have k : Kp s s := ⟨rfl, rfl⟩
  have d : Gr s s := gr_of k
  cases q with
  | hash x => exact fun _ => d
  | ro c => exact a_call k _ fun _ _ a => gr_of a
  | ek p => intro a; cases a <;> first | exact All.fail _ | exact d
  | mention y => exact d
  | tell a => exact d
  | hedge p => exact gr_push k _
  | sum sk b => exact d
  | derive h c =>
    simp only [boxI]; split
    · exact a_call k _ fun _ _ a => gr_push a _
    · exact gr_push k _
    · split <;> exact gr_push k _
    · exact gr_push k _
  | enc sv tk i j p =>
    simp only [boxI]; split
    · exact gr_push k _
    · intro a; cases a <;> first | exact All.fail _ | skip
      exact ite_all (All.fail _) ⟨fun _ h => List.mem_append_left _ h, fun _ h => List.mem_cons_of_mem _ h⟩
  | encTo sv tk i j e =>
    simp only [boxI]; split
    · exact gr_push k _
    · exact fun _ => ⟨fun _ h => List.mem_append_left _ h, fun _ h => h⟩
  | dec p ct =>
    intro a; dsimp only
    split <;> first | exact All.fail _ | exact ⟨fun _ h => List.mem_append_left _ h, fun _ h => h⟩
  | pair a b i j cx lo hi =>
    simp only [boxI]
    refine a_half k _ _ fun t u h1 _ => a_half h1 _ _ fun t' v h2 _ => ?_
    split <;> exact gr_push h2 _
  | eval h c =>
    simp only [boxI]; split
    · exact a_call k _ fun _ _ a => gr_of a
    · exact a_send k _ _ fun _ _ a => gr_of a
    · split
      · exact d
      · exact fun _ => ite_all (All.fail _) d
    · exact a_under k _ _ fun _ _ a => gr_of a
  | check h c n tag =>
    simp only [boxI]; split
    · exact a_call k _ fun _ _ a => gr_of a
    · exact d
  | vkey th i w l =>
    refine a_comps k th i w _ fun t r a => ?_
    exact ite_all (gr_push (t := { t with opened := _ }) a _) (ite_all (gr_push a _)
      (a_sendAll a _ fun u b => gr_push (t := { u with opened := _ }) b _))
  | «seal» sk th i w m hs =>
    simp only [boxI]; split
    · exact a_exposeAll k _ fun _ a => a_call a _ fun _ _ b => gr_of b
    · exact d
    · exact fun _ => d
    · exact ite_all (a_tieAll k _ fun _ _ a => gr_of a) (a_exposeAll k _ fun _ a => gr_of a)
theorem boxI_half (s : ISt K) (a b i j cx lo hi) : All (fun r => (isBase (s.name a) → HalfIn r.2 (s.name a) (.pair i j cx lo hi)) ∧
    (isBase (s.name b) → HalfIn r.2 (s.name b) (.pair j i cx lo hi))) (boxI cd true s (.pair a b i j cx lo hi)) := by
  simp only [boxI]
  refine a_half (s := s) ⟨rfl, rfl⟩ _ _ fun t u h1 hu => a_half h1 _ _ fun t' v _ hv => ?_
  have e : t.name b = s.name b := by unfold ISt.name; rw [h1.1]
  rw [e] at hv
  have last : ∀ n : KN K, n ∈ (t'.push n).names := fun n => List.mem_append_right _ List.mem_cons_self
  split
  · exact ⟨fun z => (hu z ▸ z : isBase (.val _)).elim, fun z => (hv z ▸ z : isBase (.val _)).elim⟩
  · have m := last (if i < j then .pair u v i j cx lo hi else .pair v u j i cx lo hi)
    refine ⟨fun z => ?_, fun z => ?_⟩
    · rw [← hu z]
      by_cases l : i < j
      · exact ⟨v, i, j, cx, lo, hi, .inl ⟨by rw [if_pos l] at m ⊢; exact m, rfl⟩⟩
      · exact ⟨v, j, i, cx, lo, hi, .inr ⟨by rw [if_neg l] at m ⊢; exact m, rfl⟩⟩
    · rw [← hv z]
      by_cases l : i < j
      · exact ⟨u, i, j, cx, lo, hi, .inr ⟨by rw [if_pos l] at m ⊢; exact m, rfl⟩⟩
      · exact ⟨u, j, i, cx, lo, hi, .inl ⟨by rw [if_neg l] at m ⊢; exact m, rfl⟩⟩
theorem all_supp {Q A γ τ : Type} {p : γ → Prop} {T : Skel.Prog Q A γ} (h : All p T) {st : Step τ Q A} {t : τ} {r : γ × τ}
    (hr : (T.run st t).Supp r) : p r.1 := by
  induction T generalizing t with
  | ret x => rw [supp_pure hr]; exact h
  | ask q f ih => obtain ⟨u, _, hr⟩ := supp_bind hr; exact ih u.1 (h u.1) hr
  | coin d f ih => obtain ⟨b, _, hr⟩ := supp_bind hr; exact ih b (h b) hr

variable {q : BQ K} {h : BH K} {s : ISt K} {g : Gh K} {k : SB.KS K} {c o : Nat}
theorem istep_gr {y : BA K × RS K} (hy : (istep cd nk cm (s, k) q).Supp y) : Gr s y.2.1 := by
  obtain ⟨z, hz, rfl⟩ := supp_map hy
  exact all_supp (boxI_gr s q) hz
theorem blk_dom {b : Big} {y : BA K × RS K} (hy : (istep cd nk cm (s, k) q).Supp y) (x : Call K) (hx : look (blk zs b s) x ≠ none) :
    look (blk zs b y.2.1) x ≠ none := fun z =>
  hx (blk_none.2 ⟨Classical.byContradiction fun w => istep_dom hy x w (blk_none.1 z).1,
    fun w => (blk_none.1 z).2 ⟨w.1, (istep_gr hy).used w.2⟩⟩)
noncomputable def cel (zs : List (Call K)) (t : Table (Call K) Big) (Ψ : Fam R) (x : Call K) : Rat :=
  if look t x = none then Dx (univ Big) zs x Ψ else 0
theorem cel_nn (t : Table (Call K) Big) (Ψ : Fam R) (x : Call K) : 0 ≤ cel zs t Ψ x := by
  unfold cel; split
  · exact Dx_nonneg _ _
  · exact Rat.le_refl
noncomputable def row (zs : List (Call K)) (t : Table (Call K) Big) (Ψ : Fam R) (c : KCall K) (x : Call K) : Rat :=
  if callOf x = some c then cel zs t Ψ x else 0
theorem row_nn (t : Table (Call K) Big) (Ψ : Fam R) (c x) : 0 ≤ row zs t Ψ c x := by
  unfold row; split
  · exact cel_nn ..
  · exact Rat.le_refl
theorem once {β γ : Type} (L : List β) (p : β → γ) (hn : (L.map p).Nodup) (o : Option γ) {z : Rat} (hz : 0 ≤ z) :
    Skel.lsum L (fun y => if o = some (p y) then z else 0) ≤ z := by
  induction L with
  | nil => exact hz
  | cons y L ih =>
    rw [List.map_cons] at hn
    have hn' := List.nodup_cons.1 hn
    rw [Skel.lsum_cons]
    by_cases e : o = some (p y)
    · rw [if_pos e, Skel.lsum_congr (g := fun _ => 0) fun w hw => if_neg fun e' =>
        hn'.1 (List.mem_map.2 ⟨w, hw, (Option.some.inj (e.symm.trans e')).symm⟩), Skel.lsum_zero, Rat.add_zero]
      exact Rat.le_refl
    · rw [if_neg e, Rat.zero_add]; exact ih hn'.2
noncomputable def rows (zs : List (Call K)) (t : Table (Call K) Big) (Ψ : Fam R) (L : List (Nat × KCall K)) : Rat :=
  Skel.lsum L fun y => Skel.lsum zs (row zs t Ψ y.2)
theorem part_le {t t' : Table (Call K) Big} (Ψ : Fam R) {L : List (Nat × KCall K)} (hL : (L.map (·.2)).Nodup)
    (h1 : ∀ x ∈ zs, look t x ≠ none → look t' x ≠ none) (h2 : ∀ x ∈ zs, ∀ y ∈ L, callOf x = some y.2 → look t' x ≠ none) :
    Dn (univ Big) zs t' Ψ + rows zs t Ψ L ≤ Dn (univ Big) zs t Ψ := by
  unfold rows Dn
  rw [Skel.lsum_comm, ← Skel.lsum_add]
  refine lsum_le fun x hx => ?_
  show cel zs t' Ψ x + Skel.lsum L (fun y => if callOf x = some y.2 then cel zs t Ψ x else 0) ≤ cel zs t Ψ x
  by_cases a : look t' x = none
  · rw [Skel.lsum_congr (g := fun _ => 0) fun y hy => if_neg fun e => h2 x hx y hy e a, Skel.lsum_zero, Rat.add_zero]
    unfold cel
    rw [if_pos a, if_pos (Classical.byContradiction fun b => h1 x hx b a)]; exact Rat.le_refl
  · have : cel zs t' Ψ x = 0 := if_neg a
    rw [this, Rat.zero_add]
    exact once L (·.2) hL _ (cel_nn ..)
theorem rows_le (t : Table (Call K) Big) (Ψ : Fam R) {L : List (Nat × KCall K)} (hL : (L.map (·.2)).Nodup) :
    rows zs t Ψ L ≤ Dn (univ Big) zs t Ψ :=
  have z : ∀ x ∈ zs, look (zs.map fun x => (x, R.y0)) x ≠ none := fun x hx e => (look_diag zs R.y0 x).1 e hx
  Rat.le_trans (le_add_r' (Dn_nonneg _ _)) (part_le Ψ hL (fun x hx _ => z x hx) fun x hx _ _ _ => z x hx)
where le_add_r' {a x : Rat} (h : 0 ≤ a) : x ≤ a + x := by grind

end E2E.S2.Sx
