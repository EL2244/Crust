import ExactSeeds.Robust.Statement.Parties
import ExactSeeds.Robust.Proof.RulesItems
/-! All items that parties hold come from batches on which a preparer is ready, also where a party takes each reply. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Acc
open Classical Finset Function Common Engine
open Protocol (Batch partsOf newOf)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_map leaves_mono)

section Stock
variable {Γ : Profile} {τ : Type} {C : Finset (Fin Γ.N)} {st st' : State Γ τ}
/-- The party joins no batch, and gets no item and no ready attempt. -/
def Thin (p p' : Local Γ) : Prop := (∀ b, p'.joined b = none ↔ p.joined b = none) ∧
  (∀ k x, p'.hold k x ≠ .gone → p.hold k x ≠ .gone) ∧ ∀ a, p'.ready a = true → p.ready a = true
theorem Thin.refl (p : Local Γ) : Thin p p := ⟨fun _ => .rfl, fun _ _ => id, fun _ => id⟩
theorem Thin.trans {p p' p'' : Local Γ} (h : Thin p p') (h' : Thin p' p'') : Thin p p'' :=
  ⟨fun b => (h'.1 b).trans (h.1 b), fun k x e => h.2.1 k x (h'.2.1 k x e), fun a e => h.2.2 a (h'.2.2 a e)⟩
theorem thin_close (p : Local Γ) (as : List Name) : Thin p (p.close as) :=
  ⟨fun _ => .rfl, fun k x => by simp only [Local.close]; split_ifs <;> grind, fun a => by simp only [Local.close]; split_ifs <;> simp⟩
theorem thin_closeRun (p : Local Γ) (n x) : Thin p (p.closeRun n x) :=
  ⟨fun _ => .rfl, fun k y => by simp only [Local.closeRun, Local.close]; split_ifs <;> grind, (thin_close p x.req.attempts).2.2⟩
theorem thin_act (p : Local Γ) (n x s) : Thin p (p.act n x s) := by
  rcases act_cases p n x s with ⟨_, _, _, -, -, e⟩ | ⟨_, -, e⟩ | ⟨-, e⟩ | ⟨e, -⟩ <;> rw [e]
  · refine Thin.trans (p' := spendKept (setRun p n x) _) ⟨fun _ => .rfl, fun k y => ?_, fun _ => id⟩ (thin_close _ _)
    simp only [spendKept, setRun]; split_ifs <;> simp
  · refine ⟨fun _ => .rfl, fun k y => ?_, fun _ => id⟩
    simp only [spendGate, setRun]; split_ifs <;> simp
  · exact thin_closeRun (setRun p n x) n x
  · exact .refl _
/-- The batches and the values stay, and each party moves in this way. -/
def Calm (st st' : State Γ τ) : Prop := st'.batches = st.batches ∧ st'.values = st.values ∧ ∀ j, Thin (st.party j) (st'.party j)
theorem Calm.refl (st : State Γ τ) : Calm st st := ⟨rfl, rfl, fun _ => .refl _⟩
theorem calm_of {i p} (b : st'.batches = st.batches) (v : st'.values = st.values) (e : st'.party = update st.party i p)
    (h : Thin (st.party i) p) : Calm st st' := ⟨b, v, fun j => by
  rw [e]
  by_cases q : j = i
  · rw [q, update_self]; exact h
  · rw [update_of_ne q]; exact .refl _⟩

variable (C) in
/-- Items, ready attempts and carried parts come from batches that have passed. -/
structure Stock (st : State Γ τ) : Prop where
  batches : Batches C st
  held : ∀ j k x, (st.party j).hold k x ≠ .gone → Passed st x.1
  ready : ∀ j a, (st.party j).ready a = true → Passed st a.1 ∧ IsAttempt st a
  joined : ∀ j b, (st.party j).joined b ≠ none → ∃ r, reqOf st b = some r ∧ ∀ k, ∀ x ∈ partsOf r k, x.1 = b ∨ Passed st x.1
theorem Stock.start (x : τ) : Stock C (State.start x : State Γ τ) :=
  ⟨Reach.batches (cap := 0) (E := fun _ _ _ => 0) (T := fun _ _ => 0) (.start x), fun _ _ _ e => (e rfl).elim, fun _ _ => nofun,
    fun _ _ e => (e rfl).elim⟩
theorem Stock.calm (I : Stock C st) (h : Calm st st') : Stock C st' := by
  obtain ⟨_, _, _, party, _, _, _, _, _, _⟩ := st'
  obtain ⟨rfl, -, t⟩ : _ = st.batches ∧ _ ∧ ∀ j, Thin (st.party j) (party j) := h
  refine ⟨⟨I.batches.flags, fun g => ?_⟩, fun j k x e => I.held j k x ((t j).2.1 k x e), fun j a e => I.ready j a ((t j).2.2 a e),
    fun j b e => I.joined j b (mt ((t j).1 b).2 e)⟩
  obtain ⟨r, e, c, k⟩ := I.batches.going g
  exact ⟨r, e, c, fun j hj hc => mt ((t j).1 _).1 (k j hj hc)⟩
variable {cap : ℕ} {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops}
/-- A step that moves no party. -/
theorem Stock.fixed (I : Stock C st) (h : Next C cap E T st st') (e : st'.party = st.party) : Stock C st' := by
  have g := h.keeps
  refine ⟨I.batches.step h, fun j k x q => g.passed (I.held j k x (e ▸ q)), fun j a q => ?_, fun j b q => ?_⟩
  · exact (I.ready j a (e ▸ q)).imp g.passed g.isAttempt
  · obtain ⟨r, hr, k⟩ := I.joined j b (e ▸ q)
    exact ⟨r, g.req hr, fun i x hx => (k i x hx).imp_right g.passed⟩
theorem Stock.join (I : Stock C st) {i b B} (hB : st.batches[b]? = some B) (hi : i ∉ C) (m : MayJoin st i b B.req) :
    Stock C (put st i (joinAt (st.party i) b B.req)) := by
  have old (k x) (hx : x ∈ partsOf B.req k) (n : x.1 ≠ b) : Passed st x.1 := by
    have := (m.2.2.2 k).2 x hx
    rw [if_neg n] at this
    exact I.held i k x (by simp [this.1])
  refine ⟨I.batches.step (cap := 0) (E := fun _ _ _ => 0) (T := fun _ _ => 0) (.join i b B hB hi m), fun j k x q => ?_, fun j a q => ?_,
    fun j c q => ?_⟩ <;> by_cases e : j = i
  · subst e
    simp only [put, update_self, joinAt] at q
    split_ifs at q with n
    exacts [old k x n.1 n.2, I.held j k x q]
  · exact I.held j k x (by simpa only [put, update_of_ne e] using q)
  · subst e; exact I.ready j a (by simpa only [put, update_self, joinAt] using q)
  · exact I.ready j a (by simpa only [put, update_of_ne e] using q)
  · subst e
    by_cases d : c = b
    · subst d; exact ⟨_, reqOf_eq (st := st) hB, fun k x hx => (Classical.em _).imp_right (old k x hx)⟩
    · exact I.joined j c (by simpa only [put, update_self, joinAt, update_of_ne d] using q)
  · exact I.joined j c (by simpa only [put, update_of_ne e] using q)
theorem Stock.verdict (I : Stock C st) {i b B} {pass : Bool} (hB : st.batches[b]? = some B) (hi : i ∉ C)
    (jn : (st.party i).joined b = some true) (p : pass → B.going ∧ !B.spoiled) :
    Stock C { put st i ((st.party i).verdict b B.req pass) with batches := st.batches.set b { B with passed := B.passed || pass } } := by
  have h : Next C 0 (fun _ _ _ => 0) (fun _ _ => 0) st _ := .verdict i b B pass hB hi jn p
  have g := h.keeps
  have now (e : pass = true) : Passed ({ put st i ((st.party i).verdict b B.req pass) with
      batches := st.batches.set b { B with passed := B.passed || pass } } : State Γ τ) b :=
    ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hB).1, by simp [e]⟩
  refine ⟨I.batches.step h, fun j k x q => ?_, fun j a q => ?_, fun j c q => ?_⟩
  · by_cases e : j = i
    · subst e
      simp only [put, update_self, Local.verdict] at q
      by_cases n : x.1 = b ∧ x.2 < newOf B.req k
      · exact n.1 ▸ now (by grind)
      · exact g.passed (I.held j k x (by grind))
    · exact g.passed (I.held j k x (by simpa only [put, update_of_ne e] using q))
  · by_cases e : j = i
    · subst e
      simp only [put, update_self, Local.verdict] at q
      split_ifs at q with n
      · exact ⟨n.2.1 ▸ now n.1, _, n.2.1 ▸ g.req (reqOf_eq hB), n.2.2⟩
      · exact (I.ready j a q).imp g.passed g.isAttempt
    · exact (I.ready j a (by simpa only [put, update_of_ne e] using q)).imp g.passed g.isAttempt
  · have : (st.party j).joined c ≠ none := by
      by_cases e : j = i
      · subst e
        by_cases d : c = b
        · simp [d, jn]
        · simpa only [put, update_self, Local.verdict, update_of_ne d] using q
      · simpa only [put, update_of_ne e] using q
    obtain ⟨r, hr, k⟩ := I.joined j c this
    exact ⟨r, g.req hr, fun i x hx => (k i x hx).imp_right g.passed⟩
/-- The parts of a batch that has passed come from batches that have passed. -/
theorem Stock.part (I : Stock C st) (hC : #C ≤ Γ.f) {b r k x} (p : Passed st b) (hr : reqOf st b = some r) (hx : x ∈ partsOf r k) :
    Passed st x.1 := by
  obtain ⟨r', e, c, jn⟩ := I.batches.going (I.batches.passed p)
  obtain ⟨j, hj, hc⟩ : ∃ j ∈ r'.prep, j ∉ C := by
    by_contra n
    have : r'.prep ⊆ C := fun j hj => by_contra fun q => n ⟨j, hj, q⟩
    have := card_le_card this
    omega
  obtain ⟨r'', e', o⟩ := I.joined j b (jn j hj hc)
  obtain rfl : r'' = r := Option.some.inj (e'.symm.trans hr)
  exact (o k x hx).elim (fun q => q ▸ p) id

/-! ## One batch changes -/

theorem flag_set (φ : Batch Γ.N → Bool) {l : List (Batch Γ.N)} {b c : ℕ} {B B' : Batch Γ.N} (h : l[b]? = some B) :
    (∃ D, (l.set b B')[c]? = some D ∧ φ D = true) ↔ if c = b then φ B' = true else ∃ D, l[c]? = some D ∧ φ D = true := by
  split_ifs with e
  · subst e; simp [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1]
  · rw [List.getElem?_set_ne (Ne.symm e)]
theorem flag_same (φ : Batch Γ.N → Bool) {l : List (Batch Γ.N)} {b c : ℕ} {B B' : Batch Γ.N} (h : l[b]? = some B) (e : φ B' = φ B) :
    (∃ D, (l.set b B')[c]? = some D ∧ φ D = true) ↔ ∃ D, l[c]? = some D ∧ φ D = true := by
  rw [flag_set φ h]
  split_ifs with q
  · subst q; simp [h, e]
  · rfl
theorem flag_name (φ : Batch Γ.N → Bool) {l : List (Batch Γ.N)} {c : ℕ} {B : Batch Γ.N} (e : φ B = false) :
    (∃ D, (l ++ [B])[c]? = some D ∧ φ D = true) ↔ ∃ D, l[c]? = some D ∧ φ D = true := by
  refine ⟨fun ⟨D, h, q⟩ => ⟨D, ?_, q⟩, fun ⟨D, h, q⟩ => ⟨D, ?_, q⟩⟩
  · rw [List.getElem?_append] at h
    split_ifs at h
    · exact h
    · obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? h); simp [e] at q
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
theorem reqs_set {l : List (Batch Γ.N)} {b : ℕ} {B B' : Batch Γ.N} (h : l[b]? = some B) (e : B'.req = B.req) :
    (l.set b B').map (·.req) = l.map (·.req) := List.ext_getElem? fun c => by
  rw [List.getElem?_map, List.getElem?_map]
  by_cases q : b = c
  · subst q; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, h]; simp [e]
  · rw [List.getElem?_set_ne q]
end Stock

/-! ## The rules on items and runs -/

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q : Type} {R : Q → Type} {cap : ℕ} {H : Bytes → Out} {a : Rho × Mat} {s : Pair}
theorem calm_settle (A r) {st₀ : State Γ (Held ρ)} (st : State Γ (Held ρ)) (k : Calm st₀ st) :
    Leaves (Calm st₀) (settle Γ ρ (trueValues (Q := Q) (R := R) Γ.N ρ Γ.σ A s) r st) := by
  unfold settle
  generalize r.attempts = as
  induction as generalizing st with
  | nil => exact k
  | cons x as ih =>
    rw [List.foldlM_cons]
    split_ifs
    · exact ih { st with settled := update st.settled x (some r.msg), signed := r.msg :: st.signed } k
    · exact ih _ k
/-- The asks that change no batch. -/
def Soft : Robust.Ask Γ ρ → Prop
  | .approve .. | .start .. | .reply .. | .audit .. | .closeRun .. | .closeAttempt .. | .drop .. | .restart _ => True
  | _ => False
theorem calm_memory {x} (h : Soft x) (st : State Γ (Held ρ)) :
    Leaves (fun r => Calm st r.2) (memory (G := G) (Q := Q) (R := R) ρ cap (fun y => pure (H y)) a s x st) := by
  have put {i p} (h : Thin (st.party i) p) : Calm st { st with party := update st.party i p } := calm_of rfl rfl rfl h
  have sets {st' : State Γ (Held ρ)} (k : Calm st st') (r) (c : Prop) [Decidable c] : Leaves (fun r => Calm st r.2)
      (if c then (Robust.Answer.done (ρ := ρ), ·) <$> settle Γ ρ (trueValues (Q := Q) (R := R) Γ.N ρ Γ.σ a.2 s) r st'
        else pure (.done, st')) := by
    split_ifs
    · exact leaves_map (calm_settle _ _ _ k) fun _ => id
    · exact k
  cases x with
  | name | join | go | top | look | audited | spoil | verdict => exact h.elim
  | approve i msg => exact put (.refl _)
  | start i r =>
    simp only [memory, host]
    by_cases k : i ∉ G.corrupt ∧ MayStart st i r
    · rw [if_pos k]
      have t : Thin (st.party i) (startAt (st.party i) r) := ⟨fun _ => .rfl, fun c x => ?_, fun y => ?_⟩
      · exact sets (put t) _ _
      · have := k.2.2.2.2.2.2.2.2.1 x; simp only [startAt]; grind
      · simp only [startAt]; split_ifs <;> simp
    · rw [if_neg k]; exact .refl _
  | reply i n x =>
    simp only [memory, challenges_eq _ fun _ => rfl, pure_bind]; split
    · split
      · exact calm_of rfl rfl rfl (thin_act ..)
      · exact put (thin_act ..)
    · exact .refl _
  | audit i l =>
    simp only [memory, host]; split_ifs
    · exact put (.refl _)
    · exact .refl _
  | closeRun i n =>
    simp only [memory, host]; split
    · split_ifs
      · exact put (thin_closeRun ..)
      · exact .refl _
    · exact .refl _
  | closeAttempt i y =>
    simp only [memory, host]; split_ifs
    · exact put (thin_close ..)
    · exact .refl _
  | drop i k y =>
    simp only [memory, host]; split_ifs
    · refine put (p := dropAt (st.party i) k y) ⟨fun _ => .rfl, fun k' y' => ?_, fun _ => id⟩
      rw [dropAt_hold]; split_ifs <;> simp
    · exact .refl _
  | restart i => exact put ⟨fun _ => by simp, fun _ _ e => (e rfl).elim, fun _ => nofun⟩
/-- A batch that goes on changes the values under its own names only, and notes the parts of its attempts. -/
theorem go_values (A b r z n) (h : Held ρ) : Leaves (fun h' : Held ρ => (∀ x : Name, x.1 ≠ b → h'.kept x = h.kept x ∧ h'.fresh x = h.fresh x ∧
      h'.gate x = h.gate x ∧ h'.parts x = h.parts x ∧ h'.slot x = h.slot x) ∧ ∀ x : Name, x.1 = b → h'.parts x = r.attempts.getD x.2 default)
    ((trueValues (Q := Q) (R := R) Γ.N ρ Γ.σ A s).go b r z n h) :=
  leaves_then fun _ => leaves_then fun _ => leaves_then fun _ => leaves_then fun _ => leaves_then fun _ =>
    ⟨fun _ e => ⟨if_neg e, if_neg e, if_neg e, if_neg e, if_neg e⟩, fun _ e => if_pos e⟩
end ExactSeeds.Robust.Proof.Acc
