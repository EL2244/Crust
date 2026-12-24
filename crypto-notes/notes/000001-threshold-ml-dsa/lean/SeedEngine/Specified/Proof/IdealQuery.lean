import SeedEngine.Specified.Proof.IdealFit
import SeedEngine.Specified.Proof.ClockBase
/-! The ideal code in query form: a step first reads the streams that it may need. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Common Finset Function Classical Setting
open SeedEngine.Keyed.Proof (entries entries_table IsFix Ends.congr Ends.map Ends.map' Ends.seq Ends.pure Ends.calls Ends.mono
  Ends.bind Ends.via Ends.and Ends.triv)
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {Y : Hashing G} {S : Streaming Y}

variable (S) in
/-- A whole stream for each label of the engine. -/
abbrev Raws := (u : G.Use) → S.long.Raw u

variable (S) in
/-- Reads each label of a list. All other labels get a fixed value. -/
def gather : List G.Use → HopsProg S (Raws S)
  | [] => pure (Classical.arbitrary _)
  | u :: l => do
    let a : S.long.Raw u ← call (R := HopsAns S) (.inr u)
    (update · u a) <$> gather l

/-- The tables of values that programs read from the streams. -/
def tablesOf (t : Raws S) : G.Program → G.Table := fun P => Answers.table fun u => S.read P u (t u)

/-- The labels that a step reads first. -/
def wanted (s : G.Sim × G.Func) (c : G.Call) : List G.Use := (univ.filter (Wanted s c)).toList

variable (S X M) in
/-- **The ideal code in query form.** -/
def idealCode : HopsCode S (G.Sim × G.Func)
  | .hash z, s => (·, s) <$> hashing S z
  | c, s => if s.1.known.isSome then gather S (wanted s c) >>= fun t => (joint X M c (onTables s (tablesOf t))).via (hashing S)
    else (joint X M c s).via (hashing S)

/-- The mark that known streams are named. -/
def idealMark (s : G.Sim × G.Func) : G.Sim × G.Func := onTables s (Classical.arbitrary _)

theorem idealCode_eq {c : G.Call} (hc : ∀ z, c ≠ .hash z) (s : G.Sim × G.Func) : idealCode X M S c s =
    if s.1.known.isSome then gather S (wanted s c) >>= fun t => (joint X M c (onTables s (tablesOf t))).via (hashing S)
    else (joint X M c s).via (hashing S) := by
  cases c <;> first | rfl | exact absurd rfl (hc _)

/-! ## The code is fit for the step -/

theorem gather_tails (l : List G.Use) : (gather S l).Calls hopsTails 0 := by
  induction l with
  | nil => trivial
  | cons u l ih => exact none_then (.call_zero rfl 0) fun _ => .map ih

theorem gather_seeds {l : List G.Use} (hl : l.Nodup) {J : Finset G.Use} (h : ∀ u ∈ l, hopsSeeds (.inr u) → u ∈ J) :
    (gather S l).Calls hopsSeeds #J := by
  induction l generalizing J with
  | nil => trivial
  | cons u l ih =>
    rw [List.nodup_cons] at hl
    cases e : hopsSeeds (G := G) (.inr u) with
    | false => exact .bind_le (a := 0) (.call_zero e 0) (fun _ => .map (ih hl.2 fun v hv => h v (List.mem_cons_of_mem _ hv))) (zero_add _).le
    | true =>
      have m := h u List.mem_cons_self e
      refine .bind_le (.call_one _) (fun _ => .map (ih (J := J.erase u) hl.2 fun v hv q =>
        mem_erase.2 ⟨fun c => hl.1 (c ▸ hv), h v (List.mem_cons_of_mem _ hv) q⟩)) ?_
      rw [card_erase_of_mem m]
      have := card_pos.2 ⟨u, m⟩
      omega

theorem gather_blind (short : Finset G.Tail) (l : List G.Use) : HopsBlind short (gather S l) :=
  .of_calls ((gather_tails l).of_le fun x => by rcases x with (_ | _ | _ | _) | _ <;> simp [hopsTails])

theorem gather_named {l : List G.Use} {D : Set G.Dg} (h : ∀ n U, .seed n U ∈ l → n ∈ D) :
    HopsNamed (gather S l) D fun _ D' => D' = D := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    exact ⟨fun n U e => h n U (e ▸ List.mem_cons_self), fun _ =>
      HopsNamed.map (ih fun n U m => h n U (List.mem_cons_of_mem _ m)) fun _ _ _ e => e⟩

theorem hashing_seeds {α : Type} (p : Prog G.Hash (Hash.Ans G) α) : (p.via (hashing S)).Calls hopsSeeds 0 :=
  Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun _ => .call_zero rfl _) (.none p 0)

theorem hashing_tails {α : Type} {p : Prog G.Hash (Hash.Ans G) α} {n : ℕ} (h : p.Calls (fun z => hopsTails (.inl z)) n) :
    (p.via (hashing S)).Calls hopsTails n :=
  (Prog.Calls.via (k := 1) (fun z => by rw [one_mul]; exact .call (Sum.inl z)) h).mono (one_mul _).le

theorem Gives.named {α : Type} {p : Prog G.Hash (Hash.Ans G) α} {D : Set G.Dg} {P : α → Set G.Dg → Prop} (h : Gives p D P) :
    HopsNamed (p.via (hashing S)) D P := by
  induction p generalizing D with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih =>
    intro a
    have e : hopsAdd D z a = D ∪ nameIn z a := by cases z <;> simp [hopsAdd, nameIn]
    rw [e]
    exact ih a (h a)

theorem IdealInv.on {D : Set G.Dg} {s : G.Sim × G.Func} (h : IdealInv X D s) (T : G.Program → G.Table) :
    IdealInv X D (onTables s T) := ⟨h.1, h.2.stand, h.2.went, h.2.records⟩

theorem IdealInv.wanted {D : Set G.Dg} {s : G.Sim × G.Func} (h : IdealInv X D s) {c : G.Call} {n : G.Dg} {U : G.Sets}
    (m : .seed n U ∈ wanted s c) : n ∈ D := by
  rcases (mem_filter.1 (mem_toList.1 m)).2 n U rfl with e | e
  · have run {i k} (e : (match s.1.runs i k with | .joining L | .live L => some L.view.rid | _ => none) = some n) : n ∈ D := by
      split at e <;> cases e
      exacts [(h.1 _ _ _ (.inl ‹_›)).2, (h.1 _ _ _ (.inr ‹_›)).2]
    cases c <;> first | exact run e | cases e
  · cases c with
    | peek i k b =>
      obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 e
      exact h.2.went _ _ _ a
    | join i k y d => exact h.2.stand _ _ _ e
    | reply i k y d => exact h.2.stand _ _ _ e
    | verdict i k y => exact h.2.stand _ _ _ e
    | _ => cases e

theorem wanted_seeds (s : G.Sim × G.Func) (c : G.Call) :
    (gather S (wanted s c)).Calls hopsSeeds (3 * Fintype.card G.Sets * c.reads.toNat) := by
  let J : Finset G.Use := (((viewName s.1 c).toFinset ∪ (funcName s.2 c).toFinset) ×ˢ univ).image fun y => .seed y.1 y.2
  refine (gather_seeds (J := J) (nodup_toList _) fun u m q => ?_).mono (card_image_le.trans ?_)
  · cases u with
    | seed n U => exact mem_image.2 ⟨(n, U), by simpa using (mem_filter.1 (mem_toList.1 m)).2 n U rfl, rfl⟩
    | _ => cases q
  · rw [card_product, card_univ]
    have one (o : Option G.Dg) : #o.toFinset ≤ 1 := by cases o <;> simp
    cases e : c.reads with
    | true =>
      have := (card_union_le _ _).trans (add_le_add (one (viewName s.1 c)) (one (funcName s.2 c)))
      simp only [Bool.toNat_true, mul_one]
      exact Nat.mul_le_mul_right _ (by omega)
    | false => cases c <;> cases e <;> simp [viewName, funcName, runOf]

theorem idealFit {short : Finset G.Tail} (h : ∀ x y, X.parse x = some y → ∀ t ∉ short,
    (∀ r u, y.prog.coins r (u, t) = y.prog.coins r (0, t)) ∧ ∀ b u, y.prog.expand b (u, t) = y.prog.expand b (0, t)) :
    HopsFit short (idealCode X M S) idealMark idealStage (IdealInv X) where
  hash _ _ := rfl
  tails c s := by
    by_cases hc : ∃ z, c = .hash z
    · obtain ⟨z, rfl⟩ := hc
      exact .map ((Prog.Calls.call_one _).mono (by simp [Call.active]))
    · rw [idealCode_eq fun z e => hc ⟨z, e⟩]
      exact .ite (.bind_le (gather_tails _) (fun _ => hashing_tails (joint_tails ..)) (zero_add _).le) (hashing_tails (joint_tails ..))
  seeds c s := by
    by_cases hc : ∃ z, c = .hash z
    · obtain ⟨z, rfl⟩ := hc
      exact .map (.call_zero rfl _)
    · rw [idealCode_eq fun z e => hc ⟨z, e⟩]
      exact .ite (.bind (b := 0) (wanted_seeds s c) fun _ => hashing_seeds _) ((hashing_seeds _).mono (Nat.zero_le _))
  mono _ _ _ l i := i.mono l
  fix _ _ i := i.on _
  blind D s c hc i := by
    rw [idealCode_eq hc]
    split
    exacts [(gather_blind ..).bind fun _ => joint_blind h hc (i.on _).1, joint_blind h hc i.1]
  named D s c i := by
    by_cases hc : ∃ z, c = .hash z
    · obtain ⟨z, rfl⟩ := hc
      exact fun a => i.mono (subset_hopsAdd D z a)
    · rw [idealCode_eq fun z e => hc ⟨z, e⟩]
      split
      · exact (gather_named fun n U m => i.wanted m).bind fun t D' _ e => e ▸ (joint_gives c (i.on _)).named
      · exact (joint_gives c i).named
  stage D s i n t h e := by
    obtain ⟨L, a, rfl⟩ := simStage_some e
    exact (h.1 i n L a).2

/-! ## The query form is the ideal code -/
section Answered
variable {Q : Type} {R : Q → Type} (hash : (z : G.Hash) → Prog Q R (Hash.Ans G z)) (ρ : Raws S)

/-- Reads are answered from `ρ`, and calls of the hash by `hash`. -/
def answer : (q : HopsQuery G) → Prog Q R (HopsAns S q)
  | .inl z => hash z
  | .inr u => pure (ρ u)

theorem gather_answer (l : List G.Use) : ∃ a : Raws S, (gather S l).via (answer hash ρ) = pure a ∧ ∀ u ∈ l, a u = ρ u := by
  induction l with
  | nil => exact ⟨_, rfl, nofun⟩
  | cons u l ih =>
    obtain ⟨a, e, ha⟩ := ih
    refine ⟨update a u (ρ u), ?_, fun v hv => ?_⟩
    · simp only [gather, via_bind, via_call, answer, pure_bind, via_map, e, map_pure]
    · by_cases c : v = u
      · subst c; exact update_self ..
      · rw [update_of_ne c]; exact ha v ((List.mem_cons.1 hv).resolve_left c)

theorem hashing_answer {α : Type} (p : Prog G.Hash (Hash.Ans G) α) : (p.via (hashing S)).via (answer hash ρ) = p.via hash := by
  rw [via_via]
  simp only [via_call, answer]

/-- The state with the tables of `ρ`, once streams are named. -/
def settle (s : G.Sim × G.Func) : G.Sim × G.Func := if s.1.known.isSome then onTables s (tablesOf ρ) else s

theorem joint_known {c : G.Call} (hc : ¬ IsFix c) (s : G.Sim × G.Func) :
    Common.Leaves (fun r => r.2.1.known = s.1.known ∧ r.2.2.known = s.2.known) (joint X M c s) :=
  Ends.map' (Ends.and (leaves_serve _ (front_known hc s.1) s.2) (leaves_serve_on (I := fun f => f.known = s.2.known)
    (fun x f a i => Ends.mono (both_known (fun k e => by subst e; exact a) f) fun _ e => e.trans i) (front_allowed hc s.1) rfl))
    fun _ e => e

/-- Both marks that streams are named have the value `b`. -/
def Marked (b : Bool) (s : G.Sim × G.Func) : Prop := s.1.known.isSome = b ∧ s.2.known.isSome = b

theorem code_marked {c : G.Call} (hc : ¬ IsFix c) {b : Bool} {s : G.Sim × G.Func} (h : Marked b s) :
    Common.Leaves (fun r => Marked b r.2) (idealCode X M S c s) := by
  by_cases q : ∃ z, c = .hash z
  · obtain ⟨z, rfl⟩ := q
    exact fun _ => h
  · rw [idealCode_eq fun z e => q ⟨z, e⟩]
    split
    · next k =>
      obtain rfl : b = true := h.1.symm.trans k
      exact Ends.seq _ fun t => Ends.via (Ends.mono (joint_known hc _) fun r e => ⟨by rw [e.1]; rfl, by rw [e.2]; rfl⟩) _
    · exact Ends.via (Ends.mono (joint_known hc _) fun r e => ⟨e.1 ▸ h.1, e.2 ▸ h.2⟩) _

theorem code_step {c : G.Call} (hc : ¬ IsFix c) (s : G.Sim × G.Func) :
    (fun r => (r.1, settle ρ r.2)) <$> (idealCode X M S c s).via (answer hash ρ) = (joint X M c (settle ρ s)).via hash := by
  by_cases q : ∃ z, c = .hash z
  · obtain ⟨z, rfl⟩ := q
    show _ = ((·, settle ρ s) <$> call z).via hash
    simp only [idealCode, via_map, via_call, answer, Functor.map_map]
  rw [idealCode_eq fun z e => q ⟨z, e⟩]
  by_cases k : s.1.known.isSome
  · obtain ⟨a, e, ha⟩ := gather_answer hash ρ (wanted s c)
    rw [if_pos k, via_bind, e, pure_bind, hashing_answer, settle, if_pos k, ← joint_local hc s (tablesOf a) (tablesOf ρ) fun P u w => by
      simp only [tablesOf, entries_table, ha u (mem_toList.2 (mem_filter.2 ⟨mem_univ _, w⟩))], ← via_map]
    refine congrArg (Prog.via hash) (Ends.congr (joint_known hc _) fun r b => ?_)
    have : r.2.1.known.isSome := by rw [b.1]; rfl
    simp only [comp, settle, if_pos this]
  · rw [if_neg k, hashing_answer, settle, if_neg k, ← via_map]
    refine congrArg (Prog.via hash) ((Ends.congr (f' := pure) (joint_known hc _) fun r b => ?_).trans (bind_pure _))
    have : ¬ r.2.1.known.isSome := by rwa [b.1]
    simp only [comp, settle, if_neg this]
    rfl

/-- The same for a program that names no streams. -/
theorem code_serve {α : Type} {p : Prog G.Call (Call.Ans G) α} (hp : p.Calls (fun c => IsFix c) 0) (s : G.Sim × G.Func) :
    (fun r => (r.1, settle ρ r.2)) <$> (p.serve (idealCode X M S) s).via (answer hash ρ) =
      (p.serve (joint X M) (settle ρ s)).via hash := by
  rw [via_serve, via_serve]
  exact serve_abs_on (settle ρ) (I := fun _ => True) (fun c s a _ => code_step hash ρ a s) (fun _ _ _ _ => Ends.triv _)
    (hp.of_le fun c => by simp) trivial
end Answered

end SeedEngine.Specified.Proof
