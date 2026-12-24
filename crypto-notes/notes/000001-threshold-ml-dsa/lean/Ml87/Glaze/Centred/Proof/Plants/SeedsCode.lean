import Ml87.Glaze.Centred.Proof.Plants.SeedsTable
-- A copy of `Glaze.Centred.Proof.Plants.SeedsCode` at the constants of ML-DSA-87.
/-! # Hidden seeds: the code of the levels 3 and 4 -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Seeding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {ρ : Row} {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α β : Type}

/-! ## Programs side by side -/
/-- The translation of `p` follows `p'`, with results in the relation `L`. -/
structure Rel (ω : Ω Γ.ρ) (L : α → β → Prop) (p : OnLow π Γ R₀ α) (p' : OnLow π Γ R₀ β) : Prop where
  le : ∀ T G G', (∀ a b T, L a b → G (a, T) ≤ G' (b, T)) → mean (lawWith (ro Low.law) (p.via (tr ω)) T) G ≤ mean (lawWith (ro Low.law) p' T) G'
namespace Rel
variable {ω : Ω Γ.ρ} {L : α → β → Prop} {α' β' : Type} {L' : α' → β' → Prop} {p : OnLow π Γ R₀ α} {p' : OnLow π Γ R₀ β}
theorem pure {a b} (h : L a b) : Rel ω L (pure a : OnLow π Γ R₀ α) (pure b) := ⟨fun T _ _ e =>
  (mean_pure ..).trans_le ((e _ _ T h).trans (Eq.ge (mean_pure ..)))⟩
theorem bind (h : Rel ω L p p') {f : α → OnLow π Γ R₀ α'} {f' : β → OnLow π Γ R₀ β'} (h' : ∀ a b, L a b → Rel ω L' (f a) (f' b)) :
    Rel ω L' (p >>= f) (p' >>= f') := ⟨fun T G G' e => by
  rw [via_bind, mean_lawWith_seq, mean_lawWith_seq]
  exact h.le T _ _ fun a b T l => (h' a b l).le T G G' e⟩
theorem seq {p p' : OnLow π Γ R₀ α} (h : Rel ω Eq p p') {f : α → OnLow π Γ R₀ α'} {f' : α → OnLow π Γ R₀ β'} (h' : ∀ a, Rel ω L' (f a) (f' a)) :
    Rel ω L' (p >>= f) (p' >>= f') := h.bind fun a _ e => e ▸ h' a
theorem map (h : Rel ω L p p') {f : α → α'} {f' : β → β'} (h' : ∀ a b, L a b → L' (f a) (f' b)) : Rel ω L' (f <$> p) (f' <$> p') :=
  h.bind (f := fun a => Pure.pure (f a)) (f' := fun b => Pure.pure (f' b)) fun a b l => pure (h' a b l)
theorem of_eq {p p' : OnLow π Γ R₀ α} (h : p.via (tr ω) = p') : Rel ω Eq p p' := ⟨fun _ _ _ e => h ▸ mean_mono _ fun r _ => e r.1 r.1 r.2 rfl⟩
theorem sample (l : PMF α) : Rel ω Eq (sample l : OnLow π Γ R₀ α) (sample l) := of_eq rfl
theorem closed (c : Prog Empty Nil α) : Rel ω Eq (closed c : OnLow π Γ R₀ α) (closed c) :=
  of_eq ((via_via ..).trans (congrArg c.via (funext fun x => x.elim)))
theorem each {n} {L : Fin n → α → β → Prop} {f : Fin n → OnLow π Γ R₀ α} {f' : Fin n → OnLow π Γ R₀ β} (h : ∀ j, Rel ω (L j) (f j) (f' j)) :
    Rel ω (fun v v' => ∀ j, L j (v j) (v' j)) (each n f) (each n f') := by
  induction n with
  | zero => exact pure fun j => j.elim0
  | succ n ih => exact (h 0).bind fun _ _ a => (ih fun j => h j.succ).bind fun _ _ b => pure fun j => Fin.cases a b j
theorem beside {i d d'} {L : Party Γ.ρ → α → β → Prop} {f : Party Γ.ρ → OnLow π Γ R₀ α} {f' : Party Γ.ρ → OnLow π Γ R₀ β} (hd : L i d d')
    (h : ∀ j ≠ i, Rel ω (L j) (f j) (f' j)) : Rel ω (fun v v' => ∀ j, L j (v j) (v' j)) (beside i d f) (beside i d' f') := each fun j => by
  split
  · next m => exact h j (ne_of_mem_erase m)
  · next m => obtain rfl : j = i := by simpa using m
              exact pure hd
theorem mono {L' : α → β → Prop} (h : Rel ω L p p') (i : ∀ a b, L a b → L' a b) : Rel ω L' p p' := ⟨fun T G G' e => h.le T G G' fun a b T l => e a b T (i a b l)⟩
/-- A uniform pad hides what it is added to. -/
theorem pad (s s' : Box Γ.ρ) : Rel ω (fun a b => s + a = s' + b) (Common.sample (Common.unif (Box Γ.ρ)) : OnLow π Γ R₀ _) (Common.sample (Common.unif _)) := ⟨fun T G G' e => by
  refine ((sample _).le T G (fun r => G' (s - s' + r.1, r.2)) fun a b T l => e _ _ T (by rw [l]; abel)).trans (le_of_eq ?_)
  rw [mean_lawWith_sample, mean_lawWith_sample]
  exact (mean_unif_equiv (Equiv.addLeft (s - s')) fun a => G' (a, T))⟩
end Rel
variable {C : Finset (Party Γ.ρ)} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {ω : Ω Γ.ρ}
theorem rel_pad (i j cm e) : Rel ω Eq (padAt C 4 z u i j cm e) (padAt C 3 z u i j cm e) := by
  unfold padAt; cases linkOf C z j e.1 <;> exact .of_eq rfl
theorem rel_tag (i j cm e x) : Rel ω Eq (tagAt C 4 z u i j cm e x) (tagAt C 3 z u i j cm e x) := by
  unfold tagAt; cases linkOf C z j e.1 <;> exact .of_eq rfl
theorem rel_same (sid i j e x) : Rel ω Eq (sameAt C 4 z u sid i j e x) (sameAt C 3 z u sid i j e x) := by
  unfold sameAt; cases linkOf C z i e.1 <;> exact .of_eq rfl

/-! ## The notes of level 3 -/
def fillSec (ω : Ω ρ) (s : Sec π ρ) : Sec π ρ := { s with seeds U := (s.origin U).elim (s.seeds U) fun cm => some (ω (cm, U)) }
def fill (ω : Ω ρ) (b : Notes π ρ) : Notes π ρ := { b with sec x := fillSec ω (b.sec x) }
theorem conc_name (s : Sec π Γ.ρ) (sid G) : conc ω (s.name sid G) = among (fillSec ω s).seeds G := funext fun U => by
  simp only [conc, Sec.name, among, fillSec]
  split
  · next h => cases s.origin U <;> simp [h]
  · next h => simp [h]
theorem conc_open {s : Sec π Γ.ρ} {sid G} (h : ¬ (s.name sid G).Hidden) : conc ω (s.name sid G) = among s.seeds G := funext fun U => by
  have : (s.name sid G).2.2.2 U = none := by_contra fun c => h ⟨U, c⟩
  simp only [conc, this, Option.elim_none]
  simp only [Sec.name, among] at this ⊢
  split <;> simp_all
theorem rel_root (s : Sec π Γ.ρ) (sid G) : Rel ω Eq (rootAt (R₀ := R₀) 4 s sid G) (rootAt 3 (fillSec ω s) sid G) := by
  rw [rootAt, rootAt, if_neg (c := 4 ≤ 3 ∧ _) (by simp), ← conc_name s sid]
  split
  · exact .of_eq (bind_ret _)
  · next h => rw [conc_open fun c => h ⟨le_rfl, c⟩]; exact .of_eq rfl
/-- The root of the group was read. -/
def Filled (T : Tb π Γ R₀) (s : Sec π Γ.ρ) (sid : Dig) (G : Finset (Party Γ.ρ)) : Prop :=
  if (s.name sid G).Hidden then T (.root (s.name sid G)) ≠ none else T (.pub (.root sid G (among s.seeds G))) ≠ none
theorem same_name {T : Tb π Γ R₀} (g : ¬ Bad ω T) {s t : Sec π Γ.ρ} {sid G} (hs : Filled T s sid G) (ht : Filled T t sid G) :
    among (fillSec ω s).seeds G = among (fillSec ω t).seeds G ↔ s.name sid G = t.name sid G := by
  rw [← conc_name s sid, ← conc_name t sid]
  refine ⟨fun e => by_contra fun ne => ?_, fun e => by rw [e]⟩
  have half {s t : Sec π Γ.ρ} (hs : Filled T s sid G) (ht : Filled T t sid G) (e : conc ω (s.name sid G) = conc ω (t.name sid G)) (ne : s.name sid G ≠ t.name sid G)
      (a : (s.name sid G).Hidden) : False := by
    rw [Filled, if_pos a] at hs
    refine g ⟨_, hs, ?_⟩
    unfold Filled at ht; split at ht
    · exact .inr ⟨_, ne.symm, ht, congrArg (Ora₅.root sid G) e.symm⟩
    · next b => rw [← conc_open (ω := ω) b, ← e] at ht; exact .inl ht
  by_cases a : (s.name sid G).Hidden
  · exact half hs ht e ne a
  by_cases b : (t.name sid G).Hidden
  · exact half ht hs e.symm (Ne.symm ne) b
  have o {n : Name Γ.ρ} (a : ¬ n.Hidden) : n.2.2.2 = fun _ => none := funext fun U => by_contra fun c => a ⟨U, c⟩
  refine ne (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun U => ?_) ((o a).trans (o b).symm))))
  simpa only [conc, o a, o b, Option.elim_none] using congrFun e U
variable (C) in
/-- What level 4 keeps beside the notes of the safe. -/
structure Keep (b : Notes π Γ.ρ) (T : Tb π Γ R₀) : Prop where
  fine : b.Fine C 4
  names : ∀ n, T (.root n) ≠ none → n.Hidden ∧ ∃ x, (b.sec x).sid = some n.1 ∧ x.1 ∈ n.2.1 ∧ n = (b.sec x).name n.1 n.2.1 ∧ (#n.2.1 ≤ 2 ∨ (b.sec x).stage = 4)
  read : ∀ x sid, (b.sec x).sid = some sid → ∀ j, Filled T (b.sec x) sid {x.1, j}
  active : ∀ x U cm j, (b.sec x).origin U = some cm → Deals j U → (b.sec (j, cm)).stage ≠ 0
  mail : ∀ j cm i, b.mail (j, cm, i) ≠ none → (b.sec (j, cm)).stage ≠ 0
  first : ∀ x U, (b.sec x).stage = 1 → (b.sec x).seeds U ≠ none → Deals x.1 U
/-- Equal answers, and the notes of level 3. -/
abbrev Fills (ω : Ω Γ.ρ) (r r' : α × Notes π Γ.ρ) : Prop := r' = (r.1, fill ω r.2)
theorem fills {a : α} {b : Notes π Γ.ρ} {x s s' o m d} (h : s' = fillSec ω s) : Fills ω (a, ⟨update b.sec x s, o, m, d⟩) (a, ⟨update (fill ω b).sec x s', o, m, d⟩) :=
  h ▸ congrArg (a, Notes.mk · o m d) (funext fun y => (apply_update (fun _ => fillSec ω) b.sec x s y).symm)

/-! ## The calls -/
variable {b : Notes π Γ.ρ} {T : Tb π Γ R₀}
/-- Round 1 after the draw of the seeds. -/
def rest (C : Finset (Party Γ.ρ)) (k : ℕ) (z : Stock Γ π R₀) (u : Link Γ R₀ → Shared32) (i : Party Γ.ρ) (cm : Dig) (count : ℕ) (keys : Listed Γ π) (b : Notes π Γ.ρ) (s : Box Γ.ρ) :
    OnLow π Γ R₀ ((Party Γ.ρ → Option (Parcel π Γ.ρ)) × Notes π Γ.ρ) := do
  let e ← beside i none fun j => do
    let e : Capsule π ← if h : j ∉ C ∧ count < R₀ then pure ((z.link (⟨count, h.2⟩, i, j)).1, 0) else closed (π.kem.encaps (keys j).2)
    let box := Box.only i j (s + (← if 2 ≤ k ∧ j ∉ C then sample (Common.unif _) else padAt C k z u i j cm e))
    pure (some (e, (⟨e.1, box, ← if 2 ≤ k ∧ j ∉ C then sample (Common.unif _) else tagAt C k z u i j cm e box⟩ : Parcel π Γ.ρ)))
  pure (fun j => (e j).map (·.2), { b with
    sec := update b.sec (i, cm) {
      stage := 1, sent j := (e j).map (·.1), seeds U := if Deals i U then some (s U) else none, origin U := if C ⊆ U.1 ∧ Deals i U then some cm else none }
    mail y := if y.1 = i ∧ y.2.1 = cm ∧ y.2.2 ∉ C then (e y.2.2).map fun p => (p.2.ct, p.2.box, p.2.tag) else b.mail y })
def blanked (C : Finset (Party Γ.ρ)) (s : Box Γ.ρ) : Box Γ.ρ := fun U => if C ⊆ U.1 then 0 else s U
theorem dealing_four (i cm count keys) : dealing C 4 z u i cm count keys b = sample (Common.unif _) >>= fun s => rest C 4 z u i cm count keys b (blanked C s) := by
  unfold dealing rest blanked; simp only [le_refl, true_and]
theorem dealing_three (i cm count keys) : dealing C 3 z u i cm count keys b = sample (Common.unif _) >>= rest C 3 z u i cm count keys b := by
  unfold dealing rest; simp only [show ¬ 4 ≤ 3 by omega, false_and, if_false]
theorem rel_rest {i cm count keys s} (h : ∀ U, C ⊆ U.1 → Deals i U → ω (cm, U) = s U) :
    Rel ω (Fills ω) (rest C 4 z u i cm count keys b (blanked C s)) (rest C 3 z u i cm count keys (fill ω b) s) := by
  refine (Rel.beside (L := fun _ => Eq) rfl fun j _ => ?_).bind fun e e' l => .pure ?_
  · have tail (e : Capsule π) : Rel ω Eq (if 2 ≤ 4 ∧ j ∉ C then sample (Common.unif _) >>= fun p => (if 2 ≤ 4 ∧ j ∉ C then sample (Common.unif _) >>= fun t =>
          pure (some (e, (⟨e.1, Box.only i j (blanked C s + p), t⟩ : Parcel π Γ.ρ))) else tagAt C 4 z u i j cm e (Box.only i j (blanked C s + p)) >>= fun t =>
          pure (some (e, ⟨e.1, Box.only i j (blanked C s + p), t⟩))) else padAt C 4 z u i j cm e >>= fun p => (if 2 ≤ 4 ∧ j ∉ C then sample (Common.unif _) >>= fun t =>
          pure (some (e, ⟨e.1, Box.only i j (blanked C s + p), t⟩)) else tagAt C 4 z u i j cm e (Box.only i j (blanked C s + p)) >>= fun t =>
          pure (some (e, ⟨e.1, Box.only i j (blanked C s + p), t⟩)))) (if 2 ≤ 3 ∧ j ∉ C then sample (Common.unif _) >>= fun p => (if 2 ≤ 3 ∧ j ∉ C then sample (Common.unif _) >>= fun t =>
          pure (some (e, (⟨e.1, Box.only i j (s + p), t⟩ : Parcel π Γ.ρ))) else tagAt C 3 z u i j cm e (Box.only i j (s + p)) >>= fun t =>
          pure (some (e, ⟨e.1, Box.only i j (s + p), t⟩))) else padAt C 3 z u i j cm e >>= fun p => (if 2 ≤ 3 ∧ j ∉ C then sample (Common.unif _) >>= fun t =>
          pure (some (e, ⟨e.1, Box.only i j (s + p), t⟩)) else tagAt C 3 z u i j cm e (Box.only i j (s + p)) >>= fun t =>
          pure (some (e, ⟨e.1, Box.only i j (s + p), t⟩)))) := by
      by_cases c : j ∈ C
      · simp only [c, not_true, and_false, if_false]
        refine (rel_pad ..).seq fun p => ?_
        rw [show Box.only i j (blanked C s + p) = Box.only i j (s + p) from funext fun U => by
          simp only [Box.only, blanked, Pi.add_apply]; split
          · next d => rw [if_neg fun a => d.2 (a c)]
          · rfl]
        exact (rel_tag ..).seq fun _ => .pure rfl
      · simp only [c, not_false_eq_true, and_true, Nat.reduceLeDiff, if_true]
        exact (Rel.pad _ _).bind fun p p' l => by rw [l]; exact (Rel.sample _).seq fun _ => .pure rfl
    dsimp only
    split
    · exact tail _
    · exact (Rel.closed _).seq tail
  · obtain rfl : e = e' := funext l
    refine fills (congrArg (Sec.mk _ _ _ · _ _) (funext fun U => ?_))
    by_cases d : Deals i U <;> by_cases c : C ⊆ U.1 <;> simp [d, c, blanked, h]
theorem rel_take (k : Keep C b T) {i cm cms parcels} (o : b.Open C R₀ (.take i cm cms parcels)) :
    Rel ω (Fills ω) (taking C 4 z u i cm cms parcels b) (taking C 3 z u i cm cms parcels (fill ω b)) := by
  let L (j) (x x' : Option (Capsule π × Box Γ.ρ)) : Prop := x.map (·.1) = x'.map (·.1) ∧ (j = i → x = none) ∧ ∀ U, Deals j U → x ≠ none → x'.map (·.2 U) =
    if C ⊆ U.1 ∧ j ≠ i ∧ linkOf C z i (parcels j).ct ≠ none then some (ω (cms j, U)) else x.map (·.2 U)
  refine (Rel.beside (L := L) ⟨rfl, fun _ => rfl, fun _ _ h => absurd rfl h⟩ fun j ne => ?_).bind fun g g' l => .pure ?_
  · by_cases x : linkOf C z i (parcels j).ct = none
    · simp only [x, ne_eq, not_true, and_false, if_false]
      refine ((rel_tag ..).seq fun t => ?_ : Rel ω Eq _ _).mono fun a _ e => e ▸ ⟨rfl, (absurd · ne), fun U _ _ => by simp [x]⟩
      split
      exacts [(rel_pad ..).map fun _ _ e => e ▸ rfl, .pure rfl]
    · simp only [x, ne_eq, not_false_eq_true, and_true, Nat.reduceLeDiff, if_true]
      refine .pure ?_
      simp only [fill]
      by_cases m : b.mail (j, cms j, i) = some ((parcels j).ct, Box.only j i (parcels j).box, (parcels j).tag) <;> simp only [m, if_true, if_false]
      · refine ⟨rfl, (absurd · ne), fun U d _ => ?_⟩
        have st := k.mail j (cms j) i (by simp [m])
        by_cases c : C ⊆ U.1
        · simp [c, ne, x, fillSec, (k.fine.origin j (cms j) U).2 st c d]
        · have : (b.sec (j, cms j)).origin U = none := by_contra fun a => c ((k.fine.origin ..).1 a).1
          simp [c, fillSec, this]
      · exact ⟨rfl, fun _ => rfl, fun _ _ h => absurd rfl h⟩
  · have e (j) : g' j = none ↔ g j = none := by have := (l j).1; cases hg : g j <;> cases hg' : g' j <;> simp_all
    simp only [ne_eq, e]
    refine fills ?_
    split
    · next ok =>
      refine congrArg₂ (Sec.mk _ _ · · _ _) (funext fun j => (l j).1.symm) (funext fun U => ?_)
      by_cases m : i ∈ U.1
      · simp [m]
      simp only [m, if_false, fillSec, fill]
      rcases a : (b.sec (i, cm)).origin U with _ | c
      · rcases d : anyOf (Deals · U) with _ | j
        · simp
        have dj := Keys.anyOf_spec d
        by_cases ji : j = i
        · subst ji
          simp [(l j).2.1 rfl, (e j).2 ((l j).2.1 rfl)]
        · rw [Option.bind_some, Option.bind_some, Option.bind_some, (l j).2.2 U dj (ok j ji)]
          have : (b.sec (i, cm)).seeds U = none := by_contra fun n => ji (Keys.deals_unique dj (k.first _ U o.2.1 n))
          split <;> simp [this, *]
      · simp
    · rfl
theorem rel_greet (i cm sid) : Rel ω (Fills ω) (greeting C 4 z u i cm sid b) (greeting C 3 z u i cm sid (fill ω b)) := by
  refine (Rel.each (L := fun _ => Eq) fun j => rel_root ..).bind fun r r' l => ?_
  obtain rfl : r = r' := funext l
  refine (Rel.beside (L := fun _ => Eq) rfl fun j _ => ?_).bind fun e e' l => .pure ?_
  · show Rel ω Eq (((b.sec (i, cm)).got j).elim _ _) (((b.sec (i, cm)).got j).elim _ _)
    cases (b.sec (i, cm)).got j
    · exact .pure rfl
    · simp only [Option.elim_some, Nat.reduceLeDiff, true_and, false_and, or_false]
      split
      exacts [.sample _, rel_same ..]
  · obtain rfl : e = e' := funext l
    exact fills rfl
theorem rel_meet (k : Keep C b T) (g : ¬ Bad ω T) {i cm same} (o : b.Open C R₀ (.meet i cm same)) :
    Rel ω (Fills ω) (meeting C 4 z u i cm same b) (meeting C 3 z u i cm same (fill ω b)) := by
  obtain ⟨sid, hs⟩ := Option.ne_none_iff_exists'.1 ((k.fine.stage i cm).2.2 (.inl o.2))
  refine (Rel.beside (L := fun _ => Eq) rfl fun l _ => ?_).bind fun e e' l => .pure ?_
  · simp only [fill, show (fillSec ω (b.sec (i, cm))).sid = some sid from hs, hs, Option.getD_some, Nat.reduceLeDiff, true_and]
    split
    · rcases a : b.owner (sid, l) with _ | cm'
      · exact .pure rfl
      · simp only [Option.elim_some, Nat.reduceEqDiff, if_false, if_true, pure_bind]
        rw [same_name g (k.read (i, cm) sid hs l) (pair_comm l i ▸ k.read (l, cm') sid ((k.fine.owner ..).1 a) i)]
        exact .pure rfl
    · show Rel ω Eq (((b.sec (i, cm)).sent l).elim _ _) (((b.sec (i, cm)).sent l).elim _ _)
      cases (b.sec (i, cm)).sent l
      · exact .pure rfl
      · exact (rel_root ..).seq fun _ => (rel_same ..).seq fun _ => .pure rfl
  · obtain rfl : e = e' := funext l
    exact fills rfl
theorem rel_code (k : Keep C b T) (g : ¬ Bad ω T) {y} (o : b.Open C R₀ y) (ne : ¬ ∃ i cm count keys, y = .deal i cm count keys) :
    Rel ω (Fills ω) (code C 4 z u y b) (code C 3 z u y (fill ω b)) := by
  cases y with
  | pub y => exact (Rel.of_eq rfl).map fun _ _ e => by rw [e]
  | peek | put => exact .pure rfl
  | deal => exact absurd ⟨_, _, _, _, rfl⟩ ne
  | take => exact rel_take k o
  | greet => exact rel_greet ..
  | meet => exact rel_meet k g o
  | root i cm G =>
    have : ¬ ((b.sec (i, cm)).name 0 G).Hidden := fun ⟨U, h⟩ => by
      simp only [Sec.name] at h; split at h
      · next d => exact o.2.2 (d.symm.mono_right ((k.fine.origin ..).1 h).1)
      · exact h rfl
    simp only [code, fill]
    rw [← conc_name (b.sec (i, cm)) 0, conc_open this]
    exact Rel.map (L := Eq) (.of_eq rfl) fun _ _ e => by rw [e]; rfl
  | use i cm y =>
    simp only [code, Nat.reduceLeDiff, if_false]
    exact ((rel_root ..).seq fun x => by cases y <;> exact .of_eq rfl : Rel ω Eq _ _).map fun _ _ e => e ▸ rfl

end Glaze.Game.Generated.Plants.Seeding
