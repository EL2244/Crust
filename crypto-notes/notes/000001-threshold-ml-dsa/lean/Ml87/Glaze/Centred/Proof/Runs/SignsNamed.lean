import Ml87.Glaze.Centred.Proof.Runs.SignsZero
import Ml87.Glaze.Centred.Proof.Names.Steps
import Ml87.Glaze.Centred.Statement.Runs
import Ml87.Glaze.Centred.Game.Proof.Fixed.Copy
import Ml87.Glaze.Centred.Game.Proof.Honest.Stuck
-- A copy of `Glaze.Centred.Proof.Runs.SignsNamed` at the constants of ML-DSA-87.
/-! # Under an installed file, the honest run with names is the honest run that names the file -/
noncomputable section
namespace Glaze.Game.Generated.Signing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Game.Run Fixed.Copy
open Named hiding only_map only_bind only_call only_serve only_via leaves_served marked
open Finset hiding image pi
variable {Γ : Setting} {α β : Type}

abbrev Answers₇ (Γ : Setting) := (z : Hash₇ Γ) → Hashes₇ Γ z
abbrev exact (Γ : Setting) := Draws.exact Γ.Δ Γ.R
def Answers₇.low (G : Answers₇ Γ) (z) : Hashes₃ Γ z := G (.inl z)
def Answers₇.pub (G : Answers₇ Γ) : (y : Bytes ⊕ Ora₇) → Two (fun _ => Out) Ora₇.Ans y | .inl x => G (.inl (.inl x)) | .inr z => G (.inr z)
/-- Contents and views are zero. -/
structure Blank (G : Answers₇ Γ) : Prop where
  content : ∀ id t b mu cms sums, G (.inl (.inr (.inl (.inl (.content id t b mu cms sums))))) = (0 : Dig)
  view : ∀ ct c, G (.inr (.view ct c)) = (0 : Dig)

/-! ## One step -/
abbrev Calls₇ (Γ : Setting) := Prog (Hash₇ Γ ⊕ Ask₃ Γ) (Two (Hashes₇ Γ) fun x : Ask₃ Γ => x.1.Ans)
def call₇ (y : Hash₇ Γ ⊕ Ask₃ Γ) := call (R := Two (Hashes₇ Γ) fun x : Ask₃ Γ => x.1.Ans) y
def shown {β : Type} (p : Public₇ β) : Calls₇ Γ β := p.via fun | .inl y => call₇ (.inl (.inl (.inl y))) | .inr z => call₇ (.inl (.inr z))
def stripped : (y : _ ⊕ Ask₃ Γ) → Calls₇ Γ (Two (Hashes₃ Γ) (fun x : Ask₃ Γ => x.1.Ans) y)
  | .inl z => call₇ (.inl (.inl z)) | .inr ⟨.take id S B, _⟩ => call₇ (.inr ⟨.take id S (Named.bare B), rfl⟩) | .inr x => call₇ (.inr x)
def lower {D : Draws Γ.Δ Γ.R} (i : Party Γ.ρ) (run : ℕ) (s : D.scheme.State) (y : Command (types Γ) ⊕ (scheme₃ Γ).In) :
    Calls₇ Γ ((scheme₃ Γ).Out × D.scheme.State) := (fun r => (r.1.1, r.2)) <$> (D.scheme.step i run y () s).via stripped
theorem step₇_eq {D : Draws Γ.Δ Γ.R} (i run x s) : (scheme₇ D).step i run x () s =
    (fun r => ((r.1, []), r.2)) <$> wrapped s.1.1.1.1.1.1 shown (lower i run s.1) s.1 s.2 x := by
  unfold lower
  dsimp only
  congr 2
  funext y
  congr 2
  funext z
  rcases z with _ | ⟨x, h⟩
  exacts [rfl, by cases x <;> first | rfl | cases h]
variable {G : Answers₇ Γ} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ} {sn : Sn} {F : Bytes} {z z' : Ideal Γ}
theorem law_shown {D : Draws Γ.Δ Γ.R} (p : Public₇ α) : lawWith (desk (𝒮 := scheme₇ D) G bad i) (shown p) z = (fixed G.pub p).map (·, z) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, z) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => cases x <;> exact (PMF.pure_bind ..).trans (ih _)
/-- The coins above are those below, with no file. -/
def Bared (F : Bytes) (z z' : Ideal Γ) : Prop :=
  ∀ id, z.coins id = (z'.coins id).map (fun p => { p with order := Named.bare p.order }) ∧ ∀ p, z'.coins id = some p → p.order.file = F
theorem Bared.put (h : Bared F z z') (id) (p : Coins Γ) (e : p.order.file = F) :
    Bared F { z with coins := update z.coins id (some { p with order := Named.bare p.order }) } { z' with coins := update z'.coins id (some p) } := fun j => by
  by_cases c : j = id
  · subst c; simpa using e
  · simpa only [update_of_ne c] using h j
theorem Bared.make (h : Bared F z z') (c id S) {B : Order Γ} (l N) (e : c = none → B.file = F) :
    Cpl (fun r r' => r.1 = r'.1 ∧ Bared F r.2 r'.2) (ideal₂ bad c (.make id S (Named.bare B) l N) z) (ideal₂ bad c (.make id S B l N) z') := by
  refine Coupled.pure ⟨rfl, ?_⟩
  simp only [(h id).1, Option.map_eq_none_iff]
  split_ifs with a b b
  exacts [h.put id { set := S, order := B, last := l, named := N } (e a.1), (b a).elim, (a b).elim, h]
theorem Bared.take (h : Bared F z z') (c id S) {B : Order Γ} (e : B.file = F) :
    Cpl (fun r r' => r.1 = r'.1 ∧ Bared F r.2 r'.2) (ideal₂ bad c (.take id S (Named.bare B)) z) (ideal₂ bad c (.take id S B) z') := by
  simp only [ideal₂, (h id).1]
  rcases c with _ | i
  · exact Coupled.pure ⟨rfl, h⟩
  rcases m : z'.coins id with _ | p
  · exact Coupled.pure ⟨rfl, h⟩
  have : Named.bare p.order = Named.bare B ↔ p.order = B := ⟨fun k => by
    obtain ⟨a, b, c, -⟩ := Order.mk.inj k
    exact (congr (congr (congr (congrArg Order.mk a) b) c) (((h id).2 p m).trans e.symm) :), congrArg _⟩
  simp only [Option.map_some, this]
  split_ifs
  · exact Cpl.draw _ fun u _ => Coupled.pure ⟨rfl, h.put id { p with taken := insert i p.taken, shares := some u } ((h id).2 p m)⟩
  · exact Coupled.pure ⟨rfl, h⟩
theorem lower_cpl (blank : Blank G) (run) {s y} (hy : ∀ id S B os, y = .inr (.pool1 id S B, os) → B.file = F) (t : Zeroed s.1.1.1.2.1) (h : Bared F z z') :
    Cpl (fun r r' => (r.1.1 = r'.1.1.1 ∧ r'.1.2 = back₃ r.1.2 ∧ Bared F r.2 r'.2) ∧ Plain₂ r'.1.1.1.1 ∧ Zeroed r'.1.2.1.1.2.1)
      (lawWith (desk (𝒮 := scheme₇ (exact Γ)) G bad i) (lower i run s y) z)
      (lawWith (desk (𝒮 := scheme₃ Γ) G.low bad i) ((scheme₃ Γ).step i run y () (back₃ s)) z') := by
  refine Cpl.right ?_ ((zero_step₃ i run y (s := back₃ s) t).support (fun x _ r hr => ?_) _)
  · rw [← step_back, lower, lawWith_map, lawWith_map, lawWith_via]
    refine Coupled.map ((cpl_run (Rel := Bared F) (fun x z z' ok h => ?_) _ (step_takes i run y s) h).imp fun r r' e => ⟨by rw [e.1], by rw [e.1], e.2⟩)
    rcases x with x | ⟨x, m⟩
    · simp only [stripped, call₇, lawWith_call]; exact Coupled.pure ⟨rfl, h⟩
    cases x <;> try cases m
    · simp only [stripped, call₇, lawWith_call, desk, Scheme.link, sample, fixed, PMF.bind_pure]; exact Coupled.pure ⟨trivial, h⟩
    · obtain ⟨os, e⟩ := ok _ _ _ _ rfl
      simpa only [stripped, call₇, lawWith_call, desk, Scheme.link, sample, fixed, PMF.bind_pure] using h.take (bad := bad) (some i) _ _ (hy _ _ _ _ e)
  · rcases x with (_ | (y | _) | _) | _ <;> try trivial
    cases y <;> try trivial
    cases (PMF.mem_support_pure_iff ..).1 hr
    exact blank.content ..
/-- The file is installed, and all views are zero. -/
def Stocked (sn : Sn) (F : Bytes) (s : Shelf) : Prop := s.files sn = some F ∧ ∀ x v, s.views x = some v → v = (0, 0)
theorem outward_pure (blank : Blank G) {s : Shelf} (hs : Stocked sn F s) (x : In₇ Γ) {o} (h : Plain₂ o.1) :
    ∃ s', fixed G.pub (s.outward x o) = .pure (o, s') ∧ Stocked sn F s' := by
  unfold Shelf.outward
  split
  · exact ⟨_, rfl, hs⟩
  · cases h _ _ rfl _ _ _ _ rfl
    split_ifs
    · refine ⟨_, (Witness.fixed_map ..).trans ((congrArg _ (congrArg PMF.pure (blank.view ..))).trans (PMF.pure_map ..)), hs.1, fun x v e => ?_⟩
      simp only [update_apply] at e
      split_ifs at e
      exacts [(Option.some.inj e).symm, hs.2 x v e]
    · exact ⟨_, rfl, hs⟩
  · exact ⟨_, rfl, hs⟩
theorem serve_congr {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : Q → Prop} {p : Prog Q R α} (hp : Only P p)
    {k k' : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x, P x → k x = k' x) {h : (x : Q') → β → PMF (R' x × β)} (s t) :
    lawWith h (p.serve k s) t = lawWith h (p.serve k' s) t := by
  induction p generalizing s t with
  | ret a => rfl
  | draw l f ih => exact Witness.bind_congr_support _ _ _ fun b hb => ih b (hp b hb) s t
  | ask x f ih =>
    change lawWith h (k x s >>= _) t = lawWith h (k' x s >>= _) t
    rw [e x hp.1, lawWith_seq, lawWith_seq]
    exact congrArg _ (funext fun r => ih _ (hp.2 _) ..)
/-- The first step of a pool reads no opening. -/
theorem pool1_blind {h : (x : _) → β → PMF _} (run id S B os s t) : lawWith h ((scheme₃ Γ).step i run (.inr (.pool1 id S B, os)) () s) t =
    lawWith h ((scheme₃ Γ).step i run (.inr (.pool1 id S B, fun _ => none)) () s) t := by
  dsimp only
  rw [show Empty₃ (Γ := Γ) (.inr (.pool1 id S B, os)) = Empty₃ (Γ := Γ) (.inr (.pool1 id S B, fun _ => none)) by obtain ⟨_ | _, _⟩ := B <;> rfl]
  split_ifs
  · rfl
  rw [lawWith_map, lawWith_map]
  refine congrArg _ (serve_congr (spares_step (ok := fun _ => False) i run (x := .inr (.pool1 id S B)) trivial) ?_ ..)
  rintro ((_ | _) | y) m
  exacts [rfl, rfl, by cases y <;> first | rfl | exact m.elim]
def named (sn : Sn) (x : Command (types Γ) ⊕ (scheme₃ Γ).In) : Command (types Γ) ⊕ In₇ Γ :=
  x.map id fun | (.pool1 id S B, _) => .request id S B.blocks (some sn) | y => .other y
/-- A pool is asked for with the name and the file, and the replies to Prove have the content zero. -/
def Fair (sn : Sn) (F : Bytes) : Command (types Γ) ⊕ In₂ Γ → Prop
  | .inr (.pool1 _ _ B) => B = ⟨B.blocks, sn.1, some sn.2, F⟩ | .inr (.answer _ _ m) => ∀ j r, m j = some r → r.1.1 = 0 | _ => True
theorem named_cpl (blank : Blank G) (run) {x s} (hx : Fair sn F (x.map id (·.1))) (hs : Stocked sn F s.2) (t : Zeroed s.1.1.1.1.2.1) (h : Bared F z z') :
    Cpl (fun r r' => (r.1.1.1 = .inner r'.1.1.1 ∧ Plain₂ r'.1.1.1.1) ∧ (r'.1.2 = back₃ r.1.2.1 ∧ Stocked sn F r.1.2.2 ∧ Zeroed r'.1.2.1.1.2.1) ∧ Bared F r.2 r'.2)
      (lawWith (desk (𝒮 := scheme₇ (exact Γ)) G bad i) ((scheme₇ (exact Γ)).step i run (named sn x) () s) z)
      (lawWith (desk (𝒮 := scheme₃ Γ) G.low bad i) ((scheme₃ Γ).step i run x () (back₃ s.1)) z') := by
  have both {x : In₇ Γ} {y} (e : s.2.inward x = some y) (hy : ∀ id S B os, y = (.pool1 id S B, os) → B.file = F) :
      Cpl (fun r r' => (r.1.1 = .inner r'.1.1.1 ∧ Plain₂ r'.1.1.1.1) ∧
        (r'.1.2 = back₃ r.1.2.1 ∧ Stocked sn F r.1.2.2 ∧ Zeroed r'.1.2.1.1.2.1) ∧ Bared F r.2 r'.2)
      (lawWith (desk (𝒮 := scheme₇ (exact Γ)) G bad i) (wrapped s.1.1.1.1.1.1 shown (lower i run s.1) s.1 s.2 (.inr x)) z)
      (lawWith (desk (𝒮 := scheme₃ Γ) G.low bad i) ((scheme₃ Γ).step i run (.inr y) () (back₃ s.1)) z') := by
    rw [show wrapped s.1.1.1.1.1.1 shown (lower i run s.1) s.1 s.2 (.inr x) = lower i run s.1 (.inr y) >>= fun r =>
      (fun z => (Said₇.inner z.1, r.2, z.2)) <$> shown (s.2.outward x r.1) by cases x <;> first | (cases e; done) | simp only [wrapped, e, Option.elim_some],
      lawWith_seq]
    refine (lower_cpl blank run (fun _ _ _ _ e => hy _ _ _ _ (Sum.inr.inj e)) t h).bind_left fun r r' e => ?_
    obtain ⟨s', a, b⟩ := outward_pure blank hs x (o := r.1.1) (e.1.1 ▸ e.2.1)
    rw [lawWith_map, law_shown, a, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨⟨congrArg _ e.1.1, e.2.1⟩, ⟨e.1.2.1, b, e.2.2⟩, e.1.2.2⟩
  rw [step₇_eq, lawWith_map]
  refine Cpl.map_left ?_
  rcases x with x | ⟨x, os⟩
  · rw [named, Sum.map_inl, wrapped, lawWith_map]
    exact Cpl.map_left ((lower_cpl blank run (fun _ _ _ _ e => by cases e) t h).imp fun r r' e => ⟨⟨congrArg _ e.1.1, e.2.1⟩, ⟨e.1.2.1, hs, e.2.2⟩, e.1.2.2⟩)
  cases x
  case pool1 id S B =>
    rw [pool1_blind]
    refine both (x := .request id S B.blocks (some sn)) ?_ fun _ _ _ _ e => by cases e; exact congrArg (·.file) hx
    simp only [Shelf.inward, Shelf.order, rowOf, hs.1, Option.elim_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
    exact congrArg (fun B => some (In₂.pool1 id S B, _)) hx.symm
  case answer id b m =>
    refine both (x := .other (.answer id b m, os)) (congrArg (fun m => some (In₂.answer id b m, os)) ?_) fun _ _ _ _ e => by cases e
    rcases e : s.2.views (id, b) with _ | v
    · rfl
    cases hs.2 _ _ e
    funext j
    rcases c : m j with _ | ⟨⟨_, _⟩, _⟩
    · simp [c]
    · obtain rfl : _ = (0 : Dig) := hx j _ c
      simp [c]
  all_goals exact both (x := .other (_, os)) rfl fun _ _ _ _ e => by cases e

/-! ## The acts of the coordinator -/
variable (sn F) (S : Finset (Party Γ.ρ))
def Mirror (w : Run.Whole (scheme₇ (exact Γ))) (w' : Run.Whole (scheme₃ Γ)) : Prop :=
  (∀ i ∈ S, w'.1 i = back₃ (w.1 i).1 ∧ Stocked sn F (w.1 i).2 ∧ Zeroed (w'.1 i).1.1.2.1) ∧ Bared F w.2 w'.2
def Asked : Act (scheme₃ Γ) → Prop | .round x => Fair sn F (x.map id (·.1)) | .net ⟨.make _ _ B .., _⟩ => B.file = F | .net _ => False | _ => True
def Told : (x : Act (scheme₃ Γ)) → x.Ans → Prop | .round _, y => ∀ i o, y i = some o → Plain₂ o.1 | _, _ => True
variable {sn F S}
theorem naming_cpl (blank : Blank G) (x w w') (ok : Asked sn F x) (m : Mirror sn F S w w') : Cpl (fun r r' => r.1 = r'.1 ∧ Told x r.1 ∧ Mirror sn F S r.2 r'.2)
    (lawWith (direct G bad ((scheme₇ (exact Γ)).step · 0) S) (naming sn x) w) (direct G.low bad ((scheme₃ Γ).step · 0) S x w') := by
  rcases x with y | ⟨y, h⟩ | x
  · rw [naming, lawWith_call]; exact Coupled.pure ⟨rfl, trivial, m⟩
  · cases y <;> first | exact ok.elim | skip
    simp only [naming, lawWith_call, direct, sample, fixed, PMF.bind_pure]
    exact Coupled.map ((m.2.make none _ _ _ _ fun _ => ok).imp fun _ _ e => ⟨trivial, trivial, m.1, e.2⟩)
  change Cpl _ (lawWith _ (_ <$> call (Q := Act (scheme₇ (exact Γ))) (.round (named sn x))) w) _
  rw [lawWith_map, lawWith_call]
  refine Cpl.map_left ((cpl_each₃ _ _ (fun _ => Mirror sn F S) (fun _ (y : Option (Said₇ Γ)) (y' : Option (scheme₃ Γ).Out) =>
    y = y'.map .inner ∧ ∀ o, y' = some o → Plain₂ o.1) (fun i w w' m => ?_) m).imp fun r r' e => ?_)
  · unfold turnAt Run.turn
    split_ifs with hi
    swap; · exact Coupled.pure ⟨⟨rfl, nofun⟩, m⟩
    obtain ⟨a, b, c⟩ := m.1 i hi
    rw [a] at c ⊢
    refine Coupled.map (Cpl.draw _ fun _ _ => (named_cpl blank 0 ok b c m.2).imp fun r r' e =>
      ⟨⟨congrArg some e.1.1, fun _ k => Option.some.inj k ▸ e.1.2⟩, fun j hj => ?_, e.2.2⟩)
    by_cases k : j = i
    · subst k; simpa only [update_self] using e.2.1
    · simpa only [update_of_ne k] using m.1 j hj
  · refine (fun this => ⟨this, fun i o k => (e.1 i).2 o ((congrFun this i).symm.trans k), e.2⟩) (funext fun i => ?_)
    dsimp only
    rw [(e.1 i).1]
    cases r'.1 i <;> rfl
/-- While the replies have the content zero, the acts are fair. -/
theorem given_lead {J : Job Γ} (name : J.B = ⟨J.B.blocks, sn.1, some sn.2, F⟩) (pub last m) :
    Given (Asked sn F) Told (fun _ => True) ((J.lead₂ (step := step₂) pub last).run.serve opened m) := by
  let ok : Act (scheme₂ Γ) → Prop := fun | .round x => Fair sn F x | .net (.make _ _ B ..) => B.file = F | .net _ => False | _ => True
  let good : (x : Act (scheme₂ Γ)) → x.Ans → Prop := fun | .round _, y => ∀ i o, y i = some o → Plain₂ o | _, _ => True
  have seq {α β : Type} {p : Lead (scheme₂ Γ) α} {f : α → Lead (scheme₂ Γ) β} (h : Only ok p.run) (h' : ∀ a, Given ok good (fun _ => True) (f a).run) :
      Given ok good (fun _ => True) (p >>= f).run := by
    rw [run_bind]; exact (Given.only h).bind fun | none, _ => trivial | some a, _ => h' a
  have two : Given ok good (fun _ => True) (J.lead₂ (step := step₂) pub last).run := by
    refine seq (only_round trivial) fun _ => seq ⟨congrArg (·.file) name, fun _ => trivial⟩ fun _ => seq (only_round name) fun _ => ?_
    iterate 6 refine seq (only_round trivial) fun _ => ?_
    refine ((Given.only (good := fun _ _ => True) (only_blocks (ok := InBlock J) fun b hb => only_block (fun _ => trivial) (fun x e => by cases x <;> trivial)
      ⟨rfl, List.mem_range.1 hb⟩ pub)).serve (I := fun m : Replies Γ => ∀ j r, m j = some r → r.1.1 = 0) ?_ fun _ _ e => by cases e).bind fun _ _ => trivial
    rintro ((x | x) | x | (x | x)) m h hm
    iterate 2 exact ⟨trivial, fun _ _ => ⟨trivial, hm⟩⟩
    · exact ⟨trivial, hm⟩
    · exact h.elim
    refine ⟨by cases x <;> first | exact h.elim | exact hm | trivial, fun y hy => ⟨trivial, fun j r e => ?_⟩⟩
    obtain ⟨o, a, b⟩ := Option.bind_eq_some_iff.1 e
    unfold Said₂.reply at b
    split at b <;> cases b
    exact hy j _ a _ _ rfl _ _ _ _ rfl
  refine id_map (Prog.serve ..) ▸ (two.serve (I := fun _ => True) ?_ trivial).bind fun _ _ => trivial
  rintro ((x | x) | x | x) m h -
  iterate 2 exact ⟨trivial, fun _ _ => ⟨trivial, trivial⟩⟩
  · cases x <;> first | exact h.elim | exact ⟨h, fun _ _ => ⟨trivial, trivial⟩⟩
  · refine ⟨by cases x <;> exact h, fun y hy => ⟨fun i o e => ?_, trivial⟩⟩
    obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 e
    exact hy i _ a

end Glaze.Game.Generated.Signing
