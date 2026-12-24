import EarnedProperties.Statement.Falls
import EarnedProperties.Proof.Count
import RimeEarned.Proof.Game
/-! # One signer set: the layer over the static game gives the answers of all parties, until the party below falls -/
noncomputable section
namespace EarnedProperties.Fixed
open Classical Finset Function Common RimeCapped Row RimeEarned RimeCapped.Counts
open scoped ENNReal
variable {ρ : Row} {pr : Price} {D : RimeCapped.Draws ρ} {i : Fin ρ.T} {a : Rho × Mat} {x x' : Fin ρ.T → Pair} {α : Type}

/-! ## The tables -/
abbrev Val (D : RimeCapped.Draws ρ) : Call ρ → Type := Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig)
abbrev ValA (D : RimeCapped.Draws ρ) : Bytes ⊕ Cell ρ ⊕ Fin ρ.T × Dig → Type := Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig)
abbrev ValB (D : RimeCapped.Draws ρ) : Call ρ ⊕ Fin ρ.T × Dig → Type := Two (Val D) fun _ => Dig
variable (D) in
def law0 : (z : Call ρ) → PMF (Val D z) | .inl _ => unif Out | .inr (.inl c) => c.law D | .inr (.inr _) => unif Dig
variable (D) in
def lawA : (z : Bytes ⊕ Cell ρ ⊕ Fin ρ.T × Dig) → PMF (ValA D z) | .inl _ => unif Out | .inr (.inl c) => c.law D | .inr (.inr _) => unif Dig
variable (D) in
def lawB : (z : Call ρ ⊕ Fin ρ.T × Dig) → PMF (ValB D z) | .inl z => law0 D z | .inr _ => unif Dig
variable (D i) in
/-- F under the key of i lies below, and under all other keys beside. -/
def split : (z : Bytes ⊕ Cell ρ ⊕ Fin ρ.T × Dig) → Prog _ (ValB D) (ValA D z)
  | .inl y => call (R := ValB D) (.inl (.inl y))
  | .inr (.inl c) => call (R := ValB D) (.inl (.inr (.inl c)))
  | .inr (.inr z) => if z.1 = i then call (R := ValB D) (.inl (.inr (.inr z.2))) else call (R := ValB D) (.inr z)
variable (D) in
def outer : (z : Bytes ⊕ Cell ρ ⊕ Fin ρ.T × Dig) → Prog _ (ValB D) (ValA D z)
  | .inl y => call (R := ValB D) (.inl (.inl y))
  | .inr (.inl c) => call (R := ValB D) (.inl (.inr (.inl c)))
  | .inr (.inr z) => call (R := ValB D) (.inr z)
variable (i) in
def merge (T : Tab (ValB D)) : Tab (ValA D)
  | .inl y => T (.inl (.inl y))
  | .inr (.inl c) => T (.inl (.inr (.inl c)))
  | .inr (.inr z) => if z.1 = i then T (.inl (.inr (.inr z.2))) else T (.inr z)
theorem worth_split (p : Code D Prop) : worth (lawA D) p (fun _ => none) = worth (lawB D) (p.via (split D i)) fun _ => none := by
  rw [worth_via (ν := lawA D) (merge i)]
  · congr 1; funext z; rcases z with _ | _ | z <;> simp [merge]
  have one {z z'} (f : ValB D z' → ValA D z) (T : Tab (ValB D)) := ro_abs (ν := lawA D) (ν' := lawB D) (abs := merge i) (z := z) (z' := z') f T
  rintro (y | c | ⟨l, d⟩) T
  · refine (congrArg (fun p => (lawWith _ p T).map _) (id_map _).symm).trans (one (z := .inl y) (z' := .inl (.inl y)) id T (by simp [merge]) (fun v => ?_)
      (PMF.map_id _).symm)
    funext z; rcases z with y' | _ | z
    · by_cases e : y' = y
      · subst e; simp [merge]
      · simp [merge, e]
    · simp [merge]
    · simp [merge]
  · refine (congrArg (fun p => (lawWith _ p T).map _) (id_map _).symm).trans (one (z := .inr (.inl c)) (z' := .inl (.inr (.inl c))) id T
      (by simp [merge]) (fun v => ?_) (PMF.map_id _).symm)
    funext z; rcases z with _ | c' | z
    · simp [merge]
    · by_cases e : c' = c
      · subst e; simp [merge]
      · simp [merge, e]
    · simp [merge]
  · by_cases h : l = i
    · subst h
      rw [split, if_pos rfl]
      refine (congrArg (fun p => (lawWith _ p T).map _) (id_map _).symm).trans (one (z := .inr (.inr (l, d))) (z' := .inl (.inr (.inr d))) id T
        (by simp [merge]) (fun v => ?_) (PMF.map_id _).symm)
      funext z; rcases z with _ | _ | ⟨l', d'⟩
      · simp [merge]
      · simp [merge]
      · by_cases e : (l', d') = (l, d)
        · cases e; simp [merge]
        · by_cases e' : l' = l
          · subst e'; have : d' ≠ d := fun q => e (q ▸ rfl)
            simp [merge, this]
          · simp [merge, e']
    · rw [split, if_neg h]
      refine (congrArg (fun p => (lawWith _ p T).map _) (id_map _).symm).trans (one (z := .inr (.inr (l, d))) (z' := .inr (l, d)) id T
        (by simp [merge, h]) (fun v => ?_) (PMF.map_id _).symm)
      funext z; rcases z with _ | _ | z
      · simp [merge]
      · simp [merge]
      · by_cases e : z = (l, d)
        · subst e; simp [merge, h]
        · simp [merge, e]

/-! ## The steps -/
/-- A request to a party leaves key and name as they are. -/
theorem party_keeps {y : Pair} (m : Request ρ Bytes) (e : barred D m = none) (s : RimeCapped.State ρ) (p : Purse ρ.K Bytes) :
    Leaves (fun r => r.2.1.key = s.key ∧ r.2.1.gid = s.gid) (party pr D i a y m (s, p)) := by
  have take {β : Type} {h : ℕ} {f : Session ρ → Step D (β × RimeCapped.State ρ)} (yes : ∀ u, Yields (fun r => r.2.key = s.key ∧ r.2.gid = s.gid) (f u)) :
      Leaves (fun r => r.2.key = s.key ∧ r.2.gid = s.gid) (s.take D h f) := RimeEarned.Fixed.take_leaves ⟨rfl, rfl⟩ (yes _)
  cases m with
  | base u m =>
    rw [party]
    cases turned D p u m with
    | some no => exact ⟨rfl, rfl⟩
    | none =>
      refine leaves_map ?_
      cases m with
      | hash y => exact leaves_map (leaves_all (fun _ => ⟨rfl, rfl⟩) _)
      | ask c => exact leaves_map (leaves_all (fun _ => ⟨rfl, rfl⟩) _)
      | deal => cases e
      | name => cases e
      | commit =>
        obtain ⟨k, _ | g, _⟩ := s
        exacts [⟨rfl, rfl⟩, leaves_map (leaves_all (fun _ => ⟨rfl, rfl⟩) _)]
      | «open» =>
        rw [step]; refine take fun u => ?_
        cases u <;> first | exact yields_failure | exact yields_any _ fun _ => yields_any _ fun _ => yields_any _ fun _ => yields_pure ⟨rfl, rfl⟩
      | expire h => exact leaves_map (take fun _ => yields_failure)
      | respond =>
        show Leaves _ (RimeCapped.answer D i a y _ s)
        rw [RimeCapped.answer]; refine take fun u => ?_
        cases u <;> first | exact yields_failure | exact yields_any _ fun _ => yields_any _ fun _ => yields_pure ⟨rfl, rfl⟩
      | _ =>
        show Leaves _ (RimeCapped.answer D i a y _ s)
        rw [RimeCapped.answer]; refine take fun u => ?_
        cases u <;> first | exact yields_failure | exact yields_any _ fun _ => yields_any _ fun _ => yields_pure ⟨rfl, rfl⟩
  | respond u h js =>
    rw [party]
    split_ifs
    · exact ⟨rfl, rfl⟩
    swap; · exact ⟨rfl, rfl⟩
    refine leaves_map (leaves_mono (take fun v => ?_) fun r e => ?_)
    · cases v <;> first | exact yields_failure | skip
      exact yields_any _ fun _ => gives_keep (I := fun s' => s'.key = s.key ∧ s'.gid = s.gid)
        (fun j s' e => yields_any _ fun _ => yields_pure e) js s ⟨rfl, rfl⟩
    · rcases r with ⟨_ | _, _⟩ <;> exact e
  | copy u v => exact ⟨rfl, rfl⟩
abbrev Below (ρ : Row) := RimeCapped.State ρ × Purse ρ.K Bytes
def seat0 : Seat ρ := ⟨(RimeEarned.start (U := Bytes)).1, .empty, []⟩
variable (i) in
def abs (s : State ρ) : State ρ × Below ρ :=
  ({ s with seats := update s.seats i seat0 }, { (s.seats i).state with key := s.key, gid := s.gid }, (s.seats i).purse)
variable (pr D a x' i) in
/-- The layer and the party below as one host. -/
def both (y : Pair) (m : Move ρ) (v : State ρ × Below ρ) : Prog _ (ValB D) (m.Reply D × State ρ × Below ρ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (layer pr D a x' i m v.1).serve (beside (party pr D i a y)) v.2
theorem routed {y : Pair} (p : Code D α) (t : Below ρ) : (p.via (route D)).serve (beside (party pr D i a y)) t = (·, t) <$> p.via (outer D) := by
  rw [serve_via, ← serve_still]
  congr 1; funext z t
  rcases z with _ | _ | _ <;> rfl
theorem mine (p : RimeCapped.Code D α) : (p.via (asParty D i)).via (split D i) = p.via (left _) := by
  rw [via_via]; congr 1; funext z
  rcases z with _ | _ | z
  exacts [rfl, rfl, (via_call ..).trans (if_pos rfl)]
theorem other {l : Fin ρ.T} (h : l ≠ i) (c : Call ρ) : (asParty D l c).via (split D i) = (asParty D l c).via (outer D) := by
  rcases c with _ | _ | z
  exacts [rfl, rfl, (via_call ..).trans (if_neg h)]
theorem same (e : ∀ l ≠ i, x' l = x l) (m : Move ρ) (s : State ρ) (b : i ∉ s.fallen) :
    (fun r => (r.1, abs i r.2)) <$> (answer pr D a x m s).via (split D i) = both pr D i a x' (x i) m (abs i s) ∨
      Leaves (fun r => i ∈ r.2.fallen) ((answer pr D a x m s).via (split D i)) := by
  cases m with
  | ask l m =>
    left
    rw [both, layer, answer]
    by_cases h : l = i
    · subst h
      rw [if_pos rfl]
      cases q : barred D m with
      | some no => rfl
      | none =>
        simp only [Option.elim_none, via_map, Functor.map_map, serve_map, down, serve_call, beside, abs, update_idem, update_self]
        rw [← mine, ← logged _ _ (s.seats l).calls, via_map, Functor.map_map]
        refine map_congr_leaves (leaves_via (leaves_mono (leaves_logged _ (party_keeps m q _ _) _) ?_))
        rintro ⟨⟨r, ⟨_, _, _⟩, p⟩, k⟩ ⟨rfl, rfl⟩
        rfl
    · rw [if_neg h, routed, answer]
      cases q : barred D m with
      | some no => rfl
      | none =>
        simp only [Option.elim_none, via_map, Functor.map_map, via_serve, abs, update_of_ne h, update_of_ne (Ne.symm h), other h, e l h,
          update_comm h]
  | deal extra =>
    left
    have im : update (images a x') i (image a.2 (whole (x i))) = images a x := funext fun l => by
      by_cases h : l = i
      · subst h; exact update_self ..
      · rw [update_of_ne h, images, e l h]; rfl
    have sum : image a.2 (whole (x i)) + (∑ l ∈ univ.erase i, images a x' l + extra) = ∑ l, images a x l + extra := by
      rw [← add_assoc, ← add_sum_erase _ _ (mem_univ i), sum_congr rfl fun l hl => show images a x' l = images a x l by
        rw [images, e l (ne_of_mem_erase hl)]; rfl]; rfl
    obtain ⟨_ | k, g, v, f⟩ := s
    · simp only [both, layer, down, serve_map, serve_call, beside, answer, party, turned, step, RimeCapped.answer, abs, Option.elim_none,
        map_pure, via_pure, Option.isSome_none, Bool.false_eq_true, if_false, Option.map_some, im, sum, after]
      rfl
    · rfl
  | name gid =>
    left
    simp only [both, layer, down, serve_seq, serve_call, beside, answer, party, turned, step, RimeCapped.answer, abs, Option.elim_none,
      map_pure, via_pure, pure_bind, after]
    by_cases h : s.key.isSome ∧ s.gid = none <;> simp only [h, if_true, if_false, and_self] <;> rfl
  | corrupt l =>
    by_cases h : l = i
    · exact .inr (h ▸ mem_insert_self _ _)
    · left
      simp only [both, layer, answer, via_pure, serve_pure, map_pure, abs, e l h, update_of_ne h]
  | own l d =>
    left
    simp only [both, layer, routed, answer, abs]
    by_cases h : l ∈ s.fallen
    · simp only [h, if_true, via_map, Functor.map_map, other (show l ≠ i from fun q => b (q ▸ h))]
    · simp only [h, if_false]; rfl
theorem fallen_grows (m : Move ρ) (s : State ρ) : Leaves (fun r => s.fallen ⊆ r.2.fallen) (answer pr D a x m s) := by
  cases m with
  | ask l m =>
    rw [answer]
    cases barred D m with
    | some no => exact Subset.refl _
    | none => exact leaves_map (leaves_all (fun _ => Subset.refl _) _)
  | deal => show s.fallen ⊆ (Prod.snd (ite _ _ _) : State ρ).fallen; split_ifs <;> exact Subset.refl _
  | name => show s.fallen ⊆ (ite _ _ _ : State ρ).fallen; split_ifs <;> exact Subset.refl _
  | corrupt l => exact subset_insert _ _
  | own l d => rw [answer]; split_ifs; exacts [leaves_map (leaves_all (fun _ => Subset.refl _) _), Subset.refl _]

/-! ## The whole run -/
variable (D a) in
def endA (new : Forgery → State ρ → Bytes → Prop) (r : Forgery × State ρ) : Code D Prop :=
  r.2.key.elim (pure False) fun t => forged (fun z => call (Sum.inl z)) (.of a t) r.1 fun _ input => new r.1 r.2 input
variable (D a) in
def endS (cp : ℕ) (w : Win) (r : Forgery × Below ρ) : RimeCapped.Code D Prop :=
  r.2.1.key.elim (pure False) fun t => ((r.2.1.books.att ≤ ρ.Qa ∧ r.2.2.copies ≤ cp) ∧ ·) <$> forged (Code.hash D) (.of a t) r.1 fun _ input =>
    if w = .approval then r.1.1 ∉ r.2.1.approved else input ∉ r.2.1.flagged
theorem mem_clear {s : State ρ} {cp w msg y} : i ∈ s.clear cp w msg y ↔ i ∉ s.fallen ∧ (s.seats i).state.books.att ≤ ρ.Qa ∧ (s.seats i).purse.copies ≤ cp ∧
    if w = .approval then msg ∉ (s.seats i).state.approved else y ∉ (s.seats i).state.flagged := by simp only [State.clear, mem_filter, mem_univ, true_and]
theorem run_le (e : ∀ l ≠ i, x' l = x l) (cp : ℕ) (w : Win) (C₀ : Finset (Fin ρ.T)) (p : Prog (Move ρ) (Move.Reply D) Forgery) :
    worth (lawA D) (p.serve (answer pr D a x) (start C₀) >>= endA D a fun o s y => i ∈ s.clear cp w o.1 y) (fun _ => none) ≤
      worth (law0 D) ((aside (fun _ => unif Dig) (Prod.fst <$> p.serve (layer pr D a x' i) (start C₀))).serve (party pr D i a (x i)) RimeEarned.start >>=
        endS D a cp w) fun _ => none := by
  rw [worth_split (i := i), aside_serve, worth_aside (law0 D) (fun _ => unif Dig) (lawB D) (fun _ => rfl) fun _ => rfl, serve_map, serve_serve_pair, via_bind, via_serve,
    bind_map_left, bind_map_left]
  have s0 : (start C₀, RimeEarned.start) = abs i (start C₀ : State ρ) := by
    simp only [abs, start, seat0, update_eq_self]; rfl
  rw [s0]
  refine Prog.Below.worth (serve_until (abs i) (Inv := fun _ => True) (Bad := fun s => i ∈ s.fallen) (fun _ _ _ => leaves_all (fun _ => trivial) _)
    (fun m s _ b => leaves_via (leaves_mono (fallen_grows m s) fun _ h => h b)) (fun m s _ b => same e m s b) (fun o s b => leaves_via ?_)
    (fun o s => ?_) p trivial) _ _
  · rw [endA]
    cases s.key with
    | none => exact id
    | some t =>
      rw [Option.elim_some]
      exact dead_forged (new := fun _ y => i ∈ s.clear cp w o.1 y) _ _ _ fun _ y c => (mem_clear.1 c).1 b
  · simp only [endA, endS, abs]
    cases s.key with
    | none => exact .refl _
    | some t =>
      simp only [Option.elim_some, via_map, via_forged]
      exact below_forged _ _ _ fun _ _ c => let z := mem_clear.1 c; ⟨⟨z.2.1, z.2.2.1⟩, z.2.2.2⟩
end EarnedProperties.Fixed
