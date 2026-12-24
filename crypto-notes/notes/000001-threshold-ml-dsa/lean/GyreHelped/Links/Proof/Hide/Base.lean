import GyreHelped.Links.Proof.Hide.Defs
/-! # The third reader as a program on the ideal tables, and which cells a program reads -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Finset Function Common Common.Channels Net
open scoped BigOperators ENNReal
variable [Slots] {N : Net} {κ : Capsule Key} {α β : Type}

abbrev Notes (N : Net) (κ : Capsule Key) := Hd N × Log₃ N κ
/-- A read on the ideal tables, with no note. -/
def erase : (x : SCall N κ) → Tables N κ x.Ans
  | .inl (.gk ..) => pure ()
  | .inl (.pub x _) => pub x
  | .inl (.key e ..) => priv (.key e.1 e.2.1 e.2.2.1 e.2.2.2)
  | .inl (.link _ s b c n e e' d) => priv (.link s b c n e e' d)
  | .inl (.use _ s b c y) => priv (.use s b c y)
  | .inl (.tag _ s b c y) => priv (.tag s b c y)
  | .inl (.nonce _ b _ n _) => priv (.nonce b n)
  | .inr _ => pure ()
/-- The notes after a read. -/
def Notes.add (h : Notes N κ) : SCall N κ → Notes N κ
  | .inl a@(.gk e _ _ k) => (update h.1 e (some k), (a, h.1) :: h.2)
  | .inl a | .inr a => (h.1, (a, h.1) :: h.2)
def noted (x : SCall N κ) (h : Notes N κ) : Tables N κ (x.Ans × Notes N κ) := (·, h.add x) <$> erase x
theorem host₃_eq : host₃ (N := N) (κ := κ) = under (ro Cell.law) noted := by
  funext x u
  rcases x with a | a
  · cases a <;> simp only [host₃, under, noted, erase, lawWith_map, pub, priv, lawWith_call, PMF.map_comp, lawWith_pure,
      PMF.pure_map] <;> rfl
  · simp only [host₃, under, noted, erase, lawWith_map, lawWith_pure, PMF.pure_map]; rfl
theorem serve_noted (c : SCode N κ α) (h : Notes N κ) : Prod.fst <$> c.serve noted h = c.via erase := by
  induction c using Prog.induction_do generalizing h with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, via_bind, via_sample, bind_map_left, map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, via_bind, via_call, noted, bind_map_left, map_bind, ih]
abbrev Inner (N : Net) (κ : Capsule Key) := SBook N κ × Notes N κ
/-- The symbolic service on the ideal tables. -/
def full (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)) (f : Bool) (x : Ask N κ) (u : Inner N κ) : Tables N κ (x.Reply × Inner N κ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (sym z f x u.1).serve noted u.2
theorem mean_run₃ (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)) (f : Bool) (B : N.Client κ) (φ : Prop × Inner N κ → ℝ≥0∞) :
    mean (run₃ z f B) (fun r => φ (r.1, r.2.1, r.2.2.1)) =
      mean (lawWith (ro Cell.law) ((B fun a => (z.keys (none, a)).1).serve (full z f) ((.empty, []), fun _ => none, []))
        fun _ => none) fun r => φ r.1 := by
  rw [mean_lawWith_serve, run₃, host₃_eq]
  have := lawWith_abs (h := under (under (ro Cell.law) noted) (sym z f)) (h' := under (ro Cell.law) (full z f))
    (fun u : State₃ N κ => ((u.1, u.2.1), u.2.2)) (fun x s => ext_mean fun ψ => by
      simp only [under, full, mean_map, mean_lawWith_map, mean_lawWith_serve]) (B fun a => (z.keys (none, a)).1) start₃
  rw [show (((Book.empty, []), fun _ => none, []), fun _ => none) =
    (fun u : State₃ N κ => ((u.1, u.2.1), u.2.2)) start₃ from rfl, ← this, mean_map]

/-- The cell that a call reads. -/
def cellOf : SCall N κ → Option (Cell N κ) | .inl a => a.cell.map (·.1) | .inr _ => none
/-- Each cell that the program reads meets `P` at each end that follows. -/
def Reads (P : α → Cell N κ → Prop) : SCode N κ α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Reads P (k b)
  | .ask x k => ∀ r, (∀ w ∈ cellOf x, Leaves (P · w) (k r)) ∧ Reads P (k r)
theorem leaves_bind {Q : Type} {R : Q → Type} {P : β → Prop} {c : Prog Q R α} {f : α → Prog Q R β} {M : α → Prop}
    (h : Leaves M c) (hf : ∀ a, M a → Leaves P (f a)) : Leaves P (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_all {Q : Type} {R : Q → Type} {P : α → Prop} (h : ∀ a, P a) (c : Prog Q R α) : Leaves P c := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_serve {P : α → Prop} {c : SCode N κ α} (s : Notes N κ) (l : Leaves P c) :
    Leaves (fun t => P t.1) (c.serve noted s) := by
  induction c generalizing s with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b s (l b)
  | ask x k ih => exact leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun t _ => ih t.1 t.2 (l t.1)
namespace Reads
variable {P : α → Cell N κ → Prop} {P' : β → Cell N κ → Prop}
theorem bind {c : SCode N κ α} {f : α → SCode N κ β} (h : Reads P c) (hf : ∀ a, Reads P' (f a))
    (hP : ∀ a w, P a w → Leaves (P' · w) (f a)) : Reads P' (c >>= f) := by
  induction c with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ⟨fun w hw => leaves_bind ((h r).1 w hw) fun a => hP a w, ih r (h r).2⟩
theorem map {c : SCode N κ α} {f : α → β} (h : Reads P c) (hP : ∀ a w, P a w → P' (f a) w) : Reads P' (f <$> c) :=
  h.bind (f := fun a => pure (f a)) (fun _ => trivial) hP
theorem mono {P₂ : α → Cell N κ → Prop} {c : SCode N κ α} (h : Reads P c) (hP : ∀ a w, P a w → P₂ a w) : Reads P₂ c := by
  simpa using h.map (f := id) hP
theorem rd {a : Read N κ} {P : a.Ans → Cell N κ → Prop} (h : ∀ r, ∀ w ∈ cellOf (.inl a), P r w) : Reads P (rd a) :=
  fun r => ⟨fun w hw => h r w hw, trivial⟩
theorem skip {a : Read N κ} {P : Unit → Cell N κ → Prop} : Reads P (skip a) := fun _ => ⟨fun _ hw => (by cases hw), trivial⟩
theorem sample (l : PMF α) : Reads P (sample l : SCode N κ α) := fun _ => trivial
theorem each {n : ℕ} {f : Fin n → SCode N κ α} {P : Fin n → α → Cell N κ → Prop} (h : ∀ i, Reads (P i) (f i)) :
    Reads (fun v w => ∃ i, P i (v i) w) (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine (h 0).bind (fun a => (ih (P := fun i => P i.succ) fun i => h i.succ).bind (fun _ => trivial)
      fun v w ⟨i, hi⟩ => ⟨i.succ, hi⟩) fun a w hw => leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun v _ => ⟨0, hw⟩
theorem eachOf {ι : Type} [Fintype ι] {f : ι → SCode N κ α} {P : ι → α → Cell N κ → Prop} (h : ∀ i, Reads (P i) (f i)) :
    Reads (fun v w => ∃ i, P i (v i) w) (eachOf f) :=
  (each fun k => h _).map fun v w ⟨k, hk⟩ => ⟨(Fintype.equivFin ι).symm k, by simpa using hk⟩
theorem erase_fills (x : SCall N κ) (T : Tab₃ N κ) (r : x.Ans × Tab₃ N κ) (hr : r ∈ (lawWith (ro Cell.law) (erase x) T).support) (w)
    (hw : r.2 w ≠ none) : T w ≠ none ∨ w ∈ cellOf x := by
  have key (y : Cell N κ) (r : y.Out × Tab₃ N κ) (hr : r ∈ (ro Cell.law y T).support) (hw : r.2 w ≠ none) : T w ≠ none ∨ w = y := by
    by_cases e : w = y
    · exact .inr e
    · rw [(mem_ro _ hr).1, @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ e] at hw; exact .inl hw
  rcases x with a | a
  · cases a
    case gk => rw [erase, mem_lawWith_pure] at hr; subst hr; exact .inl hw
    all_goals simp only [erase, pub, priv, lawWith_call] at hr
    case pub x _ => exact (key (.inl x) r hr hw).imp id fun e => by rw [e]; rfl
    case key e _ _ => exact (key (.inr (.key e.1 e.2.1 e.2.2.1 e.2.2.2)) r hr hw).imp id fun e => by rw [e]; rfl
    case link _ s b c n e e' d => exact (key (.inr (.link s b c n e e' d)) r hr hw).imp id fun e => by rw [e]; rfl
    case use _ s b c y => exact (key (.inr (.use s b c y)) r hr hw).imp id fun e => by rw [e]; rfl
    case tag _ s b c y => exact (key (.inr (.tag s b c y)) r hr hw).imp id fun e => by rw [e]; rfl
    case nonce _ b _ n _ => exact (key (.inr (.nonce b n)) r hr hw).imp id fun e => by rw [e]; rfl
  · rw [erase, mem_lawWith_pure] at hr; subst hr; exact .inl hw
/-- A cell that the run fills meets `P` at its end. -/
theorem fills {c : SCode N κ α} (h : Reads P c) (s : Notes N κ) (T : Tab₃ N κ) (r)
    (hr : r ∈ (lawWith (ro Cell.law) (c.serve noted s) T).support) (w) (hw : r.2 w ≠ none) : T w ≠ none ∨ P r.1.1 w := by
  induction c using Prog.induction_do generalizing s T with
  | hp a => rw [serve_pure, mem_lawWith_pure] at hr; subst hr; exact .inl hw
  | hs β l k ih =>
    rw [serve_seq, serve_sample, bind_map_left, lawWith_sample_seq, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hb⟩ := hr
    exact ih b (h b) s T hb
  | hc x k ih =>
    rw [serve_seq, serve_call, noted, bind_map_left, mem_lawWith_seq] at hr
    obtain ⟨y, hy, hr⟩ := hr
    rcases ih y.1 (h y.1).2 _ _ hr with e | e
    · rcases erase_fills x T y hy w e with e | e
      · exact .inl e
      · exact .inr (lawWith_leaves (h := ro Cell.law) (leaves_serve (s.add x) ((h y.1).1 w e)) _ r hr)
    · exact .inr e
end Reads
end GyreHelped.Links.Hide
