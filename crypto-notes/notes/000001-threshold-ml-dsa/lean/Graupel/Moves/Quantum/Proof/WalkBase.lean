import Graupel.Moves.Proof.UntilRun
import Graupel.Moves.Quantum.Proof.WalkPlan
/-! # Two runs side by side, until an event in the ledger decides the win -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
open Classical Finset Function Common
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z Z' σ τ T U α : Type} {R : Z → Type} {R' : Z' → Type} (F : Prims E L kem.CT)

/-! ## Callers that keep the order and the caps on capsules -/
/-- The corrupted machines, and the capsules that are left for each machine. -/
structure Room (L : Line) where (C : List (Seat L)) (cap : Seat L → ℕ)
def Room.Lets (ρ : Room L) : Hatch L kem → Prop
  | .inl x => (match x with | .key s .. | .fall s _ => s ∉ ρ.C | _ => True) ∧ ∀ s, (x.toward s).toNat ≤ ρ.cap s
  | .inr _ => True
def Room.next (ρ : Room L) : Hatch L kem → Room L
  | .inl x => ⟨match x with | .fall s _ => s :: ρ.C | _ => ρ.C, fun s => ρ.cap s - (x.toward s).toNat⟩
  | .inr _ => ρ
def Fine : Room L → Prog (Hatch L kem) Hatch.Reply α → Prop
  | _, .ret _ => True
  | ρ, .draw q k => ∀ y ∈ q.support, Fine ρ (k y)
  | ρ, .ask x k => ρ.Lets x ∧ ∀ y, Fine (ρ.next x) (k y)
def Room.first (n : L.Place → ℕ) : Room L := ⟨[], fun s => if s.2.val < L.n s.1 then n s.1 else 0⟩
theorem fine_of {p : Prog (Hatch L kem) Hatch.Reply α} {ρ : Room L} {b} (o : Ordered ρ.C b p)
    (d : ∀ s, Law.Calls (onBelow (Door.toward s)) p (ρ.cap s)) : Fine ρ p := by
  induction p generalizing ρ b with
  | ret => trivial
  | draw q k ih => exact fun y m => ih y (o y) fun s => d s y m
  | ask x k ih =>
    rcases x with x | x
    · have c (y) (s) := (d s).2 y
      cases x
      exacts [⟨⟨o.1, fun s => (d s).1⟩, fun y => ih y (o.2.2 y) (c y)⟩, ⟨⟨trivial, fun s => (d s).1⟩, fun y => ih y (o y) (c y)⟩,
        ⟨⟨o.1, fun s => (d s).1⟩, fun y => ih y (o.2 y) (c y)⟩, ⟨⟨trivial, fun s => (d s).1⟩, fun y => ih y (o y) (c y)⟩,
        ⟨⟨trivial, fun s => (d s).1⟩, fun y => ih y (o.2 y) (c y)⟩]
    · exact ⟨trivial, fun y => ih y (o y) fun s => (d s).2 y⟩
theorem tame_fine {B : Opener' L kem} {m n u} (a : Tame B m n u) (i) : Fine (.first n) (B i) := fine_of (a i).1 (a i).2.2.2.1

/-! ## Ledgers that decide the win -/
variable {l l' : List (Mark L kem.CT)} {e : Mark L kem.CT} {β β' b : Bool}
/-- No event so far ends a comparison. -/
def Calm (β : Bool) (l : List (Mark L CT)) : Prop := ¬ Ever l (Bad · · β)
/-- The win is sure, or out of reach. -/
def Gained (β : Bool) (l : List (Mark L kem.CT)) : Prop := Ever l fun l' e => Bad l' e β ∧ Single F (e :: l')
def Lost (β : Bool) (l : List (Mark L kem.CT)) : Prop := ∃ l', l' <:+ l ∧ Calm β l' ∧ ¬ Single F l'
theorem Calm.suffix {l l' : List (Mark L CT)} (c : Calm β l) (s : l' <:+ l) : Calm β l' := fun ⟨a, t, s', p⟩ => c ⟨a, t, s'.trans s, p⟩
theorem Calm.head {l : List (Mark L CT)} {e} (c : Calm β (e :: l)) : ¬ Bad l e β := fun o => c (ever_cons.2 (.inl o))
theorem Calm.tail {l : List (Mark L CT)} {e} (c : Calm β (e :: l)) : Calm β l := c.suffix (List.suffix_cons ..)
theorem bad_seen {l : List (Mark L CT)} {e} (o : Bad l e true) (β) : Bad l e β := ⟨fun z => o.1 ⟨rfl, z.2⟩, o.2⟩
theorem Calm.blind {l : List (Mark L CT)} (c : Calm β l) : Calm true l := fun ⟨a, t, s, p⟩ => c ⟨a, t, s, bad_seen p β⟩
variable {F}
theorem single_mono (a : Single F l) (i : ∀ y, .event (.recorded y) ∈ l' → .event (.recorded y) ∈ l) : Single F l' := by
  refine twins_none F (fun y m => ?_) a
  simp only [records, List.mem_filterMap] at m ⊢
  obtain ⟨y', ⟨e', m, z⟩, z'⟩ := m
  split at z' <;> cases z'
  split at z <;> cases z
  exact ⟨_, ⟨_, i _ m, rfl⟩, rfl⟩
theorem single_suffix (a : Single F l) (s : l' <:+ l) : Single F l' := single_mono a fun _ m => s.subset m
theorem Gained.mono (a : Gained F β l) (s : l <:+ l') : Gained F β l' := let ⟨e, t, s', p⟩ := a; ⟨e, t, s'.trans s, p⟩
theorem Lost.mono (a : Lost F β l) (s : l <:+ l') : Lost F β l' := let ⟨t, s', p⟩ := a; ⟨t, s'.trans s, p⟩
theorem Gained.won (a : Gained F β l) : Won F β b l := .inr a
theorem Lost.lost (a : Lost F β l) : ¬ Won F β b l := by
  obtain ⟨t, s, c, n⟩ := a
  rintro (w | ⟨e, t', s', o, w⟩)
  · exact n (single_suffix w.2 s)
  · exact (List.suffix_or_suffix_of_suffix s s').elim (fun i => n (single_suffix w i)) fun i => c ⟨e, t', i, o⟩
theorem bad_no_record {l : List (Mark L CT)} {y} : ¬ Bad l (.event (.recorded y)) β := by
  have u {h k x} : ¬ (Mark.event (.recorded y) : Mark L CT).Uses h k x := fun z => z.elim id nofun
  rintro ⟨-, (z | ⟨_, _, _, z, -⟩) | (⟨_, _, _, _, _, _, z, -⟩ | ⟨_, _, _, _, _, _, _, z, -⟩ | ⟨_, _, z, -⟩ | ⟨_, z, -⟩ |
    ⟨-, _, _, _, _, z, -⟩ | z) | ⟨⟨_, _, _, _, z, -⟩ | ⟨_, _, _, _, z, -⟩, -⟩⟩ <;> first | exact u z | exact z | cases z
/-- The first event that ends a comparison. -/
theorem first_bad {l : List (Mark L CT)} (o : ¬ Calm β l) : ∃ e t, e :: t <:+ l ∧ Calm β t ∧ Bad t e β := by
  induction l with
  | nil => exact absurd ever_nil o
  | cons a l ih =>
    by_cases c : Calm β l
    · exact ⟨a, l, List.suffix_refl _, c, (ever_cons.1 (not_not.1 o)).resolve_right c⟩
    · obtain ⟨e, t, s, p⟩ := ih c; exact ⟨e, t, s.trans (List.suffix_cons ..), p⟩
/-- A ledger with such an event decides the win. -/
theorem decided (o : ¬ Calm β l) : Gained F β l ∨ Lost F β l := by
  obtain ⟨e, t, s, c, o⟩ := first_bad o
  by_cases w : Single F t
  · exact .inl ⟨e, t, s, o, single_mono w fun y m => (List.mem_cons.1 m).resolve_left fun z => bad_no_record (z ▸ o)⟩
  · exact .inr ⟨t, (List.suffix_cons ..).trans s, c, w⟩
/-- The right ledger gets such an event among new marks with no record, while the left one was calm and held its records. -/
theorem decided_apart {n} (o : ¬ Calm β (n ++ l)) (no : ∀ y, .event (.recorded y) ∉ n) (c : Calm β' l')
    (i : ∀ y, .event (.recorded y) ∈ l → .event (.recorded y) ∈ l') : Gained F β (n ++ l) ∨ Lost F β' l' := by
  by_cases w : Single F l'
  · obtain ⟨e, t, s, -, o⟩ := first_bad o
    exact .inl ⟨e, t, s, o, single_mono w fun y m => i y ((List.mem_append.1 (s.subset m)).resolve_left (no y))⟩
  · exact .inr ⟨l', List.suffix_refl _, c, w⟩

/-! ## Two runs -/
theorem coupled_symm {A A' : Type} {Rel : A → A' → Prop} {p p'} (c : Coupled Rel 1 0 p p') : Coupled (fun b a => Rel a b) 1 0 p' p := fun G' G h1 h => by
  have top {B : Type} (q : PMF B) (f : B → ℝ≥0∞) (f1 : ∀ b, f b ≤ 1) : mean q (fun b => 1 - f b) = 1 - mean q f :=
    ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ f1)) (by
      rw [← mean_add]; simp only [tsub_add_cancel_of_le (f1 _), mean_const])
  have := c (fun a => 1 - min (G a) 1) (fun b => 1 - G' b) (fun _ => tsub_le_self) fun a b r => tsub_le_tsub_left (le_min (h b a r) (h1 b)) _
  rw [one_mul, add_zero, top _ _ fun _ => min_le_right .., top _ _ h1] at this
  rw [one_mul, add_zero]
  exact ((ENNReal.sub_le_sub_iff_left (mean_le_one _ h1) ENNReal.one_ne_top).1 this).trans (mean_mono _ fun _ _ => min_le_left ..)
/-- The ledger that led reads only grows under the host. -/
def Grows (h : Host L kem R σ) (led : σ → List (Mark L kem.CT)) : Prop := ∀ x s, Leaves (fun r => led s <:+ led r.2) (h x s)
theorem leaves_law {G : (z : Z) → T → PMF (R z × T)} {P : α → Prop} {p : Prog Z R α} (h : Leaves P p) (t) : ∀ r ∈ (lawWith G p t).support, P r.1 := by
  induction p generalizing t with
  | ret a => exact fun r m => (PMF.mem_support_pure_iff ..).1 m ▸ h
  | draw q k ih => exact fun r m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b (h b) t r m
  | ask x k ih => exact fun r m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b.1 (h b.1) b.2 r m
theorem Grows.run {G : (z : Z) → T → PMF (R z × T)} {h : Host L kem R σ} {led} (a : Grows h led) (p : Prog (Hatch L kem) Hatch.Reply α) (s t) :
    ∀ r ∈ (lawWith G (p.serve h s) t).support, led s <:+ led r.1.2 :=
  lawWith_serve_inv (Inv := fun u _ => led s <:+ led u) (fun x u t j r m => j.trans (leaves_law (a x u) t r m)) p (List.suffix_refl _)
theorem grows_booked {n} (h : Host L kem R (Shell kem n)) : Grows (booked F h) (·.2) := by
  rintro (x | x) s
  exacts [Adaptive.Tables.all_leaves _ (fun _ => by exact List.suffix_append ..) _, Adaptive.Tables.all_leaves _ (fun _ => by exact List.suffix_refl _) _]
theorem grows_leveled (i) : Grows (leveled F i) (·.2) := by
  rintro (x | x) s
  exacts [Adaptive.Tables.all_leaves _ (fun _ => by exact List.suffix_append ..) _, Adaptive.Tables.all_leaves _ (fun _ => by exact List.suffix_refl _) _]
theorem Grows.nest {h : Host L kem R σ} {led} (a : Grows h led) (g : (y : Z) → τ → Prog Z' R' (R y × τ)) : Grows (Law.nest h g) fun s => led s.1 :=
  fun x s => Quantum.Live.bind_iff.2 (Quantum.Live.serve (a x s.1) g s.2)
/-- **Two runs side by side.** Each call gives one reply and keeps the relation, or decides the win in favour of the right run. -/
theorem sim {G : (z : Z) → T → PMF (R z × T)} {G' : (z : Z') → U → PMF (R' z × U)} {h : Host L kem R σ} {h' : Host L kem R' τ}
    {led led'} (a : Grows h led) (a' : Grows h' led') (Rel : Room L → σ × T → τ × U → Prop)
    (last : ∀ ρ s t b, Rel ρ s t → Won F β b (led s.1) → Won F β' b (led' t.1))
    (step : ∀ ρ x s t, ρ.Lets x → Rel ρ s t → Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Rel (ρ.next x) (r.1.2, r.2) (r'.1.2, r'.2) ∨
      Gained F β' (led' r'.1.2) ∨ Lost F β (led r.1.2)) 1 0 (lawWith G (h x s.1) s.2) (lawWith G' (h' x t.1) t.2))
    {ρ} {p : Prog (Hatch L kem) Hatch.Reply Bool} (f : Fine ρ p) {s t} (r : Rel ρ s t) :
    mean (lawWith G (p.serve h s.1) s.2) (fun r => ind (Won F β r.1.1 (led r.1.2))) ≤
      mean (lawWith G' (p.serve h' t.1) t.2) fun r => ind (Won F β' r.1.1 (led' r.1.2)) := by
  induction p generalizing ρ s t with
  | ret b => exact (mean_pure ..).trans_le ((ind_mono (last ρ s t b r)).trans_eq (Eq.symm (mean_pure ..)))
  | draw q k ih => exact (mean_bind ..).trans_le ((mean_mono _ fun b m => ih b (f b m) r).trans_eq (mean_bind ..).symm)
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, mean_lawWith_seq, mean_lawWith_seq]
    refine le_of_le_of_eq (step ρ x s t f.1 r _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_) ((add_zero _).trans (one_mul _))
    rintro ⟨⟨y, s'⟩, T'⟩ ⟨⟨y', t'⟩, U'⟩ (⟨rfl, r'⟩ | w | w)
    · exact ih y (f.2 y) r'
    · exact (mean_le_one _ fun _ => ind_le_one _).trans (le_mean _ fun u m => (ind_pos (w.mono (a'.run _ _ _ u m)).won).ge)
    · exact (mean_le _ fun u m => (ind_neg (w.mono (a.run _ _ _ u m)).lost).le).trans zero_le
/-- Two cells that are both unread or hold one value give one value. -/
theorem ro_both {ν : (z : Z) → PMF (R z)} {ν' : (z : Z') → PMF (R' z)} {z z'} (c : R' z' → R z) (law : (ν' z').map c = ν z)
    {H : Tab R} {H' : Tab R'} (e : H z = (H' z').map c) : Coupled (fun a b => a.1 = c b.1 ∧ a.2 = update H z (some a.1) ∧
      b.2 = update H' z' (some b.1)) 1 0 (ro ν z H) (ro ν' z' H') := by
  rcases u : H' z' with _ | v <;> rw [u] at e
  · rw [ro_none _ e, ro_none _ u, ← law, PMF.map_comp]
    exact .map ((Coupled.refl _).mono (by rintro b _ rfl; exact ⟨rfl, rfl, rfl⟩) le_rfl le_rfl)
  · rw [ro_some _ e, ro_some _ u]
    exact .pure ⟨rfl, (update_eq_self_iff.2 e.symm).symm, (update_eq_self_iff.2 u.symm).symm⟩
theorem level_eq (i fin) (B : Opener' L kem) : ENNReal.ofReal ((level F i fin).chance B) =
    mean (ringsLaw L kem) fun k => run Spot.law (leveled F i) (B k.1) (.first k.1 k.2, []) fun b s => fin b s.2 := by
  have : level F i fin = .on Spot.law ((fun k => (k.1, Vault.first k.1 k.2, [])) <$> closed (rings L kem)) (leveled F i)
      fun b s => pure (decide (fin b s.2)) := by
    unfold level; congr 1; funext x s; cases x <;> rfl
  rw [this, Hop.chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), lazy_ro, play_mean]
  simp only [decide_eq_true_eq]; rfl
end Graupel.Reshare.Moves.Steady.Walk
