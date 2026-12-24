import Graupel.Proof.Resharing.BookStep
import Graupel.Proof.Resharing.OutCoins
import Graupel.Proof.Resharing.PlaceMatch
import Graupel.Proof.Resharing.PlaceRename
open Common.Hop Graupel.Proof.Text Graupel.Reshare.Out
/-! # Graupel across resharing: values of hidden keys are read at their places -/
noncomputable section
namespace Graupel.Reshare.Place
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (avg)
open Common.Hop.Rename (Matched)
open Common (via_call via_ite via_sample)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_then then_map)
open Graupel.Out (leaves_fixed note)
open Graupel.Reshare.Out Graupel.Reshare.Runs
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT α : Type} (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment)
attribute [local irreducible] rings

/-! ## The stores, where each read names the key and its place -/
abbrev Looks (L : Line) (CT : Type) := Joint fun e : Read L CT => e.1.Ans
def sited (x : PrfIn CT) : Bool := x matches .base _ | .point ..
def look (n : Name L CT) (o : Option (Site L)) (x : PrfIn CT) : Prog (Oracles ⊕ Read L CT) (Looks L CT) x.Ans :=
  if x matches .base (.coins ..) | .draw .. then sample x.dist else call (Sum.inr (x, n, o))
def looking : Box L kem.CT (Looks L kem.CT) (Out.Lasting L kem) := fun x t =>
  (fun y => (y.1, t.1, y.2)) <$> vault F C 6 true (means t.1 look) x t.2
def judging (r : Forgery (types L kem.EK) × Players F × Out.Lasting L kem) : Prog _ (Looks L kem.CT) Bool :=
  (sound · r.2.2.2) <$> (verdict F moment (Both F) r.1 r.2.1).via cell
theorem routed (n : ℕ) (one : 1 ≤ n) (ρ : (y : Oracles ⊕ Read L kem.CT) → Prog _ (Cells L kem.CT) (Looks L kem.CT y))
    (ora : ∀ z, ρ (.inl z) = cell z) (use : ∀ a o x, (look a o x).via ρ = hidden n spot a o x) (A : Adversary F) :
    (stage F C cell (looking F C) (starting C 6) A >>= judging F moment).via ρ =
      stage F C cell (keeping F C n) (starting C 6) A >>= judged F (verdict F moment (Both F)) := by
  have e₁ : (fun z => (cell z : Prog _ (Looks L kem.CT) _).via ρ) = cell := funext fun z => (via_call ..).trans (ora z)
  have e₂ : (fun a o x => (look a o x).via ρ) = hidden n spot := funext fun a => funext fun o => funext (use a o)
  have e₃ : (fun x t => (looking F C x t).via ρ) = keeping F C n := funext fun x => funext fun t =>
    (Hop.via_map ..).trans (congrArg _ ((vault_via ..).trans (by rw [e₂, decide_eq_true one])))
  have e₄ : (starting C 6 : Prog _ (Looks L kem.CT) _).via ρ = starting (kem := kem) C 6 :=
    (Hop.via_map ..).trans (congrArg _ (closed_via ..))
  rw [Hop.via_bind, stage_via, e₁, e₃, e₄]
  exact congrArg _ (funext fun r => by rw [judging, judged, Hop.via_map, via_twice, e₁])

/-! ## The log of reads -/
abbrev logged : Box L kem.CT (Looks L kem.CT) (Out.Lasting L kem × List (Read L kem.CT)) :=
  Law.nest (looking F C) (note (mark sited))
theorem leaves_serve {Z σ : Type} {V : Z → Type} {P : α → Prop} {p : Prog Z V α} (h : Leaves P p)
    (H : (z : Z) → σ → Prog Z V (V z × σ)) (s : σ) : Leaves (P ·.1) (p.serve H s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw _ k ih => exact fun b => ih b (h b) s
  | ask z k ih => exact leaves_bind (leaves_true _) fun r _ => ih r.1 (h r.1) r.2
variable {F C}
theorem logged_reads (G) (s x) (t : Out.Lasting L kem × List (Read L kem.CT)) : ∀ y ∈ (fixed G (logged F C (s, x) t)).support,
    ∀ e ∈ y.2.2, e ∈ t.2 ∨ Reading s (t.1.2.ring s) x e := by
  have ev (k : Hidden L kem.CT) (o) {x} (h : sited x = false) : Law.Calls (fun z => (mark sited z).isSome)
      (k.elim (fun k => pure (F.prf k x)) (look · o x) : Prog _ (Looks L kem.CT) _) 0 := by
    cases k; exacts [calls_pure _, calls_ite (calls_sample _) (calls_call _ (by simp [mark, h]))]
  have one {β : Type} (k : Hidden L kem.CT) (o x') (f : PrfIn.Ans x' → β) : Leaves (fun y => ∀ e ∈ y.2, e ∈ t.2 ∨
      e.1 = x' ∧ k = .inr e.2.1 ∧ e.2.2 = o) ((f <$> (k.elim (fun k => pure (F.prf k x')) (look · o x') :
        Prog _ (Looks L kem.CT) _)).serve (note (mark sited)) t.2) := by
    cases k; exact fun _ => .inl
    simp only [Sum.elim_inr, look]
    split_ifs; exact fun _ _ => .inl
    intro v e m
    rcases List.mem_append.1 m with m | m
    · simp only [mark] at m
      split_ifs at m <;> simp at m
      exact .inr (m ▸ ⟨rfl, rfl, rfl⟩)
    · exact .inl m
  intro y m
  unfold logged Law.nest looking at m
  rw [Proof.Text.serve_map, map_twice, fixed_map] at m
  obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  cases x
  case sign | point => exact leaves_fixed G (one _ _ _ _) y my
  all_goals
    refine fun e m => .inl (note_none (mark sited) ?_ G _ y my ▸ m)
    clear m e
    simp only [vault, means]
  case link r me k tid got =>
    cases ((t.1.2.ring s).sent r k).filter fun _ => s ∉ C
    · exact calls_pure _
    · refine Law.calls_map.2 (calls_ite (calls_pure _) (calls_ite ?_ ?_)) <;>
        refine calls_add (n := 0) (m := 0) (calls_pure _) fun _ => calls_add (n := 0) (m := 0) (ev _ _ (by rfl)) fun _ => ?_ <;>
        exact calls_add (n := 0) (m := 0) (ev _ _ (by rfl)) fun _ => calls_pure _
  case keep =>
    refine Law.calls_map.2 (calls_each (n := 0) fun j => calls_ite (calls_ite (calls_pure _)
      (Law.calls_map.2 (ev _ _ rfl))) ?_)
    split; exacts [calls_pure _, Law.calls_map.2 (ev _ _ rfl)]
  case send => exact Law.calls_map.2 (calls_ite (Law.calls_map.2 (calls_sample _)) (Law.calls_map.2 (ev _ _ rfl)))
  case test => exact calls_ite (calls_pure _) (Law.calls_map.2 (ev _ _ rfl))
  all_goals exact Law.calls_map.2 (ev _ _ rfl)
theorem logged_vault (G) (x) (t : Out.Lasting L kem × List (Read L kem.CT)) {P} (h : Leaves P (vault F C 6 true (means t.1.1 look) x t.1.2)) :
    ∀ y ∈ (fixed G (logged F C x t)).support, P (y.1, y.2.1.2) := fun y m => by
  unfold logged Law.nest looking at m
  rw [Proof.Text.serve_map, map_twice, fixed_map] at m
  obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact leaves_fixed G (leaves_serve h _ _) y my
def now (u : Trace E L × Out.Lasting L kem × List (Read L kem.CT)) : Now E L kem.CT := ⟨u.1, u.2.1.2, u.2.2⟩
/-- What holds on all paths holds in the game with the log. -/
theorem paths_support (G) {s : Seat L} (hs : s ∉ C) {P} (p : Steps E L kem.CT α) : ∀ u, Hid C u.2.1.2 → Paths F C s p (now u) P →
    ∀ y ∈ (fixed G (p.serve (Out.served F cell (logged F C) s) u)).support, P y.1 (now y.2) ∧ Hid C y.2.2.1.2 := by
  induction p with
  | ret a => intro u hid h y m; cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨h, hid⟩
  | draw q k ih => intro u hid h y m; obtain ⟨b, n, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b u hid (h b n) y m
  | ask x k ih =>
    intro u hid h y m
    obtain ⟨r, n, m⟩ := (PMF.mem_support_bind_iff ..).1 ((fixed_bind ..) ▸ m :)
    cases x with
    | oracle z => cases (PMF.mem_support_pure_iff ..).1 n; exact ih _ u hid (h _ _ rfl) y m
    | hash x => cases (PMF.mem_support_pure_iff ..).1 n; exact ih _ (hashed u.1 x, u.2) hid (h _ _ ⟨rfl, rfl⟩) y m
    | key x =>
      obtain ⟨z, n', rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map ..) ▸ n :)
      exact ih _ (Out.drawn u.1 x z.1, z.2) (logged_vault G _ _ (hid_vault F (by decide) _ _ _ hid) z n')
        (h _ _ ⟨rfl, logged_vault G _ _ (acts_vault _ hs hid x) z n', logged_reads G s x _ z n'⟩) y m
theorem paths_grown {s : Seat L} (p : Steps E L kem.CT α) (l : Trace E L) : ∀ a, Grown l a.trace →
    Paths F C s p a fun _ b => Grown l b.trace := by
  induction p with
  | ret => exact fun _ h => h
  | draw _ _ ih => exact fun a h b _ => ih b a h
  | ask x _ ih =>
    refine fun a h y b e => ih y b ?_
    have more {l' : Trace E L} (g : Grown a.trace l') : Grown l l' := ⟨List.Subset.trans h.1 g.1, h.2.trans g.2⟩
    cases x with
    | oracle => exact e ▸ h
    | hash x =>
      rw [e.2]
      cases x; exacts [more ⟨List.subset_cons_self .., List.suffix_refl _⟩, more ⟨List.Subset.refl _, List.suffix_cons ..⟩]
    | key x =>
      rw [e.1]
      unfold Out.drawn; split; exacts [more ⟨List.Subset.refl _, List.suffix_cons ..⟩, h]

/-! ## The hop -/
def Asked (w : Log (scheme F)) (s : Seat L) (r : ℕ) : Prop := ∃ t, w.Started s r t
variable (F C) in
def Good (w : Players F × Out.Lasting L kem × List (Read L kem.CT)) : Prop := (∀ s ∈ C, w.1.log.Corrupt s) ∧ Hid C w.2.1.2 ∧
  (Both F w.1.trace → ∃ P table, Book F C P w.1.core w.1.trace w.2.1.2 table (Asked w.1.log) ∧
    ∀ e ∈ w.2.2, Fair C P w.1.core w.2.1.2 e)
theorem good_step (G) (w : Players F × Out.Lasting L kem × List (Read L kem.CT)) (i r x) (good : Good F C w)
    (ok : Allowed F w.1.log i r x) :
    ∀ y ∈ (fixed G (stepping F cell (logged F C) w i r x)).support, Good F C (next F w i r x y) := fun y m => by
  have hs : i ∉ C := fun c => ok.1 (good.1 i c)
  obtain ⟨grown, hid⟩ := paths_support G hs _ (w.1.trace, w.2) good.2.1 (paths_grown _ w.1.trace _ (.refl _)) y m
  refine ⟨fun s c => List.mem_cons_of_mem _ (good.1 s c), hid, fun both => ?_⟩
  obtain ⟨P, table, B, fair⟩ := good.2.2 (grown.both both)
  have ends := (paths_support G hs _ (w.1.trace, w.2) good.2.1 (Book.step (a := now (w.1.trace, w.2))
    (Begun' := Asked (next F w i r x y).1.log) B (fun _ _ ⟨t, h⟩ => ⟨t, started_add h⟩) hs x fun h new aux e => by
      subst e; exact ⟨fun ⟨t, h⟩ => ok.2.2 rfl t h, _, _, _, List.mem_cons_self ..⟩) y m).1
  obtain ⟨P', B', after, -, -, reads⟩ := ends.2 both
  exact ⟨P', table, B', fun e n => (reads e n).elim (fun o => (fair e o).after after) id⟩
variable (F C)
theorem placed_le (A : Adversary F) : (staged F C moment 2 (Both F)).chance A ≤ (staged F C moment 3 (Both F)).chance A := by
  rw [staged, staged, named_chance, named_chance, ← routed F C moment 2 (by decide) byName (fun _ => rfl) (fun a o x => by
    rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl), ← routed F C moment 3 (by decide) (byPlace sited)
    (fun _ => rfl) fun a o x => by rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_trans ?_ (renamed sited Cells.law (fun _ _ _ => rfl) _ [] (fun _ => none) (fun _ => none)
    ⟨fun _ => rfl, fun _ _ _ => rfl, nofun, nofun, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩))
  have key {a b : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + 0) : a ≤ b := by simpa using h
  refine key (lazy_le _ _ _ (pure false) 1 0 fun g => ?_)
  let G : (y : Oracles ⊕ Read L kem.CT) → Looks L kem.CT y | .inl z => g (.inl z) | .inr e => g (.inr (.inl e.2.1, e.1))
  have pull (q : Prog _ (Looks L kem.CT) Bool) : fixed g (q.via byName) = fixed G q := by
    induction q with
    | ret => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask y k ih => cases y <;> exact ih _
  have kept (z : Oracles) (l) : (cell z : Prog _ (Looks L kem.CT) _).serve (note (mark sited)) l = (·, l) <$> cell z := rfl
  have noted := stage_serve F C (note (mark sited)) (looking F C) (starting C 6) kept [] A
  have last (r l) : (judging F moment r).serve (note (mark sited)) l = (·, l) <$> judging F moment r := by
    rw [judging, Proof.Text.serve_map, Proof.Text.serve_via, serve_kept (r := cell) fun z => kept z l, map_twice, map_twice]
  have rare := (stage_rare F C cell (logged F C) ((fun y => (y.1.1, y.1.2, y.2)) <$> (starting C 6).serve (note (mark sited)) [])
    G (Good F C) (fun _ => 0) 0 0 (fun k m d => ?_) (fun w i r x good ok => .inl fun y m =>
      ⟨good_step G w i r x good ok y m, le_rfl⟩) A).trans_eq (mul_zero _)
  · rw [pull, pull, one_mul, add_zero]
    refine le_add_right ?_
    conv_lhs => rw [← fst_note (mark sited) (stage F C cell (looking F C) (starting C 6) A) []]
    rw [serve_then, noted, map_twice, map_then, map_then, then_map]
    simp only [last, map_twice]
    rw [fixed_bind, fixed_bind, bind_true, bind_true]
    refine le_trans ?_ ((add_le_add le_rfl rare).trans_eq (add_zero _))
    rw [← Hyb.avg_add]
    refine avg_le_avg fun r _ => ?_
    by_cases good : Good F C r.2
    swap; · exact le_add_left ((PMF.coe_le_one ..).trans_eq (if_neg good).symm)
    refine le_add_right ?_
    by_cases both : Both F r.2.1.trace
    · obtain ⟨P, table, B, fair⟩ := good.2.2 both
      simp only [B.matched both.1 fair, decide_true, Bool.and_true, id_map', le_refl]
    · refine le_of_eq_of_le ((PMF.apply_eq_zero_iff ..).2 fun m => ?_) zero_le
      have := leaves_fixed G (P := (· = false)) (p := judging F moment (r.1, r.2.1, r.2.2.1)) (by
        rw [judging, verdict, Hop.via_map, map_twice]
        exact leaves_map _ fun _ => by simp [sound, both]) _ m
      cases this
  · rw [fixed_map] at m
    obtain ⟨y, my, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    have e : y.2 = [] := note_none (mark sited) (Law.calls_map.2 (calls_via (k := 0) (Out.calls_none _) fun e => e.elim)) G _ y my
    obtain ⟨k, u⟩ : ∃ k, y.1 = (issued C k, k, .start C 6 k.2) :=
      leaves_fixed G (leaves_serve (P := fun z => ∃ k, z = (issued C k, k, Vault.start C 6 k.2)) (leaves_map _ fun k => ⟨k, rfl⟩) _ _) y my
    rw [u, e]
    refine ⟨fun s c => List.mem_map.2 ⟨s, Finset.mem_toList.2 c, rfl⟩, hid_start (by decide) _, fun _ =>
      ⟨⟨fun _ _ => none, fun _ _ => none, fun _ _ => none⟩, d.1, ?_, nofun⟩⟩
    exact { book_start (F := F) (C := C) d.2 k.2 with begun := nofun }
end Graupel.Reshare.Place
namespace Graupel.Reshare
theorem places : Placed := fun _ _ _ F C moment A _ => Place.placed_le F C moment A
end Graupel.Reshare
