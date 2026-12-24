import SeedEngine.Specified.Proof.HopsPagesMid
import Common.Tools.StatDistBind
/-! The pages of a first coin come from the plain hash. -/
noncomputable section
namespace SeedEngine.Specified.Proof
namespace HopsPage
open Finset Function Classical Common Setting Streaming
open SeedEngine.Proof.Pages (Pt Exp split answered split_law eager lawP lawS)
open scoped ENNReal
set_option linter.unusedSectionVars false
attribute [-instance] instDecidableEqSum instDecidableEqProd

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α : Type}

section Still
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {s : σ}

theorem serve_each {β : Type} {n : ℕ} {f : Fin n → Prog Q R β} {v : Fin n → β} (e : ∀ i, (f i).serve h s = pure (v i, s)) :
    (each n f).serve h s = pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun w => Prog.ret (w, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each_succ, serve_seq, e, pure_bind, ih fun i => e i.succ, serve_pure]
    exact congrArg (fun w => Prog.ret (w, s)) (Fin.cons_self_tail v)

theorem serve_every {n : ℕ} {β : Fin n → Type} {f : (i : Fin n) → Prog Q R (β i)} {v : (i : Fin n) → β i}
    (e : ∀ i, (f i).serve h s = pure (v i, s)) : (Keyed.every n f).serve h s = pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun w => Prog.ret (w, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [Keyed.every, serve_seq, e, pure_bind, ih fun i => e i.succ, serve_pure]
    exact congrArg (fun w => Prog.ret (w, s)) (Fin.cons_self_tail v)

theorem serve_map_pure {β γ : Type} {p : Prog Q R β} {v : β} (e : p.serve h s = pure (v, s)) (f : β → γ) :
    (f <$> p).serve h s = pure (f v, s) := by rw [serve_map, e, map_pure]
end Still

variable (C : Finset G.Sets) (F : S.short.Fn) (g : S.long.Streams) (d : Pt G → Keys Y) (e : Pt G → Exp G)

variable (Y) in
/-- The pages that the answers for first coins hold. -/
abbrev held (i : Pt G) : Y.first.Pages Y.Page := Y.join.symm (e i).2

/-- The program with the answers e for first coins. -/
abbrev coined {β : Type} (p : Prog G.Hash (Hash.Ans G) β) : Prog G.Hash (Hash.Ans G) β := (p.via split).via (answered e)

theorem pages_shelved (r : Reach Y.No) (κ : Fin r.keys → G.Dg) (s : Shelf Y) :
    (Y.pages r κ).serve (shelve d) s = pure (fun k p => s.1 (κ k, r.number k p), s) :=
  serve_every fun _ => serve_each fun _ => serve_call ..

theorem first_shelved (rid : G.Dg) (o : G.K.Λ) (s : Shelf Y) : coined e (shelve d (.inr (.first rid o)) s) =
    pure (d (rid, o), bookLay Y.first (d (rid, o)) (held Y e (rid, o)) s.1, s.2) := by
  simp only [coined, shelve, via_map, via_call, split, answered, map_pure]
  congr 3

theorem columns_apart (t : Pt G → Y.first.Pages Y.Page) (r : Reach Y.No) (κ : Fin r.keys → G.Dg) (b : Y.Book) :
    (columns r κ).serve (bookApart (reach Y) d t) b = pure (fun k p => b (κ k, r.number k p), b) :=
  serve_map_pure (v := fun k no => b (κ k, no)) (serve_each fun _ => serve_call ..) _

theorem given_apart (t : Pt G → Y.first.Pages Y.Page) (n : S.short.Named) (l : S.short.Label) (b : Y.Book) :
    (midGiven C F g n l).serve (bookApart (reach Y) d t) b = pure (given C F b g n l, b) := by
  simp only [midGiven, given]
  split_ifs
  · rfl
  · rcases l with u | y <;> exact serve_map_pure (columns_apart d t _ _ b) _

theorem raw_apart (z : Y.Raw) (s : Shelf Y) : (midRaw z s.2).serve (bookApart (reach Y) d (held Y e)) s.1 =
    (fun r => ((r.1, r.2.2), r.2.1)) <$> coined e (shelve d z s) := by
  rcases z with x | ⟨r, g, e⟩ | ⟨rid, o⟩ | ⟨rid, o⟩ | ⟨g, j, i, h, b⟩ | ⟨κ, n⟩ | ⟨b, y⟩
  case inr.first => rw [first_shelved]; rfl
  case inr.salt =>
    simp only [midRaw, shelve, Keyed.fetch]
    split <;> rfl
  all_goals rfl

theorem typed_apart (z : G.Hash) (s : Shelf Y) :
    (fun r => ((r.1, s.2), r.2)) <$> (midTyped z).serve (bookApart (reach Y) d (held Y e)) s.1 =
      (fun r => ((r.1, r.2.2), r.2.1)) <$> coined e ((Y.expand z).serve (shelve d) s) := by
  rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩
  case coin.false =>
    have := first_shelved d e rid o s
    simp only [coined] at this
    simp only [Hashing.expand, Hashing.ask, serve_seq, serve_call, serve_map, pages_shelved, map_pure, coined, via_bind, this,
      pure_bind, via_pure, midTyped, bookApart]
  all_goals simp only [Hashing.expand, Hashing.ask, serve_call, serve_map, coined, via_map, via_call, midTyped, bare, bookApart,
    shelve, split, answered, Functor.map_map, hopsDrop, if_false]

theorem code_apart (z : G.Hash) (b : Y.Book) : (midCode z).serve (bookApart (reach Y) d (held Y e)) b =
    (fun a => (hopsDrop (fun _ => False) z a, b)) <$> coined e (call z) := by
  rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩
  case coin.false =>
    simp only [midCode, serve_map, serve_call, bookApart, coined, via_call, split, answered, map_pure, hopsDrop, if_false,
      Equiv.apply_symm_apply]
  all_goals rfl

/-- The named keys and the salts, beside the pages as they stand. -/
def sorted (s : HopsShelf S) : (Option S.short.Named × Salts Y) × Y.Book := ((s.2.map Prod.fst, s.1.2), s.1.1)

theorem mid_apart (c : HopsCore S) (s : HopsShelf S) :
    (fun r => (r.1, sorted r.2)) <$> coined e (hopsBelow C F true (fun _ => False) g d c s) =
      (fun r => (r.1.1, r.1.2, r.2)) <$> (mid C F g c (sorted s).1).serve (bookApart (reach Y) d (held Y e)) (sorted s).2 := by
  obtain ⟨s, o⟩ := s
  rcases c with z | z | (z | u) | n | ⟨a, x⟩
  · simp only [mid, hopsBelow, sorted, coined, via_map, serve_map, raw_apart, Functor.map_map]
  · have := congrArg ((fun r : (Hash.Ans G z × Salts Y) × Y.Book => (r.1.1, (o.map Prod.fst, r.1.2), r.2)) <$> ·)
      (typed_apart d e z s)
    simpa only [mid, hopsBelow, sorted, coined, via_map, serve_map, Functor.map_map] using this.symm
  · simp only [mid, hopsBelow, sorted, coined, via_map, serve_map, code_apart, Functor.map_map]
  · cases o with
    | none => rfl
    | some n =>
      have := serve_map_pure (given_apart C F g d (held Y e) n.1 (.inl u) s.1) (·, (sorted (s, some n)).1)
      exact (congrArg (Functor.map fun r => (r.1.1, r.1.2, r.2)) this).symm
  · cases o <;> rfl
  · have := serve_map_pure (given_apart C F g d (held Y e) ((o.map Prod.fst).getD (Classical.arbitrary _)) (.inr (a, x)) s.1)
      (·, (sorted (s, o)).1)
    exact (congrArg (Functor.map fun r => (r.1.1, r.1.2, r.2)) this).symm

theorem mean_held (ψ : (Pt G → Y.first.Pages Y.Page) → ℝ≥0∞) :
    mean (unif (Pt G → Exp G)) (fun e => ψ (held Y e)) = mean (unif (Pt G → Y.first.Pages Y.Page)) ψ := by
  let q : (Pt G → G.Expansion) × (Pt G → Y.first.Pages Y.Page) ≃ (Pt G → Exp G) :=
    ⟨fun x i => (x.1 i, Y.join (x.2 i)), fun e => (fun i => (e i).1, held Y e), 
      fun x => Prod.ext rfl (funext fun i => Y.join.symm_apply_apply _), fun e => by simp⟩
  have back (x) : held Y (q x) = x.2 := funext fun i => Y.join.symm_apply_apply _
  rw [← mean_unif_congr q, mean_unif_prod]
  simp only [back, mean_const]

/-- The lower world is the run with pages of their own. -/
theorem below_eq (τ : Y.Book) (D : HopsRun S α) (φ : α → ℝ≥0∞) :
    mean (G.oracle.law (Prod.fst <$> D.serve (hopsBelow C F true (fun _ => False) g d) ((τ, fun _ => none), none))) φ =
      mean (unif (Pt G → Y.first.Pages Y.Page)) fun t => mean (lawWith (ro (Hash.law G))
        ((D.serve (mid C F g) (none, fun _ => none)).serve (bookApart (reach Y) d t) τ) fun _ => none) fun r => φ r.1.1.1 := by
  have law : lawP (unif (Exp G)) = Hash.law G := funext fun z => by
    rcases z with x | ⟨r, g, e⟩ | ⟨rid, _ | _, o⟩ | ⟨g, j, i, h, b⟩ <;> rfl
  rw [Env.mean_law, ← mean_held]
  refine (mean_pure ..).trans ?_
  refine (congrArg (fun ν => mean (lawWith (ro ν) _ fun _ => none) fun r => φ r.1) law.symm).trans ?_
  rw [split_law, eager (ν := Hash.law G) (U := fun _ => Exp G) (fun _ => id) (fun _ => rfl) fun _ => (PMF.map_id _).symm]
  refine mean_congr _ fun e _ => ?_
  have := serve_abs sorted (h := fun c s => coined e (hopsBelow C F true (fun _ => False) g d c s))
    (h' := fun c u => (fun r => (r.1.1, r.1.2, r.2)) <$> (mid C F g c u.1).serve (bookApart (reach Y) d (held Y e)) u.2)
    (mid_apart C F g d e) D ((τ, fun _ => none), none)
  simp only [serve_serve_pair, mean_lawWith_map, via_map, via_serve, Option.getD_none, id]
  refine Eq.trans ?_ (congrArg (fun p => mean (lawWith (ro (Hash.law G)) p fun _ => none) fun r => φ r.1.1) this)
  simp only [mean_lawWith_map]

theorem mean_inst {β : Type} {i i' : Fintype β} [Nonempty β] {f f' : β → ℝ≥0∞} (h : ∀ b, f b = f' b) :
    mean (@unif β i _) f = mean (@unif β i' _) f' := by rw [unif_same i i', funext h]
end HopsPage
open Finset Function Classical Common Setting Streaming HopsPage
open scoped ENNReal

theorem hopsPages_of (h : HopsBook) : HopsPages := by
  intro G _ Y S C F most hm α D T R hT hR
  have c : (0 : ℝ) < Fintype.card G.Dg := by exact_mod_cast Fintype.card_pos
  refine (statDist_le_iff (by positivity)).2 (excess_le_of_means fun φ hφ => ?_)
  rw [ENNReal.ofReal_div_of_pos c, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, sq,
    mul_div_assoc]
  simp only [hopsAboveWorld, hopsBelowWorld, mean_bind]
  rw [mean_comm, mean_comm (unif (Lots Y)), ← mean_add_const]
  refine mean_mono _ fun g _ => ?_
  have key := h _ _ _ _ _ _ _ _ (reach Y) (ro (Hash.law G)) (fun _ => none) (fun a : α × _ => φ a.1) (fun _ => hφ _) _ _
    (HopsSpent.serve_two (mid_spent C F g hm) hT hR (none, fun _ => none))
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · simp only [above_eq]
    rw [mean_comm]
    exact mean_inst fun d => mean_inst fun τ => rfl
  · refine congrArg (· + _) ((mean_inst fun d => mean_inst fun τ => ?_).trans (mean_unif_prod _).symm)
    exact (mean_inst fun _ => rfl).trans (below_eq C F g d τ D φ).symm

end SeedEngine.Specified.Proof
