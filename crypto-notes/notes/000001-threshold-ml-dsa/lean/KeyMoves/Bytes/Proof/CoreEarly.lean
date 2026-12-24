import KeyMoves.Bytes.Proof.CoreFlat

/-! # The ideal KEM on fixed draws, and calls ahead of an act change no law -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
open GyreHelped.Links (eachOf)
variable {T : Sorts} {F : Frame T} {α β σ : Type}

theorem ideal_eq (code : Public → Prog (Call F) Call.Ans Prop) : idealChance code = (mean (eachOf fun _ => F.suite.keygen) fun keys =>
    mean (eachOf fun _ => F.suite.linkgen) fun links => eager keys links (code (pub keys links)) ind).toReal := by
  rw [idealChance, GyreHelped.Links.Kem.chance, Env.Pr, GyreHelped.Links.Kem.law_sample, GyreHelped.Links.Kem.mean_seeds]
  refine congrArg _ (congrArg _ (funext fun keys => ?_))
  refine (mean_eachOf_unif (fun x : F.Slot => F.suite.enc (keys x.host).1) _).trans ?_
  simp only [eager]
  rw [mean_comm (eachOf _), ← mean_unif_congr (Equiv.arrowProdEquivProdArrow F.Slot (fun _ => F.suite.Coins) fun _ => GyreHelped.Links.Key).symm, mean_unif_prod]
  refine congrArg _ (funext fun coins => congrArg₂ _ (by congr!) (funext fun u => ?_))
  refine Eq.trans ?_ (client_law_of keys true (fun _ => none) (idealKem keys fun x => (coins x, u x)) code)
  congr 3
  funext a; cases a
  · rfl
  · simp only [if_true, GyreHelped.Links.Kem.ideal, GyreHelped.Links.Kem.spared, idealKem]
    show Option.elim (GyreHelped.Links.Kem.owner (κ := F.suite.capsule) _ (ctOf keys fun x => (coins x, u x)) ..) _ _ = _
    cases GyreHelped.Links.Kem.owner (κ := F.suite.capsule) Frame.Slot.host (ctOf keys fun x => (coins x, u x)) _ _ <;> rfl

variable (keys : Keys F) (links : Links F) (t : Caps F)
/-- The same host as a program over the table. -/
def overTable : (c : Call F) → Sigs → Prog (@Table T) (Table.Val F) (c.Ans × Sigs)
  | .val z, s => (·, s) <$> call (R := Table.Val F) (.inl z)
  | .str o, s => (·, s) <$> call (R := Table.Val F) (.inr (.inl o))
  | .coins p K j n, s => (·, s) <$> call (R := Table.Val F) (.inr (.inr (p, K, j, n)))
  | c, s => (fun r => (r.1, r.2.1)) <$> sample (eagerHost keys links t c (s, fun _ => none, ()))
theorem eager_table (p : Prog (Call F) Call.Ans α) (s tb) (φ : α → ℝ≥0∞) : mean (lawWith (eagerHost keys links t) p (s, tb, ())) (fun r => φ r.1) =
    mean (lawWith (ro (Table.law F)) (p.serve (overTable keys links t) s) tb) fun r => φ r.1.1 := by
  rw [mean_lawWith_serve, ← lawWith_abs (fun u : Sigs × Tbl F × Unit => (u.1, u.2.1)) (h := eagerHost keys links t) (fun c u => ?_) p (s, tb, ()), mean_map]
  cases c <;> simp only [under, overTable, eagerHost, answers, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp, PMF.pure_map] <;> rfl
theorem eager_skip {p : Prog (Call F) Call.Ans β} {n} (hp : Flat (·.isOracle = true) (fun _ => 1) p n) (q : Prog (Call F) Call.Ans α) (u) (φ : α → ℝ≥0∞) :
    mean (lawWith (eagerHost keys links t) (p >>= fun _ => q) u) (fun r => φ r.1) = mean (lawWith (eagerHost keys links t) q u) fun r => φ r.1 := by
  have early (z : @Table T) (s tb) : mean (ro (Table.law F) z tb) (fun r => mean (lawWith (eagerHost keys links t) q (s, r.2, ())) fun r => φ r.1) =
      mean (lawWith (eagerHost keys links t) q (s, tb, ())) fun r => φ r.1 := by
    rcases e : tb z with _ | v
    · simp only [ro_none _ e, mean_map, eager_table]
      exact (ro_early _ z _ tb e (φ := fun r : (α × Sigs) × _ => φ r.1.1) fun _ _ _ => rfl).symm
    · rw [ro_some _ e, mean_pure]
  induction p generalizing u n with
  | ret a => rfl
  | draw => exact hp.elim
  | ask c k ih =>
    refine (mean_bind ..).trans ((mean_congr _ fun r _ => ih r.1 (hp.2.2 _) r.2).trans ?_)
    cases c
    case opens | sign | check => exact nomatch hp.1
    case kem => simp only [eagerHost, answers, PMF.pure_map, mean_pure]
    all_goals simp only [eagerHost, answers, mean_map]; exact early ..

variable {P : Public} {view : σ → State (On T)} {f : (ℕ → T.V) → Act (On T) → Proofs → σ → Code F (List (Val (On T)) × List ℕ × σ)}
theorem longer_eq (m z) : ∃ p : Prog (Call F) Call.Ans Unit, Flat (·.isOracle = true) (fun _ => 1) p (Move.weight m) ∧
    longer P view f m z = p >>= fun _ => world f m z := by
  cases m
  case act x _ =>
    simp only [longer]; split
    exacts [⟨_, ahead_flat .., rfl⟩, ⟨pure (), trivial, rfl⟩]
  all_goals exact ⟨pure (), trivial, rfl⟩
theorem eager_longer (A : Prog (@Move T) (fun _ => @Answer T) α) (z) (φ : α × σ × (ℕ → T.V) → ℝ≥0∞) :
    eager keys links (A.serve (longer P view f) z) φ = eager keys links (A.serve (world f) z) φ := by
  unfold eager; refine congrArg _ (funext fun t => ?_)
  generalize start F = u
  induction A generalizing z u with
  | ret a => rfl
  | draw l k ih => exact (mean_bind ..).trans ((mean_congr _ fun b _ => ih b z u).trans (mean_bind ..).symm)
  | ask m k ih =>
    obtain ⟨p, hp, e⟩ := longer_eq (P := P) (view := view) (f := f) m z
    simp only [Prog.serve, e, ← Prog.bind_eq, bind_assoc, eager_skip keys links t hp, mean_lawWith_seq (p := world f m z), ih]
theorem calls_more {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {g g' : α → Prog Q R β} {n h : ℕ} (hp : (p >>= g).Calls o n)
    (i : ∀ a n, (g a).Calls o n → (g' a).Calls o (n + h)) : (p >>= g').Calls o (n + h) := by
  induction p generalizing n with
  | ret a => exact i a n hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1.trans (Nat.le_add_right ..), fun r => (ih r (hp.2 r)).mono (by have := hp.1; omega)⟩
theorem longer_calls {A : Prog (@Move T) (fun _ => @Answer T) α} {held n z} (hA : Weighs Move.weight A held) (h : (A.serve (world f) z).Calls Call.isOracle n) :
    (A.serve (longer P view f) z).Calls Call.isOracle (n + held) := by
  induction A generalizing z n held with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hA b) (h b)
  | ask m k ih =>
    obtain ⟨p, hp, e⟩ := longer_eq (P := P) (view := view) (f := f) m z
    simp only [Prog.serve, e, ← Prog.bind_eq, bind_assoc]
    exact (hp.calls fun x e => by rw [e]; rfl).bind_le (fun _ => calls_more h fun r _ => ih r.1 (hA.2 _)) (by have := hA.1; omega)

end KeyMoves.Bytes
