import Glaze.Finer.Game.Proof.Sessions.Basics
-- A copy of `Glaze.Game.Proof.Sessions.StepsLoops` for cells of 11 bits and more signers.
/-! # Sessions: couplings along loops, and steps under the control layer -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

section General
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → PMF (R x × σ)}
  {h' : (x : Q') → τ → PMF (R' x × τ)}
/-- Two loops over one range. The invariant reads the values of the passes that are done. -/
theorem coupled_each {n : ℕ} (f : Fin n → Prog Q R α) (f' : Fin n → Prog Q' R' β) (I : (Fin n → Option (α × β)) → σ → τ → Prop)
    (step : ∀ m D s t, D m = none → I D s t →
      Coupled (fun r r' => I (update D m (some (r.1, r'.1))) r.2 r'.2) 1 0 (lawWith h (f m) s) (lawWith h' (f' m) t))
    {s t} (hs : I (fun _ => none) s t) :
    Coupled (fun r r' => I (fun m => some (r.1 m, r'.1 m)) r.2 r'.2) 1 0 (lawWith h (each n f) s) (lawWith h' (each n f') t) := by
  induction n generalizing s t with
  | zero => exact Coupled.pure (by convert hs using 2)
  | succ n ih =>
    rw [each_succ, each_succ, lawWith_seq, lawWith_seq]
    refine coupled_bind (step 0 _ s t rfl hs) fun r r' e => ?_
    rw [lawWith_seq, lawWith_seq]
    refine coupled_bind (ih (fun m => f m.succ) (fun m => f' m.succ) (fun D => I (Fin.cons (some (r.1, r'.1)) D))
      (fun m D s t hD i => ?_) ?_) fun y y' e => Coupled.pure ?_
    · simpa only [Fin.cons_update] using step m.succ _ s t (by simpa using hD) i
    · convert e using 1; funext m; refine Fin.cases ?_ (fun m => ?_) m <;> simp
    · convert e using 1; funext m; refine Fin.cases ?_ (fun m => ?_) m <;> simp
/-- A loop with no value beside a fold, over one list with no repeats. The invariant reads the set of the passes that are done. -/
theorem coupled_fold {ι γ : Type} (f : ι → Prog Q R Unit) (f' : γ → ι → Prog Q' R' γ) (I : Set ι → σ → γ → τ → Prop)
    (step : ∀ m D s c t, m ∉ D → I D s c t →
      Coupled (fun r r' => I (insert m D) r.2 r'.1 r'.2) 1 0 (lawWith h (f m) s) (lawWith h' (f' c m) t))
    (l : List ι) (hl : l.Nodup) {D s c t} (hD : ∀ m ∈ l, m ∉ D) (hs : I D s c t) :
    Coupled (fun r r' => I (D ∪ {m | m ∈ l}) r.2 r'.1 r'.2) 1 0 (lawWith h (l.forM f) s) (lawWith h' (l.foldlM f' c) t) := by
  induction l generalizing D s c t with
  | nil => exact Coupled.pure (by simpa using hs)
  | cons m l ih =>
    rw [List.forM_eq_forM, List.forM_cons, List.foldlM_cons, lawWith_seq, lawWith_seq]
    refine coupled_bind (step m D s c t (hD m (by simp)) hs) fun r r' e => ?_
    have := ih (List.nodup_cons.1 hl).2 (D := insert m D) (fun x hx => by
      rintro (rfl | h); exacts [(List.nodup_cons.1 hl).1 hx, hD x (by simp [hx]) h]) e
    rw [List.forM_eq_forM] at this
    refine this.mono (fun y y' i => ?_) le_rfl le_rfl
    convert i using 1; ext x; simp; tauto
theorem lawWith_served {g : (y : Q') → τ → PMF (R' y × τ)} (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ) (t : τ) :
    lawWith g (p.serve k s) t = (lawWith (under g k) p (s, t)).map fun r => ((r.1, r.2.1), r.2.2) := lawWith_serve _ _ _ _
theorem coupled_map_left {α' : Type} {f : α → α'} {Rel : α' → β → Prop} {p : PMF α} {p' : PMF β}
    (c : Coupled (fun a b => Rel (f a) b) 1 0 p p') : Coupled Rel 1 0 (p.map f) p' := by
  simpa only [PMF.map_id] using Coupled.map (g := id) c
theorem coupled_map_right {β' : Type} {f : β → β'} {Rel : α → β' → Prop} {p : PMF α} {p' : PMF β}
    (c : Coupled (fun a b => Rel a (f b)) 1 0 p p') : Coupled Rel 1 0 p (p'.map f) := by
  simpa only [PMF.map_id] using Coupled.map (f := id) c
/-- One draw on both sides. -/
theorem coupled_same {α' β' : Type} {Rel : α' → β' → Prop} (p : PMF α) {f : α → PMF α'} {f' : α → PMF β'}
    (c : ∀ a ∈ p.support, Coupled Rel 1 0 (f a) (f' a)) : Coupled Rel 1 0 (p.bind f) (p.bind f') :=
  coupled_bind (coupled_left (P := (· ∈ p.support)) (Coupled.refl p) fun _ h => h) fun a b e => e.1 ▸ c a e.2
/-- A uniform value, and the same value with a shift. -/
theorem coupled_shift {G : Type} [AddGroup G] [Fintype G] (x : G) :
    Coupled (fun a b => b = x + a) 1 0 (Common.unif G) (Common.unif G) := by
  have := coupled_map_right (f := (x + ·)) (Rel := fun a b => b = x + a)
    ((Coupled.refl (Common.unif G)).mono (fun a b e => by rw [e]) le_rfl le_rfl)
  rwa [show (Common.unif G).map (x + ·) = Common.unif G from unif_map_equiv (Equiv.addLeft x)] at this
end General

variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)
theorem number_inj {b b' : ℕ} {n n' : Fin Γ.ρ.K} (e : number b n = number b' n') : b = b' ∧ n = n' := by
  have k : 0 < Γ.ρ.K := n.pos
  have e1 : b = b' := by
    have := congrArg (· / Γ.ρ.K) e
    simpa [number, Nat.add_comm, Nat.add_mul_div_right _ _ k, Nat.div_eq_of_lt n.2, Nat.div_eq_of_lt n'.2] using this
  subst e1; exact ⟨rfl, Fin.ext (by simpa [number] using e)⟩
theorem number_lt {b B : ℕ} (h : b < B) (n : Fin Γ.ρ.K) : number b n < B * Γ.ρ.K := by
  have := n.2; have := Nat.mul_le_mul_right Γ.ρ.K (Nat.succ_le_of_lt h)
  simp only [number, Nat.succ_mul] at *; omega
theorem heldBy_heldBy (i : Party Γ.ρ) : (d.heldBy i).heldBy i = d.heldBy i := by
  simp only [Deal.heldBy]; congr 1 <;> funext x <;> split_ifs <;> rfl
theorem rest_heldBy (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) : Γ.Δ.rest (d.heldBy i) S i = Γ.Δ.rest d S i := by
  simp only [Dealer.rest, heldBy_heldBy]
/-- The two sides after a program of a hidden party. -/
def After {α : Type} (r : α × LeftSt Γ) (r' : α × NowSt U Z) : Prop :=
  Halted U Z j K' r.2 r'.2 ∨ r.1 = r'.1 ∧ Tie U Z d a K K' r.2 r'.2
/-- The hosts of the operations of party `i`. -/
abbrev leftOp (i : Party Γ.ρ) (y : Op Γ) := leftHost U g d a j (.act i y)
abbrev nowOp (i : Party Γ.ρ) (y : Op Γ) := nowHost U Z g N d a j K (.act i y)
/-- A step keeps the tie if the checks of the party do so under the two hosts. -/
theorem keepsTie_step (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In Γ)
    (h : ∀ t L (R : NowSt U Z), i ∉ U.1 → (model Γ N.a N.s).allows t.1 i run x → Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1 →
      Tie U Z d a K K' L R → Coupled (After U Z j d a K K') 1 0
        (lawWith (leftOp U j g d a i) (control (keyOf d a).pub i run x (t.2 i)) L)
        (lawWith (nowOp U Z j g N d a K i) (control (keyOf d a).pub i run x (t.2 i)) R)) :
    KeepsTie U Z j g N d a K K' (.step i run x) := by
  intro t L R hs ht
  refine Coupled.map ?_
  simp only [ruling]
  split_ifs with c
  · rw [lawWith_map, lawWith_map, lawWith_via, lawWith_via]
    simp only [lawWith_call]
    refine Coupled.map ((h t L R c.1 c.2.1 hs ht).mono (fun r r' e => ?_) le_rfl le_rfl)
    rcases e with e | ⟨e, i⟩
    · exact .inl e
    · exact .inr ⟨by rw [e], by rw [e], i⟩
  · exact Coupled.pure (.inr ⟨rfl, rfl, ht⟩)
/-- After a stop, any two programs may follow. -/
theorem after_halted {α : Type} (i : Party Γ.ρ) (p p' : Code Γ α) {L R} (e : Halted U Z j K' L R) :
    Coupled (After U Z j d a K K') 1 0 (lawWith (leftOp U j g d a i) p L) (lawWith (nowOp U Z j g N d a K i) p' R) :=
  (coupled_stopped (Stop := Halted U Z j K') (fun x => halted_left U Z j g d a K' (.act i x))
    (fun x => halted_right U Z j g N d a K K' (.act i x)) p p' e).mono (fun _ _ e => .inl e) le_rfl le_rfl

end Glaze.Game.Sess
