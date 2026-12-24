import Graupel.Moves.Proof.RareCcaDefs
/-! # The advantage of the reduction to one capsule, as a difference of two runs -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare.Cca
open Classical Finset Common Common.Hop
open Common (Closed Nothing odds)
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {Q Z Z' β : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

/-- Calls below get the answers o, and private calls go to the tables. -/
def answered (o : (c : Q) → R c) : (c : Q ⊕ Z) → Prog Z V (Two R V c) | .inl c => pure (o c) | .inr z => call z
theorem fixed_answered (ν : (z : Z) → PMF (V z)) (o : (c : Q) → R c) (g) (p : Prog (Q ⊕ Z) (Two R V) β) (T : Tab V) :
    fixed g ((p.serve (keeps ν) T).via fun c => (pure (o c) : Closed _)) = lazyT ν (p.via (answered o)) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T)
  | ask y k ih =>
    rcases y with c | z
    · exact ih (o c) T
    · show fixed g (((keeps ν (.inr z) T).bind fun r => (k r.1).serve (keeps ν) r.2).via _) =
        lazyT ν (.ask z fun r => (k r).via (answered o)) T
      cases h : T z with
      | some v => rw [lazyT_ask_some _ h]; simp only [keeps, h]; exact ih v T
      | none => rw [lazyT_ask_none _ h]; simp only [keeps, h]; exact congrArg _ (funext fun v => ih v _)
theorem fixed_aside_answered (ν : (z : Z) → PMF (V z)) (o : (c : Q) → R c) (g) (p : Prog (Q ⊕ Z) (Two R V) β) :
    fixed g ((aside ν p).via fun c => (pure (o c) : Closed _)) = lazy ν (p.via (answered o)) fun _ => none := by
  rw [aside, Hop.via_map, Hop.fixed_map, fixed_answered, lazy_eq_map]

/-! ## The stores under a route -/
variable (r : (z : Z) → Prog Z' V' (V z)) (m : Means L kem V) (F : Prims E L kem.CT)
/-- The means with each call sent through r. -/
def routed : Means L kem V' :=
  ⟨fun k x => (m.pub k x).via r, fun v h k x => (m.secret v h k x).via r, m.wrap, fun v s c => (m.unwrap v s c).via r⟩
theorem ask_via (v : Vault L kem) (k x) : (v.ask m k x).via r = v.ask (routed r m) k x := by
  rw [Vault.ask, Vault.ask, Hop.via_map]; cases v.shown k x <;> rfl
theorem supply_via (s ek x v) : (supply m s ek x v).via r = supply (routed r m) s ek x v := by
  rcases x with ⟨u, k, x⟩ | _ | _
  · simp only [supply, Vault.read]
    split
    · split
      · exact Hop.via_map ..
      · rw [Hop.via_map, ask_via]
    · rw [Hop.via_map, ask_via]
  · rfl
  · exact Hop.via_map ..
theorem stores_via (x v) : (stores F m x v).via r = stores F (routed r m) x v := by
  rcases x with _ | _ | _ | _ | _
  · simp only [stores, Hop.via_map, Hop.via_serve, supply_via]
  · exact ask_via ..
  all_goals rfl
theorem routed_tabled (read : (z : Spot L kem.CT) → Prog Z V z.Ans) : routed r (tabled read) = tabled fun z => (read z).via r := by
  simp only [routed, tabled, means]
  congr 1
  funext v h k x
  rcases h with _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ <;> rcases x with ⟨_ | _ | _⟩ | _ | _ | _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ <;>
    first | rfl | (simp only [secret]; split <;> first | rfl | exact Hop.via_map ..)

/-! ## The reduction under its oracle -/
variable (s : Seat L) (n : ℕ)
/-- The problem's oracle, which refuses the capsule c. -/
def opening (dk : kem.DK) (c : kem.CT) (c' : kem.CT) : Option Key := if c' = c then none else some (kem.decaps dk c')
theorem host_via (dk : kem.DK) (y : kem.CT × Key) (x t) : ((toCca (α := Bool) F s n).host x (y, t)).via (answered (opening dk y.1)) =
    (fun r => (r.1, y, r.2)) <$> probe F s n dk y x t := by
  have a : routed (answered (V := Spot.Ans) (opening dk y.1)) (tabled fun z : Spot L kem.CT => call (Sum.inr z)) = tabled call :=
    (routed_tabled ..).trans (congrArg _ (funext fun z => via_call ..))
  obtain ⟨b, v⟩ := t
  simp only [toCca, probe]
  refine (via_ite ..).trans (Eq.trans ?_ (apply_ite ..).symm)
  congr 1
  · rw [Hop.via_map, stores_via, a, Functor.map_map]
  · rw [Hop.via_map, stores_via, Functor.map_map]
    congr 1
    · funext r
      by_cases o : Twice y r.2
      · rw [if_pos o]; exact if_pos o
      · rw [if_neg o]; exact if_neg o
    · congr 1
      simp only [Caps.means, ← a, routed, swapped]
      congr 1
      funext v d c
      split
      · rw [Hop.via_map, via_call]; simp only [answered, opening]; split <;> rfl
      · rfl
theorem mean_swap {N : ℕ} (p : Fin N → PMF β) (i : Fin N) (G : (Fin N → β) → β → ℝ≥0∞) :
    mean (p i) (fun a => mean (each N p) fun v => G (update v i a) (v i)) = mean (each N p) fun v => mean (p i) (G v) := by
  rw [mean_each_update p i fun v => mean (p i) (G v)]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_each_update p i, mean_comm]
  simp only [update_self, update_idem]
/-- One key pair may be drawn anew. -/
theorem mean_pairs (G : Pairs L kem → kem.EK × kem.DK → ℝ≥0∞) :
    mean kem.keygen (fun a => mean (pairsLaw L kem) fun κ => G (update κ s.1 (update (κ s.1) s.2 a)) (κ s.1 s.2)) =
      mean (pairsLaw L kem) fun κ => mean kem.keygen (G κ) := by
  have this (a) := mean_each_update (fun _ : L.Place => each 128 fun _ => kem.keygen) s.1
    fun κ => G (update κ s.1 (update (κ s.1) s.2 a)) (κ s.1 s.2)
  simp only [update_self, update_idem] at this
  unfold pairsLaw
  simp only [this]
  rw [mean_each_update _ s.1 fun κ => mean kem.keygen (G κ),
    mean_swap (fun _ => kem.keygen) s.2 fun A d => mean (each _ fun _ => each 128 fun _ => kem.keygen) fun κ => G (update κ s.1 A) d]
  exact congrArg _ (funext fun A => mean_comm ..)
theorem cca_run (B : Caller L kem) (a : kem.EK × kem.DK) (y : kem.CT × Key) :
    fixed (fun _ => ()) (((toCca F s n).run B (a.1, y)).via fun c => (pure (opening a.2 y.1 c) : Closed _)) true =
      mean (pairsLaw L kem) fun κ => mean (unif (Early L → Key)) fun f => let κ' := update κ s.1 (update (κ s.1) s.2 a)
        run Spot.law (probe F s n a.2 y) (B (publics κ')) (false, rekey (junk s κ' (κ s.1 s.2).2) (start κ' f)) fun t => ind (Accepts s n y t.2) := by
  rw [Layer.run, fixed_aside_answered, ← avg_true, Hop.avg_eq_mean, Hop.via_bind]
  have : ((toCca (α := Bool) F s n).first (a.1, y)).via (answered (opening a.2 y.1)) =
      (fun k => (update k.1 s a.1, y, false, .first (update k.1 s a.1) k.2)) <$> closed (rings L kem) :=
    (Hop.via_map ..).trans (congrArg _ ((via_via ..).trans (congrArg (Prog.via · _) (funext fun e => e.elim))))
  erw [this, bind_map_left, mean_rings]
  refine congrArg _ (funext fun κ => congrArg _ (funext fun f => ?_))
  have p : update (publics κ) s a.1 = publics (update κ s.1 (update (κ s.1) s.2 a)) := funext fun b => by
    obtain ⟨c, j⟩ := s; obtain ⟨c', j'⟩ := b
    by_cases o : c' = c
    · subst o; by_cases o : j' = j <;> simp [publics, o]
    · simp [publics, o]
  have q : Vault.first (update (publics κ) s a.1) (ringOf κ f) = rekey (junk s (update κ s.1 (update (κ s.1) s.2 a)) (κ s.1 s.2).2)
      (start (update κ s.1 (update (κ s.1) s.2 a)) f) := by
    have : ringOf κ f = fun b => { ringOf (update κ s.1 (update (κ s.1) s.2 a)) f b with
        dk := junk s (update κ s.1 (update (κ s.1) s.2 a)) (κ s.1 s.2).2 b } := funext fun b => by
      obtain ⟨c, j⟩ := s; obtain ⟨c', j'⟩ := b
      simp only [ringOf, junk]
      congr 1
      by_cases o : c' = c
      · subst o; by_cases o : j' = j <;> simp [o]
      · simp [o]
    rw [p, this]; rfl
  dsimp only
  erw [Hop.via_bind, Hop.via_serve, ← serve_abs (fun t => (y, t)) (fun x t => (host_via F s n a.2 y x t).symm), bind_map_left]
  rw [q, p, run]
  refine (congrArg (mean · indB) (lazy_map (fun r : Bool × Bool × Vault L kem =>
    decide (n < r.2.2.toward s ∧ ∃ x, .asked y.2 x ∈ r.2.2.log ∧ sentIn x = some y.1)) _ _)).trans ?_
  rw [mean_map]
  exact congrArg _ (funext fun r => by simp only [indB, ind, Accepts, decide_eq_true_eq]; congr)
theorem fixed_draw (g : (z : Z) → V z) (q : PMF β) (k : β → Prog Z V Bool) :
    fixed g (sample q >>= k) true = mean q fun b => fixed g (k b) true := bind_true ..
theorem cca_eq (B : Caller L kem) : kem.cca ((toCca F s n).run B) = (wins F s n B true).toReal - (wins F s n B false).toReal := by
  have this (b : Bool) : odds (do
      let k ← sample kem.keygen; let y := kem.encaps k.1 (← sample (unif Key)); let u ← sample (unif Key)
      ((toCca F s n).run B (k.1, y.1, if b then y.2 else u)).via fun c => pure (if c = y.1 then none else some (kem.decaps k.2 c))) =
      (wins F s n B b).toReal := by
    have e (a) (κ : Pairs L kem) : update κ s.1 (update (κ s.1) s.2 a) s.1 s.2 = a := by simp
    have o (a : kem.EK × kem.DK) (u u' : Key) := cca_run F s n B a ((kem.encaps a.1 u).1, if b then (kem.encaps a.1 u).2 else u')
    unfold opening at o
    rw [odds, wins, ← mean_pairs s]
    simp only [fixed_draw, o, show ∀ κ : Pairs L kem, publics κ s = (κ s.1 s.2).1 from fun _ => rfl, e]
    refine congrArg _ (congrArg _ (funext fun a => ?_))
    rw [mean_comm]
    simp only [mean_comm (unif Key) (pairsLaw L kem), mean_comm (unif Key) (unif (Early L → Key))]
  exact congrArg₂ (· - ·) (this true) (this false)
end Graupel.Reshare.Moves.Rare.Cca
