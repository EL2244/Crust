import Rime.Estimates.Repair.Proof.MoveMacBadAct
import Rime.Estimates.Repair.Proof.MoveMacBadEnd
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.MacHop
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
theorem val_le_pot {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} {o : Q → Bool}
    (Inv : σ → ℕ → Prop) (Ψ : σ → ℕ → ℝ≥0∞) (last : ∀ a s k, Inv s k → fin a s ≤ Ψ s k)
    (keep : ∀ x s k, Inv s k → (o x).toNat ≤ k → ∀ r ∈ (h x s).support, Inv r.2 (k - (o x).toNat))
    (step : ∀ x s k, Inv s k → (o x).toNat ≤ k → avg (h x s) (fun r => Ψ r.2 (k - (o x).toNat)) ≤ Ψ s k)
    (p : Prog Q R α) : ∀ k s, Law.Calls o p k → Inv s k → val h fin p s ≤ Ψ s k := by
  induction p with
  | ret a => intro k s _ i; rw [val_ret]; exact last a s k i
  | draw q f ih => intro k s c i; rw [val_draw]; exact (avg_le_avg fun b hb => ih b k s (c b hb) i).trans (avg_const ..).le
  | ask x f ih =>
    intro k s c i; rw [val_ask]
    exact (avg_le_avg fun r hr => ih r.1 _ _ (c.2 r.1) (keep x s k i c.1 r hr)).trans (step x s k i c.1)
variable {G : Setting} {T : Signer G}
theorem hit_self (m : List Made) (gh : Ghost) : hit m m gh = false := by
  cases m with
  | nil => rfl
  | cons e m => exact decide_eq_false fun h => List.cons_ne_self e m h.1.symm
theorem guess_le (x : Call T) (o : Over G) : (guessOf x o).toList.length ≤ (!x.isOra).toNat := by
  cases x <;> first | exact Nat.zero_le _ | exact Option.length_toList_le
def marks (m : List Made) (gh : Ghost) : List Dig := m.map Made.mac ++ gh.guesses.map (·.b.2)
theorem after {x : Call T} {o : Over G} {gh : Ghost} {U U' : Tab (V3 T)} {b : x.Reply × Over G} (h : Only o.made U)
    (c : (SameMacs U U' ∧ PStep x o none b) ∨ ∃ i v, U' (.inl (macPt i)) = some v ∧
      (∀ i', i' ≠ i → U' (.inl (macPt i')) = U (.inl (macPt i'))) ∧ PStep x o (some (i, v)) b) :
    Only b.2.made U' ∧ b.2.made.length + (gh.next x o b.2).guesses.length ≤
      o.made.length + gh.guesses.length + (!x.isOra).toNat ∧
    (hit o.made b.2.made gh = true → x.isOra = false ∧ Fresh U U' (marks o.made gh)) := by
  have g := guess_le x b.2
  rcases c with ⟨s, (e : b.2.made = o.made)⟩ | ⟨i, v, a, s, e, n, m⟩
  · rw [e, hit_self]
    refine ⟨fun i hi => (s i).trans (h i hi), ?_, fun f => by cases f⟩
    simp only [Ghost.next, List.length_append]; omega
  · rw [e]
    refine ⟨fun i' hi => ?_, ?_, fun f => ⟨m, i, v, ?_⟩⟩
    · rw [List.map_cons, List.mem_cons, not_or] at hi
      exact (s i' hi.1).trans (h i' hi.2)
    · simp only [Ghost.next, n, m, List.length_append, List.length_cons, Option.toList_none, List.length_nil,
        Bool.not_false, Bool.toNat_true]
      omega
    · have f := of_decide_eq_true f
      exact ⟨h i f.2.1, a, List.mem_append.2 f.2.2⟩
variable [M : Caps]
def hostL (x : Call T) (s : St T × Tab (V3 T)) : PMF (x.Reply × St T × Tab (V3 T)) :=
  (lazyT law3 (hostG x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
theorem hostL_eq (x : Call T) (o : Over G) (t : Still.State T) (gh : Ghost) (U : Tab (V3 T)) :
    hostL x (((o, t), gh), U) = (lazyT law3 ((if o.lost then (·, o) <$> refused x else act 6 x o).serve down t) U).map
      fun r => (r.1.1.1, ((r.1.1.2, r.1.2), gh.next x o r.1.1.2), r.2) := by
  show (lazyT law3 ((fun r : x.Reply × Over G × Still.State T => (r.1, r.2, gh.next x o r.2.1)) <$>
    ((fun r : (x.Reply × Over G) × Still.State T => (r.1.1, r.1.2, r.2)) <$>
      (if o.lost then (·, o) <$> refused x else act 6 x o).serve down t)) U).map _ = _
  rw [lazyT_map, lazyT_map, PMF.map_comp, PMF.map_comp]; rfl
omit M in
def Inv (N : ℕ) (s : St T × Tab (V3 T)) (k : ℕ) : Prop :=
  Only s.1.1.1.made s.2 ∧ s.1.1.1.made.length + s.1.2.guesses.length + k ≤ N
omit M in
def pot (N : ℕ) (s : St T × Tab (V3 T)) (k : ℕ) : ℝ≥0∞ :=
  indB s.1.2.flag + (k * (N + 1) + s.1.2.guesses.length : ℕ) * unit512
theorem inv_keep (N : ℕ) (x : Call T) (s : St T × Tab (V3 T)) (k : ℕ) (i : Inv N s k) (l : (!x.isOra).toNat ≤ k) :
    ∀ r ∈ (hostL x s).support, Inv N r.2 (k - (!x.isOra).toNat) := by
  obtain ⟨⟨⟨o, t⟩, gh⟩, U⟩ := s
  intro r hr
  rw [hostL_eq] at hr
  obtain ⟨r₁, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨a, b, -⟩ := after (o := o) (gh := gh) i.1 (macPath_step (mp_host x o) t U r₁ h₁)
  have := i.2
  exact ⟨a, by dsimp only at this ⊢; omega⟩
theorem pot_step (N : ℕ) (x : Call T) (s : St T × Tab (V3 T)) (k : ℕ) (i : Inv N s k) (l : (!x.isOra).toNat ≤ k) :
    avg (hostL x s) (fun r => pot N r.2 (k - (!x.isOra).toNat)) ≤ pot N s k := by
  obtain ⟨⟨⟨o, t⟩, gh⟩, U⟩ := s
  rw [hostL_eq, avg_map]
  have few : (marks o.made gh).length ≤ N := by
    have := i.2
    simp only [marks, List.length_append, List.length_map] at this ⊢; omega
  let n := (!x.isOra).toNat
  refine (avg_le_avg (F' := fun r => n * indB (decide (Fresh U r.2 (marks o.made gh))) +
    (indB gh.flag + ((k - n) * (N + 1) + gh.guesses.length + n : ℕ) * unit512)) fun r hr => ?_).trans ?_
  · obtain ⟨-, -, c⟩ := after (o := o) (gh := gh) i.1 (macPath_step (mp_host x o) t U r hr)
    have g := guess_le x r.1.1.2
    show indB (gh.flag || hit o.made r.1.1.2.made gh) + _ ≤ _
    rw [← add_assoc]
    refine add_le_add ?_ (mul_le_mul_left (Nat.cast_le.2 ?_) _)
    · cases e : hit o.made r.1.1.2.made gh with
      | false => rw [Bool.or_false]; exact le_add_self
      | true =>
        obtain ⟨m, f⟩ := c e
        simp only [n, m, f, Bool.or_true, indB, Bool.not_false, Bool.toNat_true, decide_true, if_true, Nat.cast_one, mul_one]
        exact le_self_add
    · simp only [Ghost.next, List.length_append, n]; omega
  · rw [avg_add, avg_const]
    have hit : avg (lazyT law3 ((if o.lost then (·, o) <$> refused x else act 6 x o).serve down t) U)
        (fun r => n * indB (decide (Fresh U r.2 (marks o.made gh)))) ≤ (n * N : ℕ) * unit512 := by
      cases e : x.isOra with
      | true => simp only [n, e, Bool.not_true, Bool.toNat_false, Nat.cast_zero, zero_mul, avg_const, le_refl]
      | false =>
        simp only [n, e, Bool.not_false, Bool.toNat_true, Nat.cast_one, one_mul]
        exact (macPath_hit (mp_host x o) t U _).trans (mul_le_mul_left (Nat.cast_le.2 few) _)
    refine (add_le_add hit le_rfl).trans (le_of_eq ?_)
    have e : n * N + ((k - n) * (N + 1) + gh.guesses.length + n) = k * (N + 1) + gh.guesses.length := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ k from l)
      rw [Nat.add_sub_cancel_left]; ring
    rw [add_left_comm, ← add_mul, ← Nat.cast_add, e]; rfl
theorem first_support (c : Win) : ∀ y ∈ (lazyT law3 (firstG T c) fun _ => none).support,
    y.1.2.1.1.made = [] ∧ y.1.2.2 = ⟨false, []⟩ ∧ ∀ z : Spot G, y.2 (.inl z) = none := by
  intro y hy
  rw [firstG, lazyT_map] at hy
  obtain ⟨y₁, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  rw [first3, lazyT_bind] at h₁
  obtain ⟨y₂, h₂, h₁⟩ := (PMF.mem_support_bind_iff ..).1 h₁
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h₁
  exact ⟨rfl, rfl, second_spot _ _ y₂ h₂⟩
theorem bad_le (T : Signer G) (c : Win) (_hc : ∀ x, Countable (T.A x))
    (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) (N : ℕ) (hN : Sends Call.isOra A N) :
    (Game.on law3 (firstG T c) hostG fun _ s => bad s).chance A ≤ (N + 1 : ℕ) ^ 2 / 2 ^ 512 := by
  have main : lazy law3 (play (firstG T c) hostG (fun _ s => bad s) A) (fun _ => none) true ≤
      (N * (N + 1) : ℕ) * unit512 := by
    rw [play, lazy_bind, bind_true]
    refine (avg_le_avg fun y hy => ?_).trans (avg_const _ _).le
    obtain ⟨a, b, e⟩ := first_support c y hy
    refine (lazy_run law3 hostG (fun _ s => bad s) (A y.1.1) y.1.2 y.2).le.trans ?_
    refine (val_le_pot (h := hostL) (o := fun x => !x.isOra) (Inv N) (pot N) (fun _ s k i => ?_) (inv_keep N) (pot_step N)
      (A y.1.1) N (y.1.2, y.2) (hN _) ⟨fun i _ => e _, ?_⟩).trans (le_of_eq ?_)
    · exact (bad_end s.1 s.2 i.1).trans (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (Nat.le_add_left ..)) _))
    · simp only [a, b, List.length_nil, zero_add, le_refl]
    · simp only [pot, b, indB, List.length_nil, add_zero, Bool.false_eq_true, if_false, zero_add]
  rw [chance_on]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) unit512_ne_top) main).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, unit512_real, mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (by nlinarith : N * (N + 1) ≤ (N + 1) ^ 2)
end Rime.Estimates.Repair.Moves.MacHop
