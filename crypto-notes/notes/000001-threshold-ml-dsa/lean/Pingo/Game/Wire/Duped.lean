import Pingo.Game.Wire.DupedRare
import Pingo.Game.Wire.DupedLogs
import Pingo.Game.Wire.DupedSystem
import Pingo.Folding.Proof.Field
import Common.Tools.Same
import Common.Tools.Calls

/-! # Pingo: a false proof passes rarely -/
noncomputable section
namespace Pingo.Game
namespace Fooling
open Classical Finset Function
open Common Coin Relation
open scoped ENNReal
variable {Γ : Family} {α β : Type}

/-- A program on the labels apart from fold and view. -/
abbrev Reader (Γ : Family) := Common.Prog (Other Γ) Other.Ans
theorem reads_bind {L : Calls Γ} {p : Reader Γ α} {f : α → Reader Γ β} {a b} (h : Folding.Reads L p a)
    (h' : Folding.Reads L (f a) b) : Folding.Reads (S := Γ.shape) L (p >>= f) b := by
  induction p with
  | ret x => cases h; exact h'
  | draw l k ih => exact h.elim
  | ask z k ih => obtain ⟨r, m, h⟩ := h; exact ⟨r, m, ih r h⟩
theorem reads_each {L : Calls Γ} : ∀ {n : ℕ} {f : Fin n → Reader Γ α} {g : Fin n → α}, (∀ i, Folding.Reads L (f i) (g i)) →
    Folding.Reads (S := Γ.shape) L (each n f) g
  | 0, _, _, _ => Subsingleton.elim _ _
  | _ + 1, _, g, h => reads_bind (h 0) (reads_bind (reads_each (g := Fin.tail g) fun i => h i.succ) (Fin.cons_self_tail g))

variable (C : Finset (Party Γ)) (T : Tapes Γ)
/-- The system of the first input `y` by place `p`: the string under twist and the challenge are read from the oracles. -/
def Ground.system (x : Ground Γ) (p : Place Γ) (y : First Γ) : Reader Γ (Folding.System F 37 9) := do
  let w ← call (R := Other.Ans) (.twist x.tr x.b y.name.k y.name.i)
  let o ← call (R := Other.Ans) (.fips (List.ofFn y.name.pick))
  pure (Fooling.system T x.Y y.name (publicOf (sampleInBall o) w y.sent) p ⟨((x.m p).kappa (turnOf p x.b)).getD 0, y.leaf, y.later⟩)
/-- The system of a first input, from the log before it. -/
def sys (B : Calls Γ) (y : First Γ) : Reader Γ (Folding.System F 37 9) :=
  ((ground B y.name.ct).bind fun x => if h : ∃ p, x.Y.S p = y.name.i then some (x.system T h.choose y) else none).getD
    (pure (equations Γ ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ 0))
/-- The proof in slot `a` of a view, by place `p`. -/
def Ground.proof (x : Ground Γ) (v : View Γ) (a : Slot Γ) (p : Place Γ) : Folding.Proof Γ.shape F :=
  ⟨⟨⟨x.pid, x.b, x.Y.S p, v.ct, v.k, v.pick⟩, v.o a, (v.π a).leaf, (v.π a).later⟩, (v.π a).pairs, (v.π a).last⟩
/-- The cheaters' proofs in a view with their systems, from the log before it. -/
def see (j : Place Γ) (A : Calls Γ) (v : View Γ) : Reader Γ (Slot Γ → Option (Folding.Proof Γ.shape F × Folding.System F 37 9)) :=
  (ground A v.ct).elim (pure fun _ => none) fun x => each _ fun a => let p := Γ.seat j x.b a
    if x.Y.S p ∈ C then do pure (some (x.proof v a p, ← x.system T p (x.proof v a p).y)) else pure none

variable {C T}
theorem reads_ground {L : Rec Γ} {Y : Layout Γ} {v : View Γ} {a : Slot Γ} {y : Item Γ} (h : L.Reads Y v a y) : ∃ x : Ground Γ, x.Y = Y ∧ Stands L.calls v.ct x ∧
    y.p = Γ.seat y.p x.b a ∧ Folding.Chain L.calls (x.proof v a y.p) y.coins ∧
    Folding.Reads L.calls (x.system T y.p (x.proof v a y.p).y) (itemSystem T Y y) ∧
    y.delta T Y = Folding.delta (itemSystem T Y y) (x.proof v a y.p) y.coins := by
  obtain ⟨pid, tr, m, b, mu, cm, g, w, o, ⟨list, lst, g', d, c, a₄, a₃, a₂⟩, a₁, hp, hn, hπ, hκ, hw, ho, hP, hc⟩ := h
  have e : Ground.proof ⟨Y, pid, tr, m, b⟩ v a y.p = ⟨⟨y.name, v.o a, y.π.leaf, y.π.later⟩, y.π.pairs, y.π.last⟩ := by
    rw [hn, hπ]; rfl
  refine ⟨⟨Y, pid, tr, m, b⟩, rfl, ⟨mu, cm, g, list, lst, g', d, c, has_calls a₁, has_calls a₂, has_calls a₃, has_calls a₄⟩, hp, e ▸ hc,
    ⟨w, has_calls hw, o, fips_calls ho, ?_⟩, e ▸ delta_eq T Y y _⟩
  rw [itemSystem, hP, hκ, hn, hπ]; rfl

theorem fooled {L : Rec Γ} (j : Place Γ) (h : Tidy L.calls) (hD : L.Duped C T) : Folding.FooledRead (sys T) (see C T j) L.calls := by
  obtain ⟨Y, vw, v, γ, item, hv, hr, hc, a₀, bad, hf⟩ := hD
  obtain ⟨x, rfl, st, -⟩ := reads_ground (T := T) (hr a₀)
  have all : ∀ a, (item a).p = Γ.seat j x.b a ∧ Folding.Chain L.calls (x.proof v a (item a).p) (item a).coins ∧
      Folding.Reads L.calls (x.system T (item a).p (x.proof v a (item a).p).y) (itemSystem T x.Y (item a)) ∧
      (item a).delta T x.Y = Folding.delta (itemSystem T x.Y (item a)) (x.proof v a (item a).p) (item a).coins := fun a => by
    obtain ⟨x', -, st', r⟩ := reads_ground (T := T) (hr a)
    cases h.stands_unique st st'
    exact r
  obtain ⟨A, hA⟩ := Folding.exists_enters h.single (has_calls hv)
  refine ⟨A, v, vw, γ, fun a => if x.Y.S (item a).p ∈ C then (item a).delta T x.Y else 0,
    fun a => if x.Y.S (item a).p ∈ C then some (x.proof v a (item a).p, itemSystem T x.Y (item a)) else none, hA, ?_, ?_,
    a₀, _, _, if_pos bad, fun e => hf (system_holds e), .inr ⟨fun a e => ?_, ?_⟩⟩
  · rw [see, h.ground_eq hA.1 List.mem_cons_self st]
    refine reads_each fun a => ?_
    simp only [← (all a).1]
    split_ifs
    · exact reads_bind (all a).2.2.1 rfl
    · rfl
  · intro a π E e
    dsimp only at e
    split_ifs at e with m
    cases e
    obtain ⟨B, hB⟩ := Folding.exists_enters h.single (all a).2.1.1
    refine ⟨_, B, (all a).2.1, (if_pos m).trans (all a).2.2.2, hB, ?_⟩
    have ex : ∃ p, x.Y.S p = (x.proof v a (item a).p).y.name.i := ⟨_, rfl⟩
    have e₁ : ground B (x.proof v a (item a).p).y.name.ct = some x :=
      h.ground_eq hB.1 (List.mem_cons_of_mem _ List.mem_cons_self) st
    rw [sys, e₁, Option.bind_some, dif_pos ex, Option.getD_some, show ex.choose = (item a).p from x.Y.S.injective ex.choose_spec]
    exact (all a).2.2.1
  · by_cases m : x.Y.S (item a).p ∈ C
    · simp [m] at e
    · exact if_neg m
  · simpa [Folding.total, Scene.Clears, sum_filter] using hc

theorem pruned {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Common.Prog Q R α} {n : ℕ} (h : Law.Calls o p n) :
    ∃ p' : Common.Prog Q R α, Alike p p' ∧ p'.Calls o n := by
  induction p generalizing n with
  | ret a => exact ⟨_, .refl _, trivial⟩
  | draw l k ih =>
    choose k' a c using fun b : l.support => ih b.1 (h b.1 b.2)
    refine ⟨.draw l fun b => k' (if e : b ∈ l.support then ⟨b, e⟩ else ⟨_, l.support_nonempty.some_mem⟩),
      Alike.draw l fun b e => ?_, fun b => c _⟩
    rw [dif_pos e]; exact a ⟨b, e⟩
  | ask x k ih =>
    choose k' a c using fun r => ih r (h.2 r)
    exact ⟨.ask x k', .ask x a, h.1, c⟩

end Fooling
open Common Fooling
open scoped ENNReal

theorem dupedRare : DupedRare := by
  intro Γ C T α p Q _ hp
  obtain ⟨p', al, hp'⟩ := pruned hp
  rw [(Prog.Same.of_alike ((al.serve_left logged []).fmap _)).env_law, ← mean_ind_true, Env.law_map, mean_map]
  rcases isEmpty_or_nonempty (Place Γ) with e | ⟨⟨j⟩⟩
  · refine (mean_le _ (c := 0) fun r _ => (ind_neg ?_).le).trans zero_le
    rintro ⟨⟨_, _, _, _, item, -, -, -, a, -⟩, -⟩
    exact e.elim (item a).p
  have calls : (p'.serve logged []).Calls Folding.Call.counts Q := by
    refine (Prog.Calls.serve (k := 1) (fun x L => ?_) hp' _).mono (one_mul Q).le
    cases x
    · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
    · exact fun _ => trivial
    · trivial
  have eq (E : Calls Γ → Prop) : Folding.chance (unif Dig) (unif F) Other.law (p'.serve logged []) E =
      mean ((rom Γ).law (p'.serve logged [])) fun r => ind (E r.2.calls) := by
    rw [Folding.chance, show Folding.logs (p'.serve logged []) [] = _ from logs_logged p' [], Env.law_map, mean_map]; rfl
  have main := Folding.fiatShamirRead Folding.two_ne (unif Dig) (unif F) Other.law (prime : ℝ≥0∞)⁻¹
    (fun a => (unif_apply a).le.trans (by rw [ZMod.card])) (sys T) (see C T j) _ Q calls
  have none := (Folding.logsClaim (S := Γ.shape) (F := F)).2.2 (unif Dig) (unif F) Other.law (p'.serve logged [])
  rw [eq] at main none
  refine (mean_ind_mono _ fun r hr x => ?_).trans (main.trans_eq (by rw [div_eq_mul_inv]; ring))
  have t := tidy (not_not.1 ((mean_ind_eq_zero _ _).1 none r hr)) x.2
  exact ⟨fooled j t x.1, t.noClash⟩
end Pingo.Game
