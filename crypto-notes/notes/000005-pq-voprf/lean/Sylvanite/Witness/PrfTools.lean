import Sylvanite.Proof.Math.Oracle.Eager
import Sylvanite.Proof.Math.Privacy.Close
import Sylvanite.Spec.Final.Model
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
/-! Tools for the witnesses of the POPRF and password games. -/
open ENNReal
namespace Sylvanite.Witness
open Sylvanite.Comp Privacy

section
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Nonempty (R q)] (D : ∀ q, PMF (R q))
  {α β : Type}

/-- If, for every fixed oracle, the event `E` on a first phase forces the rest to return `true`,
then the whole returns `true` at least as often as `E` holds. -/
theorem pr_le_out (c : Comp Q R α) (k : α → Comp Q R Bool) (E : α → Prop)
    (h : ∀ H, ∀ a ∈ (c.eval H).support, E a → ∀ b ∈ ((k a).eval H).support, b = true)
    (L : Log Q R) : Pr (out D c L) E ≤ out D (c >>= k) L true := by
  classical
  rw [← pr_true_eq, out_bind, pr_bind_ex, out, Pr_map, pr_eq_ex]
  refine ex_mono _ fun o ho => ?_
  split_ifs with e
  swap; · exact zero_le
  rw [out, Pr_map, pr_eq_ex]
  refine (ex_const ((k o.1).run (ro D) o.2) 1).symm.trans_le (ex_mono _ fun o' ho' => ?_)
  let H : ∀ q, R q := fun q => (o'.2.get q).getD (Classical.arbitrary _)
  have hH : ∀ q r, o'.2.get q = some r → H q = r := fun q r e => by simp [H, e]
  rw [if_pos (h H _ (mem_eval_of_run D c L o ho H fun q r e =>
    hH q r (run_ro_le D _ _ o' ho' q r e)) e _ (mem_eval_of_run D _ _ o' ho' H hH))]
end

theorem pr_mul_le_ex {α : Type} (D : PMF α) {E : α → Prop} {f : α → ℝ≥0∞} {p : ℝ≥0∞}
    (h : ∀ a, E a → p ≤ f a) : Pr D E * p ≤ Ex D f := by
  classical
  rw [pr_eq_ex, ← ex_mul_const]
  exact ex_mono _ fun a _ => by split_ifs with e; exacts [by simpa using h a e, by simp]

/-- The first component of the first pair whose second component is `y`. -/
def pick {α β : Type} [DecidableEq β] (d : α) (l : List (α × β)) (y : β) : α :=
  ((l.find? (·.2 = y)).map Prod.fst).getD d

theorem pick_eq {α β : Type} [DecidableEq β] (d : α) {l : List (α × β)} (hl : (l.map Prod.snd).Nodup)
    {x y} (h : (x, y) ∈ l) : pick d l y = x := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.1 h with rfl | h
    · simp [pick]
    · have : a.2 ≠ y := fun e => hl.1 (e ▸ List.mem_map_of_mem (f := Prod.snd) h)
      simpa [pick, this] using ih hl.2 h

section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β σ : Type}

/-- Every value that `c` can return, whatever its oracle answers, satisfies `P`. -/
def Always (P : α → Prop) : Comp Q R α → Prop
  | .pure a => P a
  | .query _ k => ∀ r, Always P (k r)
  | .sample p k => ∀ b ∈ p.support, Always P (k b)

namespace Always
variable {P P' : α → Prop} {P₂ : β → Prop}

theorem of_forall (h : ∀ a, P a) (c : Comp Q R α) : Always P c := by
  induction c with
  | pure a => exact h a
  | query q k ih => exact ih
  | sample p k ih => exact fun b _ => ih b

theorem bind {c : Comp Q R α} {f : α → Comp Q R β} (h : Always P c)
    (hf : ∀ a, P a → Always P₂ (f a)) : Always P₂ (c >>= f) := by
  induction c with
  | pure a => exact hf a h
  | query q k ih => exact fun r => ih r (h r)
  | sample p k ih => exact fun b hb => ih b (h b hb)

theorem map {c : Comp Q R α} {f : α → β} (h : Always P c) (hf : ∀ a, P a → P₂ (f a)) :
    Always P₂ (f <$> c) := h.bind hf

theorem coin {p : PMF α} (h : ∀ a ∈ p.support, P a) : Always P (coin p : Comp Q R α) := h

theorem subst {c : Comp Q R α} (h : Always P c) (g : ∀ q, Comp Q' R' (R q)) :
    Always P (c.subst g) := by
  induction c with
  | pure a => exact h
  | query q k ih => exact (of_forall (P := fun _ => True) (fun _ => trivial) _).bind fun r _ => ih r (h r)
  | sample p k ih => exact fun b hb => ih b (h b hb)

/-- An invariant that the handlers of all weightless queries keep. -/
theorem sim {I : σ → Prop} {w : Q → ℕ} {h : ∀ q, σ → Comp Q' R' (R q × σ)}
    (hI : ∀ q s, w q = 0 → I s → Always (fun o => I o.2) (h q s)) {c : Comp Q R α}
    (hc : c.Cost w 0) {s : σ} (hs : I s) : Always (fun o => I o.2) (c.sim h s) := by
  induction c generalizing s with
  | pure a => exact hs
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hc.of_query
    exact (hI q s (by omega) hs).bind fun o ho => ih _ ((h2 _).mono (by omega)) ho
  | sample p k ih => exact fun b _ => ih b (hc.of_sample b) hs

theorem run {c : Comp Q R α} (hc : Always P c) (h : ∀ q, σ → PMF (R q × σ)) (s : σ) :
    ∀ o ∈ (c.run h s).support, P o.1 := by
  induction c generalizing s with
  | pure a => intro o ho; simp at ho; subst ho; exact hc
  | query q k ih =>
    intro o ho
    simp only [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, -, ho⟩ := ho
    exact ih _ (hc _) _ o ho
  | sample p k ih =>
    intro o ho
    simp only [run_sample, PMF.mem_support_bind_iff] at ho
    obtain ⟨b, hb, ho⟩ := ho
    exact ih _ (hc b hb) _ o ho

/-- An upper bound that holds after every value that the first phase can return. -/
theorem pr_le {c : Comp Q R α} (hc : Always P c) (h : ∀ q, σ → PMF (R q × σ))
    {k : α → Comp Q R β} {E : β × σ → Prop} {μ : ℝ≥0∞}
    (hk : ∀ a s, P a → Pr ((k a).run h s) E ≤ μ) (s : σ) : Pr ((c >>= k).run h s) E ≤ μ := by
  rw [run_bind, pr_bind_ex]
  exact ex_le_of_le _ fun o ho => hk _ _ (hc.run h s o ho)

end Always
end

section rom
open Final
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {α : Type}

/-- A game in the random-oracle model as a program over the oracle alone. -/
def down (c : (rom Q R).Prog α) : Comp Q R α :=
  c.subst fun
    | .inl e => Empty.elim e
    | .inr q => ask q

theorem rom_run (c : (rom Q R).Prog α) : (rom Q R).run c = out (unif R) (down c) [] := by
  rw [Model.run, out, down, run_subst]
  simp only [rom, PMF.pure_bind]
  congr 2; funext q L
  rcases q with e | q
  · exact e.elim
  · exact (run_ask (ro (unif R)) q L).symm

@[simp] theorem down_hon (c : Comp Q R α) : down (Model.hon c) = c := by
  rw [down, Model.hon, subst_subst]; exact subst_ask_id c

@[simp] theorem down_bind {β} (c : (rom Q R).Prog α) (f : α → (rom Q R).Prog β) :
    down (c >>= f) = down c >>= fun a => down (f a) := subst_bind _ _ _
@[simp] theorem down_map {β} (f : α → β) (c : (rom Q R).Prog α) : down (f <$> c) = f <$> down c :=
  subst_map _ _ _
@[simp] theorem down_pure (a : α) : down (Q := Q) (R := R) (.pure a) = .pure a := rfl
@[simp] theorem down_coin (p : PMF α) : down (Q := Q) (R := R) (coin p) = coin p := rfl

end rom

section serve
open Final Final.Model
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G σ α β : Type} {RG : G → Type}
  (h : ∀ q, σ → Comp Q R (RG q × σ))

@[simp] theorem serve_bind (c : M.Adv G RG α) (f : α → M.Adv G RG β) (s : σ) :
    serve h (c >>= f) s = serve h c s >>= fun o => serve h (f o.1) o.2 := sim_bind _ _ _ _
@[simp] theorem serve_map (f : α → β) (c : M.Adv G RG α) (s : σ) :
    serve h (f <$> c) s = (fun o => (f o.1, o.2)) <$> serve h c s := sim_map _ _ _ _
@[simp] theorem serve_pure (a : α) (s : σ) : serve (M := M) h (.pure a) s = .pure (a, s) := rfl
@[simp] theorem serve_coin (p : PMF α) (s : σ) :
    serve (M := M) h (coin p) s = (·, s) <$> coin p := rfl
@[simp] theorem serve_call (q : G) (s : σ) : serve (M := M) h (call q) s = hon (h q s) :=
  sim_ask _ _ _
@[simp] theorem serve_alone (c : M.Prog α) (s : σ) : serve h (alone c) s = (·, s) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg _ (funext ih)
  | sample p k ih => exact congrArg _ (funext ih)

theorem calls_alone (c : M.Prog α) (w : G → ℕ) : Calls (alone (RG := RG) c) w 0 :=
  Cost.subst (w := fun _ => 0) (fun q => Cost.ask (w := Sum.elim (fun _ => 0) w) (.inl q))
    (Cost.zero c)

variable {G' : Type} {RG' : G' → Type} (k : ∀ q, σ → M.Adv G' RG' (RG q × σ))

@[simp] theorem wrap_bind (c : M.Adv G RG α) (f : α → M.Adv G RG β) (s : σ) :
    wrap k (c >>= f) s = wrap k c s >>= fun o => wrap k (f o.1) o.2 := sim_bind _ _ _ _
@[simp] theorem wrap_map (f : α → β) (c : M.Adv G RG α) (s : σ) :
    wrap k (f <$> c) s = (fun o => (f o.1, o.2)) <$> wrap k c s := sim_map _ _ _ _
@[simp] theorem wrap_pure (a : α) (s : σ) : wrap k (.pure a) s = .pure (a, s) := rfl
@[simp] theorem wrap_call (q : G) (s : σ) : wrap k (call q) s = k q s := sim_ask _ _ _
@[simp] theorem wrap_alone (c : M.Prog α) (s : σ) : wrap k (alone c) s = (·, s) <$> alone c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg _ (funext ih)
  | sample p k ih => exact congrArg _ (funext ih)

end serve
end Sylvanite.Witness
