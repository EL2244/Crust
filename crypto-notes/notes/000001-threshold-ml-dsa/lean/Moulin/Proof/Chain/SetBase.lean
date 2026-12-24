import Common.Hops.Proof.Tools
import Moulin.Proof.Gauss.Core.CallNear
open Common.Hop Shared.Gauss.Core.Anew
noncomputable section
namespace Moulin.Proof.Chain.SetAt
open Classical Function Common Shared.Gauss
open Shared.Gauss.Core.Anew (Low askLow low game_eq fixed_route down down_bind down_ask down_askLow look asks unif_fin)
variable {S I Q α β σ τ : Type} {R : Q → Type}

theorem write_map {ι X Y : Type} [i : DecidableEq X] (y : ι → X) (o : ι → Y) (L : List ι) (T : X → Option Y) :
    Redraw.write T (L.map y) (fun k => o (L[k.val]'(by simpa using k.2))) =
      L.foldl (fun T j => update T (y j) (some (o j))) T := by
  obtain rfl : i = Classical.decEq X := Subsingleton.elim _ _
  induction L generalizing T with
  | nil => rfl
  | cons a L ih => exact ih _
theorem unif_write {n : ℕ} (T : Bytes → Option Out) (y : Fin n → Bytes) :
    (unif (Fin ((List.finRange n).map y).length → Out)).map (Redraw.write T ((List.finRange n).map y)) =
      (unif (Fin n → Out)).map fun o => (List.finRange n).foldl (fun T j => update T (y j) (some (o j))) T := by
  let e : Fin ((List.finRange n).map y).length → Fin n := fun i => (List.finRange n)[i.val]'(by simpa using i.2)
  have he : Injective e := fun i j h => Fin.ext ((List.nodup_finRange n).getElem_inj_iff.1 h)
  refine (congrArg (PMF.map _) (unif_fin he).symm).trans ((PMF.map_comp ..).trans ?_)
  exact congrArg (PMF.map · _) (funext fun o => write_map y o _ T)

theorem fixed_via {G v : Bytes → Out} {r : Bytes → P Out} (h : ∀ y, fixed G (r y) = .pure (v y)) (p : P α) :
    fixed G (p.via r) = fixed v p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih => exact (fixed_bind ..).trans (by rw [h, PMF.pure_bind]; exact ih _)
variable (m : ℕ) (ε : ℝ) (new : Bool) (g : (z : Empty ⊕ Bytes) → Two Nothing (fun _ => Out) z)
theorem down_map (f : α → β) (p : Low S α) (t) :
    Core.Anew.down m ε new g (f <$> p) t = (Core.Anew.down m ε new g p t).map fun r => (f r.1, r.2) := Core.Anew.down_bind m ε new g p _ t
theorem down_pure (a : α) (t) : Core.Anew.down m ε new g (pure a : Low S α) t = .pure (a, t) := rfl
theorem down_sample (p : PMF α) (t) : Core.Anew.down m ε new g (sample p : Low S α) t = p.map (·, t) := rfl
theorem down_via (p : P α) (t) :
    Core.Anew.down m ε new g (p.via (askLow (S := S))) t = (fixed (look (fun y => g (.inr y)) t.2) p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask y k ih => exact (Core.Anew.down_bind ..).trans (by rw [down_askLow, PMF.pure_bind]; exact ih _)
theorem down_set {p : PMF (List Bytes × S)} {t : ℕ × (Bytes → Option Out)}
    (room : t.1 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε) (k : Option (List Bytes × S) → Low S α) :
    Core.Anew.down m ε new g (.ask (.inl (.set p)) k) t = p.bind fun z => (unif (Fin z.1.length → Out)).bind fun y =>
      Core.Anew.down m ε new g (k (some z)) (t.1 + 1, if new then Redraw.write t.2 z.1 y else t.2) := by
  rw [down_ask, Core.Anew.low, if_pos room]
  exact (PMF.bind_bind ..).trans (congrArg _ (funext fun z => (PMF.bind_bind ..).trans
    (congrArg _ (funext fun y => PMF.pure_bind ..))))

theorem on_proj {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)}
    {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)}
    {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool} (proj : τ → σ)
    (a : ∀ g, fixed g f = (fixed g f').map fun y => (y.1, proj y.2))
    (b : ∀ g x t, fixed g (h x (proj t)) = (fixed g (h' x t)).map fun r => (r.1, proj r.2))
    (c : ∀ g x t, fixed g (l x (proj t)) = fixed g (l' x t)) (A) :
    (Game.on ν f h l).chance A = (Game.on ν f' h' l').chance A := by
  refine le_antisymm (on_le ν (fun _ s t => s = proj t) ?_ ?_ ?_ A) (on_le ν (fun _ t s => s = proj t) ?_ ?_ ?_ A)
  · intro g F F' u; rw [a, avg_map]; exact avg_le_avg fun y _ => u _ _ _ rfl
  · rintro g x _ t F F' rfl u; rw [b, avg_map]; exact avg_le_avg fun y _ => u _ _ _ rfl
  · rintro g x _ t rfl; rw [c]
  · intro g F F' u; rw [a, avg_map]; exact avg_le_avg fun y _ => u _ _ _ rfl
  · rintro g x t _ F F' rfl u; rw [b, avg_map]; exact avg_le_avg fun y _ => u _ _ _ rfl
  · rintro g x t _ rfl; rw [c]
variable (f : PMF (I × σ)) (h : (x : Q) → σ → Low S (R x × σ)) (l : α → σ → Low S Bool)
def layer : Layer I R α Unit (Redraw.Call.Reply (X := Bytes) (S := S) Out) Bool :=
  ⟨σ, Empty, Nothing, fun _ => pure (), fun _ => sample f, h, l⟩
variable {m ε new f h l}
theorem chance_proj (T : Tools) {f' : P (I × τ)} {h' : (x : Q) → τ → P (R x × τ)} {l' : α → τ → P Bool}
    (proj : τ → σ × ℕ × (Bytes → Option Out))
    (first : ∀ G, f.map (fun y => (y.1, y.2, 0, fun _ => none)) = (fixed G f').map fun y => (y.1, proj y.2))
    (step : ∀ g x t, (Core.Anew.down m ε new g (h x (proj t).1) (proj t).2).map (fun r => (r.1.1, r.1.2, r.2)) =
      (fixed (fun y => g (.inr y)) (h' x t)).map fun r => (r.1, proj r.2))
    (last : ∀ g a t, (Core.Anew.down m ε new g (l a (proj t).1) (proj t).2).map Prod.fst = fixed (fun y => g (.inr y)) (l' a t))
    (B : I → Prog Q R α) :
    (Redraw.game Out new m ε).chance ((layer f h l).run B) = (Game.on (fun _ : Bytes => unif Out) f' h' l').chance B := by
  rw [game_eq, comp_on, ← on_via (ν := fun _ : Bytes => unif Out)
    (ν' := laws (V₀ := Nothing) (fun _ : Empty => (pure () : PMF Unit)) fun _ : Bytes => unif Out)
    (fun z => id <$> call (Sum.inr z)) fun p => T.tables.1 _ _ _ _ (Two Nothing fun _ => Out) _ _ Sum.inr (fun _ => id) p
      Sum.inr_injective fun _ => PMF.map_id _]
  refine on_proj (Z := Empty ⊕ Bytes) (V := Two Nothing fun _ => Out) _ proj (fun g => ?_) (fun g x t => ?_) (fun g a t => ?_) B
  · exact (first _).trans (congrArg _ (fixed_route ..).symm)
  · exact (fixed_map ..).trans ((step g x t).trans (congrArg _ (fixed_route ..).symm))
  · exact (fixed_bind ..).trans ((last g a t).trans (fixed_route ..).symm)

theorem near (T : Tools) (o : Q → Bool) (left : σ → ℕ) (n : ℕ) (pos : 0 ≤ ε)
    (ora : ∀ x s, o x → ∃ (y : Bytes) (k : Out → R x), h x s = (fun v => (k v, s)) <$> askLow y)
    (start : ∀ y ∈ f.support, left y.2 ≤ n)
    (step : ∀ x s, ¬ o x → ∃ c, Law.Calls asks (h x s) c ∧ c ≤ left s ∧ Leaves (fun y => left y.2 + c ≤ left s) (h x s))
    (last : ∀ a s, Law.Calls asks (l a s) (left s)) (B : I → Prog Q R α) (v : Gains) (bounds : v.Bounds o B) :
    Near ((Redraw.game Out new m ε).chance ((layer f h l).run B)) ((Redraw.game Out (!new) m ε).chance ((layer f h l).run B))
      (v.freshX 1 n m ε) (v.freshE 1 n m ε) := by
  have prof : (layer f h l).Profile o (· matches .ask _) id := fun x s hx => by
    obtain ⟨y, k, e⟩ := ora x s hx
    exact ⟨k <$> askLow y, e, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  have mine (p : Prog Q R α) : ∀ s k, left s ≤ k → (layer f h l).Mine o asks p s k := by
    induction p with
    | ret a => exact fun s k u => Law.calls_mono (last a s) u
    | draw q c ih => exact fun s k u b _ => ih b s k u
    | ask x c ih =>
      intro s k u; by_cases hx : o x = true
      · exact (if_pos hx).mpr fun r => ih r s k u
      · refine (if_neg hx).mpr ?_
        obtain ⟨a, ca, la, lv⟩ := step x s hx
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (la.trans u)
        exact ((spends_of ca lv).add d).imp fun r j ⟨i, b, e⟩ => ih r.1 r.2 j (by omega)
  have pass := (T.passes _ _ _ _ _ _ _ _ (layer f h l) o _ id prof).1
    ⟨f.support_nonempty.some.2⟩ B v n (fun _ y hy => mine _ _ _ (start y hy)) bounds
  have := T.redraws Bytes S Out ((layer f h l).run B) (v.under id n) m ε new pos
    (by convert pass using 2 with x; cases x <;> rfl)
  simpa [Gains.under] using this
end Moulin.Proof.Chain.SetAt
