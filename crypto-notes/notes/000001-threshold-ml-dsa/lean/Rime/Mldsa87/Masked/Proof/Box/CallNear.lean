import Common.Hops.Proof.On
import Rime.Mldsa87.Masked.Proof.Box.CallBase
import Rime.Proof.Tools.BoxSpec
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Anew
open Classical Function Shared.Games Shared.GamesRime Common
variable {S I Q α β σ : Type} {R : Q → Type}
abbrev Low (S : Type) := Prog (Redraw.Call Bytes S ⊕ Empty) (Two (Redraw.Call.Reply Out) Nothing)
def askLow (y : Bytes) : Low S Out := call (Sum.inl (Redraw.Call.ask y))
def tr : (x : Ask S) → Low S x.Reply
  | .ask y => askLow y
  | .set p pts keep => if ∀ z, Injective (pts z) then
      .ask (.inl (.set (p.map fun z => (listOf (pts z) keep, z)))) fun
        | none => .ret none
        | some z => (fun o => some (z.2, o)) <$> each 8 fun j => if keep j then askLow (pts z.2 j) else pure 0
    else pure none
variable (m : ℕ) (ε : ℝ) (new : Bool)
def low : (x : Redraw.Call Bytes S) → ℕ × Cover → P (Redraw.Call.Reply Out x × ℕ × Cover)
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if s.1 < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε then
      .draw p fun z => .draw (unif (Fin z.1.length → Out)) fun y => .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
theorem game_eq : Redraw.game (X := Bytes) (S := S) Out new m ε = Game.on (fun _ : Bytes => unif Out)
    (pure ((), 0, fun _ => none)) (low m ε new) fun b _ => pure b := by
  unfold Redraw.game Hop.box; congr 1
  · funext x s; cases x <;> rfl
  · funext b s; simp
variable (g : (z : Empty ⊕ Bytes) → Two Nothing (fun _ => Out) z)
theorem fixed_second (q : P α) : fixed g (second q) = fixed (fun y => g (.inr y)) q := by
  induction q with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih => exact ih _
theorem fixed_route (q : P α) : fixed g (q.via fun z => id <$> call (Sum.inr z)) = fixed (fun y => g (.inr y)) q :=
  fixed_second g q
def down (p : Low S α) (t : ℕ × Cover) : PMF (α × ℕ × Cover) := fixed g (p.serve (Hop.under Nothing (low m ε new)) t)
theorem down_bind (p : Low S α) (f : α → Low S β) (t) :
    down m ε new g (p >>= f) t = (down m ε new g p t).bind fun r => down m ε new g (f r.1) r.2 :=
  (congrArg (fixed g) (Law.serve_bind p f t)).trans (fixed_bind ..)
theorem down_ask (x : Redraw.Call Bytes S) (k : Redraw.Call.Reply Out x → Low S α) (t) : down m ε new g (.ask (.inl x) k) t =
    (fixed (fun y => g (.inr y)) (low m ε new x t)).bind fun r => down m ε new g (k r.1) r.2 :=
  (fixed_bind ..).trans (congrArg (PMF.bind · _) (fixed_second ..))
theorem down_askLow (y : Bytes) (t) : down (S := S) m ε new g (askLow y) t = .pure (look (fun y => g (.inr y)) t.2 y, t) := by
  refine (down_ask ..).trans ((congrArg (PMF.bind · _) (?_ : _ = PMF.pure (look (fun y => g (.inr y)) t.2 y, t))).trans (PMF.pure_bind ..))
  exact (fixed_map ..).trans ((congrArg _ (fixed_peek _ t.2 y)).trans (PMF.pure_map ..))
theorem down_each {n : ℕ} {f : Fin n → Low S α} {v : Fin n → α} {t} (h : ∀ i, down m ε new g (f i) t = .pure (v i, t)) :
    down m ε new g (each n f) t = .pure (v, t) := by
  induction n with
  | zero => exact congrArg (fun a => PMF.pure (a, t)) (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each, down_bind, h, PMF.pure_bind, ih (v := fun i => v i.succ) fun i => h i.succ]
    exact congrArg (fun a => PMF.pure (a, t)) (Fin.cons_self_tail v)
theorem down_read (y : Fin 8 → Bytes) (keep : Fin 8 → Prop) (z : S) (t) : down m ε new g ((fun o => some (z, o)) <$>
    each 8 fun j => if keep j then askLow (S := S) (y j) else pure 0) t =
      .pure (some (z, mask keep fun j => look (fun y => g (.inr y)) t.2 (y j)), t) := by
  refine (down_bind ..).trans ?_
  rw [down_each (v := mask keep fun j => look (fun y => g (.inr y)) t.2 (y j)), PMF.pure_bind]; · rfl
  intro j; unfold mask; split_ifs; exacts [down_askLow .., rfl]
theorem down_tr (x : Ask S) (t) : down m ε new g (tr x) t = run m ε (fun y => g (.inr y)) new (call x) t := by
  rcases x with y | ⟨p, pts, keep⟩
  · exact (down_askLow ..).trans (run_ask ..).symm
  by_cases h : Room m ε t.1 p pts keep
  · rw [tr, if_pos h.1, down_ask, low, if_pos h.2]
    refine ((PMF.bind_bind ..).trans (PMF.bind_map ..)).trans ?_
    cases new
    · rw [run_old _ h]
      refine congrArg p.bind (funext fun z => (PMF.bind_bind ..).trans ((congrArg _ (funext fun y => ?_)).trans (PMF.bind_const ..)))
      exact (PMF.pure_bind ..).trans (down_read ..)
    · rw [run_new _ h]
      refine congrArg p.bind (funext fun z => (PMF.bind_bind ..).trans ?_)
      have e := congrArg (PMF.map fun T => ((some (z, mask keep fun j => look (fun y => g (.inr y)) T (pts z j)), t.1 + 1, T) :
        Option (S × (Fin 8 → Out)) × ℕ × Cover)) (unif_write t.2 (h.1 z) keep)
      rw [PMF.map_comp, PMF.map_comp] at e
      refine Eq.trans (congrArg (PMF.bind _) (funext fun y => ?_)) (e.trans (congrArg (PMF.map · _) ?_))
      · exact (PMF.pure_bind ..).trans (down_read ..)
      funext o
      refine congrArg (fun v => (some (z, v), _)) (funext fun j => ?_)
      unfold mask; split_ifs with hj
      · exact congrArg (Option.getD · _) (put_at (h.1 z) hj)
      · rfl
  · rw [run_call, host, if_neg h, tr]; split_ifs with i
    · rw [down_ask, low, if_neg fun u => h ⟨i, u⟩]; exact PMF.pure_bind ..
    · rfl
theorem down_via (p : C S α) (t) : down m ε new g (p.via tr) t = run m ε (fun y => g (.inr y)) new p t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b t)
  | ask x k ih =>
    refine (down_bind ..).trans (Eq.trans ?_ (run_bind m ε _ new (call x) k t).symm)
    rw [down_tr]; exact congrArg _ (funext fun r => ih _ _)
variable (f : PMF (I × σ)) (h : (x : Q) → σ → C S (R x × σ)) (l : α → σ → C S Bool)
def layer : Layer I R α Unit (Redraw.Call.Reply (X := Bytes) (S := S) Out) Bool :=
  ⟨σ, Empty, Nothing, fun _ => pure (), fun _ => sample f, fun x s => (h x s).via tr, fun a s => (l a s).via tr⟩
theorem on_eq {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f f' : Prog Z V (I × σ)}
    {h h' : (x : Q) → σ → Prog Z V (R x × σ)} {l l' : α → σ → Prog Z V Bool} (a : ∀ g, fixed g f = fixed g f')
    (b : ∀ g x s, fixed g (h x s) = fixed g (h' x s)) (c : ∀ g x s, fixed g (l x s) = fixed g (l' x s)) (A) :
    (Game.on ν f h l).chance A = (Game.on ν f' h' l').chance A := by
  refine le_antisymm (on_le ν (fun _ => Eq) ?_ ?_ ?_ A) (on_le ν (fun _ => Eq) ?_ ?_ ?_ A)
  · exact fun g F F' u => a g ▸ avg_le_avg fun y _ => u _ _ _ rfl
  · rintro g x s _ F F' rfl u; exact b g x s ▸ avg_le_avg fun y _ => u _ _ _ rfl
  · rintro g x s _ rfl; rw [c]
  · exact fun g F F' u => a g ▸ avg_le_avg fun y _ => u _ _ _ rfl
  · rintro g x s _ F F' rfl u; exact b g x s ▸ avg_le_avg fun y _ => u _ _ _ rfl
  · rintro g x s _ rfl; rw [c]
instance (z : Empty ⊕ Bytes) : Countable (Two Nothing (fun _ => Out) z) := by cases z <;> infer_instance
theorem chance_layer (T : Tools) (B : I → Prog Q R α) :
    (Redraw.game Out new m ε).chance ((layer f h l).run B) = (world m ε new f h l).chance B := by
  rw [game_eq, comp_on, world, ← on_via (ν := fun _ : Bytes => unif Out)
    (ν' := laws (V₀ := Nothing) (fun _ : Empty => (pure () : PMF Unit)) fun _ : Bytes => unif Out)
    (fun z => id <$> call (Sum.inr z)) fun p => T.tables.1 _ _ _ _ (Two Nothing fun _ => Out) _ _ Sum.inr (fun _ => id) p Sum.inr_injective fun _ => PMF.map_id _]
  refine on_eq (Z := Empty ⊕ Bytes) (V := Two Nothing fun _ => Out) _ (fun g => ?_) (fun g x s => ?_) (fun g a s => ?_) B
  · rfl
  · exact ((fixed_map ..).trans (congrArg _ (down_via ..))).trans ((fixed_route ..).trans (fixed_nest ..)).symm
  · exact ((fixed_bind ..).trans (congrArg₂ _ (down_via ..) (funext fun r => rfl))).trans ((fixed_route ..).trans (fixed_map ..)).symm

abbrev asks : Redraw.Call Bytes S ⊕ Empty → Bool := onBelow (· matches .ask _)
def Cost (p : C S α) (n : ℕ) : Prop := Law.Calls asks (p.via tr) n
theorem cost_mono {p : C S α} {n n'} (h : Cost p n) (l : n ≤ n') : Cost p n' := Law.calls_mono h l
theorem cost_bind {p : C S α} {f : α → C S β} {n n'} (h : Cost p n) (h' : ∀ a, Cost (f a) n') : Cost (p >>= f) (n + n') := by
  unfold Cost; rw [Hop.via_bind]; exact calls_add h h'
theorem cost_map {p : C S α} (f : α → β) {n} (h : Cost p n) : Cost (f <$> p) n := cost_bind (n' := 0) h fun _ => trivial
theorem cost_call (x : Ask S) : Cost (call x) (match x with | .ask _ => 1 | .set .. => 8) := by
  refine calls_add (m := 0) ?_ fun _ => trivial
  rcases x with y | ⟨p, pts, keep⟩
  · exact calls_one _
  · rw [tr]; split_ifs
    · refine ⟨Nat.zero_le _, fun | none => trivial | some z => Law.calls_map.2 (calls_each (n := 1) fun j => ?_)⟩
      split_ifs; exacts [calls_one _, trivial]
    · trivial
theorem cost_each {k n : ℕ} {f : Fin k → C S α} (h : ∀ i, Cost (f i) n) : Cost (each k f) (k * n) := by
  induction k with
  | zero => trivial
  | succ k ih => exact cost_mono (cost_bind (h 0) fun _ => cost_map _ (ih fun i => h i.succ)) (by rw [Nat.succ_mul]; omega)
theorem cost_via {p : P α} {r : Bytes → C S Out} {n : ℕ} (h : Law.Calls (fun _ => true) p n) (hr : ∀ y, Cost (r y) 1) :
    Cost (p.via r) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => exact cost_mono (cost_bind (hr y) fun o => ih o (h.2 o)) (by have : 1 ≤ n := h.1; simp; omega)
theorem leaves_via {P : α → Prop} {p : C S α} (h : Leaves P p) : Leaves P (p.via tr) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r (h r)
theorem near (T : Tools) (o : Q → Bool) (left : σ → ℕ) (n : ℕ) (pos : 0 ≤ ε)
    (ora : ∀ x s, o x → (∃ r, h x s = pure (r, s)) ∨ ∃ (y : Bytes) (k : Out → R x), h x s = (fun v => (k v, s)) <$> call (Ask.ask y))
    (start : ∀ y ∈ f.support, left y.2 ≤ n)
    (step : ∀ x s, ¬ o x → ∃ c, Cost (h x s) c ∧ c ≤ left s ∧ Leaves (fun y => left y.2 + c ≤ left s) (h x s))
    (last : ∀ a s, Cost (l a s) (left s)) (B : I → Prog Q R α) (v : Gains) (bounds : v.Bounds o B) :
    Near ((world m ε new f h l).chance B) ((world m ε (!new) f h l).chance B) (v.freshX 1 n m ε) (v.freshE 1 n m ε) := by
  have prof : (layer f h l).Profile o (· matches .ask _) id := fun x s hx => by
    rcases ora x s hx with ⟨r, e⟩ | ⟨y, k, e⟩
    · exact ⟨pure r, congrArg (Prog.via tr) e, fun _ => trivial⟩
    · exact ⟨k <$> askLow y, congrArg (Prog.via tr) e, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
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
        have both : ∀ (p : Low S (R x × σ)) a, Law.Calls asks p a → Leaves (fun y => left y.2 ≤ d) p →
            Law.Spends asks p (a + d) fun r j => (layer f h l).Mine o asks (c r.1) r.2 j := fun p a u w =>
          ((spends_of u w).add d).imp fun r j ⟨i, b, e⟩ => ih r.1 r.2 j (by omega)
        exact both _ a ca (leaves_via (leaves_bind (f := pure) lv (fun y (w : left y.2 + a ≤ left s) => (by omega : left y.2 ≤ d)) |>
          (bind_pure (h x s) ▸ ·)))
  have pass := (T.passes _ _ _ _ _ _ _ _ (layer f h l) o _ id prof).1
    ⟨f.support_nonempty.some.2⟩ B v n (fun _ y hy => mine _ _ _ (start y hy)) bounds
  have := T.redraws Bytes S Out ((layer f h l).run B) (v.under id n) m ε new pos (by convert pass using 2 with x; cases x <;> rfl)
  rw [chance_layer m ε new f h l T, chance_layer m ε _ f h l T] at this
  simpa [Gains.under] using this
end Rime.Mldsa87.MaskedForm.Core.Anew
