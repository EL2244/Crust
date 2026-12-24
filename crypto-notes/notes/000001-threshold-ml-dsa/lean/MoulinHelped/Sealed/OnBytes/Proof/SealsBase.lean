import MoulinHelped.Sealed.OnBytes.Proof.Plan
import MoulinHelped.Sealed.Proof.Inner.Fill
import Moulin.Proof.Uniform
import Common.Tools.Mean
/-! # Simulations between programs on tables that are drawn late, and sums of bytes -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Seal
open Classical Function Common Common.Hop MoulinMajority.Linking.Guess
open MoulinHelped.Sessions (both_ask put_same avg_unif_set)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {Q α α' β β' A Z Z' σ τ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
  {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}

/-- Whatever follows, the left program wins at most as often as the right one, if this holds after results that meet P. -/
def Sim (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (p : Prog Z V α) (T : Tab V) (p' : Prog Z' V' α') (T' : Tab V')
    (P : α → Tab V → α' → Tab V' → Prop) : Prop :=
  ∀ (W : α → Prog Z V Bool) (W' : α' → Prog Z' V' Bool), (∀ a T a' T', P a T a' T' → lazy ν (W a) T true ≤ lazy ν' (W' a') T' true) →
    lazy ν (p >>= W) T true ≤ lazy ν' (p' >>= W') T' true
variable {p : Prog Z V α} {p' : Prog Z' V' α'} {T : Tab V} {T' : Tab V'} {P P' : α → Tab V → α' → Tab V' → Prop}
theorem Sim.pure {a a'} (h : P a T a' T') : Sim ν ν' (Pure.pure a) T (Pure.pure a') T' P := fun _ _ u => u _ _ _ _ h
theorem Sim.mono (h : Sim ν ν' p T p' T' P) (u : ∀ a T a' T', P a T a' T' → P' a T a' T') : Sim ν ν' p T p' T' P' :=
  fun W W' w => h W W' fun a T a' T' x => w a T a' T' (u a T a' T' x)
theorem Sim.bind {f : α → Prog Z V β} {f' : α' → Prog Z' V' β'} {S : β → Tab V → β' → Tab V' → Prop} (h : Sim ν ν' p T p' T' P)
    (u : ∀ a T a' T', P a T a' T' → Sim ν ν' (f a) T (f' a') T' S) : Sim ν ν' (p >>= f) T (p' >>= f') T' S := fun W W' w => by
  rw [then_assoc, then_assoc]; exact h _ _ fun a T a' T' x => u a T a' T' x W W' w
theorem Sim.map {f : α → β} {f' : α' → β'} {S : β → Tab V → β' → Tab V' → Prop} (h : Sim ν ν' p T p' T' fun a T a' T' => S (f a) T (f' a') T') :
    Sim ν ν' (f <$> p) T (f' <$> p') T' S := h.bind fun _ _ _ _ x => .pure x
/-- A step of the left program alone, and of the right one alone. -/
theorem Sim.left {f : α → Prog Z V β} {q : Prog Z' V' β'} {S : β → Tab V → β' → Tab V' → Prop} {P : α → Tab V → Unit → Tab V' → Prop}
    (h : Sim ν ν' p T (Pure.pure ()) T' P) (u : ∀ a T T', P a T () T' → Sim ν ν' (f a) T q T' S) : Sim ν ν' (p >>= f) T q T' S :=
  h.bind (f' := fun _ => q) fun a T _ T' x => u a T T' x
theorem Sim.right {f' : α' → Prog Z' V' β'} {q : Prog Z V β} {S : β → Tab V → β' → Tab V' → Prop} {P : Unit → Tab V → α' → Tab V' → Prop}
    (h : Sim ν ν' (Pure.pure ()) T p' T' P) (u : ∀ T a' T', P () T a' T' → Sim ν ν' q T (f' a') T' S) : Sim ν ν' q T (p' >>= f') T' S :=
  h.bind (f := fun _ => q) fun _ T a' T' x => u T a' T' x
theorem Sim.ask {z z'} (c : V z → V' z') (law : (ν z).map c = ν' z') (same : (T z).map c = T' z') {k : V z → Prog Z V α} {k' : V' z' → Prog Z' V' α'}
    (h : ∀ v, Sim ν ν' (k v) (put T z v) (k' (c v)) (put T' z' (c v)) P) : Sim ν ν' (.ask z k) T (.ask z' k') T' P := fun W W' w => by
  have := both_ask (d := 0) (k := fun v => k v >>= W) (k' := fun v => k' v >>= W') c law same fun v => (h v W W' w).trans le_self_add
  rwa [add_zero] at this
theorem Sim.ask' {z z'} (c : V' z' → V z) (law : (ν' z').map c = ν z) (same : (T' z').map c = T z) {k : V z → Prog Z V α} {k' : V' z' → Prog Z' V' α'}
    (h : ∀ v, Sim ν ν' (k (c v)) (put T z (c v)) (k' v) (put T' z' v) P) : Sim ν ν' (.ask z k) T (.ask z' k') T' P := fun W W' w => by
  show lazy ν (.ask z fun v => k v >>= W) T true ≤ lazy ν' (.ask z' fun v => k' v >>= W') T' true
  rcases u : T' z' with _ | v
  · rw [u] at same
    rw [lazy_new _ u, lazy_new _ same.symm, ← law, avg_map]; exact avg_le_avg fun v _ => h v W W' w
  · rw [u] at same
    have := h v W W' w
    rw [put_same u, put_same same.symm] at this
    rwa [lazy_ask_some _ u, lazy_ask_some _ same.symm]
/-- The left program reads a cell, and its twin on the right is filled. -/
theorem Sim.askL {z z'} (c : V z → V' z') (law : (ν z).map c = ν' z') (same : (T z).map c = T' z') {k : V z → Prog Z V α}
    (h : ∀ v, Sim ν ν' (k v) (put T z v) p' (put T' z' (c v)) P) : Sim ν ν' (.ask z k) T p' T' P := fun W W' w => by
  refine (Sim.ask (k' := fun _ => p') c law same h W W' w).trans (le_of_eq ?_)
  show lazy ν' (.ask z' fun _ => p' >>= W') T' true = _
  rcases u : T' z' with _ | v
  · rw [lazy_new _ u, fill_true _ u]
  · rw [lazy_ask_some _ u]
theorem Sim.askR {z z'} (c : V' z' → V z) (law : (ν' z').map c = ν z) (same : (T' z').map c = T z) {k' : V' z' → Prog Z' V' α'}
    (h : ∀ v, Sim ν ν' p (put T z (c v)) (k' v) (put T' z' v) P) : Sim ν ν' p T (.ask z' k') T' P := fun W W' w => by
  refine le_trans (le_of_eq ?_) (Sim.ask' (k := fun _ => p) c law same h W W' w)
  show _ = lazy ν (.ask z fun _ => p >>= W) T true
  rcases u : T z with _ | v
  · rw [lazy_new _ u, fill_true _ u]
  · rw [lazy_ask_some _ u]
theorem Sim.knownL {z v} (e : T z = some v) {k : V z → Prog Z V α} (h : Sim ν ν' (k v) T p' T' P) : Sim ν ν' (.ask z k) T p' T' P :=
  fun W W' w => (congrArg (· true) (lazy_ask_some (fun v => k v >>= W) e)).trans_le (h W W' w)
theorem Sim.knownR {z v} (e : T' z = some v) {k : V' z → Prog Z' V' α'} (h : Sim ν ν' p T (k v) T' P) : Sim ν ν' p T (.ask z k) T' P :=
  fun W W' w => (h W W' w).trans_eq (congrArg (· true) (lazy_ask_some (fun v => k v >>= W') e)).symm
/-- A draw on the left meets a filling of the right table, and the other way round. -/
theorem Sim.drawL (q : PMF β) {k : β → Prog Z V α} (F : β → Tab V') (fill : ∀ u : Prog Z' V' Bool, avg q (fun b => lazy ν' u (F b) true) = lazy ν' u T' true)
    (h : ∀ b ∈ q.support, Sim ν ν' (k b) T p' (F b) P) : Sim ν ν' (.draw q k) T p' T' P := fun W W' w => by
  refine (lazy_drawn q (fun b => k b >>= W) T).trans_le (le_of_le_of_eq (avg_le_avg fun b m => h b m W W' w) (fill _))
theorem Sim.drawR (q : PMF β) {k : β → Prog Z' V' α'} (F : β → Tab V) (fill : ∀ u : Prog Z V Bool, avg q (fun b => lazy ν u (F b) true) = lazy ν u T true)
    (h : ∀ b ∈ q.support, Sim ν ν' p (F b) (k b) T' P) : Sim ν ν' p T (.draw q k) T' P := fun W W' w =>
  (fill _).ge.trans ((avg_le_avg fun b m => h b m W W' w).trans_eq (lazy_drawn q (fun b => k b >>= W') T').symm)
/-- A loop, with an invariant on the places passed and the values so far. -/
theorem Sim.mapM {f : A → Prog Z V α} {f' : A → Prog Z' V' α'} (I : List A → List α → Tab V → List α' → Tab V' → Prop) (l : List A) :
    ∀ pre u T u' T', I pre u T u' T' → (∀ j ∈ l, ∀ pre u T u' T', I pre u T u' T' →
      Sim ν ν' (f j) T (f' j) T' fun a T a' T' => I (pre ++ [j]) (u ++ [a]) T (u' ++ [a']) T') →
    Sim ν ν' (l.mapM f) T (l.mapM f') T' fun a T a' T' => I (pre ++ l) (u ++ a) T (u' ++ a') T' := by
  induction l with
  | nil => exact fun pre u T u' T' i _ => .pure (by simpa using i)
  | cons j l ih =>
    intro pre u T u' T' i h
    rw [List.mapM_cons, List.mapM_cons]
    refine (h j (.head _) _ _ _ _ _ i).bind fun a T a' T' x => (ih _ _ _ _ _ x fun j m => h j (.tail _ m)).bind fun b T b' T' y => .pure ?_
    simpa using y
theorem mapM_pure (l : List A) : (l.mapM fun _ => (Pure.pure () : Prog Z V Unit)) = Pure.pure (l.map fun _ => ()) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.mapM_cons, ih]; rfl
theorem Sim.mapL {f : A → Prog Z V α} (I : List A → List α → Tab V → Tab V' → Prop) (l : List A) (i : I [] [] T T')
    (h : ∀ j ∈ l, ∀ pre u T T', I pre u T T' → Sim ν ν' (f j) T (Pure.pure ()) T' fun a T _ T' => I (pre ++ [j]) (u ++ [a]) T T') :
    Sim ν ν' (l.mapM f) T (Pure.pure ()) T' fun a T _ T' => I l a T T' := fun W W' w => by
  have := Sim.mapM (f' := fun _ => (Pure.pure () : Prog Z' V' Unit)) (fun pre u T _ T' => I pre u T T') l [] [] T [] T' i
    (fun j m pre u T _ T' x => h j m pre u T T' x) W (fun _ => W' ()) fun a T _ T' x => w a T () T' x
  rwa [mapM_pure] at this
theorem Sim.mapR {f : A → Prog Z' V' α'} (I : List A → List α' → Tab V → Tab V' → Prop) (l : List A) (i : I [] [] T T')
    (h : ∀ j ∈ l, ∀ pre u T T', I pre u T T' → Sim ν ν' (Pure.pure ()) T (f j) T' fun _ T a T' => I (pre ++ [j]) (u ++ [a]) T T') :
    Sim ν ν' (Pure.pure ()) T (l.mapM f) T' fun _ T a T' => I l a T T' := fun W W' w => by
  have := Sim.mapM (f := fun _ => (Pure.pure () : Prog Z V Unit)) (fun pre _ T u T' => I pre u T T') l [] [] T [] T' i
    (fun j m pre _ T u T' x => h j m pre u T T' x) (fun _ => W ()) W' fun _ T a T' x => w () T a T' x
  rwa [mapM_pure] at this
/-- A simulation for each call gives one for each caller that makes no call marked bad and at most n calls marked o. -/
theorem Sim.serve {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)} (bad o : Q → Bool)
    (Rel : ℕ → σ → Tab V → τ → Tab V' → Prop)
    (step : ∀ n x s T t T', bad x = false → Rel (n + (o x).toNat) s T t T' →
      Sim ν ν' (h x s) T (h' x t) T' fun r T r' T' => r.1 = r'.1 ∧ Rel n r.2 T r'.2 T') (p : Prog Q R α) :
    ∀ n s T t T', Law.Calls bad p 0 → Law.Calls o p n → Rel n s T t T' →
      Sim ν ν' (p.serve h s) T (p.serve h' t) T' fun r T r' T' => r.1 = r'.1 ∧ ∃ n, Rel n r.2 T r'.2 T' := by
  induction p with
  | ret a => exact fun n s T t T' _ _ r => .pure ⟨rfl, n, r⟩
  | draw q k ih =>
    intro n s T t T' c c' r W W' w
    refine (lazy_drawn q _ T).trans_le (le_of_le_of_eq (avg_le_avg fun b m => ih b n s T t T' (c b m) (c' b m) r W W' w) (lazy_drawn q _ T').symm)
  | ask x k ih =>
    intro n s T t T' c c' r
    have b : bad x = false := by simpa using c.1
    refine Sim.bind (step (n - (o x).toNat) x s T t T' b (by rwa [Nat.sub_add_cancel c'.1])) ?_
    rintro ⟨y, s⟩ T ⟨_, t⟩ T' ⟨rfl, r⟩
    exact ih y _ s T t T' (by simpa [b] using c.2 y) (c'.2 y) r
theorem serve_bind' {Q' : Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α)
    (k : α → Prog Q R β) (s : σ) : (p >>= k).serve h s = p.serve h s >>= fun r => (k r.1).serve h r.2 := Law.serve_bind ..
theorem serve_mapM {Q' : Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {f : A → Prog Q R α} {g : A → Prog Q' R' α} (s : σ)
    (e : ∀ j, (f j).serve h s = (·, s) <$> g j) (l : List A) : (l.mapM f).serve h s = (·, s) <$> l.mapM g := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.mapM_cons, List.mapM_cons, serve_bind', e, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [serve_bind', ih, bind_map_left, _root_.map_bind]; rfl

/-! ## Sums of bytes -/
theorem xor_back (a b : Fin 256) : a ^^^ b ^^^ b = a := by
  have h (a b : Fin 256) : (a ^^^ b).val = a.val ^^^ b.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) a.2 b.2)
  exact Fin.ext (by rw [h, h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
theorem xor_swap (a b : Fin 256) : a ^^^ b = b ^^^ a := Fin.ext (congrArg (· % 256) (Nat.xor_comm ..))
theorem shifted_back (c : Stream) (m : Bytes) : shifted (shifted c m) m = c := funext fun _ => xor_back ..
theorem shifted_law (m : Bytes) : (unif Stream).map (shifted · m) = unif Stream :=
  unif_map_equiv (Involutive.toPerm _ (shifted_back · m))
/-- The first 64 bytes of a stream. -/
def head (s : Stream) : Dig := fun k => s ⟨k, k.2.trans (by norm_num)⟩
theorem head_law : (unif Stream).map head = unif Dig :=
  Moulin.Proof.map_unif_onto ({ toFun := head, map_zero' := rfl, map_add' := fun _ _ => rfl } : Stream →+ Dig)
    fun d => ⟨fun k => if h : k.1 < 64 then d ⟨k, h⟩ else 0, funext fun k => dif_pos k.2⟩
/-- The sum is one-to-one in the tag of one party. -/
theorem total_injective [DecidableEq A] (f : A → Mark) {j : A} : ∀ {l : List A}, l.Nodup → j ∈ l → Injective fun y => total (l.map (update f j y))
  | [], _, m => nomatch m
  | k :: l, nd, m => fun y y' e => by
    have e' (n) : update f j y k n ^^^ total (l.map (update f j y)) n = update f j y' k n ^^^ total (l.map (update f j y')) n := congrFun e n
    by_cases c : k = j
    · subst c
      have g (x : Mark) : l.map (update f k x) = l.map f := List.map_congr_left fun a u =>
        update_of_ne (fun c : a = k => (List.nodup_cons.1 nd).1 (c ▸ u)) ..
      simp only [g, update_self] at e'
      exact funext fun n => by rw [← xor_back (y n) (total (l.map f) n), e', xor_back]
    · simp only [update_of_ne c] at e'
      refine total_injective f (List.nodup_cons.1 nd).2 ((List.mem_cons.1 m).resolve_left (Ne.symm c)) (funext fun n => ?_)
      show total (l.map (update f j y)) n = total (l.map (update f j y')) n
      rw [← xor_back (total (l.map (update f j y)) n) (f k n), xor_swap (total (l.map (update f j y)) n) (f k n), e', xor_swap (f k n), xor_back]
theorem guess {g : Mark → Mark} (h : Injective g) (y : Mark) : avg (unif Mark) (fun u => indB (decide (y = g u))) ≤ .ofReal (1 / 2 ^ 384) := by
  have e : ((Fintype.card Mark : ℕ) : ℝ≥0∞)⁻¹ = .ofReal (1 / 2 ^ 384) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), one_div]
    norm_num
  simp only [avg, unif, PMF.uniformOfFintype_apply, e]
  by_cases c : ∃ u, y = g u
  · obtain ⟨u, rfl⟩ := c
    rw [tsum_eq_single u fun b n => by simp [indB, h.ne n.symm]]; simp [indB]
  · simp [indB, not_exists.1 c]
end MoulinHelped.Sealed.OnBytes.Seal
