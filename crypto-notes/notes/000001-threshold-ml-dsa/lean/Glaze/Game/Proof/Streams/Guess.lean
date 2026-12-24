import Common.Tools.OracleTable
import Common.Tools.Same
/-! # Reads at hidden points beside private draws

One side reads random oracles at points that hold a fresh seed, and the other side draws the values. Each key is read so at most once. -/
noncomputable section
namespace Glaze.Game.Streams
open Common Classical Function Finset
open scoped ENNReal
variable {Q Q' Z K Ω σ α β γ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-! ## Results and calls -/
/-- Each result meets `P`, on all answers and on draws in their supports. -/
def Ends (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw l k => ∀ b ∈ l.support, Ends P (k b)
  | .ask _ k => ∀ r, Ends P (k r)
namespace Ends
variable {P P' : α → Prop} {E : β → Prop} {p : Prog Q R α}
theorem pure {a : α} (h : P a) : Ends P (pure a : Prog Q R α) := h
theorem bind {f : α → Prog Q R β} (h : Ends P p) (hf : ∀ a, P a → Ends E (f a)) : Ends E (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
theorem map {f : α → β} (h : Ends P p) (hf : ∀ a, P a → E (f a)) : Ends E (f <$> p) := h.bind hf
theorem mono (h : Ends P p) (i : ∀ a, P a → P' a) : Ends P' p := by simpa using h.map (f := id) i
theorem all (p : Prog Q R α) (h : ∀ a, P a) : Ends P p := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ih
theorem step (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Ends E (f a)) : Ends E (p >>= f) :=
  (all (P := fun _ => True) p fun _ => trivial).bind fun a _ => hf a
theorem and (h : Ends P p) (h' : Ends P' p) : Ends (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih => exact fun r => ih r (h r) (h' r)
theorem sample {l : PMF α} (h : ∀ a ∈ l.support, P a) : Ends P (sample l : Prog Q R α) := h
/-- A claim on all answers holds under each host, beside an invariant of the host on the calls that are made. -/
theorem serve {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} (h : Ends P p)
    (hH : ∀ x s, I s → Ends (fun r => I r.2) (H x s)) {s : σ} (hs : I s) : Ends (fun r => P r.1 ∧ I r.2) (p.serve H s) := by
  induction p generalizing s with
  | ret a => exact ⟨h, hs⟩
  | draw l k ih => exact fun b hb => ih b (h b hb) hs
  | ask x k ih => exact (hH x s hs).bind fun r hr => ih r.1 (h r.1) hr
theorem same {f f' : α → Prog Q R β} (h : Ends P p) (e : ∀ a, P a → (f a).Same (f' a)) : (p >>= f).Same (p >>= f') := by
  induction p with
  | ret a => exact e a h
  | draw l k ih => exact Prog.Same.sample_right l fun b hb => ih b (h b hb)
  | ask x k ih => exact Prog.Same.call_right x fun r => ih r (h r)
end Ends
/-- The program makes no call. -/
def Calm : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Calm (k b)
  | .ask .. => False
namespace Calm
variable {p : Prog Q R α}
theorem pure (a : α) : Calm (pure a : Prog Q R α) := trivial
theorem sample (l : PMF α) : Calm (sample l : Prog Q R α) := fun _ => trivial
theorem bind {f : α → Prog Q R β} (h : Calm p) (hf : ∀ a, Calm (f a)) : Calm (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact h
theorem map {f : α → β} (h : Calm p) : Calm (f <$> p) := h.bind fun _ => trivial
theorem serve {H : (x : Q) → σ → Prog Q' R' (R x × σ)} (hH : ∀ x s, Calm (H x s)) (p : Prog Q R α) (s : σ) : Calm (p.serve H s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b s
  | ask x k ih => exact (hH x s).bind fun r => ih r.1 r.2
theorem via {H : (x : Q) → Prog Q' R' (R x)} (hH : ∀ x, Calm (H x)) (p : Prog Q R α) : Calm (p.via H) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact (hH x).bind ih
/-- A program with no call may run earlier. -/
theorem comm (h : Calm p) (q : Prog Q R β) (f : β → α → Prog Q R γ) :
    (q >>= fun b => p >>= f b).Same (p >>= fun a => q >>= fun b => f b a) := by
  induction p with
  | ret a => exact .refl _
  | draw l k ih => exact (Prog.Same.sample_comm l q fun c b => k c >>= f b).symm.trans (.right (Common.sample l) fun c => ih c (h c))
  | ask x k ih => exact h.elim
end Calm

/-! ## Equal under random oracles -/
variable (ν : (z : Z) → PMF (V z)) (key : Z → K) (ε : ℝ≥0∞)
/-- The chance of a true result from the table `T`. -/
def val (p : Prog Z V Prop) (T : Tab V) : ℝ≥0∞ := mean (lawWith (ro ν) p T) fun r => ind r.1
theorem val_le_one (p T) : val ν p T ≤ 1 := mean_ind_le_one ..
theorem val_bind (p : Prog Z V α) (k : α → Prog Z V Prop) (T) :
    val ν (p >>= k) T = mean (lawWith (ro ν) p T) fun r => val ν (k r.1) r.2 := mean_lawWith_seq ..
theorem val_sample (l : PMF α) (k : α → Prog Z V Prop) (T) : val ν (sample l >>= k) T = mean l fun a => val ν (k a) T :=
  mean_lawWith_sample_seq ..
theorem val_call (z : Z) (k : V z → Prog Z V Prop) (T) : val ν (call z >>= k) T = mean (ro ν z T) fun r => val ν (k r.1) r.2 :=
  mean_lawWith_call_seq ..
/-- No later code tells the two programs apart. -/
def Eqv (p p' : Prog Z V α) : Prop := ∀ k : α → Prog Z V Prop, val ν (p >>= k) = val ν (p' >>= k)
namespace Eqv
variable {ν} {p p' p'' : Prog Z V α}
theorem refl (p : Prog Z V α) : Eqv ν p p := fun _ => rfl
theorem of_eq (e : p = p') : Eqv ν p p' := e ▸ refl p
theorem symm (e : Eqv ν p p') : Eqv ν p' p := fun k => (e k).symm
theorem trans (e : Eqv ν p p') (e' : Eqv ν p' p'') : Eqv ν p p'' := fun k => (e k).trans (e' k)
theorem of_same (e : p.Same p') : Eqv ν p p' := fun k => funext fun T => by rw [val, val, e.left k]
theorem right (p : Prog Z V α) {f f' : α → Prog Z V β} (e : ∀ a, Eqv ν (f a) (f' a)) : Eqv ν (p >>= f) (p >>= f') := fun k => funext fun T => by
  simp only [bind_assoc, val_bind ν p, e _ k]
theorem left (e : Eqv ν p p') (f : α → Prog Z V β) : Eqv ν (p >>= f) (p' >>= f) := fun k => by simp only [bind_assoc, e _]
/-- Reads and draws that nothing uses drop out. -/
theorem drop (p : Prog Z V α) (q : Prog Z V β) : Eqv ν (p >>= fun _ => q) q := by
  induction p with
  | ret a => exact refl _
  | draw l f ih => exact (right (Common.sample l) ih).trans (of_same (.sample_const l q))
  | ask z f ih =>
    refine (right (call z) ih).trans fun k => funext fun T => ?_
    rw [bind_assoc, val_call]
    rcases h : T z with _ | v
    · rw [ro_none ν h, mean_map]; exact (ro_early ν z _ T h fun _ _ _ => rfl).symm
    · rw [ro_some ν h, mean_pure]
end Eqv

/-! ## Tables that differ at hidden points -/
/-- From tables that differ from `T'` rarely at each point, and only under keys of `S`, the first chance exceeds the second by at most `ε`
for each of `n` later reads and each earlier read under another key. -/
def Near (S : Set K) (n : ℕ) (d d' : Prog Z V Prop) : Prop := ∀ (μ : PMF (Tab V)) (T' : Tab V) (L : Finset Z),
  (∀ z, mean μ (fun T => ind (T z ≠ T' z)) ≤ ε) → (∀ T ∈ μ.support, ∀ z, T z ≠ T' z → key z ∈ S) →
  (∀ z, T' z ≠ none → key z ∉ S → z ∈ L) → mean μ (val ν d) ≤ val ν d' T' + (n + #L : ℕ) * ε
/-- The program reads only at random points under the key `κ`, and gives a draw from `l` if they are new. -/
def Hides (κ : K) (p : Prog Z V α) (l : PMF α) : Prop := ∃ (Ω : Type) (μ : PMF Ω) (P : Ω → Set Z),
  (∀ ω, ∀ z ∈ P ω, key z = κ) ∧ (∀ z, mean μ (fun ω => ind (z ∈ P ω)) ≤ ε) ∧ ∀ T : Tab V, ∃ w : Ω → α → Tab V,
    (∀ ω a, ∀ z ∉ P ω, w ω a z = T z) ∧ ∀ k, val ν (p >>= k) T ≤
      mean μ fun ω => mean l (fun a => val ν (k a) (w ω a)) + ind (∃ z ∈ P ω, T z ≠ none)
namespace Near
variable {ν key ε} {S S' : Set K} {n m : ℕ} {d d' e e' : Prog Z V Prop}
theorem mono (h : Near ν key ε S' n d d') (s : S ⊆ S') (l : n ≤ m) : Near ν key ε S m d d' := fun μ T' L a b c =>
  (h μ T' L a (fun T hT z n => s (b T hT z n)) fun z n q => c z n fun m => q (s m)).trans (by gcongr)
theorem congr (h : Near ν key ε S n d d') (a : val ν e = val ν d) (b : val ν e' = val ν d') : Near ν key ε S n e e' := by
  unfold Near; rwa [a, b]
theorem pure (a : Prop) : Near ν key ε S n (pure a) (pure a) := fun μ T' L _ _ _ =>
  (mean_le _ fun T _ => by simp only [val, mean_lawWith_pure, le_refl]).trans le_self_add
theorem sure (d) : Near ν key ε S n d (Pure.pure True) := fun μ T' L _ _ _ =>
  (mean_le _ fun T _ => by simpa only [val, mean_lawWith_pure, ind_true] using val_le_one ν d T).trans le_self_add
theorem draw (l : PMF α) {k k' : α → Prog Z V Prop} (h : ∀ a ∈ l.support, Near ν key ε S n (k a) (k' a)) :
    Near ν key ε S n (sample l >>= k) (sample l >>= k') := fun μ T' L a b c => by
  simp only [funext (val_sample ν l k), val_sample]
  rw [mean_comm, ← mean_add_const]
  exact mean_mono _ fun x hx => h x hx μ T' L a b c
/-- A read by the adversary. -/
theorem read (z : Z) {k k' : V z → Prog Z V Prop} (h : ∀ v, Near ν key ε S n (k v) (k' v)) :
    Near ν key ε S (n + 1) (call z >>= k) (call z >>= k') := fun μ T' L a b c => by
  have step (T : Tab V) : val ν (call z >>= k) T ≤ mean (ro ν z T') (fun r => val ν (k r.1) (update T z (some r.1))) + ind (T z ≠ T' z) := by
    by_cases q : T z = T' z
    · refine le_trans (le_of_eq ?_) le_self_add
      rw [val_call]
      rcases e : T' z with _ | v
      · rw [ro_none ν e, ro_none ν (q.trans e), mean_map, mean_map]
      · rw [ro_some ν e, ro_some ν (q.trans e), mean_pure, mean_pure, ← q.trans e, update_eq_self]
    · rw [ind_pos q]; exact (val_le_one ..).trans le_add_self
  have next (L' : Finset Z) (cover : ∀ y, (y = z ∨ T' y ≠ none) → key y ∉ S → y ∈ L') :
      mean μ (fun T => mean (ro ν z T') fun r => val ν (k r.1) (update T z (some r.1))) ≤ val ν (call z >>= k') T' + (n + #L' : ℕ) * ε := by
    rw [mean_comm, val_call, ← mean_add_const]
    refine mean_mono _ fun r hr => ?_
    have less (T : Tab V) (y) (q : update T z (some r.1) y ≠ update T' z (some r.1) y) : T y ≠ T' y := by
      by_cases e : y = z
      · subst e; simp at q
      · simpa [update_of_ne e] using q
    rw [(mem_ro ν hr).1, ← mean_map μ (update · z (some r.1)) (val ν (k r.1))]
    refine h r.1 _ _ _ (fun y => ?_) (fun T hT y q => ?_) fun y q => cover y ?_
    · rw [mean_map]; exact (mean_mono _ fun T _ => ind_mono (less T y)).trans (a y)
    · obtain ⟨U, hU, rfl⟩ := (PMF.mem_support_map_iff ..).1 hT
      exact b U hU y (less U y q)
    · by_cases e : y = z
      · exact .inl e
      · exact .inr (by simpa [update_of_ne e] using q)
  refine (mean_mono _ fun T _ => step T).trans ?_
  rw [mean_add]
  by_cases q : key z ∈ S
  · refine (add_le_add (next L fun y o n => o.elim (fun e => (n (e ▸ q)).elim) (c y · n)) (a z)).trans_eq ?_
    push_cast; ring
  · have : mean μ (fun T => ind (T z ≠ T' z)) = 0 := (mean_ind_eq_zero ..).2 fun T hT n => q (b T hT z n)
    rw [this, add_zero]
    refine (next (insert z L) fun y o n => mem_insert.2 (o.imp_right (c y · n))).trans ?_
    have := card_insert_le z L
    exact add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 (by omega)) _)
/-- A read at hidden points under a new key. -/
theorem use {κ : K} {p : Prog Z V α} {l : PMF α} (hides : Hides ν key ε κ p l) (new : κ ∉ S) {k k' : α → Prog Z V Prop}
    (h : ∀ a, Near ν key ε (insert κ S) n (k a) (k' a)) : Near ν key ε S n (p >>= k) (sample l >>= k') := fun μ T' L a b c => by
  obtain ⟨Ω, η, P, keyed, rare, run⟩ := hides
  choose w same le using run
  have agree (T) (hT : T ∈ μ.support) (z) (q : key z = κ) : T z = T' z := by_contra fun n => new (q ▸ b T hT z n)
  have hit (T) (hT : T ∈ μ.support) : mean η (fun ω => ind (∃ z ∈ P ω, T z ≠ none)) ≤ #{z ∈ L | key z = κ} * ε := by
    have (ω : Ω) : (∃ z ∈ P ω, T z ≠ none) → ∃ z ∈ ({z ∈ L | key z = κ} : Finset Z), z ∈ P ω := fun ⟨z, m, n⟩ =>
      have q := keyed ω z m
      ⟨z, mem_filter.2 ⟨c z (agree T hT z q ▸ n) (q ▸ new), q⟩, m⟩
    exact (mean_mono _ fun ω _ => ind_mono (this ω)).trans
      ((mean_ind_exists_le ..).trans ((sum_le_sum fun z _ => rare z).trans_eq (by rw [sum_const, nsmul_eq_mul])))
  have next (x : α) : mean μ (fun T => mean η fun ω => val ν (k x) (w T ω x)) ≤ val ν (k' x) T' + (n + #{z ∈ L | ¬ key z = κ} : ℕ) * ε := by
    have := h x (μ.bind fun T => η.map fun ω => w T ω x) T' {z ∈ L | ¬ key z = κ} (fun z => ?_) (fun T hT z q => ?_) fun z q n =>
      mem_filter.2 ⟨c z q fun m => n (.inr m), fun e => n (.inl e)⟩
    · simpa only [mean_bind, mean_map] using this
    · simp only [mean_bind, mean_map]
      by_cases q : key z = κ
      · exact mean_le _ fun T hT => (mean_mono _ fun ω _ => ind_mono fun n => by_contra fun m =>
          n ((same T ω x z m).trans (agree T hT z q))).trans (rare z)
      · exact (mean_mono _ fun T _ => mean_le _ fun ω _ => by rw [same T ω x z fun m => q (keyed ω z m)]).trans (a z)
    · obtain ⟨U, hU, m⟩ := (PMF.mem_support_bind_iff ..).1 hT
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      by_cases e : key z = κ
      · exact .inl e
      · exact .inr (b U hU z (same U ω x z (fun m => e (keyed ω z m)) ▸ q))
  calc mean μ (val ν (p >>= k))
      ≤ mean μ fun T => mean η (fun ω => mean l fun x => val ν (k x) (w T ω x)) + #{z ∈ L | key z = κ} * ε :=
        mean_mono _ fun T hT => (le T k).trans (by rw [mean_add]; exact add_le_add le_rfl (hit T hT))
    _ = mean l (fun x => mean μ fun T => mean η fun ω => val ν (k x) (w T ω x)) + #{z ∈ L | key z = κ} * ε := by
        rw [mean_add_const, mean_comm l μ]; simp only [mean_comm l η]
    _ ≤ mean l (fun x => val ν (k' x) T' + (n + #{z ∈ L | ¬ key z = κ} : ℕ) * ε) + #{z ∈ L | key z = κ} * ε :=
        add_le_add (mean_mono _ fun x _ => next x) le_rfl
    _ = _ := by
        rw [mean_add_const, val_sample, ← card_filter_add_card_filter_not (s := L) (key · = κ)]; push_cast; ring
theorem calm {p : Prog Z V α} (c : Calm p) {k k' : α → Prog Z V Prop} (h : ∀ a, Near ν key ε S n (k a) (k' a)) :
    Near ν key ε S n (p >>= k) (p >>= k') := by
  induction p with
  | ret a => exact h a
  | draw l f ih => exact draw l fun b _ => ih b (c b)
  | ask x f ih => exact c.elim
theorem start (h : Near ν key ε S n d d') : val ν d (fun _ => none) ≤ val ν d' (fun _ => none) + n * ε := by
  simpa using h (.pure fun _ => none) (fun _ => none) ∅ (by simp) (by simp) (by simp)
end Near

/-! ## Honest code -/
/-- Honest code on both sides, from the used keys `S` to a result with the keys that are used then. -/
def Sim (S : Set K) (p p' : Prog Z V α) (post : α → Set K → Prop) : Prop := ∀ n (k k' : α → Prog Z V Prop),
  (∀ a S', post a S' → Near ν key ε S' n (k a) (k' a)) → Near ν key ε S n (p >>= k) (p' >>= k')
namespace Sim
variable {ν key ε} {S : Set K} {p p' q q' : Prog Z V α} {post post' : α → Set K → Prop} {next : β → Set K → Prop} {P : α → Prop}
theorem mono (h : Sim ν key ε S p p' post) (i : ∀ a S', post a S' → post' a S') : Sim ν key ε S p p' post' :=
  fun n k k' c => h n k k' fun a S' m => c a S' (i a S' m)
theorem pure {a : α} (h : post a S) : Sim ν key ε S (pure a) (pure a) post := fun _ _ _ c => c a S h
theorem bind {f f' : α → Prog Z V β} (h : Sim ν key ε S p p' post) (hf : ∀ a S', post a S' → Sim ν key ε S' (f a) (f' a) next) :
    Sim ν key ε S (p >>= f) (p' >>= f') next := fun n k k' c => by
  rw [bind_assoc, bind_assoc]; exact h n _ _ fun a S' m => hf a S' m n k k' c
theorem map {f : α → β} (h : Sim ν key ε S p p' fun a => next (f a)) : Sim ν key ε S (f <$> p) (f <$> p') next :=
  h.bind fun _ _ => pure
theorem eqv (e : Eqv ν p q) (e' : Eqv ν p' q') (h : Sim ν key ε S q q' post) : Sim ν key ε S p p' post :=
  fun n k k' c => (h n k k' c).congr (e k) (e' k')
/-- What holds of each result on the second side may be used. -/
theorem ends (h : Sim ν key ε S p p' post) (e : Ends P p') : Sim ν key ε S p p' fun a S' => P a ∧ post a S' := fun n k k' c =>
  (h n k (fun a => if P a then k' a else Pure.pure True) fun a S' m => by
    split
    · exact c a S' ⟨‹_›, m⟩
    · exact .sure _).congr rfl (Eqv.of_same (ν := ν) (e.same fun a m => .of_eq (if_pos m).symm) Pure.pure |> fun e => by
      simpa only [bind_pure] using e)
theorem calm (c : Calm p) (e : Ends (post · S) p) : Sim ν key ε S p p post :=
  (ends (post := fun _ S' => S' = S) (fun _ _ _ h => .calm c fun a => h a S rfl) e).mono fun _ _ m => m.2 ▸ m.1
/-- The same code with no call first. -/
theorem step {f f' : α → Prog Z V β} (c : Calm p) (e : Ends P p) (h : ∀ a, P a → Sim ν key ε S (f a) (f' a) next) :
    Sim ν key ε S (p >>= f) (p >>= f') next :=
  (calm (post := fun a S' => P a ∧ S' = S) c (e.mono fun _ m => ⟨m, rfl⟩)).bind fun a _ m => m.2 ▸ h a m.1
/-- A read at hidden points, and then the same code with no call. -/
theorem use {κ : K} {l : PMF α} {f : α → Prog Z V β} (hides : Hides ν key ε κ p l) (new : κ ∉ S) (c : ∀ a, Calm (f a))
    (e : ∀ a, Ends (next · (insert κ S)) (f a)) : Sim ν key ε S (p >>= f) (sample l >>= f) next :=
  bind (post := fun _ S' => S' = insert κ S) (fun _ _ _ h => .use hides new fun a => h a _ rfl) fun a _ m => m ▸ calm (c a) (e a)
end Sim

/-! ## Reads at new points -/
/-- If the points of `P` are new, the program gives a draw from `l` and writes there alone. -/
def Reads (p : Prog Z V α) (l : PMF α) (P : Set Z) : Prop := ∀ T : Tab V, (∀ z ∈ P, T z = none) → ∃ w : α → Tab V,
  (∀ a, ∀ z ∉ P, w a z = T z) ∧ ∀ k, val ν (p >>= k) T = mean l fun a => val ν (k a) (w a)
variable {ν key ε}
theorem Reads.call (z : Z) : Reads ν (call z) (ν z) {z} := fun T h =>
  ⟨fun v => update T z (some v), fun _ _ n => update_of_ne n .., fun k => by rw [val_call, ro_none ν (h z rfl), mean_map]⟩
theorem Reads.each {n : ℕ} {f : Fin n → Prog Z V α} {l : PMF α} {pt : Fin n → Z} (inj : Injective pt) (h : ∀ j, Reads ν (f j) l {pt j}) :
    Reads ν (each n f) (each n fun _ => l) (Set.range pt) := by
  induction n with
  | zero => exact fun T _ => ⟨fun _ => T, fun _ _ _ => rfl, fun k => (mean_pure' _ fun a => val ν (k a) T).symm⟩
  | succ n ih =>
    intro T new
    obtain ⟨w, same, run⟩ := h 0 T fun z e => new z ⟨0, e.symm⟩
    choose w' same' run' using fun a => ih (inj.comp (Fin.succ_injective n)) (fun j => h j.succ) (w a) fun z ⟨j, e⟩ =>
      (same a z fun q => Fin.succ_ne_zero j (inj (e.trans q))).trans (new z ⟨_, e⟩)
    refine ⟨fun v => w' (v 0) (Fin.tail v), fun v z n => (same' _ _ z fun ⟨j, e⟩ => n ⟨_, e⟩).trans (same _ z fun e => n ⟨0, e.symm⟩), fun k => ?_⟩
    simp only [each_succ, bind_assoc, run, run', pure_bind, mean_bind', mean_pure', Fin.cons_zero, Fin.tail_cons]
theorem Hides.seeded {κ : K} {μ : PMF Ω} {p : Ω → Prog Z V α} {l : PMF α} {P : Ω → Set Z} (h : ∀ ω, Reads ν (p ω) l (P ω))
    (keyed : ∀ ω, ∀ z ∈ P ω, key z = κ) (rare : ∀ z, mean μ (fun ω => ind (z ∈ P ω)) ≤ ε) : Hides ν key ε κ (sample μ >>= p) l := by
  refine ⟨Ω, μ, P, keyed, rare, fun T => ?_⟩
  have (ω : Ω) : ∃ w : α → Tab V, (∀ a, ∀ z ∉ P ω, w a z = T z) ∧ ∀ k, val ν (p ω >>= k) T ≤
      mean l (fun a => val ν (k a) (w a)) + ind (∃ z ∈ P ω, T z ≠ none) := by
    by_cases q : ∃ z ∈ P ω, T z ≠ none
    · exact ⟨fun _ => T, fun _ _ _ => rfl, fun k => (val_le_one ..).trans (ind_pos q ▸ le_add_self)⟩
    · obtain ⟨w, a, b⟩ := h ω T fun z m => by_contra fun n => q ⟨z, m, n⟩
      exact ⟨w, a, fun k => (b k).le.trans le_self_add⟩
  choose w a b using this
  exact ⟨w, a, fun k => by rw [bind_assoc, val_sample]; exact mean_mono _ fun ω _ => b ω k⟩

end Glaze.Game.Streams
