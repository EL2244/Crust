import Ogive.Proof.Pairs.DeadLive
/-! # Dead places send uniform strings -/
noncomputable section
namespace Ogive.Pairs.Sym.Flat
open Classical Function Common Common.Hop
open Ogive.Front (Shadow)
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {α β : Type} {K : Host slots Γ}
def _root_.Ogive.Pairs.Sym.Op.Calm : Op slots Γ → Prop | .once _ | .unlock _ => False | _ => True
/-- A value that is read once is a draw, and other calls but unlock have one answer and write nothing. -/
structure Host.Plain (K : Host slots Γ) : Prop where
  sure : ∀ x T, x.Calm → ∃ y, K x T = .pure (y, T)
  once : ∀ h T, K (.once h) T = h.law.map (·, T)
variable (K) in
/-- Code with one result, whose calls no later rule asks for. -/
def Idle (p : Code slots Γ α) : Prop := ∀ t ℓ T, ∃ a t₁ ℓ₁, Near t t₁ ∧ (∀ ℓ', Covers ℓ ℓ' → Covers ℓ₁ ℓ') ∧ (¬ Sound ℓ → ¬ Sound ℓ₁) ∧
  ∀ F, ex K p t ℓ T F = F a t₁ ℓ₁ T
theorem Idle.pure (a : α) : Idle K (pure a : Code slots Γ α) := fun t ℓ _ => ⟨a, t, ℓ, .refl t, fun _ => id, id, fun _ => ex_pure ..⟩
theorem Idle.bind {p : Code slots Γ α} {f : α → Code slots Γ β} (h : Idle K p) (h' : ∀ a, Idle K (f a)) : Idle K (p >>= f) := fun t ℓ T => by
  obtain ⟨a, t₁, ℓ₁, n, c, z, e⟩ := h t ℓ T
  obtain ⟨b, t₂, ℓ₂, n', c', z', e'⟩ := h' a t₁ ℓ₁ T
  exact ⟨b, t₂, ℓ₂, n.trans n', fun _ x => c' _ (c _ x), z' ∘ z, fun F => by rw [ex_bind, e, e']⟩
variable (k : K.Plain)
include k
theorem Idle.op {x : Op slots Γ} (h : ¬ Needed x) (h₁ : x.Calm) : Idle K (op x) := fun t ℓ T => by
  obtain ⟨y, e⟩ := k.sure x T h₁
  exact ⟨y, t, x :: ℓ, .refl t, fun _ c => c.left h, fun u s => u s.2, fun F => by rw [ex_op, e, mean_pure]⟩
theorem Idle.look {z : Side (.pairs slots) Γ} (h : ∀ pid a N i sd, z ≠ .inl (.commit pid a N i sd)) : Idle K (look (.inr z)) :=
  (Idle.op k (x := .pub (.inr z)) id trivial).bind fun v => Idle.bind (fun _ ℓ _ => ⟨(), _, ℓ, ⟨_, rfl, fun _ _ _ _ _ => update_of_ne (h _ _ _ _ _).symm ..⟩, fun _ => id, id,
    fun _ => ex_modify ..⟩) fun _ => .pure v
variable (A : Mat) (rest : Pair) (pid : Hash) (S : Seats slots Γ) (p : Fin 4) (x : Key) (w : ℕ)
omit k in
theorem run_ask' (z : Ora slots Γ) : run (Common.call z : Pairs.Code slots Γ z.Ans) = look z := funext fun _ => bind_ret _
theorem Idle.via (u : Under) : Idle K (via pid S p x u) := by
  unfold Sym.via; split_ifs
  · rw [run_bind, taken, run_map, map_eq_pure_bind, F, run_ask']
    refine Idle.bind (Idle.bind (Idle.look k fun _ _ _ _ _ e => nomatch e) fun _ => .pure _) fun y => ?_
    cases u <;> (rw [Under.read, H, run_ask']; exact Idle.look k fun _ _ _ _ _ e => nomatch e)
  · refine Idle.bind (Idle.op k (x := .look _) id trivial) fun y => ?_
    dsimp only; split_ifs
    exacts [Idle.bind (Idle.op k (x := .mark (.took ..)) id trivial) fun _ => .op k (x := .get _) id trivial, .op k (x := .get _) id trivial]
theorem ex_once (h : Hd slots Γ) (t ℓ T) (F : Gain slots Γ h.V) : ex K (op (.once h)) t ℓ T F = mean h.law fun y => F y t (.once h :: ℓ) T := by
  rw [ex_op, k.once, mean_map]
omit k

/-! ## Dead places -/
def _root_.Ogive.Pairs.Sym.Run.gap (r : Run) (y : Place) (m : ℕ) (flag : Bool) (pad : ZMod 2 × Key) (key : Key) (slot : Slot) : Run :=
  let sent : Bool := w = 0 ∨ r.used < w; let full : Bool := 0 < w ∧ sent ∧ flag; let c := r.node.getD .first
  { r with
    used := if full then r.used + 1 else r.used, out := put r.out m r.used sent full flag pad key slot
    node := some (.next c flag y.1), sym := update r.sym y.1 (some (.inr c)), gone := update r.gone y.1 (some ⟨0, flag, sent, y.2.1, y.2.2⟩) }
theorem _root_.Ogive.Pairs.Sym.Run.gap_empty {r : Run} {y m} {flag : Bool} {pad key} (h : decide (0 < w ∧ decide (w = 0 ∨ r.used < w) ∧ flag) = false) (a b : Slot) :
    r.gap w y m flag pad key a = r.gap w y m flag pad key b := by
  dsimp only [Run.gap]; rw [h, put_empty]
theorem dead_cons (y : Place) (l : List Place) (m : ℕ) (r : Run) (o : Bodies) : dead pid S p x w (y :: l) m { r with out := o } =
    check r.node.isSome >>= fun _ => (op (.make (.ch pid S r.c.d (r.node.getD .first))) >>= fun _ => op (.mark (.step r.c.d (r.node.getD .first) y.1)) >>= fun _ =>
      op (.look (.flag y.2.1.pid S y.2.1.j y.2.2.c)) >>= fun flag => op (.look (.resp y.2.1.pid S y.2.1.j y.2.2.c)) >>= fun z => pure (flag, z)) >>= fun q =>
    op (.once (.bod pid S r.c.d (r.node.getD .first) p x)) >>= fun pad => via pid S p x (.key r.c.d y.1 q.1) >>= fun key =>
    (if decide (0 < w ∧ decide (w = 0 ∨ r.used < w) ∧ q.1) then op (.once (.slo pid S r.c.d (.inr (r.node.getD .first)) y.1 p x)) else pure (0 : Slot)) >>= fun cover =>
    dead pid S p x w l (m + 1) (Run.gap w { r with out := o } y m q.1 pad key (pack20 (partOf p q.2) + cover)) := by
  rw [dead]; simp only [LawfulMonad.bind_assoc, pure_bind]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  dsimp only [Run.gap]; split_ifs <;> simp only [pure_bind]
/-- What dead places leave of a run. -/
structure Past (r : Run) (l : List Place) (r₁ : Run) : Prop where
  c : r₁.c = r.c
  node : r₁.node.map Node.origin = r.node.map Node.origin
  other : ∀ n, (∀ y ∈ l, y.1 ≠ n) → r₁.sym n = r.sym n ∧ r₁.gone n = r.gone n
  named : ∀ y ∈ l, ∃ e, r₁.sym y.1 = some (.inr e)
theorem Past.cons {r r₁ : Run} {y l m flag pad key slot} (s : r.node.isSome) (h : Past (r.gap w y m flag pad key slot) l r₁) : Past r (y :: l) r₁ := by
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 s
  refine ⟨h.c, h.node.trans (by simp only [Run.gap, e, Option.getD_some, Option.map_some, Node.origin]), fun n a => ?_, fun z m => ?_⟩
  · have := h.other n fun z m => a z (List.mem_cons_of_mem _ m)
    simpa only [Run.gap, update_of_ne (a y List.mem_cons_self).symm] using this
  · by_cases c : ∃ z' ∈ l, z'.1 = z.1
    · obtain ⟨z', m, e⟩ := c; exact e ▸ h.named z' m
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨_, (h.other _ fun z' m e => c ⟨z', m, e⟩).1.trans (update_self ..)⟩
      · exact (c ⟨z, m, rfl⟩).elim
include k in
theorem dead_law {F : Gain slots Γ Run} (z : Zero F) (G : Bodies → ℝ≥0∞) (ℓ' T) (l : List Place) : ∀ m (r : Run) t ℓ, Covers ℓ ℓ' →
    (∀ r₁ t₁ ℓ₁, Past r l r₁ → Near t t₁ → Covers ℓ₁ ℓ' → F r₁ t₁ ℓ₁ T ≤ G r₁.out) →
    (mean (unif Bodies) fun v => ex K (dead pid S p x w l m (r.mixed w m (m + l.length) v)) t ℓ T F) ≤
    mean (unif Bodies) fun v => G (mix (fun e => m ≤ e.val ∧ e.val < m + l.length) (spare w r.used) v r.out) := by
  induction l with
  | nil =>
    intro m r t ℓ c h
    simp only [dead, ex_pure]
    refine mean_mono _ fun v _ => (h (r.mixed w m _ v) _ _ ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, nofun⟩ (.refl t) c).trans_eq (congrArg G ?_)
    exact congrFun (congrFun (mix_congr (fun e => by simp only [ahead, List.length_nil]; omega) fun _ => .rfl) _) _
  | cons y l ih =>
    intro m r t ℓ c h
    obtain ⟨_, e₀⟩ := k.sure (.check r.node.isSome) T trivial
    have e₀' (φ : Gain slots Γ Unit) : ex K (check r.node.isSome) t ℓ T φ = φ () t (.check r.node.isSome :: ℓ) T := by rw [check, ex_op, e₀, mean_pure]
    by_cases s : r.node.isSome = true
    swap
    · refine (mean_le _ fun v _ => le_of_eq ?_).trans zero_le
      rw [Run.mixed, dead_cons, ex_bind, e₀']
      exact val_zero K (fun _ _ c => z _ _ _ _ c) _ (_, T) fun u => s u.1
    obtain ⟨q, t₁, ℓ₁, n₁, c₁, -, e₄⟩ := ((Idle.op k (x := .make (.ch pid S r.c.d (r.node.getD .first))) id trivial).bind fun _ =>
      (Idle.op k (x := .mark (.step r.c.d (r.node.getD .first) y.1)) id trivial).bind fun _ =>
      (Idle.op k (x := .look (.flag y.2.1.pid S y.2.1.j y.2.2.c)) id trivial).bind fun flag =>
      (Idle.op k (x := .look (.resp y.2.1.pid S y.2.1.j y.2.2.c)) id trivial).bind fun z => .pure ((flag, z) : Bool × Vec 5 ℤ)) t (.check r.node.isSome :: ℓ) T
    obtain ⟨key, t₂, ℓ₂, n₂, c₂, -, e₅⟩ := Idle.via k pid S p x (.key r.c.d y.1 q.1) t₁ (.once (.bod pid S r.c.d (r.node.getD .first) p x) :: ℓ₁) T
    have c₃ := c₂ _ ((c₁ _ (c.left (x := .check r.node.isSome) id)).left id)
    let sent : Bool := w = 0 ∨ r.used < w
    let full : Bool := 0 < w ∧ sent ∧ q.1
    obtain ⟨ℓ₃, c₄, e₆⟩ : ∃ ℓ₃, Covers ℓ₃ ℓ' ∧ ∀ (φ : Slot → Gain slots Γ Unit), (full = false → ∀ a b, φ a = φ b) →
        ex K (if full then op (.once (.slo pid S r.c.d (.inr (r.node.getD .first)) y.1 p x)) else pure (0 : Slot)) t₂ ℓ₂ T (fun a => φ a ()) =
        mean (unif Slot) fun a => φ a () t₂ ℓ₃ T := by
      cases full
      · exact ⟨_, c₃, fun φ u => by simp only [Bool.false_eq_true, if_false, ex_pure, u rfl _ 0, mean_const]⟩
      · exact ⟨_, c₃.left id, fun φ _ => ex_once k ..⟩
    let Ψ (pad : ZMod 2 × Key) (b : Bodies) := ex K (dead pid S p x w l (m + 1) { r.gap w y m q.1 pad key 0 with out := b }) t₂ ℓ₃ T F
    have e₇ (v) : ex K (dead pid S p x w (y :: l) m (r.mixed w m (m + (y :: l).length) v)) t ℓ T F = mean (unif (ZMod 2 × Key)) fun pad => mean (unif Slot) fun cover =>
        Ψ 0 (put (r.mixed w m (m + (y :: l).length) v).out m r.used sent full q.1 pad key (pack20 (partOf p q.2) + cover)) := by
      rw [Run.mixed, dead_cons, ex_bind, e₀', ex_bind, e₄, ex_bind, ex_once k]
      refine congrArg (mean (unif (ZMod 2 × Key))) (funext fun pad => ?_)
      rw [ex_bind, e₅, ex_bind]
      refine e₆ (fun cover _ t ℓ T => ex K (dead pid S p x w l (m + 1)
        ((r.mixed w m (m + (y :: l).length) v).gap w y m q.1 pad key (pack20 (partOf p q.2) + cover))) t ℓ T F) fun u a b => ?_
      rw [Run.gap_empty w (r := r.mixed w m (m + (y :: l).length) v) u _ (pack20 (partOf p q.2) + b)]
    refine (congrArg _ (funext e₇)).trans_le ?_
    refine (congrArg (mean (unif Bodies)) (funext fun v => mean_put (fun φ => Ψ 0 (φ (r.mixed w m (m + (y :: l).length) v).out))
      m r.used sent full q.1 key (pack20 (partOf p q.2)))).trans_le ?_
    dsimp only [Run.mixed]
    have u₁ (e : Fin 8) : (spare w (if full then r.used + 1 else r.used) e ∨ full ∧ e.val = r.used) ↔ spare w r.used e := spare_step e
    rw [mean_merge (Ψ 0), mix_congr (P' := fun e => ahead w (m + 1) (m + 1 + l.length) e ∨ e.val = m)
      (Q' := fun e => spare w (if full then r.used + 1 else r.used) e ∨ full ∧ e.val = r.used)
      (fun e => by simp only [sent, ahead, decide_eq_true_eq, List.length_cons]; omega) fun e => by rw [u₁, ← u₁ e]; tauto, ← mean_merge (Ψ 0),
      mix_congr (P := fun e => m ≤ e.val ∧ e.val < m + (y :: l).length) (P' := fun e => (m + 1 ≤ e.val ∧ e.val < m + 1 + l.length) ∨ e.val = m)
        (fun e => by simp only [List.length_cons]; omega) fun e => (u₁ e).symm, ← mean_merge G]
    refine mean_mono _ fun u _ => ?_
    have := ih (m + 1) { r.gap w y m q.1 0 key 0 with out := mix (fun e => e.val = m) (fun e => full ∧ e.val = r.used) u r.out } t₂ ℓ₃ c₄ fun r₁ t₃ ℓ₄ a n c =>
      h r₁ t₃ ℓ₄ (Past.cons w s (m := m) (flag := q.1) (pad := 0) (key := key) (slot := 0) ⟨a.c, a.node, a.other, a.named⟩) ((n₁.trans n₂).trans n) c
    dsimp only [Run.mixed, Run.gap] at this
    dsimp only [Ψ, Run.gap]
    exact this
end Ogive.Pairs.Sym.Flat
