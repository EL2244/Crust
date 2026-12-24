import Refine.RimeOpen.Statement.Framed
import Refine.RimeOpen.Proof.GameBound
import Quantum.Proof.BaseServe
/-! # What the player that forms the heads adds to the counts, the gains and a quantum tree -/
noncomputable section
namespace Rime.Tie.OpenTie.Code.Frames
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Rust rime Common Shared.Games Rime.Model.Hosted Rime.Model.Small Quantum
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {α : Type}

section
variable {Q Q' β σ : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs}
theorem after_more {o : Q → Bool} {ok} {p : Prog Q R β} {k : β → Quantum.Tree S Q R α} {q d n}
    (hk : ∀ b m, n ≤ m → (k b).Caps o ok q d m) : ∀ c m, Law.Calls o p c → n + c ≤ m → (Quantum.after p k).Caps o ok q d m := by
  induction p with
  | ret a => exact fun c m _ e => hk a m (by omega)
  | draw p f ih => exact fun c m h e b hb => ih b c m (h b hb) e
  | ask x f ih => exact fun c m h e => ⟨by have := h.1; omega, fun r => ih r _ _ (h.2 r) (by have := h.1; omega)⟩
variable (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {o : Q → Bool} {o' : Q' → Bool}
  (ora : ∀ x s, o x → Law.Calls o' (h x s) 1) (msg : ∀ x s, Law.Calls o' (h x s) 3)
include ora msg
theorem tree_more {ok ok'} (routine : ∀ f s, ok f → Model.Hosted.Kept h f s ∧ ok' (Prod.fst <$> f.serve h s)) (t : Quantum.Tree S Q R α) :
    ∀ s q d n N m, t.Caps o ok q d n → t.Caps (!o ·) (fun _ => True) q d N → n + 3 * N ≤ m →
      (tree h (fun a _ => .ret a) t s).Caps o' ok' q d m := by
  induction t with
  | ret a => exact fun s q d n N m _ _ _ => trivial
  | draw p k ih => exact fun s q d n N m c c' e b hb => ih b s q d n N m (c b hb) (c' b hb) e
  | ask x k ih =>
    intro s q d n N m c c' e
    have c1 := c.1; have c2 := c.2; have d1 := c'.1; have d2 := c'.2
    cases hx : o x
    · simp only [hx, Bool.toNat_false, Bool.not_false, Bool.toNat_true, Nat.sub_zero] at c1 c2 d1 d2
      exact after_more (n := n + 3 * (N - 1)) (fun r m' e' => ih _ _ _ _ _ _ _ (c2 _) (d2 _) e') 3 m (msg x s) (by omega)
    · simp only [hx, Bool.toNat_false, Bool.not_true, Bool.toNat_true, Nat.sub_zero] at c1 c2 d1 d2
      exact after_more (n := n - 1 + 3 * N) (fun r m' e' => ih _ _ _ _ _ _ _ (c2 _) (d2 _) e') 1 m (ora x s hx) (by omega)
  | act m op k ih => exact fun s q d n N m c c' e => ⟨c.1, fun i => ih i s q d n N m (c.2 i) (c'.2 i) e⟩
  | layer l f k ih =>
    intro s q d n N m c c' e
    rw [tree, if_pos fun x => (routine _ s (c.1 x)).1]
    exact ⟨fun x => (routine _ s (c.1 x)).2, c.2.1, c.2.2.1, ih _ _ _ _ _ _ c.2.2.2 c'.2.2.2 e⟩
theorem calls_more (p : Prog Q R α) : ∀ s n N, Law.Calls o p n → Law.Calls (!o ·) p N → Law.Calls o' (p.serve h s) (n + 3 * N) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw p k ih => exact fun s n N c c' b hb => ih b s n N (c b hb) (c' b hb)
  | ask x k ih =>
    intro s n N c c'
    have c1 := c.1; have c2 := c.2; have d1 := c'.1; have d2 := c'.2
    cases hx : o x
    · simp only [hx, Bool.toNat_false, Bool.not_false, Bool.toNat_true, Nat.sub_zero] at c1 c2 d1 d2
      exact Hop.calls_le (msg x s) (fun r => ih _ _ _ _ (c2 _) (d2 _)) (by omega)
    · simp only [hx, Bool.toNat_false, Bool.not_true, Bool.toNat_true, Nat.sub_zero] at c1 c2 d1 d2
      exact Hop.calls_le (ora x s hx) (fun r => ih _ _ _ _ (c2 _) (d2 _)) (by omega)
omit ora msg in
theorem calls_one {c : Q → Bool} {c' : Q' → Bool} (one : ∀ x s, Law.Calls c' (h x s) (c x).toNat) (p : Prog Q R α) :
    ∀ s n, Law.Calls c p n → Law.Calls c' (p.serve h s) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw p k ih => exact fun s n c b hb => ih b s n (c b hb)
  | ask x k ih => exact fun s n c => Hop.calls_le (one x s) (fun r => ih _ _ _ (c.2 _)) (by have := c.1; omega)
end

theorem headed_calls (t : Noted φ κ) m step q y :
    Law.Calls Sum.isLeft (headed t m step q y) 3 ∧ Law.Calls (!·.isLeft) (headed t m step q y) 1 := by
  unfold headed
  generalize t.processes[m]? = z
  refine ⟨⟨Nat.zero_le _, fun r => ?_⟩, ⟨le_rfl, fun r => ?_⟩⟩ <;> rcases r with _ | v <;> rcases z with _ | ⟨i, gid⟩ <;>
    first | trivial | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨show 1 ≤ 3 by decide, fun _ => trivial⟩
theorem unframe_calls (vk) (x : Sent φ κ) (t : Noted φ κ) :
    Law.Calls Sum.isLeft (unframe vk x t) 3 ∧ Law.Calls (!·.isLeft) (unframe vk x t) (!x.isLeft).toNat := by
  rcases x with o | ⟨y, q⟩
  · exact ⟨⟨show 1 ≤ 3 by decide, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  cases y
  case recover i b =>
    simp only [unframe]
    generalize (t.description.bind fun p => (p, ·) <$> decode (IsRecord p (bytes b.val))) = z
    refine ⟨⟨Nat.zero_le _, fun r => ?_⟩, ⟨le_rfl, fun r => ?_⟩⟩ <;> rcases r with _ | v <;> rcases z with _ | ⟨p, y⟩ <;>
      first | trivial | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
            | exact ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨show 1 ≤ 1 by decide, fun _ => trivial⟩⟩⟩
  case offer m => simp only [unframe]; split_ifs; exacts [⟨trivial, trivial⟩, headed_calls ..]
  case reveal => simp only [unframe]; split_ifs; exacts [headed_calls .., ⟨trivial, trivial⟩]
  case pair => simp only [unframe]; split_ifs; exacts [headed_calls .., ⟨trivial, trivial⟩]
  case commit => exact headed_calls ..
  case sign => exact headed_calls ..
  all_goals exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
theorem one (vk) : ∀ (x : Sent φ κ) s, Sum.isLeft x → ∃ z, ∃ m : Replies φ κ z → Heard φ κ x,
    Sum.isLeft z ∧ unframe vk x s = .ask z fun r => .ret (m r, s) := by
  rintro (z | y) s c
  exacts [⟨.inl z, id, rfl, rfl⟩, by cases c]
theorem once (vk) : ∀ (x : Sent φ κ) s, Sum.isLeft x → Law.Calls Sum.isLeft (unframe vk x s) 1 := by
  rintro (z | y) s c
  exacts [⟨le_rfl, fun _ => trivial⟩, by cases c]
theorem sends {A : Framed φ κ α} {N} (h : Sends Sum.isLeft A N) : Sends Sum.isLeft A.bare N := fun vk =>
  Law.calls_map.2 (calls_one _ (fun x s => (unframe_calls vk x s).2) _ _ _ (h vk))
theorem counts {A : Framed φ κ α} {N q} (h : Sends Sum.isLeft A N) (c : ∀ vk, Law.Calls Sum.isLeft (A vk) q) (vk) :
    Law.Calls Sum.isLeft (A.bare vk) (q + 3 * N) :=
  Law.calls_map.2 (calls_more _ (once vk) (fun x s => (unframe_calls vk x s).1) _ _ _ _ (c vk) (h vk))
theorem lifted (F : FramedFoe φ κ) (q d h N) (m : F.Meets (!·.isLeft) (fun _ => True) q d N) :
    (F.Caps Sum.isLeft 1 q d h → F.bare.Caps Sum.isLeft 1 q d (h + 3 * N)) ∧ ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) →
      F.Usual Sum.isLeft enc q d h → F.bare.Usual Sum.isLeft enc' q d (h + 3 * N) := by
  refine ⟨fun c => ⟨c.1, fun vk => tree_more _ (once vk) (fun x s => (unframe_calls vk x s).1)
      (fun f s k => plain_kept _ (one vk) f s 1 k) _ _ _ _ _ _ _ (c.2 _) (m.2 _) le_rfl⟩,
    fun enc enc' same c => ⟨c.1, fun vk => tree_more _ (once vk) (fun x s => (unframe_calls vk x s).1) (fun f s k => ?_)
      _ _ _ _ _ _ _ (c.2 _) (m.2 _) le_rfl⟩⟩
  obtain ⟨z | y, hx, rfl⟩ := k
  · exact ⟨rfl, .inl z, rfl, congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret (same z r).symm)⟩
  · cases hx

/-! ## Gains -/
/-- The player with the keys in its state. -/
def keeping (x : Sent φ κ) (s : Outer.Keys ℓ (φ.world κ) × Noted φ κ) : Bare φ κ (Heard φ κ x × (Outer.Keys ℓ (φ.world κ) × Noted φ κ)) :=
  (unframe s.1 x s.2).bind fun r => .ret (r.1, s.1, r.2)
variable (φ κ α) in
def layer : Layer (Outer.Keys ℓ (φ.world κ)) (Heard φ κ) α (Outer.Keys ℓ (φ.world κ)) (Replies φ κ) α where
  σ := Outer.Keys ℓ (φ.world κ) × Noted φ κ
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := .ret (vk, vk, ⟨none, []⟩)
  host x s := widened (keeping x s)
  last a _ := .ret a
theorem serve_keeping (vk) : ∀ (p : Prog _ (Heard φ κ) α) (f : Noted φ κ),
    (p.serve keeping (vk, f)).bind (fun r => .ret r.1) = Prod.fst <$> p.serve (unframe vk) f
  | .ret _, _ => rfl
  | .draw p k, f => congrArg (Prog.draw p) (funext fun b => serve_keeping vk (k b) f)
  | .ask x k, f => by
    show Prog.bind (Prog.bind (Prog.bind (unframe vk x f) _) _) _ = Prog.bind (Prog.bind (unframe vk x f) _) _
    rw [assoc, assoc, assoc]
    exact congrArg (Prog.bind _) (funext fun r : _ × Noted φ κ => serve_keeping vk (k r.1) r.2)
theorem run_layer (A : Framed φ κ α) : (layer φ κ α).run A = A.bare := funext fun vk => by
  refine (aside_strip _ _).trans ((Model.Hosted.via_bind _ ((A vk).serve (layer φ κ α).host (vk, ⟨none, []⟩)) _).trans ?_)
  have e : ((A vk).serve (layer φ κ α).host (vk, ⟨none, []⟩)).via strip = (A vk).serve keeping (vk, ⟨none, []⟩) :=
    (Model.Hosted.via_serve (layer φ κ α).host strip (A vk) _).trans
      (congrArg (fun h => (A vk).serve h (vk, (⟨none, []⟩ : Noted φ κ))) (funext fun x => funext fun s => strip_widened (keeping x s)))
  exact (congrArg (· >>= _) e).trans (serve_keeping vk (A vk) ⟨none, []⟩)
theorem gains {A : Framed φ κ α} {N} (h : Sends Sum.isLeft A N) (v : Gains) (hv : v.Bounds Sum.isLeft A) :
    (v.under id (3 * N)).Bounds Sum.isLeft A.bare := by
  have all (p : Prog (Sent φ κ) (Heard φ κ) α) : ∀ s N n, Law.Calls (!·.isLeft) p N → 3 * N ≤ n →
      (layer φ κ α).Mine Sum.isLeft (onBelow Sum.isLeft) p s n := by
    induction p with
    | ret b => exact fun _ _ _ _ _ => trivial
    | draw p f ih => exact fun s N n c l b hb => ih b s N n (c b hb) l
    | ask x f ih =>
      intro s N n c l
      rcases x with o | y
      · exact (if_pos rfl).mpr fun r => ih r s N n (c.2 r) l
      · have c1 : 1 ≤ N := c.1
        exact (if_neg (by simp)).mpr (Law.spends_of_calls (k := 3) (calls_widened _ _ _
          (Hop.calls_le (unframe_calls s.1 (.inr y) s.2).1 (fun _ => Hop.calls_pure _) (m := 0) le_rfl)) (by omega)
          fun r m l' => ih _ _ (N - 1) _ (c.2 _) (by omega))
  rw [← run_layer]
  refine Hop.Pass.bounds_layer (L := layer φ κ α) (fun _ => none, ⟨none, []⟩) ?_ (fun vk => all (A vk) (vk, ⟨none, []⟩) N _ (h vk) le_rfl) hv
  rintro (o | y) s hx
  · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · cases hx
end Rime.Tie.OpenTie.Code.Frames
