import Common.Hops.Proof.BoxBase
import Common.Hops.Proof.LawVal
import Common.Hops.Proof.Table
open Common.Hop Common.Hop.Rule Common.ReprogramMany
noncomputable section
namespace Rime.Kit.Renew
open Classical Function Common
open scoped ENNReal
variable {Q G Z X S Y σ τ α β : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type}

theorem unif_eval {W : Type} {U : W → Type} [Fintype ((w : W) → U w)] [Nonempty ((w : W) → U w)] (w : W) [Fintype (U w)]
    [Nonempty (U w)] (F : U w → PMF β) : ((unif ((w : W) → U w)).bind fun f => F (f w)) = (unif (U w)).bind F := by
  rw [← Moment.unif_redraw w]
  simp only [update_self]
  exact PMF.bind_const _ _
abbrev up (p : Prog G RG β) : Prog (G ⊕ Empty) (Two RG Nothing) β := p.via fun g => call (Sum.inl g)
def toward (s₀ : σ) (h : (x : Q) → σ → Prog G RG (R x × σ)) : Layer Unit R Bool Unit RG Bool :=
  ⟨σ, Empty, Nothing, fun z => z.elim, fun _ => .ret ((), s₀), fun x s => up (h x s), fun b _ => .ret b⟩
theorem down_up (ν) (p : Prog G RG β) (T : Side Nothing) : down ν (up p) T = p.bind fun b => .ret (b, T) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
abbrev player (h : (x : Q) → σ → Prog G RG (R x × σ)) (p : Prog Q R α) (s : σ) : Prog G RG α := (p.serve h s).bind fun r => .ret r.1
theorem player_ask (h : (x : Q) → σ → Prog G RG (R x × σ)) (x : Q) (k : R x → Prog Q R α) (s : σ) :
    player h (.ask x k) s = (h x s).bind fun r => player h (k r.1) r.2 := Law.bind_assoc ..
theorem run_toward (s₀ : σ) (h : (x : Q) → σ → Prog G RG (R x × σ)) (B : Caller R) :
    (toward s₀ h).run B () = player h (B ()) s₀ := by
  have all (ν) (p : Prog Q R Bool) : ∀ (s : σ) (T : Side Nothing), Prod.fst <$> down ν
      ((p.serve (fun x s => up (h x s)) s).bind fun r => .ret r.1) T = player h p s := by
    induction p with
    | ret a => exact fun _ _ => rfl
    | draw q k ih => exact fun s T => congrArg _ (funext fun b => ih b s T)
    | ask x k ih =>
      intro s T
      rw [player_ask, Prog.serve, Law.bind_assoc, down_bind, down_up, Law.bind_assoc, Law.map_eq, Law.bind_assoc]
      exact congrArg _ (funext fun r => ih r.1 r.2 T)
  unfold Layer.run aside
  rw [serve_keeps]; exact all _ _ _ _
theorem plain_up {a : G → Bool} {p : Prog G RG β} {k : ℕ} (h : Law.Plain a p k) : Law.Plain (Sum.elim a fun _ => true) (up p) k := by
  induction p generalizing k with
  | ret b => trivial
  | draw q f ih => exact h
  | ask x f ih => exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem spends_up {c : G → Bool} {p : Prog G RG β} {P : β → ℕ → Prop} (h : Law.Calls c p 0) (all : ∀ b, P b 0) :
    Law.Spends (onBelow c) (up p) 0 P := by
  induction p with
  | ret b => exact all b
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih => exact ⟨h.1, fun r => by have := h.2 r; rw [Nat.zero_sub] at this ⊢; exact ih r this⟩
theorem fits_toward (s₀ : σ) {h : (x : Q) → σ → Prog G RG (R x × σ)} {o : Q → Bool} {a c : G → Bool}
    (one : Law.Pointwise o a 1 h) (none : ∀ x s, ¬ o x → Law.Calls c (h x s) 0) (B : Caller R) :
    (relayOf (toward s₀ h) s₀).Fits (Frame.mark o) a c (framed B) 1 0 := by
  refine fits_relayOf _ _ (fun x s hx => ?_) fun _ => ?_
  · obtain ⟨f, pl, e⟩ := one x s hx
    exact ⟨up f, plain_up pl, (congrArg up e).trans (Rule.via_bind ..)⟩
  · have all (p : Prog Q R Bool) : ∀ s : σ, (toward s₀ h).Mine o (onBelow c) p s 0 := by
      induction p with
      | ret b => exact fun _ => trivial
      | draw q k ih => exact fun s b _ => ih b s
      | ask x k ih =>
        intro s
        show if o x then ∀ r, (toward s₀ h).Mine o (onBelow c) (k r) s 0 else
          Law.Spends (onBelow c) (up (h x s)) 0 fun r m => (toward s₀ h).Mine o (onBelow c) (k r.1) r.2 m
        split_ifs with hx
        · exact fun r => ih r s
        · exact spends_up (none x s hx) fun r => ih r.1 r.2
    exact all _ s₀

variable {ε : ℝ≥0∞}
theorem sets_mono {p : Player X S Y α} {m m' : ℕ} (h : Sets ε p m) (l : m ≤ m') : Sets ε p m' := by
  induction p generalizing m m' with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih =>
    rcases x with x | q
    · exact fun y => ih y (h y) l
    · exact ⟨h.1.trans_le l, h.2.1, fun z hz => ih z (h.2.2 z hz) (by omega)⟩
theorem sets_bind {p : Player X S Y α} {f : α → Player X S Y β} {m m' : ℕ} (h : Sets ε p m)
    (h' : ∀ a, Sets ε (f a) m') : Sets ε (p.bind f) (m + m') := by
  induction p generalizing m with
  | ret a => exact sets_mono (h' a) (Nat.le_add_left ..)
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | q
    · exact fun y => ih y (h y)
    · exact ⟨by have := h.1; omega, h.2.1, fun z hz => sets_mono (ih z (h.2.2 z hz)) (by have := h.1; omega)⟩
theorem sets_player {h : (x : Q) → σ → Player X S Y (R x × σ)} {c : Q → Bool}
    (one : ∀ x s, Sets ε (h x s) (c x).toNat) (p : Prog Q R α) : ∀ s m, Law.Calls c p m → Sets ε (player h p s) m := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q k ih => exact fun s m u b hb => ih b s m (u b hb)
  | ask x k ih =>
    intro s m u
    rw [player_ask]
    exact sets_mono (sets_bind (one x s) fun r => ih r.1 r.2 _ (u.2 r.1)) (by have := u.1; omega)

variable [Fintype Y] [Nonempty Y]
theorem chance_box (ν : (z : Z) → PMF (V z)) (t : τ) (H : (x : Q) → τ → Prog Z V (R x × τ)) (B : Caller R) :
    (box ν t H fun _ => True).chance B = (lazy ν (player H (B ()) t) (fun _ => none) true).toReal := by
  rw [box, chance_on]
  simp only [decide_true, Bool.and_true]; rfl
def Step (ν : (z : Z) → PMF (V z)) (b : Bool) (h : (x : Q) → σ → Player X S Y (R x × σ))
    (H : (x : Q) → τ → Prog Z V (R x × τ)) (Rel : σ → τ → (X → Option Y) → Tab V → Prop) : Prop :=
  ∀ x s t T T' (k : R x × σ → Player X S Y Bool) (k' : R x × τ → Prog Z V Bool), Rel s t T T' →
    (∀ r s t T T', Rel s t T T' → ReprogramMany.law b (k (r, s)) T = lazy ν (k' (r, t)) T') →
    ReprogramMany.law b ((h x s).bind k) T = lazy ν ((H x t).bind k') T'
theorem law_player {ν : (z : Z) → PMF (V z)} {b : Bool} {h : (x : Q) → σ → Player X S Y (R x × σ)}
    {H : (x : Q) → τ → Prog Z V (R x × τ)} {Rel : σ → τ → (X → Option Y) → Tab V → Prop} (step : Step ν b h H Rel)
    (p : Prog Q R Bool) : ∀ s t T T', Rel s t T T' → ReprogramMany.law b (player h p s) T = lazy ν (player H p t) T' := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => rfl
  | draw q k ih => exact fun s t T T' r => congrArg q.bind (funext fun a => ih a s t T T' r)
  | ask x k ih =>
    intro s t T T' r
    rw [player_ask, player_ask]
    exact step x s t T T' _ _ r fun a s t T T' r => ih a s t T T' r
theorem near_boxes (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Player X S Y (R x × σ))
    (H : Bool → (x : Q) → τ → Prog Z V (R x × τ)) (Rel : Bool → σ → τ → (X → Option Y) → Tab V → Prop) (s₀ : σ) (t₀ : τ)
    (start : ∀ b, Rel b s₀ t₀ (fun _ => none) fun _ => none) (step : ∀ b, Step ν b h (H b) (Rel b)) {o c : Q → Bool} {ε : ℝ}
    (one : Law.Pointwise o (· matches .ask _) 1 h) (none : ∀ x s, ¬ o x → Law.Calls (· matches .ask _) (h x s) 0)
    (sets : ∀ x s, Sets (.ofReal ε) (h x s) (c x).toNat) (B : Caller R) (v : Gains) (m : ℕ) (new : Bool) (pos : 0 ≤ ε)
    (bounds : v.Bounds o B) (opens : Law.Calls c (B ()) m) :
    Near ((box ν t₀ (H new) fun _ => True).chance B) ((box ν t₀ (H !new) fun _ => True).chance B)
      (v.freshX 1 0 m ε) (v.freshE 1 0 m ε) := by
  have rule := ((bounds 1 0).1 ε pos).2.2.2 m X S Y (relayOf (toward s₀ h) s₀) (fits_toward s₀ one none B)
  have e := (run_relayOf (toward s₀ h) s₀ B).trans (run_toward s₀ h B)
  simp only [e] at rule
  have same (b : Bool) : (box ν t₀ (H b) fun _ => True).chance B = chance b (player h (B ()) s₀) := by
    rw [chance_box, chance, law_player (step b) _ _ _ _ _ (start b)]
  have := rule (sets_player sets (B ()) s₀ m opens)
  cases new
  · rw [same, same]; exact this.1
  · rw [same, same]; exact this.2
end Rime.Kit.Renew
