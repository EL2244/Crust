import Graupel.Keygen.Quantum.Proof.Absorb
import Common.Hops.Main
import Quantum.Lift.Proof.Serve
/-! # Routines that lean, and layers around trees -/
noncomputable section
namespace Graupel.Keygen.Quantum
open Classical Common _root_.Quantum
variable {I Q α I' Q' α' Z Z₀ β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V₀ : Z₀ → Type} {S : Regs}
  {o c : Q → Bool} {o' : Q' → Bool} {q d h k k' M n : ℕ}

/-! ## Counts pass between programs with one distribution -/
/-- Answers from a list, and counts the marked calls. -/
def script [∀ x, Nonempty (R x)] (o : Q → Bool) (x : Q) (u : List ((x : Q) × R x) × ℕ) : PMF (R x × List ((x : Q) × R x) × ℕ) :=
  .pure ((u.1.head?.bind fun y => if e : y.1 = x then some (e ▸ y.2) else none).getD (Classical.arbitrary _), u.1.tail, u.2 + (o x).toNat)
theorem script_le [∀ x, Nonempty (R x)] {p : Prog Q R α} (u : Law.Calls o p n) (s) : ∀ r ∈ (lawWith (script o) p s).support, r.2.2 ≤ s.2 + n := by
  induction p generalizing n s with
  | ret a => intro r m; rw [mem_lawWith_pure.1 m]; exact Nat.le_add_right ..
  | draw l f ih =>
    intro r m
    obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih b (u b hb) s r m
  | ask x f ih =>
    intro r m
    rw [lawWith, script, PMF.pure_bind] at m
    have := ih _ (u.2 _) _ r m
    have := u.1
    dsimp only at *; omega
theorem of_script [∀ x, Nonempty (R x)] {p : Prog Q R α} {a N : ℕ} (u : ∀ l, ∀ r ∈ (lawWith (script o) p (l, a)).support, r.2.2 ≤ N) :
    a ≤ N ∧ Law.Calls o p (N - a) := by
  induction p generalizing a with
  | ret b => exact ⟨u [] _ (mem_lawWith_pure.2 rfl), trivial⟩
  | draw l f ih =>
    have w (b) (hb : b ∈ l.support) := ih b fun s r m => u s r ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, m⟩)
    obtain ⟨b, hb⟩ := l.support_nonempty
    exact ⟨(w b hb).1, fun b hb => (w b hb).2⟩
  | ask x f ih =>
    have w (y : R x) := ih y (a := a + (o x).toNat) fun s r m => u (⟨x, y⟩ :: s) r (by
      rw [lawWith, script, PMF.pure_bind]; simpa using m)
    have := (w (Classical.arbitrary _)).1
    exact ⟨by omega, by omega, fun y => Nat.sub_sub .. ▸ (w y).2⟩
/-- Programs with one distribution under every host make the same calls on the paths that can occur. -/
theorem same_calls [∀ x, Nonempty (R x)] {p p' : Prog Q R α} (e : Same p p') (u : Law.Calls o p n) : Law.Calls o p' n :=
  (of_script (a := 0) fun l r m => (script_le u (l, 0) r (e _ _ _ ▸ m)).trans_eq (Nat.zero_add n)).2

/-! ## Routines -/
section
variable {f : Prog (Q' ⊕ Z) (Two R' V) β}
theorem Leans.mono (u : Leans o' f k) (l : k ≤ k') : Leans o' f k' := by
  induction f generalizing k k' with
  | ret a => trivial
  | draw => exact u
  | ask x g ih => rcases x with x | z; exacts [u, ⟨u.1.trans_le l, fun v => ih v (u.2 v) (Nat.sub_le_sub_right l 1)⟩]
theorem Leans.map (u : Leans o' f k) (g : β → γ) : Leans o' (g <$> f) k := by
  induction f generalizing k with
  | ret a => trivial
  | draw => exact u
  | ask x j ih =>
    rcases x with x | z
    · exact ⟨u.1, fun r => let ⟨b, e⟩ := u.2 r; ⟨g b, congrArg (g <$> ·) e⟩⟩
    · exact ⟨u.1, fun v => ih v (u.2 v)⟩
theorem Leans.weigh (u : Leans o' f k) (j) : Hop.Weigh o' j f (k + j) := by
  induction f generalizing k with
  | ret a => trivial
  | draw => exact u
  | ask x g ih =>
    rcases x with x | z
    · exact ⟨u.1, Nat.le_add_left .., fun r => let ⟨_, e⟩ := u.2 r; (congrArg (Hop.Weigh o' j · _) e).mpr trivial⟩
    · have := u.1
      exact ⟨by omega, fun v => (show k - 1 + j = k + j - 1 by omega) ▸ ih v (u.2 v)⟩
theorem Leans.plain (u : Leans o' f k) : Law.Plain (Sum.elim o' fun _ => true) f (k + 1) := by
  induction f generalizing k with
  | ret a => trivial
  | draw => exact u
  | ask x g ih =>
    rcases x with x | z
    · exact ⟨u.1, Nat.succ_pos _, fun r => let ⟨_, e⟩ := u.2 r; (congrArg (Law.Plain _ · _) e).mpr trivial⟩
    · have := u.1
      exact ⟨rfl, Nat.succ_pos _, fun v => (show k - 1 + 1 = k + 1 - 1 by omega) ▸ ih v (u.2 v)⟩
theorem Leans.below (u : Leans o' f k) : Law.Calls (onBelow o') f 1 := by
  induction f generalizing k with
  | ret a => trivial
  | draw => exact u.elim
  | ask x g ih =>
    rcases x with x | z
    · exact ⟨Bool.toNat_le _, fun r => let ⟨_, e⟩ := u.2 r; (congrArg (Law.Calls _ · _) e).mpr trivial⟩
    · exact ⟨Nat.zero_le _, fun v => ih v (u.2 v)⟩
theorem Leans.silent (u : Leans o' f k) {a : Q' ⊕ Z → Bool} (ha : ∀ x, o' x → a (.inl x) = false) (ha' : ∀ z, a (.inr z) = false) :
    Law.Calls a f 0 := by
  induction f generalizing k with
  | ret a => trivial
  | draw => exact u.elim
  | ask x g ih =>
    rcases x with x | z
    · exact ⟨by rw [ha x u.1]; rfl, fun r => let ⟨_, e⟩ := u.2 r; (congrArg (Law.Calls _ · _) e).mpr trivial⟩
    · exact ⟨by rw [ha' z]; rfl, fun v => Law.calls_mono (ih v (u.2 v)) (Nat.zero_le _)⟩
theorem Leans.right (u : Leans o' f k) : Leans o' (right (V₀ := V₀) f) k := by
  induction f generalizing k with
  | ret a => trivial
  | draw => exact u
  | ask x g ih =>
    rcases x with x | z
    · exact ⟨u.1, fun r => let ⟨b, e⟩ := u.2 r; ⟨b, congrArg Common.right e⟩⟩
    · exact ⟨u.1, fun v => ih v (u.2 v)⟩
end
/-- A routine of one call is a value, or a call whose answer ends it. -/
theorem plain_one {f : Prog Q R β} (u : Law.Plain o f 1) : (∃ b, f = .ret b) ∨ ∃ x, o x ∧ ∃ e : R x → β, f = .ask x fun r => .ret (e r) := by
  rcases f with b | _ | ⟨x, g⟩
  · exact .inl ⟨b, rfl⟩
  · exact u.elim
  have : ∀ r, ∃ b, g r = .ret b := fun r => by
    have := u.2.2 r
    generalize g r = p at this
    rcases p with b | _ | _
    exacts [⟨b, rfl⟩, this.elim, absurd this.2.1 (lt_irrefl 0)]
  choose e he using this
  exact .inr ⟨x, u.1, e, congrArg _ (funext he)⟩
theorem leans_up {f : Prog Q R β} (u : Law.Plain o f 1) : Leans o (f.via fun y => .ask (.inl y) .ret : Prog (Q ⊕ Z) (Two R V) β) 0 := by
  rcases plain_one u with ⟨b, rfl⟩ | ⟨x, hx, e, rfl⟩
  exacts [trivial, ⟨hx, fun r => ⟨e r, rfl⟩⟩]
theorem leans_side {a : Z → Bool} {f : Prog (Q ⊕ Z) (Two R V) β} (u : Law.Plain (Sum.elim o a) f 1) : Leans o f 1 := by
  rcases plain_one u with ⟨b, rfl⟩ | ⟨x | z, hx, e, rfl⟩
  exacts [trivial, ⟨hx, fun r => ⟨e r, rfl⟩⟩, ⟨one_pos, fun _ => trivial⟩]

/-! ## A layer around a tree -/
section
variable {g : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} (marked : ∀ x s, o x → ∃ f, Leans o' f k ∧ g x s = (·, s) <$> f)
include marked
theorem pointwise_of : Law.Pointwise o (Sum.elim o' fun _ => true) (k + 1) g := fun x s hx =>
  let ⟨f, u, e⟩ := marked x s hx; ⟨f, u.plain, e⟩
theorem leans_served {f : Prog Q R β} (s) (u : Law.Plain o f 1) : Leans o' (Prod.fst <$> f.serve g s) k := by
  rcases plain_one u with ⟨b, rfl⟩ | ⟨x, hx, e, rfl⟩
  · trivial
  obtain ⟨f, v, e'⟩ := marked x s hx
  have : Prod.fst <$> (Prog.ask x fun r => .ret (e r)).serve g s = e <$> f := by
    rw [Prog.serve, e']; exact (congrArg _ (Law.map_bind ..)).trans (Law.bind_assoc ..)
  exact this ▸ v.map e
end
variable {L : Layer I R α I' R' α'}
theorem mine_leaves {a} {p : Prog Q R γ} {f : γ → Prog Q R α} {s} (hp : Live.Marked o p) (u : L.Mine o a (p.bind f) s n) :
    Leaves (fun v => L.Mine o a (f v) s n) p := by
  induction p with
  | ret b => exact u
  | draw l j ih => exact hp.elim
  | ask x j ih => exact fun r => ih r (hp.2 r) ((if_pos hp.1).mp u r)
theorem live_below (marked : ∀ x s, o x → ∃ f, Leans o' f k ∧ L.host x s = (·, s) <$> f) {t : Tree S Q R α} {ψ s}
    (ht : t.Caps o (Law.Plain o · 1) q d h) (u : L.Mine o (onBelow o') (t.shadow ψ) s n) :
    (t.serve L.host L.last s).Live (onBelow o') ψ (n + h) := by
  induction t generalizing q d h ψ s n with
  | ret b => exact live_after ((Law.calls_iff.1 u).imp fun _ _ _ => trivial)
  | draw p f ih => exact fun b hb => ih b (ht b hb) (u b hb)
  | ask x f ih =>
    by_cases hx : o x
    · have h1 : 1 ≤ h := by simpa [hx] using ht.1
      obtain ⟨j, hj, eq⟩ := marked x s hx
      rw [show n + h = 1 + (n + (h - (o x).toNat)) by simp only [hx, Bool.toNat_true]; omega]
      refine live_after ?_
      rw [eq]
      exact Law.spends_map.2 ((Law.calls_iff.1 hj.below).imp fun r m _ =>
        (ih r (ht.2 r) ((if_pos hx).mp u r)).mono (Nat.le_add_left ..))
    · refine live_after (Law.Spends.imp ((if_neg hx).mp u) fun r m v => ?_)
      simpa [hx] using ih r.1 (ht.2 r.1) v
  | act m op f ih => exact fun i hi => ih i (ht.2 i) (u i hi)
  | layer l f t ih =>
    have v := Live.serve (Live.imp (mine_leaves (Live.marked_every fun x => Live.of_plain (ht.1 x)) u)
      fun v hv => ih ht.2.2.2 hv) L.host s
    rw [serve_every fun x => stays_plain (pointwise_of marked) (ht.1 x)] at v
    exact Live.imp (Live.bind_iff.1 v) fun _ y => y
theorem mine_of {a} {B : L.σ → Prop} {w w₃ : ℕ} (host : ∀ x s, ¬ o x → B s → Law.Spends a (L.host x s) (w * (c x).toNat) fun r _ => B r.2)
    (last : ∀ y s, B s → Law.Calls a (L.last y s) w₃) {p : Prog Q R α} (hp : Law.Calls c p M) {s} (hs : B s) :
    L.Mine o a p s (w * M + w₃) := by
  induction p generalizing M s with
  | ret b => exact Law.calls_mono (last b s hs) (Nat.le_add_left ..)
  | draw l j ih => exact fun b hb => ih b (hp b hb) hs
  | ask x j ih =>
    by_cases hx : o x
    · exact (if_pos hx).mpr fun r => ih r (Law.calls_mono (hp.2 r) (Nat.sub_le ..)) hs
    · refine (if_neg hx).mpr ?_
      have e : w * M = w * (c x).toNat + w * (M - (c x).toNat) := by rw [← mul_add, Nat.add_sub_cancel' hp.1]
      exact Hop.Pass.spends_up (host x s hx hs) (by omega) fun r m m' hb l => Hop.Pass.mine_mono (ih r.1 (hp.2 r.1) hb) (by omega)
/-- The run of a layer whose routines lean, around a shadow. -/
theorem acts_run [Nonempty α'] {𝒜 : Attacker I Q R α} (u : 𝒜.Caps o 1 q d h)
    (marked : ∀ x s, o x → ∃ f, Leans o' f k ∧ L.host x s = (·, s) <$> f) (own : L.Own o (onBelow o') 𝒜.shadow n) :
    Acts o' q d (n + h) (L.run 𝒜.shadow) := by
  have caps (j) : ((𝒜.through L).tree j).Caps (fun _ => false) (Leans o' · k) q d 0 :=
    caps_after_none fun y => caps_serve _ (u.2 y.1) (fun f s v => leans_served marked s v) _
  have cut (j) := Log.cutOff _ _ _ _ _ (onBelow o') (Classical.arbitrary α') 𝒜.start (n + h) _ _ q d 0
    (live_after ((own j).imp fun y _ v => live_below marked (u.2 y.1) v)) (caps j)
  obtain ⟨ℬ, a, b⟩ := Absorb.acts L.ν (o := o') (c := onBelow o') (fun _ => rfl)
    (ℬ := ⟨𝒜.S, 𝒜.start, fun j => ((𝒜.through L).tree j).cut (onBelow o') (Classical.arbitrary α') (n + h)⟩) ⟨u.1, fun j => (cut j).2.2⟩
  refine ⟨ℬ, a, fun j τ g s => .trans (Alike.lawWith_eq (Alike.aside L.ν (.trans ?_ (cut j).1.symm)) g s) (b j τ g s)⟩
  refine (congrArg (Alike _) (shadow_after (L.first j) _ 𝒜.start)).mpr ?_
  exact Alike.bind_right _ fun y => shadow_serve L.last (u.2 y.1) (fun f v => stays_plain (pointwise_of marked) v) _ _
theorem same_run (L : Layer I R α I' R' α') {A A' : I → Prog Q R α} (e : ∀ i, Same (A i) (A' i)) (j) : Same (L.run A j) (L.run A' j) :=
  show Prog.Same _ _ from ((Prog.Same.right _ fun y : I × L.σ => (Prog.Same.serve (e y.1) _ _).left _).serve _ _).map _
end Graupel.Keygen.Quantum
