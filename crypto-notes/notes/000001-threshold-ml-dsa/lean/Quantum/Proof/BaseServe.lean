import Quantum.Proof.Bridge
import Common.OracleGames.Proof.NestLaw
import Common.OracleGames.Proof.AlikeRule
import Common.OracleGames.Proof.RelayTop
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # Base lemmas on programs, trees and hosts

The main lemma is shadow_serve: serving a shadow is the shadow of the served tree. It is an equation up to Alike, since
Caps reads a draw on its support alone. -/
noncomputable section
namespace Quantum
open Classical Common Matrix
variable {Q Q' I α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs}

/-! ## Unfolding -/
@[simp] theorem shadow_ret (a : α) (ψ) : (Tree.ret a : Tree S Q R α).shadow ψ = .ret a := rfl
@[simp] theorem shadow_draw (p : PMF β) (k : β → Tree S Q R α) (ψ) :
    (Tree.draw p k).shadow ψ = .draw p fun b => (k b).shadow ψ := rfl
@[simp] theorem shadow_ask (x : Q) (k : R x → Tree S Q R α) (ψ) : (Tree.ask x k).shadow ψ = .ask x fun r => (k r).shadow ψ := rfl
@[simp] theorem shadow_act (m op) (k : Fin (m + 1) → Tree S Q R α) (ψ) :
    (Tree.act m op k).shadow ψ = .draw (born op ψ) fun o => (k o).shadow (op o *ᵥ ψ) := rfl
@[simp] theorem shadow_layer (l f) (k : Tree S Q R α) (ψ) :
    (Tree.layer l f k).shadow ψ = (every f).bind fun v => k.shadow (shift l v ψ) := rfl
@[simp] theorem after_ret (b : β) (k : β → Tree S Q R α) : after (.ret b) k = k b := rfl
@[simp] theorem after_draw (p : PMF γ) (f : γ → Prog Q R β) (k : β → Tree S Q R α) :
    after (.draw p f) k = .draw p fun b => after (f b) k := rfl
@[simp] theorem after_ask (x : Q) (f : R x → Prog Q R β) (k : β → Tree S Q R α) :
    after (.ask x f) k = .ask x fun r => after (f r) k := rfl
theorem shadow_after (p : Prog Q R β) (k : β → Tree S Q R α) (ψ) :
    (after p k).shadow ψ = p.bind fun b => (k b).shadow ψ := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
theorem after_bind (p : Prog Q R β) (f : β → Prog Q R γ) (k : γ → Tree S Q R α) :
    after (p.bind f) k = after p fun b => after (f b) k := by
  induction p with
  | ret a => rfl
  | draw p g ih => exact congrArg (Tree.draw p) (funext ih)
  | ask x g ih => exact congrArg (Tree.ask x) (funext ih)
theorem skel_after (p : Prog Q R β) (k : β → Tree S Q R α) : (after p k).skel = p.bind fun b => (k b).skel := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x f ih => exact congrArg (Prog.ask x) (funext ih)

/-! ## Routines under a host that keeps its state -/
variable {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
theorem serve_map (g : α → β) (p : Prog Q R α) (s : σ) : (g <$> p).serve h s = (fun r => (g r.1, r.2)) <$> p.serve h s :=
  Law.serve_bind p _ s
/-- The host keeps its state while it serves f. -/
def Stays (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (f : Prog Q R β) : Prop :=
  ∀ s, f.serve h s = (·, s) <$> (Prod.fst <$> f.serve h s)
theorem stays_of_eq {f : Prog Q R β} (e : ∀ s, ∃ g : Prog Q' R' β, f.serve h s = (·, s) <$> g) : Stays h f := fun s => by
  obtain ⟨g, e⟩ := e s
  rw [e]; simp only [Functor.map_map]
theorem stays_plain {o : Q → Bool} {o' : Q' → Bool} {j k : ℕ} (a : Law.Pointwise o o' k h) {f : Prog Q R β}
    (u : Law.Plain o f j) : Stays h f := stays_of_eq fun s => let ⟨g, _, e⟩ := Law.Plain.serve a u s; ⟨g, e⟩
theorem stays_unit {h : (x : Q) → Unit → Prog Q' R' (R x × Unit)} (f : Prog Q R β) : Stays h f := fun s => by
  rw [Functor.map_map]; exact (id_map _).symm
theorem plain_map {o : Q → Bool} {j : ℕ} {f : Prog Q R α} (g : α → β) : Law.Plain o (g <$> f) j ↔ Law.Plain o f j := by
  induction f generalizing j with
  | ret a => exact Iff.rfl
  | draw p k ih => exact Iff.rfl
  | ask x k ih => exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun r => ih r
theorem plain_served {o : Q → Bool} {o' : Q' → Bool} {j k : ℕ} (a : Law.Pointwise o o' k h) {f : Prog Q R β}
    (u : Law.Plain o f j) (s : σ) : Law.Plain o' (Prod.fst <$> f.serve h s) (j * k) := by
  obtain ⟨g, hg, e⟩ := Law.Plain.serve a u s
  rw [e, plain_map, plain_map]; exact hg
theorem serve_each {n : ℕ} {F : Fin n → Prog Q R β} (hF : ∀ i, Stays h (F i)) (s : σ) :
    (each n F).serve h s = (·, s) <$> each n fun i => Prod.fst <$> (F i).serve h s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : ∀ a, ((each n fun i => F i.succ) >>= fun v => (pure (Fin.cons a v) : Prog Q R (Fin (n + 1) → β))).serve h s =
        (·, s) <$> ((each n fun i => Prod.fst <$> (F i.succ).serve h s) >>= fun v => pure (Fin.cons a v)) := fun a => by
      rw [bind_eq, Law.serve_bind, ih fun i => hF i.succ, ← bind_eq, bind_map_left, _root_.map_bind]; rfl
    simp only [each]
    rw [bind_eq, Law.serve_bind, _root_.map_bind]
    refine (congrArg (Prog.bind · _) (hF 0 s)).trans ?_
    rw [Law.map_bind]
    exact bind_congr fun a => e a
theorem serve_every {f : S.X → Prog Q R S.V} (hf : ∀ x, Stays h (f x)) (s : σ) :
    (every f).serve h s = (·, s) <$> every fun x => Prod.fst <$> (f x).serve h s := by
  unfold every
  rw [serve_map, serve_each fun n => hf _, Functor.map_map, Functor.map_map]

/-! ## Serving a shadow -/
/-- Each routine meets P on all branches, drawn or not. -/
def Tree.Every (P : Prog Q R S.V → Prop) : Tree S Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, (k b).Every P
  | .ask _ k => ∀ r, (k r).Every P
  | .act _ _ k => ∀ i, (k i).Every P
  | .layer _ f k => (∀ x, P (f x)) ∧ k.Every P
theorem every_true (t : Tree S Q R α) {P : Prog Q R S.V → Prop} (hP : ∀ f, P f) : t.Every P := by
  induction t with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ih
  | act m op k ih => exact ih
  | layer l f k ih => exact ⟨fun x => hP _, ih⟩
theorem serve_layer {l f} {k : Tree S Q R α} (hf : ∀ x, Stays h (f x)) (ψ) (s : σ) (fin : α × σ → Prog Q' R' β) :
    (((Tree.layer l f k).shadow ψ).serve h s).bind fin =
      (every fun x => Prod.fst <$> (f x).serve h s).bind fun v => ((k.shadow (shift l v ψ)).serve h s).bind fin := by
  rw [shadow_layer, Law.serve_bind, serve_every hf, Law.map_bind, Law.bind_assoc]
theorem shadow_serve_eq (fin : α → σ → Prog Q' R' β) {t : Tree S Q R α} (ht : t.Every (Stays h)) (ψ) (s : σ) :
    ((t.shadow ψ).serve h s).bind (fun r => fin r.1 r.2) = (t.serve h fin s).shadow ψ := by
  induction t generalizing ψ s with
  | ret a => exact ((shadow_after (fin a s) .ret ψ).trans (bind_ret _)).symm
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b (ht b) ψ s)
  | ask x k ih =>
    refine .trans ?_ (shadow_after (h x s) _ ψ).symm
    exact (Law.bind_assoc (h x s) _ _).trans (congrArg _ (funext fun r => ih r.1 (ht r.1) ψ r.2))
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun o => ih o (ht o) _ s)
  | layer l f k ih => exact (serve_layer ht.1 ψ s _).trans (congrArg _ (funext fun v => ih ht.2 _ s))
theorem shadow_serve (fin : α → σ → Prog Q' R' β) {t : Tree S Q R α} {o ok q d n} (ht : t.Caps o ok q d n)
    (hok : ∀ f, ok f → Stays h f) (ψ) (s : σ) :
    Alike (((t.shadow ψ).serve h s).bind fun r => fin r.1 r.2) ((t.serve h fin s).shadow ψ) := by
  induction t generalizing ψ s q d n with
  | ret a => rw [shadow_serve_eq fin (t := .ret a) trivial]
  | draw p k ih => exact Alike.draw p fun b hb => ih b (ht b hb) ψ s
  | ask x k ih =>
    have e := shadow_after (h x s) (fun r => (k r.1).serve h fin r.2) ψ
    refine (congrArg₂ Alike (Law.bind_assoc (h x s) _ _) e).mpr ?_
    exact Alike.bind_right _ fun r => ih r.1 (ht.2 r.1) ψ r.2
  | act m op k ih => exact Alike.draw _ fun o _ => ih o (ht.2 o) _ s
  | layer l f k ih =>
    rw [serve_layer fun x => hok _ (ht.1 x)]
    exact Alike.bind_right _ fun v => ih ht.2.2.2 _ s

/-! ## Counts -/
theorem Tree.Caps.mono {t : Tree S Q R α} {o ok ok' q d n q' d' n'} (ht : t.Caps o ok q d n) (hok : ∀ f, ok f → ok' f)
    (hq : q ≤ q') (hd : d ≤ d') (hn : n ≤ n') : t.Caps o ok' q' d' n' := by
  induction t generalizing q d n q' d' n' with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) hq hd hn
  | ask x k ih => exact ⟨ht.1.trans hn, fun r => ih r (ht.2 r) hq hd (Nat.sub_le_sub_right hn _)⟩
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) hq hd hn⟩
  | layer l f k ih => exact ⟨fun x => hok _ (ht.1 x), ht.2.1.trans hq, ht.2.2.1.trans hd,
      ih ht.2.2.2 (Nat.sub_le_sub_right hq _) (Nat.sub_le_sub_right hd _) hn⟩
/-- The count of classical calls may be dropped. -/
theorem Tree.Caps.unmark {t : Tree S Q R α} {o ok q d n} (ht : t.Caps o ok q d n) : t.Caps (fun _ => false) ok q d 0 := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb)
  | ask x k ih => exact ⟨le_rfl, fun r => ih r (ht.2 r)⟩
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
  | layer l f k ih => exact ⟨ht.1, ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
theorem caps_after {p : Prog Q R β} {k : β → Tree S Q R α} {o ok q d n} :
    (after p k).Caps o ok q d n ↔ Law.Spends o p n fun b m => (k b).Caps o ok q d m := by
  induction p generalizing n with
  | ret a => exact Iff.rfl
  | draw p f ih => exact forall₂_congr fun b _ => ih b
  | ask x f ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
theorem caps_after_none {p : Prog Q R β} {k : β → Tree S Q R α} {ok q d} (hk : ∀ b, (k b).Caps (fun _ => false) ok q d 0) :
    (after p k).Caps (fun _ => false) ok q d 0 :=
  caps_after.2 (Law.spends_of_calls (calls_none p) le_rfl fun b _ _ => (hk b).mono (fun _ e => e) le_rfl le_rfl (Nat.zero_le _))
/-- A served tree keeps the slots and layers, whatever the host does. -/
theorem caps_serve (fin : α → σ → Prog Q' R' β) {t : Tree S Q R α} {o ok ok' q d n} (ht : t.Caps o ok q d n)
    (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve h s)) (s : σ) : (t.serve h fin s).Caps (fun _ => false) ok' q d 0 := by
  induction t generalizing s q d n with
  | ret a => exact caps_after_none fun _ => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) s
  | ask x k ih => exact caps_after_none fun r => ih r.1 (ht.2 r.1) r.2
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f k ih => exact ⟨fun x => hok _ s (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
theorem caps_of_skel {t : Tree S Q R α} {o c ok q d m n} (ht : t.Caps o ok q d m) (hc : Law.Calls c t.skel n) :
    t.Caps c ok q d n := by
  induction t generalizing q d m n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) (hc b hb)
  | ask x k ih => exact ⟨hc.1, fun r => ih r (ht.2 r) (hc.2 r)⟩
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) (hc i (PMF.mem_support_uniformOfFintype i))⟩
  | layer l f k ih => exact ⟨ht.1, ht.2.1, ht.2.2.1, ih ht.2.2.2 hc⟩
theorem Tree.Caps.skel {t : Tree S Q R α} {o ok q d n} (ht : t.Caps o ok q d n) : Law.Calls o t.skel n := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb)
  | ask x k ih => exact ⟨ht.1, fun r => ih r (ht.2 r)⟩
  | act m op k ih => exact fun i _ => ih i (ht.2 i)
  | layer l f k ih => exact ih ht.2.2.2
end Quantum
