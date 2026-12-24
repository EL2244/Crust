import Quantum.Proof.BridgeTag
import Quantum.Proof.BaseServe
import Quantum.Proof.Prune
import Common.OracleGames.Proof.AlikeLaw
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # The proof of Bridge

For fixed side tables the adversary's tree is closed under the relay, with the bit of a message on each call. Then it is
pruned, and the bit is dropped. -/
noncomputable section
namespace Quantum.Tagged
open Classical Function Common MeasureTheory
open scoped ENNReal
variable {Q G α : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

/-- Drops the bit from each call of a tree. -/
def untagTree : Tree S (G × Bool) (Bit RG) α → Tree S G RG α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => untagTree (k b)
  | .ask x k => .ask x.1 fun r => untagTree (k r)
  | .act m op k => .act m op fun i => untagTree (k i)
  | .layer l f k => .layer l (fun x => untag (f x)) (untagTree k)
theorem untag_each {β : Type} (n : ℕ) (f : Fin n → Prog (G × Bool) (Bit RG) β) :
    untag (each n f) = each n fun i => untag (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change untag ((f 0).bind fun a => (each n fun i => f i.succ).bind fun u => .ret (Fin.cons a u : Fin (n + 1) → β)) =
      (untag (f 0)).bind fun a => (each n fun i => untag (f i.succ)).bind fun u => .ret (Fin.cons a u : Fin (n + 1) → β)
    rw [untag_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [untag_bind, ih]; rfl
theorem shadow_untagTree (t : Tree S (G × Bool) (Bit RG) α) (ψ) : (untagTree t).shadow ψ = untag (t.shadow ψ) := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b ψ)
  | ask x k ih => exact congrArg (Prog.ask x.1) (funext fun r => ih r ψ)
  | act m op k ih => exact congrArg _ (funext fun o => ih o _)
  | layer l f k ih =>
    change (every fun x => untag (f x)).bind (fun v => (untagTree k).shadow (shift l v ψ)) =
      untag ((every f).bind fun v => k.shadow (shift l v ψ))
    have e : untag (every f) = every fun x => untag (f x) := by
      unfold every
      rw [Law.map_eq, Law.map_eq, untag_bind, untag_each]; rfl
    rw [untag_bind, e]
    exact congrArg _ (funext fun v => ih _)
theorem skel_untagTree (t : Tree S (G × Bool) (Bit RG) α) : (untagTree t).skel = untag t.skel := by
  induction t with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x.1) (funext ih)
  | act m op k ih => exact congrArg _ (funext ih)
  | layer l f k ih => exact ih
theorem caps_untagTree {t : Tree S (G × Bool) (Bit RG) α} {o ok ok' q d n} (ht : t.Caps o ok q d n)
    (hok : ∀ f, ok f → ok' (untag f)) : (untagTree t).Caps (fun _ => false) ok' q d 0 := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb)
  | ask x k ih => exact ⟨le_rfl, fun r => ih r (ht.2 r)⟩
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
  | layer l f k ih => exact ⟨fun x => hok _ (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
/-- A count of calls that a does not mark passes along paths. -/
theorem calls_of_paths {a c : Q → Bool} {p' p : Prog Q R α} {n : ℕ} (h : Paths a p' p) (hc : ∀ x, c x → ¬ a x)
    (hp : Law.Calls c p n) : Law.Calls c p' n := by
  refine (walkCalls _ _ _ c p' n).2 fun l e w => ?_
  obtain ⟨l', w', e'⟩ := h l e w
  have key (l : List ((x : Q) × R x)) : l.filter (fun y => c y.1) = (l.filter fun y => !a y.1).filter fun y => c y.1 := by
    rw [List.filter_filter]
    refine List.filter_congr fun y _ => ?_
    have := hc y.1; revert this; cases c y.1 <;> cases a y.1 <;> simp
  rw [key l, e', ← key l']
  exact (walkCalls _ _ _ c p n).1 hp l' e w'

variable (W : Relay R RG) (o : Q → Bool) (v : (z : W.Z) → W.V z)
/-- The adversary's tree under the relay, on the side tables v. -/
def closed : Tree S Q R α → W.σ → Tree S (G × Bool) (Bit RG) α
  | .ret a, _ => .ret a
  | .draw p k, s => .draw p fun b => closed (k b) s
  | .ask x k, s => after (tag (!o x) (fixSide v (W.answer x s))) fun r => closed (k r.1) r.2
  | .act m op k, s => .act m op fun i => closed (k i) s
  | .layer l f k, s => .layer l (fun x => tag false (served W v (f x) s)) (closed k s)
variable {W o} {a : G → Bool} {k : ℕ} (hW : Law.Pointwise o (Sum.elim a fun _ => true) k W.answer)
  {ok : Prog Q R S.V → Prop} (hok : ∀ f, ok f → ∃ j, Law.Plain o f j)
include hW
theorem caps_closed {t : Tree S Q R α} {q d h : ℕ} (ht : t.Caps o ok q d h) (s : W.σ) :
    (closed W o v t s).Caps (fun y => !y.2) (fun f' => ∃ f s, ok f ∧ f' = tag false (served W v f s)) q d (k * h) := by
  induction t generalizing q d h s with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (ht b hb) s
  | ask x f ih =>
    refine caps_after.2 ?_
    cases hx : o x with
    | false =>
      refine Law.spends_of_calls (calls_tag_true _) (Nat.zero_le _) fun r m hm => ?_
      exact (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl
        ((Nat.mul_le_mul_left k (Nat.sub_le ..)).trans (by simpa using hm))
    | true =>
      obtain ⟨g, pl, e⟩ := hW x s hx
      have h1 : 1 ≤ h := by simpa [hx] using ht.1
      have c : Law.Calls (fun y : G × Bool => !y.2) (tag (!true) (fixSide v (W.answer x s))) k := by
        rw [e, Law.map_eq, fixSide_bind, tag_bind]
        exact Law.calls_map.2 ((plain_tag (plain_fixSide v pl)).calls_any _)
      refine Law.spends_of_calls c (Nat.le_mul_of_pos_right k h1) fun r m hm => ?_
      refine (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl (le_trans ?_ hm)
      rw [hx, Nat.mul_sub]; simp
  | act m op f ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f t ih => exact ⟨fun x => ⟨f x, s, ht.1 x, rfl⟩, ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
include hok
theorem shadow_closed {t : Tree S Q R α} {q d h : ℕ} (ht : t.Caps o ok q d h) (ψ) (s : W.σ) :
    Alike ((closed W o v t s).shadow ψ) (marks W o v (t.shadow ψ) s) := by
  induction t generalizing q d h ψ s with
  | ret a => exact .ret a
  | draw p f ih => exact .draw p fun b hb => ih b (ht b hb) ψ s
  | ask x f ih =>
    rw [closed, shadow_after]
    exact .bind_right _ fun r => ih r.1 (ht.2 r.1) ψ r.2
  | act m op f ih => exact .draw _ fun i _ => ih i (ht.2 i) _ s
  | layer l f t ih =>
    change Alike ((every fun x => tag false (served W v (f x) s)).bind (fun u => (closed W o v t s).shadow (shift l u ψ)))
      (marks W o v ((every f).bind fun u => t.shadow (shift l u ψ)) s)
    unfold every
    rw [Law.map_bind, Law.map_bind, marks_each v hW _ fun i => hok _ (ht.1 _)]
    exact .bind_right _ fun u => ih ht.2.2.2 _ s
omit hW hok
theorem walk_draw {β : Type} {p : PMF β} {f : β → Prog Q R α} {l e} :
    Walk (.draw p f) l e ↔ ∃ b ∈ p.support, Walk (f b) l e := by
  refine ⟨fun w => ?_, fun ⟨b, hb, w⟩ => .draw _ _ b _ _ hb w⟩
  cases w with
  | stop => obtain ⟨b, hb⟩ := p.support_nonempty; exact ⟨b, hb, .stop _⟩
  | draw _ _ b _ _ hb w => exact ⟨b, hb, w⟩
/-- Programs that are alike have the same paths. -/
theorem walk_alike {p p' : Prog Q R α} (h : Alike p p') {l e} : Walk p l e ↔ Walk p' l e := by
  induction h generalizing l e with
  | ret a => rfl
  | ask x _ ih =>
    constructor <;> intro w <;> cases w
    exacts [.stop _, .wait _ _, .ask _ _ _ _ _ ((ih _).1 ‹_›), .stop _, .wait _ _, .ask _ _ _ _ _ ((ih _).2 ‹_›)]
  | map q f _ ih =>
    simp only [walk_draw, PMF.mem_support_map_iff]
    exact ⟨fun ⟨b, hb, w⟩ => ⟨_, ⟨b, hb, rfl⟩, (ih b hb).1 w⟩, fun ⟨_, ⟨b, hb, rfl⟩, w⟩ => ⟨b, hb, (ih b hb).2 w⟩⟩
  | sure b k => simp [walk_draw]
  | split q f k =>
    simp only [walk_draw, PMF.mem_support_bind_iff]
    exact ⟨fun ⟨c, ⟨b, hb, hc⟩, w⟩ => ⟨b, hb, c, hc, w⟩, fun ⟨b, hb, c, hc, w⟩ => ⟨c, ⟨b, hb, hc⟩, w⟩⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
end Quantum.Tagged

namespace Quantum
open Classical Function Common MeasureTheory Tagged
theorem bridge : Bridge := by
  intro Q G α R RG _ A W o a ok k q d h hW hA hok
  obtain ⟨Ω, mΩ, μ, prob, val, hval, hmean⟩ := sideMean W.Z W.V W.ν
  have caps (g : Ω) := caps_closed (val g) hW (hA.2 ()) W.start
  have cut (g : Ω) := prune _ _ _ A.S (closed W o (val g) (A.tree ()) W.start) A.start (fun y => a y.1 && !y.2)
    ⟨_, _, _, _, _, caps g, by
      rintro _ ⟨f, s, hf, rfl⟩
      obtain ⟨j, pl⟩ := hok f hf
      exact ⟨_, plain_tag (Tagged.plain_served (val g) hW pl s)⟩⟩
  choose T keeps paths alike using cut
  -- The branches of T g follow paths of the marked relay's run.
  have follow (g : Ω) : Paths (fun y : G × Bool => a y.1 && !y.2) (T g).skel ((W.marked o).run (A.shadow ())) := by
    intro l e w
    obtain ⟨l', w', e'⟩ := paths g l e w
    have w₁ := (walk_alike (shadow_closed (val g) hW hok (hA.2 ()) A.start W.start)).1 w'
    rw [marks_eq] at w₁
    exact ⟨l', sideWalk.1 _ _ _ _ _ W.ν _ _ _ _ (hval g) w₁, e'⟩
  refine ⟨Ω, mΩ, μ, prob, fun g => untagTree (T g), fun g => ⟨?_, ?_, ?_⟩, fun σ host s φ => ?_⟩
  · refine caps_untagTree (keeps g _ _ _ _ _ (caps g)) ?_
    rintro _ ⟨f, s, hf, rfl⟩
    exact ⟨f, s, val g, hf, untag_tag _ _⟩
  · intro l e w
    rw [skel_untagTree] at w
    obtain ⟨l₁, e₁, w₁, rfl, rfl⟩ := walk_of_untag w
    obtain ⟨l₂, w₂, e₂⟩ := follow g l₁ e₁ w₁
    refine ⟨l₂.map drop, untag_run W o (A.shadow ()) ▸ walk_untag w₂, ?_⟩
    have key (l : List ((x : G × Bool) × Bit RG x)) : (l.map drop).filter (fun y => !a y.1) =
        ((l.filter fun y => !(a y.1.1 && !y.1.2)).filter fun y => !a y.1.1).map drop := by
      rw [List.filter_map, List.filter_filter]
      refine congrArg _ (List.filter_congr fun y _ => ?_)
      simp only [Function.comp, drop]
      cases a y.1.1 <;> simp
    rw [key, key, e₂]
  · intro c n fit
    rw [skel_untagTree]
    refine calls_untag (calls_add (c₁ := fun y => c y.1 && y.2) (c₂ := fun y => !y.2) (fun y hy => ?_)
      (calls_of_paths (follow g) (fun y hy => ?_) fit.2) (keeps g _ _ _ _ _ (caps g)).skel)
    · revert hy; cases c y.1 <;> cases y.2 <;> simp
    · revert hy; cases c y.1 <;> cases y.2 <;> simp
  · have e (g : Ω) : mean host ((untagTree (T g)).shadow A.start) s φ =
        mean host (fixSide (val g) (Prod.fst <$> (A.shadow ()).serve W.answer W.start)) s φ := by
      unfold mean
      rw [shadow_untagTree, lawWith_untag, ((alike g).trans
        (shadow_closed (val g) hW hok (hA.2 ()) A.start W.start)).lawWith_eq, ← lawWith_untag, untag_marks]
      rfl
    simp only [e]
    exact hmean _ _ _ _ _ host s φ
end Quantum
