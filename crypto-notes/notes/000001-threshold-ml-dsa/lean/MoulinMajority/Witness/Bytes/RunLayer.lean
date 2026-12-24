import MoulinMajority.Proof.Combined.WatchOr
import MoulinMajority.Witness.Bytes.RunStep
open Common.Hop MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Shared.Games Common MoulinMajority.Approvals
open Common (Game)
open Common.Hop (Seen)

def Tabled {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (l l' : Seen V) : Prop := ∀ e ∈ l', e ∈ l ∨ e = ⟨e.1, g e.1⟩
theorem tabled_refl {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (l : Seen V) : Tabled g l l := fun _ m => .inl m
theorem tabled_trans {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {l l₁ l₂ : Seen V} (h₁ : Tabled g l l₁) (h₂ : Tabled g l₁ l₂) :
    Tabled g l l₂ := fun e m => (h₂ e m).elim (fun m₁ => h₁ e m₁) .inr

theorem wk_logged {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) (w : Z → Bool) :
    ∀ (p : Prog Z V β) (b : β), b ∈ (fixed g p).support → ∀ l : Seen V,
      ∃ l', (b, l') ∈ (fixed g (p.serve (logger w) l)).support ∧ Tabled g l l' := by
  intro p
  induction p with
  | ret a =>
    intro b hb l
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb
    exact ⟨l, (PMF.mem_support_pure_iff _ _).2 rfl, tabled_refl g l⟩
  | draw q k ih =>
    intro b hb l
    obtain ⟨c, hc, hb'⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
    obtain ⟨l', h, t⟩ := ih c b hb' l
    exact ⟨l', (PMF.mem_support_bind_iff _ _ _).2 ⟨c, hc, h⟩, t⟩
  | ask z k ih =>
    intro b hb l
    obtain ⟨l', h, t⟩ := ih (g z) b hb (if w z then ⟨z, g z⟩ :: l else l)
    refine ⟨l', h, tabled_trans (fun e m => ?_) t⟩
    split_ifs at m
    · rcases List.mem_cons.1 m with e' | e'
      · exact .inr (e' ▸ rfl)
      · exact .inl e'
    · exact .inl m
variable {G : Setup} (k : Kit G)

theorem wk_step {L : ℕ} {g : (z : (whole k L).Z) → (whole k L).V z} {x : Call G} {s : (flagOr k L).σ}
    {r : Reply x} {s' : (flagOr k L).σ} (h : (r, s') ∈ (fixed g (raise ((flagOr k L).host x s))).support)
    (l : Seen (flagOr k L).V) : ∃ l', Step (whole k L) g x (s, l) r (s', l') ∧ Tabled g l l' := by
  unfold Step
  show ∃ l', (r, s', l') ∈ (fixed g (raise (lower (if isOra x then
    (fun r => (r.1, r.2, l)) <$> raise ((flagOr k L).host x s) else
    (fun r => (r.1.1, r.1.2, r.2)) <$> (raise ((flagOr k L).host x s)).serve (logger fun _ => true) l)))).support ∧ _
  rw [raise_lower]
  split
  · exact ⟨l, by rw [fixed_map]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, h, rfl⟩, tabled_refl g l⟩
  · obtain ⟨l', h', t⟩ := wk_logged g (fun _ => true) _ _ h l
    exact ⟨l', by rw [fixed_map]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, h', rfl⟩, t⟩
abbrev gt := approvalLayer k fun o : End G => tested o.1
abbrev Gt (L : ℕ) := (z : (gt k).Z ⊕ (game k L).Z) → Two (gt k).V (game k L).V z
def BStep (L : ℕ) (g : Gt k L) (y : ByteMove G) (z : (game k L).σ) (r : y.Reply) (z' : (game k L).σ) : Prop :=
  (r, z') ∈ (fixed (fun w => (g (.inr w) : (game k L).V w)) (raise ((game k L).host y z))).support
def Walk (L : ℕ) (g : Gt k L) {β : Type} : Prog (ByteMove G) ByteMove.Reply β → (game k L).σ → β → (game k L).σ → Prop
  | .ret a, z, b, z' => b = a ∧ z' = z
  | .draw p f, z, b, z' => ∃ a ∈ p.support, Walk L g (f a) z b z'
  | .ask y f, z, b, z' => ∃ r z₁, BStep k L g y z r z₁ ∧ Walk L g (f r) z₁ b z'

theorem wk_right {Z Z₀ β : Type} {V : Z → Type} {V₀ : Z₀ → Type} (g : (z : Z₀ ⊕ Z) → Two V₀ V z) :
    ∀ p : Prog (Empty ⊕ Z) (Two Nothing V) β,
      fixed g (raise (right (V₀ := V₀) p)) = fixed (fun w => (g (.inr w) : V w)) (raise p) := by
  intro p
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg q.bind (funext ih)
  | ask y f ih =>
    rcases y with e | w
    · exact e.elim
    · exact ih _

def wkUp (y : ByteMove G) : Prog (ByteMove G ⊕ (gt k).Z) (Two (ByteMove.Reply (G := G)) (gt k).V) (ByteMove.Reply y) := .ask (.inl y) .ret
theorem wk_via {L : ℕ} (g : Gt k L) {β : Type} :
    ∀ (p : Prog (ByteMove G) ByteMove.Reply β) (z : (game k L).σ) (b : β) (z' : (game k L).σ), Walk k L g p z b z' →
      (b, z') ∈ (fixed g (raise ((p.via (wkUp k)).serve ((game k L).inner (gt k).V) z))).support := by
  intro p
  induction p with
  | ret a =>
    rintro z b z' ⟨rfl, rfl⟩
    exact (PMF.mem_support_pure_iff _ _).2 rfl
  | draw q f ih =>
    rintro z b z' ⟨a, ha, w⟩
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨a, ha, ih a z b z' w⟩
  | ask y f ih =>
    rintro z b z' ⟨r, z₁, st, w⟩
    have e : ((Prog.ask y f).via (wkUp k)).serve ((game k L).inner (gt k).V) z =
        right ((game k L).host y z) >>= fun u => ((f u.1).via (wkUp k)).serve ((game k L).inner (gt k).V) u.2 := rfl
    rw [e, raise_bind, fixed_bind, PMF.mem_support_bind_iff]
    refine ⟨(r, z₁), ?_, ih r z₁ b z' w⟩
    rw [wk_right]
    exact st
theorem wk_gate {L : ℕ} (g : Gt k L) {x : Call G} {d d' : Hosts G} {z z' : (game k L).σ} {r : Reply x}
    (h : Walk k L g (Approvals.answer k x d) z (r, d') z') :
    (r, (d', z')) ∈ (fixed g (raise ((flagOr k L).host x (d, z)))).support := by
  have e : (flagOr k L).host x (d, z) =
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((Approvals.answer k x d).via (wkUp k)).serve ((game k L).inner (gt k).V) z := rfl
  have h₂ : (r, d', z') ∈ (fixed g (raise ((fun r : (Reply x × Hosts G) × (game k L).σ => (r.1.1, r.1.2, r.2)) <$>
      ((Approvals.answer k x d).via (wkUp k)).serve ((game k L).inner (gt k).V) z))).support := by
    rw [raise_map, fixed_map]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨((r, d'), z'), wk_via k g _ z _ z' h, rfl⟩
  rw [e]
  exact h₂
theorem wk_walk {L : ℕ} {g : (z : (whole k L).Z) → (whole k L).V z} {x : Call G} {d d' : Hosts G}
    {z z' : (game k L).σ} {r : Reply x} (h : Walk k L g (Approvals.answer k x d) z (r, d') z') (l : Seen (flagOr k L).V) :
    ∃ l', Step (whole k L) g x ((d, z), l) r ((d', z'), l') ∧ Tabled g l l' :=
  wk_step k (wk_gate k g h) l
end MoulinMajority.OnBytes.Witness
