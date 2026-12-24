import Common.Hops.Proof.On
import MoulinHelped.Proof.CallSteps
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open Moulin.Engine (nth)
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α β : Type} (k : Kit G)

abbrev Flagged (G : Setup) := Mach G × Bool
def hostW (x : Vault G) (τ : Flagged G) : Mc (x.Reply × Flagged G) :=
  (fun r => (r.1, r.2, τ.2 || decide (¬ Quiet (sh τ.1) (sh r.2)))) <$> hostM k x τ.1
def firstW : Mc ((Party G → Bytes) × Flagged G) := (fun r => (r.1, r.2, false)) <$> firstM k
def keyRead (key : KeyInfo) : Mc (Bytes × Bytes) := let T := ofQ (nth key.t)
  .ask (.inl (.a key.rho)) fun A =>
    .ask (.inr (.pub (.hash (encode [label "image", pack [(true, 1536)] (ofQ (nth (Mat.app A fun n => (T n).2)))])))) fun y =>
      let x := encode [label "key", List.ofFn key.rho, pack [(true, 1536)] T, List.ofFn (n := 64) y]
      .ask (.inr (.pub (.hash x))) fun y' => .ret (x, List.ofFn (n := 64) y')
def lastW (fin : Account G → Bytes × Bytes → Flagged G → Prop) (a : Account G) (τ : Flagged G) : Mc Bool :=
  (fun r => decide (fin a r τ)) <$> keyRead a.1.1
def machW (fin : Account G → Bytes × Bytes → Flagged G → Prop) : Game (Party G → Bytes) (Vault.Reply (G := G)) (Account G) :=
  .on (laws Ora.law Cell.law) (firstW k) (hostW k) (lastW fin)
theorem fixed_lastW (g : Fix') (fin : Account G → Bytes × Bytes → Flagged G → Prop) (a τ) : fixed g (lastW fin a τ) =
    .pure (decide (fin a (encode (label "key" :: keyInput g a.1.1), hashOf g "key" (keyInput g a.1.1)) τ)) := rfl
theorem machW_split {f f₁ f₂ : Account G → Bytes × Bytes → Flagged G → Prop} (h : ∀ a r τ, f a r τ → f₁ a r τ ∨ f₂ a r τ)
    (B : Linking.Above G (Account G)) : (machW k f).chance B ≤ (machW k f₁).chance B + (machW k f₂).chance B := by
  have e (f : Account G → Bytes × Bytes → Flagged G → Prop) : machW k f = { machW k f₁ with
      last := fun a τ => (fun y : Account G × (Bytes × Bytes) × Flagged G => decide (f y.1 y.2.1 y.2.2)) <$>
        lower ((a, ·, τ) <$> keyRead a.1.1) } := rfl
  have := splits _ _ _ _ (machW k f₁) B _ (fun a τ => lower ((a, ·, τ) <$> keyRead a.1.1))
    (fun y => decide (f y.1 y.2.1 y.2.2)) (fun y => decide (f₁ y.1 y.2.1 y.2.2)) (fun y => decide (f₂ y.1 y.2.1 y.2.2))
    (fun y hy => by simpa using h _ _ _ (by simpa using hy))
  rw [e f, e f₂]; nth_rewrite 2 [e f₁]; exact this
variable (L : Account G → State G → Bool) (F : Bool → Mach G → Prop) (B : Linking.Above G (Account G))
theorem to_machW : (mach k (fun a s => pure (L a s)) F).chance B ≤ (machW k fun a _ τ => F (L a (lt τ.1)) τ.1).chance B := by
  rw [mach_eq]
  refine on_le _ (fun _ s t => t.1 = s) (fun g F F' h => ?_) (fun g x s t F F' r h => ?_) (fun g a s t r => ?_) B
  · rw [firstW, fixed_map, avg_map]; exact avg_le_avg fun r _ => h _ _ _ rfl
  · subst r; rw [hostW, fixed_map, avg_map]; exact avg_le_avg fun r _ => h _ _ _ rfl
  · subst r; exact le_rfl
theorem of_machW : (machW k fun a _ τ => F (L a (lt τ.1)) τ.1).chance B ≤ (mach k (fun a s => pure (L a s)) F).chance B := by
  rw [mach_eq]
  refine on_le _ (fun _ t s => t.1 = s) (fun g F F' h => ?_) (fun g x t s F F' r h => ?_) (fun g a t s r => ?_) B
  · rw [firstW, fixed_map, avg_map]; exact avg_le_avg fun r _ => h _ _ _ rfl
  · subst r; rw [hostW, fixed_map, avg_map]; exact avg_le_avg fun r _ => h _ _ _ rfl
  · subst r; exact le_rfl

variable (g : Fix')
def Lost (τ : Flagged G) : Prop := τ.2 = true ∨ Excused (view τ.1)
theorem excused_stays {x : Vault G} {σ σ' : Mach G} {y} (h : Does k g x σ y σ') (e : Excused σ) : Excused σ' := by
  obtain ⟨u1, -, u3⟩ := low_grows k g h
  rcases e with e | ⟨a, ma, b, mb, e⟩ | e
  · exact .inl fun n => e (u3.elim (· ▸ n) fun u => n.sublist u.2.2.sublist)
  · exact .inr (.inl ⟨a, u1 ma, b, u1 mb, e⟩)
  · exact .inr (.inr (h.2 ▸ hit_stays _ _ _ _ _ e))
theorem at_draw' {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {P : α → Prop} {p : PMF β} {f : β → Prog Z V α}
    (h : ∀ b ∈ p.support, At g P (f b)) : At g P (.draw p f) := fun r m => by
  rw [fixed, PMF.mem_support_bind_iff] at m
  obtain ⟨b, u, m⟩ := m; exact h b u r m
theorem at_hostW (ok : k.Ok) (x : Vault G) (τ : Flagged G) :
    At g (fun r => (Lost τ → Lost r.2) ∧ (Lost r.2 ∨ Step k g x τ.1 r.1 r.2.1)) (hostW k x τ) := at_map fun r m => by
  refine ⟨fun e => e.imp (fun e => by simp [e]) (excused_stays k g (does k g ok x τ.1 r m)), ?_⟩
  by_cases q : Quiet (sh τ.1) (sh r.2)
  · by_cases e : Excused (view r.2)
    exacts [.inl (.inr e), .inr ⟨m, q, e⟩]
  · exact .inl (.inl (by simp [q]))
theorem at_lost (ok : k.Ok) (p : Prog (Vault G) Vault.Reply β) (τ : Flagged G) (e : Lost τ) :
    At g (fun r => Lost r.2) (p.serve (hostW k) τ) := by
  induction p generalizing τ with
  | ret a => exact at_pure e
  | draw p f ih => exact at_draw fun b => ih b τ e
  | ask x f ih => exact at_bind (at_hostW k g ok x τ) fun r h => ih r.1 r.2 (h.1 e)
theorem at_path (ok : k.Ok) (p : Prog (Vault G) Vault.Reply β) (τ : Flagged G) :
    At g (fun r => Lost r.2 ∨ Path k g p τ.1 r.1 r.2.1) (p.serve (hostW k) τ) := by
  induction p generalizing τ with
  | ret a => exact at_pure (.inr ⟨rfl, rfl⟩)
  | draw p f ih => exact at_draw' fun b u => (ih b τ).mono fun r h => h.imp_right fun h => ⟨b, u, h⟩
  | ask x f ih =>
    refine at_bind (at_hostW k g ok x τ) fun r h => ?_
    rcases h.2 with e | e
    exacts [(at_lost k g ok _ _ e).mono fun _ => .inl, (ih r.1 r.2).mono fun r' h' => h'.imp_right fun h' => ⟨r.1, r.2.1, e, h'⟩]
end MoulinHelped.ByteBlame.Road
