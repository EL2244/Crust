import Common.Hops.Proof.ToolsHold
import MoulinMajority.Proof.LinkMachBase
import MoulinMajority.WithoutKeyFile.Proof.Approvals.JoinCount
import MoulinMajority.WithoutKeyFile.Proof.Approvals.Plan
open Common.Hop MoulinMajority.Linking.Mch
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals.Join
open Classical Shared.Games Moulin.Proof Common
open Common (Layer Nothing Gains Sends onBelow)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β γ σ τ Q Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem path_bind {act : (x : Q) → σ → R x → σ → Prop} {p : Prog Q R β} {f : β → Prog Q R γ} {z c z'}
    (h : Path act (p >>= f) z c z') : ∃ b z₁, Path act p z b z₁ ∧ Path act (f b) z₁ c z' := by
  change Path act (p.bind f) z c z' at h
  induction p generalizing z with
  | ret a => exact ⟨a, z, ⟨rfl, rfl⟩, h⟩
  | draw q g ih => obtain ⟨a, h⟩ := h; obtain ⟨b, z₁, u, v⟩ := ih a h; exact ⟨b, z₁, ⟨a, u⟩, v⟩
  | ask x g ih => obtain ⟨y, z₀, w, h⟩ := h; obtain ⟨b, z₁, u, v⟩ := ih y h; exact ⟨b, z₁, ⟨y, z₀, w, u⟩, v⟩
theorem path_map {act : (x : Q) → σ → R x → σ → Prop} {p : Prog Q R β} {f : β → γ} {z c z'}
    (h : Path act (f <$> p) z c z') : ∃ b, Path act p z b z' ∧ c = f b := by
  obtain ⟨b, z₁, u, rfl, rfl⟩ := path_bind (f := fun b => pure (f b)) h
  exact ⟨b, u, rfl⟩
theorem path_serve {act : (x : Q') → τ → R' x → τ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R β} {s z b s' z'}
    (u : Path act (p.serve h s) z (b, s') z') :
    Path (fun x (z : σ × τ) y z' => Path act (h x z.1) z.2 (y, z'.1) z'.2) p (s, z) b (s', z') := by
  induction p generalizing s z with
  | ret a => obtain ⟨e, rfl⟩ := u; cases e; exact ⟨rfl, rfl⟩
  | draw q g ih => obtain ⟨a, u⟩ := u; exact ⟨a, ih a u⟩
  | ask x g ih => obtain ⟨r, z₁, v, u⟩ := path_bind u; exact ⟨r.1, (r.2, z₁), v, ih r.1 u⟩
theorem at_path {g : (z : Z) → V z} {act : (x : Q) → τ → R x → τ → Prop} {h : (x : Q) → σ → Prog Z V (R x × σ)} (π : σ → τ)
    (u : ∀ x s, At g (fun r => act x (π s) r.1 (π r.2)) (h x s)) (p : Prog Q R β) (s : σ) :
    At g (fun r => Path act p (π s) r.1 (π r.2)) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact at_pure ⟨rfl, rfl⟩
  | draw q f ih => exact at_draw fun b => (ih b s).mono fun _ v => ⟨b, v⟩
  | ask x f ih => exact at_bind (u x s) fun r v => (ih r.1 r.2).mono fun _ w => ⟨r.1, π r.2, v, w⟩
theorem reach_path {k : Kit G} {o h} {p : Prog (Call G) Reply β} {z b z'} (r : Reach k o h z) (u : Path (Takes k o h) p z b z') :
    Reach k o h z' := by
  induction p generalizing z with
  | ret a => exact u.2 ▸ r
  | draw q f ih => obtain ⟨a, u⟩ := u; exact ih a r u
  | ask x f ih => obtain ⟨y, z₁, v, u⟩ := u; exact ih y (r.step v) u

def Sure (P : β → Prop) : Prog Q R β → Prop
  | .ret a => P a | .draw p f => ∀ b ∈ p.support, Sure P (f b) | .ask _ f => ∀ y, Sure P (f y)
theorem sure_bind {P : β → Prop} {P' : γ → Prop} {p : Prog Q R β} {f : β → Prog Q R γ} (h : Sure P p) (u : ∀ b, P b → Sure P' (f b)) :
    Sure P' (p >>= f) := by
  show Sure P' (p.bind f)
  induction p with
  | ret a => exact u a h
  | draw q g ih => exact fun b m => ih b (h b m)
  | ask x g ih => exact fun y => ih y (h y)
theorem sure_of_leaves {P : β → Prop} {p : Prog Q R β} (h : Leaves P p) : Sure P p := by
  induction p with
  | ret a => exact h
  | draw q g ih => exact fun b _ => ih b (h b)
  | ask x g ih => exact fun y => ih y (h y)
theorem sure_true (p : Prog Q R β) : Sure (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q g ih => exact fun b _ => ih b
  | ask x g ih => exact ih
theorem sure_serve {P : β → Prop} {p : Prog Q R β} (u : Sure P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Sure (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact u
  | draw q g ih => exact fun b m => ih b (u b m) s
  | ask x g ih => exact sure_bind (sure_true (h x s)) fun r _ => ih r.1 (u r.1) r.2
theorem at_sure {g : (z : Z) → V z} {P : β → Prop} {p : Prog Z V β} (u : Sure P p) : At g P p := by
  induction p with
  | ret a => exact at_pure u
  | draw q f ih =>
    intro r m
    rw [fixed, PMF.mem_support_bind_iff] at m
    obtain ⟨b, v, m⟩ := m; exact ih b (u b v) r m
  | ask x f ih => exact ih _ (u _)

variable (k : Kit G) (out : α → D G (Bool × Win)) (A : (Party G → Bytes) → Prog (Call G) Reply α)
def told (a : α) (r : Option (Bool × Win) × Hosts G) : LayerOutput G α := (a, r.1.getD (false, .shareModQ 0 0), r.2)
theorem gate_run (pk) : (approvalLayer k out).run A pk = (A pk).serve (answer k) { pk := pk } >>= fun r => told r.1 <$> out r.1 r.2 := by
  refine Eq.trans (congrArg (aside _) ?_) (aside_via _ _)
  rw [Hop.via_bind, Hop.via_serve]; rfl
theorem answer_ora (x : Call G) (h : isOra x) (s : Hosts G) : Sure (fun r => r.2 = s) (answer k x s) := by
  rcases x with w | x
  · cases h
  · cases x
    case ora | fn => exact fun _ => rfl
    all_goals cases h
theorem seen_serve {p : Prog (Call G) Reply β} {M : ℕ} (u : Law.Calls (!isOra ·) p M) (s : Hosts G) :
    Sure (fun r => r.2.seen.length ≤ s.seen.length + 20 * M) (p.serve (answer k) s) := by
  induction p generalizing M s with
  | ret a => exact Nat.le_add_right ..
  | draw q f ih => exact fun b m => ih b (u b m) s
  | ask x f ih =>
    by_cases h : isOra x
    · have w (r) : Law.Calls (!isOra ·) (f r) M := by simpa [h] using u.2 r
      refine sure_bind (answer_ora k x h s) fun r e => e ▸ ih r.1 (w r.1) r.2
    · have l : 1 ≤ M := by simpa [h] using u.1
      have w (r) : Law.Calls (!isOra ·) (f r) (M - 1) := by simpa [h] using u.2 r
      refine sure_bind (sure_of_leaves (answer_cnt k x s).2.2) fun r e => ?_
      have := sure_bind (P' := fun y => y.2.seen.length ≤ s.seen.length + 20 * M) (f := pure) (ih r.1 (w r.1) r.2)
        fun y v => (show y.2.seen.length ≤ _ by omega)
      rwa [bind_pure] at this
theorem seen_run (small : Small out) {M : ℕ} (u : Sends isOra A M) (pk) :
    Sure (fun o => o.2.2.seen.length ≤ 32 * (M + 1)) ((approvalLayer k out).run A pk) := by
  rw [gate_run]
  refine sure_bind (seen_serve k (u pk) _) fun r e => sure_bind (sure_of_leaves (small r.1 r.2).2.2) fun y v => ?_
  show y.2.seen.length ≤ _
  simp only [List.length_nil] at e; omega
theorem calls_less {c c' : Q → Bool} {p : Prog Q R β} {n : ℕ} (h : Law.Calls c p n) (u : ∀ x, (c' x).toNat ≤ (c x).toNat) :
    Law.Calls c' p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b m => ih b (h b m)
  | ask x f ih => exact ⟨(u x).trans h.1, fun y => Law.calls_mono (ih y (h.2 y)) (by have := u x; omega)⟩
theorem calls_inl (c : Q → Bool) (p : Prog Q R β) (n : ℕ) (h : Law.Calls c p n) :
    Law.Calls (onBelow c) (p.via fun y => (.ask (.inl y) .ret : Prog (Q ⊕ Z) (Two R V) (R y))) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b n (h b hb)
  | ask y k ih => exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
theorem gate_steps (c : ByteMove G → Bool) (w : ℕ) (h : ∀ x s, Law.Calls c (answer k x s) w) (l : ∀ a s, Law.Calls c (out a s) w) :
    (approvalLayer k out).Steps isOra (onBelow c) (fun _ => True) w :=
  ⟨fun _ => trivial, fun x s _ _ => Law.calls_iff.1 (calls_inl c _ _ (h x s)),
    fun a s _ => calls_inl c _ _ (Law.calls_map.2 (l a s))⟩
theorem gate_profile : (approvalLayer k out).Profile isOra ByteMove.isOra id := by
  intro x s h
  rcases x with w | x
  · cases h
  · cases x
    case ora | fn => exact ⟨.ask (.inl _) .ret, rfl, fun n => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    all_goals cases h
theorem gate_counts (small : Small out) (v : Gains) (M : ℕ) (hv : v.Bounds isOra A) (hM : Sends isOra A M) :
    (v.under id (2 ^ 5 * (M + 2))).Bounds ByteMove.isOra ((approvalLayer k out).run A) ∧ Sends ByteMove.isOra ((approvalLayer k out).run A) (M + 2) := by
  have P := tools.passes _ _ _ _ _ _ _ _ (approvalLayer k out) isOra ByteMove.isOra id (gate_profile k out)
  have one (x : ByteMove G) : x.isOra.toNat ≤ true.toNat := Bool.toNat_le _
  refine ⟨P.1 ⟨{ pk := fun _ => [] }⟩ A v _ ((tools.owns _ _ _ _ _ _ _ _ (approvalLayer k out) isOra _ A M hM).1 _ _
    (gate_steps k out _ (2 ^ 5) (fun x s => Law.calls_mono (calls_less (answer_cnt k x s).1 one) (by norm_num))
      fun a s => calls_less (small a s).1 one)) hv, P.2.1 A _ ?_⟩
  have := (tools.owns _ _ _ _ _ _ _ _ (approvalLayer k out) isOra _ A M hM).1 _ _ (gate_steps k out (!ByteMove.isOra ·) 1
    (fun x s => (answer_cnt k x s).2.1) fun a s => Law.calls_mono (small a s).2.1 (Nat.zero_le _))
  rwa [one_mul] at this
end MoulinMajority.WithoutKeyFile.Approvals.Join
