import Refine.Aggregate.Proof.Ahead
import Refine.Flat.Proof.Game.Patch
import Refine.Flat.Statement.Object
/-! # From the game on the code to the game of a model -/
noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Classical Common _root_.Aggregate _root_.Aggregate.Form Refine.Aggregate
open Aggregate.Iop (Word)

variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} {Play : Type}
  (code : Sha → Play → Result (Option (List (Γ.PK × Bytes)))) (read : Play → F.Sub × F.proof.Pf)

/-- Under h the code returns, and it accepts only where the model accepts under G and T, with pairs that it asserts. -/
def Sound (h : Sha) (G : F.proof.In → F.proof.Out) (T : D.Table) : Prop := ∀ y, ∃ r, code h y = .ok r ∧ ∀ pairs ∈ r,
  (∀ lists, F.admitted T lists (read y).1) ∧ (∀ s, Accepts G (F.proof.verify (F.stmt T s (read y).1) (read y).2)) ∧
    ∀ e ∈ pairs, e ∈ F.asserts (read y).1

theorem hashedBy_eq {Q C V : Type} {A : Q → Type} (H : C → V) : hashedBy (A := A) H = withHash H :=
  funext fun c => by cases c <;> rfl

theorem unif_eq {α : Type} (i j : Fintype α) (k l : Nonempty α) : @unif α i k = @unif α j l := by
  rw [Subsingleton.elim i j]
theorem chance_le {α : Type} (l : PMF α) {p q : α → Aggregate.Closed Prop} (h : ∀ a, chance (p a) ≤ chance (q a)) :
    chance (sample l >>= p) ≤ chance (sample l >>= q) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [Env.law_sample_seq, Env.law_sample_seq, PMF.bind_apply, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right
    ((ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 (h a)) _

variable {code read}
theorem cells_le [Fintype F.proof.In] {sha : (F.proof.In → F.proof.Out) → D.Table → Sha}
    (h : ∀ G T, Sound code read (sha G T) G T) (A : OnCells F U Play) :
    onCells code sha A ≤ advantage (A.model read).machine := by
  refine le_trans (le_of_eq ?_) (played_below read (fun pk T _ => A pk T) (fun G pk T _ y v => ∀ r, code (sha G T) y = .ok r →
    ∃ pairs ∈ r, ∃ u, ∃ e ∈ pairs, e.1 = pk u ∧ u ∉ v.corrupt ∧ (u, e.2) ∉ v.signed) forging ?_)
  · refine Prog.Same.pr (.trans (.of_eq (congrArg₂ (· >>= ·) (congrArg sample (unif_eq _ _ _ _)) rfl))
      (.right _ fun G => ?_)) _
    refine (Prog.Same.sample_comm _ _ _).trans (.right _ fun keys => .right _ fun T => ?_)
    refine .trans (.of_eq ?_) (Prog.Same.sample_const _ _).symm
    rw [hashedBy_eq]
  · intro G pk T s y v hw
    obtain ⟨r, e, hr⟩ := h G T y
    obtain ⟨pairs, hp, u, x, hx, h1⟩ := hw r e
    obtain ⟨a, b, c⟩ := hr pairs hp
    exact ⟨a _, b s, fun ok hok => ⟨u, x, ⟨hok, a _⟩, c x hx, h1⟩⟩

/-! ## Adversaries that call SHA-512 -/

section
variable {In Q : Type} {R : Q → Type} (Φ : Framing In) (party : (c : F.Call U) → Prog Q R c.Answer)
  (ask : In → Prog Q R (ℕ → Word)) (r : Sha)
/-- The answers of a relay that has drawn r. -/
def answer : (c : F.Call U ⊕ Slice U8) → Prog Q R (Two Call.Answer (fun _ => Block) c)
  | .inl c => party c
  | .inr x => (Φ.source x).elim (pure (r x)) fun z => (Φ.block z · (r x)) <$> ask z.1

theorem relayed_eq [Fintype (Slice U8)] [Fintype Block] (A : OnBytes F U Play) (pk) : relayed read Φ party ask A pk =
    sample (unif Sha) >>= fun r => read <$> (A pk).via (answer Φ party ask r) := by
  unfold relayed
  refine congrArg _ (funext fun r => congrArg _ (congrArg (fun k => Prog.via k (A pk)) (funext fun c => ?_)))
  cases c <;> rfl

theorem answer_via {Q' : Type} {R' : Q' → Type} (k : (x : Q) → Prog Q' R' (R x)) (c) :
    (answer Φ party ask r c).via k = answer Φ (fun c => (party c).via k) (fun z => (ask z).via k) r c := by
  rcases c with c | x
  · rfl
  · show Prog.via _ ((Φ.source x).elim _ _) = (Φ.source x).elim _ _
    cases Φ.source x with
    | none => rfl
    | some z => exact via_map _ _ _
theorem relayed_via [Fintype (Slice U8)] [Fintype Block] {Q' : Type} {R' : Q' → Type} (k : (x : Q) → Prog Q' R' (R x))
    (A : OnBytes F U Play) (pk) : (relayed read Φ party ask A pk).via k =
      relayed read Φ (fun c => (party c).via k) (fun z => (ask z).via k) A pk := by
  rw [relayed_eq, relayed_eq]
  refine congrArg (Prog.draw _) (funext fun r => (via_map _ _ _).trans (congrArg _ ((via_via _ _ _).trans ?_)))
  exact congrArg (fun h => Prog.via h (A pk)) (funext fun c => answer_via Φ party ask r k c)
theorem answer_pure (H : In → ℕ → Word) :
    answer Φ (fun c : F.Call U => call c) (fun z => pure (H z)) r = hashedBy (Φ.patch H r) := funext fun c => by
  rcases c with c | x
  · rfl
  · show (Φ.source x).elim _ _ = pure (Φ.patch H r x)
    unfold Framing.patch
    cases Φ.source x <;> rfl

theorem calls_bind {α β : Type} {m : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {a n : ℕ} (hp : p.Calls m a)
    (ha : a ≤ n) (hf : ∀ x, (f x).Calls m (n - a)) : (p.bind f).Calls m n := by
  induction p generalizing a n with
  | ret x => exact (hf x).mono (Nat.sub_le _ _)
  | draw l k ih => exact fun y => ih y (hp y) ha hf
  | ask x k ih =>
    have := hp.1
    exact ⟨by omega, fun y => ih y (hp.2 y) (by omega) fun z => (hf z).mono (by omega)⟩
theorem answer_calls {α : Type} {m : Q → Bool} (hp : ∀ c, (party c).Calls m 0) (ha : ∀ z, (ask z).Calls m 1)
    {p : Prog (F.Call U ⊕ Slice U8) (Two Call.Answer fun _ => Block) α} {n : ℕ} (h : p.Calls (·.isRight) n) :
    (p.via (answer Φ party ask r)).Calls m n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun a => ih a (h a)
  | ask c k ih =>
    rcases c with c | x
    · exact calls_bind (hp c) (Nat.zero_le _) fun a => ih a (h.2 a)
    · refine calls_bind (a := 1) ?_ h.1 fun a => ih a (h.2 a)
      show Prog.Calls _ ((Φ.source x).elim _ _) 1
      cases Φ.source x with
      | none => trivial
      | some z => exact (ha z.1).map
theorem relayed_calls [Fintype (Slice U8)] [Fintype Block] {m : Q → Bool} (hp : ∀ c, (party c).Calls m 0)
    (ha : ∀ z, (ask z).Calls m 1) {A : OnBytes F U Play} {pk n} (h : (A pk).Calls (·.isRight) n) :
    (relayed read Φ party ask A pk).Calls m n := by
  rw [relayed_eq]
  exact fun r => (answer_calls Φ party ask r hp ha h).map
theorem leaves_map {α β : Type} {P : β → Prop} (f : α → β) (h : ∀ a, P (f a)) (p : Prog Q R α) : Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem relayed_leaves [Fintype (Slice U8)] [Fintype Block] {P : F.Sub × F.proof.Pf → Prop} (h : ∀ y, P (read y))
    (A : OnBytes F U Play) (pk) : Leaves P (relayed read Φ party ask A pk) := by
  rw [relayed_eq]
  exact fun r => leaves_map read h _
end

/-- The game on bytes, where frames of Φ are answered by ask, which gives the words H under the model's hash and table. -/
theorem bytes_le [Fintype (Slice U8)] [Fintype Block] [Fintype F.proof.In] {In : Type} (Φ : Framing In)
    (ask : D.Table → In → Prog (F.Call U ⊕ F.proof.In) (Two Call.Answer fun _ => F.proof.Out) (ℕ → Word))
    (H : (F.proof.In → F.proof.Out) → D.Table → In → ℕ → Word) (hask : ∀ G T z, (ask T z).via (hashedBy G) = pure (H G T z))
    {sha : Sha → Sha} (hu : ∀ k : Sha → Aggregate.Closed Prop, (sample (unif (F.proof.In → F.proof.Out)) >>= fun G =>
      sample (unif D.Table) >>= fun T => sample (unif Sha) >>= fun r => k (Φ.patch (H G T) r)).Same
        (sample (unif Sha) >>= fun h => k (sha h)))
    (h : ∀ G T r, Sound code read (Φ.patch (H G T) r) G T) (A : OnBytes F U Play) (M : F.Adversary U)
    (hM : ∀ pk T s, M pk T s = relayed read Φ (fun c => call (Sum.inl c)) (ask T) A pk) :
    onBytes code sha A ≤ advantage M.machine := by
  let B (r : Sha) : OnCells F U Play := fun pk T => (A pk).via (answer Φ (fun c => call (Sum.inl c)) (ask T) r)
  obtain rfl : M = fun pk T s => sample (unif Sha) >>= fun r => (B r).model read pk T s := by
    funext pk T s
    rw [hM, relayed_eq]
    rfl
  refine le_of_le_of_eq ?_ (ending_draw (F := F) forging (unif Sha) fun r => (B r).model read).symm
  refine le_trans (le_of_eq ?_) (chance_le (unif Sha) fun r => cells_le (sha := fun G T => Φ.patch (H G T) r)
    (fun G T => h G T r) (B r))
  have e (r G T pk) : (B r pk T).via (hashedBy G) = (A pk).via (hashedBy (Φ.patch (H G T) r)) := by
    rw [via_via, ← answer_pure]
    congr 1; funext c
    rw [answer_via, funext (hask G T)]
    rfl
  unfold onBytes
  simp only [e]
  refine Prog.Same.pr ((hu fun h => contest (code h) fun pk => (A pk).via (hashedBy h)).symm.trans ?_) _
  exact (Prog.Same.right _ fun G => Prog.Same.sample_swap _ _ _).trans (Prog.Same.sample_swap _ _ _)

end Refine.Flat
