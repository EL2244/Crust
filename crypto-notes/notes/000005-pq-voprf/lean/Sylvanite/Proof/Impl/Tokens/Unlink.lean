import Sylvanite.Spec.Code.Tokens.Unlink
import Sylvanite.Proof.Impl.Tokens.IdealTie
import Sylvanite.Proof.Math.Tokens.IdealHop
import Sylvanite.Proof.Impl.Tokens.Machine
import Sylvanite.Proof.Math.Tokens.Tie
import Sylvanite.Proof.Math.Tokens.VaultFn
import Sylvanite.Proof.Math.Tokens.VaultMain
/-! Unlinkability of tokens from request privacy and verifiability. -/
open Aeneas Aeneas.Std ENNReal
namespace Sylvanite.Impl.Tok.Un
open Sylvanite.Tok Sylvanite.Tok.Client Cl Final Final.Model Final.Scheme Vault

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

noncomputable def toPrivR (k : Kind) (lim : ℕ∞) (b : Bool) (A : M.Adv UQ (UQ.Ans Leak) Bool) :
    M.Adv (Cli Sides) (Cli.Ans Leak) Bool := toPriv S lim b (opened k A)

theorem refined : Refined :=
  ⟨config_ok_spec, fun c m op f o now h => WP.spec_mono (start_spec c h m op f o now) fun _ x => x,
    fun c m a ev h i => step_spec c h m a ev i⟩

/-! ### Queries of the reductions -/

def wStep : UQ → ℕ | .step .. => 1 | _ => 0
/-- The tokens shown. -/
def wShow : UQ → ℕ | .reveal _ => 1 | .pair .. => 2 | _ => 0

def mStep : Pub.MQ L → ℕ | .step .. => 1 | _ => 0
def mShow : Pub.MQ L → ℕ | .reveal _ => 1 | .pair .. => 2 | _ => 0

variable {A : M.Adv UQ (UQ.Ans Leak) Bool} {n m t c : ℕ}

theorem cost_trans {w : (M.E ⊕ Q) ⊕ Pub.MQ L → ℕ} {v : UQ → ℕ} (h1 : ∀ c i, w (.inr (.new c i)) = 0)
    (h2 : ∀ a b c d e, w (.inr (.start a b c d e)) = 0) (h3 : ∀ n e e' f, w (.inr (.step n e' f)) ≤ v (.step n e f))
    (h4 : ∀ j, w (.inr (.reveal j)) ≤ v (.reveal j)) (h5 : ∀ j j', w (.inr (.pair j j')) ≤ v (.pair j j')) (q u) :
    (trans (M := M) (Leak := Leak) q u).Cost w (v q) := by
  cases q <;> simp only [trans]
  · split
    · exact ((Comp.Cost.ask ..).mono (by simp [h1])).map _
    · exact .pure ..
  · exact ((Comp.Cost.ask ..).mono (by simp [h2])).map _
  · exact ((Comp.Cost.ask ..).mono (h3 ..)).map _
  · exact ((Comp.Cost.ask ..).mono (h4 ..)).map _
  · exact ((Comp.Cost.ask ..).mono (h5 ..)).map _

theorem toModel_hashes (h : Model.Hashes A n) : Model.Hashes (toModel A) n :=
  (Hashes.wrap (w := fun _ => 0) (cost_trans (by simp) (by simp) (by simp) (by simp) (by simp)) h (Calls.zero A) ()).map _
theorem toModel_steps (h : Calls A wStep n) : Calls (toModel A) mStep n :=
  (Calls.wrap (cost_trans (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl)
    fun _ _ => le_rfl) h ()).map _
theorem toModel_shows (h : Calls A wShow n) : Calls (toModel A) mShow n :=
  (Calls.wrap (cost_trans (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl)
    fun _ _ => le_rfl) h ()).map _

/-- A step makes one call of the vault at most. -/
theorem cost_perform {w : (M.E ⊕ Q) ⊕ VQ → ℕ} {a : ℕ}
    (h1 : ∀ f d r, w (.inr (.load f d r)) ≤ a) (h2 : ∀ m, w (.inr (.alloc m)) ≤ a)
    (h3 : ∀ k t x, w (.inr (.start k t x)) ≤ a) (h4 : ∀ j r, w (.inr (.finish j r)) ≤ a) (U s o ev f x) :
    (Pub.performH (M := M) (Leak := Leak) (pd := pd) U s o ev f x).Cost w a := by
  cases x <;> simp only [Pub.performH] <;> try exact .pure ..
  · split
    · exact .pure ..
    · exact ((Comp.Cost.ask ..).mono (h2 _)).map _
  · exact ((Comp.Cost.ask ..).mono (h1 ..)).bind (m := 0) fun _ => .pure ..
  · exact ((Comp.Cost.ask ..).mono (h1 ..)).bind (m := 0) fun _ => .pure ..
  · split
    · exact .pure ..
    split
    · exact .pure ..
    · exact ((Comp.Cost.ask ..).mono (h3 ..)).bind (m := 0) fun _ => .pure ..
  · split
    · exact .pure ..
    · exact ((Comp.Cost.ask ..).mono (h4 ..)).bind (m := 0) fun _ => .pure ..

theorem cost_pub {w : (M.E ⊕ Q) ⊕ VQ → ℕ} {v : Pub.MQ L → ℕ} {U}
    (h : ∀ n e s o ev f x, (Pub.performH (M := M) (Leak := Leak) (pd := pd) U s o ev f x).Cost w (v (.step n e f)))
    (h4 : ∀ i j, w (.inr (.reveal i)) ≤ v (.reveal j)) (h5 : ∀ i i' j j', w (.inr (.pair i i')) ≤ v (.pair j j'))
    (k q s) : (Pub.pub (M := M) (Leak := Leak) U k q s).Cost w (v q) := by
  cases q <;> simp only [Pub.pub] <;> try exact .pure ..
  · split
    · split
      · exact (h ..).map _
      · exact .pure ..
    · exact .pure ..
  · split
    · exact ((Comp.Cost.ask ..).mono (h4 ..)).map _
    · exact .pure ..
  · split
    · split
      · exact ((Comp.Cost.ask ..).mono (h5 ..)).map _
      · exact .pure ..
    · exact .pure ..

variable (k : Kind) (lim : ℕ∞) (b : Bool)

theorem opened_hashes (h : Model.Hashes A n) : Model.Hashes (opened k A) n :=
  (Hashes.wrap (w := fun _ => 0) (cost_pub (fun _ _ _ _ _ _ _ => cost_perform
    (by simp) (by simp) (by simp) (by simp) ..) (by simp) (by simp) k) (toModel_hashes h) (Calls.zero _) _).map _

theorem opened_calls {w : VQ → ℕ} (h1 : ∀ q, w q ≤ 1) (h2 : ∀ i, w (.reveal i) = 0) (h3 : ∀ i j, w (.pair i j) = 0)
    (h : Calls A wStep m) : Calls (opened k A) w m :=
  (Calls.wrap (cost_pub (fun _ _ _ _ _ _ _ => cost_perform (a := 1)
    (fun _ _ _ => h1 _) (fun _ => h1 _) (fun _ _ _ => h1 _) (fun _ _ => h1 _) ..) (by simp [h2]) (by simp [h3]) k)
    (toModel_steps h) _).map _

theorem opened_shows (h : Calls A wShow t) : Calls (opened k A) VQ.wShow t :=
  (Calls.wrap (cost_pub (fun _ _ _ _ _ _ _ => cost_perform (a := 0)
    (fun _ _ _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) ..) (fun _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl) k) (toModel_shows h) _).map _

theorem opened_three (h : Calls A wStep m) : Calls (opened k A) VQ.wLoad m ∧ Calls (opened k A) VQ.wStart m ∧
    Calls (opened k A) VQ.wFinish m := by
  refine ⟨?_, ?_, ?_⟩ <;> refine opened_calls k (fun q => ?_) (fun _ => rfl) (fun _ _ => rfl) h <;>
    cases q <;> simp [VQ.wLoad, VQ.wStart, VQ.wFinish]

/-- `A` makes `n` hash queries and `m` steps and is shown `t` tokens; `fn` is evaluated once per token shown. -/
theorem toPrivR_bound (hf : ∀ pk r x y, (S.fn pk r x y).QBound c)
    (h : Model.Hashes A n) (h' : Calls A wStep m) (h'' : Calls A wShow t) :
    Model.Hashes (toPrivR S k lim b A) (n + c * t) ∧ Calls (toPrivR S k lim b A) Cli.wLoad m ∧
      Calls (toPrivR S k lim b A) Cli.wStart m ∧ Calls (toPrivR S k lim b A) Cli.wFinish m :=
  have ⟨a₁, a₂, a₃⟩ := opened_three k h'
  ⟨toPriv_hashes S lim b hf (opened_hashes k h) (opened_shows k h''), toPriv_loads S lim b a₁,
    toPriv_starts S lim b a₂, toPriv_finishes S lim b a₃⟩

theorem toVerifR_bound (h : Model.Hashes A n) (h' : Calls A wStep m) : EnvBound (toVerifR S k b A) n m m m :=
  have ⟨a₁, a₂, a₃⟩ := opened_three k h'
  ⟨toVerif_hashes S b (opened_hashes k h), toVerif_loads S b a₁, toVerif_starts S b a₂, toVerif_finishes S b a₃⟩

/-! ### The theorems -/

variable {ok : (∀ q, R q) → Prop} (hM : M.Pointwise ok) (hL : ∀ H, ok H → Lawful S k H)
include hM hL

theorem hop_fn' : HopFn S M :=
  hop_fn hM fun H o => let l := hL H o; ⟨l.fn, l.validate, l.stored, fun _ _ _ _ _ h => (l.finalize _ _ _ _ _ h).2⟩

/-- **Unlinkability.** -/
theorem unlink_le (A : M.Adv UQ (UQ.Ans Leak) Bool) :
    unlinkAdv S k lim A ≤ S.privAdv (toPrivR S k lim false A) + S.privAdv (toPrivR S k lim true A) +
      S.verifAdv lim (toVerifR S k false A) + S.verifAdv lim (toVerifR S k true A) := by
  have tie := Pub.tie S (U := Usize.max) (by scalar_tac) M pd
  rw [unlinkAdv, rust_eq_plain refined, rust_eq_plain refined, tie, tie]
  exact vault_bound S (hop_fn' S k hM hL) lim _

/-- **Real tokens are ideal tokens**, up to the advantages against verifiability and privacy. -/
theorem ideal_le (A : M.Adv UQ (UQ.Ans Leak) Bool) (h : Calls A wStep m) (hm : m ≤ 2 ^ num(digestBits)) :
    adv (S.withClients lim (realTokens k lim b A)) (S.withClients lim (idealTokens S k lim A)) ≤
      S.verifAdv lim (toVerifR S k b A) + S.privAdv (toPrivR S k lim b A) := by
  have hi := hop_ideal hM (fun H o => let l := hL H o
    ⟨l.fn, l.validate, l.stored, fun _ _ _ _ _ h => (l.finalize _ _ _ _ _ h).2⟩) lim b _ m (opened_three k h).2.1 hm
  rw [realTokens, rust_eq_plain refined, Pub.tie S (U := Usize.max) (by scalar_tac) M pd, ideal_eq_plain S refined,
    Pub.tie_ideal S (by scalar_tac)]
  exact (congrArg _ hi).trans_le (vault_half S (hop_fn' S k hM hL) lim b _)

end Sylvanite.Impl.Tok.Un
