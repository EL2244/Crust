import MoulinMajority.Witness.Bytes.RunKeyLateEx
import MoulinMajority.Witness.Bytes.RunKeyLateHost
import MoulinMajority.Witness.OnBytes.RunBytesLap
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals

variable {Lv : ℕ} {g : Gt ByteMove.Run.kit Lv} {tab : ByteMove.Wit.Tab ByteMove.Run.kit} {h : Bytes → Dig}
  {o : Oracles} {Lo : ByteMove.Run.Low ByteMove.Run.Below o h}

theorem kl_reply_whole (hg : ∀ v, (g (.inr v) : (game ByteMove.Run.kit Lv).V v) = tab v)
    (hh : ∀ x, (g (.inr (.inr (.inl (.hash x)))) : Dig) = h x)
    (ho : ∀ q : Box.Ora, (g (.inr (.inl (.inr (.inr q)))) : q.Ans) = o q) (u : ByteMove.Run.OnBytes.Sound tab Lo)
    {d : Hosts ByteMove.Run.Tri} {c : ℕ} {τ : Trace ByteMove.Run.Tri} {common private' : Bytes}
    (e : d.traces[c]? = some τ) (lv : τ.live)
    (free : τ.stores → d.read ByteMove.Run.kit (ByteMove.Run.kit.host τ.party) τ.new = none)
    {w w' : Wires ByteMove.Run.Tri} {m m' : ByteMove.Run.Below} {y : Option Bytes}
    (t : Lo.Makes (.reply c common private') (w, m) y (w', m')) (l : Hop.Seen (flagOr ByteMove.Run.kit Lv).V) :
    ∃ l', Step (whole ByteMove.Run.kit Lv) g (.inr (.reply c common private')) ((d, ((w, m.1), m.2)), l) y
      ((Wit.Pass.Held.replied o h d c τ common private' (τ.stores ∧ ∃ b ∈ y, 1 < b.length), ((w', m'.1), m'.2)), l') ∧ Tabled g l l' := by
  have a := ByteMove.Run.OnBytes.answers u (x := .reply c common private') trivial t
  have b := (kl_bstep ByteMove.Run.kit Lv g tab hg).2 a
  obtain ⟨r, d', z', wk, rfl, rfl, rfl⟩ := kl_ex_respond hh ho e lv free b
  exact wk_walk ByteMove.Run.kit (g := g) (x := .inr (.reply c common private')) wk l

inductive KlChain {I α : Type} (Γ : Game I (Reply (G := ByteMove.Run.Tri)) α) (g : (z : Γ.Z) → Γ.V z) :
    Γ.σ → List (ByteMove ByteMove.Run.Tri) → Γ.σ → Prop
  | nil (σ : Γ.σ) : KlChain Γ g σ [] σ
  | cons {σ σ₁ σ₂ : Γ.σ} {x : ByteMove ByteMove.Run.Tri} {xs : List (ByteMove ByteMove.Run.Tri)} {r : Reply (.inr x)} :
      Step Γ g (.inr x) σ r σ₁ → KlChain Γ g σ₁ xs σ₂ → KlChain Γ g σ (x :: xs) σ₂
theorem KlChain.append {I α : Type} {Γ : Game I (Reply (G := ByteMove.Run.Tri)) α} {g : (z : Γ.Z) → Γ.V z}
    {σ σ₁ σ₂ : Γ.σ} {xs ys : List (ByteMove ByteMove.Run.Tri)} (a : KlChain Γ g σ xs σ₁) (b : KlChain Γ g σ₁ ys σ₂) :
    KlChain Γ g σ (xs ++ ys) σ₂ := by
  induction a with
  | nil => exact b
  | cons s _ ih => exact .cons s (ih b)
def klBlock {α : Type} (ms : List (ByteMove ByteMove.Run.Tri)) (K : Prog (Play ByteMove.Run.Tri) Play.Reply α) :
    Prog (Play ByteMove.Run.Tri) Play.Reply α :=
  ms.foldr (fun x p => .ask (.inl (.inr x)) fun _ => p) K
theorem kl_goes_block {I α β γ : Type} {Γ : Game I (Reply (G := ByteMove.Run.Tri)) γ} {g : (z : Γ.Z) → Γ.V z}
    (k : Kit ByteMove.Run.Tri) (rule refuse : Bool) {σ σ₁ σ' : Γ.σ} {ms : List (ByteMove ByteMove.Run.Tri)}
    (ch : KlChain Γ g σ ms σ₁) (h₀ : CoordinatorProg ByteMove.Run.Tri (β × List ℕ)) (s : Log ByteMove.Run.Tri)
    (rp : ∀ x ∈ ms, ∃ c a b, x = .reply c a b ∧ c ∉ links h₀) {K : Prog (Play ByteMove.Run.Tri) Play.Reply α}
    {a : α × Option β × Bool} (u : Goes Γ g σ₁ (meetC k rule refuse K h₀ s) a σ') :
    Goes Γ g σ (meetC k rule refuse (klBlock ms K) h₀ s) a σ' := by
  induction ch with
  | nil => exact u
  | @cons σ σ₁ σ₂ x xs r st _ ih =>
    obtain ⟨c, a', b', rfl, hc⟩ := rp _ List.mem_cons_self
    have e : meetC k rule refuse (klBlock (.reply c a' b' :: xs) K) h₀ s =
        .ask (.inr (.reply c a' b')) fun y => meetC k rule refuse (klBlock xs K) h₀ s := by
      show meetC k rule refuse (.ask (.inl (.inr (.reply c a' b'))) fun _ => klBlock xs K) h₀ s = _
      simp only [meetC, ByteBlame.Holds, hc, and_false, if_false]
      rfl
    rw [e]
    exact goes_ask st (ih (fun x m => rp x (List.mem_cons_of_mem _ m)) u)
end MoulinMajority.OnBytes.Witness
