import KeyMoves.Bytes.Proof.ParseInj
import KeyMoves.Bytes.Proof.ParseSame

/-! # Readings stay once their strings are found or missed -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {X : Case F} {b b' b₀ : Book F} {σ : Term T} {s : ℕ} {l l' : List ℕ}
namespace Case
variable (X b b₀ l) in
/-- The strings in `l` are found from now on as in `b₀`. -/
def Kept : Prop := ∀ s ∈ l, X.Stays b (·.find X.G s) (b₀.find X.G s)
theorem stays_found (h : b.Has σ) (_f : X.Fit b) (e : X.G.shown σ (X.raw σ) = some s) : X.Stays b (·.find X.G s) (some σ) :=
  fun _ le g => g.find_iff.2 ⟨h.up le, e⟩
theorem stays_miss (h : s ∈ X.miss) : X.Stays b (·.find X.G s) none := fun _ _ g => dif_neg fun ⟨σ, e⟩ => g.miss s h σ e
theorem stays_lost (h : s ∈ X.lost) : X.Stays b (·.sum X.G s) none := fun _ _ g => dif_neg fun ⟨z, e⟩ => g.lost s h z.1 z.2 e
theorem stays_name {w} (h : b.Has (.hash w)) (_f : X.Fit b) : X.Stays b (·.name X.G (X.str (.hash w))) (X.G.H w) :=
  fun _ le g => g.name_eq.2 ⟨h.up le, rfl⟩
theorem stays_key {k} (h : b.Has (.key k)) (_f : X.Fit b) : X.Stays b (·.key X.G (X.str (.key k))) k :=
  fun _ le g => by simp only [Book.key, g.find_of (h.up le) rfl]
theorem stays_zero (h : 0 ∈ X.miss) : X.Stays b (·.key X.G 0) (.own 0) := fun c le g => by simp only [Book.key, stays_miss h c le g]
namespace Kept
theorem up (h : X.Kept b b₀ l) (le : b ≤ b' := by order) : X.Kept b' b₀ l := fun s m => (h s m).up le
theorem same (h : X.Kept b b₀ l) (le : b ≤ b') (f : X.Fine b') : Book.Same X.G b' b₀ l := fun s m => h s m b' le f
theorem mono (h : X.Kept b b₀ l) (sub : l' ⊆ l) : X.Kept b b₀ l' := fun s m => h s (sub m)
theorem name {d : ℕ} (h : X.Kept b b₀ [d]) : X.Stays b (·.name X.G d) (b₀.name X.G d) :=
  fun _ le f => (h.same le f).name
theorem key {d : ℕ} (h : X.Kept b b₀ [d]) : X.Stays b (·.key X.G d) (b₀.key X.G d) :=
  fun _ le f => (h.same le f).key
theorem nonce {x : Nonce} (h : X.Kept b b₀ [x.2]) : X.Stays b (·.nonce X.G x) (b₀.nonce X.G x) :=
  fun _ le f => (h.same le f).nonce
theorem ct {x : Ct (On T)} (h : X.Kept b b₀ [Bytes.bits x.secret]) : X.Stays b (·.ct X.G x) (b₀.ct X.G x) :=
  fun _ le f => (h.same le f).ct
theorem «seal» {x : Seal (On T)} (h : X.Kept b b₀ [x.string]) : X.Stays b (·.seal X.G x) (b₀.seal X.G x) :=
  fun _ le f => (h.same le f).seal
theorem wrap {x : Wrap (On T)} (h : X.Kept b b₀ (x.keys.map Bytes.bits)) : X.Stays b (·.wrap X.G x) (b₀.wrap X.G x) :=
  fun _ le f => (h.same le f).wrap
theorem invite {x : Invite (On T)} (h : X.Kept b b₀ x.strings) : X.Stays b (·.invite X.G x) (b₀.invite X.G x) :=
  fun _ le f => (h.same le f).invite
theorem heard {x : List (Role × Nonce)} (h : X.Kept b b₀ (x.map (·.2.2))) : X.Stays b (·.heard X.G x) (b₀.heard X.G x) :=
  fun _ le f => (h.same le f).heard
theorem pairs {x : List ((ℕ × ℕ) × ℕ)} (h : X.Kept b b₀ (x.map (·.2))) : X.Stays b (·.pairs X.G x) (b₀.pairs X.G x) :=
  fun _ le f => (h.same le f).pairs
theorem sealRow {x : List (ℕ × Seal (On T))} (h : X.Kept b b₀ (x.map (·.2.string))) : X.Stays b (·.sealRow X.G x) (b₀.sealRow X.G x) :=
  fun _ le f => (h.same le f).sealRow
theorem seals {x : List (ℕ × List (ℕ × Seal (On T)))} (h : X.Kept b b₀ (sealStrings x)) : X.Stays b (·.seals X.G x) (b₀.seals X.G x) :=
  fun _ le f => (h.same le f).seals
theorem sheet {x : Sheet (On T)} (h : X.Kept b b₀ x.strings) : X.Stays b (·.sheet X.G x) (b₀.sheet X.G x) :=
  fun _ le f => (h.same le f).sheet
theorem genesis {x : Genesis (On T)} (h : X.Kept b b₀ [x.kid]) : X.Stays b (·.genesis X.G x) (b₀.genesis X.G x) :=
  fun _ le f => (h.same le f).genesis
theorem request {x : Request (On T)} (h : X.Kept b b₀ x.strings) : X.Stays b (·.request X.G x) (b₀.request X.G x) :=
  fun _ le f => (h.same le f).request
theorem order {x : Order (On T)} (h : X.Kept b b₀ x.strings) : X.Stays b (·.order X.G x) (b₀.order X.G x) :=
  fun _ le f => (h.same le f).order
theorem use {x : Use (On T)} (h : X.Kept b b₀ x.strings) : X.Stays b (·.use X.G x) (b₀.use X.G x) :=
  fun _ le f => (h.same le f).use
theorem pairUse {x : PairUse (On T)} (h : X.Kept b b₀ x.strings) : X.Stays b (·.pairUse X.G x) (b₀.pairUse X.G x) :=
  fun _ le f => (h.same le f).pairUse
theorem birth {x : Birth (On T)} (h : X.Kept b b₀ (x.heard :: x.list.map (·.2))) : X.Stays b (·.birth X.G x) (b₀.birth X.G x) :=
  fun _ le f => (h.same le f).birth
theorem word {x : Word (On T)} (h : X.Kept b b₀ x.strings) : X.Stays b (·.word X.G x) (b₀.word X.G x) :=
  fun _ le f => (h.same le f).word
theorem half {t nc i j k} (h : X.Kept b b₀ [Bytes.bits k]) : X.Stays b (·.half X.G t nc i j k) (b₀.half X.G t nc i j k) :=
  fun _ le f => (h.same le f).half
theorem seedHash {i k} (h : X.Kept b b₀ [Bytes.bits k]) : X.Stays b (·.seedHash X.G i k) (b₀.seedHash X.G i k) :=
  fun _ le f => (h.same le f).seedHash
theorem leaf {K nc x} (h : X.Kept b b₀ x.strings) : X.Stays b (·.leaf X.G K nc x) (b₀.leaf X.G K nc x) :=
  fun _ le f => (h.same le f).leaf
theorem wrapTo {p x} (h : X.Kept b b₀ (x.keys.map Bytes.bits)) : X.Stays b (·.wrapTo X.G p x) (b₀.wrapTo X.G p x) :=
  fun _ le f => (h.same le f).wrapTo
theorem entry {p x} (h : X.Kept b b₀ x.strings) : X.Stays b (·.entry X.G p x) (b₀.entry X.G p x) :=
  fun _ le f => (h.same le f).entry
theorem answer {p x} (h : X.Kept b b₀ x.strings) : X.Stays b (·.answer X.G p x) (b₀.answer X.G p x) :=
  fun _ le f => (h.same le f).answer
end Kept
end Case

end KeyMoves.Bytes
