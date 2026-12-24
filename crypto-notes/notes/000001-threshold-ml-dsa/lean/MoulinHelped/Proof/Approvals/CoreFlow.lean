import MoulinHelped.Proof.Approvals.Plan
open Moulin.Proof MoulinMajority
noncomputable section
namespace MoulinHelped.Approvals.Core
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Linking (passAt)
variable {G : Setup} {β γ : Type} (t : Task G) (i : Party G)

def KeyedAt (past : List (Broadcast G)) (key : KeyInfo) : Prop :=
  ∃ r past', past = r :: past' ∧ Keyed t (rhoIn t ((⟨t, past'⟩ : Transcript G).reply 25).list) ((⟨t, past'⟩ : Transcript G).reply 27).list key
def Allowed (past : List (Broadcast G)) (b : Bool) : Ask → Prop
  | .spend .. => False | .store key _ => b = false ∧ Stores t i (past.length - 1) ∧ KeyedAt t past key | _ => True
def isStore : Ask → Bool | .store .. => true | _ => false
def Good (fin : β → List (Broadcast G) → Bool → Prop) : PostCommit G β → List (Broadcast G) → Bool → Prop
  | .done a, past, b => fin a past b
  | .fail, _, b => b = false
  | .send m k, past, b => (b = true ↔ Stores t i (past.length - 1)) ∧
      ∀ r l, (m.spread = false → l = r.list) → Good fin (k r l) (r :: past) false
  | .ask x k, past, b => Allowed t i past b x ∧ ∀ y, Good fin (k y) past (b || isStore x)
variable {t i} {fin : β → List (Broadcast G) → Bool → Prop} {past : List (Broadcast G)}
theorem good_bind {p : PostCommit G γ} {f : γ → PostCommit G β} {b : Bool} (h : Good t i (fun a past b => Good t i fin (f a) past b) p past b) :
    Good t i fin (p >>= f) past b := by
  induction p generalizing past b with
  | done a => exact h
  | fail => exact h
  | send m k ih => exact ⟨h.1, fun r l u => ih r l (h.2 r l u)⟩
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem good_done {a : β} {b : Bool} (h : fin a past b) : Good t i fin (.done a) past b := h
theorem good_require {p : Prop} {fin : Unit → List (Broadcast G) → Bool → Prop} (h : p → fin () past false) :
    Good t i fin (require p) past false := by
  unfold require; split_ifs with c
  exacts [h c, rfl]
theorem good_fitted {s f l} {fin : (ℕ → Vals) → List (Broadcast G) → Bool → Prop} (h : ∀ c, fit G.point s f l = some c → fin c past false) :
    Good t i fin (fitted s f l) past false := by
  unfold fitted; rcases e : fit G.point s f l with _ | c
  exacts [rfl, h c e]
theorem good_flight {m : Outgoing G OutputShares} {fin : Broadcast G × (Party G → Vals) → List (Broadcast G) → Bool → Prop}
    (n : ¬ Stores t i (past.length - 1)) (h : ∀ r l, fin (r, l) (r :: past) false) : Good t i fin (exchange m) past false :=
  ⟨by simpa using n, fun r l _ => h r l⟩
theorem good_listing {s e x step} {fin : (Party G → Vals) → List (Broadcast G) → Bool → Prop}
    (n : ¬ Stores t i (past.length - 1)) (h : ∀ r, fin r.list (r :: past) false) : Good t i fin (listing i s e x step) past false :=
  ⟨by simpa using n, fun r l u => by rw [u rfl]; exact h r⟩
theorem good_opened {x step} {fin : Vals → List (Broadcast G) → Bool → Prop} (n : ¬ Stores t i (past.length - 1))
    (h : ∀ r c, fit G.point t.parties t.f r.list = some c → fin (c 0) (r :: past) false) : Good t i fin (openChecked t i x step) past false :=
  good_bind (good_listing n fun r => good_bind (good_fitted fun c e => h r c e))
theorem good_spread {n x more step} {fin : Vals × Vals → List (Broadcast G) → Bool → Prop} (n₁ : ¬ Stores t i (past.length - 1))
    (n₂ : ¬ Stores t i past.length) (h : ∀ r r' (c : ℕ → Vals) y, fit G.point t.parties t.f r'.list = some c →
      fin (cut n fun k => c (k % (t.f + 1)) (k / (t.f + 1)), y) (r' :: r :: past) false) :
    Good t i fin (openBatched t i n x more step) past false :=
  good_bind (good_flight n₁ fun r _ => good_bind (good_fitted fun _ _ => good_bind (good_listing (by simpa using n₂) fun r' =>
    good_bind (good_fitted fun c e => h r r' c _ e))))
theorem good_ask {x : Ask} {fin : x.Ans → List (Broadcast G) → Bool → Prop} (a : Allowed t i past false x) (s : isStore x = false)
    (h : ∀ y, fin y past false) : Good t i fin (ask x) past false := ⟨a, fun y => by rw [s]; exact h y⟩
theorem good_storing {s key share} {fin : Unit → List (Broadcast G) → Bool → Prop} (n : Stores t i (past.length - 1))
    (k : KeyedAt t past key) (h : ∀ r, fin () (r :: past) false) : Good t i fin (storing s key share) past false :=
  ⟨⟨rfl, n, k⟩, fun _ => ⟨by simpa [isStore] using n, fun r _ _ => ⟨trivial, fun _ => h r⟩⟩⟩

def Fin' (t : Task G) (a : Option ReadyBatch) (_ : List (Broadcast G)) (b : Bool) : Prop :=
  b = false ∧ ∀ pool ∈ a, ∃ S K, t = .batch S pool.key K
theorem coeffs_eq {l c} (e : fit G.point t.parties t.f l = some c) : coeffs t l = c := by rw [coeffs, e]; rfl
theorem good_tagTest {of n x s more} {fin : Unit → List (Broadcast G) → Bool → Prop}
    (n₀ : ¬ Stores t i (past.length - 1)) (n₁ : ¬ Stores t i past.length) (n₂ : ¬ Stores t i (past.length + 1))
    (n₃ : ¬ Stores t i (past.length + 2)) (h : ∀ r₁ r₂ r₃ r₄ : Broadcast G, fin () (r₄ :: r₃ :: r₂ :: r₁ :: past) false) :
    Good t i fin (tagTest t i of n x s more) past false := by
  unfold tagTest
  refine good_bind (good_bind (good_listing n₀ fun r₁ => good_bind (good_fitted fun _ _ => good_done ?_)))
  refine good_bind (good_bind (good_listing (by simpa using n₁) fun r₂ => good_bind (good_fitted fun _ _ => good_done ?_)))
  refine good_bind (good_bind (good_listing (by simpa using n₂) fun r₃ => good_bind (good_fitted fun _ _ => good_done ?_)))
  refine good_bind (good_bind (good_listing (by simpa using n₃) fun r₄ => good_bind (good_fitted fun _ _ => good_done ?_)))
  exact good_require fun _ => h r₁ r₂ r₃ r₄
theorem good_keying {ρ rid no of} (h : past.length = 23) :
    Good (.keygen ρ) i (Fin' (.keygen ρ)) ((fun _ => none) <$> keygenFinish (.keygen ρ) i rid no of) past false := by
  refine good_bind ?_
  unfold keygenFinish
  refine good_bind (good_flight (by simp [Stores, h]) fun r₁ _ => ?_)
  refine good_bind (good_opened (by simp [Stores, h]) fun r₂ c e => ?_)
  refine good_bind (good_ask trivial rfl fun A => good_bind (good_ask trivial rfl fun g => ?_))
  refine good_bind (good_spread (by simp [Stores, h]) (by simp [Stores, h]) fun r₃ r₄ c' y e' => ?_)
  refine good_bind (good_require fun _ => good_bind (good_require fun _ => ?_))
  refine good_bind (good_tagTest (by simp [Stores, h]) (by simp [Stores, h]) (by simp [Stores, h]) (by simp [Stores, h])
    fun r₅ r₆ r₇ r₈ => ?_)
  refine good_storing (by simp [Stores, h]) ⟨r₈, _, rfl, ?_, ?_⟩ fun r => ⟨rfl, fun _ u => by cases u⟩
  · have : ((⟨.keygen ρ, r₇ :: r₆ :: r₅ :: r₄ :: r₃ :: r₂ :: r₁ :: past⟩ : Transcript G).reply 25) = r₂ := by
      simp [Transcript.reply, List.getD_eq_getElem?_getD, h]
    rw [this, rhoIn, coeffs_eq e]
  · have : ((⟨.keygen ρ, r₇ :: r₆ :: r₅ :: r₄ :: r₃ :: r₂ :: r₁ :: past⟩ : Transcript G).reply 27) = r₄ := by
      simp [Transcript.reply, List.getD_eq_getElem?_getD, h]
    rw [this, coeffs_eq e']; show Moulin.Proof.reduced _ = Moulin.Proof.reduced _
    congr 1; funext n; simp only [cut]; rw [if_pos n.2]
theorem good_handing {S key ρ no} (h : past.length = 3) :
    Good (.reshare S key ρ) i (Fin' (.reshare S key ρ)) ((fun _ => none) <$> resharing (.reshare S key ρ) i key ρ no) past false := by
  refine good_bind ?_
  unfold resharing
  refine good_bind (good_flight (by simp [Stores, h]) fun r₁ _ => ?_)
  refine good_bind (good_require fun u => ?_)
  refine good_bind (good_tagTest (by simp [Stores, h]) (by simp [Stores, h]) (by simp [Stores, h]) (by simp [Stores, h])
    fun r₂ r₃ r₄ r₅ => ?_)
  exact good_storing ⟨u, by simp [h]⟩ ⟨r₅, _, rfl, rfl, rfl⟩ fun r => ⟨rfl, fun _ u => by cases u⟩
theorem good_loading {S key K word told} :
    Good (.batch S key K) i (Fin' (.batch S key K)) (some <$> openMaskedKey (.batch S key K) i key word told) past false := by
  refine good_bind ?_
  unfold openMaskedKey
  refine good_bind (good_spread id id fun _ _ _ _ _ => good_bind (good_ask trivial rfl fun A => ?_))
  exact ⟨rfl, fun _ u => by cases u; exact ⟨S, K, rfl⟩⟩
theorem good_signing {S key K pool ts m} : ∃ k, ((fun _ => none) <$> signing (.batch S key K) i pool ts m : PostCommit G (Option ReadyBatch)) =
    .ask (.spend pool.key pool.A m) k ∧ ∀ mu, (∃ s k', k mu = .send s k') ∧ Good (.batch S key K) i (Fin' (.batch S key K)) (k mu) past false := by
  refine ⟨_, rfl, fun mu => ⟨⟨_, _, rfl⟩, ?_⟩⟩
  refine good_bind (good_bind (p := .done mu) (good_done ?_))
  dsimp only
  refine good_bind (good_flight id fun _ _ => ?_)
  refine good_bind (good_spread id id fun _ _ _ _ _ => good_bind (good_ask trivial rfl fun _ => ?_))
  refine good_bind (good_require fun _ => good_bind (good_opened id fun _ _ _ => good_bind (good_opened id fun _ _ _ => ?_)))
  exact good_bind (good_require fun _ => ⟨by simp [Stores], fun _ _ _ => rfl⟩)
end MoulinHelped.Approvals.Core
