-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.LateCount`.
import MoulinHelped.Adaptive.Counted.Proof.Code.Play
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped
variable {G : Setup} {γ γ' O Q : Type} {R : Q → Type} {N n : ℕ}

def Asks (N : ℕ) : PartySteps G O Q R γ → ℕ → Prop
  | .send _ k, _ => ∀ r l, Asks N (k r l) N
  | .ask _ k, n => 0 < n ∧ ∀ a, Asks N (k a) (n - 1)
  | _, _ => True
namespace Late
def Mute : PartySteps G O Q R γ → Prop | .send _ k => ∀ r l, Mute (k r l) | .ask .. => False | _ => True
theorem asks_le : ∀ {p : PartySteps G O Q R γ} {m n : ℕ}, Asks N p m → m ≤ n → Asks N p n
  | .done _, _, _, _, _ => trivial | .fail, _, _, _, _ => trivial | .send .., _, _, h, _ => h
  | .ask .., _, _, h, e => ⟨h.1.trans_le e, fun y => asks_le (h.2 y) (by omega)⟩
theorem asks_more {M : ℕ} (e : N ≤ M) : ∀ {p : PartySteps G O Q R γ} {n : ℕ}, Asks N p n → Asks M p n
  | .done _, _, _ => trivial | .fail, _, _ => trivial | .send .., _, h => fun r l => asks_le (asks_more e (h r l)) e
  | .ask .., _, h => ⟨h.1, fun y => asks_more e (h.2 y)⟩
theorem Mute.bind {f : γ → PartySteps G O Q R γ'} (h : ∀ x, Mute (f x)) : ∀ {p : PartySteps G O Q R γ}, Mute p → Mute (p.bind f)
  | .done x, _ => h x | .fail, _ => trivial | .send .., g => fun r l => Mute.bind h (g r l) | .ask .., g => g.elim
theorem Mute.asks {f : γ → PartySteps G O Q R γ'} : ∀ {p : PartySteps G O Q R γ} {n : ℕ}, Mute p → n ≤ N → (∀ x, Asks N (f x) n) → Asks N (p.bind f) n
  | .done x, _, _, _, h => h x | .fail, _, _, _, _ => trivial
  | .send .., _, g, e, h => fun r l => Mute.asks (g r l) le_rfl fun x => asks_le (h x) e | .ask .., _, g, _, _ => g.elim
theorem asks_map {f : γ → γ'} : ∀ {p : PartySteps G O Q R γ} {n : ℕ}, Asks N p n → Asks N (f <$> p) n
  | .done _, _, _ => trivial | .fail, _, _ => trivial | .send .., _, h => fun r l => asks_map (h r l)
  | .ask .., _, h => ⟨h.1, fun y => asks_map (h.2 y)⟩
theorem within_map {f : γ → γ'} {p : PartySteps G O Q R γ} (h : Within p n) : Within (f <$> p) n :=
  Within.bind (n := 0) (f := fun x => .done (f x)) (fun _ => trivial) h
theorem within_then {f : γ → PartySteps G O Q R γ'} {p : PartySteps G O Q R γ} (m : ℕ) (h : Within p m) (e : m ≤ n) (h' : ∀ x, Within (f x) (n - m)) :
    Within (p >>= f) n := (Within.bind h' h).mono (by omega)
theorem within_require (P : Prop) : Within (require P : PartySteps G O Q R Unit) 0 := by unfold require; split_ifs <;> trivial
theorem mute_require (P : Prop) : Mute (require P : PartySteps G O Q R Unit) := by unfold require; split_ifs <;> trivial
theorem within_fitted (s : Finset (Party G)) (f : ℕ) (l) : Within (fitted s f l : PartySteps G O Q R _) 0 := by
  unfold fitted; cases fit G.point s f l <;> trivial
theorem mute_fitted (s : Finset (Party G)) (f : ℕ) (l) : Mute (fitted s f l : PartySteps G O Q R _) := by
  unfold fitted; cases fit G.point s f l <;> trivial
theorem within_flight (m : Outgoing G O) : Within (exchange m : PartySteps G O Q R _) 1 := ⟨one_pos, fun _ _ => trivial⟩
theorem within_listing (i : Party G) (s e x st) : Within (listing i s e x st : PartySteps G O Q R _) 1 := ⟨one_pos, fun _ _ => trivial⟩
theorem mute_flight (m : Outgoing G O) : Mute (exchange m : PartySteps G O Q R _) := fun _ _ => trivial
theorem mute_listing (i : Party G) (s e x st) : Mute (listing i s e x st : PartySteps G O Q R _) := fun _ _ => trivial
theorem within_ask (x : Ask) : Within (ask x : PostCommit G _) 1 := ⟨one_pos, fun _ => trivial⟩
theorem mute_then {f : γ → PartySteps G O Q R γ'} {p : PartySteps G O Q R γ} (g : Mute p) (h : ∀ x, Mute (f x)) : Mute (p >>= f) := g.bind h
theorem asks_then {f : γ → PartySteps G O Q R γ'} {p : PartySteps G O Q R γ} (g : Mute p) (e : n ≤ N) (h : ∀ x, Asks N (f x) n) :
    Asks N (p >>= f) n := g.asks e h
theorem asks_flight {m : Outgoing G O} {f : _ → PartySteps G O Q R γ'} (h : ∀ x, Asks N (f x) N) : Asks N (exchange m >>= f) n := fun r l => h (r, l)
theorem asks_ask {x : Ask} {f : _ → PostCommit G γ'} (h : ∀ y, Asks N (f y) n) : Asks N (ask x >>= f) (n + 1) := ⟨by omega, h⟩
variable (t : Task G) (i : Party G)
theorem within_opened (x st) : Within (openChecked t i x st) 1 :=
  within_then 1 (within_listing ..) le_rfl fun _ => within_then 0 (within_fitted ..) le_rfl fun _ => trivial
theorem mute_opened (x st) : Mute (openChecked t i x st) := mute_then (mute_listing _ _ _ _ _) fun _ => mute_then (mute_fitted ..) fun _ => trivial
theorem within_spread (n x y st) : Within (openBatched t i n x y st) 2 :=
  within_then 1 (within_flight _) (by decide) fun ⟨_, _⟩ => within_then 0 (within_fitted ..) (by decide) fun _ =>
    within_then 1 (within_listing ..) le_rfl fun _ => within_then 0 (within_fitted ..) le_rfl fun _ => trivial
theorem mute_spread (n x y st) : Mute (openBatched t i n x y st) :=
  mute_then (mute_flight _) fun ⟨_, _⟩ => mute_then (mute_fitted ..) fun _ => mute_then (mute_listing _ _ _ _ _) fun _ =>
    mute_then (mute_fitted ..) fun _ => trivial
theorem asks_spread (n x y st) {f : _ → PostCommit G γ} {m : ℕ} (h : ∀ z, Asks N (f z) N) : Asks N (openBatched t i n x y st >>= f) m :=
  fun r l => Mute.asks (mute_spread t i n x y st r l) le_rfl h
theorem within_storing (s : Finset (Party G)) (x y) : Within (storing s x y) 3 :=
  ⟨by decide, fun _ => ⟨by decide, fun _ _ => ⟨by decide, fun _ => trivial⟩⟩⟩
theorem asks_storing (s : Finset (Party G)) (x y) : Asks 2 (storing s x y) 1 := ⟨by decide, fun _ _ _ => ⟨by decide, fun _ => trivial⟩⟩

theorem within_tagTest (of n x s more) : Within (tagTest t i of n x s more) 4 :=
  have one (k y) : Within (do pure ((← fitted t.testers (t.degree true) (← listing i t.testers t.testers y (.tag k of x s))) 0) : PostCommit G Vals) 1 :=
    within_then 1 (within_listing ..) le_rfl fun _ => within_then 0 (within_fitted ..) le_rfl fun _ => trivial
  within_then 1 (one ..) (by decide) fun _ => within_then 1 (one ..) (by decide) fun _ => within_then 1 (one ..) (by decide) fun _ =>
    within_then 1 (one ..) (by decide) fun _ => within_require _
theorem mute_tagTest (of n x s more) : Mute (tagTest t i of n x s more) :=
  have one (k y) : Mute (do pure ((← fitted t.testers (t.degree true) (← listing i t.testers t.testers y (.tag k of x s))) 0) : PostCommit G Vals) :=
    mute_then (mute_listing _ _ _ _ _) fun _ => mute_then (mute_fitted ..) fun _ => trivial
  mute_then (one _ _) fun _ => mute_then (one _ _) fun _ => mute_then (one _ _) fun _ => mute_then (one _ _) fun _ => mute_require _
theorem within_keying (rid no of) : Within (keygenFinish t i rid no of) 13 :=
  within_then 1 (within_flight _) (by decide) fun ⟨_, _⟩ => within_then 1 (within_opened ..) (by decide) fun _ =>
    within_then 1 (within_ask _) (by decide) fun _ => within_then 1 (within_ask _) (by decide) fun _ =>
    within_then 2 (within_spread ..) (by decide) fun ⟨_, _⟩ => within_then 0 (within_require _) (by decide) fun _ =>
      within_then 0 (within_require _) (by decide) fun _ => within_then 4 (within_tagTest ..) (by decide) fun _ =>
        (within_storing ..).mono (by decide)
theorem asks_keying (rid no of) : Asks 2 (keygenFinish t i rid no of) 0 :=
  asks_flight fun ⟨_, _⟩ => asks_then (mute_opened _ _ _ _) le_rfl fun _ => asks_ask fun _ => asks_ask fun _ =>
    asks_spread _ _ _ _ _ _ fun ⟨_, _⟩ => asks_then (mute_require _) le_rfl fun _ =>
      asks_then (mute_require _) le_rfl fun _ => asks_then (mute_tagTest _ _ _ _ _ _ _) le_rfl fun _ => asks_le (asks_storing ..) (by decide)
theorem within_loading (key word told) : Within (openMaskedKey t i key word told) 3 :=
  within_then 2 (within_spread ..) (by decide) fun ⟨_, _⟩ => within_then 1 (within_ask _) (by decide) fun _ => trivial
theorem asks_loading (key word told) : Asks 2 (openMaskedKey t i key word told) 0 :=
  asks_spread _ _ _ _ _ _ fun ⟨_, _⟩ => asks_ask fun _ => trivial
theorem within_signing (p ts m) : Within (signing t i p ts m) 8 :=
  within_then 1 (within_ask _) (by decide) fun _ => within_then 1 (within_flight _) (by decide) fun _ =>
    within_then 2 (within_spread ..) (by decide) fun ⟨_, _⟩ => within_then 1 (within_ask _) (by decide) fun _ =>
    within_then 0 (within_require _) (by decide) fun _ => within_then 1 (within_opened ..) (by decide) fun _ =>
      within_then 1 (within_opened ..) (by decide) fun _ => within_then 0 (within_require _) (by decide) fun _ =>
        ⟨by decide, fun _ _ => trivial⟩
theorem asks_signing (p ts m) : Asks 2 (signing t i p ts m) 1 :=
  asks_ask fun _ => asks_flight fun _ => asks_then (mute_spread _ _ _ _ _ _) le_rfl fun ⟨_, _⟩ => asks_ask fun _ =>
    asks_then (mute_require _) (by decide) fun _ => asks_then (mute_opened _ _ _ _) (by decide) fun _ =>
      asks_then (mute_opened _ _ _ _) (by decide) fun _ => asks_then (mute_require _) (by decide) fun _ _ _ => trivial
theorem within_handing (key ρ no) : Within (resharing t i key ρ no) 8 :=
  within_then 1 (within_flight _) (by decide) fun ⟨_, _⟩ => within_then 0 (within_require _) (by decide) fun _ =>
    within_then 4 (within_tagTest ..) (by decide) fun _ => (within_storing ..).mono (by decide)
theorem asks_handing (key ρ no) : Asks 2 (resharing t i key ρ no) 0 :=
  asks_flight fun ⟨_, _⟩ => asks_then (mute_require _) le_rfl fun _ => asks_then (mute_tagTest _ _ _ _ _ _ _) le_rfl fun _ =>
    asks_le (asks_storing ..) (by decide)
theorem within_summed (l n x st own holds) : Within (summed l n x st own holds : PostCommit G Vals) 1 := ⟨one_pos, fun _ _ => trivial⟩
theorem mute_summed (l n x st own holds) : Mute (summed l n x st own holds : PostCommit G Vals) := fun _ _ => trivial
theorem within_short (p ts m) : Within (fastSigning t i p ts m) 6 :=
  within_then 1 (within_ask _) (by decide) fun _ => within_then 1 (within_summed ..) (by decide) fun _ =>
    within_then 1 (within_ask _) (by decide) fun _ => within_then 0 (within_require _) (by decide) fun _ =>
    within_then 1 (within_summed ..) (by decide) fun _ => within_then 1 (within_summed ..) (by decide) fun _ =>
      within_then 1 (within_summed ..) (by decide) fun _ => trivial
theorem asks_short (p ts m) : Asks 1 (fastSigning t i p ts m) 1 :=
  asks_ask fun _ _ _ => asks_ask fun _ => asks_then (mute_require _) (by decide) fun _ => asks_then (mute_summed _ _ _ _ _ _) (by decide) fun _ =>
    asks_then (mute_summed _ _ _ _ _ _) (by decide) fun _ => asks_then (mute_summed _ _ _ _ _ _) (by decide) fun _ => trivial
end Late
end MoulinHelped.Adaptive.Code
