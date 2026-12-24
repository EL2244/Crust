import Ml87.Glaze.Centred.Proof.Plants.FollowsTools
import Ml87.Glaze.Centred.Proof.Plants.FollowsReal
import Ml87.Glaze.Centred.Proof.Plants.SplitsProof
-- A copy of `Glaze.Centred.Proof.Plants.FollowsSafe` at the constants of ML-DSA-87.
/-! # The parties' code beside the safe at level 0 -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Follow
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type}

/-! ## Tables -/
variable (π Γ R₀) in
abbrev LowTab := Tab (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀))
/-- The one table of the game holds the public points of the safe and the points of the hashes of signing. -/
def Tie (T₇ : Tab (Hashes₇ Γ)) (T₅ : Tab (Hashes₅ Γ π)) (T : LowTab Γ π R₀) : Prop := (∀ y, T₅ (.inr y) = T (.pub y)) ∧ ∀ y, T₅ (.inl y) = T₇ y
def Le (T T' : LowTab Γ π R₀) : Prop := ∀ y v, T y = some v → T' y = some v
theorem Le.refl (T : LowTab Γ π R₀) : Le T T := fun _ _ e => e
theorem Le.trans {a b c : LowTab Γ π R₀} (x : Le a b) (y : Le b c) : Le a c := fun _ _ e => y _ _ (x _ _ e)
abbrev plainLow : Host (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀)) (LowTab Γ π R₀) := fun x T => (ro Low.law x T).map .inr
/-- A call of an oracle of key generation. -/
abbrev rd (y : Ora₅ π Γ.ρ) : On₅ π Γ y.Ans := call (R := Hashes₅ Γ π) (.inr y)
variable {T₇ : Tab (Hashes₇ Γ)} {T₅ : Tab (Hashes₅ Γ π)} {T : LowTab Γ π R₀}
theorem read (h : Tie T₇ T₅ T) (y : Ora₅ π Γ.ρ) : Pairs (ro laws₅) plainLow (rd y) T₅ (low (.pub y)) T
    fun r r' => (r.1 = r'.1 ∧ r'.2 (.pub y) = some r'.1) ∧ Tie T₇ r.2 r'.2 ∧ Le T r'.2 := fun G G' _ _ le => by
  rw [val_plain, low, lawWith_call, lawWith_call]
  rcases e : T (.pub y) with _ | v
  · rw [ro_none _ e, ro_none _ ((h.1 y).trans e), mean_map, mean_map]
    refine mean_mono _ fun v _ => le _ _ ⟨⟨rfl, by simp⟩, ⟨fun y' => ?_, fun y' => (update_of_ne (by simp) ..).trans (h.2 y')⟩, fun y' v' e' => ?_⟩
    · by_cases c : y' = y
      · subst c; simp
      · exact (update_of_ne (by simpa using c) ..).trans ((h.1 y').trans (update_of_ne (by simpa using c) ..).symm)
    · refine (update_of_ne (fun c => ?_) ..).trans e'
      subst c; cases e.symm.trans e'
  · rw [ro_some _ e, ro_some _ ((h.1 y).trans e), mean_pure, mean_pure]
    exact le _ _ ⟨⟨rfl, e⟩, h, .refl _⟩
theorem read' (h : Tie T₇ T₅ T) (y : Ora₅ π Γ.ρ) : Pairs (ro laws₅) plainLow (rd y) T₅ (low (.pub y)) T
    fun r r' => r.1 = r'.1 ∧ Tie T₇ r.2 r'.2 ∧ Le T r'.2 := (read h y).mono fun _ _ e => ⟨e.1.1, e.2⟩
theorem reads (h : Tie T₇ T₅ T) {y : Ora₅ π Γ.ρ} {f : y.Ans → On₅ π Γ α} {f' : y.Ans → OnLow π Γ R₀ β} {L Z}
    (e : ∀ v T₅ T', Tie T₇ T₅ T' → Le T T' → T' (.pub y) = some v → Pairs (ro laws₅) plainLow (f v) T₅ (f' v) T' L Z) :
    Pairs (ro laws₅) plainLow (rd y >>= f) T₅ (low (.pub y) >>= f') T L Z :=
  (read h y).bind fun ⟨v, _⟩ ⟨_, _⟩ ⟨⟨rfl, a⟩, b, c⟩ => e v _ _ b c a
/-- A point that holds a value may be read again. -/
theorem again {y : Low π Γ R₀} {v} (e : T y = some v) {p : On₅ π Γ α} {f : y.Ans → OnLow π Γ R₀ β} {L Z} (h : Pairs (ro laws₅) plainLow p T₅ (f v) T L Z) :
    Pairs (ro laws₅) plainLow p T₅ (low y >>= f) T L Z := fun G G' one z le => by
  rw [val_seq, low, val_call, mean_map, ro_some _ e, mean_pure]; exact h G G' one z le

/-! ## Capsules -/
variable (C : Finset (Party Γ.ρ)) (z : Stock Γ π R₀) (u : Link Γ R₀ → Shared32)
/-- The capsule to `l` with its key in the service. -/
def cap (l : Party Γ.ρ) (e : Capsule π) : Capsule π := (linkOf C z l e.1).elim e fun x => (e.1, u x)
theorem cap_fst (l e) : (cap C z u l e).1 = e.1 := by unfold cap; cases linkOf C z l e.1 <;> rfl
theorem padAt_zero (i j cm e) : padAt C 0 z u i j cm e = low (.pub (.pad i j cm (cap C z u j e))) := by unfold padAt cap; cases linkOf C z j e.1 <;> rfl
theorem tagAt_zero (i j cm e b) : tagAt C 0 z u i j cm e b = low (.pub (.tag i j cm (cap C z u j e) b)) := by unfold tagAt cap; cases linkOf C z j e.1 <;> rfl
theorem sameAt_zero (sid i j e x) : sameAt C 0 z u sid i j e x = low (.pub (.same sid i j (cap C z u i e) x)) := by unfold sameAt cap; cases linkOf C z i e.1 <;> rfl
theorem rootAt_zero (s : Sec π Γ.ρ) (sid G) : rootAt (R₀ := R₀) 0 s sid G = low (.pub (.root sid G (among s.seeds G))) := if_neg fun c => by omega
variable {C}
theorem listed_eq {l} (hl : l ∉ C) (c) : Stock.listed C True { z with key := u } l c = (linkOf C z l c).map u := by
  simp only [Stock.listed, linkOf, if_neg hl, true_and]
/-- What the service gives for an encapsulation and for a ciphertext. -/
def sealed (C : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (k : ℕ) (j : Party Γ.ρ) (ek : π.kem.EK) {Q : Type} {V : Q → Type} : Prog Q V (Capsule π) :=
  if h : j ∉ C ∧ k < R₀ then pure ((z.link (⟨k, h.2⟩, i, j)).1, 0) else closed (π.kem.encaps ek)
def opened (C : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (c : π.kem.CT) : Capsule π := (c, if linkOf C z i c = none then π.opens (z.kem i).2 c else 0)
theorem encaps_eq {i j} (hi : i ∉ C) (ne : j ≠ i) {k} (hk : k < R₀) (ek s) :
    lower C { z with key := u } i (.inr (.encaps k j ek)) s = (fun e => (cap C z u j e, s)) <$> sealed z C i k j ek := by
  simp only [lower, sealed]; split
  next h =>
    simp only [map_pure, if_neg ne.symm, listed_eq z u h.1, cap]
    rcases e : linkOf C z j (z.link (⟨k, h.2⟩, i, j)).1 with _ | x
    · simp only [linkOf, if_neg h.1, List.find?_eq_none] at e
      exact absurd (by simp [hi, ne.symm]) (e (⟨k, h.2⟩, i, j) (by simp))
    · rfl
  next h => simp only [cap, linkOf, if_pos (not_not.1 fun c => h ⟨c, hk⟩), Option.elim]
theorem decaps_eq {i} (hi : i ∉ C) (c s) : lower C { z with key := u } i (.inr (.decaps c)) s = pure ((cap C z u i (opened z C i c)).2, s) := by
  simp only [lower, listed_eq z u hi, cap, opened]
  cases linkOf C z i c <;> rfl

/-! ## The game's side -/
variable (π D) in
/-- The secrets and stored keys of a party, the register and the signed texts. -/
abbrev Below := (Secrets Γ.ρ × Stored D) × Register Γ π × Texts Γ
variable (C) (test : ℕ → Pair → Prop) (i : Party Γ.ρ) (run : ℕ)
def opL (x : Op₅ π Γ) (l : Below π D) : On₅ π Γ (x.Ans × Below π D) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (operate₅ i test run x l.1).serve (lower C { z with key := u } i) l.2
def actL (x : Act π Γ) (l : Kept π Γ.ρ × Below π D) : On₅ π Γ (x.Ans × Kept π Γ.ρ × Below π D) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (coded i x l.1).serve (opL C z u test i run) l.2
theorem opL_ora (y : Ora₅ π Γ.ρ) (l : Below π D) : opL C z u test i run (.ora y) l = (·, l) <$> rd y := by
  simp only [serve_call, opL, operate₅, ora₅, serve_map, lower, Functor.map_map]
theorem hashed_eq (y : Ora₅ π Γ.ρ) (l : Below π D) : (hashed y).serve (opL C z u test i run) l = (·, l) <$> rd y := (serve_call ..).trans (opL_ora ..)
variable {C test i run}
theorem opL_encaps {j} (hi : i ∉ C) (ne : j ≠ i) {k} (hk : k < R₀) (ek) (l : Below π D) :
    opL C z u test i run (.crypt (.encaps k j ek)) l = (fun e => (cap C z u j e, l)) <$> sealed z C i k j ek := by
  simp only [serve_call, opL, operate₅, serve_map, encaps_eq z u hi ne hk, Functor.map_map]
theorem opL_decaps (hi : i ∉ C) (c) (l : Below π D) : opL C z u test i run (.crypt (.decaps c)) l = pure ((cap C z u i (opened z C i c)).2, l) := by
  simp only [serve_call, opL, operate₅, serve_map, decaps_eq z u hi, map_pure]
theorem others_eq {f : Party Γ.ρ → Code₅ π Γ α} {g : Party Γ.ρ → On₅ π Γ α} {d} {l : Below π D}
    (e : ∀ j ≠ i, (f j).serve (opL C z u test i run) l = (·, l) <$> g j) :
    (others i d f).serve (opL C z u test i run) l = (·, l) <$> forMembers (univ.erase i) d g :=
  serve_each_still fun j => by split <;> [exact e j (ne_of_mem_erase ‹_›); rfl]
/-- Loops over the other parties. -/
theorem members {d : α} {d' : β} {f : Party Γ.ρ → On₅ π Γ α} {f' : Party Γ.ρ → OnLow π Γ R₀ β} {q : Party Γ.ρ → α → β → Prop} (h : Tie T₇ T₅ T) (base : q i d d')
    (one : ∀ j ≠ i, ∀ T₅ T', Tie T₇ T₅ T' → Le T T' → Pairs (ro laws₅) plainLow (f j) T₅ (f' j) T' fun r r' => q j r.1 r'.1 ∧ Tie T₇ r.2 r'.2 ∧ Le T' r'.2) :
    Pairs (ro laws₅) plainLow (forMembers (univ.erase i) d f) T₅ (beside i d' f') T fun r r' => (∀ j, q j (r.1 j) (r'.1 j)) ∧ Tie T₇ r.2 r'.2 ∧ Le T r'.2 :=
  Pairs.each Le.refl Le.trans (q := fun j a b _ => q j a b) (fun _ _ _ _ _ e _ => e) (fun j _ _ a b => .ite .rfl (fun c => one j (ne_of_mem_erase c) _ _ a b)
    fun c => .pure ⟨by simpa [show j = i by simpa using c] using base, a, .refl _⟩) h

variable {K : Kept π Γ.ρ} {l : Below π D} {b : Notes π Γ.ρ}
variable (C) in
/-- The party's capsules and seeds are those of the safe. -/
def Holds (K : Kept π Γ.ρ) (s : Sec π Γ.ρ) : Prop := K.sent = (fun j => (s.sent j).map (cap C z u j)) ∧ K.seeds = s.seeds
variable (i) in
/-- The roots that the party keeps stand in the table. -/
def Rooted (K : Kept π Γ.ρ) (s : Sec π Γ.ρ) (sid : Dig) (T : LowTab Γ π R₀) : Prop :=
  s.sid = some sid ∧ ∀ j, T (.pub (.root sid {i, j} (among s.seeds {i, j}))) = some (K.roots j)
theorem deal_pairs (hi : i ∉ C) (h : Tie T₇ T₅ T) {cm count keys} (hk : count < R₀) :
    Pairs (ro laws₅) plainLow (actL C z u test i run (.deal cm count keys) (K, l)) T₅ (dealing C 0 z u i cm count keys b) T fun r r' =>
      r.1.1 = r'.1.1 ∧ r.1.2.2 = l ∧ (Tie T₇ r.2 r'.2 ∧ Le T r'.2) ∧ r'.1.2.owner = b.owner ∧ ∃ s, r'.1.2.sec = update b.sec (i, cm) s ∧ s.stage = 1 ∧
        Holds C z u r.1.2.1 s := by
  simp only [actL, coded, serve_seq, serve_sample, bind_map_left, map_bind, serve_pure, map_pure, dealing]
  refine .draw _ fun s => ?_
  rw [others_eq z u (g := fun j => do
    let e ← sealed z C i count j (keys j).2; let box := Box.only i j (s + (← rd (.pad i j cm (cap C z u j e))))
    pure (some (cap C z u j e, (⟨e.1, box, ← rd (.tag i j cm (cap C z u j e) box)⟩ : Parcel π Γ.ρ)))) fun j ne => by
      simp only [hashed, op₅, serve_seq, serve_call, opL_encaps z u hi ne hk, opL_ora, bind_map_left, cap_fst, serve_pure, map_bind, map_pure], bind_map_left]
  refine (members (q := fun j a b => a = b.map fun p => (cap C z u j p.1, p.2)) h rfl fun j _ T₅ T' t _ => ?_).bind fun r r' ⟨e, t⟩ =>
    .pure ⟨funext fun j => by simp only [e j, Option.map_map]; rfl, rfl, t, rfl, _, rfl, rfl, funext fun j => by simp only [e j, Option.map_map]; rfl, by simp⟩
  simp only [padAt_zero, tagAt_zero, Nat.reduceLeDiff, false_and, if_false, sealed]
  have rest (e : Capsule π) : Pairs (ro laws₅) plainLow (do
      let pad ← rd (.pad i j cm (cap C z u j e)); let tag ← rd (.tag i j cm (cap C z u j e) (Box.only i j (s + pad)))
      pure (some (cap C z u j e, (⟨e.1, Box.only i j (s + pad), tag⟩ : Parcel π Γ.ρ)))) T₅ (do
      let pad ← low (.pub (.pad i j cm (cap C z u j e))); let tag ← low (.pub (.tag i j cm (cap C z u j e) (Box.only i j (s + pad))))
      pure (some (e, (⟨e.1, Box.only i j (s + pad), tag⟩ : Parcel π Γ.ρ)))) T'
      fun r r' => r.1 = r'.1.map (fun p => (cap C z u j p.1, p.2)) ∧ Tie T₇ r.2 r'.2 ∧ Le T' r'.2 :=
    reads t fun _ _ _ t₁ g₁ _ => reads t₁ fun _ _ _ t₂ g₂ _ => .pure ⟨rfl, t₂, g₁.trans g₂⟩
  split
  exacts [rest _, .shut _ rest]
theorem take_pairs (hi : i ∉ C) (h : Tie T₇ T₅ T) {cm cms parcels} (k : Holds C z u K (b.sec (i, cm))) :
    Pairs (ro laws₅) plainLow (actL C z u test i run (.take cm cms parcels) (K, l)) T₅ (taking C 0 z u i cm cms parcels b) T fun r r' =>
      r.1.1 = r'.1.1 ∧ r.1.2.2 = l ∧ (Tie T₇ r.2 r'.2 ∧ Le T r'.2) ∧ r'.1.2.owner = b.owner ∧ ∃ s, r'.1.2.sec = update b.sec (i, cm) s ∧
        (r.1.1 → s.stage = 2 ∧ Holds C z u r.1.2.1 s ∧ r.1.2.1.got = fun j => (s.got j).map (cap C z u i)) := by
  simp only [actL, coded, serve_seq, map_bind, serve_pure, map_pure, taking]
  have eta (c) : (c, (cap C z u i (opened z C i c)).2) = cap C z u i (opened z C i c) := Prod.ext (cap_fst C z u i (opened z C i c)).symm rfl
  rw [others_eq z u (g := fun j => do
    let p := parcels j; let e := cap C z u i (opened z C i p.ct); let box := Box.only j i p.box
    if p.tag = (← rd (.tag j i (cms j) e box)) then (fun pad => some (e, box - pad)) <$> rd (.pad j i (cms j) e) else pure none) fun j ne => by
      simp only [hashed, op₅, serve_seq, serve_call, opL_decaps z u hi, opL_ora, pure_bind, bind_map_left, map_bind]
      rw [eta]
      refine congrArg _ (funext fun tag => ?_)
      split <;> simp only [serve_map, serve_call, opL_ora, Functor.map_map, serve_pure, map_pure], bind_map_left]
  refine (members (q := fun j a b => a = b.map fun p => (cap C z u i p.1, p.2)) h rfl fun j _ T₅ T' t _ => ?_).bind fun r r' ⟨e, t⟩ => ?_
  · simp only [padAt_zero, tagAt_zero, Nat.reduceLeDiff, false_and, if_false]
    exact reads t fun _ _ _ t₁ g₁ _ => .ite .rfl (fun _ => (read' t₁ _).map fun _ _ ⟨a, c, d⟩ => ⟨by rw [a]; rfl, c, g₁.trans d⟩) fun _ => .pure ⟨rfl, t₁, g₁⟩
  have ok : (∀ j ≠ i, r.1 j ≠ none) = ∀ j ≠ i, r'.1 j ≠ none := by simp [e]
  refine .pure ⟨ok, rfl, t, rfl, _, rfl, fun a => ?_⟩
  rw [if_pos (ok ▸ a)]
  refine ⟨rfl, ⟨k.1, funext fun U => ?_⟩, funext fun j => by simp only [e j, Option.map_map]; rfl⟩
  simp only [e, k.2, Option.map_map]; rfl
theorem greet_pairs (h : Tie T₇ T₅ T) {cm sid} (k : Holds C z u K (b.sec (i, cm))) (got : K.got = fun j => ((b.sec (i, cm)).got j).map (cap C z u i)) :
    Pairs (ro laws₅) plainLow (actL C z u test i run (.greet cm sid) (K, l)) T₅ (greeting C 0 z u i cm sid b) T fun r r' =>
      r.1.1 = r'.1.1 ∧ r.1.2.2 = l ∧ (Tie T₇ r.2 r'.2 ∧ Le T r'.2) ∧ r'.1.2.owner = update b.owner (sid, i) (some cm) ∧ ∃ s, r'.1.2.sec = update b.sec (i, cm) s ∧
        s.stage = 3 ∧ Holds C z u r.1.2.1 s ∧ Rooted i r.1.2.1 s sid r'.2 := by
  simp only [actL, coded, serve_seq, map_bind, serve_map, greeting, rootAt_zero]
  rw [serve_each_still (g := fun j => rd (.root sid {i, j} (among (b.sec (i, cm)).seeds {i, j}))) fun _ => k.2 ▸ hashed_eq C z u test i run _ l, bind_map_left]
  refine (Pairs.each (I := Tie T₇) Le.refl Le.trans (q := fun j a a' T => a = a' ∧ T (.pub (.root sid {i, j} (among (b.sec (i, cm)).seeds {i, j}))) = some a')
    (fun _ _ _ _ _ e g => ⟨e.1, g _ _ e.2⟩) (fun j _ _ t _ => read t _) h).bind ?_
  rintro ⟨roots, T₅⟩ ⟨roots', T'⟩ ⟨e, t, g⟩
  obtain rfl : roots = roots' := funext fun j => (e j).1
  rw [others_eq z u (g := fun j => (K.got j).elim (pure 0) fun e => rd (.same sid i j e (roots j))) fun j _ => by
    cases K.got j <;> [rfl; exact hashed_eq ..]]
  rw [Functor.map_map, Functor.map_map, ← bind_pure_comp]
  refine (members (q := fun _ a b => a = b) t rfl fun j _ T₅ T'' t _ => ?_).bind fun r r' ⟨a, t', g'⟩ =>
    .pure ⟨funext a, rfl, ⟨t', g.trans g'⟩, rfl, _, rfl, rfl, k, rfl, fun j => g' _ _ (e j).2⟩
  rw [got]; dsimp only
  cases (b.sec (i, cm)).got j
  · exact .pure ⟨rfl, t, .refl _⟩
  · simp only [Option.map_some, Option.elim_some, Nat.reduceLeDiff, false_and, or_self, if_false, sameAt_zero]; exact read' t _
theorem meet_pairs (h : Tie T₇ T₅ T) {r : Run π Γ.ρ} {same} (k : Holds C z u K (b.sec (i, r.cm))) (rt : Rooted i K (b.sec (i, r.cm)) r.sid T) :
    Pairs (ro laws₅) plainLow (actL C z u test i run (.meet r same) (K, l)) T₅ (meeting C 0 z u i r.cm same b) T fun y y' =>
      y.1.1 = y'.1.1 ∧ y.1.2 = (K, l) ∧ (Tie T₇ y.2 y'.2 ∧ Le T y'.2) ∧ y'.1.2.owner = b.owner ∧
        ∃ s, y'.1.2.sec = update b.sec (i, r.cm) s ∧ (y.1.1 → s.stage = 4) ∧ Holds C z u K s ∧ Rooted i K s r.sid y'.2 := by
  simp only [actL, coded, serve_map, meeting, rt.1, Option.getD_some]
  rw [others_eq z u (g := fun j => (K.sent j).elim (pure none) fun x => some <$> rd (.same r.sid j i x (K.roots j))) fun j _ => by
    cases K.sent j <;> simp only [Option.elim, serve_map, hashed, op₅, serve_call, opL_ora, Functor.map_map, serve_pure, map_pure]]
  rw [Functor.map_map, Functor.map_map, ← bind_pure_comp]
  refine (members (q := fun j a (b : Prop) => b ↔ (j ≠ i → a = some (same j))) h (by simp) fun j ne T₅ T' t g => ?_).bind fun y y' ⟨a, t⟩ =>
    .pure ⟨propext (forall_congr' fun j => (a j).symm), rfl, t, rfl, _, rfl, fun c => if_pos fun j => (a j).2 (c j), k, rfl, fun j => t.2 _ _ (rt.2 j)⟩
  rw [k.1]; dsimp only
  simp only [Nat.reduceLeDiff, false_and, if_false, rootAt_zero, sameAt_zero]
  cases (b.sec (i, r.cm)).sent j
  · exact .pure ⟨by simp [ne], t, .refl _⟩
  · exact again (g _ _ (rt.2 j)) (reads t fun _ _ _ t' g' _ => .pure ⟨by simp [ne], t', g'⟩)

end Glaze.Game.Generated.Plants.Follow
