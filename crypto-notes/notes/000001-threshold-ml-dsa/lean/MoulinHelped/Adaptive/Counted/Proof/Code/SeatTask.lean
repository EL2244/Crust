-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.SeatTask`.
import Cost.Proof.Switch
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatSet
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {α γ δ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β β' π : ℕ}
variable {t : Task G} {r r' : Cost.Rep α}

def far (t : Task G) : ℕ := match t with | .reshare _ _ ρ => ρ | _ => t.committee
def signerCount (t : Task G) : ℕ := match t with | .batch _ _ K => K.holderCount | _ => 0
def signerPoints (t : Task G) : Finset ℕ := match t with | .batch _ _ K => K.signers | _ => ∅
def spots : Cost.Rep (Finset ℕ) := fun s w => w = code s ∧ ∀ x ∈ s, x ≤ 128
theorem spots_sort {s : Finset ℕ} (h : spots s w) : many (upto 128) 129 (s.sort (· ≤ ·)) w :=
  h.1 ▸ (many_code (r := upto 128) fun x u => ⟨rfl, h.2 x (by simpa using u)⟩).le (by
    simpa using card_le_card (show s ⊆ range 129 from fun x u => mem_range.2 (Nat.lt_succ_of_le (h.2 x u))))
instance {s : Finset ℕ} [h : Ev E v s spots c m] : Ev E v (s.sort (· ≤ ·)) (many (upto 128) 129) c m := h.as fun _ => spots_sort
theorem spot_made : Made 256 fun c => ∀ E (y : Held (Cost.both (upto 128) spots)), Ev E y.w (y.a.1 ∈ y.a.2) (sized 2) c (2 ^ 14) :=
  ⟨_, fun E y => (Ev.test (p := y.a.1 ∈ y.a.2.sort (· ≤ ·)) inferInstance (by simp)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) {x : ℕ} {s : Finset ℕ} [h : Ev E v x (upto 128) c m] [h' : Ev E v s spots c' m'] :
    Ev E v (x ∈ s) (sized 2) (.comp spot_made.code (.pair c c')) (m + m' + 1 + 2 ^ 14 + 1) := call2 (f := fun x s => x ∈ s) (spot_made.spec E) h h'
def rough : Cost.Rep (Task G) := fun t w =>
  w = code t ∧ t.committee < 2 ^ 256 ∧ far t < 2 ^ 256 ∧ #t.parties ≤ 128 ∧ t.attempts ≤ 32 ∧ t.slots ≤ 63 ∧ signerCount t ≤ 128 ∧
    ∀ x ∈ signerPoints t, x ≤ 128
def amounts : Cost.Rep Size := fun K w => w = code K ∧ K.attempts ≤ 32 ∧ K.slots ≤ 63 ∧ K.holderCount ≤ 128 ∧ ∀ x ∈ K.signers, x ≤ 128
instance {K : Size} [h : Ev E v K amounts c m] : Ev E v K.attempts (upto 32) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => u.1 ▸ ⟨_, _, rfl, ⟨rfl, u.2.1⟩, le_rfl⟩
theorem pack_cases (h : t.Ok) : t.slots = 0 ∧ signerCount t = 0 ∨
    2 ≤ t.slots ∧ 2 * (t.f + t.slots - 1) + 1 ≤ #t.parties ∧ G.minBatch t.committee ≤ signerCount t ∧ signerCount t ≤ #t.parties := by
  cases t; exacts [.inl ⟨rfl, rfl⟩, h.2.2.2.2.2.2, .inl ⟨rfl, rfl⟩]
section
variable [Fair G]
theorem manned_home (h : t.Ok) : Manned G t.committee := ⟨h.2.1.mono h.1⟩
theorem manned_far (h : t.Ok) : Manned G (far t) := by
  cases t; exacts [manned_home h, manned_home h, ⟨h.2.2.2.2.2⟩]
theorem card_old (h : t.Ok) : #t.parties ≤ 128 := (card_le_card h.1).trans (card_on _)
theorem card_new (t : Task G) : #t.receivers ≤ 128 := by cases t; exacts [Nat.zero_le _, Nat.zero_le _, card_on _]
theorem tries_le (h : t.Ok) : t.attempts ≤ 32 := by cases t; exacts [Nat.zero_le _, h.2.2.2.2.1, Nat.zero_le _]
theorem t_old (h : t.Ok) : G.threshold t.committee ≤ #t.parties ∧ (t.cap.1 ≠ 2 → G.minBatch t.committee ≤ #t.parties) := by
  have e := h.2.2.1
  cases t with
  | keygen ρ => exact ⟨(le_max_left ..).trans e, fun _ => e⟩
  | batch S y K => exact ⟨(le_max_left ..).trans e.1, fun _ => e.1⟩
  | reshare S y ρ => exact ⟨e, fun u => absurd rfl u⟩
theorem task_f (h : t.Ok) : 1 ≤ t.f ∧ t.f ≤ 63 ∧ t.f + 1 ≤ #t.parties ∧ (t.cap.1 ≠ 2 → 2 * t.f + 1 ≤ #t.parties) := by
  have := f_facts (manned_home h).out; have e := t_old h
  exact ⟨this.1, f_le (manned_home h).out, by unfold Task.f; omega, fun u => (le_max_right ..).trans (e.2 u)⟩
theorem points_le (h : t.Ok) : ∀ x ∈ signerPoints t, x ≤ 128 := by
  cases t with
  | batch S y K => intro x u; obtain ⟨j, -, rfl⟩ := mem_image.1 (h.2.2.1.2.2 u); exact point_le j
  | _ => intro x u; exact absurd u (notMem_empty x)
theorem slots_le (h : t.Ok) : t.slots ≤ 63 ∧ signerCount t ≤ 128 := by have := pack_cases h; have := card_old h; have := task_f h; omega
theorem rough_of_ok (h : t.Ok) : rough t (code t) :=
  ⟨rfl, (t_le (manned_home h).out).2.2, (t_le (manned_far h).out).2.2, card_old h, tries_le h, (slots_le h).1, (slots_le h).2, points_le h⟩
instance : Cost.Sub (task (G := G)) rough := ⟨fun _ _ h => h.1.1 ▸ rough_of_ok h.2.1⟩
theorem card_seats (h : t.Ok) : #(t.parties ∪ t.receivers) ≤ 256 := by
  have := card_union_le t.parties t.receivers; have := card_old h; have := card_new t; omega
end
theorem mem_seats {j : Party G} : j ∈ seats t ↔ j ∈ t.parties ∪ t.receivers := by simp [seats, Task.partyList, Task.receiverList]
theorem old_new (h : t.Ok) : Disjoint t.parties t.receivers := by
  cases t with
  | reshare S key ρ => exact disjoint_left.2 fun j u u' => h.2.2.2.1 (by
      exact (mem_filter.1 u').2.symm.trans (mem_filter.1 (h.1 u)).2)
  | _ => exact disjoint_empty_right _
theorem nodup_seats (h : t.Ok) : (seats t).Nodup :=
  List.nodup_append.2 ⟨sort_nodup .., sort_nodup .., fun _ u _ u' e => disjoint_left.1 (old_new h) (by simpa [Task.partyList] using u) (by simpa [Task.receiverList, e] using u')⟩
theorem _root_.Cost.Ev.ok (h : Ev E v t task c m) : t.Ok := let ⟨_, _, _, u, _⟩ := h.out; u.2.1
theorem run_kind (t : Task G) : run E .fst (code t) = pure (num t.cap.1, 1) := by cases t <;> rfl
abbrev byKind (c₀ c₁ c₂ : Code) : Code := Cost.pick .fst [.comp c₀ .snd, .comp c₁ .snd, .comp c₂ .snd] 0
theorem evByKind {e : α} {c₀ c₁ c₂ : Code} (h₀ : ∀ ρ, t = .keygen ρ → Ev E (code ρ) e r c₀ n)
    (h₁ : ∀ S key K, t = .batch S key K → Ev E (code (S, key, K)) e r c₁ n)
    (h₂ : ∀ S key ρ, t = .reshare S key ρ → Ev E (code (S, key, ρ)) e r c₂ n) : Ev E (code t) e r (byKind c₀ c₁ c₂) (n + 41) := by
  have s (x y : Val) (d : Code) (h : Ev E y e r d n) : Ev E (pair x y) e r (.comp d .snd) (1 + n + 1) :=
    (ev_snd (r := fun _ u => u = y) (x := ()) rfl).comp fun _ u => u ▸ h
  cases t with
  | keygen ρ => exact (Ev.pick (run_kind _) rfl (s _ _ _ (h₀ ρ rfl))).le (by simp [Task.cap]; omega)
  | batch S key K => exact (Ev.pick (run_kind _) rfl (s _ _ _ (h₁ S key K rfl))).le (by simp [Task.cap]; omega)
  | reshare S key ρ => exact (Ev.pick (run_kind _) rfl (s _ _ _ (h₂ S key ρ rfl))).le (by
      simp [Task.cap, show Nat.size 2 = 2 by decide]; omega)
theorem task_make [Fair G] {ρ : ℕ} (h : task (.keygen ρ : Task G) w) : w.fst = num 0 ∧ sized 257 ρ w.snd :=
  h.1.1 ▸ ⟨rfl, rfl, size_le_of_lt (rough_of_ok h.2.1).2.1⟩
theorem task_batch [Fair G] {S key K} (h : task (.batch S key K : Task G) w) :
    w.fst = num 1 ∧ Cost.both seatSet (Cost.both record amounts) (S, key, K) w.snd :=
  h.1.1 ▸ ⟨rfl, ⟨rfl, (card_old h.2.1).trans (by decide)⟩, h.2.2, rfl, tries_le h.2.1, (slots_le h.2.1).1, (slots_le h.2.1).2, points_le h.2.1⟩
theorem task_hand [Fair G] {S key ρ} (h : task (.reshare S key ρ : Task G) w) :
    w.fst = num 2 ∧ Cost.both seatSet (Cost.both record (sized 257)) (S, key, ρ) w.snd :=
  h.1.1 ▸ ⟨rfl, ⟨rfl, (card_old h.2.1).trans (by decide)⟩, h.2.2, rfl, size_le_of_lt (rough_of_ok h.2.1).2.2.1⟩
namespace Seats
def keyOf (t : Task G) : Option KeyInfo := match t with | .keygen _ => none | .batch _ key _ | .reshare _ key _ => some key

variable (G) in
abbrev Grants (s : ℕ) (ρ : Cost.Rep γ) (f : γ → α) (r : Cost.Rep α) (a n : ℕ) : Prop :=
  Made s fun c => ∀ (k : Kit G) E β π [Lends E G k β π] (z : Held ρ), Ev E z.w (f z.a) r c (a + n * π)
theorem Grants.ev {ρ ρ' : Cost.Rep γ} {f : γ → α} {x : γ} (H : Grants G s ρ f r a n) [Lends E G k β π] (h : Ev E v x ρ' c m) [Cost.Sub ρ' ρ] :
    Ev E v (f x) r (.comp H.code c) (m + (a + n * π) + 1) := call1 (H.spec k E β π) h
theorem Grants.ev₂ {ρ ρ' : Cost.Rep γ} {σ σ' : Cost.Rep δ} {f : γ × δ → α} {x : γ} {y : δ} (H : Grants G s (Cost.both ρ σ) f r a n) [Lends E G k β π]
    (h : Ev E v x ρ' c m) (h' : Ev E v y σ' c' m') [Cost.Sub ρ' ρ] [Cost.Sub σ' σ] :
    Ev E v (f (x, y)) r (.comp H.code (.pair c c')) (m + m' + 1 + (a + n * π) + 1) := call2 (f := fun x y => f (x, y)) (H.spec k E β π) h h'
end Seats
export MoulinHelped.Adaptive.Code.Seats (keyOf Grants)
theorem sizes : Nat.size 2 = 2 ∧ Nat.size 4 = 3 ∧ Nat.size 8 = 4 ∧ Nat.size 16 = 5 ∧ Nat.size 3 = 2 ∧ Nat.size 32 = 6 ∧ Nat.size 63 = 6 ∧ Nat.size 64 = 7 ∧ Nat.size 127 = 7 ∧
    Nat.size 128 = 8 ∧ Nat.size 129 = 8 ∧ Nat.size 256 = 9 ∧ Nat.size 257 = 9 ∧ Nat.size 512 = 10 ∧ Nat.size 1 = 1 ∧ Nat.size 0 = 0 := by decide +kernel

variable (G)
theorem home_made : Grants G 128 rough (Task.committee (G := G)) (sized 257) 64 0 :=
  ⟨byKind .id (.comp (placeCode 2) (placeCode 1)) (.comp (placeCode 2) (placeCode 1)), fun k E _ _ _ ⟨t, _, rfl, h, _⟩ =>
    (evByKind (n := 9) (fun _ e => by subst e; exact ⟨_, 1, rfl, ⟨rfl, size_le_of_lt h⟩, by omega⟩)
      (fun _ _ _ e => by subst e; exact ⟨_, _, rfl, ⟨rfl, size_le_of_lt h⟩, le_rfl⟩)
      fun _ _ _ e => by subst e; exact ⟨_, _, rfl, ⟨rfl, size_le_of_lt h⟩, le_rfl⟩).le (by omega), by decide +kernel⟩
theorem far_made : Grants G 128 rough (far (G := G)) (sized 257) 64 0 :=
  ⟨byKind .id (.comp (placeCode 2) (placeCode 1)) (.comp .snd .snd), fun k E _ _ _ ⟨t, _, rfl, _, h, _⟩ =>
    (evByKind (n := 9) (fun _ e => by subst e; exact ⟨_, 1, rfl, ⟨rfl, size_le_of_lt h⟩, by omega⟩)
      (fun _ _ _ e => by subst e; exact ⟨_, _, rfl, ⟨rfl, size_le_of_lt h⟩, le_rfl⟩)
      fun _ _ _ e => by subst e; exact ⟨_, 3, rfl, ⟨rfl, size_le_of_lt h⟩, by omega⟩).le (by omega), by decide +kernel⟩
theorem taskTries_made : Grants G 128 rough (Task.attempts (G := G)) (upto 32) 64 0 :=
  ⟨byKind (.num 0) (placeCode 2) (.num 0), fun k E _ _ _ ⟨t, _, rfl, _, _, _, h, _⟩ =>
    (evByKind (n := 5) (fun _ e => by subst e; exact ⟨_, 1, rfl, ⟨rfl, h⟩, by omega⟩) (fun _ _ _ e => by subst e; exact ⟨_, 5, rfl, ⟨rfl, h⟩, le_rfl⟩)
      fun _ _ _ e => by subst e; exact ⟨_, 1, rfl, ⟨rfl, h⟩, by omega⟩).le (by omega), by decide +kernel⟩
theorem slots_made : Grants G 128 rough (Task.slots (G := G)) (upto 63) 64 0 :=
  ⟨byKind (.num 0) (placeCode 3) (.num 0), fun k E _ _ _ ⟨t, _, rfl, _, _, _, _, h, _⟩ =>
    (evByKind (n := 7) (fun _ e => by subst e; exact ⟨_, 1, rfl, ⟨rfl, h⟩, by omega⟩) (fun _ _ _ e => by subst e; exact ⟨_, 7, rfl, ⟨rfl, h⟩, le_rfl⟩)
      fun _ _ _ e => by subst e; exact ⟨_, 1, rfl, ⟨rfl, h⟩, by omega⟩).le (by omega), by decide +kernel⟩
theorem signerCount_made : Grants G 128 rough (signerCount (G := G)) (upto 128) 64 0 :=
  ⟨byKind (.num 0) (placeCode 4) (.num 0), fun k E _ _ _ ⟨t, _, rfl, _, _, _, _, _, h, _⟩ =>
    (evByKind (n := 9) (fun _ e => by subst e; exact ⟨_, 1, rfl, ⟨rfl, h⟩, by omega⟩) (fun _ _ _ e => by subst e; exact ⟨_, 9, rfl, ⟨rfl, h⟩, le_rfl⟩)
      fun _ _ _ e => by subst e; exact ⟨_, 1, rfl, ⟨rfl, h⟩, by omega⟩).le (by omega), by decide +kernel⟩
theorem signerPoints_made : Grants G 128 rough (signerPoints (G := G)) spots 64 0 :=
  have z : spots ∅ (num 0) := ⟨by simp [code], by simp⟩
  ⟨byKind (.num 0) (.comp (.comp .snd .snd) (.comp .snd (.comp .snd .snd))) (.num 0), fun k E _ _ _ ⟨t, _, rfl, _, _, _, _, _, _, h⟩ =>
    (evByKind (n := 9) (fun _ e => by subst e; exact ⟨_, 1, rfl, z, by omega⟩) (fun _ _ _ e => by subst e; exact ⟨_, 9, rfl, ⟨rfl, h⟩, le_rfl⟩)
      fun _ _ _ e => by subst e; exact ⟨_, 1, rfl, z, by omega⟩).le (by omega), by decide +kernel⟩
theorem old_made : Grants G 512 rough (Task.parties (G := G)) seatSet (2 ^ 11) 1 :=
  ⟨byKind on_made.code .fst .fst, fun k E β π _ ⟨t, _, rfl, g, _, h, _⟩ =>
    (evByKind (n := 2 * 257 + 1024 + π) (fun ρ e => by subst e; exact on_made.spec G k E β π 257 ρ _ ⟨rfl, size_le_of_lt g⟩)
      (fun _ _ _ e => by subst e; exact ⟨_, 1, rfl, ⟨rfl, h.trans (by decide)⟩, by omega⟩)
      fun _ _ _ e => by subst e; exact ⟨_, 1, rfl, ⟨rfl, h.trans (by decide)⟩, by omega⟩).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem new_made : Grants G 512 rough (Task.receivers (G := G)) seatSet (2 ^ 11) 1 :=
  ⟨byKind (.num 0) (.num 0) (.comp on_made.code (.comp .snd .snd)), fun k E β π _ ⟨t, _, rfl, _, g, _⟩ =>
    (evByKind (n := 3 + (2 * 257 + 1024 + π) + 1) (fun _ e => by subst e; exact ⟨_, 1, rfl, Blank.out (x := (∅ : Finset (Party G))), by omega⟩)
      (fun _ _ _ e => by subst e; exact ⟨_, 1, rfl, Blank.out (x := (∅ : Finset (Party G))), by omega⟩)
      fun _ _ ρ e => by
        subst e
        exact Ev.comp (e := ρ) (r := sized 257) ⟨_, 3, rfl, ⟨rfl, size_le_of_lt g⟩, le_rfl⟩ (on_made.spec G k E β π 257 ρ)).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
theorem key_made : Grants G 128 task (keyOf (G := G)) (maybe record) 64 0 :=
  ⟨byKind (.num 0) (.pair (.num 1) (placeCode 1)) (.pair (.num 1) (placeCode 1)), fun k E _ _ _ ⟨t, _, ⟨rfl, _⟩, _, h⟩ =>
    (evByKind (n := 6) (fun _ e => by subst e; exact ⟨_, 1, rfl, rfl, by omega⟩) (fun _ _ _ e => by subst e; exact ⟨_, 6, rfl, ⟨rfl, h⟩, le_rfl⟩)
      fun _ _ _ e => by subst e; exact ⟨_, 6, rfl, ⟨rfl, h⟩, le_rfl⟩).le (by omega), by decide +kernel⟩
variable {G}
class Tasks (ρ : Cost.Rep (Task G)) : Prop extends Cost.Sub ρ rough
instance [Fair G] : Tasks (task (G := G)) := {}
instance : Tasks (rough (G := G)) := {}
section
variable [l : Lends E G k β π] {ρ : Cost.Rep (Task G)} [h : Ev E v t ρ c m] [Tasks ρ]
instance : Ev E v t.committee (sized 257) (.comp (home_made G).code c) (m + (64 + 0 * π) + 1) := (home_made G).ev h
instance : Ev E v (far t) (sized 257) (.comp (far_made G).code c) (m + (64 + 0 * π) + 1) := (far_made G).ev h
instance : Ev E v t.attempts (upto 32) (.comp (taskTries_made G).code c) (m + (64 + 0 * π) + 1) := (taskTries_made G).ev h
instance : Ev E v t.slots (upto 63) (.comp (slots_made G).code c) (m + (64 + 0 * π) + 1) := (slots_made G).ev h
instance : Ev E v (signerCount t) (upto 128) (.comp (signerCount_made G).code c) (m + (64 + 0 * π) + 1) := (signerCount_made G).ev h
instance : Ev E v (signerPoints t) spots (.comp (signerPoints_made G).code c) (m + (64 + 0 * π) + 1) := (signerPoints_made G).ev h
instance : Ev E v t.parties seatSet (.comp (old_made G).code c) (m + (2 ^ 11 + 1 * π) + 1) := (old_made G).ev h
instance : Ev E v t.receivers seatSet (.comp (new_made G).code c) (m + (2 ^ 11 + 1 * π) + 1) := (new_made G).ev h
instance : Ev E v t.partyList (many seat 128) (.comp (old_made G).code c) (m + (2 ^ 11 + 1 * π) + 1) :=
  let ⟨_, _, _, u, _⟩ := h.out; ((old_made G).ev h).as fun _ g => seatSet_sort g (Sub.out (r' := rough) _ _ u).2.2.2.1
instance : Ev E v t.receiverList (many seat 128) (.comp (new_made G).code c) (m + (2 ^ 11 + 1 * π) + 1) :=
  ((new_made G).ev h).as fun _ g => seatSet_sort g (card_new t)
omit l in
instance : Ev E v t.cap.1 (upto 2) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => (Sub.out (r' := rough) _ _ u).1 ▸ ⟨_, _, run_kind t, ⟨rfl, by cases t <;> simp [Task.cap]⟩, le_rfl⟩
instance : Ev E v t.cap.2 (sized 257) (.comp (byKind (capCode G.maxKeys) (capCode G.maxBatches) (capCode G.maxReshares)) c) (m + (257 + 41) + 1) :=
  h.comp fun _ u => (Sub.out (r' := rough) _ _ u).1 ▸ evByKind (fun _ e => by subst e; exact (evCap (n := G.maxKeys) (Cap.out E)).as fun _ u => u.1)
    (fun _ _ _ e => by subst e; exact (evCap (n := G.maxBatches) (Cap.out E)).as fun _ u => u.1) fun _ _ _ e => by subst e; exact (evCap (n := G.maxReshares) (Cap.out E)).as fun _ u => u.1
instance : Ev E v t.row row (.comp (placeCode 1) (.comp (.box 8) (.comp (home_made G).code c))) (m + (64 + 0 * π) + 1 + π + 5) :=
  have := (home_made G).ev h; (inferInstance : Ev E v (G.params t.committee).row row _ _)
end
instance [l : Lends E G k β π] [h : Ev E v t task c m] : Ev E v (keyOf t) (maybe record) (.comp (key_made G).code c) (m + (64 + 0 * π) + 1) :=
  (key_made G).ev h
end MoulinHelped.Adaptive.Code
