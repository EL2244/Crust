-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.SeatRead`.
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatTask
import MoulinHelped.Counted.Proof.Programs.AlgTwin
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β β' π : ℕ}
variable {t : Task G} {O : Type}

def audits : _root_.Cost.Rep (Finset ℕ) := fun s w => w = code s ∧ s ⊆ range 64
def octets (b : ℕ) : _root_.Cost.Rep (List ℕ) := fun l w => ∃ y : Bytes, l = y.map (·.val) ∧ sized b y w
def opening (β : ℕ) : _root_.Cost.Rep (List ℕ × Bytes) := fun x w =>
  sized (β + 2 ^ 12) x w ∧ x.1.length ≤ 32 ∧ (∀ τ ∈ x.1, τ < 32) ∧ (code x.2).size ≤ β
instance : _root_.Cost.Sub (opening β) (_root_.Cost.both (many (upto 31) 32) (sized β)) := ⟨fun x _ h => h.1.1 ▸
  ⟨(many_code fun τ e => ⟨rfl, Nat.lt_succ_iff.1 (h.2.2.1 τ e)⟩).le h.2.1, rfl, h.2.2.2⟩⟩
instance {x : List ℕ × Bytes} [h : Ev E v x (opening β) c m] : Ev E v x.1 (many (upto 31) 32) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, (Sub.out (r' := _root_.Cost.both (many (upto 31) 32) (sized β)) _ _ u).1, le_rfl⟩
instance {x : List ℕ × Bytes} [h : Ev E v x (opening β) c m] : Ev E v x.2 (sized β) (.comp .snd c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, (Sub.out (r' := _root_.Cost.both (many (upto 31) 32) (sized β)) _ _ u).2, le_rfl⟩
instance (priority := 430) {x : List ℕ × Bytes} [h : Ev E v x (opening β) c m] : Ev E v x (sized (β + 2 ^ 12)) c m := h.as fun _ u => u.1
section
variable {S : Finset ℕ}
instance : _root_.Cost.Sub audits (sized (2 ^ 10)) := ⟨fun _ _ h => ⟨h.1, h.1 ▸ range_size h.2⟩⟩
instance (priority := 430) [h : Ev E v S audits c m] : Ev E v S (sized (2 ^ 10)) c m := h.as (Sub.out _)
instance : Blank audits ∅ := ⟨by simp [code], by simp⟩
instance [h : Ev E v S audits c m] : Ev E v (S.sort (· ≤ ·)) (many (upto 63) 64) c m := h.as fun _ u => u.1 ▸
  (many_code fun τ e => ⟨rfl, Nat.lt_succ_iff.1 (by simpa using u.2 (by simpa using e))⟩).le (by simpa using card_le_card u.2)
instance {x : ℕ} [h : Ev E v (x ∈ S.sort (· ≤ ·)) (sized a) c m] : Ev E v (x ∈ S) (sized 2) c m := h.test (by simp)
end

section
variable {x : Message G} {r : Broadcast G} {p : Private G} {y : Outgoing G O} {q : O}
instance [h : Ev E v x body c m] : Ev E v x.sum vals (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) :=
  h.place 0 fun _ ⟨_, _, _, _, _, _, e, p⟩ => by subst e; exact p.1
instance [h : Ev E v x body c m] : Ev E v x.toCoordinator vals (.comp (placeCode 1) c) (m + (2 * 1 + 1) + 1) :=
  h.place 1 fun _ ⟨_, _, _, _, _, _, e, p⟩ => by subst e; exact p.2.1
instance [h : Ev E v x body c m] : Ev E v x.entry (mostly vals) (.comp (placeCode 2) c) (m + (2 * 2 + 1) + 1) :=
  h.place 2 fun _ ⟨_, _, _, _, _, _, e, p⟩ => by subst e; exact p.2.2.1
instance [h : Ev E v x body c m] : Ev E v x.deal (sides entries) (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) :=
  h.place 3 fun _ ⟨_, _, _, _, _, _, e, p⟩ => by subst e; exact p.2.2.2.1
instance [h : Ev E v x body c m] : Ev E v x.seeds (fits (2 ^ 26) (table (maybe (pairs 70)))) (.comp (placeCode 4) c) (m + (2 * 4 + 1) + 1) :=
  h.place 4 fun _ ⟨_, _, _, _, _, _, e, p⟩ => by subst e; exact p.2.2.2.2.1
instance [h : Ev E v x body c m] : Ev E v x.covered vals (.comp (placeCode 5) c) (m + (2 * 5 + 1) + 1) :=
  h.place 5 fun _ ⟨_, _, _, _, _, _, e, p⟩ => by subst e; exact p.2.2.2.2.2
instance [h : Ev E v r (common β) c m] : Ev E v r.sum vals (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) :=
  h.place 0 fun _ ⟨_, _, _, _, _, _, _, _, _, e, p⟩ => by subst e; exact p.1
instance [h : Ev E v r (common β) c m] : Ev E v r.word vals (.comp (placeCode 1) c) (m + (2 * 1 + 1) + 1) :=
  h.place 1 fun _ ⟨_, _, _, _, _, _, _, _, _, e, p⟩ => by subst e; exact p.2.1
instance [h : Ev E v r (common β) c m] : Ev E v r.list (sparse 0 vals) (.comp (placeCode 2) c) (m + (2 * 2 + 1) + 1) :=
  h.place 2 fun _ ⟨_, _, _, _, _, _, _, _, _, e, p⟩ => by subst e; exact p.2.2.1
instance [h : Ev E v r (common β) c m] : Ev E v r.nonces (sparse (.inr 0) nonce) (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) :=
  h.place 3 fun _ ⟨_, _, _, _, _, _, _, _, _, e, p⟩ => by subst e; exact p.2.2.2.1
instance [h : Ev E v r (common β) c m] : Ev E v r.sid (sized 514) (.comp (placeCode 4) c) (m + (2 * 4 + 1) + 1) :=
  h.place 4 fun _ ⟨_, _, _, _, _, _, _, _, _, e, p⟩ => by have g := p.2.2.2.2.1; subst g; subst e; exact ⟨rfl, Small.out r.sid⟩
instance [h : Ev E v r (common β) c m] : Ev E v r.audited audits (.comp (placeCode 5) c) (m + (2 * 5 + 1) + 1) :=
  h.place 5 fun _ ⟨_, _, _, _, _, _, _, _, _, e, p⟩ => by subst e; exact p.2.2.2.2.2.1
instance [h : Ev E v r (common β) c m] : Ev E v r.rows rows (.comp (placeCode 6) c) (m + (2 * 6 + 1) + 1) :=
  h.place 6 fun _ ⟨_, _, _, _, _, _, _, _, _, e, p⟩ => by subst e; exact p.2.2.2.2.2.2.1
instance [h : Ev E v r (common β) c m] : Ev E v r.request (opening β) (.comp (placeCode 7) c) (m + (2 * 7 + 1) + 1) :=
  h.place 7 fun _ ⟨_, _, _, _, _, _, _, _, _, e, p⟩ => by subst e; exact p.2.2.2.2.2.2.2.1
instance [h : Ev E v r (common β) c m] : Ev E v r.aux (octets β) (.comp (placeCode 8) c) (m + (2 * 8 + 1) + 1) :=
  h.place 8 fun _ ⟨_, _, _, _, _, _, _, _, _, e, p⟩ => by subst e; exact p.2.2.2.2.2.2.2.2
instance [h : Ev E v r (common β) c m] : Ev E v r.fast (sized 2) (.comp (placeCode 9) c) (m + (2 * 9 + 1) + 1) :=
  h.place 9 fun _ ⟨_, _, _, _, _, _, _, _, _, e, p⟩ => by subst e; exact ⟨rfl, Small.out r.fast⟩
instance [h : Ev E v p privE c m] : Ev E v p.named (fits (2 ^ 45) (table (maybe arcs))) (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) :=
  h.place 0 fun _ ⟨_, _, _, e, u⟩ => by subst e; exact u.1
instance [h : Ev E v p privE c m] : Ev E v p.received (sides (mostly vals)) (.comp (placeCode 1) c) (m + (2 * 1 + 1) + 1) :=
  h.place 1 fun _ ⟨_, _, _, e, u⟩ => by subst e; exact u.2.1
instance [h : Ev E v y (sent t q) c m] : Ev E v (y.body q) body (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) :=
  h.place 0 fun _ ⟨_, _, _, _, e, p⟩ => by subst e; exact p.1
instance [h : Ev E v y (sent t q) c m] : Ev E v y.echo seatSet (.comp (placeCode 1) c) (m + (2 * 1 + 1) + 1) :=
  h.place 1 fun _ ⟨_, _, _, _, e, p⟩ => by subst e; exact p.2.1
instance [h : Ev E v y (sent t q) c m] : Ev E v y.lists (sized 2) (.comp (placeCode 2) c) (m + (2 * 2 + 1) + 1) :=
  h.place 2 fun _ ⟨_, _, _, _, e, p⟩ => by subst e; exact ⟨rfl, Small.out y.lists⟩
instance [h : Ev E v y (sent t q) c m] : Ev E v y.spread (sized 2) (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) :=
  h.place 3 fun _ ⟨_, _, _, _, e, p⟩ => by subst e; exact ⟨rfl, Small.out y.spread⟩
instance [h : Ev E v y (sent t q) c m] : Ev E v y.step step (.comp (placeCode 4) c) (m + (2 * 4 + 1) + 1) :=
  h.place 4 fun _ ⟨_, _, _, _, e, p⟩ => by subst e; exact p.2.2.2.1
end

section
variable {x : KeyInfo} [h : Ev E v x record c m]
instance : Ev E v x.runNo cnt (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) := h.place 0 fun _ u => u.1.1 ▸ ⟨rfl, size_le_of_lt u.2.1⟩
instance : Ev E v x.keyNo cnt (.comp (placeCode 1) c) (m + (2 * 1 + 1) + 1) := h.place 1 fun _ u => u.1.1 ▸ ⟨rfl, size_le_of_lt u.2.2⟩
instance : Ev E v x.committee (sized (2 ^ 16)) (.comp (placeCode 2) c) (m + (2 * 2 + 1) + 1) :=
  h.place 2 fun _ ⟨⟨e, u⟩, _⟩ => by subst e; exact ⟨rfl, (le_pair (le_pair (le_pair u).2).2).1⟩
instance : Ev E v x.rho (sized 258) (.comp (placeCode 3) c) (m + (2 * 3 + 1) + 1) := h.place 3 fun _ u => u.1.1 ▸ ⟨rfl, Small.out x.rho⟩
instance : Ev E v x.t (sized (2 ^ 16)) (.comp (.comp .snd (.comp .snd (.comp .snd .snd))) c) (m + 7 + 1) :=
  h.comp fun _ ⟨⟨e, u⟩, _⟩ => by subst e; exact ⟨_, _, rfl, ⟨rfl, (le_pair (le_pair (le_pair (le_pair u).2).2).2).2⟩, le_rfl⟩
end
theorem size_T (T : Vec 6 Fq) : (code T).size ≤ 38401 := (list_size (l := List.ofFn T) fun y _ => size_fq y).trans (by rw [List.length_ofFn])

end MoulinHelped.Adaptive.Code
