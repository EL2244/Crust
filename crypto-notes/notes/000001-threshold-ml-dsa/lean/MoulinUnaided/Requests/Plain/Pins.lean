import MoulinUnaided.Requests.Plain.Statement
/-! # The win, the rules and the caps of the game with lists say what their names say

The plays of `Statement` have one key, three parties and small caps. These claims hold on each log. -/
noncomputable section
namespace MoulinUnaided.Requests.Tries.Plain.Pins
open Common Common.Threshold Common.Channels Moulin Classical MoulinUnaided.Joined
open MoulinUnaided.Lists (τ')

section
variable {O : Type} {R : O → Type} {S : Scheme τ' O R}
/-- Each request on the key and message of `f` that a party was given has an honest signer that did not answer. -/
def Waiting (w : Log S) (f : Forgery τ') : Prop := ∀ i n r, w.Started i n (.sign r) → r.share.key = f.origin.key → r.msg = f.msg →
  ∃ c ∈ r.signers, ¬ w.Corrupt c ∧ ¬ w.Answered c r
/-- All honest signers of a request on this key and message answered it. -/
def Signed (w : Log S) (key : Key) (msg : Bytes) : Prop := ∃ r : Request τ', r.share.key = key ∧ r.msg = msg ∧ (∃ c, w.Answered c r) ∧
  ∀ c ∈ r.signers, ¬ w.Corrupt c → w.Answered c r
/-- Parties 9 to 24 are corrupt, the key is born and its requests on the message wait. One signer of 17 has answered such a request, `msg` is signed under the key,
the message is signed under the born key `key`, a party was told to reshare, and no party got two requests on one batch. -/
def Busy (w : Log S) (f : Forgery τ') (key : Key) (msg : Bytes) : Prop := (∀ i, w.Corrupt i ↔ i ∈ Finset.Icc 9 24) ∧ w.Born f.origin ∧ Waiting w f ∧
  (∃ c r, r.share = f.origin ∧ r.msg = f.msg ∧ r.signers.card = 17 ∧ w.Answered c r) ∧
  Signed w f.origin.key msg ∧ Signed w key f.msg ∧ (∃ i k c a, w.Started i k (.reshare f.origin c a)) ∧ w.Born ⟨key, f.origin.com⟩ ∧
  ∀ i k k' r r' sid l l', w.Started i k (.sign r) → w.Started i k' (.sign r') → r.aux = .inr (sid, l) → r'.aux = .inr (sid, l') → k = k'
end
/-- Under a born key whose requests on the message wait for an honest signer, the win is the verifier's verdict,
whatever was asked under other keys or on other messages and whatever commands to reshare were given. -/
def Counts : Prop := ∀ (O : Type) (R : O → Type) (S : Scheme τ' O R) (f : Forgery τ') (g : Config S),
  g.log.Born f.origin → Waiting g.log f → won f g = S.verify g.log.pub f.origin.key f.msg f.sig
/-- The premises of `Counts` hold on a log of the protocol's type at 17 of 25 with 16 corrupt parties, for each forgery, each other key and each other message.
The log is written down and not played. It holds only the steps that these clauses read. -/
def Met : Prop := ∀ G Q (Z : Members) R (T : Tools (Z.setup (Finset.Icc 9 24) R)) L n (f : Forgery τ') key msg, f.origin.com = ⟨17, Finset.range 25, 0⟩ →
  key ≠ f.origin.key → msg ≠ f.msg → ∃ g : Config (heard G Q T L n).onBoard, Busy g.log f key msg
/-- A committee of a valid size with up to `T - 1` of its parties in `C`. -/
def Few (C : Finset ℕ) (c : Committee τ) : Prop := 2 ≤ c.T ∧ c.T ≤ c.parties.card ∧ c.parties.card ≤ 128 ∧ (c.parties ∩ C).card ≤ c.T - 1
/-- The premise on members holds, and the store's test passes a key generation, a resharing and a batch below the caps, where each committee has up to `T - 1` corrupt parties,
as 17 of 25 has with 16. `Refused/Level` has a list of members of this size. -/
def Bears : Prop := (∀ (Z : Members) C, (∀ i j, Z.home i = Z.home j → i < j → Z.card i < Z.card j) →
    (∀ ρ, Few C (Z.com ρ) ∨ (Z.com ρ).parties = ∅ ∧ 2 ≤ Z.T ρ ∧ Z.T ρ ≤ 128) → Z.Ok C) ∧
  (∀ G (Q : Caps) C (b : Prep) sid (h : Holding τ) c, b.named sid = none → b.count ≤ (G, Q.resharings, Q.batches) → Few C h.com → Few C c →
    (b.count.1 < G → Joined.Many.Takes G Q C b sid (.keygen c)) ∧ ∀ old S, S ⊆ h.com.parties → h.com.T ≤ S.card →
      (b.count.2.1 < Q.resharings → Joined.Many.Takes G Q C b sid (.reshare old h S c)) ∧
      (b.count.2.2 < Q.batches → ∀ k, Joined.Many.Takes G Q C b sid (.batch old h S k))) ∧
  Few (Finset.Icc 9 24) ⟨17, Finset.range 25, 0⟩
/-- The rules allow each step while the listed attempts, with those of this step, are within the cap. -/
def Rules : Prop := ∀ G Q (Z : Members) C R (T : Tools (Z.setup C R)) L n w i k x (l : Finset (ℕ × Slot)), l.card ≤ Q.attempts →
    (∀ sid h S msg a, let c : Command τ' := .sign ⟨h, S, msg, .inr (sid, a)⟩; (x = .inl c ∨ ∃ i n, w.Started i n c) → ∀ b ∈ a, (sid, b) ∈ l) →
    (board G Q T L n).allows w i k x
/-- The caps of the figure hold at `2^22` resharings, `2^55` batches, `2^60` attempts, `2^72` messages and `2^29` machines. -/
def Sizes : Prop := ∀ (Q : Caps) (Z : Members) L n m w, Q.names = 1 → Q.resharings ≤ 2 ^ 22 → Q.batches ≤ 2 ^ 55 → Q.attempts ≤ 2 ^ 60 →
  L.tries ≤ 2 ^ 22 → n ≤ 2 ^ 62 → m ≤ 2 ^ 72 → w ≤ 2 ^ 72 → Z.n ≤ 2 ^ 29 → OneKey.AtCaps Q Z L n 0 m w 0
/-- An adversary with `k` calls of the oracles and `c` other moves of any kinds meets the premise on counts, up to `c = 2^72`. The screen passes each echo
of a session that it has named. -/
def Passes : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots),
  (∀ (A : Player Q T L n κ σ X (Forgery τ')) k c, c ≤ 2 ^ 72 → c ≤ R → (∀ x, (A x).Calls (· matches .inl (.oracle _)) k) →
    (∀ x, (A x).Calls (fun y => !(y matches .inl (.oracle _))) c) → Bounded A k c c c c c) ∧
  ∀ party (w : Known T σ) i k x a tags past, T.suite.keyOf a.1 ∈ w.named → a.2 = (T.suite.keyOf a.1).2.S →
    let y : Asked Q T L n κ σ X := .inl (.step i k (.inr (x, .passed a tags past))); screen party y w = (·, w) <$> call y

theorem fewer {Q α : Type} {R : Q → Type} {p q : Q → Bool} (h : ∀ x, q x → p x) (A : Prog Q R α) : ∀ m n, A.Calls p m → m ≤ n → A.Calls q n := by
  induction A with
  | ret => exact fun _ _ _ _ => trivial
  | draw _ _ ih => exact fun _ _ c l b => ih b _ _ (c b) l
  | ask x _ ih =>
    have : (q x).toNat ≤ (p x).toNat := by cases e : q x <;> simp [h x, e]
    exact fun _ _ c l => ⟨by have := c.1; omega, fun r => ih r _ _ (c.2 r) (by have := c.1; omega)⟩
theorem passes : Passes := fun Q Z C R T L n K₀ X κ σ => by
  refine ⟨fun A k c a b o m => ?_, fun party w i k x a tags past h e => ?_⟩
  · refine ⟨fun x => fewer ?_ _ _ _ (o x) le_rfl, fun x => fewer ?_ _ _ _ (m x) le_rfl, fun x => fewer ?_ _ _ _ (m x) (by omega),
      fun x => fewer ?_ _ _ _ (m x) le_rfl, fun x => fewer ?_ _ _ _ (m x) le_rfl, fun x => fewer ?_ _ _ _ (m x) le_rfl, fun j x => fewer ?_ _ _ _ (m x) le_rfl, by omega⟩ <;>
      rintro ((_ | _ | _ | _) | _) <;> simp [Move.isOracle, realMoves]
  · simp only [screen]
    rw [if_pos ⟨h, e⟩]
    rfl
theorem counts : Counts := fun O R S f g b h => by
  have : Unsigned g.log f := fun r k m ⟨_, _, i, _, n, s, _⟩ => h i n r s k m
  simp only [won, b, this, and_true, bind_pure]
theorem busy {O : Type} {R : O → Type} (S : Scheme τ' O R) (o : S.Out) (own : ∀ i, S.card () i = i) (f : Forgery τ') (key : Key) (msg : Bytes)
    (e : f.origin.com = ⟨17, Finset.range 25, 0⟩) (hk : key ≠ f.origin.key) (hm : msg ≠ f.msg) : ∃ w : Log S, Busy w f key msg := by
  let r (k : Key) (m : Bytes) (sid : ℕ) : Request τ' := ⟨⟨k, f.origin.com⟩, Finset.Icc 7 23, m, .inr (sid, [(0, 0)])⟩
  let step (i k : ℕ) (c : Command τ') (y : List (Note τ')) : Event S := .step i k (.inl c) o y
  let w : Log S := ⟨(), [step 7 5 (.reshare f.origin f.origin.com (.inl (.reshare 5 0 (Finset.Icc 7 23) false))) [],
    step 8 4 (.sign (r key f.msg 4)) [.release []], step 7 4 (.sign (r key f.msg 4)) [.release []],
    step 8 3 (.sign (r f.origin.key msg 3)) [.release []], step 7 3 (.sign (r f.origin.key msg 3)) [.release []],
    step 7 2 (.sign (r f.origin.key f.msg 2)) [.release []], step 7 1 (.keygen f.origin.com (.inl (.keygen 1))) [.key key],
    step 7 0 (.keygen f.origin.com (.inl (.keygen 0))) [.key f.origin.key]] ++ (List.range' 9 16).map fun i => .corrupt i⟩
  have bad (i : ℕ) : w.Corrupt i ↔ i ∈ Finset.Icc 9 24 := by
    simp only [Log.Corrupt, w, step, List.mem_append, List.mem_cons, List.mem_map, List.mem_range'_1, Event.corrupt.injEq, reduceCtorEq, List.not_mem_nil, false_or,
      exists_eq_right, Finset.mem_Icc]
    omega
  have did (i k : ℕ) (x : Request τ') (h : step i k (.sign x) [.release []] ∈ w.events) : w.Answered i x :=
    ⟨[], i, own i, k, ⟨_, _, h⟩, _, _, _, h, .head _⟩
  have both (k : ℕ) (x : Key) (m : Bytes) (h₇ : step 7 k (.sign (r x m k)) [.release []] ∈ w.events) (h₈ : step 8 k (.sign (r x m k)) [.release []] ∈ w.events) : Signed w x m :=
    ⟨r x m k, rfl, rfl, ⟨7, did _ _ _ h₇⟩, fun (c : ℕ) hc hb => by
      have : c = 7 ∨ c = 8 := by
        rw [bad] at hb; simp only [r, Finset.mem_Icc] at hc hb; omega
      rcases this with rfl | rfl
      exacts [did _ _ _ h₇, did _ _ _ h₈]⟩
  have born (k : ℕ) (x : Key) (h : step 7 k (.keygen f.origin.com (.inl (.keygen k))) [.key x] ∈ w.events) : w.Born ⟨x, f.origin.com⟩ :=
    .inr ⟨7, by simp [e], 7, own 7, k, _, ⟨_, _, h⟩, _, _, _, h, .head _⟩
  have asked {i k x} (s : w.Started i k (.sign x)) : k = 4 ∧ x = r key f.msg 4 ∨ k = 3 ∧ x = r f.origin.key msg 3 ∨ i = 7 ∧ k = 2 ∧ x = r f.origin.key f.msg 2 := by
    obtain ⟨_, y, s⟩ := s
    simp [w, step] at s
    rcases s with s | s | s | s | s <;> obtain ⟨rfl, rfl, rfl, -⟩ := s <;> simp
  refine ⟨w, bad, born 0 _ (by simp [w]), fun i k x s hx hy => ?_,
    ⟨7, r f.origin.key f.msg 2, rfl, rfl, by simp [r], did 7 2 _ (by simp [w])⟩, both 3 _ _ (by simp [w]) (by simp [w]), both 4 _ _ (by simp [w]) (by simp [w]),
    ⟨7, 5, _, _, o, [], .head _⟩, born 1 _ (by simp [w]), fun i k k' x x' sid l l' s s' a a' => ?_⟩
  · rcases asked s with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, rfl⟩
    · exact absurd hx hk
    · exact absurd hy hm
    refine ⟨8, by simp [r], by simp [bad], ?_⟩
    rintro ⟨z, j, ej, k, s, -⟩
    obtain rfl : j = 8 := (own j).symm.trans ej
    have := asked s
    simp [r] at this
  · rcases asked s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> rcases asked s' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
      simp only [r, Sum.inr.injEq, Prod.mk.injEq] at a a' <;> omega
theorem met : Met := fun G Q Z R T L n f key msg e hk hm =>
  have ⟨w, h⟩ := busy (heard G Q T L n).onBoard none (fun _ => rfl) f key msg e hk hm
  ⟨⟨w, fun _ => ((.init, fun _ => none), ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, .init), (.empty, fun _ _ => False), []), .init _⟩, h⟩
theorem bears : Bears := by
  have fit {C : Finset ℕ} {c} (h : Few C c) : Fit (· ∈ C) c := by
    obtain ⟨a, b, d, e⟩ := h
    refine ⟨a, b, d, ?_⟩
    rw [Finset.filter_congr_decidable, Finset.filter_mem_eq_inter]
    omega
  refine ⟨fun Z C o h => ⟨o, fun ρ => (h ρ).imp fit id⟩, fun G Q C b sid h c e l u v => ?_, by simp only [Few]; decide⟩
  obtain ⟨l₁, l₂, l₃⟩ : b.count.1 ≤ G ∧ b.count.2.1 ≤ Q.resharings ∧ b.count.2.2 ≤ Q.batches := l
  refine ⟨fun _ => ⟨e, ?_⟩, fun old S s t => ⟨fun _ => ⟨e, ?_⟩, fun _ k => ⟨e, ?_⟩⟩⟩ <;> simp only [Joined.Many.name, Prep.nameUpTo]
  · rw [if_pos ⟨e, fit v, by simp [Prod.le_def]; omega⟩]; simp
  · rw [if_pos ⟨e, ⟨fit u, s, t, fit v⟩, by simp [Prod.le_def]; omega⟩]; simp
  · rw [if_pos ⟨e, ⟨fit u, s, t⟩, by simp [Prod.le_def]; omega⟩]; simp
theorem rules : Rules := fun G Q Z C R T L n w i k x l c h => by
  simp only [board]
  refine (Set.encard_le_encard (t := l) ?_).trans (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast c)
  rintro ⟨sid, b⟩ ⟨h', S, msg, a, m, e⟩
  exact h sid h' S msg a e b m
theorem sizes : Sizes := fun Q Z L n m w a b c d e f g h i => by
  simp only [OneKey.AtCaps]
  omega
end MoulinUnaided.Requests.Tries.Plain.Pins
