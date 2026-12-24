import Gyre.Records.Proof.TypedSeats
import Common.Tools.Calls
/-! # The calls of the oracle that the parties with typed inputs make in one move

Most steps make a few calls for each party. A dealing also checks one signature for each objection, and a round of parts draws pads for
each pair in each group, so these two are counted by the sizes of what the move names. -/
noncomputable section
namespace Gyre.Records.Typed.Tally
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Suite)
open Gyre.Keyed (Digest)
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} {α β : Type}
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- At most `n` calls of the oracle. -/
abbrev Asks (c : Code p π α) (n : ℕ) : Prop := c.Calls Sum.isRight n
namespace Asks
theorem pure (a : α) (n : ℕ) : Asks (Pure.pure a : Code p π α) n := trivial
theorem bind {c : Code p π α} {f : α → Code p π β} {a b : ℕ} (h : Asks c a) (hf : ∀ x, Asks (f x) b) : Asks (c >>= f) (a + b) :=
  Prog.Calls.bind_le h hf le_rfl
theorem mono {c : Code p π α} {a b : ℕ} (h : Asks c a) (l : a ≤ b := by omega) : Asks c b := Prog.Calls.mono h l
theorem step {c : Code p π α} {f : α → Code p π β} {a k : ℕ} (h : Asks c a) (hf : ∀ x, Asks (f x) (k - a)) (l : a ≤ k := by omega) :
    Asks (c >>= f) k := Prog.Calls.bind_le h hf (by omega)
theorem map {c : Code p π α} {f : α → β} {a : ℕ} (h : Asks c a) : Asks (f <$> c) a := Prog.Calls.map h
theorem ask (x : In p π) : Asks (Typed.ask x) 1 := Prog.Calls.call_one _
theorem hash (x : Node p π) : Asks (Typed.hash x) 1 := ask _
theorem use (x : Service p.N π) (n : ℕ) : Asks (Typed.use x) n := Prog.Calls.call_zero rfl n
theorem sample (q : PMF α) (n : ℕ) : Asks (Common.sample q : Code p π α) n := Prog.Calls.sample q n
theorem closed (c : Prog Empty Keyed.Nil α) (n : ℕ) : Asks (Keyed.closed c : Code p π α) n := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x => exact x.elim
theorem each {m : ℕ} {f : Fin m → Code p π α} {a : ℕ} (h : ∀ i, Asks (f i) a) : Asks (Common.each m f) (m * a) := Prog.Calls.each h
theorem each_sum {m : ℕ} {f : Fin m → Code p π α} {a : Fin m → ℕ} (h : ∀ i, Asks (f i) (a i)) : Asks (Common.each m f) (∑ i, a i) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    exact (h 0).bind fun _ => (ih (fun i => h i.succ)).bind (b := 0) fun _ => Asks.pure _ _
/-- A loop that calls only at the places of a set. -/
theorem each_on {m : ℕ} (S : Finset (Fin m)) {f : Fin m → Code p π α} {a : ℕ} (h : ∀ i ∈ S, Asks (f i) a) (h' : ∀ i ∉ S, Asks (f i) 0) :
    Asks (Common.each m f) (#S * a) :=
  (each_sum (a := fun i => if i ∈ S then a else 0) fun i => by split; exacts [h i ‹_›, h' i ‹_›]).mono (by simp)
theorem elim {γ : Type} (x : Option γ) {c : Code p π α} {f : γ → Code p π α} {a : ℕ} (h : Asks c a) (hf : ∀ y, Asks (f y) a) :
    Asks (x.elim c f) a := by cases x; exacts [h, hf _]
theorem ite {q : Prop} [Decidable q] {c c' : Code p π α} {a : ℕ} (h : Asks c a) (h' : Asks c' a) : Asks (if q then c else c') a :=
  Prog.Calls.ite h h'
theorem mapM {γ : Type} {f : γ → Code p π α} {a : ℕ} (h : ∀ y, Asks (f y) a) (l : List γ) : Asks (l.mapM f) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons y l ih => rw [List.mapM_cons, List.length_cons, add_mul, one_mul, add_comm]; exact (h y).bind fun _ => (ih.bind (b := 0) fun _ => Asks.pure _ _).mono
theorem mapM_count {γ : Type} {f : γ → Code p π α} {a : ℕ} (q : γ → Bool) (l : List γ) (h : ∀ y ∈ l, Asks (f y) (if q y then a else 0)) :
    Asks (l.mapM f) (l.countP q * a) := by
  induction l with
  | nil => trivial
  | cons y l ih =>
    rw [List.mapM_cons, List.countP_cons, add_mul]
    exact ((h y List.mem_cons_self).bind fun _ => (ih fun z hz => h z (List.mem_cons_of_mem _ hz)).bind (b := 0) fun _ => Asks.pure _ _).mono
      (by split <;> omega)
theorem foldlM {γ : Type} {f : α → γ → Code p π α} {a : ℕ} (h : ∀ x y, Asks (f x y) a) (l : List γ) (x : α) :
    Asks (l.foldlM f x) (l.length * a) := by
  induction l generalizing x with
  | nil => trivial
  | cons y l ih => rw [List.foldlM_cons, List.length_cons, add_mul, one_mul, add_comm]; exact (h x y).bind fun _ => ih _
end Asks

section Pieces
theorem card_le (G : Finset (Party p)) : G.card ≤ p.N := (Finset.card_le_univ G).trans (by simp)
theorem roll_few (c : Reshare.Committee p) (M) : (roll c M).length ≤ p.N := (roll_length c M).trans_le (card_le _)
theorem asks_checked (c i u d s) (n : ℕ) : Asks (checked (p := p) (π := π) enc c i u d s) n :=
  Asks.elim _ (Asks.pure _ _) fun _ => Asks.ite (Asks.pure _ _) (Asks.use _ _)
theorem asks_signedBy (c i u x s) : Asks (signedBy (p := p) (π := π) enc c i u x s) 1 := (Asks.hash x).bind (b := 0) fun _ => asks_checked enc ..
theorem asks_signOn (i u x) : Asks (signOn (p := p) (π := π) enc i u x) 1 := (Asks.hash x).bind (b := 0) fun _ => Asks.use _ _
theorem asks_tagsOn (x : Proc p π) (sid y) : Asks (tagsOn x sid y) (p.N * 2) :=
  Asks.each fun _ => Asks.elim _ (Asks.pure _ _) fun _ => (Asks.ask _).bind (b := 1) fun _ => (Asks.ask _).map
theorem asks_valid (x : Proc p π) (b : Batch p π) (y τ) : Asks (valid enc x b y τ) (p.N * 2) := Asks.map (Asks.each fun i => by
  split
  · exact Asks.pure _ _
  split
  · exact (Asks.ask _).bind (b := 1) fun _ => (Asks.ask _).map
  · exact asks_checked enc ..
  · exact Asks.pure _ _)
theorem asks_part (x : Proc p π) (sid group G b a) : Asks (part x sid group G b a) (#G * 3) := by
  have hl := (Finset.length_toList (G.erase x.party)).le.trans Finset.card_erase_le
  exact (Asks.foldlM (a := 3) (fun _ _ => ((Asks.ask _).bind fun _ => (Asks.ask _).bind fun _ =>
    (Asks.ask _).bind (b := 0) fun _ => Asks.pure _ _).mono) _ _).mono (by omega)
theorem asks_masked (sp c sid i l κ k) : Asks (masked (p := p) (π := π) sp c sid i l κ k) 1 := (Asks.ask _).map
theorem asks_gamma (sid i d) : Asks (gamma (p := p) (π := π) sid i d) 2 := (Asks.hash _).bind (a := 1) (b := 1) fun _ => Asks.ask _
theorem asks_linkTo (σ a i u c ek) : Asks (linkTo (p := p) (π := π) σ a i u c ek) 0 := by
  unfold linkTo linkAt; cases Records.seatOf π c i <;> split <;> first | exact Asks.use _ _ | exact Asks.pure _ _
theorem asks_named (c) : Asks (named (p := p) (π := π) c) 2 := (Asks.hash _).bind (a := 1) (b := 1) fun _ => (Asks.hash _).map
theorem asks_sound (u c links) : Asks (sound (p := p) (π := π) enc u c links) (p.N * 1) :=
  (Asks.each fun _ => Asks.ite (asks_signedBy enc ..) (Asks.pure _ _)).map
theorem asks_vetted (c task M hs) (os : Party p → Sigs p π) (S : Finset (Party p)) (hS : ∀ l i, (os l i).isSome → l ∈ S ∧ i ∈ S) :
    Asks (vetted enc c task M hs os) (p.N * 1 + #S * (#S * 1)) := by
  have off {l i} (h : ¬ (l ∈ S ∧ i ∈ S)) : os l i = none := Option.not_isSome_iff_eq_none.1 (mt (hS l i) h)
  refine (Asks.each fun _ => Asks.elim _ (Asks.pure _ _) fun _ => asks_signedBy enc ..).bind fun _ =>
    (Asks.each_on S (fun l _ => Asks.each_on S (fun i _ => Asks.elim _ (Asks.pure _ _) fun _ => (asks_signedBy enc ..).map) fun i hi => ?_)
      fun l hl => (Asks.each (a := 0) fun i => ?_).mono).bind (b := 0) fun _ => Asks.pure _ _
  · rw [off fun h => hi h.2]; exact Asks.pure _ _
  · rw [off fun h => hl h.1]; exact Asks.pure _ _
theorem asks_unmask (x : Proc p π) (b i w a) : Asks (unmask x b i w a) 2 := by
  unfold unmask; dsimp only
  split
  · exact Asks.mono (a := 0 + (1 + (1 + 0))) ((Asks.pure _ 0).bind fun _ => (Asks.ask _).bind (b := 1) fun _ =>
      (Asks.ask _).bind (b := 0) fun _ => Asks.pure _ _) (by norm_num)
  · exact Asks.mono (a := 0 + (1 + (1 + 0))) ((Asks.use _ 0).bind fun _ => (Asks.ask _).bind (b := 1) fun _ =>
      (Asks.ask _).bind (b := 0) fun _ => Asks.pure _ _) (by norm_num)
theorem asks_signed (c sid h s) : Asks (signed (p := p) (π := π) enc c sid h s) (p.N * 1) :=
  (Asks.each fun _ => Asks.elim _ (Asks.pure _ _) fun _ => asks_signedBy enc ..).map
theorem asks_opened (c j r b D h w) : Asks (opened (p := p) (π := π) c j r b D h w) (p.N * 1 + p.N * 2) :=
  (Asks.each fun _ => Asks.hash _).bind fun _ => (Asks.each fun _ => Asks.ite (Asks.elim _ (Asks.pure _ _) fun _ => asks_gamma ..) (Asks.pure _ _)).bind
    (b := 0) fun _ => Asks.pure _ _
theorem asks_vouching (l sid V) : Asks (vouching (p := p) (π := π) l sid V) 1 := Asks.hash _
theorem asks_sharing (l k sid V v) : Asks (sharing (p := p) (π := π) l k sid V v) 2 := (Asks.hash _).bind (a := 1) fun _ => Asks.hash _
theorem asks_allowed (c a k m σ) : Asks (allowed (p := p) (π := π) enc c a k m σ) 1 := by
  cases σ
  · exact (Asks.hash _).map
  · exact (Asks.hash _).bind (b := 0) fun _ => (Asks.each (a := 0) fun _ => asks_checked enc ..).map |>.mono
theorem asks_reach (σ) (x : Proc p π) : Asks (reach σ x) 0 :=
  (Asks.each (a := 0) fun _ => Asks.ite (asks_linkTo ..) (Asks.pure _ _)).map.mono
theorem asks_signGifts (i) (d : Duty p π) (sid V parcels) : Asks (signGifts enc i d sid V parcels) (p.N + 1) :=
  have := roll_few d.next.com fun i => if i ∈ d.next.com.members then some 0 else none
  ((Asks.mapM (a := 1) (fun _ => Asks.elim _ (Asks.pure _ _) fun _ => Asks.hash _) _).bind fun _ =>
    (asks_signOn enc ..).bind (b := 0) fun _ => Asks.pure _ _).mono (by unfold everyone; omega)
theorem asks_deal (σ) (x : Proc p π) (M hs) (os : Party p → Sigs p π) (S : Finset (Party p)) (hS : ∀ l i, (os l i).isSome → l ∈ S ∧ i ∈ S) :
    Asks (deal enc σ x M hs os) (#S * #S + 5 * p.N + 4) := by
  unfold deal; dsimp only
  refine Prog.Calls.bind_le (asks_vetted enc _ _ _ _ os S hS) (fun v => ?_) (b := p.N * 4 + 4) (by rw [mul_one, mul_one]; omega)
  split
  · exact Asks.pure _ _
  refine Asks.step (Asks.hash _) fun sid => Asks.step (Asks.sample _ 0) fun kc => ?_
  refine Asks.step (Asks.each (a := 0) fun l => by split <;> first | exact Asks.pure _ _ | exact asks_linkTo ..) fun links => ?_
  split
  · exact Asks.pure _ _
  refine Asks.step (Asks.each (a := 1) fun l => Asks.ite (Asks.ask _) (Asks.pure _ _)) fun κ => ?_
  refine Asks.step (Asks.each (a := 1) fun l => Asks.ite (Asks.ask _).map (Asks.pure _ _)) fun s => ?_
  refine Asks.step (Asks.each (a := 1) fun l => Asks.elim _ (Asks.pure _ _) fun e => (asks_masked ..).map) fun w => ?_
  have := roll_few x.duty.who.com (listed M)
  refine Asks.step (Asks.mapM (a := 1) (fun l => Asks.hash _) _) fun d => ?_
  exact Asks.step (asks_gamma ..) fun γ => Asks.step (asks_signOn enc ..) fun _ => Asks.pure _ _
theorem asks_test (x : Proc p π) (b D h w s a) : Asks (test enc mat x b D h w s a) (7 * p.N + 2) := by
  unfold test; dsimp only
  refine Prog.Calls.bind_le (asks_signed enc ..) (fun v => ?_) (b := 6 * p.N + 2) (by omega)
  split
  · exact Asks.pure _ _
  refine Prog.Calls.bind_le (asks_opened ..) (fun v => ?_) (b := 3 * p.N + 2) (by omega)
  rcases v with ⟨ok, γ⟩
  dsimp only
  split
  · exact Asks.pure _ _
  refine Prog.Calls.bind_le (Asks.each (a := 2) fun i => Asks.elim _ (Asks.pure _ _) fun _ => asks_unmask ..) (fun keys => ?_)
    (b := p.N + 2) (by omega)
  split
  · exact Prog.Calls.bind_le (Asks.each (a := 1) fun i => Asks.ite (asks_signOn enc ..) (Asks.pure _ _)) (fun _ => Asks.pure _ _) (b := 0)
      (by omega)
  refine Prog.Calls.bind_le (a := p.N * 1) (Asks.each (a := 1) fun i => by split; exacts [(Asks.ask _).map, Asks.pure _ _]) (fun pts => ?_) (b := 2) (by omega)
  split
  · split
    · exact Prog.Calls.bind_le (a := 0) (b := 1) (Asks.pure _ _) (fun m => (Asks.hash _).map) (by omega)
    · exact Prog.Calls.bind_le (a := 1) (b := 1) (Asks.hash _).map (fun m => (Asks.hash _).map) le_rfl
  · exact Asks.pure _ _
theorem asks_purposeOf (label origin old f T ids) : Asks (purposeOf (p := p) (π := π) label origin old f T ids) 2 :=
  (Asks.elim _ (Asks.pure _ _) fun _ => Asks.hash _).bind (a := 1) (b := 1) fun _ => Asks.hash _
theorem asks_enlist (σ disk i job) (c : Record p π) (links) : Asks (enlist enc σ disk i job c links) (p.N + 4) := by
  unfold enlist; dsimp only
  cases job
  · refine Asks.step (asks_named _) fun ⟨u, a⟩ => Asks.step (asks_sound enc ..) fun _ => ?_
    split
    · exact Asks.step (Asks.hash _).map fun _ => Asks.pure _ _
    · exact Asks.pure _ _
  · exact Asks.step (a := 2) (Asks.elim _ (Asks.pure _ _) fun _ => Asks.step (Asks.hash _) fun _ => Asks.step (Asks.hash _) fun _ => Asks.pure _ _)
      fun _ => Asks.pure _ _
  · refine Asks.step (asks_named _) fun ⟨u, a⟩ => Asks.step (asks_sound enc ..) fun _ => ?_
    split
    · exact Asks.step (a := 2) (Asks.elim _ (Asks.pure _ _) fun _ => Asks.step (Asks.hash _) fun _ => Asks.step (Asks.hash _) fun _ => Asks.pure _ _)
        fun _ => Asks.pure _ _
    · exact Asks.pure _ _
theorem asks_welcome (σ disk j who key) (c : Record p π) (links sid V gifts n) :
    Asks (welcome enc σ disk j who key c links sid V gifts n) (3 * p.N + 7) := by
  unfold welcome
  refine Asks.step (asks_named _) fun ⟨_, old⟩ => Asks.step (asks_named _) fun ⟨u, a⟩ => ?_
  dsimp only
  split
  swap
  · exact Asks.pure _ _
  refine Asks.step (asks_sound enc ..) fun _ => ?_
  split
  · exact Asks.pure _ _
  refine Asks.step (Asks.hash _) fun _ => Asks.step (Asks.hash _) fun _ => Asks.step (Asks.each (a := 2) fun _ => Asks.elim _ (Asks.pure _ _) fun _ =>
    Asks.step (Asks.hash _) fun _ => Asks.step (asks_signedBy enc ..) fun _ => Asks.pure _ _) fun _ => Asks.step (Asks.hash _) fun _ => Asks.pure _ _
theorem asks_receipt (k : Held p π) : Asks (receipt enc k) 1 := (asks_signOn enc ..).map
end Pieces
/-- The objections of a dealing lie among `s` parties, and a round of parts has at most `t` groups of at most `s` parties. -/
def Within (s t : ℕ) : Move p π → Prop
  | .deal _ _ _ os => ∃ S : Finset (Party p), #S ≤ s ∧ ∀ l i, (os l i).isSome → l ∈ S ∧ i ∈ S
  | .parts _ g => ∃ L : List ℕ, L.length ≤ t ∧ ∀ k < p.N, ∀ G ∈ g k, k ∈ L ∧ #G ≤ s
  | _ => True
theorem within_all (mv : Move p π) : Within p.N p.N mv := by
  cases mv
  case deal => exact ⟨univ, card_le _, fun _ _ _ => ⟨mem_univ _, mem_univ _⟩⟩
  case parts => exact ⟨List.range p.N, by simp, fun k hk G _ => ⟨List.mem_range.2 hk, card_le G⟩⟩
  all_goals trivial
/-- The calls of the oracle in one move of the parties, given those sizes. -/
def most (s t : ℕ) : Move p π → ℕ
  | .draw .. => 3 | .start .. => p.N + 6 | .receive .. => 4 * p.N + 8 | .deal .. => s * s + 5 * p.N + 4
  | .test .. => 7 * p.N + 2 | .answer .. => 2 | .parts .. => p.N * 1 + t * (s * 3) | .sums .. => 1 | .coin _ => 2
  | .vouch _ => 1 + p.N * 2 | .pass .. => 1 + (p.N * 2 + 1) | .release _ => 2 + (p.N * 2 + 2) | .take .. => p.N * 2 + (p.N * 2 + 3)
  | .message .. => 2 | .vote _ => 1 + p.N * 2 | .disclose .. => 1 + p.N * 2 | .attest .. => 0 | .approve .. => 1 | .endorse .. => 2
  | .certify .. => 0 | .status _ => 0
variable {u t : ℕ}
theorem asks_step (n : ℕ) (x : Proc p π) (b : Batch p π) (mv : Move p π) (small : Within u t mv) (s : State p π) :
    Asks (step enc mat Γ H E n x b mv s) (most u t mv) := by
  cases mv
  case answer _ l t =>
    simp only [step]; split
    · exact Prog.Calls.bind_le (a := 1) (b := 1) (asks_signedBy enc ..) (fun ok => by
        split; exacts [Asks.pure _ _, Prog.Calls.bind_le (a := 1) (b := 0) (asks_masked ..) (fun _ => Asks.pure _ _) le_rfl]) le_rfl
    · exact Asks.pure _ _
  case attest _ y => simp only [step]; split; exacts [(Asks.use _ _).map, Asks.pure _ _]
  case vote _ =>
    simp only [step]
    exact Prog.Calls.bind_le (Asks.hash _) (fun y => by split; exacts [Asks.pure _ _, (asks_tagsOn ..).map]) le_rfl
  case disclose _ τ =>
    simp only [step]
    exact Prog.Calls.bind_le (Asks.hash _) (fun y => Prog.Calls.bind_le (asks_valid enc ..) (fun _ => Asks.pure _ _) (b := 0) le_rfl) le_rfl
  case test _ D h w t a =>
    simp only [step]; split; exacts [Asks.pure _ _, (asks_test enc mat ..).map]
  case parts _ g =>
    obtain ⟨L, hL, hg⟩ := small
    have hD (V : Seen p) : (List.range #V.D).length ≤ p.N := by simpa using card_le V.D
    have few (V : Seen p) : (List.range #V.D).countP (· ∈ L) ≤ t := by
      rw [List.countP_eq_length_filter]
      exact ((List.nodup_range.filter _).subperm fun k hk => of_decide_eq_true (List.mem_filter.1 hk).2).length_le.trans hL
    simp only [step]; split
    · rename_i V _ _
      refine Prog.Calls.bind_le (a := p.N * 1) ((Asks.mapM (a := 1) (fun k => Asks.elim _ (Asks.pure _ _) fun _ => Asks.hash _) _).mono
        (by have := hD V; omega)) (fun d => ?_) le_rfl
      split
      · split
        · exact Asks.pure _ _
        · refine Prog.Calls.bind_le (a := t * (u * 3)) (b := 0) ?_ (fun _ => Asks.pure _ _) (by omega)
          refine (Asks.mapM_count (a := u * 3) (· ∈ L) _ fun k hk => ?_).mono (Nat.mul_le_mul_right _ (few V))
          have := hg k ((List.mem_range.1 hk).trans_le (card_le _))
          rcases e : g k with _ | G
          · exact Asks.pure _ _
          obtain ⟨h₁, h₂⟩ := this G e
          rw [if_pos (decide_eq_true h₁)]
          exact Asks.ite (asks_part ..).mono (Asks.pure _ _)
      · exact Asks.pure _ _
    · exact Asks.pure _ _
  case sums _ o =>
    simp only [step]; split
    · split
      · split; exacts [(Asks.hash _).map.map, Asks.pure _ _]
      · exact Asks.pure _ _
    · exact Asks.pure _ _
  case coin _ =>
    simp only [step]; split
    · split
      · exact Prog.Calls.bind_le (a := 1) (b := 1) (Asks.ask _) (fun _ => (Asks.hash _).map.map) le_rfl
      · exact Asks.pure _ _
    · exact Asks.pure _ _
  case vouch _ =>
    simp only [step]; split
    · refine Prog.Calls.bind_le (asks_vouching ..) (fun y => ?_) le_rfl
      split; exacts [(asks_tagsOn ..).map, Asks.pure _ _]
    · exact Asks.pure _ _
  case pass _ τ =>
    simp only [step]; split
    · refine Prog.Calls.bind_le (asks_vouching ..) (fun y => ?_) le_rfl
      split
      · exact Prog.Calls.bind_le (asks_valid enc ..) (fun _ => by split; exacts [(Asks.hash _).map.map, Asks.pure _ _]) le_rfl
      · exact Asks.pure _ _
    · exact Asks.pure _ _
  case message _ m σ =>
    simp only [step]; split
    · refine Prog.Calls.bind_le (b := 1) (asks_allowed enc ..) (fun ok => ?_) le_rfl
      split
      · split; exacts [(Asks.hash _).map.map, Asks.pure _ _]
      · exact Asks.pure _ _
    · exact Asks.pure _ _
  case release _ =>
    simp only [step]; split
    · refine Prog.Calls.bind_le (asks_sharing ..) (fun y => ?_) le_rfl
      split
      · exact Prog.Calls.bind_le (asks_tagsOn ..) (fun _ => Asks.pure _ _) (b := 0) (by omega)
      · refine Asks.step (asks_reach ..) fun links => ?_
        split
        swap
        · exact Asks.pure _ _
        exact Asks.step (Asks.each (a := 1) fun _ => Asks.elim _ (Asks.pure _ _) fun _ => (Asks.ask _).map) fun _ =>
          Asks.step (Asks.hash _).map fun _ => Asks.step (asks_signGifts enc ..) fun _ => Asks.pure _ _
      · exact Prog.Calls.bind_le (a := 1) (b := 0) (Asks.hash _).map (fun _ => Asks.pure _ _) (by omega)
      · exact Asks.pure _ _
    · exact Asks.pure _ _
  case take _ P τ =>
    simp only [step]; split
    · refine Prog.Calls.bind_le (Asks.each (a := 2) fun _ => asks_sharing ..) (fun y => ?_) le_rfl
      split
      · refine Prog.Calls.bind_le (asks_valid enc ..) (fun A => ?_) le_rfl
        split
        · exact Asks.pure _ _
        · refine Prog.Calls.bind_le (a := 1) (b := 2) (Asks.hash _).map (fun x' => ?_) (by omega)
          split
          · exact Prog.Calls.bind_le (a := 1) (b := 1) (Asks.hash _) (fun _ => Prog.Calls.bind_le (a := 1) (b := 0) (Asks.hash _)
              (fun _ => Asks.pure _ _) le_rfl) le_rfl
          · exact Asks.pure _ _
      · exact Asks.pure _ _
    · exact Asks.pure _ _
  all_goals (simp only [step]; split <;> exact Asks.pure _ _)
variable [Inhabited π.kem.EK] (pub : Public p.N π)
theorem asks_drive (mv : Move p π) (small : Within u t mv) (s : State p π) : Asks (drive enc mat Γ H E pub mv s) (most u t mv) := by
  unfold drive
  split
  · refine Prog.Calls.bind_le (b := 1) (asks_purposeOf ..) (fun _ => ?_) le_rfl
    split
    · exact Asks.step (Asks.use _ 0) fun _ => Asks.step (asks_signOn enc ..) fun _ => Asks.pure _ _
    · exact Asks.pure _ _
  · exact (Asks.use _ _).map
  · split
    exacts [Asks.pure _ _, Prog.Calls.bind_le (a := 1) (b := 1) (Asks.hash _) (fun _ =>
      Prog.Calls.bind_le (a := 1) (b := 0) (asks_signOn enc ..) (fun _ => Asks.pure _ _) le_rfl) le_rfl]
  · refine Prog.Calls.bind_le (b := 2) (asks_enlist enc ..) (fun ok => ?_) le_rfl
    split
    swap
    · exact Asks.pure _ _
    split
    · exact Asks.pure _ _
    exact Asks.step (Asks.closed _ 0) fun _ => Asks.step (Asks.ask _) fun _ => Asks.step (asks_signOn enc ..) fun _ => Asks.pure _ _
  · refine Prog.Calls.bind_le (b := p.N * 1 + 1) (asks_welcome enc ..) (fun ok => ?_) (by simp only [most]; omega)
    split
    swap
    · exact Asks.pure _ _
    refine Asks.step (Asks.each (a := 1) fun _ => Asks.elim _ (Asks.pure _ _) fun _ => Asks.step (Asks.use _ 0) fun _ =>
      Asks.step (Asks.ask _) fun _ => Asks.pure _ _) fun _ => ?_
    split
    · exact (asks_receipt enc _).map.mono
    · exact Asks.pure _ _
  · exact Asks.pure _ _
  · split; exacts [(Asks.hash _).map, Asks.pure _ _]
  · obtain ⟨S, hS, h⟩ := small
    exact (asks_deal enc _ _ _ _ _ S h).map.mono (by have := Nat.mul_le_mul hS hS; simp only [most]; omega)
  · exact Asks.elim _ (Asks.pure _ _) fun b => asks_step enc mat Γ H E _ _ _ _ small _
  · exact Asks.pure _ _
/-- The calls in one move, by the sizes of the code where the move keeps to them. -/
def hon (mv : Move p π) : ℕ := if Within 128 256 mv then most 128 256 mv else most p.N p.N mv
theorem hon_le {mv : Move p π} (h : Within 128 256 mv) : hon mv ≤ 7 * p.N + 2 ^ 17 := by
  rw [hon, if_pos h]; cases mv <;> simp only [most] <;> omega
theorem asks_answer (x : In p π ⊕ Move p π) (s : State p π) :
    Asks (answer enc mat Γ H E pub x s) (Sum.elim (fun _ => 1) hon x) := by
  unfold answer; split
  · exact Asks.pure _ _
  · exact (Asks.ask _).map
  · rw [Sum.elim_inr, hon]
    split
    · exact asks_drive enc mat Γ H E pub _ ‹_› _
    · exact asks_drive enc mat Γ H E pub _ (within_all _) _
end Gyre.Records.Typed.Tally
