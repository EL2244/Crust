import Refine.MoulinSealedBound.ChosenMoves.Witness
import Refine.MoulinSealedBound.ChosenMoves.Proof.Transfer
import Refine.MoulinSealedBound.ChosenMoves.Witness.StoresBids
import Refine.MoulinSealedBound.Keys.Witness.Stores
/-! # A run on the code that makes a key and moves it -/
noncomputable section
namespace Refine.MoulinSealedBound.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.ChosenMoves MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.MoulinSealedBound.Keys (upper_above)
open scoped ENNReal
variable {G : Setup} {α : Type}
variable {X : Tables} {e : (z : Spare G) → Spare.Ans G z} {seeds hedge : Party G → Dig} {spare : Party G × Party G → Dig}

/-! ## The code follows the game on bytes along a list of bids -/
abbrev bidding (x : Party G × Bid) : Call G := .step x.1 0 (.inr x.2)
variable (X e seeds hedge spare) in
def nexts (l : List (Party G × Bid)) (c : Config (onBytes X.K G)) : Config (onBytes X.K G) := l.foldl (fun c x => (next X e seeds hedge spare (bidding x) c).2) c
variable (wp : WishPart)
include wp
theorem nexts_base (l) {c} (h : Base X e seeds hedge spare c) :
    Base X e seeds hedge spare (nexts X e seeds hedge spare l c) ∧ (Doubled c → Doubled (nexts X e seeds hedge spare l c)) := by
  induction l generalizing c with
  | nil => exact ⟨h, id⟩
  | cons x l ih => have n := next_base wp h (bidding x); exact ⟨(ih n.1).1, fun t => (ih n.1).2 (n.2 t)⟩
theorem follows {At Mv} (l₁ : ∀ i, Lasts (At i)) (l₂ : ∀ i, Lasts (Mv i)) (hO : ∀ i ∉ G.corrupt, ∀ k ∈ [0, 1, 3], (at' X e seeds hedge spare i).Opens (At i) (Mv i) k)
    (hF : ∀ i ∉ G.corrupt, ∀ k ∈ [0, 1, 3], (at' X e seeds hedge spare i).Feeds (At i) (Mv i) k) (l) {w c}
    (h : Rel X e seeds hedge spare At Mv w c) (n : ¬ Doubled (nexts X e seeds hedge spare l c)) :
    Rel X e seeds hedge spare At Mv (l.foldl (fun w x => (World.move X (bidding x) w).2) w) (nexts X e seeds hedge spare l c) := by
  induction l generalizing w c with
  | nil => exact h
  | cons x l ih => exact ih (moved wp l₁ l₂ hO hF (bidding x) h fun t => n ((nexts_base wp l (next_base wp h.base (bidding x)).1).2 t)).2 n
omit wp
variable (X seeds hedge spare) in
/-- The start of the game on bytes. -/
def first : Config (onBytes X.K G) := ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩,
  fun i => ((((fun j => spare (Sessions.pairOf i j), hedge i), {}), { seed := seeds i, pk := RealKem.publicKeys X.K seeds }), [], []), RealKem.publicKeys X.K seeds⟩
theorem first_base : Base X e seeds hedge spare (first X seeds hedge spare) :=
  ⟨rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun i m => by simpa [first, Log.Corrupt] using m⟩
open MoulinMajority.ByteMove.Hand (Tri Sit) in
theorem handed (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) {e : (z : Spare Tri) → Spare.Ans Tri z} {seeds hedge : Sit → Dig} {spare} (hT : Suits Tri X.K) (l key ρ no rid)
    (h : Seen.Ends key ρ no rid (nexts X e seeds hedge spare l (first X seeds hedge spare))) : Handed (ends X l seeds hedge) key ρ no rid := by
  obtain ⟨At, Mv, l₁, l₂, all⟩ := parts_at us mk mv hT e seeds hedge spare
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₀, a₁₁⟩ := h
  have R := follows wp (At := At) (Mv := Mv) l₁ l₂ (fun i n k m => (all i n k m).1) (fun i n k m => (all i n k m).2) l
    (w := ⟨⟨([], ()), Tri.corrupt.toList.map .corrupt⟩, seeds, hedge, fun _ => {}, false⟩)
    ⟨first_base, by simp [first, seen, asRead, RealKem.plain, List.map_map, Function.comp_def], rfl, rfl, rfl, fun _ => ⟨rfl, .nil, fun _ => .none⟩, fun _ => rfl⟩ fun u => u.elim a₆ a₇
  have back (i k) (u : ∃ r ∈ ((seen (nexts X e seeds hedge spare l (first X seeds hedge spare))).state i).2.records, r.1 = k) :
      ∃ x ∈ ((ends X l seeds hedge).bench i).shares, x.1 = k := by
    obtain ⟨r, m, er⟩ := u
    have q := records_eq (R.desks i)
    rw [List.map_map, List.map_map] at q
    obtain ⟨x, m', e'⟩ := List.mem_map.1 (q.symm ▸ (List.mem_map_of_mem (f := fun y : Record Tri => (y.1, y.2.1)) m :) : (r.1, r.2.1) ∈ List.map _ _)
    exact ⟨x, m', (congrArg Prod.fst e').trans er⟩
  exact ⟨R.sound, R.log ▸ a₁, R.log ▸ a₂, R.log ▸ a₃, R.log ▸ a₄, R.log ▸ a₅, fun i u => back i _ (a₈ i u), fun i u => back i _ (a₉ i u), R.log ▸ a₀, fun i u k hk => R.log ▸ a₁₁ i u k hk⟩

/-! ## The run on bytes as a program over the drawn tables -/
def asking : List (Party G × Bid) → Prog (Call G) Call.Reply Unit | [] => .ret () | x :: l => .ask (bidding x) fun _ => asking l
theorem fixed_asking (wp : WishPart) (l) {c} (h : Base X e seeds hedge spare c) :
    fixed (tab X e) (((asking l).via (passed X.K)).serve (Model.static fun c => c.T - 1 : Model (onBytes X.K G)).answer c) = .pure ((), nexts X e seeds hedge spare l c) := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    exact (congrArg _ (Law.serve_bind ..)).trans ((Hop.fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_next h (bidding x))).trans ((PMF.pure_bind ..).trans
      (ih (next_base wp h (bidding x)).1))))
variable (e) in
def drawn : (z : Making.Octet G) → Prog Refine.Moulin.Point Refine.Moulin.Point.Ans (Making.Octet.Ans G z)
  | .inl z => .ask (.inl z) .ret | .inr (.inl f) => .ask (.inr f) .ret | .inr (.inr x) => .ret (e x)
theorem fixed_drawn (K r d) (p : Making.Octets G α) : fixed d (p.via (drawn e)) = fixed (tab (tablesOf K r d) e) p := by
  induction p with
  | ret a => rfl
  | draw u k ih => exact congrArg u.bind (funext ih)
  | ask z k ih => rcases z with z | z | z <;> exact ih _

/-! ## The run of six machines -/
open MoulinMajority.Sealed.OnBytes.ChosenMoves.Making.Seen
open MoulinMajority.ByteMove.Hand (Tri Sit tK tH Kind zeros privateOf)
theorem next_eq {c} (h : Base X e seeds hedge spare c) (x : Party G × Bid) (s : Short (G := G) (.inr x.2)) :
    (next X e seeds hedge spare (bidding x) c).2 = (Hop.eval (tab X e) ((Model.static fun c => c.T - 1 : Model (onBytes X.K G)).answer (.step x.1 0 (.inr x.2)) c)).2 := by
  have := Sealed.OnBytes.Keys.Making.Seen.eval_mem (tab X e) ((passed X.K (bidding x)).serve (Model.static fun c => c.T - 1 : Model (onBytes X.K G)).answer c)
  rw [fixed_next h, PMF.mem_support_pure_iff] at this
  rw [← this, passed, if_pos s]
  exact congrArg Prod.snd (Hop.eval_bind ..)
theorem pieces {t} (k : Kind t) {i n} (hn : n < takesOf t i) :
    (F t n).length ≤ 8 ∧ ∀ f ∈ F t n, (f.senders t).length ≤ 6 ∧ Form.size (f.piece t).1 ≤ 2 ^ 30 ∧ ¬ (f matches .packed _) := by
  rcases k with rfl | ⟨key, home, rfl⟩
  · have d : ∀ b, Form.size (dealForm tK b) ≤ 2 ^ 30 := by
      have w : tK.width = 2 := by rw [Task.width, dealers, kind.f]; rfl
      simp only [dealForm, w]; decide +kernel
    have hn : n < 27 := hn
    interval_cases n <;> simp [F, MoulinMajority.ByteMove.Hand.at', Task.rounds, checkRounds, Field.senders, Field.piece, olds, dealers, Seen.groups, news] <;>
      first | exact ⟨d _, d _⟩ | simp [Form.size, width]
  · have dl : (tH key).dealers = (tH key).partyList := rfl
    rw [olds'] at dl
    have d : ∀ b, Form.size (dealForm (tH key) b) ≤ 2 ^ 30 := by
      have w : (tH key).width = 2 := by rw [Task.width, dl, show (tH key).f = 1 by simp only [Task.f, Task.committee, home]; rfl]; rfl
      have e (b) : (tH key).plan.count (tH key) b = (tH ⟨0, 0, 0, 0, 0⟩).plan.count (tH ⟨0, 0, 0, 0, 0⟩) b := by
        cases b <;> rfl
      simp only [dealForm, w, e]; decide +kernel
    have hn : n < 6 := by unfold takesOf at hn; dsimp only at hn; split_ifs at hn <;> omega
    interval_cases n <;> simp [F, MoulinMajority.ByteMove.Hand.at', Task.rounds, Field.senders, Field.piece, olds', news', dl] <;>
      first | exact ⟨d _, d _⟩ | simp [Form.size, width]
theorem private_short {t} (k : Kind t) (b i) {n} (hn : n < takesOf t i) : (privateOf t (F t n) b (fun _ _ => zeros 1568) i).length < 2 ^ 40 := by
  obtain ⟨a, h⟩ := pieces k hn
  have flat {β : Type} (l : List β) (u : β → Bytes) (k m : ℕ) (hl : l.length ≤ k) (hu : ∀ x ∈ l, (u x).length ≤ m) : (l.flatMap u).length ≤ k * m := by
    rw [List.length_flatMap]
    exact (List.sum_le_card_nsmul _ m fun y my => by obtain ⟨x, mx, rfl⟩ := List.mem_map.1 my; exact hu x mx).trans (by
      rw [List.length_map, smul_eq_mul]; exact Nat.mul_le_mul_right _ hl)
  refine (flat _ _ 8 (6 * 2 ^ 31) a fun f m => ?_).trans_lt (by norm_num)
  obtain ⟨s, p, k⟩ := h f m
  refine flat _ _ 6 _ (by cases f <;> first | exact (k rfl).elim | exact (List.length_filter_le ..).trans s) fun j _ => ?_
  cases f <;> first | exact (k rfl).elim | (simp only [zeros, List.length_append, List.length_replicate, Byte.pack_length _, List.length_nil, Field.piece] at p ⊢; omega)
theorem open_short (t p joins) (k : Kind t) (h : Option.isSome joins → t ≠ tK) : Short (G := Tri) (.inr (.open p (encode (partsOf t)) 0 0 joins (roster 0) (roster 1))) := by
  have r : (roster 0).length < 2 ^ 60 ∧ (roster 1).length < 2 ^ 60 := by
    have c (ρ) : #(Tri.members ρ) ≤ 6 := (card_le_univ _).trans_eq (Fintype.card_fin _)
    have a := c 0; have b := c 1
    rw [(lists_roster zero_le_one).2.1, (lists_roster le_rfl).2.1]; omega
  rcases k with rfl | ⟨key, -, rfl⟩
  · exact ⟨by decide +kernel, fun u => (h u rfl).elim, r⟩
  · have e : partsOf (tH key) = partsOf (tH ⟨0, 0, 0, 0, 0⟩) := rfl
    have l : (encode (partsOf (tH ⟨0, 0, 0, 0, 0⟩))).length < 2 ^ 60 := by decide +kernel
    rw [e]
    refine ⟨l, fun _ => ?_, r⟩
    rw [Refine.Moulin.part, Byte.decode_encode _ (l.trans (Nat.pow_lt_pow_right (by decide) (by decide)))]; rfl
theorem feed_short (t b n j p) (k : Kind t) (hn : n < takesOf t j) : Short (G := Tri) (.inr (.feed p (.reply (replyTo t b n j)))) := by
  show (replyTo ..).length < _
  have a : (common t b n).length < 256 ^ 4 := short k b (fun _ => zeros 64) (fun _ => List.length_replicate) (takes_reach hn)
  have q := private_short k b j hn
  have z : (if n ≤ 1 then [] else zeros 48).length ≤ 48 := by split_ifs <;> simp [zeros]
  have w : (zeros (64 * Seen.places t)).length ≤ 384 := by rw [zeros, List.length_replicate]; cases t <;> simp [Seen.places]
  simp only [replyTo, List.length_append, show ∀ x, (le 4 x).length = 4 from fun _ => by simp [le]]
  omega
theorem tri_laid : Laid Tri := ⟨MoulinMajority.Witness.trio_ok 2, fun ρ => by
  by_cases h : ρ ≤ 1
  · interval_cases ρ <;> decide
  · rw [show Tri.members ρ = ∅ from eq_empty_of_forall_notMem fun j m => h (by
      have : j.val / 3 = ρ := (mem_filter.1 m).2
      have : j.val < 6 := j.2
      omega)]; simp⟩
theorem site_codes : Seen.site.Codes Tri := fun a ⟨i, hi⟩ b ⟨j, hj⟩ e => by
  have : i.val / 3 = a := (mem_filter.1 hi).2; have : j.val / 3 = b := (mem_filter.1 hj).2; have : i.val < 6 := i.2; have : j.val < 6 := j.2
  have := congrArg Fin.val e
  simp only [Fin.val_ofNat] at this; omega
theorem stores_of (wp : WishPart) (us : UsingPart) (mk : MakingPart) (mv : MovingPart) : Stores := fun wide => by
  obtain ⟨g, f, l, key, home, s, h⟩ := run_with (P := fun x => Short (G := Tri) (.inr x.2)) (fun _ => open_short) fun t b n j p => feed_short t b n j p
  have len (x : Dig) : (Seen.kem.gen x).1.length = 1568 := (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate])
  have suits : Suits Tri Seen.kem := ⟨tri_laid,
    ⟨len, fun _ _ _ => (List.length_append ..).trans (by rw [List.length_ofFn, List.length_replicate]), fun _ => Iff.rfl⟩, len, wide⟩
  refine ⟨Tri, Seen.site, Seen.kem, l, key, 1, 1, one, suits, site_codes, code_one.symm, by rw [home]; decide, by rw [home]; decide, by decide, fun r => ?_⟩
  let e : (z : Spare Tri) → Spare.Ans Tri z := fun x => tableAt g f 0 (.inr (.inr x))
  let d₀ : Refine.Moulin.Drawn := fun | .inl z => g z | .inr x => f x
  let q := ((fun y => Seen.Ends key 1 1 one y.2) <$> ((asking l).via (passed Seen.kem)).serve rule.answer start).via (drawn e)
  have eq (d) : fixed d q = .pure (Seen.Ends key 1 1 one (nexts (tablesOf Seen.kem r d) e seed 0 0 l (first (tablesOf Seen.kem r d) seed 0 0))) := by
    rw [fixed_drawn Seen.kem r d, Hop.fixed_map]
    have : start = first (tablesOf Seen.kem r d) seed 0 0 := by rw [first, show Tri.corrupt = ∅ from rfl, toList_empty]; rfl
    rw [this]
    exact (congrArg (PMF.map _) (fixed_asking (X := tablesOf Seen.kem r d) wp l first_base)).trans (PMF.pure_map ..)
  have low {β γ : Type} (p : PMF β) (f : β → PMF γ) (b a) : p b * f b a ≤ p.bind f a := by rw [PMF.bind_apply]; exact ENNReal.le_tsum (f := fun b => p b * f b a) b
  refine upper_above _ (unif (Sit → Dig) 0 * unif (Sit → Dig) seed) (mul_ne_zero ((PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _))
    ((PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _))) q d₀ ?_ (fun d => ?_) fun d => PMF.coe_le_one _ _
  · rw [eq, PMF.mem_support_pure_iff]
    refine (eq_true ?_).symm
    have t : tab (tablesOf Seen.kem r d₀) e = tableAt g f 0 := funext fun z => by rcases z with z | z | z <;> rfl
    have same (l : List (Sit × Bid)) (s : ∀ x ∈ l, Short (G := Tri) (.inr x.2)) (c) (b : Base (tablesOf Seen.kem r d₀) e seed 0 0 c) :
        nexts (tablesOf Seen.kem r d₀) e seed 0 0 l c = Seen.after (tableAt g f 0) l c := by
      induction l generalizing c with
      | nil => rfl
      | cons x l ih =>
        refine (ih (fun y m => s y (by simp [m])) _ (next_base wp b (bidding x)).1).trans (Eq.trans ?_ (after_cons _ x l c).symm)
        exact congrArg (Seen.after _ l) ((next_eq b x (s x (by simp))).trans (by rw [t]; rfl))
    rw [same l s _ first_base, show first (tablesOf Seen.kem r d₀) seed 0 0 = start by rw [first, show Tri.corrupt = ∅ from rfl, toList_empty]; rfl]
    exact h
  · rw [eq, mul_assoc]
    refine le_trans (mul_le_mul' le_rfl ?_) (low _ _ 0 True)
    refine le_trans (mul_le_mul' le_rfl ?_) (low _ (fun seed => .pure (Handed (ends (tablesOf Seen.kem r d) l seed 0) key 1 1 one)) seed True)
    by_cases c : Seen.Ends key 1 1 one (nexts (tablesOf Seen.kem r d) e seed 0 0 l (first (tablesOf Seen.kem r d) seed 0 0))
    · rw [eq_true c, eq_true (handed (X := tablesOf Seen.kem r d) wp us mk mv suits l key _ _ _ c)]
    · rw [eq_false c, PMF.pure_apply_of_ne _ _ (by simp)]; exact zero_le
end Refine.MoulinSealedBound.ChosenMoves
