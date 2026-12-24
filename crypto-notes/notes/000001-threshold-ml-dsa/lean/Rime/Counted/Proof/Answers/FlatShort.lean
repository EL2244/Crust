import Rime.Counted.Proof.Answers.FlatTrack
import Rime.Counted.Proof.Laws.Cell
open Cost Rime.Counted.Strings Rime.Encoding
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 2000
set_option maxRecDepth 8000
set_option exponentiation.threshold 7000
namespace Rime.Counted.Answers
open Classical Function Common Rime.Keygen
open Rime
open Common (Bytes Out Prog call)
open Rime.Shake (Hash Ans long)
variable {x : Caps} {I' Q' α' α β : Type} {R' : Q' → Type} {up sis : Bool} {s : Seen x} {below : Bytes → Low x R' Out} {y : Bytes}

structure Calm (p : Low x R' α) : Prop where out : Law.Calls (Sum.elim (fun _ => false) turns) p 0
theorem calm_ret {a : α} : Calm (.ret a : Low x R' α) := ⟨trivial⟩
theorem calm_bind {k : α → Low x R' β} (u : ∀ a, Calm (k a)) {p : Low x R' α} (h : Calm p) : Calm (p.bind k) := by
  obtain ⟨h⟩ := h
  induction p with
  | ret a => exact u a
  | draw l f ih => exact ⟨fun b hb => (ih b (h b hb)).out⟩
  | ask z f ih => exact ⟨h.1, fun r => by simpa only [Nat.zero_sub] using (ih r (by simpa only [Nat.zero_sub] using h.2 r)).out⟩
theorem calm_map (f : α → β) {p : Low x R' α} (h : Calm p) : Calm (f <$> p) := calm_bind (k := fun a => .ret (f a)) (fun _ => calm_ret) h
theorem calm_ask {z : Q' ⊕ Piece} {k : _ → Low x R' α} (e : Sum.elim (fun _ => false) turns z = false) (u : ∀ a, Calm (k a)) : Calm (.ask z k) :=
  ⟨by rw [e]; rfl, fun r => by simpa only [Nat.zero_sub] using (u r).out⟩
theorem calm_str (h : y.length < 128) : Sum.elim (fun _ : Q' => false) turns (.inr (.str y)) = false := decide_eq_false (by omega)
theorem calm_ora {spare : Bool} {z : Ora x.T} (n : ∀ rho, z ≠ .a rho) (h : (x.C.code z).length < 128) : Calm (own (R' := R') (oraWay x spare z)) := by
  have r (p : Piece) (e : turns p = false) (f : Encoding.Stream → z.Ans) : Calm (own (R' := R') (f <$> readStr x p)) := by
    cases p <;> exact calm_ask e fun _ => calm_ret
  have : oraWay x spare z = (x.C.reading · z) <$> readStr x (if spare ∧ ¬ z matches .h _ then .long (Data.code (1, z))
      else if x.C.sort (x.C.code z) = z then .str (x.C.code z) else .long (Data.code (0, z))) := by
    cases z; exacts [rfl, absurd rfl (n _), rfl, rfl]
  rw [this]; refine r _ ?_ _
  split_ifs; exacts [rfl, decide_eq_false (by omega), rfl]
theorem frame_long {h : String} {a : Bytes} {l : List Bytes} (e : h.length ≤ 26) : 72 + a.length + (Strings.framed l).length = (Encoding.frame h (a :: l)).length := by
  rw [frame_eq, List.length_append, padded_len e, List.flatMap_cons, List.length_append, List.length_append, le64_length, ← Nat.add_assoc, ← Nat.add_assoc]; rfl
theorem long_of {h : String} {d : Dig} {l : List Bytes} (e : h.length ≤ 26) : ¬ (Encoding.frame h (d.bytes :: l)).length < 128 := by
  rw [← frame_long e, bytes_length]; omega
theorem calm_host {z : Ora x.T} (n : ∀ rho, z ≠ .a rho) (h : (x.C.code z).length < 128) (b : ∀ y : Bytes, y.length < 128 → Calm (below y)) :
    Calm (hostOf up s below z) := by
  cases z with
  | a => exact absurd rfl (n _)
  | f y =>
    cases up; exact calm_ora n h
    simp only [hostOf, Core.read, Core.base, if_true]
    cases s.set y; swap; exact calm_ret
    cases s.g; exact calm_bind (k := .ret) (fun _ => calm_ret) (b y h)
    dsimp only [Option.elim]; split_ifs; exact calm_ret; exact calm_bind (k := .ret) (fun _ => calm_ret) (b y h)
  | s p =>
    cases up; exact calm_ora n h
    have : hostOf true s below (.s p) = own (oraWay x false (.s p)) := by
      cases p <;> first | exact congrArg own (Sim.bind_ret _) | exact absurd h (long_of (h := "rime/masked-65/commit") (by decide))
    rw [this]; exact calm_ora n h
  | h p =>
    have : hostOf up s below (.h p) = own (oraWay x up (.h p)) := by
      refine congrArg own (Eq.trans (congrArg _ (?_ : _ = Keygen.base (.h p))) (Sim.bind_ret _))
      cases p <;> try rfl
      case coin => exact absurd h (long_of (h := "rime/masked-65/dkg/coin") (by decide))
      case rho => exact absurd h (long_of (h := "rime/masked-65/dkg/rho") (by decide))
      case dealDigest => exact absurd h (long_of (h := "rime/masked-65/dkg/deal") (by decide))
      case image => exact absurd h (long_of (h := "rime/masked-65/dkg/image") (by decide))
      case pieceKey k sid C =>
        refine absurd h ?_
        change ¬ (Encoding.frame "rime/masked-65/piece/key" [k.bytes, sid.bytes, _]).length < 128
        rw [← frame_long (by decide), Strings.framed, List.flatMap_cons, List.length_append, List.length_append, bytes_length, bytes_length]; omega
    rw [this]; exact calm_ora n h
theorem calm_fatOf (h : y.length < 128) (b : ∀ y : Bytes, y.length < 128 → Calm (below y)) : Calm (fatOf up s below y) :=
  calm_ask (calm_str h) fun _ => calm_map _ (calm_host (Laws.sort_ne x y) (by rwa [Laws.code_sort]) b)
theorem calm_fips (y : Bytes) (h : y.length < 128) : Calm (own (R' := R') (oraWay x false (.f y))) := calm_ora (by intro _ e; cases e) h
theorem calm_down (y : Q') : Calm (call (R := Two R' (Piece.Ans x.L)) (.inl y)) := calm_ask rfl fun _ => calm_ret
theorem short_of (h : ¬ long (.inr y)) : y.length < 128 := by simpa [long] using h
theorem calm_dite {c : Prop} {_ : Decidable c} {t : c → Low x R' α} {e : ¬ c → Low x R' α} (h : ∀ a, Calm (t a)) (h' : ∀ a, Calm (e a)) : Calm (dite c t e) := by
  split_ifs; exacts [h _, h' _]
theorem calm_xof (X : Chain x I' R' α') [Merges x X.V] (at₀ t y) : Calm (fat x X at₀ t (.inl y)) := by
  rw [fat]; exact calm_dite (fun _ => calm_ret) fun _ => calm_ask rfl fun _ => calm_ret
theorem calm_fat (X : Chain x I' R' α') [Merges x X.V] (at₀ t) (h : ∀ y : Bytes, y.length < 128 → Calm (fat x X at₀ t (.inr y))) (z : Hash) :
    ¬ long z → Calm (fat x X at₀ t z) :=
  Sum.rec (motive := fun z => ¬ long z → Calm (fat x X at₀ t z)) (fun y _ => calm_xof X at₀ t y) (fun y c => h y (short_of c)) z
theorem calm_kem {r j m} (at₀ t) : ∀ z, ¬ long z → Calm (fat x (kemChain x r j m) at₀ t z) := calm_fat _ at₀ t fun y h => by
  rw [fat_kem]; exact calm_ask (calm_str h) fun _ => calm_map _ (calm_ora (Laws.sort_ne x y) (by rwa [Laws.code_sort]))
theorem calm_prf {r i} (at₀ t) : ∀ z, ¬ long z → Calm (fat x (prfChain x r i) at₀ t z) := calm_fat _ at₀ t fun y h => by
  rw [fat_prf at₀ t y fun _ => pure 0]; exact calm_fatOf h fun _ _ => calm_ret
theorem calm_key {r} (at₀ t) : ∀ z, ¬ long z → Calm (fat x (keyChain x r) at₀ t z) := calm_fat _ at₀ t fun y h => by rw [fat_key]; exact calm_fatOf h calm_fips
theorem calm_sis {r} (at₀ t) : ∀ z, ¬ long z → Calm (fat x (sisChain x r) at₀ t z) := calm_fat _ at₀ t fun y h => by
  rw [fat_sis]; exact calm_fatOf h fun y _ => calm_down y

def Line.gated : Line → Prop | .set _ => True | .dig _ f _ => f = .var 2
theorem calm_play {hash : ℕ → Low x R' ℕ} {av tv} : ∀ (l : List Line) D σ, 2 < D → σ 2 = 0 → (∀ e ∈ l, e.gated) → Calm (play hash av tv D l σ)
  | [], _, _, _, _, _ => calm_ret
  | e :: l, D, σ, hD, h, g => by
    have next (v) := calm_play (hash := hash) (av := av) (tv := tv) l (D + 1) (update σ D v) (by omega) (by rwa [update_of_ne (by omega)]) fun e he => g e (List.mem_cons_of_mem _ he)
    cases e with
    | set e => exact next _
    | dig use f e =>
      obtain rfl : f = .var 2 := g _ List.mem_cons_self
      rw [play, Line.play, if_neg fun c => c.2 h]; exact next _
theorem ite_le' {p : Prop} {_ : Decidable p} {a b c : ℕ} (h : a ≤ c) (h' : b ≤ c) : ite p a b ≤ c := by split_ifs; exacts [h, h']
theorem calm_set {hash : ℕ → Low x R' ℕ} {av tv D l σ} (e : X) (h : Calm (play hash av tv (D + 1) l (update σ D (e.val σ av tv)))) :
    Calm (play hash av tv D (.set e :: l) σ) := h
theorem calm_thinOf (r : 2 ≤ x.ρ.n) (h : y.length < 128) (b : Calm (below y)) : Calm (thinOf up sis s below y) := by
  refine calm_bind (fun o => calm_bind (fun σ => calm_map _ (calm_map _ ?_)) ?_) (calm_ask (calm_str h) fun _ => calm_ret)
  · have rest : Calm (restP (spec x.ρ.n up (pars x)) σ (imageOf s.d) (pb <$> below y) (cellP (spec x.ρ.n up (pars x)) σ longP)) := by
      unfold restP; split_ifs
      exacts [calm_ret, calm_ret, calm_map _ b, calm_ask rfl fun _ => calm_ret, calm_ret]
    unfold altOn; dsimp only; split_ifs
    · unfold altP; split_ifs; exacts [calm_ret, rest]
    · exact rest
  generalize ha : partsOf sis s y o = av
  have a1 : av 1 < 2 ^ 1152 := by
    have := Nat.size_le.1 (size_pack y).le
    have : short (pack y) 6657 ≤ pack y := by unfold short; split_ifs; exacts [Nat.mod_le .., Nat.zero_le _]
    rw [← ha]; exact this.trans_lt (‹_ < _›.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  have w (b e) : (when b e).gated := by cases b <;> trivial
  have z {σ : ℕ → ℕ} (h : σ 0 < 2 ^ 1152) (l) (a) : (ands (len (144 + 32 * x.ρ.n) :: a :: l)).val σ av (tabled s.d s.set) = 0 := by
    have : σ 0 / 2 ^ (8 * (144 + 32 * x.ρ.n)) = 0 := Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    simp only [ands, and', len, past, X.val, this, Nat.zero_ne_one, if_false, if_true]
  have z' {σ : ℕ → ℕ} (h : σ 1 = 0) (e) : ∃ e', when up (and' (.var 1) e) = .set e' ∧ e'.val σ av (tabled s.d s.set) = 0 := by
    cases up; exacts [⟨_, rfl, rfl⟩, ⟨_, rfl, by simp only [and', X.val, h, if_true]⟩]
  unfold prog
  refine calm_set _ (calm_set _ ?_)
  rw [z (by
    rw [update_self]; simp only [X.val]; exact lt_of_le_of_lt (ite_le' (Nat.mod_le ..) (Nat.zero_le _)) a1)]
  generalize update (fun _ => 0) 0 _ = σ₀
  obtain ⟨e', e1, e2⟩ := z' (σ := update σ₀ (0 + 1) 0) (update_self ..) (.eq (fld 72 64) (.low (.st 8) 512 512))
  rw [e1]
  refine calm_set _ (calm_play _ _ _ (by omega) ((update_self ..).trans e2) ?_)
  simp only [List.forall_mem_cons, padLine, dealLine, digLine, w, true_and, Line.gated.eq_1, Line.gated.eq_2, List.not_mem_nil, false_imp_iff, implies_true]
end Rime.Counted.Answers
