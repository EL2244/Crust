import MoulinHelped.Adaptive.OnBytes.Proof.KemSeedBox
import MoulinHelped.Proof.LinkCountZero
/-! # The step Seeded from the steps on the box -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.KemSeed
open Classical Function Shared.Games Common Common.Hop
open Common (Layer Game Nothing Gains Sends onBelow)
open MoulinHelped.KemSeed (isAsk isAsk_eq)
variable {G : Setup} (k : Kit G) (b : ℕ) {β : Type}

theorem keys_profile : (toKeys b).Profile Src.isAsk isAsk fun j => max j 1 := by
  intro x s hx
  cases x with
  | ask y =>
    by_cases h : Named y
    · exact ⟨.ask (.inl (.ask h.choose h.choose_spec.choose)) .ret, by simp only [toKeys, dif_pos h]; rfl,
        fun j => ⟨rfl, le_max_left _ _, fun _ => trivial⟩⟩
    · exact ⟨.ask (.inr (.inl y)) .ret, by simp only [toKeys, dif_neg h]; rfl, fun j => ⟨le_max_right _ _, fun _ => trivial⟩⟩
  | _ => cases hx
theorem keys_steps : (toKeys b).Steps Src.isAsk (onBelow isAsk) (fun _ => True) 0 := by
  refine ⟨fun _ => trivial, fun x s hx _ => ?_, fun _ _ _ => trivial⟩
  cases x with
  | ask y => exact absurd rfl hx
  | start t => simp only [toKeys]; split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  | read n => trivial
  | tell i => simp only [toKeys]; split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]

/-- A mark on the calls of the box alone. -/
def onSrc (c : Src → Bool) : (RingCall G ⊕ Fun) ⊕ Src → Bool := Sum.elim (fun _ => false) c
theorem calls_lift (c : Src → Bool) (p : Sf G β) : Law.Calls (onSrc c) (lift p) 0 := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun x _ => ih x
  | ask z f ih => rcases z with y | y | y; exacts [⟨le_rfl, fun r => ih r⟩, ⟨le_rfl, fun r => ih r⟩, ih _]
theorem calls_side {Q Z : Type} {R : Q → Type} {V : Z → Type} (c : Q → Bool) {Z' : Type} (e : Z' → Z) (p : Prog Z' (fun z => V (e z)) β) :
    Law.Calls (onBelow c) (p.via fun z => (.ask (.inr (e z)) .ret : Prog (Q ⊕ Z) (Two R V) _)) 0 := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun x _ => ih x
  | ask z f ih => exact ⟨le_rfl, fun r => ih r⟩
theorem calls_serve (c : Src → Bool) (p : Sq G β) : ∀ (r : Ring G) (n : ℕ), Law.Calls (onSrc c) p n → Law.Calls (onBelow c) (p.serve (inner k) r) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw q f ih => exact fun r n h x hx => ih x r n (h x hx)
  | ask z f ih =>
    intro r n h
    rcases z with (y | y) | y
    · exact calls_le (n := 0) (calls_side (V := Two Fun.Ans fun _ => Stream) c Sum.inr _) (fun a => ih _ _ _ (h.2 _)) (by simp [onSrc])
    · exact ⟨Nat.zero_le _, fun a => ih _ _ _ (h.2 _)⟩
    · exact ⟨h.1, fun a => ih _ _ _ (h.2 _)⟩
theorem calls_next (c : Src → Bool) (hr : ∀ n, c (.read n) = false) {w : ℕ} (hs : ∀ t, (c (.start t)).toNat ≤ w) (s : Safe G) (n : ℕ) :
    Law.Calls (onSrc c) (SafeS.next s n) w := by
  refine calls_le (n := w) (m := 0) ?_ (fun s => ⟨by simp [onSrc, hr], fun _ => trivial⟩) le_rfl
  split
  exacts [⟨hs _, fun _ => trivial⟩, trivial]
theorem calls_reveal (c : Src → Bool) (ht : ∀ n, c (.tell n) = false) (l : List ℕ) : ∀ s : Safe G, Law.Calls (onSrc c) (l.foldlM SafeS.reveal s) 0 := by
  induction l with
  | nil => exact fun _ => trivial
  | cons n l ih =>
    intro s
    rw [List.foldlM_cons]
    refine calls_le (n := 0) (m := 0) ?_ ih le_rfl
    unfold SafeS.reveal
    cases s.sources[n]?
    exacts [trivial, ⟨by simp [onSrc, ht], fun _ => trivial⟩]
theorem calls_answer (c : Src → Bool) (hr : ∀ n, c (.read n) = false) (ht : ∀ n, c (.tell n) = false) {w : ℕ} (hs : ∀ t, (c (.start t)).toNat ≤ w)
    (s : Safe G) (x : SecretCall G) (hx : ¬ Linking.Sec.isOra x) : Law.Calls (onSrc c) (SafeS.answer k s x) w := by
  have z (p : Sf G (x.Reply × Safe G)) := Law.calls_mono (calls_lift c p) (Nat.zero_le w)
  cases x with
  | ask f => exact absurd rfl hx
  | source h => exact Law.calls_map.2 ⟨hs _, fun _ => trivial⟩
  | nonce => exact calls_next c hr hs s 64
  | seed => exact Law.calls_map.2 (calls_next c hr hs s 64)
  | enc h =>
    rcases h with h | key
    · simp only [SafeS.answer]
      cases s.owner
      exacts [trivial, calls_le (m := 0) (calls_next c hr hs s 32) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl]
    · exact Law.calls_map.2 (calls_next c hr hs s 32)
  | fall h set pads => exact ⟨Nat.zero_le _, fun _ => Law.calls_map.2 (Law.calls_mono (calls_reveal c ht _ s) (Nat.zero_le _))⟩
  | _ => exact z _
theorem upper_steps (c : Src → Bool) (hr : ∀ n, c (.read n) = false) (ht : ∀ n, c (.tell n) = false) {w : ℕ} (hs : ∀ t, (c (.start t)).toNat ≤ w) :
    (upper k).Steps Linking.Sec.isOra (onBelow c) (fun _ => True) w :=
  ⟨fun _ => fun _ _ => trivial, fun x _ hx _ => Law.calls_iff.1 (Law.calls_map.2 (calls_serve k c _ _ _ (calls_answer k c hr ht hs _ x hx))),
    fun _ _ _ => trivial⟩
theorem upper_profile (o : Src → Bool) (ho : ∀ y, o (.ask y)) : (upper k).Profile Linking.Sec.isOra o fun j => max j 1 := by
  intro x s hx
  cases x with
  | ask f =>
    obtain ⟨s, r⟩ := s
    cases f with
    | hash y => exact ⟨.ask (.inr (.inl (.hash y))) .ret, rfl, fun j => ⟨le_max_right _ _, fun _ => trivial⟩⟩
    | g w y =>
      by_cases h : w = label "source"
      · exact ⟨.ask (.inl (.ask y)) .ret, by simp only [upper, SafeS.answer, if_pos h]; rfl, fun j => ⟨ho y, le_max_left _ _, fun _ => trivial⟩⟩
      · exact ⟨.ask (.inr (.inl (.g w y))) .ret, by simp only [upper, SafeS.answer, if_neg h]; rfl, fun j => ⟨le_max_right _ _, fun _ => trivial⟩⟩
    | prf key w y =>
      by_cases h : w = label "pair"
      · exact ⟨.ask (.inr (.inr (r.point false key y))) .ret, by simp only [upper, SafeS.answer, Safe.answer, Safe.ask, if_pos h]; rfl,
          fun j => ⟨le_max_right _ _, fun _ => trivial⟩⟩
      · exact ⟨.ask (.inr (.inl (.prf key w y))) .ret, by simp only [upper, SafeS.answer, Safe.answer, Safe.ask, if_neg h]; rfl,
          fun j => ⟨le_max_right _ _, fun _ => trivial⟩⟩
  | _ => cases hx
theorem starts (C : Linking.Caller G) {N : ℕ} (hN : Sends Linking.Sec.isOra C N) : Law.Calls Src.isStart ((upper k).run C ()) (N + 2) := by
  have st := upper_steps k (fun x => !!x.isStart) (fun _ => rfl) (fun _ => rfl) (w := 1) fun _ => le_rfl
  have := (tools.passes _ _ _ _ _ _ _ _ (upper k) _ _ _ (upper_profile k (fun x => !x.isStart) fun _ => rfl)).2.1 C _
    ((tools.owns _ _ _ _ _ _ _ _ (upper k) _ _ C N hN).1 _ _ st) ()
  simpa only [Bool.not_not, one_mul] using this
theorem near_le {a a' b b' x x' e e' : ℝ} (h : Near a' b' x e) (ha : a ≤ a') (hb : b' ≤ b) (hx : x ≤ x') (he : e ≤ e') : Near a b x' e' :=
  (Real.sqrt_le_sqrt ha).trans (h.trans (add_le_add (Real.sqrt_le_sqrt (by linarith)) hx))
theorem seeded_of (h1 : RealEarly) (h2 : EarlyKeys) (h3 : KeysMid) (h4 : MidLate) (h5 : LateFresh) : Linking.Seeded := by
  intro G k C v N n b hv hN hn hb
  have ow := tools.owns _ _ _ _ _ _ _ _ (upper k) Linking.Sec.isOra (onBelow Src.isAsk) C N hN
  have own := ow.2.2 _ n (by omega) (ow.1 _ _ (upper_steps k Src.isAsk (fun _ => rfl) (fun _ => rfl) (w := 0) fun _ => le_rfl))
  have p1 := tools.passes _ _ _ _ _ _ _ _ (upper k) _ _ _ (upper_profile k Src.isAsk fun _ => rfl)
  have v1 := p1.1 ⟨({}, { seeds := 0 })⟩ C v _ own hv
  have c := Law.calls_mono (starts k C hN) (show N + 2 ≤ b by omega)
  have pro := keys_profile b
  have zero : (toKeys b).Own Src.isAsk (onBelow isAsk) ((upper k).run C) 0 := MoulinHelped.Linking.Count.own_zero (keys_steps b) _
  rw [isAsk_eq] at pro zero
  have near := tools.keyed Dig (Fin b) Bytes (fun _ => Stream) (may b) (fun _ => unif Stream) b ((toKeys b).run ((upper k).run C)) _
    (fun x => by simp) ((tools.passes _ _ _ _ _ _ _ _ (toKeys b) _ _ _ pro).1 ⟨(0, {})⟩ _ _ _ zero v1)
  have cN : (Fintype.card Dig : ℝ) = 2 ^ 512 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
  simp only [Gains.under, max_self, mul_zero, add_zero, zero_add, one_mul, cN, Fintype.card_fin] at near
  refine near_le near ((h1 G k C).trans (h2 b _ c)) ((h3 b _ c).trans ((h4 _).trans (h5 G k C))) (le_max_right _ _) ?_
  rw [show (2 : ℝ) * 2 ^ 512 = 2 ^ 513 from (pow_succ' (2 : ℝ) 512).symm]
  exact add_le_add (le_max_right _ _) le_rfl
end MoulinHelped.Adaptive.OnBytes.KemSeed
