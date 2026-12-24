import Refine.RimeStamped.Proof.Outer.Lift
import Refine.RimeStamped.Proof.Outer.MoveTop
import Refine.RimeStamped.Proof.Outer.Rare
import Refine.RimeStamped.Proof.Outer.Same
import Rime.Mldsa87.Proof.Game.Relay
import Rime.Mldsa87.Proof.HashBytes.All
/-! # The bound on forgery in the stamped form -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Common.Hop Rime.Mldsa87.Keygen Rime.Mldsa87.Encoding
open MaskedForm.Model (Links)
open MaskedForm.Model.Small (calls_run chance_rename map_same)
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type}

theorem renamed (C : Whole.Coding (signer ρ W)) (whole l B) :
    (below (both C whole) l).chance B = (Wide.both C whole l).chance ((toBoth C whole).run B) := by
  have twice {β : Type} (p : X (signer ρ W) β) :
      p.via (both C whole).text = raise (lower ((raise (lower (p.via C.text))).via (Wide.bytes C))) := by
    rw [raise_lower, raise_lower, MaskedForm.Model.Small.via_via]; rfl
  unfold below toBoth
  refine chance_rename (Wide.both C whole l) _ _ ?_ ?_ ?_ B
  · exact twice _
  · rintro ((z | z) | y) s
    · rfl
    · rfl
    · exact (twice _).trans (map_same _).symm
  · exact fun _ _ => twice _
theorem relay_calls (c : O ⊕ Send ρ W → Bool) (w : ℕ) (h : ∀ y, 2 * (c (.inr y)).toNat ≤ w) (h' : ∀ y y', c (.inr y) = c (.inr y'))
    (y : Move ρ W) (s : Links) : Law.Calls (onBelow c) (relay (Rep := Rep) y s) w := by
  have one (y : Send ρ W) : (c (.inr y)).toNat ≤ w := by have := h y; omega
  have two (y y' : Send ρ W) : (c (.inr y')).toNat ≤ w - (c (.inr y)).toNat := by have := h y; rw [h' y' y]; omega
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _⟩ | _ <;> unfold relay
  · dsimp only; split_ifs
    · exact ⟨one _, fun _ => trivial⟩
    · trivial
  · exact ⟨one _, fun _ => trivial⟩
  · exact ⟨one _, fun _ => trivial⟩
  · exact ⟨one _, fun _ => trivial⟩
  · exact fun _ _ => ⟨one _, fun _ => trivial⟩
  · exact ⟨one _, fun _ => trivial⟩
  · dsimp only; split
    · exact ⟨one _, fun | some _ => ⟨two _ _, fun _ => trivial⟩ | none => trivial⟩
    · trivial
  · dsimp only; split
    exacts [⟨one _, fun _ => trivial⟩, trivial]
  · dsimp only; split
    exacts [⟨one _, fun _ => trivial⟩, trivial]
  · trivial

/-! ## Gains pass the layers -/
/-- The premises of the inner bound. -/
def Held {I Q α : Type} {R : Q → Type} (o : Q → Bool) (A : I → Prog Q R α) (v : Gains) (g : More) : Prop :=
  Pos v ∧ v.Plus ∧ v.Bounds o A ∧ g.Bounds o A ∧ g.Marks o A
section
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {A : I → Prog Q R α} {v : Gains} {g : More}
theorem Gained.held (h : Gained o A v g) : Held o A v g := by
  have H := Bound.layers Box.bound_holds
  obtain h | ⟨q, rfl, rfl, c⟩ | ⟨F, q, d, j, rfl, rfl, rfl, c⟩ := h
  · exact h
  · have m := (H.more _ _ _ _ _).1 A q c
    exact ⟨pos_counted q, fun _ _ _ _ _ => ⟨le_rfl, by simp only [Gains.counted]; positivity, le_rfl, by simp only [Gains.counted]; positivity⟩,
      (H.tools.meets _ _ _ _ _).1 A q c, m.1, m.2 H.counted⟩
  · have m := H.looks.2.1 _ _ _ _ _ F q d j c
    exact ⟨fun k n => ⟨fun μ hμ => ⟨((pos_quantum q d j k n).1 μ hμ).1, ((pos_quantum q d j k n).1 μ hμ).2.1, (H.looks.2.2 q d j k n).2 μ hμ⟩,
      (H.looks.2.2 q d j k n).1⟩, fun _ _ _ _ _ => by simp only [looks, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity,
      m.1, m.2.1, m.2.2 H.rule⟩
theorem more_run (L : Layer I R α I' R' α') (s₀ : L.σ) (pro : L.Profile o o' id) (first : ∀ i, Law.Calls (onBelow o') (L.first i) 0)
    (host : ∀ x s, ¬ o x → Law.Calls (onBelow o') (L.host x s) 0) (last : ∀ b s, Law.Calls (onBelow o') (L.last b s) 0) :
    (g.Bounds o A → g.Bounds o' (L.run A)) ∧ (g.Marks o A → g.Marks o' (L.run A)) := by
  have all (p : Prog Q R α) : ∀ (s : L.σ) n, L.Mine o (onBelow o') p s n := by
    induction p with
    | ret b => exact fun s _ => Law.calls_mono (last b s) (Nat.zero_le _)
    | draw p f ih => exact fun s n b _ => ih b s n
    | ask x f ih =>
      intro s n
      unfold Layer.Mine
      split_ifs with hx
      · exact fun r => ih r s n
      · exact Law.spends_of_calls (host x s hx) (Nat.zero_le _) fun r m _ => ih _ _ _
  have m := More.passes _ _ _ _ _ _ _ _ L o o' id A g 0 pro ⟨s₀⟩ fun i => Law.spends_of_calls (first i) le_rfl fun y m _ => all _ _ _
  exact ⟨m.1, m.2 ⟨1, by decide⟩⟩
theorem Held.run (L : Layer I R α I' R' α') (s₀ : L.σ) (pro : L.Profile o o' id) (first : ∀ i, Law.Calls (onBelow o') (L.first i) 0)
    (host : ∀ x s, ¬ o x → Law.Calls (onBelow o') (L.host x s) 0) (last : ∀ b s, Law.Calls (onBelow o') (L.last b s) 0)
    (h : Held o A v g) : Held o' (L.run A) v g :=
  have m := more_run (A := A) (g := g) L s₀ pro first host last
  ⟨h.1, h.2.1, MaskedForm.Model.Small.bounds_run L s₀ o o' pro first host last h.2.2.1, m.1 h.2.2.2.1, m.2 h.2.2.2.2⟩
theorem Held.named {e : Q → Q'} {back : (x : Q) → R' (e x) → R x} {f : α → α'} (same : ∀ x, o' (e x) = o x) (h : Held o A v g) :
    Held o' ((MaskedForm.Model.Moves.layer e back f I).run A) v g :=
  h.run _ () (fun x s hx => ⟨.ask (.inl (e x)) fun r => .ret (back x r), rfl, fun _ => ⟨(same x).trans hx, le_rfl, fun _ => trivial⟩⟩)
    (fun _ => trivial) (fun x s hx => ⟨show (o' (e x)).toNat ≤ 0 by simp [same, hx], fun _ => trivial⟩) fun _ _ => trivial
end
variable {w : Wire (setting ρ W)} {whole : Bool} {A : Adversary w whole} {v : Gains} {g : More} {N : ℕ}
theorem Held.inner (h : Held Sum.isLeft A v g) : Held (Wide.hashes (Joined.code w)) (inner A) v g := by
  have d : Held Sum.isLeft ((down ρ W _).run A) v g := by
    refine h.run (down ρ W _) first ?_ (fun _ => trivial) ?_ fun _ _ => trivial
    · rintro (o | y) s hx
      · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
      · cases hx
    · rintro (o | y) s hx
      · exact absurd rfl hx
      · exact relay_calls _ 0 (fun _ => le_rfl) (fun _ _ => rfl) y s
  exact d.named (f := id) (by rintro ((z | z) | y) <;> rfl)
theorem Held.moved (b : Held Sum.isLeft A v g) (h) : Held Sum.isLeft (moved h A) v g := by
  have e := b.named (f := Moves.mvOut h) (back := Moves.backCall h) (Moves.left_mv h)
  rwa [MaskedForm.Model.Moves.run_layer, ← Moves.move_named] at e
theorem sends_moved (n : Sends Sum.isLeft A N) (h) : Sends Sum.isLeft (moved h A) N := by
  have e := MaskedForm.Model.Moves.named_sends _ (Moves.backCall h) (Moves.mvOut h) (Moves.left_mv h) A N n
  rwa [← Moves.move_named] at e
theorem sends_inner (n : Sends Sum.isLeft A N) : Sends (Wide.hashes (Joined.code w)) (inner A) (2 * N) := fun i => by
  have d : Sends Sum.isLeft ((down ρ W _).run A) (2 * N) := by
    refine calls_run (down ρ W _) _ _ 2 (fun _ => trivial) ?_ (fun _ _ => trivial) n
    rintro (o | y) s
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact relay_calls _ 2 (fun _ => le_rfl) (fun _ _ => rfl) y s
  rw [← one_mul (2 * N)]
  refine calls_run (toBoth _ whole) _ _ 1 (fun _ => trivial) ?_ (fun _ _ => trivial) d i
  rintro ((z | z) | y) s <;> exact ⟨le_rfl, fun _ => trivial⟩

/-! ## The claims -/
/-- The outer game at the party h against the inner game. -/
theorem le_inner (fine : ρ.Fine) {U : PieceSet (setting ρ W)} {i} (f : Bound.Fit U i) (hw : Wired w) {k} (u : Covers W k) (pair)
    (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) : chance ⟨false, true⟩ _ k False pair A ≤
      zero W v N + (Wide.both (Joined.code w) whole (ending ρ W pair)).chance (inner A) :=
  (rare fine.1.2.2.1 (fun g a r x l => ((Joined.fit fine f).work g a r x l).1) hw k False pair A b n).trans
    ((add_comm ..).trans_le (add_le_add le_rfl ((same _ pair A (steady w whole) f.sound u).trans_eq (renamed ..))))
theorem bounded : Bounded := by
  intro ρ W Cn _ _ U i y fine km f ok bases w whole hw k pair A v g N u b n gr
  have one {W : World ρ.n} {U : PieceSet (setting ρ W)} (f : Bound.Fit U i) {w} (hw : Wired w) (u : Covers W k) {A : Adversary w whole}
      (b : Held Sum.isLeft A v g) (n : Sends Sum.isLeft A N) (gr : Joined.growth W whole g (2 * N) ≤ 8 * y.s ^ 2) :
      chance ⟨false, true⟩ _ k False pair A ≤ atParty U i y A v g N := by
    obtain ⟨p, l, a, c, d⟩ := b.inner
    have e := Joined.all.1.1 ρ W Cn U i y fine km f ok bases w whole hw _ v g _ p l a c d (sends_inner n) gr
    refine (le_inner fine f hw u pair b.2.2.1 n).trans (add_le_add le_rfl ?_)
    cases pair
    exacts [e.1, e.2]
  refine ⟨one f hw u b.held n gr, (Moves.least fine.1 hw A ..).trans (sum_le_sum fun h hh => ?_)⟩
  exact one (W := counting W h) ⟨(mem_sdiff.1 hh).2, f.sub, f.lead, f.small, f.tokens, f.sound⟩ (Moves.wired_mv h w hw) u
    (b.held.moved h) (sends_moved n h) gr
theorem lifts : Lifts := fun _ _ w whole =>
  ⟨lifted_down (Φ := shakes w whole) _ _ (fun z => by cases z <;> rfl) (fun _ => nofun) fun z _ => by cases z <;> rfl, lifted_moved w whole,
    fun _ _ n => ⟨sends_inner n, sends_moved n⟩⟩
set_option exponentiation.threshold 600 in
theorem small : Small := by
  intro e he W w whole U i Cn _ _ O v k pair F q d h N hw f cap u cl pr ins caps n
  have fine := (Num.holds e he).1
  obtain ⟨-, -, n5, -, -, -, -, -, wk, -⟩ := Bound.row_facts e he
  have one {W : World e.row.n} {U : PieceSet (setting e.row W)} {w : Wire (setting e.row W)} (hw : Wired w) (f : Bound.Fit U i)
      (cap : Bound.Capped W) (u : Covers W k) (pr : 1 / 2 ≤ Box.passRate (setting e.row W))
      (F : _root_.Quantum.Attacker _ _ (Replies (shakes w whole)) (Output e.row W)) (caps : F.Caps Sum.isLeft 1 q d h)
      (n : Sends Sum.isLeft F.shadow N) (hard : Hard U i O v F.shadow) : chance ⟨false, true⟩ _ k False pair F.shadow ≤ 1 / 2 ^ 62 := by
    obtain ⟨_, _, _, _, _, -, -, lift⟩ := (lifts e.row W w whole).1
    obtain ⟨sh, caps', -⟩ := lift F q d h caps
    have s := Joined.all.2.1 e he W w whole U i Cn O v _ q d h (2 * N) hw f cap ⟨ins, caps', sh ▸ sends_inner n⟩ cl pr (sh ▸ hard)
    rw [sh] at s
    have b := (Gained.held (.inr (.inr ⟨F, q, d, h, rfl, rfl, rfl, caps⟩))).2.2.1
    have M : calls (setting e.row W) (signerWork e.row) N ≤ 2 ^ 113 :=
      (Nat.mul_le_mul (Bound.work_le (G := setting e.row W) n5 wk) (show N + 2 ≤ 2 ^ 94 by have := ins.2.2.2.2; omega)).trans (by norm_num)
    have z : zero W (looks q d h) N ≤ 2 ^ 157 * (1 / 2 ^ 256) :=
      max_le (by positivity) ((Joined.low_looks ins).search 1 (by norm_num) _ (by omega) _ (by norm_num))
    refine (le_inner fine f hw u pair b n).trans ((add_le_add z (show _ ≤ 1 / 2 ^ 63 from ?_)).trans (by norm_num))
    cases pair
    exacts [s.1, s.2]
  refine ⟨one hw f cap u pr F caps n, fun hard => (Moves.least fine.1 hw _ ..).trans ?_⟩
  refine (sum_le_card_nsmul _ _ (1 / 2 ^ 62) fun j hj => ?_).trans ?_
  · obtain ⟨_, _, _, _, _, -, -, lift⟩ := (lifts e.row W w whole).2.1 j
    obtain ⟨sh, caps', -⟩ := lift F q d h caps
    rw [← sh]
    exact one (W := counting W j) (Moves.wired_mv j w hw) ⟨(mem_sdiff.1 hj).2, f.sub, f.lead, f.small, f.tokens, f.sound⟩ cap u pr _ caps'
      (sh ▸ sends_moved n j) (sh ▸ hard j (mem_sdiff.1 hj).2)
  · have c : (#(univ \ W.C) : ℝ) ≤ 5 := by exact_mod_cast (card_le_univ _).trans (by simpa using n5)
    rw [nsmul_eq_mul]; linarith [mul_le_mul_of_nonneg_right c (show (0 : ℝ) ≤ 1 / 2 ^ 62 by positivity), show (5 : ℝ) * (1 / 2 ^ 62) ≤ 1 / 2 ^ 59 by norm_num]
theorem claims : Claims := ⟨bounded, lifts, small⟩
end Rime.Mldsa87.StampedTie.Model
