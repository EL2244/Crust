import Rime.Reasons.Proof.Bound.Full
import Rime.Reasons.Proof.Bound.Low
open Rime.Model
noncomputable section
namespace Rime.Reasons.Tops
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Tool
variable {ρ : Row} {W : World ρ.n} {D : Type}

theorem three {E : Premise → Prop} (mono : ∀ P P' : Premise,
    (∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P' o A v → P o A v) → E P → E P')
    (h : E fun o A v => Pos v ∧ v.Bounds o A) : Three E :=
  ⟨h, mono _ _ (by rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩) h,
    mono _ _ (by rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩; exact ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h c⟩) h⟩
theorem chance_congr (τ : Tell ρ W D) {x x' : Tests} (e : Model.answer (W := W) x = Model.answer x') (Φ : Face (signer ρ W))
    (k least weak A) : chance τ x Φ k least weak A = chance τ x' Φ k least weak A := by
  have h : host τ x Φ = host τ x' Φ := by
    funext y s
    cases y with
    | inl o => rfl
    | inr y => simp only [host, answer, e]
  simp only [chance, game, h]
theorem fit_counting {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} (f : Bound.Fit C' ld) {h : Fin ρ.n} (hh : h ∉ W.C) :
    Bound.Fit (G := setting ρ (counting W h)) C' ld := ⟨hh, f.sub, f.lead, f.small, f.sound⟩
theorem wired_counting {w : Encoding.Wire (setting ρ W)} (hw : Wired w) (h : Fin ρ.n) : Wired (wire h w) := Moves.wired_mv h w hw

structure Ties : Prop where (same : Shown.Same) (rare : Shown.Rare) (relayed : Shown.Relayed) (least : Shown.Least)
theorem le_below (T : Ties) (hρ : ρ ∈ allowed) {Φ : Face (signer ρ W)} (st : Φ.Steady) {x : Tests} {k : Model.Counts} {weak A} {v : Gains} {N}
    (rare : ∀ e, chance (secrets W) ⟨false, e⟩ Φ k False weak A ≤ chance (secrets W) ⟨true, e⟩ Φ k False weak A + zero W v N)
    (ok : x.Ok ρ) (sd : Sound W) (u : k.Under W) :
    chance (secrets W) x Φ k False weak A ≤ zero W v N + (Model.below Φ (Model.claim weak)).chance ((down ρ W Φ.Rep).run A) := by
  obtain ⟨r, e⟩ := x
  have z : 0 ≤ zero W v N := le_max_left _ _
  have a : chance (secrets W) ⟨r, e⟩ Φ k False weak A ≤ chance (secrets W) ⟨true, e⟩ Φ k False weak A + zero W v N := by
    cases r
    · exact rare e
    · exact le_add_of_nonneg_right z
  have b : chance (secrets W) ⟨true, e⟩ Φ k False weak A = chance (secrets W) ⟨true, true⟩ Φ k False weak A := by
    cases e
    · exact chance_congr _ (empty ρ hρ (ok.resolve_left (by simp)) W true) ..
    · rfl
  rw [b, add_comm] at a
  exact a.trans (add_le_add le_rfl (T.same ρ hρ W Φ k weak A st sd u))

section
variable (T : Ties) (hρ : ρ ∈ allowed) {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {y : Choice} (f : Bound.Fit C' ld) (oy : y.Ok) {m : Notion W.identity}
  (om : m.Ok) {x : Tests} {k : Model.Counts} {weak : Bool} {v : Gains} {N : ℕ} (ok : x.Ok ρ) (u : k.Under W) (p : Pos v)
include T hρ f oy om ok u p
theorem le_typed (A) (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    chance (secrets W) x (typed _) k False weak A ≤ Shown.onTyped m C' ld y weak A v N := by
  obtain ⟨b', n', -⟩ := T.relayed ρ W _ _ A v N
  exact (le_below T hρ (steadies ρ W).1 (fun e => (T.rare ρ hρ W).1 e k _ weak A v N b n) ok f.sound u).trans
    (add_le_add le_rfl (low_typed hρ f oy om p _ (down_fresh A) (b' b) (n' n)))
theorem le_bytes {w} (hw : Wired w) (whole A) (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    chance (secrets W) x (bytes (code w) whole) k False weak A ≤ Shown.onBytes m C' ld y weak A v N := by
  obtain ⟨b', n', -⟩ := T.relayed ρ W _ _ A v N
  have a := low_bytes (weak := weak) hρ f oy om p hw _ (down_fresh A) (b' b) (n' n)
  refine (le_below T hρ (((steadies ρ W).2 w hw).1 whole) (fun e => ((T.rare ρ hρ W).2 w hw).1 whole e k _ weak A v N b n) ok f.sound
    u).trans ?_
  unfold Shown.onBytes Shown.fromBytes
  exact add_le_add le_rfl a
theorem le_both {w} (hw : Wired w) (A) (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    chance (secrets W) x (both (code w)) k False weak A ≤ Shown.onBoth m C' ld y weak A v N := by
  obtain ⟨b', n', -⟩ := T.relayed ρ W _ _ A v N
  have a := low_both (weak := weak) hρ f oy om p hw _ (down_fresh A) (b' b) (n' n)
  refine (le_below T hρ ((steadies ρ W).2 w hw).2 (fun e => ((T.rare ρ hρ W).2 w hw).2 e k _ weak A v N b n) ok f.sound u).trans ?_
  unfold Shown.onBoth Shown.fromBoth
  exact add_le_add le_rfl a
theorem le_fewest {w} (hw : Wired w) (A) (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    chance (secrets W) x (both (code w)) k True weak A ≤ Shown.onFewest m C' ld y weak A v N := by
  obtain ⟨l, c⟩ := T.least ρ hρ W w A hw
  refine (l x k weak).trans (sum_le_sum fun h hh => ?_)
  exact le_both (W := counting W h) T hρ (fit_counting f (mem_sdiff.1 hh).2) oy om ok u p (wired_counting hw h) _ ((c h).1 v b) ((c h).2 N n)
theorem le_full {w} (hw : Wired w) (A) (b : v.Bounds Sum.isLeft A) (n : Sends Sum.isLeft A N) :
    chance (secrets W) x (Shake.full (code w)) k False weak A ≤ Shown.onFull m C' ld y weak A v N := by
  obtain ⟨b₁, n₁⟩ := narrowed_pass (code w) b n
  exact full_le (secrets W) (code w) x k False weak hρ cost_secrets b n
    (le_bytes T hρ f oy om ok u (pos_under (pos_under p _ _) _ _) hw true _ b₁ n₁)
end
theorem shown_of (T : Ties) : Three Shown.Each :=
  three (fun _ _ h E ρ hρ W C' ld y f oy m x k weak v N om ok u => have b := E ρ hρ W C' ld y f oy m x k weak v N om ok u
      ⟨fun A p => b.1 A (h _ _ _ _ _ _ _ p), fun w hw => ⟨fun whole A p => (b.2 w hw).1 whole A (h _ _ _ _ _ _ _ p),
        fun A p => (b.2 w hw).2.1 A (h _ _ _ _ _ _ _ p), fun A p => (b.2 w hw).2.2 A (h _ _ _ _ _ _ _ p)⟩⟩)
    fun _ hρ _ _ _ _ f oy _ _ _ _ _ _ om ok u => ⟨fun A b n => le_typed T hρ f oy om ok u b.1 A b.2 n, fun _ hw =>
      ⟨fun whole A b n => le_bytes T hρ f oy om ok u b.1 hw whole A b.2 n,
        fun A b n => ⟨le_both T hρ f oy om ok u b.1 hw A b.2 n, le_fewest T hρ f oy om ok u b.1 hw A b.2 n⟩,
        fun A b n => le_full T hρ f oy om ok u b.1 hw A b.2 n⟩⟩

theorem explain_map {Φ : Face (signer ρ W)} (read) {α β : Type} (g : α → β) (A : Player Φ (Option Why) α) :
    (explain read fun vk => g <$> A vk) = fun vk => g <$> explain read A vk := funext fun vk => by
  unfold explain
  rw [Moves.serve_map, Functor.map_map, Functor.map_map]
theorem chance_eq {Φ : Face (signer ρ W)} {read} (h : ∀ (x : Tests) (α : Type) (last : α → Model.State ρ W → Prog Φ.Z Φ.V Bool)
    (A : Player Φ (Option Why) α), (Game.on Φ.ν (setup.via Φ.text) (host (reasons W) x Φ) last).chance A =
      (Game.on Φ.ν (setup.via Φ.text) (host (secrets W) x Φ) last).chance (explain read A)) (x k least weak A) :
    chance (reasons W) x Φ k least weak A = chance (secrets W) x Φ k least weak (explain read A) := by
  unfold chance game
  rw [h, explain_map]
theorem each_of (S : Three Shown.Each) (F : Follows) (K : Costs) : Three Each := by
  refine three (fun _ _ h E ρ hρ W C' ld y f oy m x k weak v N om ok u => have b := E ρ hρ W C' ld y f oy m x k weak v N om ok u
      ⟨fun A p => b.1 A (h _ _ _ _ _ _ _ p), fun w hw => ⟨fun whole A p => (b.2 w hw).1 whole A (h _ _ _ _ _ _ _ p),
        fun A p => (b.2 w hw).2.1 A (h _ _ _ _ _ _ _ p), fun A p => (b.2 w hw).2.2 A (h _ _ _ _ _ _ _ p)⟩⟩)
    fun ρ hρ W C' ld y f oy m x k weak v N om ok u => ?_
  have s (κ) := S.1 ρ hρ W C' ld y f oy m x k weak (v.under id (own W κ N)) N om ok u
  obtain ⟨F₁, F₂⟩ := F ρ hρ W
  obtain ⟨K₁, K₂⟩ := K ρ W
  refine ⟨fun A p n => ?_, fun w hw => ⟨fun whole A p n => ?_, fun A p n => ?_, fun A p n => ?_⟩⟩
  · have c := K₁ A N n
    exact (chance_eq F₁ ..).trans_le ((s 1).1 _ ⟨pos_under p.1 _ _, c.2.2 v p.2⟩ c.1)
  · have c := (K₂ w hw).1 whole A N n
    exact (chance_eq ((F₂ w hw).1 whole) ..).trans_le (((s 1).2 w hw).1 whole _ ⟨pos_under p.1 _ _, c.2.2 v p.2⟩ c.1)
  · have c := (K₂ w hw).2.1 A N n
    have e := ((s 30).2 w hw).2.1 _ ⟨pos_under p.1 _ _, c.2.2 v p.2⟩ c.1
    exact ⟨(chance_eq (F₂ w hw).2.1 ..).trans_le e.1, (chance_eq (F₂ w hw).2.1 ..).trans_le e.2⟩
  · have c := (K₂ w hw).2.2 A N n
    exact (chance_eq (F₂ w hw).2.2 ..).trans_le (((s 30).2 w hw).2.2 _ ⟨pos_under p.1 _ _, c.2.2 v p.2⟩ c.1)
def Cut : Prop := ∀ (ρ : Row) (W : World ρ.n) (D : Type) (τ : Tell ρ W D) x (Φ : Face (signer ρ W)) (k : Model.Counts) least weak d A,
  printed τ x Φ k least weak A ≤ chance τ x Φ k least weak (capped k d A)
theorem printed_of (E : Three Each) (c : Cut) : Printed := fun ρ hρ W C' ld y f oy m x k weak N om ok u w hw A d n =>
  (c ρ W _ _ x _ k True weak d A).trans (((E.2.1 ρ hρ W C' ld y f oy m x k weak _ N om ok u).2 w hw).2.1 (capped k d A)
    ⟨k.qH, rfl, fun _ => cut_calls _ _ _ _⟩ fun i => cut_keeps _ _ _ (n i)).2
end Rime.Reasons.Tops
