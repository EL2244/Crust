import Refine.Glaze.Proof.Bytes.World
import Refine.Glaze.Proof.Bytes.Masks
/-! # The counts behind the streams -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common.Law (calls_mono)
open Common.Hop (calls_add calls_le calls_each calls_via calls_ite)
variable {Y : Setup} {α β : Type}

def maskCall : Y.Point ⊕ Move Y → Bool | .inl z => (z matches .inl (.inr (.inl (.inl (.mask ..))))) | _ => false
theorem fill_calls (o' : Y.Point ⊕ Move Y → Bool) (n : Asked Y → ℕ) (h1 : ∀ z, (o' (.inl z.1)).toNat ≤ n (.inl (.inl z)))
    (h2 : ∀ y z, y ∈ spots z → (o' (.inl z)).toNat ≤ n (.inl (.inr y)))
    (h4 : ∀ s, (∀ k, o' (.inl (weightAt s k)) = false) ∨ 2 ^ 16 ≤ n (.inl (.inr (weighing s)))) (h3 : ∀ m, (o' (.inr m)).toNat ≤ n (.inr m))
    (y : Asked Y) (t) : Common.Law.Calls o' (filling y t) (n y) := by
  rcases y with (z | y) | m
  · exact ⟨h1 z, fun _ => trivial⟩
  · unfold filling
    dsimp only
    cases e : anyOf fun c : Place Y => y ∈ c.spots with
    | none => cases t.2 y <;> [exact fun _ _ => trivial; trivial]
    | some c =>
      have m := anyOf_some (P := fun c : Place Y => y ∈ c.spots) e
      dsimp only
      cases t.1 c
      swap; · trivial
      refine calls_add (m := 0) ?_ fun _ => trivial
      rcases c with z | s
      · exact ⟨h2 y z (Place.mem_inl m).2, fun _ _ _ => trivial⟩
      rw [Place.spots_inr, List.mem_singleton] at m
      refine calls_add (m := 0) ?_ fun _ _ _ => trivial
      rcases h4 s with c | c
      · exact calls_mono (calls_each (n := 0) fun k => Common.Hop.calls_call _ (by rw [c]; rfl)) (Nat.zero_le _)
      · exact calls_mono (calls_each fun k => Common.Hop.calls_one _) (by rw [m, Nat.mul_one]; exact c)
  · exact ⟨h3 m, fun _ => trivial⟩
theorem filled_left {A : Reader Y} {x q w} (c : Common.Law.Calls Sum.isLeft (A x) q) (c' : Common.Law.Calls Asked.isWeight (A x) w) :
    Common.Law.Calls Sum.isLeft (filled A x) (q + 2 ^ 16 * w) :=
  calls_add (m := 0) (serve_two (fill_calls Sum.isLeft (fun y => y.isLeft.toNat + 2 ^ 16 * y.isWeight.toNat) (fun _ => Nat.le_add_right ..)
    (fun _ _ _ => Nat.le_add_right ..) (fun s => .inr (by simp [Asked.isWeight, weighing])) fun _ => Nat.zero_le _) _ _ _ _ c c') fun _ => trivial
theorem filled_calls {o : Asked Y → Bool} {o' : Y.Point ⊕ Move Y → Bool} (h : ∀ y t, Common.Law.Calls o' (filling y t) (1 * (o y).toNat))
    {A : Reader Y} {x n} (c : Common.Law.Calls o (A x) n) : Common.Law.Calls o' (filled A x) n :=
  calls_le (m := 0) (calls_serve h _ _ _ c) (fun _ => trivial) (by omega)
theorem mask_spot (y : Spot) (z : Y.Point) (h : y ∈ spots z) : (maskCall (.inl z)).toNat ≤ (Asked.isMask (Y := Y) (.inl (.inr y))).toNat := by
  unfold maskCall
  dsimp only
  split
  · simp only [spots] at h
    split at h
    · rw [List.mem_singleton.1 h]; exact le_rfl
    · cases h
  · exact Nat.zero_le _

/-- No call of a mask. -/
def NoMasks {A : Y.Point ⊕ Move Y → Type} (p : Prog (Y.Point ⊕ Move Y) A α) : Prop := Common.Law.Calls maskCall p 0
theorem NoMasks.bind {p : Above₅ Y α} {f : α → Above₅ Y β} (h : NoMasks p) (k : ∀ a, NoMasks (f a)) : NoMasks (p >>= f) := calls_add (m := 0) h k
theorem NoMasks.map {p : Above₅ Y α} (f : α → β) (h : NoMasks p) : NoMasks (f <$> p) := h.bind fun _ => trivial
theorem NoMasks.each {k} {f : Fin k → Above₅ Y α} (h : ∀ j, NoMasks (f j)) : NoMasks (Common.each k f) := calls_each (n := 0) h
theorem NoMasks.members {S : Finset (Party Y.ρ)} {d : α} {f : Party Y.ρ → Above₅ Y α} (h : ∀ j, NoMasks (f j)) :
    NoMasks (forMembers (Γ := Y.G) S d f) := NoMasks.each fun j => by split <;> [exact h j; trivial]
theorem NoMasks.look {z : Y.Point} (h : maskCall (.inl z) = false := by rfl) : NoMasks (look z) := ⟨by rw [h]; rfl, fun _ => trivial⟩
theorem NoMasks.via (p : Code₃ Y.G α) : NoMasks (p.via fun z => Play.look (Y := Y) (.inl (.inr (.inr z)))) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask z k ih => exact ⟨le_rfl, ih⟩
variable (φ : Form) (k : Public) (S : Finset (Party Y.ρ)) (p : Pool) (i : Party Y.ρ)
theorem unmasked_reason (x : Request) : NoMasks (reason φ S p i x) := by
  have miss (made : Party Y.ρ → Above₅ Y Dig) (h : ∀ j, NoMasks (made j)) (c) : NoMasks (missed S p made c) := (NoMasks.members h).map _
  cases x <;> unfold reason <;> (try dsimp only) <;> (repeat' split) <;> first | exact trivial | exact miss _ (fun _ => .look) _ | skip
  refine (NoMasks.members fun j => ?_).map _
  unfold spoilt
  split
  · trivial
  cases heard φ p.blocks _
  · trivial
  · exact (NoMasks.look).bind fun _ => (NoMasks.via _).bind fun _ => trivial
theorem unmasked_watched (x : Request) (y : Except Abort Bytes) : NoMasks (watched k S p x y) := by
  unfold watched
  split <;> first | exact trivial | skip
  · exact (NoMasks.look).bind fun _ => (NoMasks.look).bind fun _ => (NoMasks.look).bind fun _ => trivial
  · exact NoMasks.bind ((NoMasks.look).bind fun _ => (NoMasks.look).bind fun _ => trivial) fun _ => (NoMasks.look).bind fun _ => trivial
  · split
    swap; · trivial
    refine (NoMasks.each fun a => ?_).bind fun _ => trivial
    refine (NoMasks.members fun j => ?_).bind fun _ => (NoMasks.each fun j => ?_).bind fun _ => (NoMasks.each fun j => ?_).map _
    exacts [.look, .look, (NoMasks.look).map _]
theorem listen_masks (y : Y.Point ⊕ Move Y) (w : Watch Y) : Common.Law.Calls maskCall (listen φ k y w) (1 * (maskCall y).toNat) := by
  rcases y with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · exact ⟨by rw [Nat.one_mul], fun _ => trivial⟩
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  unfold listen
  dsimp only
  split
  · trivial
  refine ⟨le_rfl, fun y => ?_⟩
  show NoMasks (_ : Above₅ Y _)
  dsimp only
  split
  · trivial
  split
  · trivial
  cases w.pool i S
  · trivial
  simp only [Prog.bind, Option.elim_some]
  refine NoMasks.bind ?_ fun _ => (unmasked_watched ..).bind fun _ => by exact trivial
  cases y
  exacts [(unmasked_reason ..).map _, trivial]
theorem front_masks (y : Y.Point ⊕ Move Y) (t) : Common.Law.Calls masks₅ (front φ k y t) (1 * (maskCall y).toNat) := by
  rcases y with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · exact ⟨by rw [Nat.one_mul]; rfl, fun _ => trivial⟩
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  have sub {p : Below Y (Replies Y (.inr (.send i S x)) × Notes Y)} : ∀ {n}, Common.Law.Calls Common.Threshold.Move.isOracle p n →
      Common.Law.Calls masks₅ p n := by
    induction p with
    | ret a => exact fun _ => trivial
    | draw q c ih => exact fun h b hb => ih b (h b hb)
    | ask y c ih =>
      intro n h
      have : (masks₅ y).toNat ≤ y.isOracle.toNat := by cases y <;> first | exact Bool.toNat_le _ | exact le_rfl
      exact ⟨this.trans h.1, fun r => calls_mono (ih r (h.2 r)) (by omega)⟩
  exact sub (front_oracles φ k (.inr (.send i S x)) t)
theorem mask_counts (K : Funs Y) (A : Reader Y) (m) (h : ∀ x, Common.Law.Calls Asked.isMask (A x) m) (x) :
    Common.Law.Calls masks₅ (toModel K (mute K (filled A)) x) m :=
  have one := filled_calls (fill_calls maskCall (fun y => 1 * y.isMask.toNat) (fun _ => (Nat.one_mul _).ge)
    (fun y z m => (mask_spot y z m).trans (Nat.one_mul _).ge) (fun _ => .inl fun _ => rfl) fun _ => Nat.zero_le _) (h x)
  have two : Common.Law.Calls maskCall (mute K (filled A) x) m := calls_le (m := 0) (calls_serve (listen_masks _ _) _ _ _ one) (fun _ => trivial) (by omega)
  calls_le (m := 0) (calls_serve (front_masks _ _) _ _ _ two) (fun _ => trivial) (by omega)

end Refine.Glaze.Play
