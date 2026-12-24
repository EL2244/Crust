import Refine.Glaze.Proof.Bytes.NoTree
import Refine.Glaze.Proof.Reasons.Top
/-! # The game on streams of bytes at one table -/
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
variable {Y : Setup}

/-- The adversary with its streams answered by b. -/
def answered (b : Spot → Fin Y.L → Fin 256) : (y : Asked Y) → Prog (Y.Point ⊕ Move Y) (Tells Y) (Shown₆ Y y)
  | .inl (.inl z) => call (R := Tells Y) (.inl z.1)
  | .inl (.inr y) => pure (b y)
  | .inr m => call (R := Tells Y) (.inr m)

/-- The stream of Pool1 at a seed. -/
def pooling (x : B32 × B32 × Party Y.ρ) : Spot := ("glaze/pool", Glaze.strings [str x.1, str x.2.1, two x.2.2])
theorem gives_typed {X : Outer} {h B} {z : Y.Point} {v} (e : spots z = []) (p : atPool z = false) (w : Gives X B z v) : Gives (X.over h) B z v := by
  have no {ok : Prop} {l : String} {x : Bytes} (e : (if ok then [(l, x)] else []) = ([] : List Spot)) : ¬ ok := fun c => by
    rw [if_pos c] at e; cases e
  rcases z with (x | (z | z) | z) | z
  · exact w
  · cases z with
    | content => exact fun a b c => (no e ⟨a, b, c⟩).elim
    | _ => exact fun a => (no e a).elim
  · cases z with
    | weights seed n => exact fun c a b => (no e (by omega)).elim
    | pads => trivial
    | toss => exact fun a => (no e a).elim
    | view => exact fun a => (no e a).elim
    | checkPad => exact fun a => (no e a).elim
    | tossOut => exact fun a => (no (List.append_eq_nil_iff.1 e).2 a).elim
    | _ => exact (no e trivial).elim
  · cases z with
    | entries => exact fun a b => (spots_formed (a := .entries ..) ⟨a, b⟩ e).elim
    | tree => cases e
    | _ => trivial
  · cases z with
    | pool => cases p
    | salt => exact (no e trivial).elim
    | commit => exact fun a => (no e a).elim
    | score => exact fun a => (no e a).elim
    | _ => trivial
section
variable {h : Spot → Flow} {g₀ g : Y.Tables} (same : ∀ z, spots z = [] ∧ atPool z = false → g z = g₀ z)
include same
omit same in
theorem argued_same (arg : ∀ a, (∀ l r, a ≠ .tree l r) → argued g a = argued g₀ a) {α : Type} {p : Code₃ Y.G α} (n : NoTree p) :
    fixed (argued g) p = fixed (argued g₀) p := n.agree arg
theorem reads_over {X : Outer} {φ B} (R : ReadsAll X g₀ φ B) (arg : ∀ a, (∀ l r, a ≠ .tree l r) → argued g a = argued g₀ a)
    (pool : ∀ x : B32 × B32 × Party Y.ρ, ∀ B < 2 ^ 16, ∃ j, pooled B _ (h (pooling x)) 0 = some (g (.inr (.pool x.1 x.2.1 x.2.2 B)), j))
    (giv : ∀ z, spots z ≠ [] → ∀ (X : Outer) B, Gives (X.over h) B z (g z)) : ReadsAll (X.over h) g φ B := by
  have sl (b seed κ) : sealedAt g b seed κ = sealedAt g₀ b seed κ := by unfold sealedAt; rw [same _ ⟨rfl, rfl⟩]
  have hash (x) : g (.inl (.inl x)) = g₀ (.inl (.inl x)) := same _ ⟨rfl, rfl⟩
  refine ⟨fun z => ?_, fun k mu w => ?_, fun b seed κ f hs c e => ?_, fun b seed x c => ?_, ?_, fun H k r s d x π c => ?_⟩
  · by_cases e : spots z = []
    · cases p : atPool z
      · rw [same z ⟨e, p⟩]; exact gives_typed e p (R.gives z)
      · unfold atPool at p
        split at p
        exacts [fun _ l => pool (_, _, _) _ l, nomatch p]
    · exact giv z e _ B
  · have : picked g k mu w = picked g₀ k mu w := by
      unfold picked
      rw [show (fun x : Bytes => (g (.inl (.inl x)) : Out)) = fun x => g₀ (.inl (.inl x)) from funext hash]
    rw [this]; exact R.steers k mu w
  · rw [argued_same arg (NoTree.commit ..), sl] at e
    exact R.commits b seed κ f hs c e
  · rw [sl]; exact R.opens b seed x c
  · intro k r s seed seed' m n f radius o b x z c1 c2 c3 c4 c5 c6 c7
    have ez : z = sealedAt g₀ b seed x.1.κ := sl ..
    rw [argued_same arg (NoTree.commit ..)] at c5
    rw [argued_same arg ((NoTree.made ..).fed _ _), same (.inr (.start seed' b n)) ⟨rfl, rfl⟩] at c7
    rw [ez] at c4 c5 c6
    exact R.proves k r s seed seed' m n f radius o c1 c2 c3 c4 c5 c6 c7
  · simp only [argued_same arg (NoTree.check ..)]
    exact R.verifies H k r s d x π c
theorem told_same {K K' : Funs Y} (e : K'.X g = K.X g₀) (dealt) (m : Move Y) (s : Hosted Y) :
    hostTold K g₀ dealt (.inr m) s = hostTold K' g dealt (.inr m) s := by
  have r : runsTold K g₀ dealt = runsTold K' g dealt := by funext i S x seed B σ s; unfold runsTold; rw [e]
  have d : delivered g₀ dealt = delivered g dealt := by
    funext X i S id B u
    have p (k id i l n) : g (.inl (.inr (.inl (.inr (.pads k id i l n))))) = g₀ (.inl (.inr (.inl (.inr (.pads k id i l n))))) := same _ ⟨rfl, rfl⟩
    simp only [delivered, p]
  cases m with
  | coins c x => rfl
  | send i S x => unfold hostTold; simp only [r, d, e]
theorem run_same (K K' : Funs Y) (e : K'.X g = (K.over h).X g₀) (dealt) {α : Type} (p : Prog (Asked Y) (Shown₆ Y) α) : ∀ s,
    lawWith (hostBytes K h g₀ dealt) p s = lawWith (hostTold K' g dealt) (p.via (answered fun y => string Y.L (h y) 0)) s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun s => congrArg q.bind (funext fun b => ih b s)
  | ask y k ih =>
    intro s
    rcases y with (z | y) | m
    · show (PMF.pure (g₀ z.1, s)).bind _ = (PMF.pure (g z.1, s)).bind _
      rw [PMF.pure_bind, PMF.pure_bind, same z.1 z.2]; exact ih _ s
    · exact (PMF.pure_bind _ _).trans (ih _ s)
    · show (hostTold (K.over h) g₀ dealt (.inr m) s).bind _ = (hostTold K' g dealt (.inr m) s).bind _
      rw [told_same same e]
      exact congrArg _ (funext fun r => ih r.1 r.2)
theorem wins_same (k o) (s : Hosted Y) : Wins g₀ k o s = Wins g k o s := by
  have v {α : Type} (p : Prog Bytes (fun _ => Out) α) : fixed g₀ (p.via fun x => call (R := Streams.Hashes₅ Y.N) (.inl (.inl x))) =
      fixed g (p.via fun x => call (R := Streams.Hashes₅ Y.N) (.inl (.inl x))) := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask x k ih =>
      show fixed g₀ ((k (g₀ (.inl (.inl x)))).via _) = fixed g ((k (g (.inl (.inl x)))).via _)
      rw [same _ ⟨rfl, rfl⟩]; exact ih _
  have e : Y.S.verify (k, 0) k.pk o.1 (Fips204.decodeSig o.2) = (Common.accepts call 55 k.pk o.1 (Fips204.decodeSig o.2)).via
      fun x => call (R := Streams.Hashes₅ Y.N) (.inl (.inl x)) := by
    rw [Common.via_accepts']
    exact Common.via_accepts' ..
  unfold Wins
  rw [e, v]
end

theorem bytes_le (c : Carried) (m : Muted) (K : Calls Y) (A : Reader Y) {R} (row : Y.ρ ∈ rows) (hs : Y.Δ.Sound R) (hC : Y.C.card < Y.ρ.T)
    {h : Spot → Flow} {g₀ g : Y.Tables} (hg₀ : Y.Drawn (reread h g₀)) (hg : Y.Drawn g) (same : ∀ z, spots z = [] ∧ atPool z = false → g z = g₀ z)
    (arg : ∀ a, (∀ l r, a ≠ .tree l r) → argued g a = argued (reread h g₀) a)
    (pool : ∀ x : B32 × B32 × Party Y.ρ, ∀ B < 2 ^ 16, ∃ j, pooled B _ (h (pooling x)) 0 = some (g (.inr (.pool x.1 x.2.1 x.2.2 B)), j))
    (giv : ∀ z, spots z ≠ [] → ∀ (X : Outer) B, Gives (X.over h) B z (g z)) :
    winsBytes K A (h, g₀) ≤ fixed g (Y.model.game Y.C (Y.model.unapproved 0)
      (toModel K (mute K fun x => (A x).via (answered fun y => string Y.L (h y) 0)))) True := by
  let K' : Calls Y := ⟨⟨K.φ, fun g' B => if g' = g then (K.X (reread h g₀) B).over h else K.X g' B⟩, fun g' B d => by
    dsimp only
    split
    · rename_i e; rw [e]; exact reads_over (fun z e => (same z e).trans (reread_same h g₀ e.1).symm) (K.reads _ B hg₀) arg pool giv
    · exact K.reads g' B d⟩
  have e : K'.X g = (K.toFuns.over h).X g₀ := funext fun _ => if_pos rfl
  have told : winsBytes K A (h, g₀) = winsTold K' g fun x => (A x).via (answered fun y => string Y.L (h y) 0) := by
    unfold winsBytes winsTold
    rw [setup_law, setup_law]
    simp only [run_same same K K' e, wins_same same]
  rw [told, (m Y K' _ R row hs).1 g hg]
  exact (c Y K' _ R row hs hC).1 g hg

end Refine.Glaze.Play
