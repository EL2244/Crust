import Refine.Glaze.Proof.Bytes.Reads
import Refine.Glaze.Proof.Bytes.Lazy
/-! # The game around the adversary as one host -/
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
variable {Y : Setup} {α β : Type}

section
variable {τ : Common.Threshold.Types} {O : Type} {RO : O → Type} {S : Common.Threshold.Scheme τ O RO}
def inputOf (C : Finset τ.Id) (d : τ.Pub × (τ.Id → S.State) × S.Shared) : τ.Pub × (τ.Id → Option S.State) :=
  (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)
theorem game_eq (M : Common.Threshold.Model S) (C) (win : Common.Threshold.Goal S α) (A) : M.game C win A = S.setup >>= fun d =>
    (A (inputOf C d)).serve M.answer ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩ >>= fun r => win r.1 r.2 := by
  unfold Common.Threshold.Model.game Common.Threshold.Model.play
  rw [bind_assoc]; rfl
end

/-- A layer between the adversary with reasons and the front, which passes calls of oracles on. -/
class Ear (Y : Setup) where
  run : Form → Public → (y : Y.Point ⊕ Move Y) → Watch Y → Above₅ Y (Tells Y y × Watch Y)
  oracle : ∀ φ k z w, run φ k (.inl z) w = (·, w) <$> call (R := Replies Y) (.inl z)
def heeding [Ear Y] (K : Funs Y) (B : Listener Y) : Player Y := fun x => Prod.fst <$> (B x).serve (Ear.run K.φ x.1.1) {}
@[reducible] def listening (Y : Setup) : Ear Y := ⟨listen, fun _ _ _ _ => rfl⟩

abbrev Pre (Y : Setup) := Fin Y.L → Fin 256
abbrev Kept₆ (Y : Setup) := (Watch Y × Notes Y) × Config Y.S
abbrev OnPoints (Y : Setup) := Prog Y.Point (Streams.Hashes₅ Y.N)
abbrev OnBoth (Y : Setup) := Prog (Y.Point ⊕ Spot) (Cells.Both (Streams.Hashes₅ Y.N) (Pre Y))
section
variable [Ear Y] (φ : Form) (k : Public)
def world (x : Y.Point ⊕ Move Y) (u : Kept₆ Y) : OnPoints Y (Tells Y x × Kept₆ Y) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> (Ear.run φ k x u.1.1).serve (front φ k) u.1.2).serve Y.model.answer u.2
theorem world_oracle (z : Y.Point) (u : Kept₆ Y) : world φ k (.inl z) u = (·, u) <$> call z := by
  rw [world, Ear.oracle]; rfl
end
def ending (d : (Public × Pair) × (Party Y.ρ → Y.S.State) × Ideal Y.G) (r : (Bytes × Bytes) × Kept₆ Y) : OnPoints Y Prop :=
  Y.model.unapproved 0 ⟨Glaze.Game.holding d.1.1, r.1.1, Fips204.decodeSig r.1.2⟩ r.2.2
def starting (d : (Public × Pair) × (Party Y.ρ → Y.S.State) × Ideal Y.G) : Kept₆ Y := (({}, {}), ⟨⟨d.1, Y.C.toList.map .corrupt⟩, d.2.1, d.2.2⟩)
theorem around [Ear Y] (K : Funs Y) (B : Listener Y) : Y.model.game Y.C (Y.model.unapproved 0) (toModel K (heeding K B)) = Y.S.setup >>= fun d =>
    (B (inputOf (S := Y.S) Y.C d)).serve (world K.φ d.1.1) (starting d) >>= ending d := by
  rw [game_eq]
  refine congrArg _ (funext fun d => ?_)
  unfold toModel heeding
  rw [Common.serve_map (p := (B _).serve _ _), Common.serve_serve_pair (p := B _)]
  simp only [Functor.map_map, Common.serve_map]
  rw [Common.serve_serve_pair (p := B _)]
  simp only [bind_map_left, Functor.map_map]
  rfl

def raise (p : OnPoints Y α) : OnBoth Y α := p.via fun z => call (R := Cells.Both (Streams.Hashes₅ Y.N) (Pre Y)) (.inl z)
variable (φ : Form) (k : Public)
def world' [Ear Y] : (y : Asked Y) → Kept₆ Y → OnBoth Y (Shown₆ Y y × Kept₆ Y)
  | .inl (.inl z), u => raise (world φ k (.inl z.1) u)
  | .inl (.inr y), u => (·, u) <$> call (R := Cells.Both (Streams.Hashes₅ Y.N) (Pre Y)) (.inr y)
  | .inr m, u => raise (world φ k (.inr m) u)
/-- The game, with the adversary's streams left open. -/
def opened₆ [Ear Y] (A : Reader Y) : OnBoth Y Prop := raise Y.S.setup >>= fun d =>
  (A (inputOf (S := Y.S) Y.C d)).serve (world' φ d.1.1) (starting d) >>= fun r => raise (ending d r)

def paired (g : Y.Tables) (b : Spot → Pre Y) : (y : Y.Point ⊕ Spot) → Cells.Both (Streams.Hashes₅ Y.N) (Pre Y) y | .inl z => g z | .inr y => b y
theorem fixed_through {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {u : (z : Z') → V' z} {w : (z : Z) → V z} {τ : (z : Z) → Prog Z' V' (V z)}
    (h : ∀ z, fixed u (τ z) = .pure (w z)) (p : Prog Z V α) : fixed u (p.via τ) = fixed w p := by
  induction p with
  | ret a => rfl
  | draw q c ih => exact congrArg q.bind (funext ih)
  | ask z c ih => exact (fix_bind u (τ z) _).trans (by rw [h, PMF.pure_bind]; exact ih _)
theorem fixed_opened [Ear Y] (K : Funs Y) (A : Reader Y) (g : Y.Tables) (b) : fixed (paired g b) (opened₆ K.φ A) =
    fixed g (Y.model.game Y.C (Y.model.unapproved 0) (toModel K (heeding K fun x => (A x).via (answered b)))) := by
  have up {β : Type} (p : OnPoints Y β) : fixed (paired g b) (raise p) = fixed g p := fixed_through (fun _ => rfl) p
  have run (k) (p : Prog (Asked Y) (Shown₆ Y) (Bytes × Bytes)) : ∀ u, fixed (paired g b) (p.serve (world' K.φ k) u) =
      fixed g ((p.via (answered b)).serve (world K.φ k) u) := by
    induction p with
    | ret a => exact fun _ => rfl
    | draw q c ih => exact fun u => congrArg q.bind (funext fun x => ih x u)
    | ask y c ih =>
      intro u
      have : fixed (paired g b) (world' K.φ k y u) = fixed g ((answered b y).serve (world K.φ k) u) := by
        rcases y with (z | y) | m
        · exact (up _).trans (by rw [answered, Common.serve_call])
        · rfl
        · exact (up _).trans (by rw [answered, Common.serve_call])
      refine (fix_bind _ (world' K.φ k y u) _).trans ?_
      rw [this, show (Prog.ask y c).via (answered b) = answered b y >>= fun r => (c r).via (answered b) from rfl, Common.serve_seq, fix_bind]
      exact congrArg _ (funext fun r => ih _ _)
  rw [around, opened₆, fix_bind, fix_bind, up]
  refine congrArg _ (funext fun d => ?_)
  rw [fix_bind, fix_bind, run]
  exact congrArg _ (funext fun r => up _)

abbrev Place.Val (Y : Setup) : Place Y → Type := Two (Streams.Hashes₅ Y.N) fun _ => Fin (2 ^ 16) → Fin 4 → Glaze.Game.Ext
def ownerOf (y : Spot) : Option (Place Y) := anyOf fun c : Place Y => y ∈ c.spots
def behind' : (c : Place Y) → Place.Val Y c → PMF (List (Pre Y))
  | .inl z, v => if Place.spots (.inl z) = [] then .pure [] else behind z v
  | .inr seed, v => leading Y.L (Place.spots (Y := Y) (.inr seed)) {h | ∀ n : Fin (2 ^ 16), Exact (Y := Y) h (weightAt seed n) (v n)}
abbrev fillIn := Cells.fill (V := Place.Val Y) ownerOf (fun c y => c.spots.idxOf y) behind' (Common.unif (Pre Y))
/-- The values of a place, point by point. -/
def spread : (c : Place Y) → OnPoints Y (Place.Val Y c)
  | .inl z => call z
  | .inr seed => Common.each (2 ^ 16) fun n => call (R := Streams.Hashes₅ Y.N) (weightAt seed n)
def fillOn : (y : Y.Point ⊕ Spot) → Cells.Memo (Place Y) Spot (Pre Y) →
    Prog (Place Y) (Place.Val Y) (Cells.Both (Streams.Hashes₅ Y.N) (Pre Y) y × Cells.Memo (Place Y) Spot (Pre Y))
  | .inl z, t => (·, t) <$> call (R := Place.Val Y) (.inl z)
  | .inr y, t => fillIn (.inr y) t
def fillAt (y : Y.Point ⊕ Spot) (t : Cells.Memo (Place Y) Spot (Pre Y)) := (fillOn y t).via spread
theorem each_world [Ear Y] {n} (z : Fin n → Y.Point) {γ : Type} (e : ∀ j, Streams.Hashes₅ Y.N (z j) → γ) (u : Kept₆ Y) :
    (Common.each n fun j => e j <$> call (R := Tells Y) (.inl (z j))).serve (world φ k) u =
      (·, u) <$> Common.each n fun j => e j <$> call (R := Streams.Hashes₅ Y.N) (z j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Common.each_succ, Common.each_succ, Common.serve_seq, Common.serve_map, Common.serve_call, world_oracle]
    simp only [Common.serve_seq, bind_map_left, map_bind, ih (fun j => z j.succ) fun j => e j.succ]
    rfl
theorem drawn_world [Ear Y] (c : Place Y) (h : c.spots ≠ []) (u : Kept₆ Y) :
    c.drawn.serve (world φ k) u = (·, u) <$> (spread c >>= fun v => sample (behind' c v)) := by
  rcases c with z | seed
  · rw [Place.drawn, Common.serve_seq, Common.serve_call, world_oracle, bind_map_left, map_bind]
    exact congrArg _ (funext fun v => by rw [behind', if_neg h]; rfl)
  · have := each_world φ k (fun n : Fin (2 ^ 16) => weightAt (Y := Y) seed n) (fun _ => id) u
    simp only [id_map] at this
    rw [Place.drawn, Common.serve_seq, this, bind_map_left, map_bind]
    rfl
theorem filled_game [Ear Y] (K : Funs Y) (A : Reader Y) : Prod.fst <$> (opened₆ K.φ A).serve fillAt (fun _ => none, fun _ => none) =
    Y.model.game Y.C (Y.model.unapproved 0) (toModel K (heeding K (filled A))) := by
  have up {β : Type} (p : OnPoints Y β) (t) : (raise p).serve fillAt t = (·, t) <$> p := by
    induction p with
    | ret a => rfl
    | draw q c ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z c ih => exact congrArg (Prog.ask z) (funext ih)
  have run (k) (p : Prog (Asked Y) (Shown₆ Y) (Bytes × Bytes)) : ∀ u t, (p.serve (world' K.φ k) u).serve fillAt t =
      (fun r => ((r.1.1, r.2), r.1.2)) <$> (p.serve filling t).serve (world K.φ k) u := by
    induction p with
    | ret a => exact fun _ _ => rfl
    | draw q c ih => exact fun u t => congrArg (Prog.draw q) (funext fun x => ih x u t)
    | ask y c ih =>
      intro u t
      have : (world' K.φ k y u).serve fillAt t = (fun r => ((r.1.1, r.2), r.1.2)) <$> (filling y t).serve (world K.φ k) u := by
        rcases y with (z | y) | m
        · rw [world', filling, Common.serve_map, Common.serve_call, world_oracle]; rfl
        · rw [world', Common.serve_map, Common.serve_call]
          unfold filling fillAt fillOn fillIn Cells.fill ownerOf
          dsimp only
          cases e : anyOf fun c : Place Y => y ∈ c.spots with
          | none =>
            cases t.2 y
            · exact congrArg (Prog.draw _) (funext fun _ => congrArg Prog.ret (by dsimp only; congr!))
            · exact congrArg Prog.ret (by dsimp only; congr!)
          | some z =>
            dsimp only
            cases t.1 z
            · simp only [Option.elim_none, Common.via_bind, Common.via_call, Common.via_sample, Common.serve_seq,
                drawn_world K.φ k z (List.ne_nil_of_mem (anyOf_some (P := fun c : Place Y => y ∈ c.spots) e)), bind_map_left, map_bind,
                bind_assoc]
              exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg Prog.ret (by congr!)))
            · exact congrArg Prog.ret (by congr!)
        · rw [world', up, filling, Common.serve_map, Common.serve_call, Functor.map_map]
      rw [show (Prog.ask y c).serve (world' K.φ k) u = world' K.φ k y u >>= fun r => (c r.1).serve (world' K.φ k) r.2 from rfl,
        show (Prog.ask y c).serve filling t = filling y t >>= fun r => (c r.1).serve filling r.2 from rfl, Common.serve_seq, Common.serve_seq, this,
        bind_map_left, map_bind]
      exact congrArg _ (funext fun r => ih _ _ _)
  rw [around, opened₆, Common.serve_seq, up, bind_map_left, map_bind]
  refine congrArg _ (funext fun d => ?_)
  rw [Common.serve_seq, run, filled, Common.serve_map, bind_map_left, bind_map_left, map_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [up, Functor.map_map]
  exact id_map _

end Refine.Glaze.Play
