import Refine.Glaze.Proof.Chunks.Swap
import Refine.Glaze.Proof.Pairs.Main
import Refine.Glaze.Proof.Bytes.Count
/-! # The game around the adversary that reads chunks -/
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
variable {Y : Setup} {α β σ θ τ : Type}
attribute [local instance] noBytes

abbrev Memo₈ (Y : Setup) := Cells.Memo (Place Y) Spot (Pre Y)
abbrev OnCuts (Y : Setup) := Prog (Y.Point ⊕ Dig × ℕ) (Cuts Y)
def toTells (p : OnPoints Y α) : Prog (Y.Point ⊕ Move Y) (Tells Y) α := p.via fun z => call (R := Tells Y) (.inl z)
def toCuts (p : OnPoints Y α) : OnCuts Y α := p.via fun z => call (R := Cuts Y) (.inl z)
theorem filling_tells (y : Spot) (t) : filling (Y := Y) (.inl (.inr y)) t = toTells (fillAt (.inr y) t) := by
  unfold filling fillAt fillOn fillIn Cells.fill ownerOf toTells
  dsimp only
  cases e : anyOf fun c : Place Y => y ∈ c.spots with
  | none =>
    cases t.2 y
    · exact congrArg (Prog.draw _) (funext fun _ => congrArg Prog.ret (by dsimp only; congr!))
    · exact congrArg Prog.ret (by dsimp only; congr!)
  | some c =>
    dsimp only
    cases t.1 c
    swap; · exact congrArg Prog.ret (by congr!)
    have n := List.ne_nil_of_mem (anyOf_some (P := fun c : Place Y => y ∈ c.spots) e)
    simp only [Option.elim_none, Common.via_bind, Common.via_call, Common.via_sample, bind_assoc]
    rcases c with z | s
    · rw [Place.drawn, spread, Common.via_call, bind_assoc]
      exact congrArg _ (funext fun v => by rw [behind', if_neg n]; exact congrArg _ (funext fun _ => congrArg Prog.ret (by congr!)))
    · rw [Place.drawn, spread, Common.via_each, bind_assoc]
      exact congrArg₂ _ rfl (funext fun v => congrArg _ (funext fun _ => congrArg Prog.ret (by congr!)))

section
variable (H : (x : Y.Point ⊕ Move Y) → σ → OnPoints Y (Tells Y x × σ)) (hH : ∀ z u, H (.inl z) u = (·, u) <$> call z)
include hH
theorem tells_serve (p : OnPoints Y α) (u) : (toTells p).serve H u = (·, u) <$> p := by
  induction p with
  | ret a => rfl
  | draw q c ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z c ih => exact (congrArg (· >>= _) (hH z u)).trans (congrArg (Prog.ask z) (funext ih))
omit hH
/-- The game with the calls for chunks left open. -/
def cutWorld : (y : Asked₈ Y) → Memo₈ Y × σ → OnCuts Y (Shown₈ Y y × Memo₈ Y × σ)
  | .inl y, t => toCuts ((fun r => (r.1.1, r.1.2, r.2)) <$> (filling y.1 t.1).serve H t.2)
  | .inr x, t => (·, t) <$> call (R := Cuts Y) (.inr x)
theorem cuts_serve {G : (y : Y.Point ⊕ Dig × ℕ) → τ → OnPoints Y (Cuts Y y × τ)} (hG : ∀ z t, G (.inl z) t = (·, t) <$> call z)
    (p : OnPoints Y α) (t) : (toCuts p).serve G t = (·, t) <$> p := by
  induction p with
  | ret a => rfl
  | draw q c ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z c ih => exact (congrArg (· >>= _) (hG z t)).trans (congrArg (Prog.ask z) (funext ih))
end
theorem cut_run (H : β → (x : Y.Point ⊕ Move Y) → σ → OnPoints Y (Tells Y x × σ)) {G : (y : Y.Point ⊕ Dig × ℕ) → τ → OnPoints Y (Cuts Y y × τ)}
    (hG : ∀ z t, G (.inl z) t = (·, t) <$> call z) {B : (y : Asked₈ Y) → θ → Prog (Y.Point ⊕ Move Y) (Tells Y) (Shown₈ Y y × θ)}
    (a : θ → Memo₈ Y) (b : θ → τ)
    (h : ∀ d y t u, (cutWorld (H d) y (a t, u)).serve G (b t) = (fun r => ((r.1.1, a r.1.2, r.2), b r.1.2)) <$> (B y t).serve (H d) u)
    (S : OnPoints Y β) (p : β → Prog (Asked₈ Y) (Shown₈ Y) α) (u : β → σ) (fin : β → α × σ → OnPoints Y Prop) (t : θ) :
    Prod.fst <$> (toCuts S >>= fun d => (p d).serve (cutWorld (H d)) (a t, u d) >>= fun r => toCuts (fin d (r.1, r.2.2))).serve G (b t) =
      S >>= fun d => (Prod.fst <$> (p d).serve B t).serve (H d) (u d) >>= fin d := by
  have run (d) (p : Prog (Asked₈ Y) (Shown₈ Y) α) : ∀ t u, (p.serve (cutWorld (H d)) (a t, u)).serve G (b t) =
      (fun r => ((r.1.1, a r.1.2, r.2), b r.1.2)) <$> (p.serve B t).serve (H d) u := by
    induction p with
    | ret x => exact fun _ _ => rfl
    | draw q c ih => exact fun t u => congrArg (Prog.draw q) (funext fun x => ih x t u)
    | ask y c ih =>
      intro t u
      rw [show (Prog.ask y c).serve (cutWorld (H d)) (a t, u) = cutWorld (H d) y (a t, u) >>= fun r => (c r.1).serve (cutWorld (H d)) r.2 from rfl,
        show (Prog.ask y c).serve B t = B y t >>= fun r => (c r.1).serve B r.2 from rfl, Common.serve_seq, Common.serve_seq, h, bind_map_left, map_bind]
      exact congrArg _ (funext fun r => ih _ _ _)
  rw [Common.serve_seq, cuts_serve hG, bind_map_left, map_bind]
  refine congrArg _ (funext fun d => ?_)
  rw [Common.serve_seq, run, Common.serve_map, bind_map_left, bind_map_left, map_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [cuts_serve hG, Functor.map_map]
  exact id_map _

def offSeeds (t : Memo₈ Y) : Memo₈ Y := (fun | .inl z => t.1 (.inl z) | .inr _ => none, t.2)
def atSeeds (t : Memo₈ Y) : Memo₈ Y := (fun | .inl _ => none | .inr s => t.1 (.inr s), fun _ => none)
theorem filling_off (y : Asked Y) (n : ∀ s, y ≠ .inl (.inr (coefficientsAt s))) (t : Memo₈ Y) :
    (fun r => (r.1, r.2, atSeeds t)) <$> filling y (offSeeds t) = (fun r => (r.1, offSeeds r.2, atSeeds r.2)) <$> filling y t := by
  rcases y with (z | y) | m
  · rfl
  swap; · rfl
  unfold filling
  dsimp only
  cases e : anyOf fun c : Place Y => y ∈ c.spots with
  | none => rw [Functor.map_map, Functor.map_map]; rfl
  | some c =>
    rcases c with z | s
    · dsimp only
      rw [map_bind, map_bind]
      refine congrArg₂ _ rfl (funext fun x => congrArg Prog.ret (Prod.ext rfl (Prod.ext (Prod.ext (funext fun c => ?_) rfl) (Prod.ext (funext fun c => ?_) rfl))))
      · rcases c with z' | _
        · by_cases w : z' = z
          · subst w; simp [offSeeds]
          · simp [offSeeds, w]
        · simp [offSeeds]
      · cases c <;> simp [atSeeds]
    · have m := anyOf_some (P := fun c : Place Y => y ∈ c.spots) e
      rw [Place.spots_inr, List.mem_singleton] at m
      exact (n s (by rw [m]; rfl)).elim
theorem fill_seed (a : Apart₆ Y) (s : Dig) (t : Memo₈ Y) : (fun r => (r.1, offSeeds t, r.2)) <$> fillAt (.inr (weighing s)) (atSeeds t) =
    (fun r => (r.1, offSeeds r.2, atSeeds r.2)) <$> fillAt (.inr (weighing s)) t := by
  unfold fillAt fillOn fillIn Cells.fill
  simp only [seed_owner a s, Common.via_bind, map_bind]
  refine congrArg₂ _ rfl (funext fun x => congrArg Prog.ret (Prod.ext rfl (Prod.ext (Prod.ext (funext fun c => ?_) rfl) (Prod.ext (funext fun c => ?_) rfl))))
  · cases c <;> simp [offSeeds]
  · rcases c with _ | s'
    · simp [atSeeds]
    · by_cases w : s' = s
      · subst w; simp [atSeeds]
      · simp [atSeeds, w]

def asMemo (v : Piece → Option Bytes) : Cells.Memo Y.Point Piece Bytes :=
  (fun | .inl (.inr (.inl (.inr (.weights s n)))) => if h : n < 2 ^ 16 then (v (s, some ⟨n, h⟩)).map ([·]) else none | _ => none,
    fun p => if p.2 = none then v p else none)
def pieceOn (p : Piece) (v : Piece → Option Bytes) : OnPoints Y (Bytes × (Piece → Option Bytes)) :=
  (fun b => (b, update v p (some b))) <$> (v p).elim (match p with
    | (s, some n) => call (R := Streams.Hashes₅ Y.N) (weightAt s n) >>= fun w => sample ((Common.given segments (weightOf ·.1 = w)).map (·.2))
    | (_, none) => sample ((Common.unif (Pre Y)).map str)) pure
def onPieces : (y : Y.Point ⊕ Piece) → (Piece → Option Bytes) → OnPoints Y (Cells.Both (Streams.Hashes₅ Y.N) Bytes y × (Piece → Option Bytes))
  | .inl z, v => (·, v) <$> call z
  | .inr p, v => pieceOn p v
theorem memo_some (i : DecidableEq Y.Point) (v s n b) : asMemo (Y := Y) (update v (s, some n) (some b)) =
    (@update _ _ i (asMemo (Y := Y) v).1 (weightAt s n) (some [b]), (asMemo (Y := Y) v).2) := by
  refine Prod.ext (funext fun z => ?_) (funext fun p => ?_)
  · by_cases w : z = weightAt s n
    · subst w; simp [asMemo, n.isLt]
    · dsimp only
      rw [update_of_ne w]
      unfold asMemo
      dsimp only
      split
      · split
        · rw [update_of_ne fun e => w (by cases e; rfl)]
        · rfl
      · rfl
  · unfold asMemo
    dsimp only
    split
    · rw [update_of_ne fun e => by subst e; contradiction]
    · rfl
theorem memo_none (i : DecidableEq Piece) (v s b) : asMemo (Y := Y) (update v (s, none) (some b)) =
    ((asMemo (Y := Y) v).1, @update _ _ i (asMemo (Y := Y) v).2 (s, none) (some b)) := by
  refine Prod.ext (funext fun z => ?_) (funext fun p => ?_)
  · unfold asMemo
    dsimp only
    split
    · split
      · rw [update_of_ne (by simp)]
      · rfl
    · rfl
  · by_cases w : p = (s, none)
    · subst w; simp [asMemo]
    · simp [asMemo, w]
theorem lazy_pieces (Q : Prog (Y.Point ⊕ Piece) (Cells.Both (Streams.Hashes₅ Y.N) Bytes) α) : ∀ v T,
    Common.lazy biased (Prod.fst <$> Q.serve (fillP Y) (asMemo v)) T = Common.lazy biased (Prod.fst <$> Q.serve onPieces v) T := by
  induction Q with
  | ret a => exact fun _ _ => rfl
  | draw q k ih => exact fun v T => congrArg q.bind (funext fun b => ih b v T)
  | ask y k ih =>
    intro v T
    rcases y with z | ⟨s, _ | n⟩
    · show Common.lazy _ (.ask z fun w => Prod.fst <$> (k w).serve _ _) T = Common.lazy _ (.ask z fun w => Prod.fst <$> (k w).serve _ _) T
      simp only [Common.lazy, ih]
    · have e : (asMemo (Y := Y) v).2 (s, none) = v (s, none) := by simp [asMemo]
      have step (i b T) : Common.lazy biased (Prod.fst <$> (k b).serve (fillP Y) ((asMemo (Y := Y) v).1, @update _ _ i (asMemo (Y := Y) v).2 (s, none) (some b))) T =
          Common.lazy biased (Prod.fst <$> (k b).serve onPieces (update v (s, none) (some (b : Bytes)))) T := by rw [← memo_none, ih]; congr!
      simp only [Prog.serve, Cells.fill, pieceOf, onPieces, pieceOn, e]
      cases v (s, none) with
      | some b => exact step _ b T
      | none => exact congrArg (PMF.bind _) (funext fun b => step _ b T)
    · have e : (asMemo (Y := Y) v).1 (weightAt s n) = (v (s, some n)).map ([·]) := dif_pos n.isLt
      have step (i b T) : Common.lazy biased (Prod.fst <$> (k b).serve (fillP Y)
          (@update _ _ i (asMemo (Y := Y) v).1 (weightAt s n) (some [b]), (asMemo (Y := Y) v).2)) T =
          Common.lazy biased (Prod.fst <$> (k b).serve onPieces (update v (s, some n) (some b))) T := by rw [← memo_some, ih]
      simp only [Prog.serve, Cells.fill, pieceOf, onPieces, pieceOn, e]
      cases v (s, some n) with
      | some b => exact step _ b T
      | none =>
        have draw (i w T) : Common.lazy biased (.draw (behindP (Y := Y) (weightAt s n) w) fun x => Prod.fst <$> (k (x.getD 0 0)).serve (fillP Y)
            (@update _ _ i (asMemo (Y := Y) v).1 (weightAt s n) (some x), (asMemo (Y := Y) v).2)) T =
            Common.lazy biased (.draw ((Common.given segments (weightOf ·.1 = w)).map (·.2)) fun b =>
              Prod.fst <$> (k b).serve onPieces (update v (s, some n) (some b))) T := by
          rw [Common.lazy, Common.lazy, behindP, if_pos n.isLt, PMF.bind_map]
          exact congrArg _ (funext fun b => step i b T)
        have ask {γ : Type} {z : Y.Point} {c c' : Streams.Hashes₅ Y.N z → OnPoints Y γ} (h : ∀ w T, Common.lazy biased (c w) T = Common.lazy biased (c' w) T) :
            Common.lazy biased (.ask z c) T = Common.lazy biased (.ask z c') T := by simp only [Common.lazy, h]
        exact ask (draw _)

/-- Behind each host that passes the calls of oracles on, filled and thinned give one law. -/
theorem thin_eq (a : Apart₆ Y) (H : β → (x : Y.Point ⊕ Move Y) → σ → OnPoints Y (Tells Y x × σ)) (hH : ∀ d z u, H d (.inl z) u = (·, u) <$> call z)
    (S : OnPoints Y β) (x : β → _) (A : Chunker Y) (u : β → σ) (fin : β → (Bytes × Bytes) × σ → OnPoints Y Prop) (P : Prop) :
    Common.lazy biased (S >>= fun d => (filled A.wide (x d)).serve (H d) (u d) >>= fin d) (fun _ => none) P =
      Common.lazy biased (S >>= fun d => (thinned A (x d)).serve (H d) (u d) >>= fin d) (fun _ => none) P := by
  let W : (y : Asked₈ Y) → Prog (Asked Y) (Shown₆ Y) (Shown₈ Y y)
    | .inl y => call (R := Shown₆ Y) y.1
    | .inr (s, c) => upTo c <$> call (R := Shown₆ Y) (.inl (.inr (coefficientsAt s)))
  have one := cut_run H (G := fun y t => (toSpots y).serve fillAt t) (fun _ _ => rfl) (B := fun y t => (W y).serve filling t) offSeeds atSeeds
    (fun d y t u => ?_) S (fun d => A (x d)) u fin (fun _ => none, fun _ => none)
  have two := cut_run H (G := fun y t => (toPieces y).serve onPieces t) (fun _ _ => rfl) (B := thinning) Prod.fst Prod.snd
    (fun d y t u => ?_) S (fun d => A (x d)) u fin ((fun _ => none, fun _ => none), fun _ => none)
  · have e1 : offSeeds (Y := Y) (fun _ => none, fun _ => none) = (fun _ => none, fun _ => none) := Prod.ext (funext fun c => by cases c <;> rfl) rfl
    have e2 : atSeeds (Y := Y) (fun _ => none, fun _ => none) = (fun _ => none, fun _ => none) := Prod.ext (funext fun c => by cases c <;> rfl) rfl
    have e3 : asMemo (Y := Y) (fun _ => none) = (fun _ => none, fun _ => none) :=
      Prod.ext (funext fun z => by unfold asMemo; dsimp only; split <;> simp) (funext fun p => ite_self _)
    rw [e1, e2, ← Common.serve_via] at one
    rw [← Common.serve_via] at two
    have l (d) : filled A.wide (x d) = Prod.fst <$> (A (x d)).serve (fun y t => (W y).serve filling t) (fun _ => none, fun _ => none) :=
      congrArg _ (Common.serve_via ..)
    simp only [l, thinned]
    rw [← one, ← two, swap a, ← e3, lazy_pieces]
  · rcases y with y | ⟨s, c⟩
    · rw [cutWorld, cuts_serve (fun _ _ => rfl), thinning, Common.serve_map, Functor.map_map, Functor.map_map]
    · rw [cutWorld, Common.serve_map, Common.serve_call, thinning, Common.serve_map, Functor.map_map, toPieces, Common.serve_via]
      have : (chunksOf Y.L s c).serve (fun p u => (fun b => (b, update u p (some b))) <$> (u p).elim (p.drawn (Y := Y)) pure) t.2 =
          toTells ((chunksOf Y.L s c).serve pieceOn t.2) := by
        rw [toTells, Common.via_serve]
        congr 1
        funext ⟨s, o⟩ v
        unfold pieceOn
        cases v (s, o) <;> cases o <;> rfl
      rw [this, tells_serve _ (hH d), Functor.map_map]
      exact congrArg _ (congrArg (fun h => Prog.serve h _ _) (funext fun p => funext fun v => Common.serve_call ..))
  · rcases y with y | ⟨s, c⟩
    · have := congrArg (fun p => (fun r => ((r.1.1, r.1.2.1, r.2), r.1.2.2)) <$> Prog.serve (H d) p u) (filling_off y.1 y.2 t)
      simp only [Common.serve_map, Functor.map_map] at this
      rw [cutWorld, cuts_serve (fun _ _ => rfl), Functor.map_map]
      simp only [W, Common.serve_call]
      exact this
    · have := congrArg (fun p => (fun r => ((upTo c r.1, r.2.1, u), r.2.2)) <$> p) (fill_seed a s t)
      simp only [Functor.map_map] at this
      simp only [cutWorld, W, toSpots, Common.serve_map, Common.serve_call, filling_tells, tells_serve _ (hH d), Functor.map_map]
      exact this

end Refine.Glaze.Play
