import LedgerRules.NodeCore
import LedgerRules.HistoryLaw
/-! The node in a form that the kernel evaluates at the standard dials (equal to the node: node_fast): merge sort by fuel;
    idle history rows at the empty start state are recognised instead of checked. -/
namespace LedgerRules.ChainCircuits.Fast
open List
def mg (le : α → α → Bool) : Nat → List α → List α → List α
  | n + 1, x :: xs, y :: ys => if le x y then x :: mg le n xs (y :: ys) else y :: mg le n (x :: xs) ys
  | _, xs, ys => xs ++ ys
theorem mg_eq (le : α → α → Bool) : ∀ n xs ys, xs.length + ys.length ≤ n → mg le n xs ys = merge xs ys le
  | 0, [], _, _ | _ + 1, [], _, _ => by simp [mg]
  | 0, _ :: _, _, h => by simp at h
  | _ + 1, _ :: _, [], _ => by simp [mg]
  | n + 1, x :: xs, y :: ys, h => by
    simp only [length_cons] at h
    rw [mg, merge, mg_eq le n xs _ (by simp; omega), mg_eq le n _ ys (by simp; omega)]
def ms (le : α → α → Bool) : Nat → List α → List α
  | n + 1, a :: b :: r => let l := a :: b :: r; let k := (l.length + 1) / 2; mg le l.length (ms le n (l.take k)) (ms le n (l.drop k))
  | _, l => l
theorem ms_eq (le : α → α → Bool) : ∀ n l, l.length ≤ n → ms le n l = mergeSort l le
  | 0, [], _ | _ + 1, [], _ | _ + 1, [_], _ => by simp [ms]
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: b :: r, h => by
    simp only [length_cons] at h
    rw [ms, mergeSort]
    simp only [MergeSort.Internal.splitInTwo_fst, MergeSort.Internal.splitInTwo_snd]
    rw [ms_eq le n _ (by simp; omega), ms_eq le n _ (by simp; omega), mg_eq le _ _ _ (by simp; omega)]
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (em : Bool) (Hs : Hist)
abbrev Srt (W : Type) := (α : Type) → (α → Doc W) → List α → List α
def srt : Srt W := fun _ f l => ms (fun a b => Doc.cmp o.lt (f a) (f b) != .gt) l.length l
omit [DecidableEq W] in
theorem srt_eq : srt o = fun _ => Doc.sortOn o.lt := funext fun _ => funext fun _ => funext fun _ => ms_eq _ _ _ (Nat.le_refl _)
def Rf : Fact W → Wit W → Option (List (W × W))
  | .v x, .v ls w => let A := val o; let ps := (x.on.zip w.pos).map fun q => (A.and q.1 (q.2.key A P w.e).1, (q.2.key A P w.e).2)
    if ps.length = P.C ∧ ps.all (!·.1) = true ∧ w.hr = Hs.root o Hs.init ∧ w.e = .ofNat (P.x 0) ∧ Hs.build o [] ps = some w.hist then
      R o P { Hs with shape := [], chk := fun _ _ _ _ _ => [] } box (.v x) (.v ls { w with hist := [] }) else R o P Hs box (.v x) (.v ls w)
  | f, w => R o P Hs box f w
theorem Rf_eq (law : Law o P Hs) : Rf o P Hs = R o P Hs box := by
  funext f w
  unfold Rf; split
  · dsimp only; split
    · rename_i x ls w h
      obtain ⟨a, b⟩ := law.build_ok .nil h.1 (fun p m q => by have := all_eq_true.1 h.2.1 p m; simp [q] at this) h.2.2.2.2 nofun
      rw [← h.2.2.1, length_nil, ← h.2.2.2.1] at b
      have e : ∀ a, P.ok (V (val o) P Hs { x with anc := a } w) = P.ok (V (val o) P { Hs with shape := [], chk := fun _ _ _ _ _ => [] } { x with anc := a } { w with hist := [] }) := fun _ => by
        unfold V; unfold Par.ok at b ⊢; rw [all_append]; erw [b]; rw [all_append (ys := [])]; rfl
      simp only [R, e, VWit.shape, a, beq_self_eq_true, map_nil]
    · rfl
  · rfl
variable (s : Srt W) (r : Fact W → Wit W → Option (List (W × W)))
def proveF (an : Anc W) (find : W → Option (Path W Bool)) (hist : List (Bool × W × U) → Option (List (Row W U Bool)))
    (live : W → Bool) (nk : Nat → W) (p : Plan W) (fee : Nat) : Option (Pack W × List (Stp W)) := do
  let ws ← p.wits o P nk an find hist []
  guard (fee < UInt64.size && ws.all (·.1.pos.all fun y => let k := y.key (val o) P (.ofNat (P.x an.n)); !k.1 || live k.2.1))
  let b := p.body o P Hs (P.x an.n) fee ws
  guard (ws.zipIdx.all fun (w, k) => (r (.v (b.vpub o P (an.word o P) k)) (.v [] w.1)).isSome)
  pure ([(b, an.n, an.word o P)], ws.zipIdx.flatMap fun (w, k) =>
    [.own (.v (b.vpub o P (an.word o P) k)) (.v [] w.1), .own (.s (b.spub o P k)) (.s w.2)])
def coreF : Core W :=
  { coreV o P em Hs (fun _ => 0) (arch o P Hs) with
    R := r
    prove := fun ks _ ch p _ _ fee d _ => let a := arch o P Hs ch; let n := ch.length - d
      (a.ancs[n]?.bind fun an => proveF o P Hs r an (a.find o P n) (Hs.build o (a.views.take n)) (a.live o P Hs) (fun j => (ks (0, j)).nk) p fee).map fun x => (x.1, x.2, ())
    agg := fun ch op ks _ => (agg o P (arch o P Hs ch) op ks).map fun x => (s _ (kS o P) x.1, x.2)
    mkBlk := fun _ ks => s _ (dPackS o P) ks
    claims := fun (k : Pack W) => (if s _ (kS o P) k == k && (!em || !k.isEmpty) then k.facts o P else [noFact o P], []) }
def profF (c : Core W) : Core W := let ids (k : c.Pack) := s _ .w ((c.packTxs k).map (c.head · |>.txid))
  { prof o c none with
    agg := fun ch op ks co => (c.agg ch op (ks.map (·.1)) co).map fun r =>
      let l := ids r.1; let src := ((if op = .merge then ks else ks.take 1).flatMap (·.2)).filter (·.live.any l.contains)
      ((r.1, s _ Piece.doc (src.map fun y => { y with live := y.live.filter l.contains, dead := s _ .w (y.dead ++ y.live.filter (!l.contains ·)) })), r.2) }
theorem core_fast (law : Law o P Hs) : coreV o P em Hs (fun _ => 0) (arch o P Hs) = coreF o P em Hs (srt o) (Rf o P Hs) := by rw [srt_eq, Rf_eq o P Hs law]; rfl
theorem node_fast (law : Law o P Hs) : node P Hs em none W o = profF o (srt o) (coreF o P em Hs (srt o) (Rf o P Hs)) := by
  rw [← core_fast o P em Hs law, srt_eq]; rfl
end LedgerRules.ChainCircuits.Fast
