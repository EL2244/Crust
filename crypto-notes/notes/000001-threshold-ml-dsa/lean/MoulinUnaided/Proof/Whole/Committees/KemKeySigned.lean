import MoulinUnaided.Proof.Whole.Committees.KeyTop
import MoulinUnaided.Proof.Whole.Kem.Plan
import MoulinUnaided.Proof.Whole.Kem.Signed
open _root_.Common Common.Coin Common.Hop Shared.Gauss Moulin.Base Moulin.Engine MoulinUnaided.Whole.Pairwise.KemCode
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset Function
open scoped ENNReal
open _root_.Common (ofCoins Tab lazyT avg laws beside)
open Common.Hop (val)
open _root_.Common (Game)
open Shared.Gauss.Tool.Hyb (tab val_ret val_pure val_draw val_ask val_bind val_map val_sample val_aside avg_bind' avg_map odds_val)
variable {G : Setup} {T : Kinds} {α β γ ω Q Z : Type} {V : Z → Type} {I Q₀ : Type} {R₀ : Q₀ → Type} {N : Hosts G}
  (K : Kem) (nb : ℕ) (f : Public N → Prf G T) {Λ : Layer I R₀ α (Public N) Nothing Bool} {B : Net G T I R₀} (S : Sight B Λ.σ)
  (A : I × (Host N → Bytes) → Common.Prog (Up B N) (Up.Reply B N) α)

theorem side_kem (s : Slot N) (real : Bool) :
    side K real ((toKem K nb f Λ S s).run A) = mixed K f 0 (called (N := N) K nb S A) 1 (place s + if real then 0 else 1) := by
  have e (key : Bytes) (c : Bytes × Block) (d : Bytes → Option Block) :
      Hop.val Tool.Hyb.nil (fun b _ => indB b) (((toKem K nb f Λ S s).run A (key, c)).via fun y => pure (d y)) () =
      distM 0 ((kemOn K f (called K nb S A) s key c).under Coin.call (fun y _ => pure (d y, ())) ()) true := by
    rw [Tool.Hyb.val_via, toKem, atop_eq (φ := fun _ _ => ()) (hs := rfl) (h := fun w => fun
      | .dec a y, _ => pure (if a = s.1 then (d y).getD 0 else K.dec (K.gen (w.1 a)).2 y, ())
      | .table s' x, _ =>
        let c' := K.enc (update (fun a => (K.gen (w.1 a)).1) s.1 key s'.1) (w.2.1 s')
        pure (f (update (fun a => (K.gen (w.1 a)).1) s.1 key) (if s' = s then c else (c'.1, if place s' < place s then w.2.2 s' else c'.2)).2 x, ())
      | .named _ x, _ => pure (f (update (fun a => (K.gen (w.1 a)).1) s.1 key) 0 x, ())) (ha := fun w y t F₀ F g => ?_)]
    · unfold kemOn
      rw [Cipher.under_bind, Cipher.under_setup, lawM_setup_bind, avg_pair, avg_pair]
      refine congrArg _ (funext fun w => ?_)
      rw [mean_flat_prod]
      refine congrArg _ (funext fun m => ?_)
      rw [Cipher.under_bind, Cipher.under_unif, lawM_unif_bind]
      refine congrArg _ (funext fun u => ?_)
      rw [Cipher.under_under]
      refine congrArg (fun h => distM 0 (Over.under _ Coin.call h ()) true) (funext₂ fun y _ => ?_)
      cases y with
      | dec a y => dsimp only; split_ifs <;> rfl
      | _ => rfl
    · cases y with
      | dec a y =>
        dsimp only
        split_ifs
        · exact (val_map ..).trans ((val_below ..).trans ((avg_pure _ _).trans (by symm; exact avg_pure _ _)))
        · (symm; exact (avg_pure _ _).trans (by symm; exact val_pure ..))
      | _ => (symm; exact (avg_pure _ _).trans (by symm; exact val_pure ..))
  have b {γ : Type} [Fintype γ] [Nonempty γ] (k : γ → M Bool) :
      distM 0 (Coin.unif γ >>= k) true = mean (Common.unif γ) fun a => distM 0 (k a) true := by
    rw [lawM_bind, PMF.bind_apply, lawM_unif]; rfl
  have c : PrM 0 (Coin.unif Wide >>= fun w₀ => Coin.unif Block >>= fun b₀ => Coin.unif Block >>= fun u₀ =>
      (kemOn K f (called (N := N) K nb S A) s (K.gen w₀).1 ((K.enc (K.gen w₀).1 b₀).1,
        if real then (K.enc (K.gen w₀).1 b₀).2 else u₀)).under Coin.call
        (fun y _ => pure (if y = (K.enc (K.gen w₀).1 b₀).1 then none else some (K.dec (K.gen w₀).2 y), ())) ()) =
      mixed K f 0 (called (N := N) K nb S A) 1 (place s + if real then 0 else 1) := by
    simp only [Cipher.kemOn_eq, Cipher.mixed_eq, PrM, b]
    exact congrArg _ (Cipher.mean_updates s.1 s fun w m u =>
      distM 0 (Cipher.mixedAt K f (called (N := N) K nb S A) 1 (place s + if real then 0 else 1) w m u) true)
  rw [← c]
  unfold side
  simp only [odds_val, val_bind, val_sample, e, PrM, lawM_unif_bind, avg_pair, mean_flat_prod]
theorem table_sides : let D := (toTable N K nb f Λ S).run A
    (keying _ (joint N f) true).chance D = PrM 0 (Over.under (tableOn (N := N) K f (called (N := N) K nb S A)) Coin.call
      (fun y T => (fun r => (joint N f r.1 y.2, r.2)) <$> lazily (V := fun _ => Block) y.1 T) fun _ => none) ∧
    (keying _ (joint N f) false).chance D = PrM 0 (Over.under (tableOn (N := N) K f (called (N := N) K nb S A)) Coin.call lazily fun _ => none) :=
  prf_sides (joint N f) fun ω h s => by
    rw [toTable, atop_eq (φ := fun t _ => t) (hs := rfl) (h := fun w => fun
      | .dec a y, t => pure (K.dec (K.gen (w.1 a)).2 y, t) | .table s x, t => h (s, (Drawn.of K w.1 w.2).pk, x) t
      | .named _ x, t => pure (f (Drawn.of K w.1 w.2).pk 0 x, t))
      (ha := fun w y t F₀ F g => ?_)]
    · unfold tableOn
      rw [under_setup, lawM_setup_bind]
      refine congrArg _ (funext fun w => ?_)
      rw [under_under]
      refine congrArg (fun h => distM 0 (Over.under _ Coin.call h s) true) (funext₂ fun y t => ?_)
      cases y with
      | table s x => simp only [inner_map, Functor.map_map]; exact ((id_map _).trans (inner_ask _ h t)).symm
      | _ => rfl
    · cases y with
      | table s x => exact val_below _ _ (s, _, x) ..
      | _ => (symm; exact (avg_pure _ _).trans (by symm; exact val_pure ..))
theorem pair_sides : let D := (toPair N K nb f Λ S).run A
    (keying _ (joint N f) true).chance D = PrM 0 (Over.under (pairOn (N := N) K f (called (N := N) K nb S A)) Coin.call
      (fun y T => (fun r => (joint N f r.1 y.2, r.2)) <$> lazily (V := fun _ => Block) y.1 T) fun _ => none) ∧
    (keying _ (joint N f) false).chance D = PrM 0 (Over.under (pairOn (N := N) K f (called (N := N) K nb S A)) Coin.call lazily fun _ => none) :=
  prf_sides (joint N f) fun ω h s => by
    rw [toPair, atop_eq (φ := fun t F => (fun y : Slot N × Input G T => F (.table y.1 y.2), t)) (hs := rfl) (h := fun w => fun
      | .dec a y, t => pure (K.dec (K.gen (w.1 a)).2 y, t) | .table s x, t => (fun r => (r.1, r.2, t.2)) <$> lazily (s, x) t.1
      | .named n x, t => (fun r => (r.1, t.1, r.2)) <$> h (n, (Drawn.of K w.1 w.2).pk, x) t.2) (ha := fun w y t F₀ F g => ?_)]
    · unfold pairOn
      rw [under_setup, lawM_setup_bind]
      refine congrArg _ (funext fun w => ?_)
      rw [under_under']
      refine congrArg (fun h => distM 0 (Over.under _ Coin.call h _) true) (funext₂ fun y t => ?_)
      cases y with
      | dec => rfl
      | table s x => simp only [inner_lazily, Functor.map_map]
      | named n x => simp only [inner_map, Functor.map_map]; exact congrArg _ (inner_ask _ h t.2).symm
    · cases y with
      | dec => (symm; exact (avg_pure _ _).trans (by symm; exact val_pure ..))
      | named n x => rw [lawM_map, Tool.Hyb.avg_map]; exact val_below _ _ (n, _, x) ..
      | table s x =>
        refine (val_table _ (sides Λ) (Sum.inr (Ora.table s x)) ..).trans ?_
        rw [tab_right, Tool.Hyb.avg_map, lawM_map, Tool.Hyb.avg_map, ← tab_lazily]
        unfold tab
        dsimp only
        cases F (.table s x) with
        | some v => exact (avg_pure _ _).trans (by symm; exact avg_pure _ _)
        | none =>
          exact (Tool.Hyb.avg_map ..).trans ((congrArg _ (funext fun v => congrArg (g v F₀ ⟨·, t⟩) (tabled_update (d' := fun _ _ => propDecidable _) F s x v))).trans
            (by symm; exact Tool.Hyb.avg_map ..))
theorem signed (hL : ∀ p, ∃ g : Ghost S.tabled, Lawful (below (started Λ p)) 0 g ∧ ∀ a z, g.lost z → (started Λ p).fin a z = 1) :
    let t := (toTable N K nb f Λ S).run A; let u := (toPair N K nb f Λ S).run A
    (keyed N K nb f Λ S).chance A ≤ Fintype.card (Slot N) * K.fail +
      #{p : Slot N × Slot N | place p.1 < place p.2 ∧ p.1.1 = p.2.1} * K.clash +
      ∑ s : Slot N, (side K true ((toKem K nb f Λ S s).run A) - side K false ((toKem K nb f Λ S s).run A)) +
      ((keying _ (joint N f) true).chance t - (keying _ (joint N f) false).chance t) +
      ((keying _ (joint N f) true).chance u - (keying _ (joint N f) false).chance u) +
      nb / 2 ^ 256 + (given N K Λ).chance ((plain N K nb f B).run A) := by
  intro t u
  have a1 := hopDecaps G T N K f 0 (called (N := N) K nb S A)
  have a3 := Pair.hopPair G T N K f 0 (called (N := N) K nb S A)
  have a6 := hopGuess G T N K f 0 (called (N := N) K nb S A) nb fun pk => fails_caller (U := under (started Λ pk) S) K nb _ A pk
  have a7 := lazy_le (N := N) K nb f S A (hopPads keeps_hold) hL
  have e : ∑ s : Slot N, (mixed K f 0 (called (N := N) K nb S A) 1 (place s) - mixed K f 0 (called (N := N) K nb S A) 1 (place s + 1)) =
      mixed K f 0 (called (N := N) K nb S A) 1 0 - mixed K f 0 (called (N := N) K nb S A) 1 (Fintype.card (Slot N)) := by
    rw [← Finset.sum_range_sub' (mixed K f 0 (called (N := N) K nb S A) 1), ← Fin.sum_univ_eq_sum_range fun i =>
      mixed K f 0 (called (N := N) K nb S A) 1 i - mixed K f 0 (called (N := N) K nb S A) 1 (i + 1)]
    exact Fintype.sum_equiv (Fintype.equivFin _) _ _ fun _ => rfl
  have k (s : Slot N) : side K true ((toKem K nb f Λ S s).run A) - side K false ((toKem K nb f Λ S s).run A) =
      mixed K f 0 (called (N := N) K nb S A) 1 (place s) - mixed K f 0 (called (N := N) K nb S A) 1 (place s + 1) := by
    rw [side_kem, side_kem]; rfl
  obtain ⟨t1, t2⟩ := table_sides (N := N) K nb f S A
  obtain ⟨u1, u2⟩ := pair_sides (N := N) K nb f S A
  have T1 : (keying (Slot N) (joint N f) true).chance t = mixed K f 0 (called (N := N) K nb S A) 1 (Fintype.card (Slot N)) :=
    t1.trans (mixed_real K f 0 _).symm
  have T2 : (keying (Slot N) (joint N f) false).chance t = lazy K f 0 (called (N := N) K nb S A) 1 := t2.trans (lazy_ideal K f 0 _).symm
  have U1 : (keying (Known G T) (joint N f) true).chance u = named K f 0 (called (N := N) K nb S A) := u1.trans (named_real K f 0 _).symm
  have U2 : (keying (Known G T) (joint N f) false).chance u = lazy K f 0 (called (N := N) K nb S A) 2 := u2.trans (lazy_ideal' K f 0 _).symm
  rw [keyed_eq, Finset.sum_congr rfl fun s _ => k s, e, T1, T2, U1, U2]
  dsimp only at a1 a3
  linarith
end MoulinUnaided.Whole.Pairwise.OnHosts
