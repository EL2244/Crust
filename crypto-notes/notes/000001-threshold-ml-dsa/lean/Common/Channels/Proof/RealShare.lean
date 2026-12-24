import Common.Channels.Proof.LayerBase
import Common.Channels.Proof.Twin
/-! # The parties' code on tables, and zero-shares split into a corrupt and an honest part -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
theorem Draws.law_serve {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → Draws (R x × σ)) (p : Prog Q R α) (s : σ) :
    Draws.law (p.serve h s) = lawWith (lawOf h) p s := by
  induction p generalizing s with
  | ret a => exact Draws.law_pure _
  | draw d k ih =>
    show PMF.map _ (d.bind _) = d.bind _
    rw [PMF.map_bind]; exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    show PMF.map _ (lawWith _ (h x s >>= _) ()) = PMF.bind (PMF.map _ _) _
    rw [lawWith_seq, PMF.map_bind, PMF.bind_map]; exact congrArg _ (funext fun r => ih _ _)
theorem law_table {X Y : Type} [Fintype Y] [Nonempty Y] (T : X → Option Y) (x : X) :
    Draws.law (lookup T x) = ((T x).elim (unif Y) .pure).map fun y => (y, update T x (some y)) := by
  unfold lookup
  cases h : T x with
  | some y => simp only [Draws.law_pure, Option.elim, PMF.pure_map, ← h, update_eq_self]
  | none => rw [Draws.law_map, Draws.law, lawWith_sample, PMF.map_comp, PMF.map_comp]; rfl
theorem sort_filter {Id : Type} [LinearOrder Id] (S : Finset Id) (p : Id → Prop) [DecidablePred p] (i : Id) :
    ((S.filter p).erase i).sort (· ≤ ·) = ((S.erase i).sort (· ≤ ·)).filter (p ·) := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm) (pairwise_sort ..) ((pairwise_sort ..).filter _)
    ((List.perm_ext_iff_of_nodup (sort_nodup ..) ((sort_nodup ..).filter _)).2 fun a => ?_)
  simp [and_assoc]
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} (bad : τ.Id → Prop)
/-- The primitives on the tables, for the caller `c`. -/
abbrev tabH (c : Option τ.Id) := lawOf (onTab (Γ := Γ) bad c)
theorem law_realRun {β γ : Type} (s : RealSt Γ) (c : Option τ.Id) (p : Γ.Code β) (f : β × RealSt Γ → γ) :
    Draws.law (f <$> s.run bad c p) = (lawWith (tabH bad c) p (s.net, s.tab)).map fun r =>
      f (r.1, { s with net := r.2.1, tab := r.2.2 }) := by
  rw [Draws.law_map, RealSt.run, Draws.law_map, PMF.map_comp]
  exact congrArg _ (Draws.law_serve (onTab bad c) p _)
variable {bad} {i : τ.Id}
theorem tab_bad (hi : ¬ bad i) {j} (hj : bad j) (x : Γ.Input) (z) : tabH bad (some i) (.stream j x) z =
    .pure (Γ.F (z.1.named (Γ.keyOf x.2.2.2.1.1) i j) (Γ.hashed x), z) := by
  simp only [tabH, lawOf, onTab, serve, if_neg hi, if_pos hj]
  exact Draws.law_pure _
theorem tab_honest (hi : ¬ bad i) {j} (hj : ¬ bad j) (x : Γ.Input) (z) : tabH bad (some i) (.stream j x) z =
    ((z.2 (Γ.handle i j x, x)).elim (unif _) .pure).map fun y => (y, z.1, update z.2 (Γ.handle i j x, x) (some y)) := by
  simp only [tabH, lawOf, onTab, serve, if_neg hi, if_neg hj, Draws.law_map, Suite.random, law_table, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun y => ?_)
  dsimp only [comp_apply]
  congr!
theorem tab_hash (c a j r) (z : Γ.Net × Table Γ) : tabH bad c (.G a j r) z =
    ((z.1.G (a, j, r)).elim (unif _) .pure).map fun y => (y, { z.1 with G := update z.1.G (a, j, r) (some y) }, z.2) := by
  refine (Draws.law_map _ (lookup z.1.G (a, j, r))).trans ?_
  rw [law_table]
  refine (PMF.map_comp ..).trans ?_
  refine congrArg (PMF.map · _) (funext fun y => ?_)
  exact congrArg (fun G => ((y, ⟨G, z.1.named⟩, z.2) : _ × Γ.Net × Table Γ)) (by congr!)

section Share
variable {M : Type} [AddCommGroup M] [Fintype M] (read : Γ.Stream → M) (l : Label Γ.Fp Γ.W Γ.Rnd) (v : Γ.View) (k : Named Γ)
/-- The place in the table of the stream of a pair. -/
def slot (e : τ.Id × τ.Id) : Γ.Handle × Γ.Input := ((Γ.keyOf v.1.1, e.1, e.2), l, e.1, e.2, v)
def pairs (T : Table Γ) (e : τ.Id × τ.Id) : Option M := (T (slot l v e)).map read
def signed (i j : τ.Id) (y : M) : M := if i < j then y else -y
/-- The part of a zero-share that comes from corrupt peers. -/
def corrupt (i : τ.Id) (L : List τ.Id) : M :=
  (L.map fun j => signed i j (read (Γ.F (k (Γ.keyOf v.1.1) i j) (Γ.hashed (l, min i j, max i j, v))))).sum
theorem via_corrupt (S : Finset τ.Id) : (zeroShare i read l v (S.filter bad)).via (prims bad k i) =
    pure (corrupt read l v k i (((S.erase i).sort (· ≤ ·)).filter (bad ·))) := by
  rw [zeroShare, sort_filter]
  generalize (S.erase i).sort (· ≤ ·) = L
  have (L : List τ.Id) (hL : ∀ j ∈ L, bad j) : (L.mapM fun j => (fun y => if i < j then read y else -read y) <$>
      stream j (l, min i j, max i j, v)).via (prims bad k i) = pure (L.map fun j =>
      signed i j (read (Γ.F (k (Γ.keyOf v.1.1) i j) (Γ.hashed (l, min i j, max i j, v))))) := by
    induction L with
    | nil => rfl
    | cons j L ih =>
      rw [List.mapM_cons, via_bind, via_map, stream, Prog.via, prims, if_pos (hL j List.mem_cons_self)]
      show Prog.via _ (_ >>= _) = _
      rw [via_bind, ih fun a ha => hL a (List.mem_cons_of_mem _ ha)]; rfl
  rw [via_map, this _ fun j hj => by simpa using (List.mem_filter.1 hj).2]; rfl
theorem pairs_update (T : Table Γ) (e : τ.Id × τ.Id) (y) :
    pairs read l v (update T (slot l v e) (some y)) = update (pairs read l v T) e (some (read y)) := by
  funext e'
  by_cases c : e' = e
  · subst c; simp [pairs]
  · rw [update_of_ne c, pairs, update_of_ne fun h => c (Prod.ext (congrArg (·.2.2.1) h) (congrArg (·.2.2.2.1) h)), pairs]
theorem share_cp (hi : ¬ bad i) (hr : (unif Γ.Stream).map read = unif M) : ∀ (L : List τ.Id) (z : Γ.Net × Table Γ),
    Cp (fun r r' => r.1.sum = corrupt read l v z.1.named i (L.filter (bad ·)) + r'.1 ∧ r.2.1 = z.1 ∧ r'.2 = pairs read l v r.2.2 ∧
        ∀ y, (∀ e, y ≠ slot l v e) → r.2.2 y = z.2 y)
      (lawWith (tabH bad (some i)) (L.mapM fun j => (fun y => if i < j then read y else -read y) <$>
        stream j (l, min i j, max i j, v)) z) (Pads.share i (L.filter (¬ bad ·)) (pairs read l v z.2))
  | [], z => Coupled.pure ⟨by simp [corrupt], rfl, rfl, fun _ _ => rfl⟩
  | j :: L, z => by
    rw [List.mapM_cons, bind_map_left, lawWith_seq, stream, show lawWith (tabH bad (some i)) (.ask (.stream j _) .ret) z = _ from
      lawWith_call ..]
    by_cases hj : bad j
    · rw [tab_bad hi hj, PMF.pure_bind, List.filter_cons_of_pos (p := (bad ·)) (by simpa using hj),
        List.filter_cons_of_neg (p := (¬ bad ·)) (by simpa using hj), bind_pure_comp, lawWith_map, ← PMF.map_id (Pads.share ..)]
      refine Coupled.map ((share_cp hi hr L z).imp fun r r' h => ⟨?_, h.2⟩)
      simp only [List.sum_cons, h.1, corrupt, List.map_cons, signed, id, add_assoc]
    · rw [tab_honest hi hj, List.filter_cons_of_neg (p := (bad ·)) (by simpa using hj),
        List.filter_cons_of_pos (p := (¬ bad ·)) (by simpa using hj), Pads.share,
        PMF.bind_map]
      refine Cp.bind (Rel := fun y y' => y' = read y) ?_ ?_
      · show Cp _ ((z.2 (slot l v (min i j, max i j))).elim _ _) _
        rw [pairs]
        cases z.2 (slot l v (min i j, max i j)) with
        | some y => exact Coupled.pure rfl
        | none =>
          have := Cp.maps (Rel := fun y y' => y' = read y) (unif Γ.Stream) (f := id) (g := read) fun _ _ => rfl
          rw [PMF.map_id, hr] at this
          exact this
      rintro y _ rfl
      simp only [comp_apply, bind_pure_comp, lawWith_map]
      refine Coupled.map ?_
      rw [← pairs_update]
      refine (share_cp hi hr L (z.1, update z.2 (slot l v (min i j, max i j)) (some y))).imp fun r r' h =>
        ⟨?_, h.2.1, h.2.2.1, fun x hx => (h.2.2.2 x hx).trans (update_of_ne (hx _) ..)⟩
      simp only [List.sum_cons, h.1, Prod.map, add_left_comm]
theorem zeroShare_cp (hi : ¬ bad i) (hr : (unif Γ.Stream).map read = unif M) (S : Finset τ.Id) (z : Γ.Net × Table Γ) :
    Cp (fun r r' => r.1 = corrupt read l v z.1.named i (((S.erase i).sort (· ≤ ·)).filter (bad ·)) + r'.1 ∧ r.2.1 = z.1 ∧
        r'.2 = pairs read l v r.2.2 ∧ ∀ y, (∀ e, y ≠ slot l v e) → r.2.2 y = z.2 y)
      (lawWith (tabH bad (some i)) (zeroShare i read l v S) z)
      (Pads.share i (((honest bad S).erase i).sort (· ≤ ·)) (pairs read l v z.2)) := by
  rw [zeroShare, lawWith_map, honest, sort_filter, ← PMF.map_id (Pads.share ..)]
  exact Coupled.map (share_cp read l v hi hr _ z)
end Share
theorem unif_pad : (unif Γ.Stream).map (·.1) = unif ρ.V := ext_mean fun g => by
  rw [mean_map, mean_unif_prod]; simp only [mean_const]
theorem unif_check : (unif Γ.Stream).map (·.2.1) = unif ρ.D := ext_mean fun g => by
  rw [mean_map, mean_unif_prod]
  simp only [mean_unif_prod fun b : ρ.D × Γ.Tag => g b.1, mean_const]
end Common.Channels
