import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.VeilDeposit
/-! # From pads to strings: padded messages, and the first step -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Veil.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Finset Function Common Common.Hop MoulinMajority MoulinMajority.Linking.Guess
open MoulinHelped.Sessions hiding Room Given
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
open MoulinHelped.Sealed.OnBytes.Veil (Known Agree Grew alike counted' rest sgn nth_zero' sgn_zero nth_at known_padOf pair_swap' pair_inj pair_eq sum_pads tr avg_padded trade
  avg_swapped leaves_congr only_mono dropped avg_pair guess swap swap_swap filter_owns calls_neither rest_eq)
variable {G : Setup} {s t : Mid G} {T T' U U' : Tb G} {i : Party G} {v : Dig} {S : Finset (Party G)} {n : ℕ × ℕ} {own : Bool} {d : ℝ≥0∞} {κ : Ring G}

def used (v : Dig) (x : Finset (Party G) × (ℕ × ℕ) × Bool) (s : Mid G) : Mid G := { s with uses := (v, .inr x) :: s.uses }
def speaks (v : Dig) (i : Party G) (z : Vals × Vals) (s : Mid G) : Mid G := { s with spoke := ((v, i), z) :: s.spoke }
theorem Rel.used (h : Rel s T t T') (u : t.Serves v (.inr (S, n, own))) (h₁ : n.1 ≤ 2 ^ 21) (h₂ : n.2 ≤ 2 ^ 21) :
    Rel (used v (S, n, own) s) T (used v (S, n, own) t) T' := by
  refine ⟨by rw [h.state]; rfl, by simp only [Wider.used, h.uses], h.named, h.keys, h.plain, fun a ma b mb e => ?_,
    fun r x e => .tail _ (h.owner r x e), fun x r m => h.dep x r ((List.mem_cons.1 m).resolve_left nofun), fun x m => h.free x fun y u => m y (.tail _ u), h.lanes,
    fun x j e => let ⟨S, n, own, m, u⟩ := h.spoken x j e; ⟨S, n, own, .tail _ m, u⟩, h.unspoken, fun x S' n' own' m => ?_⟩
  · rcases List.mem_cons.1 ma with rfl | ma <;> rcases List.mem_cons.1 mb with rfl | mb
    exacts [rfl, (u b mb e.symm).symm, u a ma e, h.one a ma b mb e]
  by_cases old : (x, Sum.inr (S', n', own')) ∈ t.uses
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h.round x S' n' own' old
    exact ⟨h₁, h₂, h₃, fun j y w e => (h₄ j y w e).grow (fun _ _ => rfl) fun c => ⟨c, rfl⟩⟩
  cases (List.mem_cons.1 m).resolve_right old
  have no (y) (my : (v, y) ∈ t.uses) : False := old (by rwa [← show y = _ from u _ my rfl])
  refine ⟨h₁, h₂, fun a b _ _ => (h.free v no _).1, fun j y w e => ?_⟩
  obtain ⟨_, _, _, m', -⟩ := h.spoken v j (Option.isSome_iff_exists.2 ⟨_, e⟩)
  exact (no _ m').elim
theorem look_spoken (z x j) : (speaks v i z t).spoke.lookup (x, j) = if (x, j) = (v, i) then some z else t.spoke.lookup (x, j) := by
  simp only [speaks, List.lookup_cons]
  by_cases e : (x, j) = (v, i)
  · rw [if_pos e, e, beq_self_eq_true]
  · rw [if_neg e, beq_false_of_ne e]
theorem closed_of {z x} (c : t.Closed x S) : (speaks v i z t).Closed x S := fun j m => by
  rw [look_spoken]; split_ifs
  exacts [rfl, c j m]
/-- Party i speaks for the first time. The left table grew by pads of i with parties that have not spoken, and the right one by its string and spare cell. -/
theorem Rel.speak (h : Rel s T t T') (m : (v, .inr (S, n, own)) ∈ t.uses) (mi : i ∈ S \ G.corrupt) (e : t.spoke.lookup (v, i) = none) (z) {y w}
    (g : Grew (fun c => ∃ j, t.spoke.lookup (v, j) = none ∧ c = .inl (.inl (.pad v (pairOf i j)))) T U)
    (g' : Grew (fun c => c = .inl (.inl (.string v i)) ∨ c = .inl (.inl (.spare v i i))) T' U') (sd : Said U U' (speaks v i (y, w) t) v S n own i y w) :
    Rel (speaks v i z s) U (speaks v i (y, w) t) U' := by
  have p (x q) (u : ∀ j, t.spoke.lookup (v, j) = none → (x, q) ≠ (v, pairOf i j)) : padCell U x q = padCell T x q :=
    g _ (by rintro ⟨j, a, ⟨⟩⟩; exact u j a rfl)
  have far {x q y} (u : (x, y) ∈ t.uses) (n : y ≠ .inr (S, n, own)) : padCell U x q = padCell T x q :=
    p x q fun j _ c => by cases c; exact n (h.one _ u _ m rfl)
  have p' (x q) : padCell U' x q = padCell T' x q := g' _ (by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩))
  have l' (x q) : laneCell U' x q = laneCell T' x q := g' _ (by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩))
  have s' (x j) (u : (x, j) ≠ (v, i)) : stringCell U' x j = stringCell T' x j := g' _ (by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩); exact u rfl)
  have x' (x j) (u : (x, j) ≠ (v, i)) : spareCell U' x j = spareCell T' x j := g' _ (by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩); exact u rfl)
  refine ⟨by rw [h.state]; rfl, h.uses, h.named, fun ⟨x, j⟩ => ?_, fun c u => ?_, h.one, h.owner, fun x r u => ⟨(h.dep x r u).1, fun q => ?_⟩,
    fun x u q => ?_, fun r u q => (l' ..).trans (h.lanes r u q), fun x j u => ?_, fun x j u => ?_, fun x S' n' own' u => ?_⟩
  · rw [look_spoken, look_spoken]; split_ifs
    exacts [rfl, h.keys _]
  · rw [g c (by rintro ⟨j, -, rfl⟩; exact u), g' c (by rintro (rfl | rfl) <;> exact u)]; exact h.plain c u
  · rw [far u nofun, l', p']; exact (h.dep x r u).2 q
  · rw [p x q fun j _ c => by cases c; exact u _ m, p']; exact h.free x u q
  · rw [look_spoken] at u
    split_ifs at u with c
    · cases c; exact ⟨S, n, own, m, mi⟩
    · exact h.spoken x j u
  · rw [look_spoken] at u
    split_ifs at u with c
    rw [s' x j c, x' x j c]; exact h.unspoken x j u
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h.round x S' n' own' u
    refine ⟨h₁, h₂, fun a b ua ub => ?_, fun j y' w' uj => ?_⟩
    · rw [look_spoken] at ua ub
      split_ifs at ua ub with ca cb
      refine (p _ _ fun j _ c => ?_).trans (h₃ a b ua ub)
      have ex : x = v := congrArg Prod.fst c
      rcases pair_eq (show pairOf a b = pairOf i j from congrArg Prod.snd c) with c | c
      exacts [ca (by rw [c.1, ex]), cb (by rw [c.2, ex])]
    · rw [look_spoken] at uj
      split_ifs at uj with c
      · cases c; cases uj; cases h.one _ u _ m rfl; exact sd
      refine (h₄ j y' w' uj).grow (fun k _ => p _ _ fun j' a c' => ?_) fun c' => ⟨fun u => c' (closed_of u), x' x j c⟩
      have ex : x = v := congrArg Prod.fst c'
      rcases pair_eq (show pairOf j k = pairOf i j' from congrArg Prod.snd c') with c' | c'
      · exact c (by rw [c'.1, ex])
      · rw [c'.1, ex, a] at uj; cases uj
theorem padded_left {m} {W : Vals × Mid G → Low G Bool} {a} (k : Known (RealKem.belowLaw G) T (padOf i S (s.lane true false none i κ v)) a) :
    lazy (RealKem.belowLaw G) (s.padded true false i κ v S n own m >>= W) T true = lazy (RealKem.belowLaw G) (W (leaves S n own i (m + a),
      if (s.spoke.lookup (v, i)).isSome then used v (S, n, own) s else speaks v i (m + a, m + a) (used v (S, n, own) s))) T true := by
  rw [Mid.padded, then_assoc, k]
  rcases s.spoke.lookup (v, i) with _ | z <;> rfl
theorem core_padded {m} (mi : i ∈ S \ G.corrupt) (h₁ : n.1 ≤ 2 ^ 21) (h₂ : n.2 ≤ 2 ^ 21) {W W' : Vals × Mid G → Low G Bool} (h : Rel s T t T') (w : After W W' d)
    (g : t.Serves v (.inr (S, n, own))) :
    lazy (RealKem.belowLaw G) (s.padded true false i κ v S n own m >>= W) T true ≤ lazy (RealKem.belowLaw G) (halfPadded t i κ v S n own m >>= W') T' true + d := by
  refine opened (t := t) i κ v h.plain fun π U U' a gr gr' f => ?_
  replace h := h.tables a gr gr'
  have h' := h.used g h₁ h₂
  obtain ⟨-, -, h₃, h₄⟩ := h'.round v S n own (.head _)
  have k := known_loose (S := S) (filled_right a f)
  have ks := h.keys (v, i)
  rcases e : t.spoke.lookup (v, i) with _ | ⟨y₀, w₀⟩
  swap
  · have sd := h₄ i y₀ w₀ e
    rw [padded_left (known_tight h.beside f sd.full), ks, e, if_pos Option.isSome_some, halfPadded, if_neg fun c => by rw [e] at c; cases c.1]
    rw [Mid.padded, then_assoc, k, e]
    refine le_of_eq_of_le (congrArg (fun b => lazy _ (W (b, _)) U true) (leaves_congr h₁ h₂ fun c hc => ?_)) (w _ _ _ _ _ h')
    simp only [Pi.add_apply, Pi.sub_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, if_true]
    refine ⟨?_, fun o => ?_⟩
    · rw [(sd.fits c hc).1]; simp only [Pi.add_apply, Prod.fst_add]; abel
    · rw [(sd.fits c hc).2 o]; simp only [Pi.add_apply, Prod.snd_add]; abel
  by_cases c : t.Closed v (S.erase i)
  · have all (j) (u : j ∈ rest S i) : ∃ y w, t.spoke.lookup (v, j) = some (y, w) ∧ Said U U' (used v (S, n, own) t) v S n own j y w := by
      obtain ⟨⟨y, w⟩, e⟩ := Option.isSome_iff_exists.1 (c j (rest_eq ▸ u)); exact ⟨y, w, e, h₄ j y w e⟩
    have nc : ¬ (used v (S, n, own) t).Closed v S := fun u => by have := u i mi; rw [show (used v (S, n, own) t).spoke = t.spoke from rfl, e] at this; cases this
    have full (j) (u : j ∈ rest S i) : (padCell U v (pairOf i j)).isSome := by
      obtain ⟨y, w, -, sd⟩ := all j u
      rw [pair_swap']; exact sd.full i (mem_erase.2 ⟨(ne_of_mem_erase u).symm, mi⟩)
    have ke : Known (RealKem.belowLaw G) U' (each G.n fun k => if k ∈ rest S i then look (.spare v k k) else pure 0)
        fun k => if k ∈ rest S i then (spareCell U' v k).getD 0 else 0 := Known.each fun j => by
      split_ifs with u
      · obtain ⟨y, w, -, sd⟩ := all j u
        obtain ⟨x, ex, -⟩ := sd.spare nc
        rw [ex]; exact known_look (c := .spare v j j) ex
      · exact .pure
    have fits (c : ℕ) (hc : c < 2 ^ 21) : closing t v S n own i (m + openPad i S π) (fun k => if k ∈ rest S i then (spareCell U' v k).getD 0 else 0) c =
        (m + openPad i S π + padIn U v S i) c := by
      have z := congrFun (owed_eq (t := used v (S, n, own) t) mi all) c
      simp only [Pi.add_apply, Finset.sum_apply] at z
      rw [Pi.add_apply _ (padIn U v S i), ← z]
      refine Prod.ext ?_ ?_
      · simp only [closing, Pi.add_apply, Prod.fst_add, Prod.fst_sum]
        rw [sum_eq_zero fun j u => ?_, add_zero]; · rfl
        obtain ⟨y, w, e, sd⟩ := all j u
        rw [show (used v (S, n, own) t).spoke = t.spoke from rfl, e]; exact sub_eq_zero.2 (sd.fits c hc).1
      · simp only [closing, Pi.add_apply, Prod.snd_add, Prod.snd_sum]
        rw [add_assoc _ ((Mid.owed t v S i c).2)]
        refine congrArg _ (congrArg _ ?_)
        rw [sum_filter, show ∀ f : Party G → Fq, (if own = true then ∑ j ∈ rest S i, f j else 0) = ∑ j ∈ rest S i, if own = true then f j else 0 from
          fun f => by split_ifs <;> simp]
        refine sum_congr rfl fun j u => ?_
        obtain ⟨y, w, e, sd⟩ := all j u
        obtain ⟨x, ex, hx⟩ := sd.spare nc
        rw [show (used v (S, n, own) t).spoke = t.spoke from rfl, e, if_pos u, ex]
        by_cases o : own = true ∧ Owns S n j c
        · rw [if_pos o.1, if_pos o.2, Option.getD_some, hx c o.1 o.2]; rfl
        · refine .trans ?_ (sub_eq_zero.2 ((sd.fits c hc).2 o)).symm
          split_ifs with o₁ o₂
          exacts [(o ⟨o₁, o₂⟩).elim, rfl, rfl]
    rw [padded_left (known_tight h.beside f full), ks, e, if_neg nofun, halfPadded, if_pos ⟨e, c⟩, then_assoc, k, then_assoc, ke, pure_bind]
    refine le_of_eq_of_le (congrArg (fun b => lazy _ (W (b, _)) U true) (leaves_congr h₁ h₂ fun c hc => by rw [fits c hc, add_assoc]; exact ⟨rfl, fun _ => rfl⟩))
      (w _ _ _ _ _ (h'.speak (.head _) mi e _ (fun _ _ => rfl) (fun _ _ => rfl) ⟨full, fun c hc => by rw [fits c hc]; exact ⟨rfl, fun _ => rfl⟩, fun u => (u fun j mj => ?_).elim⟩))
    rw [look_spoken]
    split_ifs with x
    exacts [rfl, c j (rest_eq ▸ mem_erase.2 ⟨fun y => x (by rw [y]), mj⟩)]
  obtain ⟨z, mz, ez⟩ : ∃ z ∈ rest S i, t.spoke.lookup (v, z) = none := by
    by_contra u; exact c fun j mj => Option.isSome_iff_ne_none.2 fun x => u ⟨j, rest_eq ▸ mj, x⟩
  let N := (rest S i).filter fun j => t.spoke.lookup (v, j) = none
  let e' (j : Party G) : Spot G := .inl (.inl (.pad v (pairOf i j)))
  have inj : Injective e' := fun a b u => pair_inj i (Cell.pad.inj (Sum.inl.inj (Sum.inl.inj u))).2
  let y := m + openPad i S π
  let base := y + ∑ j ∈ (rest S i).filter fun j => ¬ t.spoke.lookup (v, j) = none, sgn i j ((padCell U v (pairOf i j)).getD 0)
  let p (c : ℕ) : Prop := own ∧ Owns S n i c
  let Φ (x : Lane × Lane) := lazy (RealKem.belowLaw G) (halfPadded t i κ v S n own m >>= W') (put (put U' (.inl (.inl (.string v i))) x.1) (.inl (.inl (.spare v i i))) x.2) true
  have right : lazy (RealKem.belowLaw G) (halfPadded t i κ v S n own m >>= W') U' true =
      avg (unif (Party G → Lane)) fun r => avg (unif Lane) fun x => Φ (trade p (tr (base + ∑ j ∈ N, sgn i j (r j)), x)) := by
    rw [avg_padded (mem_filter.2 ⟨mz, ez⟩) base fun t => avg (unif Lane) fun x => Φ (trade p (t, x)), avg_swapped,
      ← fill_true (ν := RealKem.belowLaw G) _ (z := .inl (.inl (.string v i))) (h.unspoken v i e).1]
    refine congrArg _ (funext fun u => ?_)
    exact Eq.symm (fill_true (ν := RealKem.belowLaw G) _ (z := .inl (.inl (.spare v i i))) ((put_spare U' (.inl (.inl (.string v i))) u nofun).trans (h.unspoken v i e).2))
  rw [right, ← avg_plus, ← fill_all (ν := RealKem.belowLaw G) (X := Party G → Lane) (Y := Lane) (e := e') (m := fun j r => r j) (l := N.toList) inj (fun j r => r j)
    (fun j r y => update r j y) (fun _ y => y) (fun _ _ => rfl) (fun _ => PMF.map_id _) (fun _ _ _ => update_self ..) (fun _ _ _ => by simp)
    (fun _ _ _ _ u => update_of_ne u ..) _ (nodup_toList _) fun j u => h₃ i j e (mem_filter.1 (mem_toList.1 u)).2]
  refine avg_le_avg fun r _ => ?_
  rw [← avg_plus, ← avg_const (unif Lane) (lazy _ _ _ true)]
  refine avg_le_avg fun x _ => ?_
  generalize hU : puts (V := Below G) e' (fun j (r : Party G → Lane) => r j) U r N.toList = Ur
  have new (j) (u : j ∈ N) : padCell Ur v (pairOf i j) = some (r j) := by
    rw [← hU]; exact puts_at (V := Below G) (e := e') inj (mem_toList.2 u)
  have gU : Grew (fun c => ∃ j, t.spoke.lookup (v, j) = none ∧ c = .inl (.inl (.pad v (pairOf i j)))) U Ur := fun c u =>
    by rw [← hU]; exact puts_off (V := Below G) (e := e') fun j mj x => u ⟨j, (mem_filter.1 (mem_toList.1 mj)).2, x.symm⟩
  have old (j) (u : ¬ t.spoke.lookup (v, j) = none) : padCell Ur v (pairOf i j) = padCell U v (pairOf i j) :=
    gU _ fun ⟨j', a, x⟩ => u (by rwa [show j = j' from inj x])
  have pl : Agree Plain U Ur := fun c u => (gU c (by rintro ⟨j, -, rfl⟩; exact u)).symm
  have full (j) (u : j ∈ rest S i) : (padCell Ur v (pairOf i j)).isSome := by
    by_cases x : t.spoke.lookup (v, j) = none
    · rw [new j (mem_filter.2 ⟨u, x⟩)]; rfl
    · obtain ⟨⟨y, w⟩, e⟩ := Option.ne_none_iff_exists'.1 x
      rw [old j x, pair_swap']; exact (h₄ j y w e).full i (mem_erase.2 ⟨(ne_of_mem_erase u).symm, mi⟩)
  have sum : y + padIn Ur v S i = base + ∑ j ∈ N, sgn i j (r j) := by
    rw [padIn, ← sum_filter_add_sum_filter_not (rest S i) fun j => t.spoke.lookup (v, j) = none, add_comm (∑ j ∈ _, _), ← add_assoc]
    exact congrArg₂ _ (congrArg _ (sum_congr rfl fun j u => by rw [old j (mem_filter.1 u).2])) (sum_congr rfl fun j u => by rw [new j u, Option.getD_some])
  rw [← sum]
  generalize hx : trade p (tr (y + padIn Ur v S i), x) = q
  generalize hV : put (put U' (.inl (.inl (.string v i))) q.1) (.inl (.inl (.spare v i i))) q.2 = Uq
  have gV : Grew (fun c => c = .inl (.inl (.string v i)) ∨ c = .inl (.inl (.spare v i i))) U' Uq := fun c u => by
    rw [← hV, put_ne _ _ fun x => u (.inr x), put_ne _ _ fun x => u (.inl x)]
  have pl' : Agree Plain U' Uq := fun c u => (gV c (by rintro (rfl | rfl) <;> exact u)).symm
  have kq := known_loose (S := S) (filled_right pl' (filled_right a f))
  have fits (c : ℕ) (hc : c < 2 ^ 21) : (nth q.1 c).1 = ((y + padIn Ur v S i) c).1 ∧ (¬ p c → (nth q.1 c).2 = ((y + padIn Ur v S i) c).2) := by
    rw [nth_at q.1 ⟨c, hc⟩, ← hx]; exact ⟨rfl, fun o => if_neg o⟩
  rw [padded_left (known_tight h.beside (filled_right pl f) full), ks, e, if_neg nofun]
  simp only [Φ]
  rw [hV, halfPadded, if_neg fun u => c u.2]
  rw [Mid.padded, then_assoc, kq, e]
  simp only [if_true, if_neg c, then_assoc, bind_map_left]
  rw [known_look (c := .string v i) (y := q.1) (by
    rw [← hV]; exact (put_string _ (.inl (.inl (.spare v i i))) q.2 nofun).trans (put_self U' (.inl (.inl (.string v i))) q.1)), pure_bind]
  refine le_of_eq_of_le (congrArg (fun b => lazy _ (W (b, _)) Ur true) (leaves_congr h₁ h₂ fun c hc => ?_))
    (w _ _ _ _ _ (h'.speak (y := y) (w := nth q.1) (.head _) mi e _ gU gV ⟨full, fits, fun _ => ⟨q.2, by rw [← hV]; exact put_self (V := Below G) _ (.inl (.inl (.spare v i i))) q.2, fun c o o' => ?_⟩⟩))
  · rw [← add_assoc]; exact ⟨(fits c hc).1.symm, fun o => ((fits c hc).2 o).symm⟩
  · rw [nth_at q.2 ⟨c, o'.1.trans_le h₂⟩, ← hx]; exact if_pos ⟨o, o'⟩
theorem step_padded {m} (mi : i ∈ S \ G.corrupt) (h₁ : n.1 ≤ 2 ^ 21) (h₂ : n.2 ≤ 2 ^ 21) {W W' : Vals × Mid G → Low G Bool} (h : Rel s T t T') (w : After W W' d) :
    lazy (RealKem.belowLaw G) (mid true true true false (.wish i (.old κ (.padded v S n own m))) s >>= W) T true ≤
      lazy (RealKem.belowLaw G) (half (.wish i (.old κ (.padded v S n own m))) t >>= W') T' true + d := by
  rw [mid_padded, half]
  by_cases g : t.Serves v (.inr (S, n, own)) ∧ κ.new = ∅
  · rw [if_pos g, if_pos (by rwa [h.serves])]; exact core_padded mi h₁ h₂ (h.lay i κ v S) w g.1
  · rw [if_neg g, if_neg (by rwa [h.serves])]; exact w _ _ _ _ _ h
theorem step_rest {x : Svc G} (hx : ¬ OnPads x) {W W' : x.Ans × Mid G → Low G Bool} (h : Rel s T t T') (w : After W W' d) :
    lazy (RealKem.belowLaw G) (mid true true true false x s >>= W) T true ≤ lazy (RealKem.belowLaw G) (half x t >>= W') T' true + d := by
  have e : mid true true true false x s = (fun r => (r.1, reset s r.2)) <$> mid true true true true x t := (congrArg _ h.state).trans (frame hx false true s t)
  have e' : half x t = (fun r => (r.1, reset t r.2)) <$> mid true true true true x t := (half_eq hx t).trans (frame hx true true t t)
  rw [e, e', bind_map_left, bind_map_left]
  exact alike (only_mid hx ..) h.plain fun r U U' a g g' => w _ _ _ _ _ (h.grow a g g' r.2)
theorem stepA : StepA := fun G B nb => by
  rw [RealKem.shut, RealKem.staged, between, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (lazy_drawn (unif (Keys G)) _ _).trans_le (le_of_le_of_eq (avg_le_avg fun K _ => ?_) (lazy_drawn (unif (Keys G)) _ _).symm)
  refine le_of_le_of_eq (counted' (h := mid true true true false) (h' := half) (Rel := Rel) (bad := bad) (o := fun _ => false) (ε := 0) (l := fun b s => b && decide (true → s.Apart))
    (l' := fun b s => b && decide (true → s.Apart)) (fun x s T t T' W W' d nb h w => ?_) (fun b s T t T' h => by rw [h.state]; rfl) (B ()) 0 { keys := K, learnt := RealKem.known G } _ { keys := K, learnt := RealKem.known G } _ nb (Common.calls_none _)
    ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, nofun, nofun, nofun, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, nofun, fun _ _ _ => ⟨rfl, rfl⟩, nofun⟩)
    (by rw [mul_zero, add_zero]; rfl)
  rw [mul_zero, add_zero]
  by_cases hx : OnPads x
  swap; · exact step_rest hx h w
  rcases x with z | x | x | z | p | i | ⟨c, x⟩ | ⟨i, ⟨κ, x⟩ | c | ⟨u, t, j⟩ | ⟨j, h', rid, out, R⟩ | ⟨u, th⟩ | ⟨parts, ρ, ρ'⟩ | ⟨y, ρ⟩⟩
  iterate 7 exact hx.elim
  · cases x with
    | deposit => exact step_deposit h w
    | padded v S n own m =>
      simp only [bad, decide_eq_false_iff_not, not_or, not_not, not_lt] at nb
      exact step_padded (mem_sdiff.2 ⟨nb.2.1, nb.1⟩) nb.2.2.1 nb.2.2.2 h w
    | verdict => exact step_verdict h w
    | _ => exact hx.elim
  all_goals exact hx.elim
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Veil.Wider
