import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.VeilRel
/-! # From pads to strings: the deposit, and verdicts -/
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
variable {G : Setup} {s t : Mid G} {T T' : Tb G} {i : Party G} {v : Dig} {S : Finset (Party G)} {d : ℝ≥0∞} {α : Type} {κ : Ring G}

/-- What the step lemmas ask of the rest of the run. -/
def After (W W' : α × Mid G → Low G Bool) (d : ℝ≥0∞) : Prop :=
  ∀ r s T t T', Rel s T t T' → lazy (RealKem.belowLaw G) (W (r, s)) T true ≤ lazy (RealKem.belowLaw G) (W' (r, t)) T' true + d
theorem put_pad (T : Tb G) (z y) {v p} (h : z ≠ .inl (.inl (.pad v p))) : padCell (put T z y) v p = padCell T v p := put_ne _ _ h.symm
theorem put_lane (T : Tb G) (z y) {v p} (h : z ≠ .inl (.inl (.lane v p))) : laneCell (put T z y) v p = laneCell T v p := put_ne _ _ h.symm
theorem put_string (T : Tb G) (z y) {v p} (h : z ≠ .inl (.inl (.string v p))) : stringCell (put T z y) v p = stringCell T v p := put_ne _ _ h.symm
theorem put_spare (T : Tb G) (z y) {v p} (h : z ≠ .inl (.inl (.spare v p p))) : spareCell (put T z y) v p = spareCell T v p := put_ne _ _ h.symm
/-- A pad of the deposit is read on both sides. -/
theorem Rel.read (h : Rel s T t T') {rid} (m : (v, .inl rid) ∈ t.uses) (p) (y : Lane) : Rel s (put T (.inl (.inl (.pad v p))) y) t
    (if t.named.lookup rid = some v then put T' (.inl (.inl (.lane rid p))) y else put T' (.inl (.inl (.pad v p))) y) := by
  have ne {x} (u : (v, x) ∈ t.uses) : x = .inl rid := h.one _ u _ m rfl
  refine ⟨h.state, h.uses, h.named, h.keys, fun z u => ?_, h.one, h.owner, fun v' rid' m' => ⟨(h.dep v' rid' m').1, fun q => ?_⟩, fun v' m' q => ?_,
    fun rid' m' q => ?_, h.spoken, fun v' j m' => ?_, fun v' S n own m' => ?_⟩
  · rw [put_ne _ _ (by rintro rfl; exact u), h.plain z u]
    split_ifs <;> exact (put_ne _ _ (by rintro rfl; exact u)).symm
  · by_cases e : (v', q) = (v, p)
    · cases e; cases ne m'
      refine (put_self ..).trans ?_
      split_ifs
      exacts [Eq.symm (put_self T' (.inl (.inl (.lane _ p))) y), Eq.symm (put_self T' (.inl (.inl (.pad v p))) y)]
    rw [put_pad _ _ _ (by rintro ⟨⟩; exact e rfl), (h.dep v' rid' m').2 q]
    split_ifs with a b b
    · refine (put_lane _ _ _ ?_).symm
      rintro ⟨⟩; exact e (by rw [Option.some.inj (a.symm.trans b)])
    · exact Eq.symm (put_lane T' (.inl (.inl (.pad v p))) y nofun)
    · exact Eq.symm (put_pad T' (.inl (.inl (.lane rid p))) y nofun)
    · exact (put_pad _ _ _ (by rintro ⟨⟩; exact e rfl)).symm
  · have e : (Sum.inl (.inl (Cell.pad v p)) : Spot G) ≠ .inl (.inl (.pad v' q)) := by rintro ⟨⟩; exact m' _ m
    rw [put_pad _ _ _ e]
    refine ⟨(h.free v' m' q).1, .trans ?_ (h.free v' m' q).2⟩
    split_ifs
    exacts [put_pad _ _ _ nofun, put_pad _ _ _ e]
  · refine .trans ?_ (h.lanes rid' m' q)
    split_ifs with a
    · exact put_lane _ _ _ (by rintro ⟨⟩; rw [m'] at a; cases a)
    · exact put_lane _ _ _ nofun
  · refine ⟨.trans ?_ (h.unspoken v' j m').1, .trans ?_ (h.unspoken v' j m').2⟩ <;> split_ifs
    exacts [put_string _ _ _ nofun, put_string _ _ _ nofun, put_spare _ _ _ nofun, put_spare _ _ _ nofun]
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h.round v' S n own m'
    have e (q) : padCell (put T (.inl (.inl (.pad v p))) y) v' q = padCell T v' q := put_pad _ _ _ (by rintro ⟨⟩; cases ne m')
    refine ⟨h₁, h₂, fun a b u u' => (e _).trans (h₃ a b u u'), fun j y w u => (h₄ j y w u).grow (fun _ _ => e _) fun c => ⟨c, ?_⟩⟩
    split_ifs <;> exact put_spare _ _ _ nofun
theorem lanes_sim {rid} (m : (v, .inl rid) ∈ t.uses) (f : Party G → Lane → Vals) : ∀ (l : List (Party G)) {T T' : Tb G}
    {W W' : List Vals → Low G Bool}, Rel s T t T' → (∀ a T T', Rel s T t T' → lazy (RealKem.belowLaw G) (W a) T true ≤ lazy (RealKem.belowLaw G) (W' a) T' true + d) →
    lazy (RealKem.belowLaw G) ((l.mapM fun j => f j <$> s.lane true false (some rid) i κ v j) >>= W) T true ≤
      lazy (RealKem.belowLaw G) ((l.mapM fun j => f j <$> t.lane true true (some rid) i κ v j) >>= W') T' true + d
  | [], _, _, _, _, h, w => w _ _ _ h
  | j :: l, T, T', W, W', h, w => by
    have next (y : Lane) {T T'} (h : Rel s T t T') := lanes_sim m f l (W := fun a => W (f j y :: a)) (W' := fun a => W' (f j y :: a)) h fun a => w _
    have cons (g : Party G → Low G Lane) (W : List Vals → Low G Bool) : ((j :: l).mapM fun j => f j <$> g j) >>= W =
        g j >>= fun y => (l.mapM fun j => f j <$> g j) >>= fun a => W (f j y :: a) := by
      rw [List.mapM_cons]; simp only [then_assoc, bind_map_left, pure_bind]
    rw [cons, cons]
    by_cases c : j ∈ G.corrupt
    · rw [lane_corrupt c, lane_corrupt c, h.beside]
      exact alike (P := Plain) (only_beside j) h.plain fun y U U' a g g' => next y (h.tables a g g')
    · rw [lane_honest c, lane_honest c, h.beside]
      simp only [Bool.false_eq_true, false_and, if_false, true_and, then_assoc]
      have e := (h.dep v rid m).2 (pairOf i j)
      have more (y : Lane) {T T'} (h : Rel s T t T') : lazy (RealKem.belowLaw G) ((y + ·) <$> beside t i κ v j >>= fun y =>
          (l.mapM fun j => f j <$> s.lane true false (some rid) i κ v j) >>= fun a => W (f j y :: a)) T true ≤ lazy (RealKem.belowLaw G) ((y + ·) <$> beside t i κ v j >>= fun y =>
          (l.mapM fun j => f j <$> t.lane true true (some rid) i κ v j) >>= fun a => W' (f j y :: a)) T' true + d :=
        alike (P := Plain) ((only_beside j).map _) h.plain fun y U U' a g g' => next y (h.tables a g g')
      by_cases a : t.named.lookup rid = some v
      · rw [if_pos a] at e ⊢
        exact both_ask (ν := RealKem.belowLaw G) (ν' := RealKem.belowLaw G) (z := .inl (.inl (.pad v (pairOf i j)))) (z' := .inl (.inl (.lane rid (pairOf i j)))) (fun y => y) (PMF.map_id _)
          (Option.map_id'.trans e) fun y => more y (by have := h.read m (pairOf i j) y; rwa [if_pos a] at this)
      · rw [if_neg a] at e ⊢
        exact both_ask (ν := RealKem.belowLaw G) (ν' := RealKem.belowLaw G) (z := .inl (.inl (.pad v (pairOf i j)))) (z' := .inl (.inl (.pad v (pairOf i j)))) (fun y => y) (PMF.map_id _)
          (Option.map_id'.trans e) fun y => more y (by have := h.read m (pairOf i j) y; rwa [if_neg a] at this)
def noted (rid v : Dig) (s : Mid G) : Mid G :=
  { s with uses := (v, .inl rid) :: s.uses, named := if (s.named.lookup rid).isSome then s.named else (rid, v) :: s.named }
theorem Rel.noted (h : Rel s T t T') {rid} (u : t.Serves v (.inl rid)) : Rel (noted rid v s) T (noted rid v t) T' := by
  have look (r) : (Wider.noted rid v t).named.lookup r = if r = rid ∧ t.named.lookup rid = none then some v else t.named.lookup r := by
    simp only [Wider.noted]
    rcases e : t.named.lookup rid with _ | x
    · by_cases c : r = rid
      · simp [c]
      · simp [c, List.lookup_cons, beq_false_of_ne c]
    · simp
  refine ⟨by rw [h.state]; rfl, by simp only [Wider.noted, h.uses], by simp only [Wider.noted, h.named], h.keys, h.plain, fun a ma b mb e => ?_,
    fun r x e => ?_, fun x r m => ?_, fun x m => h.free x fun y u => m y (.tail _ u), fun r e => ?_,
    fun x j e => let ⟨S, n, own, m, u⟩ := h.spoken x j e; ⟨S, n, own, .tail _ m, u⟩, h.unspoken, fun x S n own m => ?_⟩
  · rcases List.mem_cons.1 ma with rfl | ma <;> rcases List.mem_cons.1 mb with rfl | mb
    exacts [rfl, (u b mb e.symm).symm, u a ma e, h.one a ma b mb e]
  · rw [look] at e
    split_ifs at e with c
    · cases e; rw [c.1]; exact .head _
    · exact .tail _ (h.owner r x e)
  · rw [look]
    by_cases old : (x, Sum.inl r) ∈ t.uses
    · rw [if_neg fun c => by have := (h.dep x r old).1; rw [c.1, c.2] at this; cases this]; exact h.dep x r old
    obtain ⟨rfl, rfl⟩ : x = v ∧ r = rid := by
      have := (List.mem_cons.1 m).resolve_right old; cases this; exact ⟨rfl, rfl⟩
    have fr := h.free x fun y my => old (by rwa [← show y = _ from u _ my rfl])
    by_cases c : t.named.lookup r = none
    · rw [if_pos ⟨rfl, c⟩]; exact ⟨rfl, fun p => by rw [if_pos rfl, (fr p).1, h.lanes r c p]⟩
    · rw [if_neg fun e => c e.2]
      refine ⟨Option.isSome_iff_ne_none.2 c, fun p => ?_⟩
      rw [if_neg fun e => old (h.owner r x e), (fr p).1, (fr p).2]
  · rw [look] at e
    split_ifs at e
    exact h.lanes r e
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h.round x S n own ((List.mem_cons.1 m).resolve_left nofun)
    exact ⟨h₁, h₂, h₃, fun j y w e => (h₄ j y w e).grow (fun _ _ => rfl) fun c => ⟨c, rfl⟩⟩
theorem step_deposit {rid} {W W' : Vals × Mid G → Low G Bool} (h : Rel s T t T') (w : After W W' d) :
    lazy (RealKem.belowLaw G) (mid true true true false (.wish i (.old κ (.deposit rid v S))) s >>= W) T true ≤
      lazy (RealKem.belowLaw G) (half (.wish i (.old κ (.deposit rid v S))) t >>= W') T' true + d := by
  show lazy _ (s.want true true true false i κ (.deposit rid v S) >>= W) T true ≤ lazy _ (t.want true true true true i κ (.deposit rid v S) >>= W') T' true + d
  simp only [Mid.want, true_and, ne_eq, ← not_and_or]
  by_cases u : t.Serves v (.inl rid) ∧ κ.new = ∅
  · rw [if_neg (not_not.2 (by rwa [h.serves])), if_neg (not_not.2 u)]
    simp only [padOf, bind_map_left]
    exact lanes_sim (s := noted rid v (s.lay i κ v S)) (t := noted rid v (t.lay i κ v S)) (.head _) (fun j y => if i < j then nth y else -nth y) _
      ((h.lay i κ v S).noted u.1) fun a T T' r => w _ _ _ _ _ r
  · rw [if_pos (by rwa [h.serves]), if_pos u]; exact w _ _ _ _ _ h
theorem core_verdict {n m y} {W W' : Bool × Mid G → Low G Bool} (h : Rel s T t T') (w : After W W' d)
    (g : t.Serves v (.inr (S, n, true)) ∧ (t.spoke.lookup (v, i)).isSome) :
    lazy (RealKem.belowLaw G) (tested false s i κ v S n m y >>= W) T true ≤ lazy (RealKem.belowLaw G) (halfVerdict t i κ v S n m y >>= W') T' true + d := by
  obtain ⟨S', n', own', m', mi⟩ := h.spoken v i g.2
  cases g.1 _ m' rfl
  obtain ⟨⟨y₀, w₀⟩, e⟩ := Option.isSome_iff_exists.1 g.2
  refine opened (t := t) i κ v h.plain fun p U U' a gr gr' f => ?_
  replace h := h.tables a gr gr'
  obtain ⟨h₁, h₂, -, h₄⟩ := h.round v S n true m'
  have left : lazy (RealKem.belowLaw G) (tested false s i κ v S n m y >>= W) U true = lazy (RealKem.belowLaw G)
      (W (decide (∀ k, Owns S n i k → (y k).2 + ((m + (openPad i S p + padIn U v S i) : Vals) k).2 = 0), s)) U true := by
    simp only [tested, Bool.false_eq_true, if_false, add_zero]
    exact (known_tight h.beside f (h₄ i y₀ w₀ e).full).map _ W
  rw [left]
  have k := known_loose (S := S) (filled_right a f)
  by_cases c : t.Closed v S
  · rw [halfVerdict, if_neg (not_not.2 c)]
    simp only [tested, if_true]
    rw [k.map _ W']
    refine le_of_eq_of_le (congrArg (fun b => lazy _ (W (b, s)) U true) (decide_eq_decide.2 (forall₂_congr fun q o => ?_))) (w _ _ _ _ _ h)
    have all (j) (u : j ∈ rest S i) : ∃ y w, t.spoke.lookup (v, j) = some (y, w) ∧ Said U U' t v S n true j y w := by
      obtain ⟨⟨y, w⟩, e⟩ := Option.isSome_iff_exists.1 (c j (mem_of_mem_erase u)); exact ⟨y, w, e, h₄ j y w e⟩
    have z := congrArg (fun x : Vals => (x q).2) (owed_eq mi all)
    simp only [Pi.add_apply, Prod.snd_add, Finset.sum_apply, Prod.snd_sum] at z ⊢
    rw [sum_eq_zero fun j u => ?_, add_zero] at z
    · rw [z, add_assoc (m q).2]
    obtain ⟨y, w, e, sd⟩ := all j u
    rw [e]
    refine sub_eq_zero.2 ((sd.fits q (o.1.trans_le h₂)).2 fun x => ne_of_mem_erase u ?_)
    exact (List.idxOf_inj ((mem_sort _).2 (mem_sdiff.1 (mem_of_mem_erase u)).1)).1 (x.2.2.symm.trans o.2)
  · obtain ⟨hd, e', hh⟩ := (h₄ i y₀ w₀ e).spare c
    rw [halfVerdict, if_pos c, then_assoc, k, then_assoc, known_look (c := .spare v i i) e', pure_bind]
    refine le_of_eq_of_le (congrArg (fun b => lazy _ (W (b, s)) U true) (decide_eq_decide.2 (forall₂_congr fun q o => ?_))) (w _ _ _ _ _ h)
    rw [hh q rfl o, e]
    simp only [Option.elim_some, Pi.add_apply, Pi.sub_apply, Prod.snd_add, Prod.snd_sub]
    exact Eq.congr_left (by abel)
theorem step_verdict {n m y} {W W' : Bool × Mid G → Low G Bool} (h : Rel s T t T') (w : After W W' d) :
    lazy (RealKem.belowLaw G) (mid true true true false (.wish i (.old κ (.verdict v S n m y))) s >>= W) T true ≤
      lazy (RealKem.belowLaw G) (half (.wish i (.old κ (.verdict v S n m y))) t >>= W') T' true + d := by
  rw [mid_verdict, half]
  by_cases g : (t.Serves v (.inr (S, n, true)) ∧ (t.spoke.lookup (v, i)).isSome) ∧ κ.new = ∅
  · rw [if_pos g, if_pos (by rwa [h.serves, h.keys]), if_neg fun c => nomatch c.1]
    exact core_verdict (h.lay i κ v S) w g.1
  · rw [if_neg g, if_neg (by rwa [h.serves, h.keys])]; exact w _ _ _ _ _ h
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Veil.Wider
