import RangeKeys.Proof.ListsSync
/-! # One step of a party, played on the game below -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w : ℕ} {L : Listing Y} {κ : Fin G.U}
  {l : Party G} {a : Rho × Mat} {α : Type}

abbrev Under (G : Setting) := Full.State (bare G)
abbrev Lowest (G : Setting) (X : Full.Dealing G) := (y : Full.Move (bare G) (bareDealing X) ⊕ Full.Point G X) →
  Under G → Two Full.Move.Reply Full.Point.Ans y × Under G
theorem only_mono {Q : Type} {R : Q → Type} {ok ok' : Q → Prop} {p : Prog Q R α} (h : Only ok p) (i : ∀ x, ok x → ok' x) : Only ok' p := by
  induction p with
  | ret => trivial
  | draw _ k ih => exact fun x => ih x (h x)
  | ask x k ih => exact ⟨i x h.1, fun r => ih r (h.2 r)⟩
/-- What the steps use of the game below and of the forger's own cells. -/
structure Hosts (E : Fin G.f ↪ Party G) (L : Listing Y) (a : Rho × Mat) (low : Lowest G X) (t : Book L.on) (b : Book (bare G))
    (o : Values L.on (dealing X L)) : Prop where
  fit : Match E L t b
  ask : ∀ κ l x c, l ∉ G.C → low (.inl (.base (.ask κ l x))) c = ((stepAt b a c.1 κ l x).1, (stepAt b a c.1 κ l x).2, c.2)
  mine : ∀ z c, walk low (mine L z) c = (o z, c)
  H : (bookOf o).H = t.H
  cm : (bookOf o).cm = t.cm
  co : ∀ e, L.Filled e.2.1 → (bookOf o).co e = t.co e
variable {low : Lowest G X} {t : Book L.on} {b : Book (bare G)} {o : Values L.on (dealing X L)}
  {s : RangeKeys.State L.on} {c : Under G} {n : Notes G}
theorem Hosts.own (h : Hosts E L a low t b o) (p : O L.on α) (c) : walk low (ownCode L p) c = (eval (pointsOf o) p, c) := by
  rw [ownCode, walk_via low (h.mine · c), eval_route]
theorem Hosts.tell (h : Hosts E L a low t b o) (hl : ¬ L.Filled l) (x c) : walk low (tell L κ l x) c =
    ((stepAt b a c.1 κ (L.perm l) x).1, (stepAt b a c.1 κ (L.perm l) x).2, c.2) := h.ask κ _ x c hl
theorem Hosts.seal (h : Hosts E L a low t b o) {e : Label G} (x : L.Filled e.2.1) (c) :
    walk low (ownCode L (sealed a.2 e)) c = (t.seal a.2 e, c) := by
  refine (h.own _ c).trans (congrArg (·, c) ((eval_real o a.2 (.sealed e)).trans ?_))
  simp only [Book.val, Book.seal, h.cm, h.co e x]
def filledPart (t : Book L.on) (κ : Fin G.U) (l : Party G) (π : Plan L.on) (u : Option ℕ) (i : Fin G.D) : Dealt :=
  if (π.place u i).1 ∉ L.bad ∧ L.Filled (π.place u i).1 then (t.co (κ, π.place u i)).share l else 0
theorem Hosts.filled (h : Hosts E L a low t b o) (π u c) : walk low (filledShares L κ l π u) c = (filledPart t κ l π u, c) :=
  walk_each low fun i => by
    unfold filledPart; split
    · rename_i x; rw [walk_map, h.own, ← h.co _ x.2]; rfl
    · rfl
variable (E a t) in
/-- The answers of `meet`. -/
def met (n : Notes G) (y : Got G) : (x : Need L.on) → x.Ans
  | .sealed e => if L.Filled e.2.1 then t.seal a.2 e else (n e.1 e.2.1).elim 0 (·.1 e.2.2)
  | .points e => if L.Filled e.2.1 then (t.co e).share else through (L.ends E) 0 (n.at E e)
  | .spare e l => if L.Filled e.2.1 then t.val a.2 (.spare e l) else let c := (y.spares (L.perm e.2.1) e.2.2).2
      (through (L.ends E) (c.2, modq c.1.1) (n.at E e) l, c)
  | .openings κ π w l => fun i => let e := π.place (w.map (·.1)) i
      if L.Filled e.1 then (filledPart t κ l π (w.map (·.1)) i).1
      else shift L E (L.perm l) (y.ops i) (fun k => (n.at E (κ, e) k).1) l
  | .response κ π v l c => ∑ i, (filledPart t κ l π (some v) i).2 + scale c (∑ i, (filledPart t κ l π none i).2) +
      shift L E (L.perm l) y.z (fun k => noted L E κ n π (some v) k + scale c (noted L E κ n π none k)) l
  | x => t.val a.2 x
theorem Hosts.meet (h : Hosts E L a low t b o) (n y x c) : walk low (meet L E a n y x) c = (met E a t n y x, c) := by
  cases x with
  | hash x => exact (h.own _ c).trans (congrArg (·, c) (congrFun h.H x))
  | commit e op => exact (h.own _ c).trans (congrArg (·, c) (congrFun₂ h.cm e op))
  | test e op => exact (h.own _ c).trans (congrArg (fun x => (some x, c)) (congrFun₂ h.cm e op))
  | sealed e => simp only [Lists.meet, met]; split; exacts [h.seal ‹_› c, rfl]
  | points e => simp only [Lists.meet, met]; split
                · rw [h.own, eval_real, Book.val, h.co e ‹_›]
                · rfl
  | spare e l => simp only [Lists.meet, met]; split
                 · rw [h.own, eval_real, Book.val, Book.val, h.co e ‹_›]
                 · rfl
  | openings κ π u l => simp only [Lists.meet, met, walk_map, h.filled]
  | response κ π v l x => simp only [Lists.meet, met, walk_bind, h.filled, walk_pure]
/-- The reply to a dealing below. -/
def dealOf (b : Book (bare G)) (A : Mat) (κ : Fin G.U) (i : Party G) : (Lot G → Dig × Cover G) × (Lot G → Party G → Dealt) :=
  (fun x => b.seal A (κ, i, x), fun x j => if j ∈ G.C then (b.co (κ, i, x)).share j else 0)
def Noted (b : Book (bare G)) (A : Mat) (L : Listing Y) (κ : Fin G.U) (s : RangeKeys.State L.on) (n : Notes G) : Prop :=
  ∀ i, ¬ L.Filled i → n κ i = if s.dealt κ i then some (dealOf b A κ (L.perm i)) else none
variable (hY : Y.Fit E w) (hL : L.Sound) (h : Hosts E L a low t b o)
include hY
theorem share_through (c : Coins (bare G)) (l : Party G) :
    through E (c.op, modq c.x.1) (fun k => c.share (E k)) l = c.share l :=
  poly_through hY.base.size.2 E ((c.op, modq c.x.1), c.coef) l
theorem Noted.at (k : Noted b a.2 L κ s n) {i x} (hi : ¬ L.Filled i) (d : s.dealt κ i) :
    n.at E (κ, i, x) = fun j => (b.co (κ, L.perm i, x)).share (E j) := by
  funext j; simp only [Notes.at, k i hi, d, if_true, Option.elim, dealOf, mem_E hY]
omit hY in
theorem used_dealt (i : Inv a s) {π : Plan L.on} (e : (s.proc κ l).plan = some π) (u j) (x : (π.place u j).1 ∉ L.bad) :
    s.dealt κ (π.place u j).1 := by
  obtain ⟨-, ok, -, hd⟩ := i.plan_ok e
  have cnt : (π.place u j).1 ∈ π.deal.counted := by
    cases u with
    | none => obtain ⟨k, hk⟩ := ok.2 j; exact (show π.P k = (π.place none j).1 from hk) ▸ ok.1 k
    | some v => exact ok.1 _
  exact (i.proc κ l).got _ x (by rw [((i.proc κ l).deal _ hd.1).2.2 _ cnt]; simp)
include h in
theorem part_moved (π : Plan L.on) (u) (l' : Party G) (j : Fin G.D) : b.part κ (movedPlan L π) u l' j =
    if L.Filled (π.place u j).1 then 0 else through E ((t.co (κ, π.place u j)).op, modq (t.co (κ, π.place u j)).x.1)
      (fun k => (b.co (κ, L.perm (π.place u j).1, (π.place u j).2)).share (E k)) l' := by
  refine (congrArg (fun z : Party G × Lot G => if z.1 ∈ G.C then 0 else (b.co (κ, z)).share l') (moved_place π u j)).trans ?_
  by_cases f : L.Filled (π.place u j).1
  · rw [if_pos f]; exact if_pos f
  · rw [if_neg f, h.fit.op (κ, π.place u j) f, h.fit.x (κ, π.place u j) f]
    refine (if_neg f).trans ?_
    exact (share_through hY (b.co (κ, L.perm (π.place u j).1, (π.place u j).2)) l').symm
include hL h
theorem met_openings (k : Noted b a.2 L κ s n) (i : Inv a s) {π u y} (e : (s.proc κ l).plan = some π)
    (hy : ¬ L.Filled l → y.ops = b.val a.2 (.openings κ (movedPlan L π) (u.map fun z => (z.1, movedReq z.2)) (L.perm l))) :
    met E a t n y (.openings κ π u l) = t.val a.2 (.openings κ π u l) := by
  funext j
  simp only [met, Book.val, Book.part, filledPart]
  split
  · rename_i x; by_cases z : (π.place (u.map (·.1)) j).1 ∈ L.bad <;> simp [x, z]
  · rename_i x
    have nb : (π.place (u.map (·.1)) j).1 ∉ L.bad := fun z => x (turn_bad hY hL _ z)
    rw [if_neg nb, k.at hY x (used_dealt i e _ j nb), h.fit.share _ x, through_fst]
    by_cases f : L.Filled l
    · exact shift_filled hY f ..
    · rw [hy f]
      have z : (b.val a.2 (.openings κ (movedPlan L π) (u.map fun z => (z.1, movedReq z.2)) (L.perm l))) j =
          (b.part κ (movedPlan L π) (u.map (·.1)) (L.perm l) j).1 := by cases u <;> rfl
      rw [z, part_moved hY h π _ _ j, if_neg x, through_fst]
      exact shift_eq hY f ..
theorem met_response (k : Noted b a.2 L κ s n) (i : Inv a s) {π v x y} (e : (s.proc κ l).plan = some π)
    (hy : ¬ L.Filled l → y.z = b.val a.2 (.response κ (movedPlan L π) v (L.perm l) x)) :
    met E a t n y (.response κ π v l x) = t.val a.2 (.response κ π v l x) := by
  let top (u) : Vec 5 Fq := ∑ j : Fin G.D, if L.Filled (π.place u j).1 then 0 else modq (t.co (κ, π.place u j)).x.1
  have pts (u j) (f : ¬ L.Filled (π.place u j).1) := k.at hY (x := (π.place u j).2) f
    (used_dealt i e u j fun z => f (turn_bad hY hL _ z))
  have below (u) (l' : Party G) : ∑ j : Fin G.D, (b.part κ (movedPlan L π) u l' j).2 = through E (top u) (noted L E κ n π u) l' := by
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (through_sum E univ _ _ l').symm
    rw [part_moved hY h]
    by_cases f : L.Filled (π.place u j).1
    · simp only [if_pos f]; exact (through_zero (M := Vec 5 Fq) E l').symm
    · simp only [if_neg f, pts u j f]; exact through_snd ..
  have above (u) : ∑ j : Fin G.D, (t.part κ π u l j).2 = ∑ j, (filledPart t κ l π u j).2 + through (L.ends E) (top u) (noted L E κ n π u) l := by
    refine Eq.trans ?_ (congrArg _ (through_sum (L.ends E) univ _ _ l).symm)
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [Book.part, filledPart]
    by_cases f : L.Filled (π.place u j).1
    · simp only [if_pos f, through_zero, add_zero]; by_cases z : (π.place u j).1 ∈ L.bad <;> simp [f, z]
    · have nb : (π.place u j).1 ∉ L.bad := fun z => f (turn_bad hY hL _ z)
      simp only [pts u j f, if_neg nb, f, and_false, if_false, Prod.snd_zero, zero_add]
      rw [h.fit.share _ f, through_snd]; rfl
  have sh : shift L E (L.perm l) y.z (fun k => noted L E κ n π (some v) k + scale x (noted L E κ n π none k)) l =
      through (L.ends E) (top (some v) + scale x (top none)) (fun k => noted L E κ n π (some v) k + scale x (noted L E κ n π none k)) l := by
    by_cases f : L.Filled l
    · exact shift_filled hY f ..
    · have z : y.z = _ := (hy f).trans (congrArg₂ (· + scale x ·) (below (some v) _) (below none _))
      rw [z, ← through_response]; exact shift_eq hY f ..
  refine Eq.trans ?_ (congrArg₂ (· + scale x ·) (above (some v)) (above none)).symm
  simp only [met, sh, through_response, scale_add]; abel
omit hL h hY in
theorem met_quiet {p : Step L.on α} (hp : Only (fun x => (∃ z, x = .hash z) ∨ ∃ e op, x = .test e op) p) (y) :
    eval (met E a t n y) p = eval (t.val a.2) p :=
  eval_only (only_mono hp (by rintro _ (⟨z, rfl⟩ | ⟨e, op, rfl⟩) <;> rfl))
end RangeKeys.Lists
