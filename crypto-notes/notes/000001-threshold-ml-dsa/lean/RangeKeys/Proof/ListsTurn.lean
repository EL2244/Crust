import RangeKeys.Proof.ListsGood
import RangeKeys.Proof.ListsEuf
/-! # Each request in a session keeps the two runs together -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} (E : Fin G.f ↪ Party G) {w : ℕ} {κ : Fin G.U} {α β : Type}
  (g : (z : Low G X) → Low.Ans G X z) (a : Rho × Mat) (L : Listing Y)

def gB : Values (bare G) (bareDealing X) := fun z => g (.inl z)
def gL : Values G X := fun z => (target E (some L) z).2 (g (target E (some L) z).1)
def gOn : Values L.on (dealing X L) := fun z => eval (gL E g L) (common L z)
def gMine : Values L.on (dealing X L)
  | .h x => g (.inl (.h x)) | .g e op => g (.inl (.g (label (G := G) L e) op)) | .draw e σ => g (.inl (.draw (label (G := G) L e) σ))
  | .seed e => g (.inr (.seed e)) | .coef e => g (.inr (.coef e)) | .mask κ i => g (.inr (.mask κ i))
def lowOf : Lowest G X
  | .inl m, c => eval (gB g) (Full.host a (fun _ => ()) m c)
  | .inr z, c => (g (.inr z), c)
theorem on_seed (e : Label G) : gOn E g L (.seed e) = if L.Filled e.2.1 then g (.inr (.seed e)) else
    ((g (.inl (.seed (label (G := G) L e)))).1, carry E L (g (.inl (.seed (label (G := G) L e)))).2) := by
  show (fun y : (z' : Low G X) × (Low.Ans G X z' → Op × (Fin G.f → Op)) => y.2 (g y.1)) (target E (some L) (.seed e)) = _
  rw [target]; split <;> rfl
theorem on_coef (e : Label G) : gOn E g L (.coef e) = if L.Filled e.2.1 then g (.inr (.coef e)) else
    carry E L (g (.inl (.coef (label (G := G) L e)))) := by
  show (fun y : (z' : Low G X) × (Low.Ans G X z' → Fin G.f → Dealt) => y.2 (g y.1)) (target E (some L) (.coef e)) = _
  rw [target]; split <;> rfl
theorem on_mask (i : Party G) : gOn E g L (.mask κ i) = if L.Filled i then g (.inr (.mask κ i)) else
    ((g (.inl (.mask κ (L.perm i)))).1, carry E L (g (.inl (.mask κ (L.perm i)))).2) := by
  show (fun y : (z' : Low G X) × (Low.Ans G X z' → Full.Mask X × (Fin G.f → Full.Mask X)) => y.2 (g y.1))
    (target E (some L) (.mask κ i)) = _
  rw [target]; split <;> rfl
variable {E}
theorem hosts (hY : Y.Fit E w) : Hosts E L a (lowOf g a) (bookOf (gOn E g L)) (bookOf (gB g)) (gMine g L) := by
  have co (e : Label G) (f : ¬ L.Filled e.2.1) : (bookOf (gOn E g L)).co e = let c := (bookOf (gB g)).co (label (G := G) L e)
      ⟨c.x, c.op, carry E L c.coef⟩ := by
    have s1 : (gOn E g L (.seed e)).1 = (g (.inl (.seed (label (G := G) L e)))).1 := by rw [on_seed, if_neg f]
    simp only [bookOf]; rw [s1, on_coef, if_neg f]; rfl
  refine ⟨⟨rfl, fun _ _ => rfl, fun e f => by rw [co e f], fun e f => by rw [co e f], fun e f l => ?_⟩, fun κ l x c hl => ?_,
    fun z c => by cases z <;> rfl, rfl, rfl, fun e f => ?_⟩
  · rw [co e f]; exact poly_carry hY.base.size.2 L _ _ l
  · exact (eval_ask' (gB g) a _ κ l x c).trans (if_neg hl)
  · have s1 : (gOn E g L (.seed e)).1 = (g (.inr (.seed e))).1 := by rw [on_seed, if_pos f]
    simp only [bookOf]; rw [s1, on_coef, if_pos f]; rfl
structure Along (g : (z : Low G X) → Low.Ans G X z) (a : Rho × Mat) (L : Listing Y) (κ : Fin G.U) (s : Full.State L.on)
    (n : Notes G) (c : Under G) : Prop where
  sync : Sync (bookOf (gB g)).H a L κ s.1 c.1
  noted : Noted (bookOf (gB g)) a.2 L κ s.1 n
  scored : ∀ i, ¬ L.Filled i → ((κ, L.perm i) ∈ c.2 ↔ (κ, i) ∈ s.2)
section Hosts
variable {G : Setting} {X : Full.Dealing G} (v : Values G X) (sk : Party G → G.Γ.SK) (κ : Fin G.U) (s : Full.State G)
theorem eval_points (i) : eval v (Full.host a sk (.points κ i) s) = (if s.1.dealt κ i then some fun j => if j ∈ G.C then
    (fun b => Full.poly (v (.seed (κ, i, b))) j, Full.poly (v (.mask κ i)) j) else 0 else none, s) := by
  simp only [Full.host]; split
  · simp only [eval_bind, eval_each, eval_pure, Full.read, eval_call]
  · rfl
theorem eval_scores (i φ) : eval v (Full.host a sk (.scores κ i φ) s) = if s.1.dealt κ i ∧ (κ, i) ∉ s.2 then
    (some fun j => Full.poly (v (.mask κ i)) j + φ fun b => (Full.poly (v (.seed (κ, i, b))) j, ((bookOf v).co (κ, i, b)).share j),
      s.1, insert (κ, i) s.2) else (none, s) := by
  simp only [Full.host]; split
  · simp only [eval_bind, eval_each, eval_pure, Full.read, eval_call]; rfl
  · rfl
theorem eval_seeds {l d} (e : (s.1.proc κ l).deal = some d) : eval v (Full.host a sk (.seeds κ l) s) =
    (if l ∉ G.C ∧ s.1.HoldsDeal κ l d then some fun i b => if i ∉ G.C ∧ d.Spare i b then Full.poly (v (.seed (κ, i, b))) l else 0
      else none, s) := by
  simp only [Full.host, e]; split
  · simp only [eval_map, eval_each, eval_ite, eval_pure, Full.read, eval_call]
  · rfl
end Hosts
variable {g a L} {s : Full.State L.on} {n : Notes G} {c : Under G}
theorem poly_end (hY : Y.Fit E w) {M : Type} [AddCommGroup M] [Module Fq M] [Finite M] (v : M × (Fin G.f → M)) {j} (f : L.Filled j) :
    Full.poly (G := G) (v.1, carry E L v.2) j = Full.poly (G := G) v (L.perm j) := by
  obtain ⟨k, rfl⟩ := filled_end hY f
  rw [poly_carry hY.base.size.2, through_at hY.base.size.2]; simp
theorem poly_shift (hY : Y.Fit E w) {M : Type} [AddCommGroup M] [Module Fq M] [Finite M] (v : M × (Fin G.f → M)) {j} (f : j ∉ G.C) (l) :
    shift L E j (Full.poly (G := G) v j) (fun k => Full.poly (G := G) v (E k)) l = Full.poly (G := G) (v.1, carry E L v.2) l := by
  rw [poly_carry hY.base.size.2, ← poly_through hY.base.size.2 E v j, shift_eq hY f]
theorem walk_own (hY : Y.Fit E w) (m : Full.Move L.on (dealing X L)) :
    walk (lowOf g a) ((Full.host a (fun _ => ()) m s).via (mine L)) c = (eval (gMine g L) (Full.host a (fun _ => ()) m s), c) :=
  walk_via _ ((hosts g a L hY).mine · c) _
variable (E g a κ s n c) in
/-- The forger gives the true reply and keeps the true state, and the state below follows. -/
def Fine (t : Turn L.on (dealing X L)) : Prop :=
  (walk (lowOf g a) (playTurn L E a κ s n t) c).1.1 = eval (gOn E g L) (Full.host a (fun _ => ()) (t.move κ) s) ∧
    Along g a L κ (eval (gOn E g L) (Full.host a (fun _ => ()) (t.move κ) s)).2 (walk (lowOf g a) (playTurn L E a κ s n t) c).1.2
      (walk (lowOf g a) (playTurn L E a κ s n t) c).2
variable (hY : Y.Fit E w) (hL : L.Sound) (i : Inv a s.1) (y : Along g a L κ s n c)
include hY hL i y
theorem fine_ask (l x) : Fine E κ g a s n c (.ask l x) := by
  have h := hosts g a L hY
  unfold Fine
  simp only [Turn.move, playTurn]
  rw [eval_ask']; split
  · exact ⟨rfl, y⟩
  · obtain ⟨a1, a2, a3, a4⟩ := good_all (L := L) (l := l) hY hL h i y.sync y.noted x
    rw [walk_bind, walk_map, walk_via _ (h.meet _ _ · _), a1]
    exact ⟨rfl, a2, a3, fun j hj => a4 ▸ y.scored j hj⟩
omit i in
theorem fine_points (j) : Fine E κ g a s n c (.points j) := by
  unfold Fine
  simp only [Turn.move, playTurn]
  rw [eval_points]; split
  · rename_i z
    have e := eval_points a (gB g) (fun _ => ()) κ c (L.perm j)
    rw [walk_map, show walk (lowOf g a) (send (.points κ (L.perm j))) c = _ from e, if_pos z.1, if_pos ((y.sync.dealt j z.2).2 z.1)]
    refine ⟨Prod.ext (congrArg some (funext fun u => ?_)) rfl, y⟩
    by_cases q : u ∈ L.bad
    · have f := turn_bad hY hL u q
      refine (if_pos q).trans ((if_pos f).trans (Eq.trans ?_ (if_pos q).symm))
      refine Prod.ext (funext fun b => ?_) ?_
      · exact ((congrArg (Full.poly (G := G) · u) ((on_seed E g L (κ, j, b)).trans (if_neg z.2))).trans (poly_end hY _ f)).symm
      · exact ((congrArg (Full.poly (G := G) · u) ((on_mask E g L j).trans (if_neg z.2))).trans (poly_end hY _ f)).symm
    · simp only [q, if_false]
  · rename_i z
    rw [walk_map, walk_own hY, eval_points]
    refine ⟨?_, y⟩
    by_cases d : s.1.dealt κ j
    · have f : L.Filled j := by_contra fun f => z ⟨d, f⟩
      simp only [on_seed, on_mask, if_pos f]; rfl
    · simp only [d, if_false]
omit i hL in
theorem fine_scores (j φ) : Fine E κ g a s n c (.scores j φ) := by
  have h := hosts g a L hY
  unfold Fine
  simp only [Turn.move, playTurn]
  rw [eval_scores]; split
  · rename_i z
    have e := eval_scores a (gB g) (fun _ => ()) κ c (L.perm j) φ
    rw [walk_map, show walk (lowOf g a) (send (.scores κ (L.perm j) φ)) c = _ from e,
      if_pos ⟨(y.sync.dealt j z.2.2).2 z.1, fun q => z.2.1 ((y.scored j z.2.2).1 q)⟩, if_pos ⟨z.1, z.2.1⟩]
    refine ⟨Prod.ext (congrArg some (funext fun u => ?_)) rfl, y.sync, y.noted, fun k hk => ?_⟩
    · let S (b : Lot G) := g (.inl (.seed (κ, L.perm j, b))); let C (b : Lot G) := (bookOf (gB g)).co (κ, L.perm j, b)
      let V : (Full.Mask X) × (Fin G.f → Full.Mask X) := ((g (.inl (.mask κ (L.perm j)))).1 + φ fun b => ((S b).1, (C b).op, modq (C b).x.1),
        fun k => (g (.inl (.mask κ (L.perm j)))).2 k + φ fun b => ((S b).2 k, (C b).coef k))
      have lin (p : Party G) : Full.poly (G := G) V p = Full.poly (G := G) (g (.inl (.mask κ (L.perm j)))) p +
          φ fun b => (Full.poly (G := G) (S b) p, (C b).share p) := by
        have : (fun b => (Full.poly (G := G) (S b) p, (C b).share p)) = (fun b => ((S b).1, (C b).op, modq (C b).x.1)) +
            ∑ k : Fin G.f, ((p.val + 1 : ℕ) : Fq) ^ (k.val + 1) • fun b => ((S b).2 k, (C b).coef k) := by
          funext b
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
          exact Prod.ext (by simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst]; rfl)
            (by simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd]; rfl)
        rw [this, map_add, map_sum]
        simp only [Full.poly, V, map_smul, smul_add, sum_add_distrib]; abel
      have m := hY.base.size.2
      refine Eq.trans (congrArg₂ (shift L E (L.perm j) · · u) (lin _).symm (funext fun k => (lin _).symm)) ?_
      let M : Full.Mask X × (Fin G.f → Full.Mask X) := g (.inl (.mask κ (L.perm j)))
      have r1 : Full.poly (G := G) (gOn E g L (.mask κ j)) u = through (L.ends E) M.1 (fun k => Full.poly (G := G) M (E k)) u :=
        (congrArg (Full.poly (G := G) · u) ((on_mask E g L j).trans (if_neg z.2.2))).trans (poly_carry m L M.1 M.2 u)
      have r2 : (fun b : Lot G => (Full.poly (G := G) (gOn E g L (.seed (κ, j, b))) u, ((bookOf (gOn E g L)).co (κ, j, b)).share u)) =
          through (L.ends E) (fun b => ((S b).1, (C b).op, modq (C b).x.1))
            (fun k b => (Full.poly (G := G) (S b) (E k), (C b).share (E k))) u := by
        funext b
        refine Eq.trans ?_ (through_map (M := Lot G → Op × Dealt) (L.ends E) (LinearMap.proj b) _ _ u).symm
        refine Prod.ext (Eq.trans ?_ (through_fst ..).symm) (Eq.trans ?_ (through_snd ..).symm)
        · exact (congrArg (Full.poly (G := G) · u) ((on_seed E g L (κ, j, b)).trans (if_neg z.2.2))).trans
            (poly_carry m L (S b).1 (S b).2 u)
        · refine (h.fit.share (κ, j, b) z.2.2 u).trans ?_
          rw [h.fit.x (κ, j, b) z.2.2, h.fit.op (κ, j, b) z.2.2]; rfl
      refine Eq.trans ?_ (congrArg₂ (fun p q => p + φ q) r1 r2).symm
      rw [poly_shift hY V z.2.2, poly_carry m, show (fun k => Full.poly (G := G) (V.1, V.2) (E k)) = _ from funext fun k => lin _]
      exact (through_add (L.ends E) _ _ _ _ u).trans (congrArg _ (through_map (L.ends E) φ _ _ u).symm)
    · simp only [Set.mem_insert_iff, Prod.mk.injEq, true_and, EmbeddingLike.apply_eq_iff_eq, y.scored k hk]
  · rename_i z
    rw [walk_map, walk_own hY, eval_scores]
    by_cases d : s.1.dealt κ j ∧ (κ, j) ∉ s.2
    · have f : L.Filled j := by_contra fun f => z ⟨d.1, d.2, f⟩
      rw [if_pos d, if_pos d]
      refine ⟨?_, y.sync, y.noted, fun k hk => ?_⟩
      · simp only [on_seed, on_mask, if_pos f, h.co (κ, j, _) f]; rfl
      · have : k ≠ j := fun e => hk (e ▸ f)
        simp only [Set.mem_insert_iff, Prod.mk.injEq, this, and_false, false_or, y.scored k hk]
    · rw [if_neg d, if_neg d]; exact ⟨rfl, y⟩
theorem fine_seeds (l) : Fine E κ g a s n c (.seeds l) := by
  unfold Fine
  simp only [Turn.move, playTurn]
  cases e : (s.1.proc κ l).deal with
  | none => simp only [Full.host, e]; exact ⟨rfl, y⟩
  | some d =>
    rw [eval_seeds _ _ _ _ _ e]
    cases e' : firstWith fun j => ¬ L.Filled j ∧ (s.1.proc κ j).deal = some d with
    | none =>
      rw [if_neg fun q => let ⟨j, z⟩ := quorum_free hY hL q.2.2; firstWith_none e' j z]; exact ⟨rfl, y⟩
    | some j =>
      dsimp only
      by_cases z : l ∉ L.bad ∧ s.1.HoldsDeal κ l d
      swap; · rw [if_neg z, if_neg z]; exact ⟨rfl, y⟩
      have f := firstWith_some e'
      have hd := y.sync.holdsDeal hY hL f.1 (d := d) ⟨f.2, z.2.2⟩
      have e1 := (eval_seeds a (gB g) (fun _ => ()) κ c hd.1).trans (congrArg (·, c) (if_pos ⟨f.1, hd⟩))
      rw [if_pos z, if_pos z, walk_bind, show walk (lowOf g a) (send (.seeds κ _)) c = _ from e1, walk_bind,
        walk_each _ fun u => show walk (lowOf g a) (send (.points κ (L.perm u))) c = _ from
          eval_points a (gB g) (fun _ => ()) κ c (L.perm u), walk_map,
        walk_each _ (v := fun u b => if u ∉ L.bad ∧ d.Spare u b then Full.poly (gOn E g L (.seed (κ, u, b))) l else 0)
          fun u => walk_each _ fun b => ?_]
      · exact ⟨rfl, y⟩
      · split
        · rename_i q
          rw [on_seed]; split
          · rfl
          · rename_i nf
            have du : s.1.dealt κ u := (i.proc κ l).got u q.1 (by rw [((i.proc κ l).deal _ e).2.2 u q.2.1]; simp)
            simp only [walk_pure, Option.getD_some, (y.sync.dealt u nf).2 du, if_true, mem_E hY,
              show L.perm u ∉ G.C from nf, (moved_spare d u b).2 q.2, not_false_eq_true, and_self]
            exact congrArg (·, c) (poly_shift hY _ f.1 l)
        · rfl
theorem fine_all (t) : Fine E κ g a s n c t := by
  cases t
  exacts [fine_ask hY hL i y _ _, fine_points hY hL y _, fine_seeds hY hL i y _, fine_scores hY y _ _]
end RangeKeys.Lists
