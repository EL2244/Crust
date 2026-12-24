import LedgerRules.HistoryLaw
/-! Completeness, one cell: honest positions meet V. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist)

theorem mapM_some {α β : Type} (g : α → Option β) (d : α → β) (l : List α) (qs : List β) :
    l.mapM g = some qs ↔ (∀ a ∈ l, (g a).isSome = true) ∧ qs = l.map fun a => (g a).getD (d a) := by
  induction l generalizing qs with
  | nil => exact ⟨fun h => ⟨nofun, (Option.some.inj h).symm⟩, fun h => h.2 ▸ rfl⟩
  | cons a r ih =>
    rw [List.mapM_cons]
    cases h : g a with
    | none => simp [h]
    | some b =>
      cases e : r.mapM g with
      | none =>
        have : ¬ ∀ a ∈ r, (g a).isSome = true := fun k => by simpa [e] using (ih _).2 ⟨k, rfl⟩
        simp [h, this]
      | some t =>
        obtain ⟨k, rfl⟩ := (ih t).1 e
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, List.mem_cons, forall_eq_or_imp, h,
          Option.isSome_some, true_and, List.map_cons, Option.getD_some]
        exact ⟨fun q => ⟨k, q.symm⟩, fun q => q.2.symm⟩
theorem mapM_zipIdx {α β γ : Type} (h : α → β) (f : β × Nat → Option γ) (g : α → Option γ) (l : List α) (k : Nat)
    (e : ∀ i a, l[i]? = some a → f (h a, k + i) = g a) : ((l.map h).zipIdx k).mapM f = l.mapM g := by
  induction l generalizing k with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, List.zipIdx_cons, List.mapM_cons]
    rw [show f (h a, k) = g a from e 0 a rfl, ih (k+1) fun i b m => by rw [← e (i+1) b m]; congr 2; omega]
theorem mapM_pure {α β : Type} (g : α → β) (l : List α) : l.mapM (fun a => some (g a)) = some (l.map g) :=
  (mapM_some _ g l _).2 ⟨fun _ _ => rfl, rfl⟩

variable {P} in
theorem u_on (h : ∀ c, P.off c = false) (c) (x : W) : u (val o) P c x = x := by simp [u, h]
variable {P} in
theorem uN_on (h : ∀ c, P.off c = false) (c) (x : U) : uN (val o) P c x = x := by simp [uN, h]
theorem ok_append (a b : Cks W U Bool) : P.ok (a ++ b) = (P.ok a && P.ok b) := List.all_append

/-- action, blind, host word (nk or s), clears rho -/
abbrev Item (W : Type) := Act W × W × W × Bool
/-- an action as a plan holds it, and with its host word read -/
abbrev Raw (W : Type) := Act W × W × HX W
def Raw.res (nk : Nat → W) (r : Raw W) : Item W := (r.1, r.2.1, if r.1.sp then nk r.2.2.2.1 else r.2.2.1, r.2.2.2.2)
def mkPos (au : W) (a : Item W) (p : Path W Bool) : Pos W U Bool :=
  ⟨a.1.sp, a.2.2.2, false, a.1.nt.v, owOf (val o) au a.2.1, a.2.2.1, a.1.th,
    if a.1.sp then a.1.nt.psi else kOf (val o) a.1.nt.rcm a.1.nt.pk, if a.1.sp then a.1.nt.rcm else zero o, p, noRow o P⟩
def fnd (find : W → Option (Path W Bool)) (a : Item W) : Option (Path W Bool) :=
  if a.1.sp then find (a.1.nt.cm o) else some (noPath o P)
def idle (au bl : W) : Pos W U Bool :=
  ⟨false, false, false, 0, owOf (val o) au bl, zero o, zero o, zero o, zero o, noPath o P, noRow o P⟩
def Item.desc (a : Item W) : W := ChainCircuits.desc (val o) P a.1.sp a.1.th (a.1.nt.cm o)
def Item.key (au : W) (a : Item W) : W := mkOf (val o) P a.2.2.1 (owOf (val o) au a.2.1) a.1.nt.rcm a.1.nt.psi
/-- the pair that an action shows at index e -/
def Item.pair (au : W) (e : U) (a : Item W) : W × W :=
  if a.1.sp then (Hs.Nf (val o) (a.key o P au) e, Hs.Nf (val o) (a.key o P au) (e + 1)) else (a.1.nt.cm o, a.1.nt.psi)
def Item.run (s : U) (a : Item W) : U := if a.1.sp then s + a.1.nt.v else s - a.1.nt.v
/-- rg: whether values are known to be in range -/
structure ItemOk (au rho gr : W) (a : Item W) (rg : Prop := True) : Prop where
  v : rg → a.1.nt.v ≤ P.MAX
  pk : a.1.sp = true → a.1.nt.pk = o.H DomainTagNumber.pk [owOf (val o) au a.2.1, o.H DomainTagNumber.nk [a.2.2.1]]
  psi : a.1.sp = false → a.1.nt.psi = o.H DomainTagNumber.pad [rho, a.2.2.1]
  clr : a.2.2.2 = true → a.1.sp = true ∧ gr = a.1.nt.cm o
  nv : a.1.vr = none

section
variable {o P} {y : Pos W U Bool} (t : y.vt = false)
include t
theorem isV_off : y.isV (val o) P = false := by unfold Pos.isV; split; exact t; rfl
theorem leaf_off (rho e) : y.leaf (val o) P rho e = (y.sp, y.cm (val o) P rho) := by
  simp only [Pos.leaf, isV_off t]; simp [val]
theorem key_off (e) : y.key (val o) P e = (y.sp, y.mkk (val o) P, y.b (val o) P) := by
  simp only [Pos.key, isV_off t]; simp [val]
end
theorem gate_off (l : Cks W U Bool) : P.ok (l.map fun c => (c.1, c.2.gate (val o) false)) = true := by
  simp only [Par.ok, List.all_map, List.all_eq_true]
  rintro ⟨n, c⟩ _; cases c <;> simp [Chk.gate, Chk.ok, val]
theorem noRow_shape : (noRow o P).shape = P.vt.shape := by simp [noRow, Row.shape]
section
variable {o P} (on : ∀ c, P.off c = false) {au rho gr : W} {a : Item W} {rg} (h : ItemOk o P au rho gr a rg) (p : Path W Bool)
theorem mkPos_sp : (mkPos o P au a p).sp = a.1.sp := rfl
theorem mkPos_v : (mkPos o P au a p).v = a.1.nt.v := rfl
theorem mkPos_o : (mkPos o P au a p).o = owOf (val o) au a.2.1 := rfl
theorem mkPos_path : (mkPos o P au a p).path = p := rfl
theorem mkPos_isV : (mkPos o P au a p).isV (val o) P = false := isV_off rfl
theorem mkPos_key (s : a.1.sp = true) : (mkPos o P au a p).mkk (val o) P = a.key o P au := by simp [mkPos, s, Pos.mkk, Item.key]
include on h
theorem mkPos_y : (mkPos o P au a p).y (val o) P rho = if a.1.sp then a.1.nt.pk else a.1.nt.psi := by
  unfold Pos.y mkPos; rw [u_on o on, u_on o on]
  cases s : a.1.sp
  · rw [h.psi s]; rfl
  · rw [h.pk s]; rfl
theorem mkPos_cm : (mkPos o P au a p).cm (val o) P rho = a.1.nt.cm o := by
  unfold Pos.cm Pos.k Pos.psi; rw [u_on o on, mkPos_y on h]; unfold mkPos
  cases s : a.1.sp <;> rfl
theorem mkPos_a : (mkPos o P au a p).a (val o) P rho = a.desc o P := by
  unfold Pos.a; rw [mkPos_cm on h, mkPos_isV]; rfl
theorem mkPos_g (e : U) :
    ((mkPos o P au a p).g0 (val o) P Hs rho e, (mkPos o P au a p).g1 (val o) P Hs rho e) = a.pair o P Hs au e := by
  unfold Pos.g0 Pos.g1 Item.pair; rw [key_off rfl, mkPos_isV, mkPos_cm on h, mkPos_y on h, mkPos_sp]
  cases s : a.1.sp
  · rfl
  · rw [mkPos_key p s]; rfl
theorem mkPos_clr : (mkPos o P au a p).clr (val o) true = a.2.2.2 := by
  have := h.clr
  unfold Pos.clr mkPos; cases s : a.1.sp <;> cases t : a.2.2.2 <;> simp_all [val]
theorem mkPos_cks {w : VWit W U Bool} {find} (hrg : rg) (hr : w.rho = rho) (hg : a.2.2.2 = true → w.gr = gr)
    (f : fnd o P find a = some p) (hf : ∀ y q, find y = some q → (val o).climb DomainTagNumber.nd y q = w.rt) :
    P.ok (Pos.cks (val o) P Hs w ((true, a.pair o P Hs au w.e), mkPos o P au a p)) = true := by
  have g := mkPos_g Hs on h p w.e
  have g0 := congrArg Prod.fst g; have g1 := congrArg Prod.snd g
  simp only at g0 g1
  have hv : ¬ P.MAX < a.1.nt.v := UInt64.not_lt.2 (h.v hrg)
  rw [Pos.cks, ok_append, Bool.and_eq_true]
  refine ⟨?_, by simp only [mkPos_isV]; exact gate_off o P _⟩
  simp only [Par.ok, on, List.all_cons, List.all_nil, Chk.ok, hr, g0, g1, leaf_off (y := mkPos o P au a p) rfl, mkPos_isV,
    mkPos_cm on h, mkPos_clr on h, mkPos_v, mkPos_path, mkPos_sp, Bool.false_or, Bool.and_true, Bool.and_eq_true]
  refine ⟨by simp [val, Alg.le, hv], by simp, by simp, ?_, ?_, rfl, rfl⟩
  · unfold fnd at f
    cases s : a.1.sp
    · simp [val]
    · simp only [s, if_true] at f
      simp only [Bool.or_eq_true]; right; exact beq_iff_eq.2 (hf _ _ f)
  · cases t : a.2.2.2
    · rfl
    · simp [hg t, (h.clr t).2]
end
theorem idle_cks (on : ∀ c, P.off c = false) (w : VWit W U Bool) (au bl g) :
    P.ok (Pos.cks (val o) P Hs w ((false, g), idle o P au bl)) = true := by
  rw [Pos.cks, ok_append, Bool.and_eq_true]
  refine ⟨?_, gate_off o P _⟩
  simp only [isV_off (y := idle o P au bl) rfl]
  simp [Par.ok, on, Chk.ok, idle, val, Alg.le, Pos.clr, zero]
theorem pos_eq (on : ∀ c, P.off c = false) (au : W) (e : U) (c : Cell W) (nk) (l : List (Raw W)) (ex : List W) (find)
    (ha : c.acts = (l.map (Raw.res nk)).map (·.1)) (hb : c.blinds = (l.map (Raw.res nk)).map (·.2.1) ++ ex) {gr rg}
    (hi : ∀ a ∈ l.map (Raw.res nk), ItemOk o P au c.rho gr a rg) : c.pos o P au e nk (l.map (·.2.2)) find =
      ((l.map (Raw.res nk)).mapM fun a => (fnd o P find a).map (mkPos o P au a)).map (· ++ ex.map (idle o P au)) := by
  unfold Cell.pos
  rw [hb, List.zipIdx_append, List.mapM_append,
    mapM_zipIdx (·.2.1) _ (fun a => (fnd o P find a).map (mkPos o P au a)) _ 0, ← List.map_id ex,
    mapM_zipIdx id _ (fun b => some (idle o P au b)) ex, mapM_pure]
  · cases (l.map (Raw.res nk)).mapM fun a => (fnd o P find a).map (mkPos o P au a) <;> simp
  · intro i b _
    have : c.acts[0 + ((l.map (Raw.res nk)).map (·.2.1)).length + i]? = none := by simp [ha]
    simp only [this]
    rw [leaf_off rfl]; rfl
  · intro i a m
    have k := hi a (List.mem_of_getElem? m)
    have h1 : c.acts[0 + i]? = some a.1 := by rw [ha, Nat.zero_add, List.getElem?_map, m]; rfl
    obtain ⟨r, mr, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ m)
    have h2 : (l.map (·.2.2))[0 + i]? = some r.2.2 := by simp [mr]
    simp only [h1, h2, fnd, k.nv, Option.isSome_none, Option.getD_none]
    show (if (Pos.leaf _ _ _ _ (mkPos o P au (r.res nk) (noPath o P))).1 = true then
      (find (Pos.leaf _ _ _ _ (mkPos o P au (r.res nk) (noPath o P))).2).map (mkPos o P au (r.res nk))
      else some (mkPos o P au (r.res nk) (noPath o P))) = _
    rw [leaf_off rfl, mkPos_cm on k, mkPos_sp]
    split <;> rfl
theorem as_eq (au : W) (c : Cell W) (l : List (Item W)) (ha : c.acts = l.map (·.1)) (nv : ∀ a ∈ l, a.1.vr = none) :
    (c.acts.zipIdx.map fun y => y.1.a o P (owOf (val o) au (c.blinds.getD y.2 au))) = l.map (·.desc o P) := by
  rw [ha]; generalize 0 = k; clear ha
  induction l generalizing k with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, List.zipIdx_cons, ih fun b m => nv b (.tail _ m)]
    congr 1; simp only [Act.a, nv a (.head _)]; rfl

/-- the positions and public pairs of a cell with items l, paths pa, extra blinds ex -/
def posLs (au : W) (pa : Item W → Path W Bool) (l : List (Item W)) (ex : List W) : List (Pos W U Bool) :=
  l.map (fun a => mkPos o P au a (pa a)) ++ ex.map (idle o P au)
def gL (au : W) (e : U) (l : List (Item W)) (ex : List W) : List (Bool × W × W) :=
  l.map (fun a => (true, a.pair o P Hs au e)) ++ ex.map fun _ => (false, zero o, zero o)
theorem posL_key (au pa l ex e) : (posLs o P au pa l ex).map (·.key (val o) P e) =
    (posLs o P au pa l ex).map fun y => (y.sp, y.mkk (val o) P, y.b (val o) P) :=
  List.map_congr_left fun y m => key_off (by
    rcases List.mem_append.1 m with m | m <;> obtain ⟨_, _, rfl⟩ := List.mem_map.1 m <;> rfl) e
theorem zip_maps {α β γ δ : Type} (l : List α) (m : List β) (f : α → γ) (f' : β → γ) (g : α → δ) (g' : β → δ) :
    (l.map f ++ m.map f').zip (l.map g ++ m.map g') = l.map (fun a => (f a, g a)) ++ m.map fun b => (f' b, g' b) := by
  rw [List.zip_append (by simp), List.zip_map', List.zip_map']
theorem foldl_const {α β : Type} (l : List α) (s : β) : l.foldl (fun s _ => s) s = s := by induction l <;> simp [*]
theorem foldl_or {α : Type} (l : List α) (f : α → Bool) (c : Bool) : l.foldl (fun c a => c || f a) c = (c || l.any f) := by
  induction l generalizing c <;> simp [*, Bool.or_assoc]
theorem foldl_congr_mem {α β : Type} (l : List α) (f g : β → α → β) (s : β) (h : ∀ a ∈ l, ∀ s, f s a = g s a) :
    l.foldl f s = l.foldl g s := by
  induction l generalizing s with
  | nil => rfl
  | cons a r ih => simp only [List.foldl_cons, h a (.head _)]; exact ih _ fun b m => h b (.tail _ m)

section
variable {o P Hs} (on : ∀ c, P.off c = false) {au gr : W} {pa l ex} {x : VPub W U Bool} {w : VWit W U Bool}
  (hg : x.g = gL o P Hs au w.e l ex) (hp : w.pos = posLs o P au pa l ex) {rg} (hi : ∀ a ∈ l, ItemOk o P au w.rho gr a rg)
include hg hp
theorem on_zip : x.on.zip w.pos = l.map (fun a => (true, mkPos o P au a (pa a))) ++ ex.map fun b => (false, idle o P au b) := by
  rw [VPub.on, hg, hp, gL, posLs, List.map_append, List.map_map, List.map_map, zip_maps]; rfl
theorem hist_arg : ((x.on.zip w.pos).map fun q => ((val o).and q.1 (q.2.key (val o) P w.e).1, (q.2.key (val o) P w.e).2)) =
    w.pos.map fun y => (y.sp, y.mkk (val o) P, y.b (val o) P) := by
  rw [on_zip hg hp, hp, posLs]; simp only [List.map_append, List.map_map]
  congr 1 <;> refine List.map_congr_left fun a _ => ?_ <;> simp only [Function.comp] <;> rw [key_off rfl] <;> rfl
include on hi
theorem clr_eq : w.clr (val o) x = (w.cu || l.any (·.2.2.2)) := by
  rw [VWit.clr, on_zip hg hp, List.foldl_append, List.foldl_map, List.foldl_map, ← foldl_or]
  rw [foldl_congr_mem ex _ (fun s _ => s) _ (fun _ _ s => by simp [val, Pos.clr]), foldl_const]
  exact foldl_congr_mem _ _ _ _ fun a m s => by rw [mkPos_clr on (hi a m)]; rfl
theorem link_eq : w.link (val o) P x =
    { rk := rkOf (val o) P w.al ((l.map (·.2.1) ++ ex).map (owOf (val o) au)), rho := w.rho, x1 := w.x1
      b := o.H DomainTagNumber.B (l.map (·.desc o P) ++ .replicate ex.length (zero o) ++
        [if x.last then feeDesc (val o) P w.kF w.w w.cap else zero o])
      s := l.foldl Item.run (w.prev.s - x.vbal) - (if x.last then w.w else 0)
      owed := (w.nw || w.prev.owed) && !(w.cu || l.any (·.2.2.2)) } := by
  unfold VWit.link
  simp only [clr_eq on hg hp hi, on_zip hg hp]
  congr 1
  · rw [hp, posLs]; simp [mkPos_o, idle, Function.comp_def]
  · show o.H _ _ = _
    congr 2
    rw [List.map_append, List.map_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun a m => mkPos_a on (hi a m) _
    · exact List.map_const
  · show _ - _ = _
    congr 1
    rw [List.foldl_append, List.foldl_map, List.foldl_map]
    refine (foldl_const ex _).trans (foldl_congr_mem _ _ _ _ fun a m s => ?_)
    simp only [mkPos_sp, mkPos_v]; rfl
theorem pos_cks {find} (hrg : rg) (hgr : l.any (·.2.2.2) = true → w.gr = gr) (f : ∀ a ∈ l, fnd o P find a = some (pa a))
    (hf : ∀ y q, find y = some q → (val o).climb DomainTagNumber.nd y q = w.rt) :
    P.ok ((x.g.zip w.pos).flatMap (Pos.cks (val o) P Hs w)) = true := by
  rw [hg, hp, gL, posLs, zip_maps, Par.ok, List.all_flatMap, List.all_eq_true]
  intro q m
  rcases List.mem_append.1 m with m | m
  · obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m
    exact mkPos_cks Hs on (hi a ma) _ hrg rfl (fun t => hgr (List.any_eq_true.2 ⟨a, ma, t⟩)) (f a ma) hf
  · obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m
    exact idle_cks o P Hs on w au a _
end
end LedgerRules.ChainCircuits
