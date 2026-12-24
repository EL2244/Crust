import Coordinator.TAns
set_option exponentiation.threshold 400
/-! From the programs to the statement on tables. -/
namespace Threshold.Moulin.Out.C
open Skel E2E E2E.RO Fields Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop}

/-- The copy of the first honest keeper. -/
noncomputable def copyOf (W : Num → Com) (c : Copies) : Copy :=
  let k := ((c.ks.take 128).find? fun k => Honest W (c.d, k.1)).getD (0, [], [], [])
  ⟨c.d, c.a, c.b, k.1, c.i, c.j, yAt c.name.nat 0, yAt k.2.2.1.nat 0, tab ((W c.d).N - 1) fun v => cut (c.row W k.2.1 c.i) (64 * v) 64,
    fun l => cut k.2.2.2.nat (32 * l.val) 32⟩
noncomputable def tailT (W : Num → Com) (U : Setup) (a : Copies × Shadow) : RC (Copy × Bool × Bool) := askHeld U (copyOf W a.1)
variable {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Orc.Pad} {Ω : Pt → Big} {L u : Lim} {w : World Lang.Store} {s : Shadow} {t : RWorld K}
  {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {R : Option SP → Lang.Store → Prop} {c : Copies} {o : Ops} {O : Lang.Oracle}
/-- The tests of a keeper pass. -/
def Passes (O : Lang.Oracle) (o : Ops) (W : Num → Com) (fs : List (Id × File)) (c : Copies) (k : Fin 128 × Octets × Octets × Octets) : Prop :=
  let x := c.row W k.2.1 c.i
  let a := ansAt o W fs (c.d, k.1) (c.name.nat ++ k.1.val :: if k.1 = c.i then [0] else [4, c.i.val] ++ k.2.2.1.nat ++ k.2.2.2.nat)
  x.length = 64 * ((W c.d).N - 1) ∧ fpFor x c.i c.j = fpFor (c.row W k.2.1 c.j) c.j c.i ∧
    if k.1 = c.i then a.take x.length = x else k.2.2.1.nat = Lang.stream O .cshake ([71, 0, 0, 2] ++ c.name.nat ++ c.i.val :: x) 64 ∧ a = [1]
theorem tt_first (h : Rel (setup W hW) E W Ω R w s t b gs fs u) (hi : Honest W (c.d, c.i.val)) {ks : List (Fin 128 × Octets × Octets × Octets)}
    (all : ∀ k ∈ ks, k.1.val < (W c.d).N) (e : true ∈ (ks.map fun k => decide (Passes O o W fs c k)) ∨ (ks.map (·.1)).Nodup ∧ (W c.d).f < ks.length) :
    ∃ k, ks.find? (fun k => Honest W (c.d, k.1)) = some k := by
  refine Option.ne_none_iff_exists'.1 fun f => ?_
  rcases e with e | ⟨nd, lt⟩
  · obtain ⟨k, m, p⟩ := List.mem_map.1 e
    refine List.find?_eq_none.1 f k m (decide_eq_true ?_)
    have a := (of_dec p).2.2
    by_cases z : k.1 = c.i
    · exact z ▸ hi
    simp only [if_neg z, ansAt] at a
    cases q : fileAt fs (c.d, k.1) (c.name.nat ++ k.1.val :: ([4, c.i.val] ++ k.2.2.1.nat ++ k.2.2.2.nat)) with
    | none => rw [q] at a; cases a.2
    | some x => exact (fileAt_ok h q).1
  have a := List.Nodup.length_le_of_subset (l₂ := (W c.d).bad) (List.Pairwise.map Fin.val (fun _ _ k z => k (Fin.ext z)) nd) fun v hv => by
    obtain ⟨_, m0, rfl⟩ := List.mem_map.1 hv
    obtain ⟨k, m, rfl⟩ := List.mem_map.1 m0
    exact Classical.byContradiction fun z => List.find?_eq_none.1 f k m (decide_eq_true ⟨all k m, z⟩)
  have := (hW c.d).2.2.2.2.1
  rw [List.length_map, List.length_map] at a
  omega
theorem tt_zip {α β : Type} {g : α → β} {l : List α} {k : α} (m : k ∈ l) : (k, g k) ∈ l.zip (l.map g) :=
  let ⟨_, hn⟩ := List.getElem?_of_mem m; List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hn, by rw [List.getElem?_map, hn]; rfl⟩)
theorem tt_unzip {α : Type} (g : α → Bool) (l : List α) : (l.map fun k => (g k, false)).unzip = (l.map g, l.map fun _ => false) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.unzip_cons, ih]; rfl
theorem tt_id : ∀ T : Orc Bool, T = T.map fun x => x
  | .ret _ => rfl
  | .ask _ k => congrArg _ (funext fun a => tt_id (k a))
  | .coin _ k => congrArg _ (funext fun a => tt_id (k a))
theorem tables_of (hR : Refines code room Rep) : Tables code (reduceG tailT finHeld code room) := by
  refine bounded_by (m := 1) hR (core := misheld fun _ => codeMachine code) (bad := fun _ _ _ x => x) (ghost := fun _ _ _ _ => .ret ())
    ⟨fun W c w B => tt_id _, fun W c w B q n _ _ _ => ?_, fun _ _ _ _ _ => trivial, fun W U a =>
      ⟨SR.held_budget U (m := 0) (fun _ _ _ => rfl) _, SR.held_budget U (m := 0) (fun _ _ _ => rfl) _,
        (SR.held_budget U (m := 1) (fun _ _ _ => rfl) _).mono (by decide), SR.held_budget U (m := 0) (fun _ _ _ => rfl) _⟩,
      ⟨by decide, SR.held_mild⟩, fun W U cap np nk cm hp A qR qM _ _ => ?_, fun W hW E pad Ω L hE hp c w s t b gs fs u h => ?_⟩
  · refine ((hearAt_budget hR.cost_le _ _).bind fun _ => (hearAt_budget hR.cost_le _ _).bind (m := (1 + 2 ^ 31) * 128) fun _ => Orc.budget_map
      ((Orc.budget_mapM (fun _ => (Orc.budget_hash _ _ 64).bind fun _ => Orc.budget_map (hearAt_budget hR.cost_le _ _) _) _).mono
      (Nat.mul_le_mul_left _ (List.length_take_le ..))) _).mono (by omega)
  · have r := SR.held_ref codec U cap np nk cm hp fun E => (A E).map fun a => copyOf W a.1
    simp only [Orc.map_bind'] at r
    exact Rat.le_trans r (Rat.le_trans (Rat.mul_nonneg Rat.natCast_nonneg (PG.inv_pow_nonneg 384)) (cons_ge cap qR qM))
  generalize ey : copyOf W c = y
  have e0 : y.d = c.d.val ∧ y.i = c.i ∧ y.name = yAt c.name.nat 0 ∧ y.j = c.j ∧ y.a = c.a ∧ y.b = c.b := ey ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨b1, g1, x1, o1⟩ := tt_hear (L := L) h c.d y.name y.l (.held (oldId y.i) y.dg y.slots) (.refl b) h.good
  obtain ⟨b2, g2, x2, o2⟩ := tt_hear (L := L) h c.d y.name y.i .row x1 o1
  obtain ⟨b4, g4, x4, o4⟩ := tt_hear (L := L) h c.d y.name y.j .row (x1.trans x2) o2
  rw [← e0.1] at g1 g2 g4
  obtain ⟨z, b3, g3, k3⟩ := tt_fin (L := L) h ((x1.trans x2).trans x4) o4 e0.1 _ _
  refine ⟨(y, _, _), t, b4, z, b3, by unfold tailT; rw [ey]; exact st_play_ask g1 (st_play_ask g2 (st_play_ask g4 rfl)), (x1.trans x2).trans x4, g3, id,
    fun B => ?_⟩
  have two : ∀ v : Fin 128, v.val < 256 := fun v => Nat.lt_trans v.isLt (by decide)
  have bn := st_isBytes_nat c.name
  have a1 := fun i : Fin 128 =>
    (hearAt_gives hR hE hp h (c.d, i) (a := c.name.nat ++ [i.val, 0]) (Hon.ib_app bn (Hon.ib_cons (two _) (Hon.ib_cons (by decide) Hon.ib_nil)))).1
  have a2 := Orc.gives_mapM (f := c.kept (fun _ => codeMachine code) W w)
    (g := fun k => (decide (Passes (oracleOf Ω E pad) (opsOf Ω E) W fs c k), false)) (c.ks.take 128) fun k _ =>
    (Lang.hash_gives ..).bind ((hearAt_gives hR hE hp h _ (Hon.ib_app bn (Hon.ib_cons (two _) (by
      split
      · exact Hon.ib_cons (by decide) Hon.ib_nil
      · exact Hon.ib_app (Hon.ib_app (Hon.ib_cons (by decide) (Hon.ib_cons (two _) Hon.ib_nil)) (st_isBytes_nat _)) (st_isBytes_nat _))))).1.bind
      (Prod.ext (decide_eq_decide.2 Iff.rfl) rfl))
  refine Always.bind (.of_gives (a1 _) (Always.bind (.of_gives (a1 _) (Always.bind (.of_gives a2 ?_)))))
  rw [tt_unzip]
  intro lost
  obtain ⟨nb, hi, ne, hj, ln, e⟩ := (of_dec lost).resolve_left (by simp [h.flag, ← List.map_take])
  have en : c.name.nat = bytesOf y.name := by
    rw [e0.2.2.1, bytes_yAt bn (by rw [rd_len]; omega), List.take_of_length_le (by rw [rd_len]; omega)]
  have cm : (setup W hW).com c.d.val = cmtOf (W c.d) c.d := st_com_at c.d
  have N := (hW c.d).2.2.2.1
  refine .inr (.inr ⟨nb, k3 (e.imp (fun ⟨all, e, df⟩ => ?_) (Or.imp (fun ⟨n1, df⟩ => decide_eq_true ?_) fun ⟨x, f1, x', f2, q, df⟩ => ?_))⟩)
  case refine_2 =>
    simp only [en, tt_row, List.mem_cons, List.not_mem_nil, or_false, not_or] at n1 df
    rw [e0.1, e0.2.1, e0.2.2.2.1, cm, ← tt_fp N hi.1 hj ne, ← tt_fp N hj hi.1 ne.symm]
    exact ⟨ne, fun z => n1.1 (by rw [z]; rfl), fun z => n1.2 (by rw [z]; rfl), df⟩
  case refine_3 =>
    obtain ⟨k, v, u1, u2, u3, u4, u5⟩ := tt_file h hi f1
    obtain ⟨k', v', w1, w2, w3, w4, w5⟩ := tt_file h hi f2
    rw [cr_party] at u1 u2 u3 u5 w1 w2 w3 w5
    rw [u5, w5, keyTo_file u3 ((comAt_val W _).symm ▸ hj) ne, keyTo_file w3 ((comAt_val W _).symm ▸ hj) ne] at df
    refine ⟨(k.pk (oldId c.j), k'.pk (oldId c.j)), ?_, _, _, u2.pk _ (cm ▸ hj) ne, w2.pk _ (cm ▸ hj) ne, df⟩
    unfold RO.twins
    rw [e0.1, e0.2.1, e0.2.2.2.1, e0.2.2.2.2.1, e0.2.2.2.2.2, u1, w1]
    dsimp only
    rw [if_pos ⟨u2.same.1.trans ((bytesOf_inj (u4.symm.trans (q.trans w4))).trans w2.same.1.symm), cm ▸ hj, ne, (tt_bad hi.1).2 hi, cm ▸ hi.1⟩]
    exact List.mem_cons_self
  obtain ⟨k, f⟩ := tt_first h hi (fun k m => (all _ (tt_zip m)).1) e
  obtain ⟨-, ef, p⟩ := all _ (tt_zip (List.mem_of_find?_eq_some f))
  have hk := List.find?_some f
  obtain ⟨p1, p2, p3⟩ := of_dec (p.resolve_right (of_dec hk).2)
  have vn : c.j.val ≠ c.i.val := fun z => ne (Fin.ext z)
  replace df : (ansAt (opsOf Ω E) W fs (c.d, c.i) (c.name.nat ++ [c.i.val, 0])).take (64 * ((W c.d).N - 1)) ≠ c.row W k.2.1 c.i := fun z => df (by
    rw [← tt_take hi.1 hj vn, ← ef]
    dsimp only
    rw [z]
    rcases Nat.le_total c.i.val c.j.val with m | m
    · rw [Nat.min_eq_left m, Nat.add_sub_cancel_left]
    · rw [Nat.min_eq_right m, Nat.add_sub_cancel, p2])
  by_cases own : k.1 = c.i
  · simp only [own, if_true, p1] at p3; exact absurd p3 df
  simp only [if_neg own] at p3
  obtain ⟨p3, p4⟩ := p3
  have e1 : y.l = k.1 ∧ y.dg = yAt k.2.2.1.nat 0 ∧ y.fps = (tab ((W c.d).N - 1) fun v => cut (c.row W k.2.1 c.i) (64 * v) 64) ∧
      y.slots = fun l => cut k.2.2.2.nat (32 * l.val) 32 := by
    rw [← ey]; unfold copyOf; rw [f]; exact ⟨rfl, rfl, rfl, rfl⟩
  rw [en, tt_hash (r := c.row W k.2.1 c.i) (tied Ω hE hp) _ _ (Hon.ib_cut (st_isBytes_nat _) _ _) p1, ← e1.2.2.1, ← e0.2.1] at p3
  have ed : pubH (opsOf Ω E) (.rowd y.name (oldId y.i) y.fps) = y.dg := by
    rw [e1.2.1, p3, ← List.append_nil (bytesOf _), Hon.yAt_bytes]
  refine ⟨decide_eq_true ⟨?_, by rw [e0.1, e0.2.1]; exact (tt_bad hi.1).2 hi, fun ns q => df ?_⟩, ed⟩
  · rw [p3, ed, en, List.append_assoc] at p4
    rw [e1.1, e1.2.2.2, e0.2.1]
    exact tt_held p4
  · rw [e0.2.1, e1.2.2.1, cs_flat, List.take_of_length_le (Nat.le_of_eq p1)] at q
    rw [en, tt_row, q]
    exact List.take_left' p1
end Threshold.Moulin.Out.C
