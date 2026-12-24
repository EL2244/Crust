import Coordinator.GBase
import Honest.SForm
import Honest.SPost
/-! Replies have the awaited form. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
variable {o : Ops} {x : Mixed} {n : Nat} {i j : Place} {t : Text}

theorem Ctx.words (g : Ctx o x) : x.c.R.WordP 0 ((sd o x).wd 0) ∧ x.c.R.WordP 1 ((sd o x).wd 1) := by
  have k := g.par.2.2.1
  have d := g.draw
  have e : (sd o x).wd 1 = auditOf x.c.R.task.Ka x.c.R.task.Kc (x.C.salt 1) (o.ro (.pub (.audit (x.rs o 2).rid (x.C.salt 1)))).byte := by
    show auditOf (nAud x.c.R) (nPairs x.c.R) _ _ = _
    rw [nAud, nPairs, if_pos k, if_pos k]
  exact ⟨rfl, e ▸ SF.audit_ok _ _ (e ▸ d)⟩
theorem gf_hist (g : Ctx o x) {r : Nat} (hr : r < 17) : let h := (x.rs o (r + 3)).h
    h.length - 1 = r ∧ (h.getLastD .nil = fun i => (x.text o (r + 2) i).m) ∧ h = histOf x.c.U x.c.hd (r + 2) (x.rs o (r + 2)) (x.text o (r + 2)) := by
  have e := (g.keeps (n := r + 3) (by omega)).2.2.2
  rw [show min (r + 3 - 2) 17 = r + 1 by omega] at e
  exact ⟨by rw [e, SF.ltab]; rfl, by rw [e, E2E.Hon.tab_succ, List.getLastD_concat], congrArg RS.h (rs_succ (n := r + 2) (by omega))⟩
theorem gf_prv (g : Ctx o x) {r : Nat} (hr : r < 17) (a : Hears x.c.R (r + 2) j) : (x.got o (r + 2) j).1.x.prv =
    E2E.Hon.prv x.c.R (x.rs o (r + 2)).cs (x.rs o (r + 3)).h (side o x.c.U x.c.hd x.C.salt (x.rs o (r + 2)).rid) j := by
  rw [(gf_hist g hr).2.2]
  exact (if_neg (not_not_intro a)).trans (if_pos (by rw [show inner (x.c.U.par x.c.hd) = 17 from g.par.2.2.2.2.2.1]; omega))
section
attribute [local irreducible] Par.task Par.lay E2E.Hon.opened E2E.Hon.wpubs E2E.Hon.valS
variable (g : Ctx o x) {r : Nat} (hr : r < 17) (h : Read o x (r + 2)) (a : Hears x.c.R (r + 2) j)
include g hr h a
omit h in
/-- The parts of the reply, as sent and as kept. -/
theorem run_parts : let y := (x.got o (r + 2) j).1; let c := kept o x (r + 2)
    y.x.com.sum = c.sum ∧ y.x.com.ents = c.ents ∧ y.x.com.word = (if r = 1 then .salt (x.C.salt 1) else c.word) ∧
    (r ≤ 1 → c.word = (sd o x).wd r) ∧ (1 < r → c.word = .none ∨ (∃ w, c.word = .wrnd w) ∨ ∃ w, c.word = .vals w) ∧
    (∀ i, c.ents i = match x.c.R.lst r with | some L => if i ∈ L.snd then (x.text o (r + 2) i).m.ent else .nil | none => .nil) ∧
    (y.tags = fun i => (x.text o (r + 2) i).tag j) ∧
    c = E2E.Hon.com x.c.R (o.E.xa (rhoAt x.c.hd.kh)) (x.rs o (r + 2)).cs (x.rs o (r + 3)).h (sd o x) ∧
    { y.x.prv with ok := okAt x.c.R r j } = E2E.Hon.prv x.c.R (x.rs o (r + 2)).cs (x.rs o (r + 3)).h (sd o x) j := by
  intro y c
  obtain ⟨-, -, p, -, -, e, -⟩ := g.par
  have lt : r + 2 - 2 < inner (x.c.U.par x.c.hd) := by rw [show inner (x.c.U.par x.c.hd) = 17 from e]; omega
  obtain ⟨el, ll, eh⟩ := gf_hist g hr
  have rid := (g.keeps (n := r + 2) (by omega)).1
  have k : c = _ := g.kept (n := r + 2) (by omega) j
  have ci : comIn o x.c.U x.c.hd x.C.salt (r + 2) (x.rs o (r + 2)) (x.text o (r + 2)) = E2E.Hon.com x.c.R (o.E.xa (rhoAt x.c.hd.kh)) (x.rs o (r + 2)).cs
      (x.rs o (r + 3)).h (side o x.c.U x.c.hd x.C.salt (x.rs o 2).rid) := by rw [eh, ← rid]; exact if_pos lt
  have ec : c = E2E.Hon.com x.c.R (o.E.xa (rhoAt x.c.hd.kh)) (x.rs o (r + 2)).cs (x.rs o (r + 3)).h (sd o x) := by
    rw [com_side _ _ _ _ (side o x.c.U x.c.hd x.C.salt (x.rs o 2).rid) (sd o x) rfl, el, ← ci]
    show c = { comIn o x.c.U x.c.hd x.C.salt (r + 2) (x.rs o (r + 2)) (x.text o (r + 2)) with aux := c.aux }
    rw [k]
  have co : y.x.com.sum = c.sum ∧ y.x.com.ents = c.ents ∧ y.x.com.word = (if r = 1 then .salt (x.C.salt 1) else c.word) := by
    rw [k, show y.x.com = comOut o x.c.U x.c.hd x.C.salt (r + 2) (x.rs o (r + 2)) (x.text o (r + 2)) from rfl]
    unfold comOut
    by_cases b : r = 1
    · rw [if_pos ⟨lt, p, b⟩, if_pos b]; exact ⟨rfl, rfl, rfl⟩
    · rw [if_neg fun z => b z.2.2, if_neg b]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨co.1, co.2.1, co.2.2, fun b => ?_, fun b => ?_, fun i => ?_, funext fun i => if_pos a, ec, ?_⟩
  · rw [ec]; unfold E2E.Hon.com; dsimp only; rw [el, if_neg (not_not_intro p), if_pos b]
  · rw [ec]; unfold E2E.Hon.com; dsimp only; rw [el, if_neg (not_not_intro p), if_neg (by omega)]
    split
    · exact .inr (.inl ⟨_, rfl⟩)
    · split
      · exact .inr (.inr ⟨_, rfl⟩)
      · exact .inl rfl
  · rw [ec]; unfold E2E.Hon.com; dsimp only; rw [el, ll]; cases x.c.R.lst r <;> rfl
  · rw [prv_side _ _ _ (side o x.c.U x.c.hd x.C.salt (x.rs o (r + 2)).rid) (sd o x), el, ← gf_prv g hr a]; rfl
theorem run_fits : (runPlan x.c.R j r x.c.R.places.length).Fits (x.got o (r + 2) j) := by
  obtain ⟨-, kb, p, -, -, e, -⟩ := g.par
  obtain ⟨p1, p2, p3, -, -, p6, p7, ec, -⟩ := run_parts g hr a
  obtain ⟨el, ll, -⟩ := gf_hist g hr
  have sp : ∀ i, Speaks x.c.R (r + 2) i ↔ i ∈ x.c.R.places := fun i => by rw [g.speaks, if_neg (by omega)]
  have ft : ∀ i ∈ x.c.R.places, (runForm x.c.R r i).Fits (x.text o (r + 2) i) := fun i hi => by
    have := h.fit i ((sp i).2 hi); rwa [formAt, if_pos (by omega)] at this
  have mu : ∀ i, i ∉ x.c.R.places → x.text o (r + 2) i = {} := fun i hi => h.mute i fun z => hi ((sp i).1 z)
  have pc : ∀ i, ((x.text o (r + 2) i).m.plain j).Len (0, 0) ∧ ((x.text o (r + 2) i).m.kept j).Len (0, 0) := fun i => by
    by_cases hi : i ∈ x.c.R.places
    · have := (ft i hi).2.2.2.2.2.2.1 j
      rwa [show (runForm x.c.R r i).plain j = _ from SF.piece_zero (.inr p) .., show (runForm x.c.R r i).kept j = _ from SF.piece_zero (.inr p) ..] at this
    · rw [mu i hi]; exact ⟨SF.z, SF.z⟩
  have gf := gives_fit x.c.R (x.rs o (r + 2)).cs el (side o x.c.U x.c.hd x.C.salt (x.rs o (r + 2)).rid) j x.c.R.places.length
  have ax : (x.got o (r + 2) j).1.x.com.aux = [] := by
    show (comOut ..).aux = _
    unfold comOut comIn
    dsimp only
    split <;> split <;> rfl
  unfold Plan.Fits
  dsimp only
  rw [p1, p2, p3, p7, gf_prv g hr a]
  refine ⟨?_, fun rt => absurd p (of_decide_eq_true rt).2.2, ?_, ax, fun i => ⟨?_, ?_, ?_, SF.z, rfl, ?_⟩, gf.1, gf.2, ?_, ?_⟩
  · rw [ec]; unfold E2E.Hon.com; dsimp only; rw [el]; exact ⟨SF.ltab _ _, SF.ltab _ _⟩
  · split
    · next b => subst b; exact ⟨(if_neg fun z => z kb).trans (if_pos (Nat.le_refl 1)), g.salt 1⟩
    · next b => rw [ec]; exact word_fit g.ok _ _ el _ rfl (g.salt 0) fun z => b z.2
  · rw [p6]; unfold runPlan; dsimp only
    cases l : x.c.R.lst r with
    | none => exact SF.z
    | some L =>
      dsimp only
      by_cases c : i ∈ L.snd
      · have := (ft i (snd_places l c)).2.2.2.1
        unfold runForm at this; dsimp only at this; rw [l] at this
        rw [if_pos c]; exact this
      · rw [if_neg c, on, if_neg c]; exact SF.z
  · rw [show (runPlan x.c.R j r _).plain i = _ from SF.piece_zero (.inr p) ..]; unfold E2E.Hon.prv; dsimp only; rw [ll]; exact (pc i).1
  · rw [show (runPlan x.c.R j r _).kept i = _ from SF.piece_zero (.inr p) ..]; unfold E2E.Hon.prv; dsimp only; rw [ll]; exact (pc i).2
  · have ti := to_iff x.c.R r x.c.R.places.length i j
    by_cases hi : i ∈ x.c.R.places
    · have q := tag_octs (ft i hi).2.2.2.2.2.2.2.2.2.1 (ft i hi).2.2.2.2.2.2.2.2.2.2 j
      split
      · exact q.1 (ti.2 ‹_›)
      · exact q.2 fun z => ‹¬ _› (ti.1 z)
    · rw [if_neg fun ⟨L, l, _, _, b, _⟩ => hi (snd_places l b)]; dsimp only; rw [mu i hi]; rfl
  · show Octs (if r = 0 then 0 else 64) (sums o x (r + 2) j)
    simpa only [Nat.add_eq_right] using h.sum j
  · refine (List.length_map _).trans ?_
    rw [g.listed, if_neg (by omega)]; rfl
theorem run_form (aux : List (List Y)) (ok : Place → Bool) :
    x.c.R.Form j r ⟨{ kept o x (r + 2) with aux := aux }, { (x.got o (r + 2) j).1.x.prv with ok := ok }⟩ := by
  obtain ⟨-, -, p, -⟩ := g.par
  obtain ⟨p1, p2, -, p4, -, -, -, ec, -⟩ := run_parts g hr a
  obtain ⟨f1, -, -, -, f5, f6, f7, -⟩ := run_fits g hr h a
  rw [Par.Form, if_pos p]
  refine ⟨p1 ▸ f1, ?_, fun L l i hi => ?_, f6.trans (if_pos p), by rw [← show (runPlan x.c.R j r _).gW = _ from if_pos p]; exact f7⟩
  · show x.c.R.WordP r (kept o x (r + 2)).word
    by_cases b : r ≤ 1
    · rw [p4 b]
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · exact g.words.1
      · exact g.words.2
    · rw [ec]; unfold E2E.Hon.com; dsimp only; rw [(gf_hist g hr).1, if_neg (not_not_intro p), if_neg b]
      split
      · next c => exact ⟨c, by rw [wpubs_len, (JPf.Pk.task_eq p g.ok).2.2.2.1]⟩
      · split
        · next c => exact ⟨c, SF.ltab ..⟩
        · show r ∉ _; simp; omega
  · have := (f5 i).1
    unfold runPlan at this; dsimp only at this
    rw [l, p2] at this; dsimp only at this
    rwa [on, if_pos hi] at this
end
theorem gf_post (g : Ctx o x) : post x.c.R (19 - 19) = (.spread, 3840, 65536) ∧ post x.c.R (20 - 19) = (.echo, x.c.lens) := by
  obtain ⟨-, kb, -, -, k, -⟩ := g.par
  unfold post; rw [kb, k]; exact ⟨rfl, rfl⟩
theorem gf_lens (g : Ctx o x) : (x.c.lens.1 < 2 ^ 32 ∧ x.c.lens.2 < 2 ^ 32) ∧ x.c.lens.1 ≤ 2 ^ 15 ∧ x.c.lens.2 ≤ 2 ^ 15 := by
  have f := g.ok.f_pos; have f' := g.ok.f_le
  have k : ∀ m, m ≤ 65536 → MM.Share.groups x.c.R.f m ≤ 2 ^ 15 := fun m hm =>
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).2 (show m + x.c.R.f < 32769 * (x.c.R.f + 1) by omega))
  have a : x.c.lens.1 ≤ 2 ^ 15 := k 3840 (by omega)
  have b : x.c.lens.2 ≤ 2 ^ 15 := k 65536 (by omega)
  omega
theorem gf_got (g : Ctx o x) (h : n = 19 ∨ n = 20) (a : j ∈ x.c.R.S) : x.got o n j = (⟨⟨postCom x.c.R.S (post x.c.R (n - 19)) fun i => (x.text o n i).m,
    postPrv x.c.R.S x.c.R.f (post x.c.R (n - 19)) (fun i => (x.text o n i).m) j⟩, fun i => (x.text o n i).tag j⟩, sums o x n j, (x.got o n j).2.2) := by
  obtain ⟨q, -, -, -, -, e, s, d, -⟩ := g.par
  have hi : Hears x.c.R n j := by rw [g.hears, g.speaks, if_pos (by omega)]; exact a
  have nr : ¬ n - 2 < 17 := by omega
  refine Prod.ext ?_ rfl
  show RReply.mk ⟨comOut .., prvOf ..⟩ (tagsOf _ _ _ _ _) = _
  unfold comOut comIn prvOf tagsOf
  simp only [q, e, s, d, hi, nr, false_and, if_false, if_true, not_true_eq_false, show n - 2 - 17 = n - 19 by omega]
theorem gf_text (g : Ctx o x) (h : n = 19 ∨ n = 20) (r : Read o x n) : (∀ i, i ∉ x.c.R.S → x.text o n i = {}) ∧
    ∀ i ∈ x.c.R.S, (postForm x.c.R.S (post x.c.R (n - 19)) i).Fits (x.text o n i) := by
  have sp : ∀ i, Speaks x.c.R n i ↔ i ∈ x.c.R.S := fun i => by rw [g.speaks, if_pos (by omega)]
  refine ⟨fun i hi => r.mute i fun z => hi ((sp i).1 z), fun i hi => ?_⟩
  have := r.fit i ((sp i).2 hi)
  rwa [g.form (by omega), Lot.form, if_neg (by omega)] at this
theorem post_parts (g : Ctx o x) (h : n = 19 ∨ n = 20) (a : j ∈ x.c.R.S) : let y := (x.got o n j).1; let e := fun i => (x.text o n i).m.ent
    y.x.com = ⟨.nil, fun i => if n = 20 ∧ i ∈ x.c.R.S then e i else .nil, .none, []⟩ ∧
    (y.x.prv.sym = fun i => if n = 19 ∧ i ∈ x.c.R.S ∧ i ≠ j then syms x.c.R.f (e i) j else .nil) ∧ y.tags = fun i => (x.text o n i).tag j := by
  intro y e
  rw [show y = _ from congrArg (·.1) (gf_got g h a)]
  rcases h with rfl | rfl
  · rw [(gf_post g).1]
    exact ⟨by simp [postCom], by simp [postPrv, e], rfl⟩
  · rw [(gf_post g).2]
    exact ⟨by simp [postCom, e], by simp [postPrv], rfl⟩
theorem post_len (g : Ctx o x) (a : j ∈ x.c.R.S) : (Read o x 19 → (x.text o 19 j).m.ent.Len (3840, 65536)) ∧
    (Read o x 20 → (x.text o 20 j).m.ent.Len x.c.lens) := ⟨fun h => by have := ((gf_text g (.inl rfl) h).2 j a).2.2.2.1; rwa [(gf_post g).1] at this,
    fun h => by have := ((gf_text g (.inr rfl) h).2 j a).2.2.2.1; rwa [(gf_post g).2] at this⟩
theorem spread_fits (g : Ctx o x) (h : Read o x 19) (a : j ∈ x.c.R.S) : Hon.Small (x.c.spread j) ∧ (x.c.spread j).Fits (x.got o 19 j) := by
  have z : 0 < 2 ^ 32 := by decide
  refine ⟨⟨z, z, z, z, z, z, fun j => ⟨⟨z, z⟩, ⟨z, z⟩, ⟨z, z⟩, on_lt (gf_lens g).1 j⟩⟩, ?_⟩
  have t := gf_text g (.inl rfl) h
  rw [gf_got g (.inl rfl) a]
  rw [(gf_post g).1] at t ⊢
  refine post_fits t.1 t.2 a (h.sum j) _ rfl rfl rfl (fun i => by simp [Lot.spread]) (fun _ => ⟨rfl, rfl⟩) (fun i => ?_) (fun i => by simp [Lot.spread])
    ⟨rfl, rfl, rfl, ?_⟩
  · simp [Lot.spread, on, Lot.lens]
  · refine Eq.trans ?_ (List.length_map _).symm
    rw [g.listed]; rfl
theorem echo_fits (g : Ctx o x) (h : Read o x 20) (a : j ∈ x.c.R.S) {P : SP} (e : P.hd = x.c.hd ∧ P.i = j) :
    let pl := echoPlan x.c.U P x.c.lens 64 x.c.R.S.length; Hon.Small pl ∧ pl.Fits (x.got o 20 j) := by
  refine ⟨small_echo _ _ (gf_lens g).1 _ _, ?_⟩
  have t := gf_text g (.inr rfl) h
  have eG : (P.at x.c.U).G = x.c.R.S := by
    show (if P.hd.kind = _ then (x.c.U.par P.hd).N else (x.c.U.par P.hd).S) = _
    rw [e.1, g.kind]; rfl
  rw [gf_got g (.inr rfl) a]
  rw [(gf_post g).2] at t ⊢
  refine post_fits t.1 t.2 a (h.sum j) _ rfl rfl rfl (fun i => ?_) (fun _ => ⟨rfl, rfl⟩) (fun i => by simp [echoPlan]) (fun i => ?_) ⟨rfl, rfl, rfl, ?_⟩
  · simp [echoPlan, eG, on]
  · simp [echoPlan, eG, e.2]
  · refine Eq.trans ?_ (List.length_map _).symm
    rw [g.listed]; rfl
/-- A tag in a reply, and the value under it. -/
theorem tag_parts (g : Ctx o x) (h : Read o x n) (a : x.c.Tags n j i) : let v := under o x n i j
    (x.got o n i).1.tags j = (x.text o n j).tag i ∧ Octs 32 ((x.text o n j).tag i) ∧ v.p.length ≤ 2 ^ 15 ∧ v.q.length ≤ 2 ^ 15 ∧
    v = if n = 19 then syms x.c.R.f (x.text o n j).m.ent i else (x.text o n j).m.ent := by
  intro v
  obtain ⟨-, -, p, -, -, -, -, -, -, -, -, sub⟩ := g.par
  have hn : n = 3 ∨ n = 11 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 := by rcases a.2.2 with z | z <;> have := z.1 <;> simp at this <;> omega
  have s : Speaks x.c.R n j := by
    rw [g.speaks]
    rcases a.2.2 with z | z <;> have := z.1 <;> simp at this
    · rw [if_neg (by omega)]; exact z.2
    · rw [if_pos (by omega)]; exact z.2
  have hi : Hears x.c.R n i := by rw [g.hears, g.speaks]; split; exact a.1; exact sub a.1
  have ft := h.fit j s
  refine ⟨if_pos hi, (tag_octs ft.2.2.2.2.2.2.2.2.2.1 ft.2.2.2.2.2.2.2.2.2.2 i).1 ((g.to (by omega) s).2 a), ?_⟩
  have l := (gf_lens g).2
  by_cases b : n ≤ 18
  · obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
    have m : j ∈ x.c.R.places := speaks_place s
    obtain ⟨-, p2, -, -, -, p6, -⟩ := run_parts g (r := r) (by omega) hi
    have le := ft.2.2.2.1
    rw [formAt, if_pos (by rw [g.par.2.2.2.2.2.1]; omega), Nat.add_sub_cancel] at le
    unfold runForm at le; dsimp only at le
    have e : v = (kept o x (r + 2)).ents j := (if_neg (by omega)).trans (congrFun p2 j)
    rw [if_neg (by omega), e, p6]
    rw [Par.lst, if_pos p] at le ⊢
    rcases (by omega : r = 1 ∨ r = 9 ∨ r = 15 ∨ r = 16) with rfl | rfl | rfl | rfl <;>
      simp only [Par.lstP, Nat.reduceEqDiff, if_true, if_false, or_self, on, m] at le ⊢ <;> rw [le.1, le.2]
    all_goals (try split) <;> exact ⟨by decide, by decide, trivial⟩
  · have m : j ∈ x.c.R.S := by rw [g.speaks, if_pos (by omega)] at s; exact s
    obtain ⟨p1, p2, -⟩ := post_parts g (n := n) (by omega) a.1
    rcases (by omega : n = 19 ∨ n = 20) with rfl | rfl
    · have e : v = syms x.c.R.f (x.text o 19 j).m.ent i := (congrFun p2 j).trans (if_pos ⟨rfl, m, a.2.1⟩)
      have le := (post_len g m).1 h
      refine ⟨?_, ?_, e⟩ <;> rw [e] <;> simp only [syms, SF.ltab, le.1, le.2]
      · exact l.1
      · exact l.2
    · have e : v = (x.text o 20 j).m.ent := (congrArg (·.ents j) p1).trans (if_pos ⟨rfl, m⟩)
      have le := (post_len g m).2 h
      exact ⟨by rw [e, le.1]; exact l.1, by rw [e, le.2]; exact l.2, e⟩
end Threshold.Moulin.Out.G
