import Model.PB.RaJoin
import Model.PB.Supp
import Model.PB.BaseKeep
namespace E2E.PB.Ra
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast

def Link (k : FKey) (s : VH × SSt) (s' : VH × G2) : Prop := s.1 = s'.1 ∧ LinkS k (Jp s.1) (Pp s.1) s.2 s'.2
theorem passA_iff {a : VA} : passA a ↔ ∃ o cs f, a = .out (.pass o cs f) := by
  cases a with
  | out o => cases o <;> simp [passA, isPass]
  | _ => simp [passA]
theorem jp_cons {h : VH} {q a} (hq : ∀ n i l k s, q ≠ .join n i l k s) (m i) : Jp ((q, a) :: h) m i ↔ Jp h m i := by
  unfold Jp; simp only [joined_cons]
  exact ⟨fun ⟨p, c⟩ => ⟨p, c.resolve_left fun ⟨_, _, d⟩ => hq _ _ _ _ _ d⟩, fun ⟨p, c⟩ => ⟨p, Or.inr c⟩⟩
theorem pp_cons {h : VH} {q a} (hq : ∀ n i y, q ≠ .reply n i y) (m i) : Pp ((q, a) :: h) m i ↔ Pp h m i := by
  unfold Pp; simp only [passed_cons]
  exact ⟨fun ⟨p, c⟩ => ⟨p, c.resolve_left fun ⟨_, _, _, d, _⟩ => hq _ _ _ d⟩, fun ⟨p, c⟩ => ⟨p, Or.inr c⟩⟩

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} {s : SSt}

theorem new_link (B : Base E cap k j h g) (L : LinkS k (Jp h) (Pp h) s g) (R : Par) (ω : Om) : LinkS k (Jp h) (Pp h)
    { s with v := { s.v with kinds := s.v.kinds ++ [R.kind] }, runs := s.runs ++ [(R, ω, .init, none)] }
    { g with s := { g.s with v := { g.s.v with kinds := g.s.v.kinds ++ [R.kind] }, runs := g.s.runs ++ [(R, ω, .init, none)] } } := by
  have pl : h.pars.length = s.runs.length := by rw [← B.pars, List.length_map, L.len]
  refine ⟨L.nk, by simp only [L.kinds], by simp only [List.length_append, L.len], fun m R' ω' u fy hm => ?_, fun m hm => ?_, L.disk⟩
  · by_cases e : m < s.runs.length
    · have hm' : s.runs[m]? = some (R', ω', u, fy) := by rw [← hm]; exact (List.getElem?_append_left e).symm
      obtain ⟨u', fy', a1, a2, a3, a4, a5, a6⟩ := L.run m R' ω' u fy hm'
      have a1' : (g.s.runs ++ [(R, ω, RunSt.init, none)])[m]? = some (R', ω', u', fy') := by
        rw [List.getElem?_append_left (L.len ▸ e), a1]
      have be : bOf k { g with s := { g.s with
          v := { g.s.v with kinds := g.s.v.kinds ++ [R.kind] }, runs := g.s.runs ++ [(R, ω, .init, none)] } } m = bOf k g m := by
        unfold bOf; rw [hid_eq a1, hid_eq a1']; rfl
      exact ⟨u', fy', a1', a2, a3, be ▸ a4, a5, fun i => by rw [be]; exact a6 i⟩
    · have lt := (List.getElem?_eq_some_iff.1 hm).1
      simp only [List.length_append, List.length_singleton] at lt
      obtain rfl : m = s.runs.length := by omega
      simp only [List.getElem?_concat_length, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      have r := L.rest _ (Nat.le_refl _)
      refine ⟨.init, none, by rw [L.len]; exact List.getElem?_concat_length, rfl, fun i J c => (nomatch c), ⟨rfl, fun _ _ c => nomatch c⟩, fun i => ?_,
        fun i => ?_⟩
      · refine ite_of (fun x => ?_) fun _ => congrFun r.1 i
        obtain ⟨_, p, c⟩ := x
        obtain ⟨_, _, _, _, _, _, d, _⟩ := joined_src B.legal c
        have := (List.getElem?_eq_some_iff.1 d).1; omega
      · rw [if_neg fun ⟨cs, c⟩ => by have := B.passRun _ _ _ c; omega]
        exact congrFun r.2 i
  · simp only [List.length_append, List.length_singleton] at hm
    exact L.rest m (by omega)

theorem passed_run (B : Base E cap k j h g) (L : LinkS k (Jp h) (Pp h) s g) {n i cs R} (pr : h.pars[n]? = some R)
    (ps : h.Passed n i cs) : ∃ ω t fx, g.s.runs[n]? = some (R, ω, t, fx) ∧
      s.v.out n i = ((g.s.v.out n i).add ((bOf k g n).at R.cStore i)).add (dOf R ω t (lOf g R n) i) ∧
      s.v.key n i = if n ∈ g.s.lin ∧ Jp h n i then (g.s.v.key n i).plus (hk k).vec R.cOld i else g.s.v.key n i := by
  obtain ⟨ω, t', fx', l1⟩ := run_of B pr
  have lt : n < s.runs.length := by rw [L.len]; exact (List.getElem?_eq_some_iff.1 l1).1
  obtain ⟨⟨R', ω', u, fy⟩, hm⟩ : ∃ z, s.runs[n]? = some z := ⟨_, List.getElem?_eq_getElem lt⟩
  obtain ⟨u', fy', a1, a2, _, _, a5, a6⟩ := L.run n R' ω' u fy hm
  rw [l1] at a1; cases a1
  exact ⟨ω, t', fx', l1, by rw [← dOf_strip _ _ _ a2]; exact (a6 i).trans (if_pos ⟨cs, ps⟩), a5 i⟩

theorem add_low (a : Sec) (R : Par) (ω t l i) : (∀ n, n < pv → (a.add (dOf R ω t l i)).p n = a.p n) ∧ (a.add (dOf R ω t l i)).q = a.q :=
  ⟨fun n hn => by simp only [Sec.add, (dOf_low R ω t l i).1 n hn]; grind,
   funext fun n => by simp only [Sec.add, (dOf_low R ω t l i).2 n]; grind⟩

/-- In a batch, the outputs and the key on the left are the true ones. -/
theorem true_link (B : Base E cap k j h g) (L : LinkS k (Jp h) (Pp h) s g) {n i cs R} (pr : h.pars[n]? = some R)
    (ps : h.Passed n i cs) (kb : R.kind = .batch) : s.v.out n i = g.tout k n i ∧ (s.v.key n i).sec = g.tkey k n i := by
  obtain ⟨ω, t, fx, l1, a1, a2⟩ := passed_run B L pr ps
  have nr : R.kind ≠ .reshare := by rw [kb]; decide
  obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (((B.fix n R ω t fx l1).2.1 nr).2 ⟨i, cs, ps⟩)
  unfold G2.tout G2.tkey
  rw [l1, a1, cStore_kb nr]
  unfold bOf lOf
  by_cases e : n ∈ g.s.lin
  · simp only [e, kb, and_self, if_true]
    have jn := ((B.pass n R ω t _ l1 i cs).1 ps).1
    have hi := ((B.eng n R ω t _ l1).joined i jn).1
    replace hi := keeps_side (B.ok R (List.mem_of_getElem? pr)) hi ((B.pass n R ω t _ l1 i cs).1 ps).2.1
    rw [if_neg nr] at hi
    have := loaded B l1 (by rw [kb]; decide) hi jn
    exact ⟨rfl, by rw [a2, if_pos ⟨e, this.1⟩, (plus_sec this.2 k _ _).1]⟩
  · simp only [e, false_and, if_false]
    exact ⟨by rw [add_at_zero]; exact add_zero' _, by rw [a2, if_neg fun c => e c.1]⟩

theorem form_link (B : Base E cap k j h g) (L : LinkS k (Jp h) (Pp h) s g) {n i w} (hq : Legal E h cap (.form n i w)) :
    form E (s.v.out n i) (s.v.key n i).sec w = g.entry E k n i w := by
  obtain ⟨R, cs, pr, ps, lf⟩ := hq.2.2.2
  have kd : R.kind = .batch ∨ (R.kind = .keygen ∧ w.lin ∧ ∀ o b b', form E o b w = form E o b' w) := by
    cases w with
    | seed => exact Or.inr ⟨lf, rfl, fun o b b' => (form_nokey E o b b').1⟩
    | tz ρ d => exact Or.inr ⟨lf.1, rfl, fun o b b' => (form_nokey E o b b').2.1 ρ d⟩
    | tee V => exact Or.inr ⟨lf.1, rfl, fun o b b' => (form_nokey E o b b').2.2 V⟩
    | load => exact Or.inl lf.1
    | psi => exact Or.inl lf.1.1
    | v => exact Or.inl lf.1
    | chk => exact Or.inl lf.1
    | row => exact Or.inl lf.1
    | key => exact Or.inl lf.1
  by_cases wl : w.lin = true
  · obtain ⟨ω, t, fx, l1, a1, a2⟩ := passed_run B L pr ps
    have nr : R.kind ≠ .reshare := by rcases kd with a | ⟨a, _⟩ <;> rw [a] <;> decide
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (((B.fix n R ω t fx l1).2.1 nr).2 ⟨i, cs, ps⟩)
    have lo := low_of_legal (B.ok R (List.mem_of_getElem? pr)) lf
    unfold G2.entry
    rw [l1, a1, cStore_kb nr, form_low E _ (add_low _ R ω t _ i).1 (add_low _ R ω t _ i).2 w (What.flat_of_lin wl) lo]
    unfold bOf
    by_cases e : n ∈ g.s.lin
    · simp only [e, wl, if_true]
      rw [← form_plus _ _ _ _ _ _ _ _ (What.flat_of_lin wl)]
      rcases kd with a | ⟨_, _, a⟩
      · have jn := ((B.pass n R ω t _ l1 i cs).1 ps).1
        have hi := ((B.eng n R ω t _ l1).joined i jn).1
        replace hi := keeps_side (B.ok R (List.mem_of_getElem? pr)) hi ((B.pass n R ω t _ l1 i cs).1 ps).2.1
        rw [if_neg nr] at hi
        have := loaded B l1 (by rw [a]; decide) hi jn
        rw [a2, if_pos ⟨e, this.1⟩, (plus_sec this.2 k _ _).1]
      · exact a _ _ _
    · simp only [e, wl, if_true, if_false]
      rw [add_at_zero, a2, if_neg fun c => e c.1]
  · obtain ⟨a, b⟩ := true_link B L pr ps (kd.resolve_right fun c => wl c.2.1)
    unfold G2.entry
    simp only [wl, if_false]
    rw [a, b]; rfl

theorem legal_of_mem {h : VH} (hl : AllLegal E cap h) {x : VQ × VA} (m : x ∈ h) : ∃ h', h' <:+ h ∧ Legal E h' cap x.1 := by
  induction h with
  | nil => cases m
  | cons y h ih =>
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨h, List.suffix_cons _ _, hl.1⟩
    · obtain ⟨h', a, b⟩ := ih hl.2 m
      exact ⟨h', a.trans (List.suffix_cons _ _), b⟩
theorem pars_suffix {h h' : VH} (a : h' <:+ h) {n : Nat} {R} (e : h'.pars[n]? = some R) : h.pars[n]? = some R := by
  obtain ⟨u, rfl⟩ := a
  unfold VH.pars at e ⊢
  rw [List.reverse_append, List.filterMap_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
theorem encResp_link (B : Base E cap k j h g) (L : LinkS k (Jp h) (Pp h) s g) {n i I c} (hq : Legal E h cap (.encResp n i I c)) :
    s.v.out n i = g.tout k n i ∧ (s.v.key n i).sec = g.tkey k n i := by
  cases c with
  | encResp u c =>
    obtain ⟨st, L', v, _, _, f, _⟩ := hq.2.2.2
    obtain ⟨h', a, b⟩ := legal_of_mem B.legal f
    obtain ⟨R, cs, pr, ⟨x, o, fi, ps⟩, lf⟩ := b.2.2.2
    exact true_link B L (pars_suffix a pr) ⟨x, o, fi, a.subset ps⟩ lf.1
  | part G L' u =>
    obtain ⟨_, _, _, v, f⟩ := hq.2.2.2
    obtain ⟨h', a, b⟩ := legal_of_mem B.legal f
    obtain ⟨R, cs, pr, ⟨x, o, fi, ps⟩, lf⟩ := b.2.2.2
    exact true_link B L (pars_suffix a pr) ⟨x, o, fi, a.subset ps⟩ lf.1

theorem tab_same {α : Type} {m : Nat} {g g' : Nat → α} (h : ∀ n, n < m → g n = g' n) : tab m g = tab m g' :=
  List.map_congr_left fun n hn => h n (List.mem_range.1 hn)
theorem stored_low (kd : Kind) (a : Sec) (R : Par) (ω t l i) (d : Vec) : stored kd (a.add (dOf R ω t l i)) d = stored kd a d := by
  obtain ⟨p, q⟩ := add_low a R ω t l i
  have e : ∀ n, n < 3968 → (a.add (dOf R ω t l i)).p n = a.p n := fun n hn => p n (by unfold pv; omega)
  unfold stored conved
  rw [q]
  split
  · rw [tab_same e]
  · rw [tab_same (g := fun n => (a.add (dOf R ω t l i)).p n + d.p.getD n 0) (g' := fun n => a.p n + d.p.getD n 0)
      fun n hn => by simp only [e n hn]]

theorem store_link (B : Base E cap k j h g) (L : LinkS k (Jp h) (Pp h) s g) {n i p k' d} (hq : Legal E h cap (.store n i p k' d)) :
    LinkS k (Jp h) (Pp h)
      { s with v := { s.v with disk := upd s.v.disk p (stored (s.v.kinds.getD n .batch) (s.v.out n i) d) } }
      { g with s := storeS g.s n i p d } := by
  obtain ⟨R, cs, pr, ps, ns, ls⟩ := hq.2.2.2
  obtain ⟨ω, t, fx, l1, a1, _⟩ := passed_run B L pr ps
  refine ⟨L.nk, L.kinds, L.len, L.run, L.rest, fun p' => ?_⟩
  have np : p ∉ g.s.disks := fun c => by obtain ⟨m, i', k'', d', a, _⟩ := (B.disks p).1 c; exact ns _ _ _ _ a
  show upd s.v.disk p _ p' = _
  unfold G2.disk storeS
  by_cases e : p' = p
  · subst e
    simp only [upd, if_true, l1, Option.map, Option.getD, L.kinds]
    rw [a1, stored_low]; unfold bOf
    by_cases c : n ∈ g.s.lin
    · simp only [c, if_true, List.mem_cons, true_or]
      rw [hid_eq l1]
      unfold LegalStore at ls
      by_cases kg : R.kind = .keygen
      · refine stored_plus _ _ _ _ k (fun m hm => ?_) (fun m hm => ?_) _ _
        · simp only [hidOf, kg, hidK, hm, if_true]
        · simp only [hidOf, kg, hidK, PB.hk, hm, show m < 3840 by omega, if_true]
      · rw [if_neg kg] at ls
        exact stored_plus _ _ _ _ k (fun m _ => by simp only [hidOf, ls.1]) (fun m _ => by simp only [hidOf, ls.1]) _ _
    · simp only [c, if_false, np, add_at_zero]
  · have : p' ∈ (if n ∈ g.s.lin then p :: g.s.disks else g.s.disks) ↔ p' ∈ g.s.disks := by split <;> simp [e]
    simp only [upd, e, if_false, this]
    exact L.disk p'

theorem step_link (B : Base E cap k j h g) (L : LinkS k (Jp h) (Pp h) s g) {q : VQ} (hq : Legal E h cap q) (τ : Tb)
    (f : VA × SSt → Tb → Rat) (f' : VA × G2 → Tb → Rat)
    (hf : ∀ a t t' τ, LinkS k (Jp ((q, a) :: h)) (Pp ((q, a) :: h)) t t' → f (a, t) τ ≤ f' (a, t') τ) (h0 : ∀ r τ, 0 ≤ f' r τ) :
    ex (core1 E (some k) j s q) τ f ≤ ex (core2 E k j g q) τ f' := by
  have act : ∀ {Jp' Pp' n x d d'}, Cpl (ActRel k Jp' Pp' n x) d d' → (∀ a m i, Jp ((q, a) :: h) m i ↔ Jp' m i) →
      (∀ a m i, (passA a → ∃ i z, x = .reply i z) → (Pp ((q, a) :: h) m i ↔ Pp' m i ∨ (m = n ∧ i = Par.actor x ∧ passA a))) →
      ex (ofD d) τ f ≤ ex (ofD d') τ f' := by
    intro Jp' Pp' n x d d' c a1 a2
    rw [ex_ofD, ex_ofD]
    refine c _ _ (fun r r' e => ?_) fun _ => h0 _ _
    obtain ⟨a, t⟩ := r; obtain ⟨a', t'⟩ := r'
    obtain ⟨rfl, e1, e2⟩ : a = a' ∧ _ := e
    exact hf a t t' τ (e2.congr (a1 a) fun m i => a2 a m i e1)
  cases q with
  | hash x =>
    simp only [core1, core2, ex_map]
    exact ex_mono _ _ fun r _ => hf _ _ _ _ (L.congr (jp_cons (by simp)) (pp_cons (by simp)))
  | new R =>
    simp only [core1, core2, ex_ofD, newRun, Dist.E_map]
    exact Dist.E_mono _ fun ω => hf _ _ _ _ ((new_link B L R ω).congr (jp_cons (by simp)) (pp_cons (by simp)))
  | join n i l kn src =>
    obtain ⟨L', P'⟩ := join_link B L hq
    refine act (act_link E k j L' P' (x := .join i ⟨l, kn, loadKey s src⟩) rfl fun i' J c => ?_) (fun a m i' => ?_) fun a m i' c => ?_
    · cases c; simp [upd2, upd]
    · unfold Jp; simp only [joined_cons]
      constructor
      · rintro ⟨p, ⟨_, _, c⟩ | c⟩
        · cases c; exact Or.inr ⟨rfl, rfl, p, rfl⟩
        · exact Or.inl ⟨p, c⟩
      · rintro (⟨p, c⟩ | ⟨rfl, rfl, p, rfl⟩)
        · exact ⟨p, Or.inr c⟩
        · exact ⟨p, Or.inl ⟨_, _, rfl⟩⟩
    · rw [pp_cons (by simp)]
      exact ⟨Or.inl, fun d => d.resolve_right fun d => by obtain ⟨_, _, e⟩ := c d.2.2; cases e⟩
  | reply n i x =>
    refine act (act_link E k j L (pre_of_base B n) (x := .reply i x) rfl fun _ _ c => nomatch c) (fun a => jp_cons (by simp))
      fun a m i' _ => ?_
    unfold Pp; simp only [passed_cons, passA_iff, Par.actor]
    constructor
    · rintro ⟨cs, ⟨y, o, fi, c, d⟩ | c⟩
      · cases c; exact Or.inr ⟨rfl, rfl, o, cs, fi, d⟩
      · exact Or.inl ⟨cs, c⟩
    · rintro (⟨cs, c⟩ | ⟨rfl, rfl, o, cs, fi, d⟩)
      · exact ⟨cs, Or.inr c⟩
      · exact ⟨cs, Or.inl ⟨x, o, fi, rfl, d⟩⟩
  | fin n i =>
    refine act (act_link E k j L (pre_of_base B n) (x := .fin i) rfl fun _ _ c => nomatch c) (fun a => jp_cons (by simp))
      fun a m i' c => ?_
    rw [pp_cons (by simp)]
    exact ⟨Or.inl, fun d => d.resolve_right fun d => by obtain ⟨_, _, e⟩ := c d.2.2; cases e⟩
  | peek n i l kn =>
    refine act (act_link E k j L (pre_of_base B n) (x := .peek i ⟨l, kn, .nil⟩) rfl fun _ _ c => nomatch c) (fun a => jp_cons (by simp))
      fun a m i' c => ?_
    rw [pp_cons (by simp)]
    exact ⟨Or.inl, fun d => d.resolve_right fun d => by obtain ⟨_, _, e⟩ := c d.2.2; cases e⟩
  | form n i w =>
    simp only [core1, core2, ex_ret, form_link B L hq]
    exact hf _ _ _ _ (L.congr (jp_cons (by simp)) (pp_cons (by simp)))
  | encResp n i I c =>
    simp only [core1, core2, ex_map, (encResp_link B L hq).1, (encResp_link B L hq).2]
    exact ex_mono _ _ fun r _ => hf _ _ _ _ (L.congr (jp_cons (by simp)) (pp_cons (by simp)))
  | store n i p k' d =>
    simp only [core1, core2, ex_ret]
    exact hf _ _ _ _ ((store_link B L hq).congr (jp_cons (by simp)) (pp_cons (by simp)))
  | forge n k' M σ =>
    simp only [core1, core2, ex_map]
    exact ex_mono _ _ fun r _ => hf _ _ _ _ (L.congr (jp_cons (by simp)) (pp_cons (by simp)))
  | guess n p x =>
    simp only [core1, core2, ex_ret, funext L.disk]
    exact hf _ _ _ _ (L.congr (jp_cons (by simp)) (pp_cons (by simp)))

theorem main (E : Env) (cap : Caps) (k : FKey) (j : Nat) {α : Type} (T : Prog VQ VA α) (τ : Tb) :
    val (guarded E cap (core1 E (some k) j)) (won j) T ([], {}) τ ≤ val (guarded E cap (core2 E k j)) (won j) T ([], {}) τ := by
  refine val_le_right _ _ _ _ (fun s => Base E cap k j s.1 s.2) (Link k) (base_keeps E cap k j) (fun _ _ => ind_le_one _)
    (fun _ _ => ind_nonneg _) (fun s s' τ c => by
      show ind (decide (Won j s.1)) ≤ ind (decide (Won j s'.1)); rw [c.1]; exact Rat.le_refl) ?_ T _ _ τ (base_init E cap k j)
    ⟨rfl, rfl, rfl, rfl, fun n _ _ _ _ c => (by simp at c), fun _ _ => ⟨rfl, rfl⟩, fun p => by simp [G2.disk]⟩
  rintro ⟨h, s⟩ ⟨h', g⟩ τ q f f' B ⟨e, L⟩ hf h0
  obtain rfl : h = h' := e
  rw [ex_guarded, ex_guarded]
  split
  · exact step_link B L ‹_› τ _ _ (fun a t t' τ c => hf a _ _ τ ⟨rfl, c⟩) fun _ _ => h0 _ _
  · exact Rat.le_refl

end E2E.PB.Ra
