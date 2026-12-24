import Frm.PreDef
import Frm.PreGen
namespace Frm.Pre
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb Pp In X O Out HX HY : Type} {uY : List HY}

section trace
variable {Γ : Prg Pt Pb In Nat X O HX HY} {g : Nat} {p : List Pb} {m : In} {v : Nat → X} {τ : Table HX HY}
theorem ev_prefix {j : Nat} {vs l : List O} (h : ev τ (trace Γ g p m v j vs) = some l) : vs <+: l := by
  induction j generalizing vs with
  | zero => cases h; exact List.prefix_refl _
  | succ j ih =>
    simp only [trace, ev_bind] at h
    cases c : ev τ (Γ.next g p m vs) with
    | none => rw [c] at h; cases h
    | some o =>
      rw [c] at h
      cases o with
      | none => cases h; exact List.prefix_refl _
      | some φ => exact (List.prefix_append vs [φ v]).trans (ih h)
theorem ev_step {d : Nat} (hs : Shape Γ d) {vs l : List O} (h : ev τ (trace Γ g p m v (d - vs.length) vs) = some l) :
    (ev τ (Γ.next g p m vs) = some none ∧ l[vs.length]? = none) ∨ ∃ φ, ev τ (Γ.next g p m vs) = some (some φ) ∧
      l[vs.length]? = some (φ v) ∧ ev τ (trace Γ g p m v (d - (vs ++ [φ v]).length) (vs ++ [φ v])) = some l := by
  cases e : d - vs.length with
  | zero =>
    rw [e] at h; cases h
    exact .inl ⟨by rw [hs.depth _ _ _ _ (by omega)]; rfl, by simp⟩
  | succ j =>
    rw [e] at h
    simp only [trace, ev_bind] at h
    cases c : ev τ (Γ.next g p m vs) with
    | none => rw [c] at h; cases h
    | some o =>
      rw [c] at h
      cases o with
      | none => cases h; exact .inl ⟨rfl, by simp⟩
      | some φ =>
        obtain ⟨t, ht⟩ := ev_prefix (show ev τ (trace Γ g p m v j (vs ++ [φ v])) = some l from h)
        refine .inr ⟨φ, rfl, by rw [← ht]; simp, ?_⟩
        rw [show d - (vs ++ [φ v]).length = j by simp; omega]; exact h
theorem eager (G : Option ((Nat → X) → O) × Table HX HY → Rat) (hG : ∀ o, Std.Stable uY fun τ => G (o, τ)) (j : Nat) (vs : List O) :
    ((Γ.next g p m vs).prog.run (lazy uY) τ).E G =
      ((trace Γ g p m v j vs).prog.run (lazy uY) τ).E fun r => ((Γ.next g p m vs).prog.run (lazy uY) r.2).E G := by
  cases j with
  | zero => exact (E_ret _ _ _ fun r => ((Γ.next g p m vs).prog.run (lazy uY) r.2).E G).symm
  | succ j =>
    simp only [trace, Std.prog_hbind, E_run_bind]
    have k : ∀ r, ((Γ.next g p m vs).prog.run (lazy uY) τ).Supp r → ∀ q : HP HX HY (List O),
        (q.prog.run (lazy uY) r.2).E (fun z => ((Γ.next g p m vs).prog.run (lazy uY) z.2).E G) = G r := fun r hr q => by
      rw [← Std.ghost (hG r.1) q r.2]
      exact Rat.le_antisymm (E_mono_supp fun z hz => by rw [run_ev (ev_ext (Std.run_ext _ hz) (ev_supp _ hr))]; exact Rat.le_refl)
        (E_mono_supp fun z hz => by rw [run_ev (ev_ext (Std.run_ext _ hz) (ev_supp _ hr))]; exact Rat.le_refl)
    exact Rat.le_antisymm (E_mono_supp fun r hr => by rw [k r hr]; exact Rat.le_refl)
      (E_mono_supp fun r hr => by rw [k r hr]; exact Rat.le_refl)
end trace

def left (n : Nat) (u : List Nat) : Nat := ((List.range n).filter (· ∉ u)).length
theorem left_nil (n : Nat) : left n [] = n := by
  unfold left; rw [List.filter_eq_self.2 (by simp), List.length_range]
theorem left_cons {n g : Nat} {u : List Nat} (h : g < n) (hu : g ∉ u) : left n u = left n (g :: u) + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold left at *
    rw [List.range_succ, List.filter_append, List.filter_append, List.length_append, List.length_append]
    by_cases c : g = n
    · subst c
      have : (List.range g).filter (· ∉ g :: u) = (List.range g).filter (· ∉ u) := List.filter_congr fun x hx => by
        have := List.mem_range.1 hx
        simp only [List.mem_cons, not_or, decide_eq_decide]; exact ⟨fun z => z.2, fun z => ⟨by omega, z⟩⟩
      rw [this]; simp [hu]
    · rw [ih (by omega)]
      have : ([n].filter (· ∉ g :: u)).length = ([n].filter (· ∉ u)).length := by
        by_cases e : n ∈ u <;> simp [e, Ne.symm c]
      omega

abbrev LS (Pt Pb Pp In X O HX HY : Type) := ESt Pt Pb In Nat X O × (PSt Pt Pp X × Table HX HY)
abbrev RS (Pt Pb Pp In X O HX HY : Type) := MSt Pt Pb In O × GSt Pt Pp In X HX HY
structure Inv (Γ : Prg Pt Pb In Nat X O HX HY) (F : Two X Pb Pp In Out HX HY) (mk : List Pt → Pp → Pb) (P : Pol Pt) (d n : Nat)
    (l : LS Pt Pb Pp In X O HX HY) (r : RS Pt Pb Pp In X O HX HY) : Prop where
  k : r.2.k = l.2.1.k
  gen : F.gen.Supp l.2.1.k
  τ : r.2.τ = l.2.2
  appr : r.2.appr = l.1.appr
  giv : r.1.given = l.2.1.given
  giv' : r.2.given = l.2.1.given
  handed : r.1.handed = l.2.1.handed
  held : r.1.held = l.1.held
  ws : ∀ g, r.1.ws g = (l.2.1.slot g).map fun z => (z.1, mk z.1 z.2.1)
  slot : ∀ g, r.2.slot g = (l.2.1.slot g).map (·.2)
  supp : ∀ g z, l.2.1.slot g = some z → g < n ∧ (F.pre (F.leaf g l.2.1.k)).Supp z.2
  c0 : ∀ z, l.1.c 0 = some z → z = (F.pub l.2.1.k, l.2.1.k)
  c1 : ∀ g z, l.1.c (g + 1) = some z → ∃ w, l.2.1.slot g = some w ∧ z = (mk w.1 w.2.1, w.2.2)
  hc : ∀ i g, (i, g) ∈ l.1.held → (l.1.c g).isSome
  ph : ∀ g, r.1.ph g = l.1.ph (g, none)
  run : ∀ g m vs, l.1.ph (g, none) = some (m, vs) → P.Signed true l.1.appr m ∧ (l.1.c 0).isSome ∧ (l.1.c (g + 1)).isSome
  fresh : ∀ g, r.1.tr g = none → g ∉ r.2.used ∧ ∀ m vs, l.1.ph (g, none) = some (m, vs) → vs = []
  tr : ∀ g t, r.1.tr g = some t → ∃ m vs w, l.1.ph (g, none) = some (m, vs) ∧ l.2.1.slot g = some w ∧
    ev l.2.2 (trace Γ g [F.pub l.2.1.k, mk w.1 w.2.1] m (two l.2.1.k w.2.2) (d - vs.length) vs) = some t

theorem signed_cons {P : Pol Pt} {l : List (Appr Pt In)} {m : In} (a) (h : P.Signed true l m) : P.Signed true (a :: l) m :=
  let ⟨W, o, g⟩ := h
  ⟨W, o, fun i hi c => (g i hi c).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩

section
variable {Γ : Prg Pt Pb In Nat X O HX HY} {F : Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {P : Pol Pt} {d n : Nat}
  {e : ESt Pt Pb In Nat X O} {s : PSt Pt Pp X} {τ : Table HX HY} {t : MSt Pt Pb In O} {u : GSt Pt Pp In X HX HY}
theorem Inv.table (h : Inv Γ F mk P d n (e, (s, τ)) (t, u)) {τ'} (x : TExt τ τ') : Inv Γ F mk P d n (e, (s, τ')) (t, { u with τ := τ' }) :=
  { h with τ := rfl, tr := fun g a ha => let ⟨m, vs, w, b, c, z⟩ := h.tr g a ha; ⟨m, vs, w, b, c, ev_ext x z⟩ }
theorem keep_old (c : Cache Pb X) (g g' : Nat) (x) (h : (c g').isSome) : c.keep g x g' = c g' := by
  unfold Cache.keep; split
  · rfl
  · next z => exact put_ne _ _ fun e => z (e ▸ h)
theorem keep_cases (c : Cache Pb X) (g g' : Nat) (x) {z} (h : c.keep g x g' = some z) : c g' = some z ∨ (g' = g ∧ z = x) := by
  unfold Cache.keep at h; split at h
  · exact .inl h
  · by_cases e : g' = g
    · subst e; rw [put_self] at h; cases h; exact .inr ⟨rfl, rfl⟩
    · rw [put_ne _ _ e] at h; exact .inl h
theorem Inv.keep (h : Inv Γ F mk P d n (e, (s, τ)) (t, u)) (g : Nat) (x : Pb × X) (h0 : g = 0 → x = (F.pub s.k, s.k))
    (h1 : ∀ g', g = g' + 1 → ∃ w, s.slot g' = some w ∧ x = (mk w.1 w.2.1, w.2.2)) (L : List (Pt × Nat))
    (hL : ∀ y ∈ L, y ∈ e.held ∨ y.2 = g) :
    Inv Γ F mk P d n ({ e with c := e.c.keep g x, held := L }, (s, τ)) ({ t with held := L }, u) :=
  { h with
    held := rfl
    c0 := fun z hz => (keep_cases _ _ _ _ hz).elim (h.c0 z) fun a => a.2.trans (h0 a.1.symm)
    c1 := fun g' z hz => (keep_cases _ _ _ _ hz).elim (h.c1 g' z) fun a => a.2 ▸ h1 g' a.1.symm
    hc := fun i g' hi => (hL _ hi).elim (fun a => by
        show (e.c.keep g x g').isSome; rw [keep_old _ _ _ _ (h.hc i g' a)]; exact h.hc i g' a) fun a => by
        cases (show g' = g from a); exact keep_some _ _ _
    run := fun g' m vs hp => let ⟨a, b, c⟩ := h.run g' m vs hp
      ⟨a, by show (e.c.keep g x 0).isSome; rw [keep_old _ _ _ _ b]; exact b,
        by show (e.c.keep g x (g' + 1)).isSome; rw [keep_old _ _ _ _ c]; exact c⟩ }
theorem keep_val (c : Cache Pb X) (g : Nat) (x) (h : ∀ z, c g = some z → z = x) : c.keep g x g = some x := by
  unfold Cache.keep; split
  · next z => obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 z; rw [hy, h y hy]
  · exact put_self _ _ _
theorem Inv.both (h : Inv Γ F mk P d n (e, (s, τ)) (t, u)) {g : Nat} (h0 : (e.c 0).isSome) (h1 : (e.c (g + 1)).isSome) :
    ∃ w, s.slot g = some w ∧ e.c 0 = some (F.pub s.k, s.k) ∧ e.c (g + 1) = some (mk w.1 w.2.1, w.2.2) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h0
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨w, hw, e1⟩ := h.c1 g b hb
  exact ⟨w, hw, by rw [ha, h.c0 a ha], by rw [hb, e1]⟩
end

end Frm.Pre
