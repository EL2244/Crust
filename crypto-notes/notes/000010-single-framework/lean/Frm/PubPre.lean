import Frm.DlInv
import Frm.PubPreDef
import Frm.PubInv
namespace Frm.Pub
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std Frm.Pre Frm.Run
variable {Pt Pb Pb' Pp X X' O' In Out HX HY : Type}

section reads
variable (gen : Dist X') (pub : X' → Pb') (D : X' → Dist X') (mk₀ : List Pt → Pb') (n : Nat)
def tru (s : SSt Pt X') : Nat → Option (Pb' × X')
  | 0 => some (pub s.k, s.k)
  | g + 1 => (s.slot g).map fun z => (mk₀ z.1, z.2)
def has (s : SSt Pt X') (i : Pt) : Nat → Prop
  | 0 => i ∈ s.given
  | g + 1 => (g, i) ∈ s.handed
def Good (s : SSt Pt X') (c : Cache Pb' X') : Prop := ∀ g z, c g = some z → tru pub mk₀ s g = some z
theorem E_stdH (s i g G) : (Dl.sH gen pub D mk₀ n s (i, g)).E G = G (if has s i g then tru pub mk₀ s g else none, s) := by
  refine (E_pure _ _).trans ?_
  cases g <;> simp only [has, tru] <;> split <;> simp [*]
variable {pub mk₀}
theorem Good.keep {s c g z} (h : Good pub mk₀ s c) (e : tru pub mk₀ s g = some z) :
    Good pub mk₀ s (c.keep g z) ∧ c.keep g z g = some z := by
  unfold Cache.keep; split
  · next x =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 x
    exact ⟨h, by rw [hy, ← h g y hy, e]⟩
  · refine ⟨fun g' y w => ?_, put_self _ _ _⟩
    unfold put at w; split at w
    · next q => rw [q, e, w]
    · exact h g' y w
theorem readAll_std {s : SSt Pt X'} (i : Pt) (hs : ∀ g, has s i g → (tru pub mk₀ s g).isSome) (l : List Nat) :
    ∀ c, Good pub mk₀ s c → ∃ c', Good pub mk₀ s c' ∧ CExt c c' ∧ ((∀ d ∈ l, has s i d) → ∀ d ∈ l, (c' d).isSome = true) ∧
      ∀ G, ((readAll i l c).run (Dl.sH gen pub D mk₀ n) s).E G = G ((decide (∀ d ∈ l, has s i d), c'), s) := by
  induction l with
  | nil => exact fun c h => ⟨c, h, CExt.refl _, fun _ _ x => (nomatch x), fun G => by simp [readAll, E_ret]⟩
  | cons g l ih =>
    intro c h
    by_cases x : has s i g
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (hs g x)
      obtain ⟨k1, k2⟩ := h.keep hz
      obtain ⟨c', a, b, d, e⟩ := ih _ k1
      refine ⟨c', a, (keep_ext c g z).trans b, fun y d' m => ?_, fun G => ?_⟩
      · rcases List.mem_cons.1 m with rfl | m
        · rw [b _ _ k2]; rfl
        · exact d (fun _ w => y _ (List.mem_cons_of_mem _ w)) d' m
      · unfold readAll; rw [E_run_bind, E_read1, E_stdH, if_pos x, hz]
        simp only [rd, k2, Option.map_some, Option.isSome_some, if_true, e, List.forall_mem_cons, x, true_and]
    · refine ⟨c, h, CExt.refl _, fun y => absurd (y g List.mem_cons_self) x, fun G => ?_⟩
      unfold readAll; rw [E_run_bind, E_read1, E_stdH, if_neg x]
      simp only [rd, Option.isSome_none, Bool.false_eq_true, if_false, E_ret, List.forall_mem_cons, x, false_and, decide_false]
end reads

variable {Z : Par X' O'} {f : Pb' × Option O' → Pb} {pr : X' → X} {gen : Dist X'} {pub : X' → Pb'} {D : X' → Dist X'}
  {mk₀ : List Pt → Pb'} {F : Two X Pb Pp In Out HX HY} {mk' : List Pt → Pp → Pb} {π : Nat → X' → X' → Pp} {back : Pp → O'}
  {key : Pb → Pb'}
structure PR (Z : Par X' O') (pr : X' → X) (gen : Dist X') (pub : X' → Pb') (mk₀ : List Pt → Pb') (π : Nat → X' → X' → Pp)
    (p : PSt Pt Pb' X') (s : SSt Pt X') (t : QSt Pt Pp) (u : Pre.PSt Pt Pp X) : Prop where
  supp : gen.Supp s.k
  k : u.k = pr s.k
  ug : u.given = s.given
  tg : t.given = s.given
  th : t.handed = s.handed
  ts : t.seen = p.seen
  tt : t.taken = p.taken
  us : ∀ g, u.slot g = (s.slot g).map fun z => (z.1, π g s.k z.2, pr z.2)
  ws : ∀ g, t.ws g = (s.slot g).map fun z => (z.1, π g s.k z.2)
  uh : ∀ g i, (g, i) ∈ u.handed ↔ (g, i) ∈ s.handed ∧ (i, g + 1) ∈ p.taken
  hd : ∀ g i, (g, i) ∈ s.handed → ∃ z, s.slot g = some z ∧ i ∈ z.1
  good : Good pub mk₀ s p.c
  seen : ∀ g ∈ p.seen, g ≠ 0 ∧ ∀ d ∈ Z.D g, (p.c d).isSome = true
  tk : ∀ x ∈ p.taken, x.2 ∈ p.seen
variable {p : PSt Pt Pb' X'} {s : SSt Pt X'} {t : QSt Pt Pp} {u : Pre.PSt Pt Pp X}
theorem PR.held (h : PR Z pr gen pub mk₀ π p s t u) (i g) (x : has s i g) : (tru pub mk₀ s g).isSome := by
  cases g with
  | zero => rfl
  | succ g => obtain ⟨z, e, -⟩ := h.hd g i x; simp [tru, e]
theorem PR.grow (h : PR Z pr gen pub mk₀ π p s t u) {c} (g : Good pub mk₀ s c) (e : CExt p.c c) :
    PR Z pr gen pub mk₀ π { p with c := c } s t u :=
  { h with good := g, seen := fun x m => ⟨(h.seen x m).1, fun d w => CExt.some e ((h.seen x m).2 d w)⟩ }
theorem Shows.now (H : Shows Z f pr gen pub D mk₀ F mk' π back key) (x0 : X') {c : Cache Pb' X'} (h : Good pub mk₀ s c) {g z}
    (a : ∀ d ∈ Z.D (g + 1), (c d).isSome = true) (e : s.slot g = some z) :
    (Z.ψ (g + 1)).map (· (c.val x0)) = some (back (π g s.k z.2)) := by
  obtain ⟨φ, x, y⟩ := H.val g
  have v : ∀ d ∈ Z.D (g + 1), ∀ w, tru pub mk₀ s d = some w → c.val x0 d = w.2 := fun d m w k => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (a d m)
    have := h d b hb; rw [k] at this; cases this; simp [Cache.val, hb]
  rw [x, Option.map_some, y s.k _ fun m => v 0 m _ rfl, v _ (H.mem g) (mk₀ z.1, z.2) (by simp [tru, e])]

noncomputable def preA (F : Two X Pb Pp In Out HX HY) (mk' : List Pt → Pp → Pb) (n : Nat) :
    Step (Pre.PSt Pt Pp X) (SA Pt) (SC Pb Pp) := (preSrc F mk' n).adv
noncomputable def simQ (G : Nat → List Nat) (back : Pp → O') (key : Pb → Pb') : QSt Pt Pp → PN Pt ⊕ SA Pt →
    Prog (SA Pt) (SC Pb Pp) ((Option O' ⊕ (Pb' ⊕ Bool)) × QSt Pt Pp) := (simShown G back key).step
theorem PR.hand (h : PR Z pr gen pub mk₀ π p s t u) (n g i G) (y : (g, i) ∈ s.handed ∨ (∃ w, t.ws g = some w ∧ i ∈ w.1)) :
    (((call (SA.hand g i)).map fun _ => ()).run (preA F mk' n) u).E G = G ((), { u with handed := (g, i) :: u.handed }) := by
  have : ∃ z, u.slot g = some z ∧ i ∈ z.1 := by
    rcases y with y | ⟨w, a, b⟩
    · obtain ⟨z, a, b⟩ := h.hd g i y; exact ⟨_, by rw [h.us, a]; rfl, b⟩
    · rw [h.ws] at a; obtain ⟨z, c, rfl⟩ := Option.map_eq_some_iff.1 a; exact ⟨_, by rw [h.us, c]; rfl, b⟩
  rw [E_run_map, E_call]; simp only [preA, preSrc, if_pos this, E_pure]

section steps
variable (H : Shows Z f pr gen pub D mk₀ F mk' π back key) (x0 : X') (n : Nat) (h : PR Z pr gen pub mk₀ π p s t u) {α : Type}
abbrev Mono (Z : Par X' O') (pr : X' → X) (gen : Dist X') (pub : X' → Pb') (mk₀ : List Pt → Pb') (π : Nat → X' → X' → Pp)
    (e : α × (PSt Pt Pb' X' × SSt Pt X') → Rat) (e' : α × (QSt Pt Pp × Pre.PSt Pt Pp X) → Rat) : Prop :=
  ∀ a x y, PR Z pr gen pub mk₀ π x.1 x.2 y.1 y.2 → e (a, x) ≤ e' (a, y)
include H h
theorem pre_hon (i g) {e e'} (hf : Mono Z pr gen pub mk₀ π e e') :
    (((shH Z x0 p (i, g)).run (Dl.sH gen pub D mk₀ n) s).E fun r => e (r.1.1.map fun z => (f z.1, pr z.2), (r.1.2, r.2))) ≤
    e' (match g with
      | 0 => if i ∈ u.given then some (F.pub u.k, u.k) else none
      | g + 1 => if (g, i) ∈ u.handed then (u.slot g).map fun z => (mk' z.1 z.2.1, z.2.2) else none, (t, u)) := by
  by_cases c : (Z.ψ g).isSome = true ∧ (i, g) ∉ p.taken
  · have o : shH Z x0 p (i, g) = _ := if_pos c
    rw [o, E_ret]
    cases g with
    | zero => simp [H.zero] at c
    | succ g => dsimp only; rw [if_neg fun y => c.2 ((h.uh g i).1 y).2]; exact hf _ (p, s) (t, u) h
  · have o : shH Z x0 p (i, g) = _ := if_neg c
    rw [o, E_run_map, E_read1, E_stdH]
    by_cases x : has s i g
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (h.held i g x)
      obtain ⟨k1, k2⟩ := h.good.keep hz
      have k := h.grow k1 (keep_ext _ g z)
      have v : (p.c.keep g z).val x0 g = z.2 := by simp [Cache.val, k2]
      simp only [if_pos x, hz, rd, k2, Option.map_some, v]
      cases g with
      | zero =>
        cases hz
        simp only [H.zero, Option.map_none, (H.pk _).1, h.ug, h.k, if_pos (show i ∈ s.given from x)]
        exact hf _ (_, s) (t, u) k
      | succ g =>
        obtain ⟨w, hw, -⟩ := h.hd g i x
        have tk : (i, g + 1) ∈ p.taken := Classical.not_not.1 fun y => c ⟨by obtain ⟨φ, q, -⟩ := H.val g; simp [q], y⟩
        simp only [tru, hw, Option.map_some, Option.some.injEq] at hz; subst hz
        simp only [H.now x0 k1 (k.seen _ (h.tk _ tk)).2 hw, H.pp, if_pos ((h.uh g i).2 ⟨x, tk⟩), h.us, hw, Option.map_some]
        exact hf _ (_, s) (t, u) k
    · simp only [if_neg x, rd, Option.map_none]
      cases g with
      | zero => simp only [h.ug, if_neg (show i ∉ s.given from x)]; exact hf _ (p, s) (t, u) h
      | succ g => simp only [if_neg fun y => x ((h.uh g i).1 y).1]; exact hf _ (p, s) (t, u) h
theorem pre_look (i g) {e e'} (hf : Mono Z pr gen pub mk₀ π e e') :
    (((shN Z x0 p (.look i g)).run (Dl.sH gen pub D mk₀ n) s).E fun r => e (.inl r.1.1, (r.1.2, r.2))) ≤
    ((simQ Z.D back key t (.inl (.look i g))).run (preA F mk' n) u).E fun r => e' (r.1.1, (r.1.2, r.2)) := by
  cases g with
  | zero => simp only [shN, shown, H.zero, simQ, simShown, E_ret]; exact hf _ (p, s) (t, u) h
  | succ g =>
    obtain ⟨φ, x, -⟩ := H.val g
    obtain ⟨c, a, b, d, r⟩ := readAll_std gen D n i (h.held i) (Z.D (g + 1)) p.c h.good
    have hh : ∀ d, t.has i d ↔ has s i d := fun d => by cases d <;> simp [QSt.has, has, h.tg, h.th]
    have k := h.grow a b
    simp only [shN, shown, x, simQ, simShown, E_ret, E_run_map, r, hh]
    by_cases y : ∀ d ∈ Z.D (g + 1), has s i d
    · obtain ⟨w, hw, -⟩ := h.hd g i (y _ (H.mem g))
      have v := H.now x0 a (d y) hw
      rw [x] at v
      simp only [if_pos y, decide_eq_true y, if_true, Option.some.inj v, h.ws, hw, Option.map_some]
      refine hf _ (_, s) (_, u) { k with
        ts := congrArg _ h.ts, seen := fun g' m => ?_, tk := fun z m => List.mem_cons_of_mem _ (h.tk z m) }
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨nofun, d y⟩
      · exact k.seen g' m
    · simp only [if_neg y, decide_eq_false y, Bool.false_eq_true, if_false]; exact hf _ (_, s) (t, u) k
omit H in
theorem pre_take (i g) {e e'} (hf : Mono Z pr gen pub mk₀ π e e') :
    e (.inl none, (if g ∈ p.seen then { p with taken := (i, g) :: p.taken } else p, s)) ≤
    ((simQ Z.D back key t (.inl (.take i g))).run (preA F mk' n) u).E fun r => e' (r.1.1, (r.1.2, r.2)) := by
  cases g with
  | zero =>
    simp only [simQ, simShown, E_ret, if_neg fun y => (h.seen 0 y).1 rfl]; exact hf _ (p, s) (t, u) h
  | succ g =>
    simp only [simQ, simShown, h.ts, h.th]
    by_cases y : g + 1 ∈ p.seen
    · have tk : ∀ z ∈ (i, g + 1) :: p.taken, z.2 ∈ p.seen := fun z m => (List.mem_cons.1 m).elim (· ▸ y) (h.tk z)
      rw [if_pos y, if_pos y, E_run_map]
      by_cases w : (g, i) ∈ s.handed
      · rw [if_pos w, h.hand n g i _ (.inl w)]
        refine hf _ (_, s) (_, _) { h with th := rfl, ts := rfl, tt := congrArg _ h.tt, tk := tk, uh := fun g' j => ?_ }
        simp only [List.mem_cons, h.uh, Prod.mk.injEq]; grind
      · rw [if_neg w, E_ret]
        refine hf _ (_, s) (_, u) { h with th := rfl, ts := rfl, tt := congrArg _ h.tt, tk := tk, uh := fun g' j => ?_ }
        simp only [List.mem_cons, h.uh, Prod.mk.injEq]; grind
    · rw [if_neg y, if_neg y, E_ret]; exact hf _ (p, s) (t, u) h
theorem pre_src (a) {e e'} (hf : Mono Z pr gen pub mk₀ π e e') :
    ((Dl.sA gen pub D mk₀ n s a).E fun r => e (.inr r.1, (p, r.2))) ≤
    ((simQ Z.D back key t (.inr a)).run (preA F mk' n) u).E fun r => e' (r.1.1, (r.1.2, r.2)) := by
  cases a with
  | pub =>
    refine le2 (E_pure _ _) ((E_ask _ _ _ _ _).trans ((E_pure _ _).trans (E_ret _ _ _ _))) ?_
    simp only [h.k, (H.pk _).2]; exact hf _ (p, s) (t, u) h
  | give i =>
    refine le2 (E_pure _ _) ((E_ask _ _ _ _ _).trans ((E_pure _ _).trans (E_ret _ _ _ _))) ?_
    exact hf _ (p, _) (_, _) { h with ug := congrArg _ h.ug, tg := congrArg _ h.tg }
  | new g W =>
    refine le2 rfl (E_ask _ _ _ _ _) ?_
    have m : u.slot g = none ↔ s.slot g = none := by rw [h.us]; simp
    simp only [Dl.sA, stdSrc, preA, preSrc, m]
    split
    · next y =>
      rw [E_map, E_map, h.k, H.slots g _ h.supp, E_map]
      refine E_mono _ fun x => le2 rfl (E_ret _ _ _ _) (hf _ (p, _) (_, _) { h with
        k := rfl, us := fun g' => ?_, ws := fun g' => ?_, hd := fun g' j w => ?_, good := fun g' z w => ?_ })
      · simp only [put]; split
        · next q => subst q; rfl
        · exact h.us g'
      · simp only [put]; split
        · next q => subst q; rfl
        · exact h.ws g'
      · obtain ⟨z, a, b⟩ := h.hd g' j w
        exact ⟨z, (put_ne _ _ fun q => by rw [q, y.2] at a; cases a).trans a, b⟩
      · have a := h.good g' z w
        cases g' with
        | zero => exact a
        | succ g' =>
          simp only [tru] at a ⊢
          rw [put_ne _ _ fun q => by rw [q, y.2] at a; cases a]; exact a
    · rw [E_pure, E_pure]; exact le2 rfl (E_ret _ _ _ _) (hf _ (p, s) (t, u) h)
  | hand g i =>
    have m : (∃ w, t.ws g = some w ∧ i ∈ w.1) ↔ ∃ z, s.slot g = some z ∧ i ∈ z.1 := by
      rw [h.ws]; cases s.slot g <;> simp
    simp only [Dl.sA, stdSrc, simQ, simShown, h.tt]
    by_cases y : ∃ z, s.slot g = some z ∧ i ∈ z.1
    · have hd : ∀ g' j, (g', j) ∈ (g, i) :: s.handed → ∃ z, s.slot g' = some z ∧ j ∈ z.1 := fun g' j w =>
        (List.mem_cons.1 w).elim (fun q => by cases q; exact y) (h.hd g' j)
      rw [if_pos y, if_pos (m.2 y), E_pure, E_run_map]
      by_cases w : (i, g + 1) ∈ p.taken
      · rw [if_pos w, h.hand n g i _ (.inr (m.2 y))]
        refine hf _ (p, _) (_, _) { h with tt := rfl, th := congrArg _ h.th, hd := hd, uh := fun g' j => ?_ }
        simp only [List.mem_cons, h.uh, Prod.mk.injEq]; grind
      · rw [if_neg w, E_ret]
        refine hf _ (p, _) (_, u) { h with tt := rfl, th := congrArg _ h.th, hd := hd, uh := fun g' j => ?_ }
        simp only [List.mem_cons, h.uh, Prod.mk.injEq]; grind
    · rw [if_neg y, if_neg fun z => y (m.1 z), E_pure, E_ret]; exact hf _ (p, s) (t, u) h

end steps

/-- **From an input-free opening to the source with public presignatures**, with no error. -/
theorem shown_pre (H : Shows Z f pr gen pub D mk₀ F mk' π back key) (x0 : X') (n : Nat) :
    Realizes 0 (mapSrc f pr ((shown Z x0).on (stdSrc gen pub D mk₀ n))) (simShown Z.D back key) (preSrc F mk' n) := by
  refine Le.of_sim (fun a b => PR Z pr gen pub mk₀ π a.1 a.2 b.1 b.2) (fun e e' hf _ => ?_) ?_ ?_
  · refine le2 ((E_map _ _ _).trans (E_map (fun k : X' => ({ k := k } : SSt Pt X')) gen _))
      ((E_map _ _ _).trans ((E_map (fun k : X => ({ k := k } : Pre.PSt Pt Pp X)) F.gen _).trans ((H.keys _).trans (E_map _ _ _))))
      (E_mono_supp fun k hk => hf ({}, { k := k }) ({}, { k := pr k })
        ⟨hk, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, by simp, nofun, nofun, nofun, nofun⟩)
  · rintro ⟨p, s⟩ ⟨t, u⟩ ⟨i, g⟩ h e e' hf _
    refine le2 ((E_map _ _ _).trans (E_wrap (shH Z x0) (Dl.sH gen pub D mk₀ n) p s (i, g) _)) ((E_map _ _ _).trans (E_pure _ _)) ?_
    exact pre_hon H x0 n h i g hf
  · rintro ⟨p, s⟩ ⟨t, u⟩ q h e e' hf _
    refine le2 rfl (E_wrap _ _ _ _ _ _) ?_
    rcases q with (⟨i, g⟩ | ⟨i, g⟩) | a
    · exact le2 ((E_map _ _ _).trans (E_wrap (shN Z x0) (Dl.sH gen pub D mk₀ n) p s _ _)) rfl (pre_look H x0 n h i g hf)
    · exact le2 ((E_map _ _ _).trans ((E_wrap (shN Z x0) (Dl.sH gen pub D mk₀ n) p s _ _).trans (E_ret _ _ _ _))) rfl
        (pre_take n h i g hf)
    · exact le2 (E_map _ _ _) rfl (pre_src H n h a hf)

end Frm.Pub
