import Frm.MacSumShift
namespace Frm.Mac.Vs
open Skel Skel.Prog Skel.Dist Classical Lean.Grind Frm.Lss Frm.Sum
open Comp (E_call)
variable {Pt K Pb L X O A C σ : Type} [CommRing K] [Mod K X] [Mod K O] {lam N : Nat} {B : BoxPar Pt X O}

noncomputable def vN (B : BoxPar Pt X O) : BSt Pt Pb L X O → Ad.VN Pt L X O → SP Pt Pb X (Ad.VD Pt L X O × BSt Pt Pb L X O) :=
  (Ad.vbox B).net
abbrev IS (Pt Pb L X O σ : Type) (lam : Nat) := (Nat × Be Pt X lam) × (BSt Pt Pb L X O × σ)
variable (a0 : Al Pt K) (st : SS σ Pt Pb X) (ad : Step σ A C)
noncomputable def ideal (B : BoxPar Pt X O) : Step (IS Pt Pb L X O σ lam) (BH Pt L X O ⊕ AQ Pt L X O A lam) (BB Pb O ⊕ AC Pt K L X O C lam) :=
  simSys (step B.cor a0 A C) (wrap (bxH B) st) (onAdv (vN B) st ad)
theorem E_vlog (b : BSt Pt Pb L X O) (z G) : ((vlog (A := A) (C := C)).run (onAdv (vN B) st ad) (b, z)).E G = G (names b, (b, z)) := by
  simp only [vlog, Prog.run, onAdv, wrap, vN, Ad.vbox, E_bind, E_map, E_pure]; rfl
theorem E_vlook (b : BSt Pt Pb L X O) (r z G) : ((vlook (A := A) (C := C) r).run (onAdv (vN B) st ad) (b, z)).E G =
    G (if Ad.All B.cor b.log r then some (r.fn (b.c.val B.x0)) else none, (b, z)) := by
  simp only [vlook, Prog.run, onAdv, wrap, vN, Ad.vbox, E_bind, E_map, E_pure]
theorem vN_allow (b : BSt Pt Pb L X O) (i r) : vN B b (.allow i r) = if b.Asked i r ∧ Ad.All B.cor b.log r then
    .ret (.bit true, { b with allowed := (i, r) :: b.allowed }) else .ret (.bit false, b) := rfl

def Rel' (K : Type) [CommRing K] [Mod K X] [Mod K O] (B : BoxPar Pt X O) (N : Nat) (u : Be Pt X lam) (p : FS Pt Pb L X O σ)
    (x : IS Pt Pb L X O σ lam) : Prop :=
  x.1 = (p.1, u) ∧ x.2.2 = p.2.2.2 ∧ x.2.1.c = p.2.2.1.c ∧ x.2.1.log = p.2.2.1.log ∧ Good K B.cor N p.2.2.1 ∧
    (∀ i r, lookup (p.2.1 i) r = if (i, r) ∈ x.2.1.allowed then some (r.fn (x.2.1.c.val B.x0)) else none) ∧
    ∀ i r, (i, r) ∈ x.2.1.allowed → x.2.1.Asked i r
def bad (B : BoxPar Pt X O) (a : Al Pt K) (x : IS Pt Pb L X O σ lam) : BH Pt L X O ⊕ AQ Pt L X O A lam → Prop
  | .inr (.inl (.inl q)) => x.1.1 ≠ 0 ∧ q.2.2.1 + Mod.smul (-1 : K) (q.2.1.fn (x.2.1.c.val B.x0)) ≠ 0 ∧
      ∀ t : Fin lam, Mod.smul (a q.1 t) (q.2.2.1 + Mod.smul (-1 : K) (q.2.1.fn (x.2.1.c.val B.x0))) =
        q.2.2.2 t + Mod.smul (-1 : K) (q.2.1.fn fun g => x.1.2 g q.1 t)
  | _ => False

section forms
variable {α : Al Pt K} {p : FS Pt Pb L X O σ} {u : Be Pt X lam} {i : Pt} {r : Req Pt L X O} {y : O}
  (h : Logged K B.cor N p.2.2.1.c (i, r, y))
include h
theorem cv_hon {j : Pt} (hj : B.cor j = false) (t) : r.fn (fun g => cv B.cor N α p u g j t) =
    r.fn (fun g => u g j t) + Mod.smul (-α j t) (r.fn (p.2.2.1.c.val B.x0)) := by
  rw [← h.1.lin]
  refine h.1.reads _ _ fun g x => ?_
  obtain ⟨a, b⟩ := h.2.2.2 g x
  cases e : p.2.2.1.c g with
  | none => rw [e] at a; cases a
  | some w => simp only [cv, off, hj, Bool.false_eq_true, false_or, if_neg (Nat.not_le.2 b), e, Cache.val, Option.map_some, Option.getD_some]
theorem look_val (a : Al Pt K) : (low lam r).r.fn ((lift (keyOf B.cor a0 a) (cv B.cor N (keyOf B.cor a0 a) p u) p.2.2.1.c).val (lowB K lam B).x0) =
    shown B.cor a0 u r (r.fn (p.2.2.1.c.val B.x0)) := by
  have e : ∀ g ∈ r.G, (lift (keyOf B.cor a0 a) (cv B.cor N (keyOf B.cor a0 a) p u) p.2.2.1.c).val (lowB K lam B).x0 g =
      auth (keyOf B.cor a0 a) (cv B.cor N (keyOf B.cor a0 a) p u) g (p.2.2.1.c.val B.x0 g) := fun g x => by
    have := (h.2.2.2 g x).1
    cases e : p.2.2.1.c g with
    | none => rw [e] at this; cases this
    | some w => simp only [Cache.val, lift, e, Option.map_some, Option.getD_some]
  rw [(low_lin h.1).reads _ _ e]
  refine Prod.ext rfl (funext fun j => funext fun t => (h.1.lin _ _ _).trans ?_)
  cases c : B.cor j with
  | false => simp only [shown, c, Bool.false_eq_true, if_false]; rw [cv_hon h c, mac_true]
  | true => simp only [shown, c, if_true, cv, off, true_or, madd_zero, keyOf]
end forms

theorem all_iff {b : BSt Pt Pb L X O} (h : Good K B.cor N b) {i r} (hi : (i, r) ∈ names b) :
    Others B.cor b i r ↔ Ad.All B.cor b.log r := by
  obtain ⟨y, w⟩ := mem_names.1 hi
  refine ⟨fun o => ⟨fun j hj c => ?_, i, (h _ w).2.2.1, (h _ w).2.1⟩, fun a j hj => ?_⟩
  · by_cases e : j = i
    · exact e ▸ ⟨y, w⟩
    · exact mem_names.1 ((o j (List.mem_filter.2 ⟨hj, by simpa using e⟩)).resolve_left (by simp [c]))
  · cases c : B.cor j with
    | true => exact .inl rfl
    | false => exact .inr (mem_names.2 (a.1 j (List.mem_filter.1 hj).1 c))
theorem asked_iff {b : BSt Pt Pb L X O} (h : Good K B.cor N b) (x : Rq Pt L X O lam) :
    AllAsked B.cor (sums lam b) x ↔ x = low lam x.r.lab ∧ Ad.All B.cor b.log x.r.lab := by
  constructor
  · rintro ⟨⟨j, w⟩, a⟩
    obtain ⟨y, w, e⟩ := sums_gate w
    refine ⟨e, fun k hk c => ?_, j, (h _ w).2.2.1, (h _ w).2.1⟩
    obtain ⟨y, w, _⟩ := sums_gate (a k (by rw [e]; exact hk) c); exact ⟨y, w⟩
  · rintro ⟨e, a, j, hj, c⟩
    have m : ∀ k ∈ x.r.lab.W, B.cor k = false → (k, x) ∈ sums lam b := fun k hk c => by
      obtain ⟨y, w⟩ := a k hk c; rw [e]; exact List.mem_map.2 ⟨_, w, rfl⟩
    exact ⟨⟨j, m j hj c⟩, fun k hk => m k (by rw [e] at hk; exact hk)⟩

theorem read_supp {st : SS σ Pt Pb X} {c : Cache Pb X} {i g s r} (h : ((read1 c i g).run st s).Supp r) : Ext c r.1.2 :=
  supp_of_E (fun r : (Option Pb × Cache Pb X) × σ => Ext c r.1.2) (read_all st c i g s _ fun _ _ _ e _ => le_of_eq' (if_pos e)) h
theorem readAll_supp {st : SS σ Pt Pb X} {c : Cache Pb X} {i l s r} (h : ((readAll i l c).run st s).Supp r) :
    Ext c r.1.2 ∧ (r.1.1 = true → ∀ g ∈ l, (r.1.2 g).isSome) :=
  supp_of_E (fun r : (Bool × Cache Pb X) × σ => Ext c r.1.2 ∧ (r.1.1 = true → ∀ g ∈ l, (r.1.2 g).isSome))
    (readAll_all st i l c s _ fun _ _ _ e w => le_of_eq' (if_pos ⟨e, w⟩)) h
theorem hyb_step (hL : Linear K B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) (a : Al Pt K) (u : Be Pt X lam) (p : FS Pt Pb L X O σ)
    (x : IS Pt Pb L X O σ lam) (q) (h : Rel' K B N u p x) (hb : ¬ bad B a x q) (f : _ × FS Pt Pb L X O σ → Rat)
    (f' : _ × IS Pt Pb L X O σ lam → Rat) (hf : ∀ o t t', Rel' K B N u t t' → f (o, t) ≤ f' (o, t')) :
    (flat B (keyOf B.cor a0 a) st ad (cv B.cor N (keyOf B.cor a0 a) p u) p q).E f ≤ (ideal a0 st ad B x q).E f' := by
  obtain ⟨m, got, ⟨c, lg, al⟩, z⟩ := p
  obtain ⟨s, ⟨c', lg', al'⟩, z'⟩ := x
  obtain ⟨e1, e2, e3, e4, hg, e5, e6⟩ := h
  simp only at e1 e2 e3 e4 hg e5 e6
  subst e1 e2 e3 e4
  have same : ∀ m, Rel' K B N u (m, got, ⟨c', lg', al⟩, z') ((m, u), ⟨c', lg', al'⟩, z') := fun _ => ⟨rfl, rfl, rfl, rfl, hg, e5, e6⟩
  have grow : ∀ (c'' : Cache Pb X) lg'' (z'' : σ), Ext c' c'' → lg' ⊆ lg'' → (∀ y ∈ lg'', y ∈ lg' ∨ Logged K B.cor N c'' y) →
      Rel' K B N u (m, got, ⟨c'', lg'', al⟩, z'') ((m, u), ⟨c'', lg'', al'⟩, z'') := fun c'' lg'' z'' e sub nw => by
    refine ⟨rfl, rfl, rfl, rfl, fun y w => (nw y w).elim (hg.ext e y) id, fun i r' => (e5 i r').trans ?_,
      fun i r' w => let ⟨y, v⟩ := e6 i r' w; ⟨y, sub v⟩⟩
    by_cases w : (i, r') ∈ al'
    · obtain ⟨y, v⟩ := e6 i r' w
      simp only [w, if_true]; exact congrArg some ((hg _ v).1.reads _ _ fun k n => (e.val _ ((hg _ v).2.2.2 k n).1).symm)
    · simp only [w, if_false]
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | (q | j) | (((_ | ⟨i, r⟩) | _ | x) | a') | _
  · simp only [flat, ideal, simSys, two, wrap, bxH_info, E_map, E_run_map]
    exact E_mono_supp fun r hr => hf _ _ _ (grow _ _ _ (read_supp hr) (fun _ w => w) fun _ w => .inl w)
  · simp only [flat, ideal, simSys, two, wrap, bxH_opn, E_map]
    split
    · rename_i ok
      simp only [E_run_map]
      refine E_mono_supp fun y hr => hf _ _ _ (grow _ _ _ (readAll_supp hr).1 (fun _ w => by split <;> simp [w]) fun v w => ?_)
      split at w
      · rename_i e
        rcases List.mem_cons.1 w with rfl | w
        · exact .inr ⟨hL _ _ ok.2.2.2, ok.1, ok.2.1, fun g n => ⟨(readAll_supp hr).2 e g n, hN _ _ ok.2.2.2 g n⟩⟩
        · exact .inl w
      · exact .inl w
    · simp only [Prog.run, E_pure]; exact hf _ _ _ (same _)
  · simp only [flat, ideal, simSys, two, wrap, bxH_get, E_map, Prog.run, E_pure, e5]; exact hf _ _ _ (same _)
  · simp only [flat, ideal, simSys, two, wrap, step, E_map]
    by_cases hm : m = 0
    · simp only [hm, if_true, E_run_fail, E_zero_dist]; exact Rat.le_refl
    simp only [hm, if_false, E_run_bind, E_vlog, E_vlook]
    have nm : names (⟨c', lg', al'⟩ : BSt Pt Pb L X O) = names ⟨c', lg', al⟩ := rfl
    have key : (((q.1, q.2.1) ∈ names (⟨c', lg', al⟩ : BSt Pt Pb L X O) ∧ Tst (keyOf B.cor a0 a) (cv B.cor N (keyOf B.cor a0 a)
          ((m, got, ⟨c', lg', al⟩, z') : FS Pt Pb L X O σ) u) q) ∧ Others B.cor (⟨c', lg', al⟩ : BSt Pt Pb L X O) q.1 q.2.1) ↔
        ((q.1, q.2.1) ∈ names (⟨c', lg', al⟩ : BSt Pt Pb L X O) ∧ (if Ad.All B.cor lg' q.2.1 then some (q.2.1.fn (c'.val B.x0)) else none) =
          some q.2.2.1 ∧ ∀ t, q.2.2.2 t = q.2.1.fn fun g => u g q.1 t) := by
      rw [and_assoc]
      refine and_congr_right fun hi => ?_
      obtain ⟨y, w⟩ := mem_names.1 hi
      have lg := hg _ w
      have ka : keyOf B.cor a0 a q.1 = a q.1 := by simp only [keyOf, show B.cor q.1 = false from lg.2.1, Bool.false_eq_true, if_false]
      have tst : Tst (keyOf B.cor a0 a) (cv B.cor N (keyOf B.cor a0 a) ((m, got, ⟨c', lg', al⟩, z') : FS Pt Pb L X O σ) u) q ↔
          ∀ t : Fin lam, q.2.2.2 t = (q.2.1.fn fun g => u g q.1 t) + Mod.smul (-a q.1 t) (q.2.1.fn (c'.val B.x0)) +
            Mod.smul (a q.1 t) q.2.2.1 := forall_congr' fun t => by
        rw [cv_hon (p := ((m, got, ⟨c', lg', al⟩, z') : FS Pt Pb L X O σ)) lg lg.2.1, ka]
      rw [tst, all_iff hg hi]
      constructor
      · rintro ⟨v, al⟩
        have ey : q.2.2.1 = q.2.1.fn (c'.val B.x0) := Classical.byContradiction fun ne => hb ⟨hm,
          fun e => ne (add_cancel (K := K) (e.trans (add_neg _).symm)), fun t => by
            show _ = q.2.2.2 t + _
            rw [v t, Mod.smul_add, ← Mod.mul_smul, Mod.add_assoc (K := K) (q.2.1.fn _), Mod.add_comm (K := K) (q.2.1.fn _),
              Mod.add_assoc (K := K), add_neg, madd_zero, Mod.add_comm (K := K), show a q.1 t * -1 = -a q.1 t by grind]⟩
        exact ⟨by rw [if_pos al, ey], fun t => by rw [v t, ey, mac_true]⟩
      · rintro ⟨v, w⟩
        by_cases al : Ad.All B.cor lg' q.2.1
        · rw [if_pos al] at v; exact ⟨fun t => by rw [← Option.some.inj v, mac_true, w t], al⟩
        · rw [if_neg al] at v; cases v
    simp only [key, nm]
    by_cases ok : (q.1, q.2.1) ∈ names (⟨c', lg', al⟩ : BSt Pt Pb L X O) ∧
        (if Ad.All B.cor lg' q.2.1 then some (q.2.1.fn (c'.val B.x0)) else none) = some q.2.2.1 ∧ ∀ t, q.2.2.2 t = q.2.1.fn fun g => u g q.1 t
    · rw [if_pos ok, if_pos ok]
      have al : Ad.All B.cor lg' q.2.1 := Classical.byContradiction fun n => by have := ok.2.1; rw [if_neg n] at this; cases this
      have ey : q.2.1.fn (c'.val B.x0) = q.2.2.1 := by have := ok.2.1; rw [if_pos al] at this; exact Option.some.inj this
      have as : (⟨c', lg', al'⟩ : BSt Pt Pb L X O).Asked q.1 q.2.1 := mem_names.1 ok.1
      simp only [Prog.run, onAdv, wrap, vN_allow, if_pos (And.intro as al), E_bind, E_map, E_pure]
      refine hf _ _ _ ⟨rfl, rfl, rfl, rfl, hg, fun j r' => ?_, fun j r' w => ?_⟩
      · by_cases e : j = q.1
        · subst e; simp only [put_self]
          by_cases e' : q.2.1 = r'
          · subst e'; simp [lookup, ey]
          · have := e5 q.1 r'
            simp only [lookup, List.find?_cons, e', decide_false, List.mem_cons, Prod.mk.injEq, true_and, Ne.symm e', false_or] at this ⊢
            exact this
        · simp only [put_ne _ _ e, e5, List.mem_cons, Prod.mk.injEq, e, false_and, false_or]
      · rcases List.mem_cons.1 w with e | w
        · cases e; exact as
        · exact e6 j r' w
    · rw [if_neg ok, if_neg ok]; simp only [Prog.run, E_pure]; exact hf _ _ _ (same _)
  · simp only [flat, ideal, simSys, two, wrap, step, E_map, Prog.run, E_pure]
    by_cases c : B.cor j = true
    · simp only [c, if_true, keyOf, show (fun g => cv B.cor N (keyOf B.cor a0 a) ((m, got, ⟨c', lg', al⟩, z') : FS Pt Pb L X O σ) u g j) =
        fun g => u g j from funext fun g => funext fun t => by simp only [cv, off, c, true_or, if_true, madd_zero]]
      exact hf _ _ _ (same _)
    · simp only [c, if_false, Bool.false_eq_true]; exact hf _ _ _ (same _)
  · simp only [flat, ideal, simSys, two, wrap, step, E_map, Prog.run, E_pure]; exact hf _ _ _ (same _)
  · simp only [flat, ideal, simSys, two, wrap, step, E_map, Prog.run, E_pure]; exact hf _ _ _ (same _)
  · simp only [flat, ideal, simSys, two, wrap, step, E_map, E_run_map, E_vlog, E_pure, names, List.map_map]; exact hf _ _ _ (same _)
  · simp only [flat, ideal, simSys, two, wrap, step, E_map, E_run_map, E_vlook, E_pure, asked_iff hg]
    by_cases c : x = low lam x.r.lab ∧ Ad.All B.cor lg' x.r.lab
    · obtain ⟨j, hj, k⟩ := c.2.2
      obtain ⟨y, w⟩ := c.2.1 j hj k
      have := look_val (p := ((m, got, ⟨c', lg', al⟩, z') : FS Pt Pb L X O σ)) (u := u) a0 (hg _ w) a
      rw [← c.1] at this
      rw [if_pos c, if_pos c.1, if_pos c.2, this]; exact hf _ _ _ (same _)
    · rw [if_neg c, show (if x = low lam x.r.lab then (if Ad.All B.cor lg' x.r.lab then some (x.r.lab.fn (c'.val B.x0)) else none).map
        (shown B.cor a0 u x.r.lab) else none) = none from by
          by_cases d : x = low lam x.r.lab
          · rw [if_pos d, if_neg fun e => c ⟨d, e⟩]; rfl
          · rw [if_neg d]]
      exact hf _ _ _ (same _)
  · simp only [flat, ideal, simSys, two, wrap, step, E_map, E_run_map, E_onAdvR, E_call]; exact E_mono _ fun r => hf _ _ _ ⟨rfl, rfl, rfl, rfl, hg, e5, e6⟩
  · simp only [flat, ideal, simSys, two, wrap, step, E_map, E_run_map, E_vlog, E_pure]; exact hf _ _ _ (same _)

end Frm.Mac.Vs
