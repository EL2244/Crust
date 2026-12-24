import Frm.SumFresh
import Frm.SumTex
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C : Type} {Γ : Prg Pt Pb In Sl X O HX HY} {kind : Nat → Kind} {P : Pol Pt} {x0 : X}
  (S : Src Pt Pb X A C) (uY : List HY)

abbrev ES (Pt Pb In Sl X O HX HY σ : Type) := ESt Pt Pb In Sl X O × (σ × Table HX HY)
noncomputable def idH (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (x0 : X) : Step (ES Pt Pb In Sl X O HX HY S.σ) (SH Pt In HX) (SB Pb HY) :=
  (ideal Γ P x0 uY S).hon
variable (e : ESt Pt Pb In Sl X O) (s : S.σ) (τ : Table HX HY)
theorem idH_hash (x G) : (idH S uY Γ P x0 (e, (s, τ)) (.hash x)).E G = (lazy uY τ x).E fun r => G (.y r.1, (e, (s, r.2))) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_lowR S uY ..).trans (E_call _ _ _ _)))
theorem idH_appr (x z G) : (idH S uY Γ P x0 (e, z) (.approve x)).E G = G (.unit, ({ e with appr := x :: e.appr }, z)) :=
  (E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _)
theorem idH_key (i G) : (idH S uY Γ P x0 (e, (s, τ)) (.key i)).E G = (S.hon s (i, 0)).E fun r =>
    G (.key (after e.c 0 r.1).1, ({ e with c := (after e.c 0 r.1).2 }, (r.2, τ))) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_rd S uY ..))
theorem idl_low (z) (q : A ⊕ HX) (G) : (idl S uY Γ P x0 (e, z) (.inr q)).E G = (lowA S uY z q).E fun r => G (.inr r.1, (e, r.2)) :=
  E_map _ _ _
theorem idl_hold (i g G) : (idl S uY Γ P x0 (e, (s, τ)) (.inl (.hold i g))).E G = (S.hon s (i, g)).E fun r =>
    G (.inl (.pub (after e.c g r.1).1), (heldE e i g r.1, (r.2, τ))) :=
  (idl_net ..).trans ((E_run_map _ _ _ _ _).trans (E_rd ..))
theorem lowA_ext {z} {q : A ⊕ HX} {r} (h : (lowA S uY z q).Supp r) : TExt z.2 r.2.2 := by
  cases q with
  | inl a => obtain ⟨_, _, rfl⟩ := supp_map h; exact TExt.refl _
  | inr x => obtain ⟨_, y, rfl⟩ := supp_map h; exact (Run.lazy_ext y).2
variable {e τ}
theorem FInv.grow (hL : Local Γ) {u t τ'} (h : FInv Γ x0 τ u t e) (x : TExt τ τ') : FInv Γ x0 τ' u t e :=
  ⟨h.c, h.appr, h.held, h.ln, h.pb, h.seen, fun a => (h.line a).mono hL x (CExt.refl _) (fun _ _ z => z) rfl rfl⟩
theorem FInv.put {u t} (h : FInv Γ x0 τ u t e) (a : Sl) (l : Line In X O) (tv ph) (ht : ∀ b, b ≠ a → tv b = t.tv b)
    (hp : ∀ b, b ≠ a → ph (b, none) = e.ph (b, none)) (hl : LineOk Γ x0 τ { t with tv := tv } { e with ph := ph } a (some l)) :
    FInv Γ x0 τ { u with ln := put u.ln a (some l) } { t with ln := put t.ln a (some l), tv := tv } { e with ph := ph } :=
  ⟨h.c, h.appr, h.held, by rw [h.ln], h.pb, h.seen, fun b => by
    by_cases c : b = a
    · subst c; show LineOk _ _ _ _ _ _ (Frm.put u.ln b _ b); rw [put_self]; exact hl
    · show LineOk _ _ _ _ _ _ (Frm.put u.ln a _ b); rw [put_ne _ _ c]
      exact LineOk.mono' (t := t) (e := e) (ht b c) (hp b c) (by rfl) (by rfl) (h.line b)⟩

noncomputable def smT (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (d : Dist O) : FSt Pt Pb In Sl X O → TI Pt In Sl O HX A →
    EP Pt Pb In Sl O HX HY A C (IC Pt Pb In O HY C × FSt Pt Pb In Sl X O) := (simT Γ kind d A C).step

noncomputable def idI (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (x0 : X) : Dist (ES Pt Pb In Sl X O HX HY S.σ) := (ideal Γ P x0 uY S).init
theorem E_idI (G) : (idI S uY Γ P x0).E G = (lowI S uY).E fun z => G ({}, z) := E_map _ _ _
theorem simT_eq (d : Dist O) : (simT Γ kind d A C).on (ideal Γ P x0 uY S) =
    ⟨FSt Pt Pb In Sl X O × ES Pt Pb In Sl X O HX HY S.σ, (idI S uY Γ P x0).map fun z => ({}, z),
     fun s q => (idH S uY Γ P x0 s.2 q).map fun r => (r.1, (s.1, r.2)), wrap (smT Γ kind d) (idl S uY Γ P x0)⟩ := rfl
/-- **Fresh values after a false report are simulated from the ideal execution.** -/
theorem fresh_ideal (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (P : Pol Pt) (h1 : Γ.once = true) (hL : Local Γ) (d : Dist O)
    (x0 : X) (uY : List HY) (S : Src Pt Pb X A C) :
    Realizes 0 (steered Γ kind (some d) P x0 uY S) (simT Γ kind d A C) (ideal Γ P x0 uY S) := by
  have hn : ∀ a m, Γ.name a m = (a, none) := fun a m => by simp [Prg.name, h1]
  unfold Realizes; rw [steered_eq, simT_eq]
  refine sim0 (fun a b => a.2 = b.2.2 ∧ FInv Γ x0 a.2.2 a.1 b.1 b.2.1) ?_ ?_ ?_
  · exact fun f f' h _ => le2 (E_texI ..) ((E_map _ _ _).trans (E_idI ..)) (E_mono _ fun z => h _ _
      ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ x => (nomatch x), fun _ x => (nomatch x), fun _ => rfl⟩)
  · rintro ⟨u, s, τ⟩ ⟨t, e, _⟩ q ⟨rfl, I⟩ f f' h _
    dsimp only at I ⊢; rw [E_map]
    cases q with
    | hash x => rw [texH_hash, idH_hash]; exact E_mono_supp fun r z => h _ _ _ ⟨rfl, I.grow hL (Run.lazy_ext z).2⟩
    | approve x => rw [texH_appr, idH_appr]; exact h _ _ _ ⟨rfl, I.c, congrArg (x :: ·) I.appr, I.held, I.ln, I.pb, I.seen, I.line⟩
    | key i =>
      rw [texH_key, idH_key, I.c]
      exact E_mono _ fun r => h _ _ _ ⟨rfl, rfl, I.appr, I.held, I.ln, fun g p z => map_ext (after_ext _ _ _) (I.pb g p z), I.seen,
        fun a => LineOk.mono hL (e := e) (t := t) (TExt.refl _) (by exact after_ext _ _ _) (fun _ _ z => z) (by rfl) (by rfl) (I.line a)⟩
  · rintro ⟨u, s, τ⟩ ⟨t, e, _⟩ q ⟨rfl, I⟩ f f' h h0
    dsimp only at I ⊢; rw [E_wrap]
    rcases q with (_ | ⟨i, g⟩ | ⟨a, m⟩ | a | ⟨a, v⟩) | q
    · rw [tex_appr, I.appr]; simp only [smT, simT, E_ask, idl_net, exN, exec, E_ret]; exact h _ _ _ ⟨rfl, I⟩
    · rw [tex_hold, I.c]; simp only [smT, simT, E_ask, idl_hold]
      refine E_mono _ fun r => ?_
      have k : ∀ t' : FSt Pt Pb In Sl X O, t'.ln = t.ln → t'.tv = t.tv → (∀ g p, t.c g = some p → t'.c g = some p) →
          (∀ x p, t'.c x = some p → ((after e.c g r.1).2 x).map (·.1) = some p) → ((after e.c g r.1).1.isSome → (t'.c g).isSome) →
          FInv Γ x0 τ { u with e := heldE u.e i g r.1 } t' (heldE e i g r.1) := fun t' a1 a2 a3 a4 a5 =>
        ⟨by simp only [heldE, I.c], I.appr, by simp only [heldE, I.c, I.held], a1.trans I.ln, a4, fun x hx => by
          have old : ∀ y ∈ e.held, (t'.c y.2).isSome := fun y hy => by
            obtain ⟨p, z⟩ := Option.isSome_iff_exists.1 (I.seen y hy); rw [a3 _ _ z]; rfl
          simp only [heldE] at hx; split at hx
          · next c => rcases List.mem_cons.1 hx with rfl | hx
                      · exact a5 c
                      · exact old x hx
          · exact old x hx,
         fun a => LineOk.mono hL (e := e) (t := t) (TExt.refl _) (by exact after_ext _ _ _) a3 (by rw [a2]) (by rfl) (I.line a)⟩
      cases y : (after e.c g r.1).1 with
      | none =>
        rw [E_ret]; exact h _ _ _ ⟨rfl, k t rfl rfl (fun _ _ z => z) (fun x p z => map_ext (after_ext _ _ _) (I.pb x p z)) (by rw [y]; exact fun z => nomatch z)⟩
      | some p =>
        rw [E_ret]
        refine h _ _ _ ⟨rfl, k _ rfl rfl (fun x q z => ?_) (fun x q z => ?_) fun _ => by simp [put_self]⟩
        · by_cases c : x = g
          · subst c; have := (map_ext (after_ext e.c x r.1) (I.pb x q z)).symm.trans (after_pub y); cases this; exact put_self _ _ _
          · exact (put_ne _ _ c).trans z
        · by_cases c : x = g
          · subst c; dsimp only at z; rw [put_self] at z; cases z; exact after_pub y
          · dsimp only at z; rw [put_ne _ _ c] at z; exact map_ext (after_ext _ _ _) (I.pb x q z)
    · rw [tex_bind]; simp only [smT, simT, E_ask, idl_net, exN, exec, hn]
      have rd : u.e.Ready Γ P a m ↔ e.Ready Γ P a m := by unfold ESt.Ready; rw [I.c, I.appr, I.held]
      have fr : u.ln a = none ↔ e.ph (a, none) = none := by
        have := I.line a
        cases y : u.ln a with
        | none => rw [y] at this; exact ⟨fun _ => this, fun _ => rfl⟩
        | some l => rw [y] at this; obtain ⟨_, _, _, _, z, _⟩ := this; exact ⟨fun w => (nomatch w), fun w => absurd w z⟩
      by_cases c : e.ph (a, none) = none ∧ e.Ready Γ P a m
      · obtain ⟨p, W, c1, _, _, j, _, c2⟩ := id c.2
        obtain ⟨p', b1, b2⟩ := pubsP_of I.pb (G := Γ.G a) fun g hg => I.seen _ (c2 g hg)
        obtain rfl : p' = p := Option.some.inj (b2.symm.trans c1)
        rw [I.c, c1, if_pos c]; dsimp only; rw [if_pos ⟨fr.2 c.1, rd.2 c.2⟩]
        simp only [E_ret, b1, E_run_map, idl_hash]
        refine Run.E_hp _ _ fun o τ' z x => h _ _ _ ⟨rfl, (I.grow hL x).put a _ _ _ (fun b w => put_ne _ _ w)
          (fun b w => put_ne _ _ fun y => w (Prod.mk.inj y).1) ⟨p', b1, c1, z, by simp [put_self], fun _ => by simp [put_self, vals]⟩⟩
      · rw [if_neg c]; simp only [E_ret]
        split
        · rw [if_neg fun z => c ⟨fr.1 z.1, rd.1 z.2⟩]; exact h _ _ _ ⟨rfl, I⟩
        · exact h _ _ _ ⟨rfl, I⟩
    · by_cases c : ∃ l φ, u.ln a = some l ∧ l.cur = some φ
      · obtain ⟨l, φ, hl, hφ⟩ := c
        obtain ⟨y, t', e', b1, J, b2, b3, b4⟩ := truth_ok (P := P) S uY h1 I hl hφ s
        rw [tex_opn (hl := hl) (hφ := hφ)]; simp only [smT, simT, I.ln, hl, hφ, E_run_bind, b4, E_coin, E_ret]
        have : shown kind (some d) l (φ (u.e.c.val x0)) = shown kind (some d) l y := by
          by_cases o : l.ok = true
          · rw [(b1 o).1, I.c]
          · exact shown_dead kind o _ _ _
        rw [this]
        refine E_mono _ fun o => h _ _ _ ⟨rfl, ?_⟩
        have := J.put a { l with seen := o } t'.tv e'.ph (fun _ _ => rfl) (fun _ _ => rfl) (by have := J.line a; rw [hl] at this; exact this)
        rw [← hφ]; exact this
      · have c' : ∀ l, u.ln a = some l → l.cur = none := fun l e => Option.eq_none_iff_forall_ne_some.2 fun φ z => c ⟨l, φ, e, z⟩
        rw [tex_opn0 (h := c')]; simp only [smT, simT, I.ln]; split
        · next l y => rw [c' l y, E_ret]; exact h _ _ _ ⟨rfl, I⟩
        · rw [E_ret]; exact h _ _ _ ⟨rfl, I⟩
    · by_cases c : ∃ l φ, u.ln a = some l ∧ l.cur = some φ
      · obtain ⟨l, φ, hl, hφ⟩ := c
        obtain ⟨y, t', e', b1, J, b2, b3, b4⟩ := truth_ok (P := P) S uY h1 I hl hφ s
        have L := J.line a; rw [hl] at L; obtain ⟨p, a1, a2, a3, a4, a5⟩ := L
        rw [tex_ext (hl := hl) (hφ := hφ) (hp := by rw [I.c, ← b2]; exact a2)]
        simp only [smT, simT, I.ln, hl, hφ, b3 ▸ a1, E_run_bind, b4, E_run_map, idl_hash]
        refine Run.E_hp _ _ fun o τ' z x => h _ _ _ ⟨rfl, ?_⟩
        have ok : (l.ok && decide (φ (u.e.c.val x0) = v)) = (l.ok && decide (y = v)) := by
          by_cases o : l.ok = true
          · rw [(b1 o).1, I.c]
          · simp only [Bool.not_eq_true] at o; simp only [o, Bool.false_and]
        rw [ok]
        refine (J.grow hL x).put a _ (Frm.put t'.tv a none) e'.ph (fun b w => put_ne _ _ w) (fun _ _ => rfl)
          ⟨p, a1, a2, by rw [vals_snoc]; exact z, a4, fun w => ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at w
        have := a5 w.1; rw [(b1 w.1).2] at this
        simp only [put_self, vals_snoc, ← w.2]; exact this.1
      · have c' : ∀ l, u.ln a = some l → l.cur = none := fun l e => Option.eq_none_iff_forall_ne_some.2 fun φ z => c ⟨l, φ, e, z⟩
        rw [tex_ext0 (h := fun l y => .inl (c' l y))]; simp only [smT, simT, I.ln]; split
        · next l p y _ => rw [c' l y, E_ret]; exact h _ _ _ ⟨rfl, I⟩
        · rw [E_ret]; exact h _ _ _ ⟨rfl, I⟩
    · rw [texA_low]; simp only [smT, simT, E_ask, idl_low, E_ret]
      exact E_mono_supp fun r z => h _ _ _ ⟨rfl, I.grow hL (lowA_ext S uY z)⟩

end Frm.Sum
