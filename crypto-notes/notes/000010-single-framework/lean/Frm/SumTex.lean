import Frm.SumBase
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Pb In Sl X O HX HY A C : Type} (S : Src Pt Pb X A C) (uY : List HY) (Γ : Prg Pt Pb In Sl X O HX HY)
  (kind : Nat → Kind) (fr : Option (Dist O)) (P : Pol Pt) (x0 : X)
abbrev TS (Pt Pb In Sl X O HX HY σ : Type) := TSt Pt Pb In Sl X O × (σ × Table HX HY)
noncomputable def texA : Step (TS Pt Pb In Sl X O HX HY S.σ) (TI Pt In Sl O HX A) (IC Pt Pb In O HY C) :=
  (steered Γ kind fr P x0 uY S).adv
noncomputable def texH : Step (TS Pt Pb In Sl X O HX HY S.σ) (SH Pt In HX) (SB Pb HY) := (steered Γ kind fr P x0 uY S).hon
noncomputable def after (c : Cache Pb X) (g : Nat) : Option (Pb × X) → Option Pb × Cache Pb X
  | some x => ((c.keep g x g).map (·.1), c.keep g x)
  | none => (none, c)
theorem after_ext (c : Cache Pb X) (g : Nat) (o) : CExt c (after c g o).2 := by
  cases o
  · exact CExt.refl _
  · exact Run.keep_ext _ _ _
theorem after_pub {c : Cache Pb X} {g : Nat} {o p} (h : (after c g o).1 = some p) : ((after c g o).2 g).map (·.1) = some p := by
  cases o
  · cases h
  · exact h
theorem E_rd (c : Cache Pb X) (i : Pt) (g : Nat) (s : S.σ) (τ : Table HX HY) (G) :
    ((inL (read1 c i g)).run (low S uY) (s, τ)).E G = (S.hon s (i, g)).E fun r => G (after c g r.1, (r.2, τ)) := by
  rw [E_lowL, E_read1 S]; exact E_congr _ fun r => by obtain ⟨_ | x, s'⟩ := r <;> rfl
noncomputable def heldE (e : ESt Pt Pb In Sl X O) (i : Pt) (g : Nat) (o : Option (Pb × X)) : ESt Pt Pb In Sl X O :=
  { e with c := (after e.c g o).2, held := if (after e.c g o).1.isSome then (i, g) :: e.held else e.held }
variable (u : TSt Pt Pb In Sl X O) (s : S.σ) (τ : Table HX HY)
theorem texA_net (z) (q : TA Pt In Sl O) (G) : (texA S uY Γ kind fr P x0 (u, z) (.inl q)).E G =
    (((texec Γ kind fr P x0).net u q).run (low S uY) z).E fun r => G (.inl r.1.1, (r.1.2, r.2)) :=
  (E_map _ _ _).trans (E_wrap _ _ _ _ _ _)
theorem texA_low (z) (q : A ⊕ HX) (G) : (texA S uY Γ kind fr P x0 (u, z) (.inr q)).E G =
    (lowA S uY z q).E fun r => G (.inr r.1, (u, r.2)) := E_map _ _ _
theorem lowA_src (a : A) (G) : (lowA S uY (s, τ) (.inl a)).E G = (S.adv s a).E fun r => G (.inl r.1, (r.2, τ)) := E_map _ _ _
theorem lowA_hash (x : HX) (G) : (lowA S uY (s, τ) (.inr x)).E G = (lazy uY τ x).E fun r => G (.inr r.1, (s, r.2)) := E_map _ _ _
theorem tex_appr (z G) : (texA S uY Γ kind fr P x0 (u, z) (.inl .appr)).E G = G (.inl (.appr u.e.appr), (u, z)) :=
  (texA_net ..).trans (E_ret _ _ _ _)
theorem tex_hold (i g G) : (texA S uY Γ kind fr P x0 (u, (s, τ)) (.inl (.hold i g))).E G = (S.hon s (i, g)).E fun r =>
    G (.inl (.pub (after u.e.c g r.1).1), ({ u with e := heldE u.e i g r.1 }, (r.2, τ))) :=
  (texA_net ..).trans ((E_run_map _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_rd ..)))
theorem tex_bind (a m G) : (texA S uY Γ kind fr P x0 (u, (s, τ)) (.inl (.bind a m))).E G = match pubs u.e.c (Γ.G a) with
    | some p => if u.ln a = none ∧ u.e.Ready Γ P a m then ((Γ.next a p m []).prog.run (lazy uY) τ).E fun r =>
        G (.inl (.bit true), ({ u with ln := put u.ln a (some ⟨m, [], true, r.1, none⟩) }, (s, r.2)))
      else G (.inl (.bit false), (u, (s, τ)))
    | none => G (.inl (.bit false), (u, (s, τ))) := by
  rw [texA_net]; simp only [texec]
  cases pubs u.e.c (Γ.G a) with
  | none => exact E_ret _ _ _ _
  | some p =>
    dsimp only; split
    · exact (E_run_map _ _ _ _ _).trans (E_lowR ..)
    · exact E_ret _ _ _ _
theorem tex_opn {a l φ} (hl : u.ln a = some l) (hφ : l.cur = some φ) (z G) :
    (texA S uY Γ kind fr P x0 (u, z) (.inl (.opn a))).E G = (shown kind fr l (φ (u.e.c.val x0))).E fun o =>
      G (.inl (.val o), ({ u with ln := put u.ln a (some { l with seen := o }) }, z)) := by
  rw [texA_net]; simp only [texec, hl, hφ]; exact (E_coin _ _ _ _ _).trans (E_congr _ fun _ => by rw [← hφ]; exact E_ret _ _ _ _)
theorem tex_opn0 {a} (h : ∀ l, u.ln a = some l → l.cur = none) (z G) :
    (texA S uY Γ kind fr P x0 (u, z) (.inl (.opn a))).E G = G (.inl (.val none), (u, z)) := by
  rw [texA_net]; simp only [texec]; split
  · next l e => rw [h l e]; exact E_ret _ _ _ _
  · exact E_ret _ _ _ _
theorem tex_ext {a l φ p} (hl : u.ln a = some l) (hφ : l.cur = some φ) (hp : pubs u.e.c (Γ.G a) = some p) (v G) :
    (texA S uY Γ kind fr P x0 (u, (s, τ)) (.inl (.ext a v))).E G = ((Γ.next a p l.m (vals l.cl ++ [v])).prog.run (lazy uY) τ).E fun r =>
      G (.inl (.bit true), ({ u with ln := put u.ln a (some ⟨l.m, l.cl ++ [(φ, v)], l.ok && decide (φ (u.e.c.val x0) = v), r.1, none⟩) },
        (s, r.2))) := by
  rw [texA_net]; simp only [texec, hl, hφ, hp]; exact (E_run_map _ _ _ _ _).trans (E_lowR ..)
theorem tex_ext0 {a} (h : ∀ l, u.ln a = some l → l.cur = none ∨ pubs u.e.c (Γ.G a) = none) (v z G) :
    (texA S uY Γ kind fr P x0 (u, z) (.inl (.ext a v))).E G = G (.inl (.bit false), (u, z)) := by
  rw [texA_net]; simp only [texec]; split
  · next l p e e' =>
    rcases h l e with c | c
    · rw [c]; exact E_ret _ _ _ _
    · rw [c] at e'; cases e'
  · exact E_ret _ _ _ _
theorem texH_hash (x G) : (texH S uY Γ kind fr P x0 (u, (s, τ)) (.hash x)).E G = (lazy uY τ x).E fun r => G (.y r.1, (u, (s, r.2))) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_lowR S uY ..).trans (E_call _ _ _ _))))
theorem texH_appr (x z G) : (texH S uY Γ kind fr P x0 (u, z) (.approve x)).E G =
    G (.unit, ({ u with e := { u.e with appr := x :: u.e.appr } }, z)) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_ret _ _ _ _))
theorem texH_key (i G) : (texH S uY Γ kind fr P x0 (u, (s, τ)) (.key i)).E G = (S.hon s (i, 0)).E fun r =>
    G (.key (after u.e.c 0 r.1).1, ({ u with e := { u.e with c := (after u.e.c 0 r.1).2 } }, (r.2, τ))) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_rd S uY ..)))
theorem vals_snoc (cl : List (Claim X O)) (φ v) : vals (cl ++ [(φ, v)]) = vals cl ++ [v] := by simp [vals]

theorem shown_dead {l : Line In X O} (h : ¬ l.ok = true) (d : Dist O) (y y' : O) : shown kind (some d) l y = shown kind (some d) l y' := by
  unfold shown; cases kind (l.cl.length + 1) <;> cases l.seen <;> simp only [h, if_false, Bool.false_eq_true]
theorem sim0 {H B σ σ' : Type} {i : Dist σ} {h : Step σ H B} {a : Step σ A C} {i' : Dist σ'} {h' : Step σ' H B} {a' : Step σ' A C}
    (Rel : σ → σ' → Prop)
    (init : ∀ (f : σ → Rat) (f' : σ' → Rat), (∀ s s', Rel s s' → f s ≤ f' s') → (∀ s', 0 ≤ f' s') → i.E f ≤ i'.E f')
    (hon : ∀ s s' q, Rel s s' → ∀ (f : B × σ → Rat) (f' : B × σ' → Rat),
      (∀ a t t', Rel t t' → f (a, t) ≤ f' (a, t')) → (∀ r, 0 ≤ f' r) → (h s q).E f ≤ (h' s' q).E f')
    (adv : ∀ s s' q, Rel s s' → ∀ (f : C × σ → Rat) (f' : C × σ' → Rat),
      (∀ a t t', Rel t t' → f (a, t) ≤ f' (a, t')) → (∀ r, 0 ≤ f' r) → (a s q).E f ≤ (a' s' q).E f') :
    Le 0 ⟨σ, i, h, a⟩ ⟨σ', i', h', a'⟩ := Le.of_sim (R := ⟨σ, i, h, a⟩) (R' := ⟨σ', i', h', a'⟩) Rel init hon adv
noncomputable def lowI : Dist (S.σ × Table HX HY) := (S.par (oracle uY)).init
noncomputable def texI : Dist (TS Pt Pb In Sl X O HX HY S.σ) := (steered Γ kind fr P x0 uY S).init
theorem E_texI (G) : (texI S uY Γ kind fr P x0).E G = (lowI S uY).E fun z => G ({}, z) := E_map _ _ _
theorem steered_eq : steered Γ kind fr P x0 uY S =
    ⟨_, texI S uY Γ kind fr P x0, texH S uY Γ kind fr P x0, texA S uY Γ kind fr P x0⟩ := rfl
theorem steered_plain (hk : ∀ n, 2 ≤ n → kind n ≠ .sum) (d : Dist O) :
    Le 0 (steered Γ kind none P x0 uY S) (steered Γ kind (some d) P x0 uY S) := by
  rw [steered_eq, steered_eq]
  refine sim0 (fun a b => a = b ∧ ∀ s l, a.1.ln s = some l → l.cl = [] → l.ok = true) ?_ ?_ ?_
  · exact fun f f' h _ => le2 (E_texI ..) (E_texI ..) (E_mono _ fun z => h _ _ ⟨rfl, fun _ _ e => nomatch e⟩)
  · rintro ⟨u, s, τ⟩ _ q ⟨rfl, I⟩ f f' h _
    cases q with
    | hash x => rw [texH_hash, texH_hash]; exact E_mono _ fun r => h _ _ _ ⟨rfl, I⟩
    | approve x => rw [texH_appr, texH_appr]; exact h _ _ _ ⟨rfl, I⟩
    | key i => rw [texH_key, texH_key]; exact E_mono _ fun r => h _ _ _ ⟨rfl, I⟩
  · rintro ⟨u, s, τ⟩ _ q ⟨rfl, I⟩ f f' h _
    have up : ∀ a (l : Line In X O), (l.cl = [] → l.ok = true) → ∀ b l', put u.ln a (some l) b = some l' → l'.cl = [] → l'.ok = true :=
      fun a l hl b l' e => by
        by_cases c : b = a
        · rw [c, put_self] at e; cases e; exact hl
        · rw [put_ne _ _ c] at e; exact I b l' e
    rcases q with (_ | ⟨i, g⟩ | ⟨a, m⟩ | a | ⟨a, v⟩) | q
    · rw [tex_appr, tex_appr]; exact h _ _ _ ⟨rfl, I⟩
    · rw [tex_hold, tex_hold]; exact E_mono _ fun r => h _ _ _ ⟨rfl, I⟩
    · rw [tex_bind, tex_bind]; split
      · split
        · exact E_mono _ fun r => h _ _ _ ⟨rfl, up _ _ fun _ => rfl⟩
        · exact h _ _ _ ⟨rfl, I⟩
      · exact h _ _ _ ⟨rfl, I⟩
    · by_cases c : ∃ l φ, u.ln a = some l ∧ l.cur = some φ
      · obtain ⟨l, φ, hl, hφ⟩ := c
        rw [tex_opn (hl := hl) (hφ := hφ), tex_opn (hl := hl) (hφ := hφ)]
        have : shown kind none l (φ (u.e.c.val x0)) = shown kind (some d) l (φ (u.e.c.val x0)) := by
          unfold shown; split
          · rfl
          · rfl
          · next k =>
            cases l.seen with
            | some y => rfl
            | none =>
              have : l.ok = true := I a l hl (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos fun z => hk _ (by omega) k))
              simp only [this, if_true]
        rw [this]; exact E_mono _ fun r => h _ _ _ ⟨rfl, up _ _ (I a l hl)⟩
      · have c' : ∀ l, u.ln a = some l → l.cur = none := fun l e => Option.eq_none_iff_forall_ne_some.2 fun φ z => c ⟨l, φ, e, z⟩
        rw [tex_opn0 (h := c'), tex_opn0 (h := c')]; exact h _ _ _ ⟨rfl, I⟩
    · by_cases c : ∃ l φ p, u.ln a = some l ∧ l.cur = some φ ∧ pubs u.e.c (Γ.G a) = some p
      · obtain ⟨l, φ, p, hl, hφ, hp⟩ := c
        rw [tex_ext (hl := hl) (hφ := hφ) (hp := hp), tex_ext (hl := hl) (hφ := hφ) (hp := hp)]
        exact E_mono _ fun r => h _ _ _ ⟨rfl, up _ _ fun z => by simp at z⟩
      · have c' : ∀ l, u.ln a = some l → l.cur = none ∨ pubs u.e.c (Γ.G a) = none := fun l e => by
          cases x : l.cur with
          | none => exact .inl rfl
          | some φ => exact .inr (Option.eq_none_iff_forall_ne_some.2 fun p z => c ⟨l, φ, p, e, x, z⟩)
        rw [tex_ext0 (h := c'), tex_ext0 (h := c')]; exact h _ _ _ ⟨rfl, I⟩
    · rw [texA_low, texA_low]; exact E_mono _ fun r => h _ _ _ ⟨rfl, I⟩

end Frm.Sum
