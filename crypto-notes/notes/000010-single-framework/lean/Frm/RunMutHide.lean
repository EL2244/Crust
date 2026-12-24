import Frm.RunMutDef
namespace Frm.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Unif Arith Frm.Run
set_option linter.unusedSectionVars false
variable {Pt K α : Type} [Lean.Grind.CommRing K] [FinT K]

abbrev E0 (Pt K : Type) := ESt Pt K K Unit K K
abbrev St (Pt K : Type) := E0 Pt K × ((K × K × Bool) × Table Empty Empty)
abbrev Qa (Pt K : Type) := IA Pt K Unit Empty Empty
abbrev Ca (Pt K : Type) := IC Pt K K K Empty Empty
variable (once : Bool) (W : List Pt) (f : K → List K → Option (K → K → K)) (P : Pol Pt)
noncomputable def adv : Step (St Pt K) (Qa Pt K) (Ca Pt K) := (ideal (prog once W f) P 0 [] (probe Pt K)).adv

noncomputable def lo (Pt K : Type) [Lean.Grind.CommRing K] [FinT K] :
    Step ((K × K × Bool) × Table Empty Empty) ((Pt × Nat) ⊕ Empty) (Option (K × K) ⊕ Empty) := ((probe Pt K).par (oracle [])).hon
noncomputable def net (e : E0 Pt K) (q : EA Pt K Unit) : Prog ((Pt × Nat) ⊕ Empty) (Option (K × K) ⊕ Empty) (EC Pt K K K × E0 Pt K) :=
  (exec (prog once W f) P 0).net e q
theorem lo_read (c : Cache K K) (i : Pt) (g s τ G) :
    ((inL (read1 c i g)).run (lo Pt K) (s, τ)).E G = G (rd c g (peek s g).1, ((peek s g).2, τ)) :=
  (E_inL (st := lo Pt K) (s1 := fun s q => .pure (peek s q.2)) (fun s => (s, τ)) (fun _ _ _ => E_map _ _ _) _ s G).trans
    ((E_read1 _ _ _ _ _ _).trans (E_pure _ _))
theorem a_net (e z q G) : (adv once W f P (e, z) (.inl q)).E G =
    ((net once W f P e q).run (lo Pt K) z).E fun r => G (.inl r.1.1, (r.1.2, r.2)) := on_l _ _ _ _ _ _
theorem a_appr (e z G) : (adv once W f P (e, z) (.inl .appr)).E G = G (.inl (.appr e.appr), (e, z)) := by
  rw [a_net]; exact E_ret _ _ _ _
theorem a_hold (e s τ i g G) : (adv once W f P (e, (s, τ)) (.inl (.hold i g))).E G =
    G (.inl (.pub (rd e.c g (peek s g).1).1), (after e i g (peek s g).1, ((peek s g).2, τ))) := by
  rw [a_net]; simp only [net, exec]; rw [E_run_map, lo_read]; rfl
theorem a_bind (e z m G) : (adv once W f P (e, z) (.inl (.bind () m))).E G =
    if e.ph ((prog once W f).name () m) = none ∧ e.Ready (prog once W f) P () m then
      G (.inl (.bit true), ({ e with ph := put e.ph ((prog once W f).name () m) (some (m, [])) }, z)) else G (.inl (.bit false), (e, z)) := by
  rw [a_net]; simp only [net, exec]; split <;> exact E_ret _ _ _ _
/-- The session of m, with the map that opens next. -/
def due (e : E0 Pt K) (m : K) : Option (K × List K × (K → K → K)) :=
  (e.ph ((prog once W f).name () m)).bind fun s => (pubs e.c [1, 2]).bind fun _ => (f s.1 s.2).map fun φ => (s.1, s.2, φ)
theorem a_opn (e z m G) : (adv once W f P (e, z) (.inl (.opn () m))).E G = match due once W f e m with
    | some (m', vs, φ) => G (.inl (.val (some (φ (e.c.val 0 1) (e.c.val 0 2)))),
      ({ e with ph := put e.ph ((prog once W f).name () m) (some (m', vs ++ [φ (e.c.val 0 1) (e.c.val 0 2)])) }, z))
    | none => G (.inl (.val none), (e, z)) := by
  rw [a_net]; simp only [net, exec, due, show (prog once W f).G () = [1, 2] from rfl]
  rcases e.ph ((prog once W f).name () m) with _ | ⟨m', vs⟩ <;> cases pubs e.c [1, 2] <;>
    simp only [prog, HP.prog, inR, E_run_map, E_ret, Option.bind]
  cases f m' vs <;> rfl
theorem due_some {e : E0 Pt K} {m m' vs φ} (h : due once W f e m = some (m', vs, φ)) :
    e.ph ((prog once W f).name () m) = some (m', vs) ∧ (∃ p, pubs e.c [1, 2] = some p) ∧ f m' vs = some φ := by
  unfold due at h
  obtain ⟨s, a, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p, b, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ψ, c, h⟩ := Option.map_eq_some_iff.1 h
  cases h; exact ⟨a, ⟨p, b⟩, c⟩

theorem dead (U : Prog (Qa Pt K) (Ca Pt K) α) (F : α × St Pt K → Rat) (h : ∀ r, r.2.2.1.2.2 = true → F r ≤ 0) :
    ∀ s : St Pt K, s.2.1.2.2 = true → (U.run (adv once W f P) s).E F ≤ 0 := by
  induction U with
  | ret x => intro s d; rw [E_ret]; exact h _ d
  | coin d k ih => intro s y; rw [E_coin]; exact E_le_const _ Rat.le_refl fun b _ => ih b s y
  | ask q k ih =>
    rintro ⟨e, s, τ⟩ y; rw [E_ask]
    rcases q with (_ | ⟨i, g⟩ | ⟨⟨⟩, m⟩ | ⟨⟨⟩, m⟩) | (q | q)
    · rw [a_appr]; exact ih _ _ y
    · rw [a_hold]; refine ih _ _ ?_; rcases g with _ | _ | g; rfl; exact y; exact y
    · rw [a_bind]; split <;> exact ih _ _ y
    · rw [a_opn]; split <;> exact ih _ _ y
    · exact q.elim
    · exact q.elim

def pick (x k : K) (g : Nat) : K := if g = 1 then x else k
/-- The state in which the records hold x and k, for the view e. -/
def mk (e : E0 Pt K) (x k : K) : St Pt K := ({ e with c := fun g => (e.c g).map fun z => (z.1, pick x k g) }, ((x, k, false), []))
theorem pubs_mk (e : E0 Pt K) (x k : K) : pubs (mk e x k).1.c [1, 2] = pubs e.c [1, 2] := by
  simp only [pubs, mk]; cases e.c 1 <;> cases e.c 2 <;> rfl
theorem ready_mk (e : E0 Pt K) (x k m : K) : (mk e x k).1.Ready (prog once W f) P () m ↔ e.Ready (prog once W f) P () m := by
  unfold ESt.Ready; rw [show (prog once W f).G () = [1, 2] from rfl, pubs_mk]; rfl
theorem val_mk {e : E0 Pt K} {p} (h : pubs e.c [1, 2] = some p) (x k : K) : (mk e x k).1.c.val 0 1 = x ∧ (mk e x k).1.c.val 0 2 = k := by
  simp only [pubs, mk, Cache.val] at h ⊢
  cases a : e.c 1 <;> cases b : e.c 2 <;> simp_all [pick]
theorem hold_mk (e : E0 Pt K) (x k : K) (i : Pt) (g : Nat) (G) : (adv once W f P (mk e x k) (.inl (.hold i (g + 1)))).E G =
    G (.inl (.pub (rd e.c (g + 1) (some (0, 0))).1), mk (after e i (g + 1) (some (0, 0))) x k) := by
  have p : peek (x, k, false) (g + 1) = (some (0, pick x k (g + 1)), (x, k, false)) := by cases g <;> rfl
  have c : Cache.keep (mk e x k).1.c (g + 1) (0, pick x k (g + 1)) = fun j => (e.c.keep (g + 1) (0, 0) j).map fun z => (z.1, pick x k j) := by
    funext j; unfold Cache.keep
    rw [show ((mk e x k).1.c (g + 1)).isSome = (e.c (g + 1)).isSome from Option.isSome_map]
    cases (e.c (g + 1)).isSome
    · by_cases y : j = g + 1
      · subst y; simp only [put_self, Bool.false_eq_true, if_false]; rfl
      · simp only [put_ne _ _ y, Bool.false_eq_true, if_false]; rfl
    · rfl
  refine (a_hold once W f P (mk e x k).1 _ _ i _ G).trans ?_
  rw [p]; simp only [rd, after, c, Option.map_map]; rfl
theorem appr_mk (e : E0 Pt K) (x k G) : (adv once W f P (mk e x k) (.inl .appr)).E G = G (.inl (.appr e.appr), mk e x k) :=
  a_appr once W f P (mk e x k).1 (mk e x k).2 G
theorem look_mk (e : E0 Pt K) (x k i) {G} (h : ∀ a s, s.2.1.2.2 = true → G (a, s) ≤ 0) :
    (adv once W f P (mk e x k) (.inl (.hold i 0))).E G ≤ 0 := leL (a_hold once W f P (mk e x k).1 (x, k, false) [] i 0 G) (h _ _ rfl)
theorem bind_mk (e : E0 Pt K) (x k m G) : (adv once W f P (mk e x k) (.inl (.bind () m))).E G =
    if e.ph ((prog once W f).name () m) = none ∧ e.Ready (prog once W f) P () m then
      G (.inl (.bit true), mk { e with ph := put e.ph ((prog once W f).name () m) (some (m, [])) } x k)
    else G (.inl (.bit false), mk e x k) := by
  refine (a_bind once W f P (mk e x k).1 (mk e x k).2 m G).trans ?_
  rw [ready_mk]; rfl
theorem opn_mk (e : E0 Pt K) (x k m G) : (adv once W f P (mk e x k) (.inl (.opn () m))).E G = match due once W f e m with
    | some (m', vs, φ) => G (.inl (.val (some (φ x k))),
      mk { e with ph := put e.ph ((prog once W f).name () m) (some (m', vs ++ [φ x k])) } x k)
    | none => G (.inl (.val none), mk e x k) := by
  refine (a_opn once W f P (mk e x k).1 (mk e x k).2 m G).trans ?_
  rw [show due once W f (mk e x k).1 m = due once W f e m by unfold due; rw [pubs_mk]; rfl]
  split
  · next y => obtain ⟨_, ⟨p, y⟩, _⟩ := due_some once W f y; rw [(val_mk y x k).1, (val_mk y x k).2]; rfl
  · rfl
theorem after_zero {e : E0 Pt K} (h : e.c 0 = none) (i : Pt) (g : Nat) : (after e i (g + 1) (some (0, 0))).c 0 = none := by
  simp only [after, rd, Cache.keep]; split
  · exact h
  · rw [put_ne _ _ (by omega)]; exact h

variable {l : List (Appr Pt K)} {x : K} {g : α → Rat} {F : α × St Pt K → Rat}
  (one : ∀ m m', P.Signed once l m → P.Signed once l m' → (prog once W f).name () m = (prog once W f).name () m')
  (hd : ∀ r, r.2.2.1.2.2 = true → F r ≤ 0) (hF : ∀ y e k, e.c 0 = none → F (y, mk e x k) ≤ g y) (hg : ∀ y, 0 ≤ g y)
  {Ok : List K → Prop} (later : ∀ m vs φ, Ok vs → f m vs = some φ → ∃ c, (∀ x k, φ x k = c) ∧ Ok (vs ++ [c]))
include one hd hF hg later
/-- After the first opening, no answer depends on the records. -/
theorem closed {m0 : K} (s0 : P.Signed once l m0) (k k' : K) (U : Prog (Qa Pt K) (Ca Pt K) α) : ∀ e : E0 Pt K, e.appr = l → e.c 0 = none →
    (∃ vs, Ok vs ∧ e.ph ((prog once W f).name () m0) = some (m0, vs)) → (∀ n, n ≠ (prog once W f).name () m0 → e.ph n = none) →
    (U.run (adv once W f P) (mk e x k)).E F ≤ (U.run (adv once W f P) (mk e 0 k')).E fun r => g r.1 := by
  induction U with
  | ret y => intro e _ c _ _; simp only [E_ret]; exact hF y e k c
  | coin d c ih => intro e a b c d; simp only [E_coin]; exact E_mono _ fun y => ih y e a b c d
  | ask q c ih =>
    intro e h1 h2 h3 h4; simp only [E_ask]
    rcases q with (_ | ⟨i, _ | j⟩ | ⟨⟨⟩, m⟩ | ⟨⟨⟩, m⟩) | (q | q)
    · rw [appr_mk, appr_mk]; exact ih _ e h1 h2 h3 h4
    · exact Rat.le_trans (look_mk once W f P e x k i fun a s => dead once W f P _ F hd s) (E_nonneg _ fun _ => E_nonneg _ fun _ => hg _)
    · rw [hold_mk, hold_mk]; exact ih _ _ h1 (after_zero h2 i j) h3 h4
    · have n : ¬ (e.ph ((prog once W f).name () m) = none ∧ e.Ready (prog once W f) P () m) := fun ⟨a, _, _, _, _, b, _⟩ => by
        obtain ⟨_, _, h3⟩ := h3; rw [one m m0 (h1 ▸ b) s0, h3] at a; cases a
      rw [bind_mk, bind_mk, if_neg n, if_neg n]; exact ih _ e h1 h2 h3 h4
    · rw [opn_mk, opn_mk]; split
      · next m' vs φ y =>
        obtain ⟨a, _, b⟩ := due_some once W f y
        have w : (prog once W f).name () m = (prog once W f).name () m0 := Classical.byContradiction fun w => by rw [h4 _ w] at a; cases a
        obtain ⟨vs', o, h3⟩ := h3
        rw [w, h3] at a; cases a
        obtain ⟨c, c1, c2⟩ := later _ _ _ o b
        rw [c1, c1, w]
        exact ih _ _ h1 h2 ⟨_, c2, put_self ..⟩ fun n y => (put_ne _ _ y).trans (h4 n y)
      · exact ih _ e h1 h2 h3 h4
    · exact q.elim
    · exact q.elim
/-- Before it, the value that opens has the same law for x as for 0. -/
theorem still (mask : ∀ m φ, P.Signed once l m → f m [] = some φ →
      ∃ u u' : K → K, (∀ k, u' (u k) = k) ∧ (∀ k, u (u' k) = k) ∧ ∀ k, φ x k = φ 0 (u k) ∧ Ok [φ x k])
    (U : Prog (Qa Pt K) (Ca Pt K) α) : ∀ e : E0 Pt K, e.appr = l → e.c 0 = none →
    (∀ n m V, e.ph n = some (m, V) → P.Signed once l m ∧ n = (prog once W f).name () m ∧ V = []) →
    ((unifT K).E fun k => (U.run (adv once W f P) (mk e x k)).E F) ≤
      (unifT K).E fun k => (U.run (adv once W f P) (mk e 0 k)).E fun r => g r.1 := by
  induction U with
  | ret y => intro e _ c _; simp only [E_ret]; exact E_mono _ fun k => hF y e k c
  | coin d c ih => intro e a b c; simp only [E_coin]; rw [E_comm, E_comm (unifT K)]; exact E_mono _ fun y => ih y e a b c
  | ask q c ih =>
    intro e h1 h2 h3; simp only [E_ask]
    rcases q with (_ | ⟨i, _ | j⟩ | ⟨⟨⟩, m⟩ | ⟨⟨⟩, m⟩) | (q | q)
    · simp only [appr_mk]; exact ih _ e h1 h2 h3
    · exact E_mono _ fun k => Rat.le_trans (look_mk once W f P e x k i fun a s => dead once W f P _ F hd s)
        (E_nonneg _ fun _ => E_nonneg _ fun _ => hg _)
    · simp only [hold_mk]; exact ih _ _ h1 (after_zero h2 i j) h3
    · simp only [bind_mk]
      by_cases w : e.ph ((prog once W f).name () m) = none ∧ e.Ready (prog once W f) P () m
      · refine le2 (E_congr _ fun _ => if_pos w) (E_congr _ fun _ => if_pos w) (ih (.inl (.bit true))
          { e with ph := put e.ph ((prog once W f).name () m) (some (m, [])) } h1 h2 fun n m' V z => ?_)
        by_cases y : n = (prog once W f).name () m
        · dsimp only at z; rw [y, put_self] at z; cases z
          obtain ⟨_, _, _, _, _, b, _⟩ := w; exact ⟨h1 ▸ b, y, rfl⟩
        · dsimp only at z; rw [put_ne _ _ y] at z; exact h3 n m' V z
      · exact le2 (E_congr _ fun _ => if_neg w) (E_congr _ fun _ => if_neg w) (ih (.inl (.bit false)) e h1 h2 h3)
    · simp only [opn_mk]
      split
      · next m' vs φ z =>
        obtain ⟨z, _, b⟩ := due_some once W f z
        obtain ⟨s0, nm, rfl⟩ := h3 _ _ _ z
        obtain ⟨u, u', a1, a2, a3⟩ := mask m' φ s0 b
        refine leR (unifT_bij u u' a1 a2 _) (E_mono _ fun k => ?_)
        rw [← (a3 k).1, nm]
        refine closed once W f P one hd hF hg later s0 k (u k) _ _ h1 h2 ⟨_, (a3 k).2, put_self ..⟩ fun n y => ?_
        dsimp only; rw [put_ne _ _ y]
        cases w : e.ph n with
        | none => rfl
        | some t => obtain ⟨b1, b2, _⟩ := h3 n t.1 t.2 w; exact absurd (b2.trans (one _ _ b1 s0)) y
      · exact ih _ e h1 h2 h3
    · exact q.elim
    · exact q.elim

end Frm.Mut
