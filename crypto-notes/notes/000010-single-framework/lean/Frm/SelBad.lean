import Frm.SelMain
namespace Frm.Pre.Twice
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std

/-- Slot 0 holds two bits k, and nothing of them is public. The digest H(m) selects one bit. -/
def toy (k : Bool × Bool) : Sel Unit Unit Bool Bool Bool Bool Bool Bool where
  v0 := false
  gen := .pure fun i => if i then k.2 else k.1
  pub _ := ()
  leaf j t := if j = 0 then t else fun _ => false
  pre t := .pure ((), t)
  first _ := false
  pt _ _ _ m _ := m
  adm y := some y
  rev y i := i == y
  bound := 1
/-- The program of this selection, on slots that are declared reusable. -/
def many : Prg Unit (SPb Unit Unit Unit) Bool Nat (Bool → Bool) (Bool → Bool) Bool Bool := { (toy (false, false)).prg Unit with once := false }
def pol : Pol Unit := ⟨fun _ => false, fun W => W = [()]⟩
def same (a k : Bool × Bool) : Bool := (a.1 == k.1) && (a.2 == k.2)
def keys : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

abbrev Cm := Table Bool Bool × List (Appr Unit Bool) × List Unit × (Nat → Bool) × List Nat
def tab (k : Bool × Bool) (j : Nat) : Bool → Bool := if j = 0 then fun i => if i then k.2 else k.1 else fun _ => false
def st (k : Bool × Bool) (c : Cm) : GSt Unit Unit Bool (Bool → Bool) Bool Bool :=
  ⟨tab k 0, c.1, c.2.1, c.2.2.1, fun j => if c.2.2.2.1 j then some ((), tab k j) else none, c.2.2.2.2⟩
noncomputable abbrev stp (k : Bool × Bool) := sS ((toy k).two Unit) pol [false, true]
noncomputable abbrev lz := @lazy Bool Bool (fun _ _ => propDecidable _) [false, true]
abbrev UQ := TQ Unit Bool Bool
abbrev UA := TA Unit (SPb Unit Unit Unit) Unit Bool ((Bool → Bool) × Option (Bool → Bool)) Bool
theorem E_fin (k) (c : Cm) (j m G) : (stp k (st k c) (.inr (.fin j m))).E G =
    if c.2.2.2.1 j ∧ j ∉ c.2.2.2.2 ∧ pol.Signed true c.2.1 m then (lz c.1 m).E fun r =>
      G (.inr (.out (fun _ => false, some fun i => (i == r.1) && tab k j i)), st k (r.2, c.2.1, c.2.2.1, c.2.2.2.1, j :: c.2.2.2.2)) else 0 := by
  by_cases d : c.2.2.2.1 j
  · rw [s_fin _ _ _ _ _ j m (z := ((), tab k j)) (if_pos d)]
    simp only [d, true_and]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    refine (E_ask _ _ _ _ _).trans (E_congr _ fun r => (E_ret _ _ _ _).trans ?_)
    have : (toy k).proj ((toy k).rev r.1) (tab k j) = fun i => (i == r.1) && tab k j i := funext fun i => by
      by_cases e : i = r.1 <;> simp [Sel.proj, toy, e]
    simp only [Option.map, this]; rfl
  · rw [s_fin0 _ _ _ _ _ j m (if_neg d), if_neg fun z => d z.1]
/-- A call that does not finish slot 0 is answered without k. -/
theorem blind (c : Cm) (q : UQ) (h : ∀ m, q = .inr (.fin 0 m) → 0 ∈ c.2.2.2.2) : ∃ D : Dist (UA × Cm),
    (∀ k G, (stp k (st k c) q).E G = D.E fun r => G (r.1, st k r.2)) ∧ ∀ r, D.Supp r → (0 ∈ r.2.2.2.2.2 ↔ 0 ∈ c.2.2.2.2) := by
  obtain ⟨τ, l, g, d, u⟩ := c
  rcases q with (x | a | i) | (x | _ | _ | i | j | ⟨j, m⟩)
  · exact ⟨(lz τ x).map fun r => (.inl (.y r.1), (r.2, l, g, d, u)), fun k G => (s_hashL ..).trans (by rw [E_map]; rfl),
      fun r s => by obtain ⟨_, _, rfl⟩ := supp_map s; rfl⟩
  · exact ⟨.pure (.inl .unit, (τ, a :: l, g, d, u)), fun k G => (s_approve ..).trans (by rw [E_pure]; rfl), fun r s => by rw [supp_pure s]⟩
  · exact ⟨.pure (.inl (.key (if i ∈ g then some (.inl ()) else none)), (τ, l, g, d, u)), fun k G => (s_key ..).trans (by
      rw [E_pure]; by_cases e : i ∈ g <;> simp [st, e, Sel.two]),
      fun r s => by rw [supp_pure s]⟩
  · exact ⟨(lz τ x).map fun r => (.inr (.y r.1), (r.2, l, g, d, u)), fun k G => (s_hashR ..).trans (by rw [E_map]; rfl),
      fun r s => by obtain ⟨_, _, rfl⟩ := supp_map s; rfl⟩
  · exact ⟨.pure (.inr (.appr l), (τ, l, g, d, u)), fun k G => (s_appr ..).trans (by rw [E_pure]; rfl), fun r s => by rw [supp_pure s]⟩
  · exact ⟨.pure (.inr (.pub (.inl ())), (τ, l, g, d, u)), fun k G => (s_pub ..).trans (by rw [E_pure]; rfl), fun r s => by rw [supp_pure s]⟩
  · exact ⟨.pure (.inr .unit, (τ, l, i :: g, d, u)), fun k G => (s_give ..).trans (by rw [E_pure]; rfl), fun r s => by rw [supp_pure s]⟩
  · by_cases e : d j
    · exact ⟨.zero, fun k G => (s_pre ..).trans (by simp [st, e]), fun r ⟨_, s, _⟩ => nomatch s⟩
    · refine ⟨.pure (.inr (.part ()), (τ, l, g, put d j true, u)), fun k G => (s_pre ..).trans ?_, fun r s => by rw [supp_pure s]⟩
      rw [if_pos (by simp [st, e]), E_pure]
      refine (E_pure _ _).trans (congrArg (fun f => G (_, ⟨_, _, _, _, f, _⟩)) (funext fun i => ?_))
      by_cases z : i = j <;> simp [put, z, st, Sel.two, toy, tab]
  · by_cases e : d j ∧ j ∉ u ∧ pol.Signed true l m
    · have j0 : j ≠ 0 := fun z => e.2.1 (z ▸ h m (z ▸ rfl))
      refine ⟨(lz τ m).map fun r => (.inr (.out (fun _ => false, some fun _ => false)), (r.2, l, g, d, j :: u)),
        fun k G => ?_, fun r s => by obtain ⟨_, _, rfl⟩ := supp_map s; simp [j0.symm]⟩
      rw [E_fin, if_pos e, E_map]; simp [tab, j0]
    · exact ⟨.zero, fun k G => by rw [E_fin, if_neg e, E_zero_dist], fun r ⟨_, s, _⟩ => nomatch s⟩
noncomputable def hits (U : Prog UQ UA (Bool × Bool)) (ks : List (Bool × Bool)) (c : Cm) : Rat :=
  lsum ks fun k => (U.run (stp k) (st k c)).E fun r => ind (same r.1 k)
theorem hits_step {ks : List (Bool × Bool)} {b : Rat} (hb : 0 ≤ b) {c : Cm} {q : UQ} (h : ∀ m, q = .inr (.fin 0 m) → 0 ∈ c.2.2.2.2)
    {κ : UA → Prog UQ UA (Bool × Bool)} (ih : ∀ a c', (0 ∈ c'.2.2.2.2 ↔ 0 ∈ c.2.2.2.2) → hits (κ a) ks c' ≤ b) : hits (.ask q κ) ks c ≤ b := by
  obtain ⟨D, e, s⟩ := blind c q h
  simp only [hits, E_ask, e]; rw [← E_lsum]
  exact E_le_const _ hb fun r z => ih _ _ (s r z)
theorem hits_coin {ks : List (Bool × Bool)} {b : Rat} (hb : 0 ≤ b) {c : Cm} {β : Type} {d : Dist β} {κ : β → Prog UQ UA (Bool × Bool)}
    (ih : ∀ a, hits (κ a) ks c ≤ b) : hits (.coin d κ) ks c ≤ b := by
  simp only [hits, E_coin]; rw [← E_lsum]; exact E_le_const _ hb fun r _ => ih r
theorem after {ks : List (Bool × Bool)} (hk : ∀ a : Bool × Bool, (lsum ks fun k => ind (same a k)) ≤ 1) (U : Prog UQ UA (Bool × Bool)) :
    ∀ c : Cm, 0 ∈ c.2.2.2.2 → hits U ks c ≤ 1 := by
  induction U with
  | ret a => intro c _; simp only [hits, E_ret]; exact hk a
  | ask q κ ih => exact fun c h => hits_step (by decide) (fun _ _ => h) fun a c' e => ih a c' (e.2 h)
  | coin d κ ih => exact fun c h => hits_coin (by decide) fun a => ih a c h
/-- Against the scheme with presignatures, a guess of k is right with probability at most 1/2 on average. -/
theorem before (U : Prog UQ UA (Bool × Bool)) : ∀ c : Cm, 0 ∉ c.2.2.2.2 → hits U keys c ≤ 2 := by
  induction U with
  | ret a => intro c _; simp only [hits, E_ret]; rcases a with ⟨_ | _, _ | _⟩ <;> simp [keys, same] <;> grind
  | coin d κ ih => exact fun c h => hits_coin (by decide) fun a => ih a c h
  | ask q κ ih =>
    intro c h
    by_cases e : ∃ m, q = .inr (.fin 0 m)
    · obtain ⟨m, rfl⟩ := e
      simp only [hits, E_ask, E_fin]
      split
      · rw [← E_lsum]
        refine E_le_const _ (by decide) fun ⟨y, τ⟩ _ => ?_
        have a := fun (v : Bool) ks hk => after (ks := ks) hk (κ (.inr (.out (fun _ => false, some fun i => (i == y) && v))))
          (τ, c.2.1, c.2.2.1, c.2.2.2.1, 0 :: c.2.2.2.2) List.mem_cons_self
        have t : ∀ k, (fun i => (i == y) && tab k 0 i) = fun i => (i == y) && tab k 0 y := fun k => funext fun i => by
          cases i <;> cases y <;> rfl
        simp only [t]
        cases y
        · have a0 := a false [(false, false), (false, true)] fun ⟨x, z⟩ => by cases x <;> cases z <;> simp [same] <;> grind
          have a1 := a true [(true, false), (true, true)] fun ⟨x, z⟩ => by cases x <;> cases z <;> simp [same] <;> grind
          simp only [hits, keys, lsum_cons, lsum_nil, tab, if_true, Bool.false_eq_true, if_false] at a0 a1 ⊢; grind
        · have a0 := a false [(false, false), (true, false)] fun ⟨x, z⟩ => by cases x <;> cases z <;> simp [same] <;> grind
          have a1 := a true [(false, true), (true, true)] fun ⟨x, z⟩ => by cases x <;> cases z <;> simp [same] <;> grind
          simp only [hits, keys, lsum_cons, lsum_nil, tab, if_true] at a0 a1 ⊢; grind
      · rw [lsum_zero]; decide
    · exact hits_step (by decide) (fun m z => absurd ⟨m, z⟩ e) fun a c' z => ih a c' fun y => h (z.1 y)

abbrev RQ := SH Unit Bool Bool ⊕ (EA Unit Bool Nat ⊕ (SA Unit ⊕ Bool))
abbrev RA := SB (SPb Unit Unit Unit) Bool ⊕ (EC Unit (SPb Unit Unit Unit) Bool (Bool → Bool) ⊕ (SC (SPb Unit Unit Unit) Unit ⊕ Bool))
def session (m : Bool) (k : (Bool → Bool) → Prog RQ RA (Bool × Bool)) : Prog RQ RA (Bool × Bool) :=
  .ask (.inl (.approve ((), m, none))) fun _ => .ask (.inr (.inl (.bind 0 m))) fun _ => .ask (.inr (.inl (.opn 0 m))) fun _ =>
  .ask (.inr (.inl (.opn 0 m))) fun a => match a with | .inr (.inl (.val (some v))) => k v | _ => k fun _ => false
/-- Open slot 0 on both inputs and guess k. -/
def guess : Prog RQ RA (Bool × Bool) :=
  .ask (.inr (.inr (.inl (.give ())))) fun _ => .ask (.inr (.inr (.inl (.new 0 [()])))) fun _ =>
  .ask (.inr (.inr (.inl (.hand 0 ())))) fun _ => .ask (.inr (.inl (.hold () 0))) fun _ => .ask (.inr (.inl (.hold () 1))) fun _ =>
  session false fun v => session true fun v' => .ret (v false || v' false, v true || v' true)
theorem real (k : Bool × Bool) : (guess.out (ideal many pol (fun _ => false) [false, true] ((toy k).src Unit 1)).sys).E
    (fun a => ind (same a k)) = 1 - (ind k.1 + ind k.2) / 4 := by
  have sg : ∀ (m : Bool) l, pol.Signed false (((), m, none) :: l) m := fun m l => ⟨[()], rfl, (), List.mem_cons_self, rfl, .inl List.mem_cons_self⟩
  simp [guess, session, same, Prog.out, ideal, exec, Res.sys, Proto.on, Res.par, oracle, wrap, Prog.run, Prog.map, Prog.bind, inL, inR, HP.prog,
    read1, put, Cache.keep, Cache.val, Dist.map, preSrc, Sel.two, Sel.prg, mkS, hbind, Sel.src, toy, many, Prg.name, ESt.Ready, pubs, sg,
    Sel.search, Sel.proj, lazy, look, E_unif, show pol.cor () = false from rfl]
  rcases k with ⟨_ | _, _ | _⟩ <;> simp <;> grind

/-- **The slots must be one-time.** On reusable slots, one simulator for all four keys errs by at least 1/4. -/
theorem once_needed {δ : Rat} (σ) (h : ∀ k, Realizes δ (ideal many pol (fun _ => false) [false, true] ((toy k).src Unit 1)) σ
    (preRes ((toy k).two Unit) pol [false, true])) : 1 / 4 ≤ δ := by
  have a : ∀ k, _ ≤ ((σ.absorb guess).run (stp k) (st k ([], [], [], fun _ => false, []))).E (fun r => ind (same r.1 k)) + δ := fun k => by
    have := h k _ guess (fun a => ind (same a k)) (test_ind _)
    rw [real, out_absorb, E_out] at this
    exact Rat.le_trans this (Rat.add_le_add_right.2 (le_of_eq' ((E_map _ _ _).trans (E_pure _ _))))
  have b := before (σ.absorb guess) ([], [], [], fun _ => false, []) nofun
  have a0 := a (false, false); have a1 := a (false, true); have a2 := a (true, false); have a3 := a (true, true)
  simp only [hits, keys, lsum_cons, lsum_nil, ind_true, ind_false, Bool.and_self, Bool.and_true, Bool.and_false] at a0 a1 a2 a3 b
  grind
end Frm.Pre.Twice
