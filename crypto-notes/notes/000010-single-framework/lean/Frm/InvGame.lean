import Frm.InvStep
namespace Frm.Inv
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt Ky Pk Sp In X O HX HY : Type} {C : Cls Ky Pk Sp In X O HX HY} {P : Pol Pt} {n : Nat} {uY : List HY}
  {e : ES Pt Pk Sp In X O} {s : SSt Pt Ky Sp X} {τ : Table HX HY} {t : Mir Pt Pk Sp In O} {g : GSt Pt Ky Sp In X HX HY}

theorem Inv.table (h : Inv C P n (e, (s, τ)) (t, g)) {x r} (hr : (lazy uY τ x).Supp r) :
    Inv C P n (e, (s, r.2)) (t, { g with τ := r.2 }) :=
  { h with τ := rfl, ph := fun a => (h.ph a).move rfl rfl id rfl rfl (fun _ => id) (fun _ => id) (lazy_keep uY hr).2 }
theorem Inv.phase (h : Inv C P n (e, (s, τ)) (t, g)) (a : Nat) (p) (q) (u xs) (hu : ∀ b, b ≠ a → b ∉ g.used → b ∉ u)
    (hu' : ∀ b, b ∉ u → b ∉ g.used ∧ xs b = g.xs b) (hs : ∀ b, (xs b).1 = (g.xs b).1)
    (ha : Ph C P { e with ph := put e.ph (a, none) p } s τ { t with ph := put t.ph a q } u a) :
    Inv C P n ({ e with ph := put e.ph (a, none) p }, (s, τ)) ({ t with ph := put t.ph a q }, { g with used := u, xs := xs }) :=
  { h with
    sp := fun b => (hs b).trans (h.sp b)
    xs := fun b hb => (hu' b hb).2.trans (h.xs b (hu' b hb).1)
    ph := fun b => by
      by_cases c : b = a
      · subst c; exact ha
      · exact (h.ph b).move (put_ne _ _ fun z => c (Prod.mk.inj z).1) (put_ne _ _ c) (hu b c) rfl rfl (fun _ => id) (fun _ => id)
          fun _ _ => id }

noncomputable abbrev LL (C : Cls Ky Pk Sp In X O HX HY) (P : Pol Pt) (n : Nat) (uY : List HY) := ideal C.prg P C.x0 uY (C.src n)
noncomputable abbrev RR (C : Cls Ky Pk Sp In X O HX HY) (P : Pol Pt) (n : Nat) (uY : List HY) := (simA P n).on (C.single P n uY)

theorem open_step (h : Inv C P n (e, (s, τ)) (t, g)) (a : Nat) (m : In) (vs : List O) (hv : HY) (h0 : (e.c 0).isSome) (h1 : (e.c (a + 1)).isSome)
    (hτ : look τ (C.pt m) = some hv) (he : e.ph (a, none) = some (m, vs)) (u xs) (hu : ∀ b, b ≠ a → b ∉ g.used → b ∉ u)
    (hu' : ∀ b, b ∉ u → b ∉ g.used ∧ xs b = g.xs b) (hs : ∀ b, (xs b).1 = (g.xs b).1)
    (f : EC Pt (Pub Pt Pk Sp) In O × _ → Rat) (f' : EC Pt (Pub Pt Pk Sp) In O × _ → Rat)
    (hf : ∀ x l r, Inv C P n l r → f (x, l) ≤ f' (x, r)) :
    let l := C.go s.k (s.xs a) m hv (C.d - vs.length) vs
    f (match (C.nx (C.pk s.k) (s.xs a).1 m hv vs).map fun ψ (v : Nat → X) => ψ (v 0) (v (a + 1)) with
        | some φ => (.val (some (φ (e.c.val C.x0))), ({ e with ph := put e.ph (a, none) (some (m, vs ++ [φ (e.c.val C.x0)])) }, (s, τ)))
        | none => (.val none, (e, (s, τ)))) ≤
      f' ((t.serve a m l).1, ((t.serve a m l).2, { g with used := u, xs := xs })) := by
  obtain ⟨W, -, -, v0, v1⟩ := h.both (a := a) h0 h1
  intro l
  cases hn : C.nx (C.pk s.k) (s.xs a).1 m hv vs with
  | none =>
    have : l = [] := by show C.go _ _ _ _ _ _ = _; cases C.d - vs.length <;> simp [Cls.go, hn]
    simp only [Option.map, this, Mir.serve, List.head?, List.tail]
    have e1 : e = { e with ph := put e.ph (a, none) (some (m, vs)) } := by
      have : put e.ph (a, none) (some (m, vs)) = e.ph := funext fun z => by unfold put; split <;> simp_all
      rw [this]
    rw [e1]
    exact hf _ _ _ (h.phase a _ _ u xs hu hu' hs (.run m vs hv (put_self _ _ _) (by
      show put _ _ _ _ = _; rw [put_self]; exact congrArg (fun z => some (m, some z)) this.symm) hτ h0 h1))
  | some ψ =>
    have lt : vs.length < C.d := Nat.lt_of_not_le fun c => by rw [C.stop _ _ _ _ _ c] at hn; cases hn
    obtain ⟨j, hj⟩ : ∃ j, C.d - vs.length = j + 1 := ⟨C.d - vs.length - 1, by omega⟩
    have : l = ψ (C.kval s.k) (s.xs a).2 :: C.go s.k (s.xs a) m hv j (vs ++ [ψ (C.kval s.k) (s.xs a).2]) := by
      show C.go _ _ _ _ _ _ = _; rw [hj]; simp [Cls.go, hn]
    simp only [Option.map, this, Mir.serve, List.head?, List.tail, v0, v1]
    refine hf _ _ _ (h.phase a _ _ u xs hu hu' hs (.run m _ hv (put_self _ _ _) ?_ hτ h0 h1))
    show put _ _ _ _ = _
    rw [put_self, show C.d - (vs ++ [ψ (C.kval s.k) (s.xs a).2]).length = j by simp; omega]

theorem E_opn (h : Inv C P n (e, (s, τ)) (t, g)) (a : Nat) (m m' : In) (vs) (he : e.ph (a, none) = some (m, vs))
    (h0 : (e.c 0).isSome) (h1 : (e.c (a + 1)).isSome) (f) :
    ((LL C P n uY).adv (e, (s, τ)) (.inl (.opn a m'))).E f = (lazy uY τ (C.pt m)).E fun r =>
      (fun x : EC Pt (Pub Pt Pk Sp) In O × _ => f (.inl x.1, x.2))
      (match (C.nx (C.pk s.k) (s.xs a).1 m r.1 vs).map fun ψ (v : Nat → X) => ψ (v 0) (v (a + 1)) with
        | some φ => (.val (some (φ (e.c.val C.x0))), ({ e with ph := put e.ph (a, none) (some (m, vs ++ [φ (e.c.val C.x0)])) }, (s, r.2)))
        | none => (.val none, (e, (s, r.2)))) := by
  obtain ⟨W, -, hp, -⟩ := h.both (a := a) h0 h1
  have nm : (C.prg (Pt := Pt)).name a m' = (a, none) := rfl
  have hp' : pubs e.c ((C.prg (Pt := Pt)).G a) = _ := hp
  refine (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ?_)
  simp only [exec, nm, he, hp']
  refine (E_run_map _ _ _ _ _).trans ((E_hash C n uY _ _ s τ _).trans (E_congr _ fun r => ?_))
  cases (C.nx (C.pk s.k) (s.xs a).1 m r.1 vs) <;> rfl

theorem adv_step (h : Inv C P n (e, (s, τ)) (t, g)) (q) (f f') (hf : ∀ x l r, Inv C P n l r → f (x, l) ≤ f' (x, r))
    (h0 : ∀ r, 0 ≤ f' r) : ((LL C P n uY).adv (e, (s, τ)) q).E f ≤ ((RR C P n uY).adv (t, g) q).E f' := by
  have R : ((RR C P n uY).adv (t, g) q).E f' = (((simA P n).step t q).run (C.single P n uY).adv g).E
      fun r => f' (r.1.1, (r.1.2, r.2)) := E_wrap _ _ _ _ _ _
  rw [R]; clear R
  have hk := h.k; have ha := h.appr; have hg := h.given; have hg' := h.given'; have hh := h.handed; have hd := h.held; have hτ := h.τ
  obtain ⟨ty, tg, ts, th, td, tp⟩ := t
  obtain ⟨gk, gx, gτ, ga, gg, gu⟩ := g
  dsimp only at hk ha hg hg' hh hd hτ
  subst hk ha hg hg' hh hd hτ
  have S : ∀ q, ((LL C P n uY).adv (e, (s, gτ)) (.inr (.inl q))).E f = ((C.src n).adv s q).E fun r => f (.inr (.inl r.1), (e, (r.2, gτ))) :=
    fun q => (E_map _ _ _).trans (by dsimp only [Res.par]; exact E_map _ _ _)
  rcases q with (_ | ⟨i, j⟩ | ⟨a, m⟩ | ⟨a, m'⟩) | (_ | i | ⟨a, W⟩ | ⟨a, i⟩) | x
  · refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _))) ?_
    simp only [exec, simA, Cls.single, Prog.run, E_bind, E_pure]; exact hf _ _ _ h
  · refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans
      ((E_run_map _ _ _ _ _).trans (E_read C n uY _ _ _ _ _ _))))) ?_
    have k1 := h.read i j ((i, j) :: e.held) _ rfl
    have k2 := h.read i j e.held _ rfl fun x hx => .inl hx
    simp only [k2.2]
    cases j with
    | zero =>
      by_cases c : i ∈ s.given
      · have a1 : ans C s i 0 = some (.key (C.pk s.k), C.kval s.k) := by simp [ans, c]
        simp only [simA, c, if_true, Cls.single, Prog.run, E_bind, E_pure]
        have := (k1 fun x hx => (List.mem_cons.1 hx).elim (fun z => .inr ⟨z, by simp [a1]⟩) .inl).1
        simp only [a1, Option.map, Option.isSome, if_true] at this ⊢; exact hf _ _ _ this
      · have a1 : ans C s i 0 = none := by simp [ans, c]
        simp only [simA, c, if_false, Prog.run, E_pure, a1, Option.map, Option.isSome, rd]; exact hf _ _ _ h
    | succ a =>
      have a1 : ans C s i (a + 1) = (if (a, i) ∈ s.handed then s.sets a else none).map fun W => (.slot W (s.xs a).1, (s.xs a).2) := by
        simp only [ans]; split <;> rfl
      have a2 : (if (a, i) ∈ s.handed then ts a else none) = (if (a, i) ∈ s.handed then s.sets a else none).map (·, (s.xs a).1) := by
        split
        · exact h.sets a
        · rfl
      simp only [simA, a2]
      cases c : (if (a, i) ∈ s.handed then s.sets a else none) with
      | none => rw [c] at a1; simp only [a1, Option.map, Option.isSome, Prog.run, E_pure, rd]; exact hf _ _ _ h
      | some W =>
        rw [c] at a1
        have := (k1 fun x hx => (List.mem_cons.1 hx).elim (fun z => .inr ⟨z, by simp [a1]⟩) .inl).1
        simp only [a1, Option.map, Option.isSome, if_true, Prog.run, E_pure] at this ⊢; exact hf _ _ _ this
  · refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _))) ?_
    have nm : (C.prg (Pt := Pt)).name a m = (a, none) := rfl
    have pe : e.ph (a, none) = none ↔ tp a = none := by cases h.ph a <;> simp_all
    simp only [exec, simA, Cls.single, Prog.run, E_bind, E_pure, nm, pe, h.ready m]
    split
    · next c =>
      simp only [Prog.run, E_pure]
      obtain ⟨sg, i, -, a0, a1⟩ := c.2
      have nu : a ∉ gu := by
        cases h.ph a with
        | idle _ _ z => exact z
        | bound _ _ z => exact absurd (c.1.symm.trans z) (by simp)
        | run _ _ _ _ z => exact absurd (c.1.symm.trans z) (by simp)
      exact hf _ _ _ (h.phase a _ _ gu gx (fun _ _ => id) (fun _ z => ⟨z, rfl⟩) (fun _ => rfl)
        (.bound m (put_self _ _ _) (put_self _ _ _) nu sg (h.hc _ _ a0) (h.hc _ _ a1)))
    · simp only [Prog.run, E_pure]; exact hf _ _ _ h
  · cases h.ph a with
    | idle a1 a2 _ =>
      refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _))) ?_
      have nm : (C.prg (Pt := Pt)).name a m' = (a, none) := rfl
      simp only [] at a1 a2
      simp only [exec, simA, nm, a1, a2, Prog.run, E_pure]; exact hf _ _ _ h
    | bound m a1 a2 nu sg c0 c1 =>
      simp only [] at a1 a2 nu sg c0 c1
      obtain ⟨W, w, -⟩ := h.both (a := a) c0 c1
      rw [E_opn h a m m' [] a1 c0 c1]
      simp only [simA, a2, Cls.single, Prog.run, E_bind, if_pos (And.intro (h.lt a W w) (And.intro nu sg)), E_map, E_pure]
      refine E_mono_supp fun r hr => ?_
      have := open_step (h.table hr) a m [] r.1 c0 c1 (lazy_keep uY hr).1 a1 (a :: gu) (setAt gx a ((gx a).1, C.x0))
        (fun b c z => by simp [c, z]) (fun b z => ⟨fun y => z (List.mem_cons_of_mem _ y), setAt_ne _ _ fun y => z (by simp [y])⟩)
        (fun b => by unfold setAt; split <;> simp_all) (fun x => f (.inl x.1, x.2)) (fun x => f' (.inl x.1, x.2)) fun x l r z => hf _ _ _ z
      have xa : gx a = s.xs a := h.xs a nu
      simp only [xa] at this ⊢; exact this
    | run m vs hv a1 a2 a3 c0 c1 =>
      simp only [] at a1 a2 a3 c0 c1
      rw [E_opn h a m m' vs a1 c0 c1, E_lazy_some a3]
      simp only [simA, a2, Prog.run, E_pure]
      exact open_step h a m vs hv c0 c1 a3 a1 gu gx (fun _ _ => id) (fun _ z => ⟨z, rfl⟩) (fun _ => rfl)
        (fun x => f (.inl x.1, x.2)) (fun x => f' (.inl x.1, x.2)) fun x l r z => hf _ _ _ z
  · rw [S, E_pure]; simp only [Prog.run, E_bind, E_pure]; exact hf _ _ _ h
  · rw [S, E_pure]; simp only [Prog.run, E_bind, E_pure]
    refine hf _ _ _ ?_
    exact { h with
      given := rfl
      given' := rfl
      ph := fun a => (h.ph a).move rfl rfl id rfl rfl (fun _ => id) (fun _ => id) fun _ _ => id }
  · have se : ts a = none ↔ s.sets a = none := by have := h.sets a; dsimp only at this; rw [this]; simp
    rw [S, E_pure]; simp only [se]
    split
    · next c =>
      have sp := h.sp a; dsimp only at sp
      simp only [Prog.run, E_bind, E_pure, sp]
      refine hf _ _ _ ?_
      refine { h with
        sets := fun b => ?_
        lt := fun b W' z => ?_
        cS := fun b x z => ?_
        ph := fun a => (h.ph a).move rfl rfl id rfl rfl (fun _ => id) (fun _ => id) fun _ _ => id }
      · by_cases z : b = a
        · subst z; simp [put]
        · simp only [put, z, if_false]; exact h.sets b
      · by_cases y : b = a
        · exact y ▸ c.1
        · simp only [put, y, if_false] at z; exact h.lt b W' z
      · obtain ⟨W', w1, w2⟩ := h.cS b x z
        have : b ≠ a := fun y => by subst y; dsimp only at w1; rw [c.2] at w1; cases w1
        exact ⟨W', by simp only [put, this, if_false]; exact w1, w2⟩
    · simp only [Prog.run, E_pure]; exact hf _ _ _ h
  · have se : (∃ x, ts a = some x ∧ i ∈ x.1) ↔ ∃ W, s.sets a = some W ∧ i ∈ W := by
      have := h.sets a; dsimp only at this; rw [this]; cases s.sets a <;> simp
    rw [S, E_pure]; simp only [se]
    split <;> simp only [Prog.run, E_pure]
    · refine hf _ _ _ ?_
      exact { h with
        handed := rfl
        ph := fun a => (h.ph a).move rfl rfl id rfl rfl (fun _ => id) (fun _ => id) fun _ _ => id }
    · exact hf _ _ _ h
  · refine Rat.le_trans (le_of_eq' (E_map _ _ _)) ?_
    dsimp only [Res.par, oracle]
    simp only [Prog.run, E_bind, E_map, E_pure]
    exact E_mono_supp fun r hr => hf _ _ _ (h.table hr)

theorem hon_step (h : Inv C P n (e, (s, τ)) (t, g)) (q) (f f') (hf : ∀ x l r, Inv C P n l r → f (x, l) ≤ f' (x, r)) :
    ((LL C P n uY).hon (e, (s, τ)) q).E f ≤ ((RR C P n uY).hon (t, g) q).E f' := by
  have hk := h.k; have ha := h.appr; have hg := h.given; have hτ := h.τ; have hd := h.held
  obtain ⟨ty, tg, ts, th, td, tp⟩ := t
  obtain ⟨gk, gx, gτ, ga, gg, gu⟩ := g
  dsimp only at hk ha hg hτ hd
  subst hk ha hg hτ hd
  refine Rat.le_trans (le_of_eq' (E_wrap _ _ _ _ _ _)) (Rat.le_trans ?_ (le_of_eq' (E_map _ _ _).symm))
  rcases q with x | a | i
  · refine Rat.le_trans (le_of_eq' ((E_run_map _ _ _ _ _).trans (E_hash C n uY x id s gτ _))) ?_
    dsimp only [Cls.single]; rw [E_map]
    exact E_mono_supp fun r hr => hf _ _ _ (h.table hr)
  · refine Rat.le_trans (le_of_eq' (E_ret _ _ _ _)) (Rat.le_trans ?_ (le_of_eq' (E_pure _ _).symm))
    refine hf _ _ _ ?_
    exact { h with
      appr := rfl
      ph := fun b => (h.ph b).move rfl rfl id rfl rfl (fun _ => signed_cons P a) (fun _ => id) fun _ _ => id }
  · refine Rat.le_trans (le_of_eq' ((E_run_map _ _ _ _ _).trans (E_read C n uY _ _ _ _ _ _))) ?_
    refine Rat.le_trans ?_ (le_of_eq' (E_pure _ _).symm)
    have k2 := h.read i 0 e.held _ rfl fun x hx => .inl hx
    have : (ans C s i 0).map (·.1) = if i ∈ s.given then some (.key (C.pk s.k)) else none := by simp only [ans]; split <;> rfl
    dsimp only
    rw [k2.2, this]; exact hf _ _ _ k2.1

/-- **The ideal execution is the single-party game with presignatures**, with no error. -/
theorem ideal_single (C : Cls Ky Pk Sp In X O HX HY) (P : Pol Pt) (n : Nat) (uY : List HY) :
    Realizes 0 (ideal C.prg P C.x0 uY (C.src n)) (simA P n) (C.single P n uY) :=
  Le.of_sim (R := LL C P n uY) (R' := RR C P n uY) (Inv C P n) (fun f f' hf _ => by
      refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans ?_ (le_of_eq' (E_map _ _ _).symm))
      dsimp only [Res.par, Cls.src, Cls.single, oracle]
      simp only [E_bind, E_map, E_pure]
      refine E_mono _ fun k => E_mono _ fun xs => ?_
      exact hf _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ z => (by cases z),
        fun _ => rfl, fun _ _ => rfl, fun _ z => (by cases z), fun _ _ z => (by cases z), fun _ _ z => (by cases z),
        fun _ => .idle rfl rfl (by simp)⟩)
    (fun ⟨_, _, _⟩ ⟨_, _⟩ q h f f' hf _ => hon_step h q f f' hf) fun ⟨_, _, _⟩ ⟨_, _⟩ q h f f' hf h0 => adv_step h q f f' hf h0

end Frm.Inv
