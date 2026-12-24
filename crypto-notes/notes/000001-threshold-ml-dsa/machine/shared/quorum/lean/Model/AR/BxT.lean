import Model.AR.BxJ
/-! Keys that the adversary can know: shown, and read. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {x : SB K} {z : RW K} {σ : Sh K}
attribute [local irreducible] unifT

noncomputable def toldL (L : AK.LSt K) (h : Nat) : BA K :=
  match (look L.mk' h).getD (.val []) with
  | .val v => .bytes v | n => match look L.n.lab n with | some v => .bytes v | none => .bit false
theorem ks_tell {bx nk cm} (x : SB K) (h : Nat) (F : BA K × SB K → Rat) : (ks bx nk cm x (.tell h)).E F = F (toldL x.2.L h, x) := by
  rw [ks_L]; exact E_pure _ _
theorem toldL_hot {h : Nat} (e : Hot x (x.1.name h) ∧ (isVal (x.1.name h) = true ∨ isPair (x.1.name h) = true)) (so : Sound x) :
    ∃ v, toldL x.2.L h = .bytes v := by
  unfold toldL
  cases m : look x.2.L.mk' h with
  | none => exact ⟨_, rfl⟩
  | some n =>
    rcases e.2 with p | p
    · have f := (so.lab.fits h n m).2
      rcases val_or (x.1.name h) with ⟨v, q⟩ | q
      · rw [q] at f
        cases n <;> first | exact ⟨_, rfl⟩ | (cases f.2; done) | (cases f.2.2.2.1; done)
      · rw [q] at p; cases p
    · have a := (so.hot_iff p).1.2 e.1
      unfold AK.LSt.hot at a; rw [m, Option.bind_some] at a
      obtain ⟨v, a⟩ := Option.isSome_iff_exists.1 a
      rw [Option.getD_some]
      cases n <;> first | exact ⟨_, rfl⟩ | exact ⟨v, by simp only [a]⟩
theorem tri_tell {D} {h : Nat} (e : Hot x (x.1.name h) ∧ (isVal (x.1.name h) = true ∨ isPair (x.1.name h) = true)) (hs : Same x z)
    (so : Sound x) : Tri c D (told h) (loc c.cd c.nk c.cm σ (told h)) x z fun a y b z' =>
      b = a ∧ Both x z y z' ∧ z'.known = z.known ∧ y = x ∧ ∃ v, a = .msg {} [] [v] := by
  obtain ⟨v, q⟩ := toldL_hot e so
  have e0 : z.x.2 = x.2 := (congrArg Prod.snd hs.eq :)
  have one : ∀ D', Tri c D' (.ask (.tell h) .ret) (fun x => locImpl c.cd c.nk c.cm σ.shown x (.tell h)) x z
      fun a y b z' => a = .bytes v ∧ b = .bytes v ∧ y = x ∧ z' = z := fun _ f g H _ _ _ => by
    rw [ask_E, runR_coin (T' := fun x => locImpl c.cd c.nk c.cm σ.shown x (.tell h)) (d := kst K c.cd c.nk c.cm z.x (.tell h)) rfl]
    unfold Cx.st kse kst
    rw [ks_tell, ks_tell, e0, q]
    exact H (_, _) (_, _) ⟨rfl, rfl, rfl, rfl⟩
  exact Tri.bind (T := .ask (.tell h) .ret) (T' := fun x => locImpl c.cd c.nk c.cm σ.shown x (.tell h))
    (k := fun a => match a with | .bytes v => .ret (RAns.msg {} [] [v]) | _ => .ret .cut)
    (k' := fun a => loc c.cd c.nk c.cm σ (match a with | .bytes v => .ret (RAns.msg {} [] [v]) | _ => .ret .cut))
    (one _) fun a y b w ⟨q1, q2, q3, q4⟩ => by subst q1 q2 q3 q4; exact Tri.ret ⟨rfl, .refl hs so, rfl, rfl, v, rfl⟩
theorem tri_evalHot {D} {h : Nat} {u : KCall K} (hu : hid u = true) (ho : noOwn u = true) (hs : Same x z) (so : Sound x)
    (hk : (x.1.name h, u) ∈ z.used → (x.1.name h, u) ∈ z.known) :
    Tri c D (getBig (.eval h u)) (loc c.cd c.nk c.cm σ (getBig (.eval h u))) x z fun a y b z' =>
      (b = a ∧ Both x { z with known := z'.known } y z' ∧ y = ({ x.1 with ro := y.1.ro, priv := y.1.priv, early := y.1.early }, x.2) ∧
        z' = { z with known := z'.known, Γ := z'.Γ } ∧ (z'.known = z.known ∨ z'.known = (x.1.name h, u) :: z.known)) ∧
      valAt y.1 (x.1.name h) u = some a ∧ NewP x y fun k => k = (x.1.name h, u) := by
  have ask : ∀ D', Tri c D' (.ask (.eval h u) .ret) (fun x => locImpl c.cd c.nk c.cm σ.shown x (.eval h u)) x z fun a y b z' =>
      b = a ∧ Both x { z with known := z'.known } y z' ∧ y = ({ x.1 with ro := y.1.ro, priv := y.1.priv, early := y.1.early }, x.2) ∧
        z' = { z with known := z'.known, Γ := z'.Γ } ∧ (z'.known = z.known ∨ z'.known = (x.1.name h, u) :: z.known) := fun _ f g H _ _ _ => by
    have e : locImpl c.cd c.nk c.cm σ.shown z.x (.eval h u) = ((look' (x.1.name h, u)).bind fun v => .ret (.big v)) z.x := by
      simp only [locImpl, hu, if_true, hs.name, gkey_no _ _ ho]
    cases r : readable (x.1.name h, u) with
    | true =>
      rw [ask_E, runR_gam (T' := fun x => locImpl c.cd c.nk c.cm σ.shown x (.eval h u)) (k := (x.1.name h, u)) (φ := .big) (.inl r)
        (by simp only [e, look', r, if_true])]
      have := eval_le' (c := c) (h := h) hs so hu f (fun r => g (.big r.1, { z with Γ := r.2 }))
        fun v y Γ B q => H (_, y) (_, _) ⟨rfl, B, q, rfl, .inl rfl⟩
      rwa [gkey_no _ _ ho] at this
    | false =>
      rw [ask_E, runR_look (T' := fun x => locImpl c.cd c.nk c.cm σ.shown x (.eval h u)) (φ := .big) r hk e]
      have := eval_le' (c := c) (h := h) (z := { z with known := (x.1.name h, u) :: z.known })
        ⟨hs.tau, hs.rest, hs.pend, hs.fail, hs.gamE, hs.early⟩ so hu f
        (fun r => g (.big r.1, { z with known := (x.1.name h, u) :: z.known, Γ := r.2 }))
        fun v y Γ B q => H (_, y) (_, _) ⟨rfl, B, q, rfl, .inr rfl⟩
      rwa [gkey_no _ _ ho] at this
  have p : Post c (getBig (.eval h u)) x fun a y => valAt y.1 (x.1.name h) u = some a ∧ NewP x y fun k => k = (x.1.name h, u) :=
    Post.getBig (hid_easy hu) fun a y o => by
      obtain ⟨_, _, n, v, e, q, N⟩ := o; cases e
      exact ⟨(ans_no _ _ ho).symm.trans q, N.1.mono fun k e => by rw [e.1, gkey_no _ _ ho]⟩
  exact Tri.post (Tri.bind (T := .ask (.eval h u) .ret) (T' := fun x => locImpl c.cd c.nk c.cm σ.shown x (.eval h u))
    (k := fun a => match a with | .big b => .ret b | _ => Prog.fail)
    (k' := fun a => loc c.cd c.nk c.cm σ (match a with | .big b => .ret b | _ => Prog.fail))
    (ask _) fun a y b v ⟨q, B⟩ => by subst q; cases b <;> first | exact Tri.fail | exact Tri.ret ⟨rfl, B⟩) p

end E2E.AR
