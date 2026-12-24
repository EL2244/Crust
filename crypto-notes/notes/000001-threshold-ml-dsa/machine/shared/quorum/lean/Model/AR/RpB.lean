import Model.AR.RpNeed
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
set_option linter.unusedVariables false
variable {K : Kem1} {c : Cx} {α β γ δ : Type} {x y : SB K} {z z' : RW K} {σ : Sh K} {s : RWorld K} {h : Nat} {P : RProc K} {u : Msg}
  {ρ : Rec K} {D : RAns K × RWorld K → SB K → Prop}

theorem rpBindN {T : BP K α} {T' : M K β} {k : α → BP K γ} {k' : β → M K δ} {F : γ → SB K → Prop}
    {Q : α → SB K → β → RW K → Prop} {S : γ → SB K → δ → RW K → Prop} (h : Tri c No T T' x z Q)
    (H : ∀ a y b v, Q a y b v → Tri c F (k a) (k' b) y v S) : Tri c F (T.bind k) (T'.bind k') x z S :=
  Tri.bind (h.mono (fun _ _ _ _ q => q) fun _ _ q => q.elim) H
theorem rpVia {Q A Q' A' τ α β : Type} (T : Prog Q A α) (k : α → Prog Q A β) (f : τ → Q → Prog Q' A' (A × τ)) (t : τ) :
    (T.bind k).via f t = (T.via f t).bind fun r => (k r.1).via f r.2 := by
  have assoc : ∀ {a b d : Type} (T : Prog Q' A' a) (k : a → Prog Q' A' b) (l : b → Prog Q' A' d),
      (T.bind k).bind l = T.bind fun a => (k a).bind l := fun T k l => by
    induction T with
    | ret a => rfl
    | ask q f ih => simp only [Prog.bind, ih]
    | coin d f ih => simp only [Prog.bind, ih]
  induction T generalizing t with
  | ret a => rfl
  | ask q g ih => simp only [Prog.bind, Prog.via, assoc, ih]
  | coin d g ih => simp only [Prog.bind, Prog.via, ih]
theorem rpLocBind (T : BP K α) (k : α → BP K β) :
    loc c.cd c.nk c.cm σ (T.bind k) = (loc c.cd c.nk c.cm σ T).bind fun a => loc c.cd c.nk c.cm σ (k a) := funext fun t => rpVia T k _ t
theorem rpHash (H : RInv c s x σ z) (q : PCall) : Tri c No (hashP q) (loc c.cd c.nk c.cm σ (hashP q)) x z fun a y b v =>
    b = a ∧ RInv c s y σ v ∧ Grow x y ∧ Hs y q a := by
  unfold hashP Prog.map; rw [rpLocBind]
  exact rpBindN (rpRo H rfl) fun a y b v ⟨e, H1, g, l⟩ => Tri.ret ⟨by rw [e], H1, g, a, l, rfl⟩
theorem rpShadow (H : RInv c s x σ z) (h : Nat) : σ.w.procs[h]? = (s.procs[h]?).map eraseP := by rw [H.shadow]; simp [erase]
theorem rpSig (H : RInv c s x σ z) : σ = { σ with w := erase s } := by rw [← H.shadow]
theorem rpNameR (hs : Same x z) (h : Nat) : z.x.1.name h = x.1.name h := by rw [hs.rest]; rfl
theorem rpRefuse {j : Option Id} (H : RInv c s x σ z) (hP : s.procs[h]? = some P) (nf : ¬ Corrupted c.U P.p) :
    Tri c D (rrefuse s h P j) (sNo σ h (eraseP P) j) x z (Rel c) :=
  Tri.ret ⟨rfl, rpDead (Q := { P with dead := true }) H hP nf (rpSame P) (.inl rfl) (H.procs P (List.mem_of_getElem? hP) nf).dead_t⟩

theorem AtRest.says {cur} (R : AtRest c s x σ P u ρ) (I : Inv0 c cur s x σ z) : Says c s x P u ρ := I.says R.core
theorem AtRest.grow (R : AtRest c s x σ P u ρ) (g : Grow x y) : AtRest c s y σ P u ρ :=
  ⟨R.core.grow (.refl s) g, R.anc, R.sent.imp_right fun ⟨m, hs, a, b, d⟩ =>
    ⟨m, hs, a.grow (.refl s) g, b.grow R.core.pk_lt g, by rw [g.name b.lt]; exact d⟩⟩
theorem AtRest.msg (R : AtRest c s x σ P u ρ) (I : Inv c none s x σ z) (sl : Sealed c.U x P)
    (ho : (look x.1.opened (x.1.name P.sk)).isSome) : ∃ m, look σ.msgs (x.1.name P.sk) = some m ∧ m.1.ent = u.ent := by
  obtain ⟨ids, l, nm, _⟩ := SealedAt.isVk sl
  obtain ⟨m, e⟩ := Option.isSome_iff_exists.1 ((I.msgs _ _ _ _).2 (nm ▸ ho))
  obtain ⟨Q, hs, ρ', G⟩ := (I.true_msg _ _ e).resolve_right (nm ▸ I.toInv0.base.not_gone R.core sl)
  obtain ⟨ids', l', nm', _⟩ := SealedAt.isVk G.sealed
  have n := nm'.symm.trans G.name
  obtain ⟨u', co, em, _⟩ := G.sent.core
  have T := I.toInv0.base.twinC co R.core (by injection n) (by injection n)
  exact ⟨m, nm ▸ e, by rw [em, T.2.1]⟩

theorem rpReceive {xr : RReply} {sum : Bytes} {rc : List Y} {k : Common → Y → RP K} {k' : Common → Y → Vec → SP K} (H : RInv c s x σ z)
    (hP : s.procs[h]? = some P) (R : AtRest c s x σ P u ρ)
    (hk : ∀ y z' th last, RInv c s y σ z' → AtRest c s y σ P u ρ → Got c y P xr sum rc th → (P.round ≠ 2 → last = u.ent) →
      Tri c D (k { xr.x.com with aux := [rc] } th) (k' { xr.x.com with aux := [rc] } th last) y z' (Rel c)) :
    Tri c D (receive c.U s h P xr sum rc k) (sReceive c.cd c.U c.nk c.cm σ h (eraseP P) xr sum rc k') x z (Rel c) := by
  unfold receive sReceive
  refine rpBindN (rpRo H rfl) ?_
  rintro q y q' v ⟨eq, H1, g1, lq⟩
  cases eq
  have R1 := R.grow g1
  have sm : Tri c No (if P.round = 2 then Prog.ret (decide (sum = [])) else getBit (K := K) (.sum P.sk sum))
      (loc c.cd c.nk c.cm σ (if (eraseP P).round = 2 then Prog.ret (decide (sum = [])) else getBit (K := K) (.sum (eraseP P).sk sum))) y v
      fun a y' a' v' => a' = a ∧ RInv c s y' σ v' ∧ Grow y y' ∧
        (a = true → P.round = 2 ∨ (Sealed c.U y' P ∧ (look y'.1.opened (y'.1.name P.sk)).isSome)) := by
    by_cases r2 : P.round = 2
    · rw [if_pos r2, if_pos (show (eraseP P).round = 2 from r2)]; exact Tri.ret ⟨rfl, H1, .refl y, fun _ => .inl r2⟩
    · rw [if_neg r2, if_neg (show ¬ (eraseP P).round = 2 from r2)]
      refine (rpSum H1 P.sk sum).mono (fun a y' a' v' ⟨e, H2, g, o⟩ => ⟨e, H2, g, fun t => .inr ?_⟩) fun _ _ d => d
      obtain ⟨_, _, _, sl, _⟩ := (R1.grow g).sent.resolve_left r2
      obtain ⟨_, _, nm, _⟩ := SealedAt.isVk sl
      have := o t; rw [nm] at this
      exact ⟨sl, by rw [nm]; exact this⟩
  refine rpBindN sm ?_
  rintro ok y2 ok' v2 ⟨eo, H2, g2, so⟩
  cases eo
  by_cases a : rc.length = (listed c.U P.hd P.round).length ∧ rc[(listed c.U P.hd P.round).idxOf P.i]? = some q.y ∧ ok = true
  · rw [if_neg (not_not_intro a), if_neg (show ¬ ¬ (rc.length = (listed c.U (eraseP P).hd (eraseP P).round).length ∧
      rc[(listed c.U (eraseP P).hd (eraseP P).round).idxOf (eraseP P).i]? = some q.y ∧ ok = true) from not_not_intro a)]
    refine rpBindN (rpHash H2 _) ?_
    rintro th y3 th' v3 ⟨et, H3, g3, hh⟩
    cases et
    have R3 := (R1.grow g2).grow g3
    have G : Got c y3 P xr sum rc th := ⟨⟨q, g3.ro _ _ (g2.ro _ _ lq), a.2.1⟩, a.1, (so a.2.2).imp_right fun ⟨b, d⟩ =>
      ⟨b.grow (R1.grow g2).core.pk_lt g3, by rw [g3.name b.lt]; exact twSome (fun _ => g3.opened _ _) d⟩, hh⟩
    refine Tri.get (hk y3 v3 th _ H3 R3 G fun r2 => ?_)
    obtain ⟨sl, ho⟩ := G.sum.resolve_left r2
    obtain ⟨m, e, em⟩ := R3.msg H3.inv sl ho
    unfold lastEnt; rw [show (eraseP P).sk = P.sk from rfl, rpNameR H3.inv.same, e]; exact em
  · rw [if_pos a, if_pos (show ¬ (rc.length = (listed c.U (eraseP P).hd (eraseP P).round).length ∧
      rc[(listed c.U (eraseP P).hd (eraseP P).round).idxOf (eraseP P).i]? = some q.y ∧ ok = true) from a)]
    exact rpRefuse H2 hP (la_nf R.core.static)

theorem rpChecks {nm : Tn} {snd : List Id} {e : Id → Vec} {tags : Id → Bytes} {xr sum rc th} (H : RInv c s x σ z) (_ : AtRest c s x σ P u ρ)
    (_ : Got c x P xr sum rc th) (_ : ∀ j ∈ snd, j ≠ P.i → j ∈ others c.U P) :
    Tri c No (checks P.pk P.i P.th nm snd e tags) (loc c.cd c.nk c.cm σ (checks P.pk P.i P.th nm snd e tags)) x z fun ok y ok' v =>
      ok' = ok ∧ RInv c s y σ v ∧ Grow x y ∧ (∀ j, ok j = true → j ∈ snd ∧ j ≠ P.i) ∧
      ∀ j, ok j = true → isVal (y.1.name (P.pk j)) = false → (look y.1.priv (y.1.name (P.pk j), .echo nm j P.i P.th (e j))).isSome :=
  rpChecks0 H
theorem rpJudge {a : At} {nm pre ok e len e'} (hC : ∀ j, a.C j = true) (h : a.judge [] nm pre ok e len = .ok e') :
    pre ∧ (∀ j ∈ a.G, j ≠ a.i → ok j = true) ∧ FitV a.f a.G e len ∧ e' = e := by
  unfold At.judge at h
  split at h
  · cases h
  rename_i p
  split at h
  · cases h
  rename_i fa
  split at h
  case isFalse => cases h
  rename_i ft
  cases h
  exact ⟨Classical.not_not.1 p, fun j hj ne => byContradiction fun n =>
    List.filter_eq_nil_iff.1 fa j hj (decide_eq_true ⟨ne, fun v => n v.1⟩), ft, rfl⟩
theorem rpChecked {th nm snd e ok} (a : ∀ j, ok j = true → j ∈ snd ∧ j ≠ P.i)
    (b : ∀ j, ok j = true → isVal (y.1.name (P.pk j)) = false → (look y.1.priv (y.1.name (P.pk j), .echo nm j P.i th (e j))).isSome)
    (t : ∀ j ∈ snd, j ≠ P.i → ok j = true) : Checked y.1 P th nm snd e ok := by
  refine ⟨fun j => ?_, fun j hj ne => b j (t j hj ne)⟩
  by_cases q : j ∈ snd ∧ j ≠ P.i
  · rw [decide_eq_true q]; exact t j q.1 q.2
  · rw [decide_eq_false q]; exact Bool.eq_false_iff.2 fun w => q (a j w)
theorem rpOk {v : Verdict} {k : (Id → Vec) → RP K} {k' : (Id → Vec) → SP K} (H : RInv c s x σ z) (hP : s.procs[h]? = some P)
    (nf : ¬ Corrupted c.U P.p) (hk : ∀ e, v = .ok e → Tri c D (k e) (k' e) x z (Rel c)) : Tri c D (ronOk s h P v k) (sOk σ h (eraseP P) v k') x z (Rel c) := by
  cases v with
  | drop => simp only [ronOk, sOk]; exact rpRefuse (j := none) H hP nf
  | complain j => simp only [ronOk, sOk]; exact rpRefuse (j := some j) H hP nf
  | ok e => simp only [ronOk, sOk]; exact hk e rfl
theorem rpEcho {nm : Tn} {len : Nat × Nat} {xr : RReply} {sum rc th} {k : (Id → Vec) → RP K} {k' : (Id → Vec) → Priv → SP K} {sent : Vec}
    (H : RInv c s x σ z) (hP : s.procs[h]? = some P) (R : AtRest c s x σ P u ρ) (G : Got c x P xr sum rc th)
    (hk : ∀ y z' ok e, RInv c s y σ z' → AtRest c s y σ P u ρ → Got c y P xr sum rc th → EchoOk c y P P.th nm sent len xr ok e →
      Tri c D (k e) (k' e { xr.x.prv with ok := ok }) y z' (Rel c)) :
    Tri c D (echoIn c.U s h P P.th nm sent len xr k) (sEcho c.cd c.U c.nk c.cm σ h (eraseP P) P.th nm sent len xr k') x z (Rel c) := by
  unfold echoIn sEcho
  refine rpBindN (rpChecks H R G fun j a b => at_others a b) ?_
  rintro ok y ok' v ⟨eo, H1, g, a, b⟩
  cases eo
  by_cases cl : Clean (P.at c.U).G xr.x.com
  · rw [if_neg (not_not_intro cl), if_neg (show ¬ ¬ Clean ((eraseP P).at c.U).G xr.x.com from not_not_intro cl)]
    exact rpOk H1 hP (la_nf R.core.static) fun e ev => hk y v ok e H1 (R.grow g) (G.grow R.core.pk_lt g)
      ⟨rpChecked a b (rpJudge (fun _ => rfl) ev).2.1, cl, ev⟩
  · rw [if_pos cl, if_pos (show ¬ Clean ((eraseP P).at c.U).G xr.x.com from cl)]; exact rpRefuse H1 hP (la_nf R.core.static)
theorem rpSpread {nm : Tn} {xr : RReply} {sum rc th} {k : (Id → Vec) → RP K} {k' : (Id → Vec) → Priv → SP K} {sent : Vec}
    (H : RInv c s x σ z) (hP : s.procs[h]? = some P) (R : AtRest c s x σ P u ρ) (G : Got c x P xr sum rc th)
    (hk : ∀ y z' ok e, RInv c s y σ z' → AtRest c s y σ P u ρ → Got c y P xr sum rc th → SpreadOk c y P P.th nm sent xr ok e →
      Tri c D (k e) (k' e { xr.x.prv with ok := ok }) y z' (Rel c)) :
    Tri c D (spreadIn c.U s h P P.th nm sent xr k) (sSpread c.cd c.U c.nk c.cm σ h (eraseP P) P.th nm sent xr k') x z (Rel c) := by
  unfold spreadIn sSpread
  refine rpBindN (rpChecks H R G fun j a b => at_others a b) ?_
  rintro ok y ok' v ⟨eo, H1, g, a, b⟩
  cases eo
  by_cases cl : Clean [] xr.x.com
  · rw [if_neg (not_not_intro cl), if_neg (not_not_intro cl)]
    exact rpOk H1 hP (la_nf R.core.static) fun e ev => hk y v ok e H1 (R.grow g) (G.grow R.core.pk_lt g)
      ⟨rpChecked a b (rpJudge (fun _ => rfl) ev).2.1, cl, ev⟩
  · rw [if_pos cl, if_pos cl]; exact rpRefuse H1 hP (la_nf R.core.static)

end E2E.AR
