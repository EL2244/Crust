import Model.AR.FiG
import Model.AR.Box
import Model.AR.FmE
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {x : SB K} {z : RW K} {P : RProc K}

theorem fi_bind {α β γ δ : Type} {T : BP K α} {T' : M K β} {k : α → BP K γ} {k' : β → M K δ} {F : γ → SB K → Prop}
    {Q : α → SB K → β → RW K → Prop} {S : γ → SB K → δ → RW K → Prop} (h : Tri c No T T' x z Q)
    (H : ∀ a y b v, Q a y b v → Tri c F (k a) (k' b) y v S) : Tri c F (T.bind k) (T'.bind k') x z S := Tri.bind h.no H
theorem fi_binds_new (rid th : Y) (rk : List (Id × Nat)) :
    Post c (binds c.U P rid th rk) x fun _ y => NewP x y fun k => ∀ e u, k.2 ≠ .nonce e u := by
  refine Post.newP (A := fun k => ∀ e u, k ≠ .nonce e u) ?_
  unfold binds
  refine (AllQ.each fun _ _ => .getH (.inl rfl)).bind fun _ => (AllQ.each fun _ _ => (AllQ.getBig ?_).map _).bind fun _ =>
    (AllQ.each fun _ _ => (AllQ.getBig ?_).map _).map _ <;> exact .inr ⟨trivial, _, _, rfl, fun _ _ e => by cases e⟩
theorem fi_alts (hs : Same x z) (al rid ns cts) : newAlts c.U al z.x.1 P rid ns cts = newAlts c.U al x.1 P rid ns cts := by
  have e : ∀ tk y j i p ct, TrueCt z.x.1 tk y j i p ct = TrueCt x.1 tk y j i p ct := fun tk y j i p ct => by
    rw [hs.eq]; unfold TrueCt; simp only [re_priv x.1 _ _ (k := (_, .nonce _ _)) rfl]; rfl
  unfold newAlts; simp only [e, jn_name hs]
theorem fi_kix (hs : Same x z) (al) : kix al z.x.1 P = kix al x.1 P := by funext j; unfold kix; rw [jn_name hs]
theorem fi_plan (hs : Same x z) (al rid) : planS c.U al z.x.1 P rid = planS c.U al x.1 P rid := by
  unfold planS; rw [fi_kix hs, jn_name hs]
theorem fi_with (hs : Same x z) (al kn) : withAlt c.U al z.x.1 P kn = withAlt c.U al x.1 P kn := by unfold withAlt; rw [fi_kix hs]
theorem FiCx.reads {s σ h Q rid ns cts m} (F : FiCx c s x σ z h P Q rid ns cts m) : ∀ e ∈ badCalls c.U Q, ∀ b,
    (ans x.1 (x.1.name e.1) (fcall rid b e.2.1 e.2.2.1 e.2.2.2)).isSome ∧
      (readable (gkey x.1 (x.1.name e.1) (fcall rid b e.2.1 e.2.2.1 e.2.2.2)) = true ∨
        gkey x.1 (x.1.name e.1) (fcall rid b e.2.1 e.2.2.1 e.2.2.2) ∉ z.used ∨
        gkey x.1 (x.1.name e.1) (fcall rid b e.2.1 e.2.2.1 e.2.2.2) ∈ z.known) := fun d hd b => by
  have hd := List.mem_filter.1 hd
  obtain ⟨J, _, _, _, f, _⟩ := F.says.join
  have v := jn_val f (fcalls_nodup F.fst.st.ok Q.pk Q.rk F.says.rk.1) hd.1
  refine ⟨by cases b; (obtain ⟨_, g, _⟩ := v.1; rw [g]; rfl); (obtain ⟨_, g, _⟩ := v.2; rw [g]; rfl), ?_⟩
  have un : keyOfC x.1 rid b d ∉ z.used ∨ keyOfC x.1 rid b d ∈ z.known := byContradiction fun no => no <| .inl fun hu => by
    obtain ⟨Q', rid', a, q⟩ := (used_plan F.I0 hu rfl).resolve_left fun g => no (.inr g.1)
    obtain ⟨e, he, q⟩ := List.mem_map.1 q
    obtain ⟨d', hd', hc', b', rfl⟩ := plan_mem.1 he
    have := ((F.keyInv (r := [])).key_slot (Q' := eraseP Q) (FiCx.two_old a) F.two_new hd' hd.1 hc' q.symm).2.2.2.1
    rw [show (c.U.par Q.hd).C (far Q.i d) = false from this] at hd; cases hd.2
  unfold keyOfC at un
  cases e : x.1.name d.1 with
  | val y =>
    unfold gkey; dsimp only
    cases o : x.1.owner y (fcall rid b d.2.1 d.2.2.1 d.2.2.2) with
    | none => exact .inl rfl
    | some n =>
      obtain ⟨g, g1, rfl⟩ := Option.map_eq_some_iff.1 o
      have op : (look x.1.opened g.1).isSome := by rw [(F.I0.sound.own g (List.mem_of_find?_eq_some g1)).1]; rfl
      exact .inr ((Classical.em _).elim (fun q => .inr (F.I0.used_known _ q op)) .inl)
  | _ => rw [e] at un; exact .inr un

theorem keeps_first (c : Cx) (h : Nat) (ns : Id → Y) (cts : Id → K.CT) (rc : List Y) : Keeps c (.first h ns cts rc) := fun s x σ z H _ nf => by
  simp only [rstep, sstep0, H.shadow, erase_get]
  cases hP : s.procs[h]? with
  | none => exact Tri.ret ⟨rfl, H⟩
  | some P =>
    simp only [Option.map_some]
    by_cases a : P.dead = true ∨ P.rid.isSome = true
    · rw [if_pos a, if_pos (show (eraseP P).dead = true ∨ (eraseP P).rid.isSome = true from a)]; exact Tri.ret ⟨rfl, H⟩
    rw [if_neg a, if_neg (show ¬ ((eraseP P).dead = true ∨ (eraseP P).rid.isSome = true) from a)]
    have np : ¬ Corrupted c.U P.p := nf _ (by simp [AX.partySlot, hP])
    have q := H.procs P (List.mem_of_getElem? hP) np
    have nr : P.rid = none := by cases e : P.rid with | none => rfl | some _ => exact absurd (.inr (by rw [e]; rfl)) a
    have id := q.idle nr (Bool.eq_false_iff.2 fun e => a (.inl e))
    unfold rfirst sFirst; dsimp only
    rw [show keysUp c.U c.cap σ.w (eraseP P) ns cts rc = keysUp c.U c.cap s P ns cts rc by rw [H.shadow]; rfl]
    refine fi_bind (Tri.keysUp H.inv.same H.inv.sound q.static) ?_
    rintro u x₁ u' z₁ ⟨rfl, B₁, _, N₁, ku⟩
    have H₁ := H.both B₁ (.of_eq N₁ _)
    match u', ku with
    | none, _ => exact Tri.ret ⟨rfl, H₁.drop hP⟩
    | some (rid, th, pk, rk), ku =>
      obtain ⟨ku, cp⟩ := ku rid th pk rk rfl
      have st₁ := q.static.grow (.refl s) B₁.grow
      have nv : isVal (x₁.1.name P.sv) = false := by obtain ⟨_, _, _, _, _, _, e, _⟩ := st₁.draw; rw [e]; rfl
      dsimp only
      refine fi_bind (((Tri.loc (plain_binds c.U P rid th rk) B₁.same B₁.sound).post (Post.binds B₁.sound st₁.sv_lt nv)).post
        (fi_binds_new rid th rk)) ?_
      rintro bd x₂ bd' z₂ ⟨⟨⟨rfl, B₂, _, N₂⟩, sd⟩, N₂'⟩
      have H₂ := H₁.both B₂ fun k w g => (N₂ k w g).elim .inl fun e => (N₂' k w g).imp_right fun e' =>
        ⟨e.2, fun _ _ _ _ _ r => (by have := e.1; rw [r] at this; cases this), e'⟩
      refine Tri.bindL (Tri.fetch B₂.same B₂.sound) ?_
      rintro kn x₃ z₃ ⟨B₃, _, _, _, fe, N₃⟩
      have H₃ := H₂.both B₃ (N₃.mono fun k e => ⟨fun _ _ _ _ r => (by rw [r] at e; cases e.1), e.2, fun _ _ r => (by rw [r] at e; cases e.1)⟩)
      have st₂ := st₁.grow (.refl s) B₂.grow
      have st₃ := st₂.grow (.refl s) B₃.grow
      have ku₃ := (ku.grow st₁ B₂.grow).grow st₂ B₃.grow
      have sj := av_step_join (R := alone (c.U.par P.hd) P.i) (i := P.i) st₃.place (by simp [alone]) P.ω (t := P.t) (by rw [id.2.1]; rfl)
        ⟨fun _ => true, kn, P.share⟩
      obtain ⟨m, sm⟩ : ∃ m, ((alone (c.U.par P.hd) P.i).step P.ω P.t (.join P.i ⟨fun _ => true, kn, P.share⟩)).1 = .msg m :=
        ⟨_, congrArg (·.1) sj⟩
      rw [sm]; dsimp only
      generalize eQ : ({ P with
        pk := pk, rk := rk, seeds := bd'.1, rid := some rid, rc := rc, th := th, round := 2
        t := ((alone (c.U.par P.hd) P.i).step P.ω P.t (.join P.i ⟨fun _ => true, kn, P.share⟩)).2 } : RProc K) = Q
      have co := Core.first (c := c) (s := fiW s h Q rid) (st₃.grow (fi_ext ..) (.refl x₃)) id ku₃ (fi_rid_mem ..) (sd.grow st₂.sv_lt B₃.grow) fe
        sm P.sk Q eQ.symm
      have eE : ({ eraseP P with pk := pk, rk := rk, seeds := bd'.1, rid := some rid, rc := rc, th := th, round := 2 } : RProc K) = eraseP Q := by
        rw [← eQ, sj]; simp only [eraseP, id.2.1]
        congr 2; funext j; simp [upd, RunSt.init]
      have F : FiCx c s x₃ σ z₃ h P Q rid ns cts m := ⟨H₃, hP, nr, by rw [← eQ]; exact ⟨rfl, rfl⟩, by
        rw [← eQ]
        exact ⟨st₃.congr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ku₃.old, rfl, th, ku₃.seen, ku₃.hrid, ku₃.rcpt, ku₃.len, ku₃.own, ku₃.hth,
          ku₃.new, fun _ _ => rfl, ku₃.rk_places, ku₃.rks⟩, co, by rw [← eQ], cp⟩
      have eS : ∀ r, ({ σ with
          w := { σ.w.put h (eraseP Q) with rids := if rid ∈ σ.w.rids then σ.w.rids else σ.w.rids ++ [rid] }
          two := eraseP Q :: σ.two, alts := σ.alts ++ newAlts c.U σ.alts x₃.1 (eraseP Q) rid ns cts, rest := r ++ σ.rest } : Sh K) =
          fiS c s x₃ σ h Q rid ns cts r := fun r => by
        unfold fiS fiW; rw [H.shadow, ← erase_put]; rfl
      refine Tri.get ?_
      rw [eE, fi_alts B₃.same, fi_plan B₃.same, fi_kix B₃.same]
      refine Tri.bindR (jn_read (P := Q) B₃.same ⟨rfl, rfl, rfl⟩ F.reads) fun kn' v ⟨M, f⟩ => ?_
      rw [fi_with B₃.same]
      refine Tri.bindR (R := fun a u => a.1 = m ∧ RInv c (fiW s h Q rid) x₃ (fiS c s x₃ σ h Q rid ns cts a.2) u) ?_ fun a u ⟨e2, R⟩ =>
        Tri.ret ⟨by rw [e2], ?_⟩
      · have := fi_peek F M f
        rw [← eS []] at this
        subst eQ; exact this
      · rw [← eS] at R; exact R

end E2E.AR
