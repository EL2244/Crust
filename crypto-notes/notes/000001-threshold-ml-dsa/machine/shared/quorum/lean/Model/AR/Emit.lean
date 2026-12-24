import Model.AR.EmY
import Model.AR.Box
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx}

section
variable {s : RWorld K} {x y : SB K} {σ σ' : Sh K} {z v : RW K} {h : Nat} {P : RProc K} {m : Inner} {hs : List Nat} {ρ : Rec K}
theorem em_count (l : List (RProc K)) (h : Nat) (A B : RProc K) (e : A.rid = B.rid) :
    (l.set h A).countP (·.rid.isSome) = (l.set h B).countP (·.rid.isSome) := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih => cases h <;> simp only [List.set, List.countP_cons, e, ih]
theorem em_sk_after (hh : h < s.procs.length) (rid : Y) (sk₀ k : Nat) : EmSk (after s h P rid sk₀) (after s h P rid k) := by
  refine ⟨rfl, fun Q' hQ => ?_, fun Q hQ => ?_, Nat.le_of_eq (em_count _ _ _ _ rfl)⟩
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hQ
    have hn : (s.procs.set h _)[n]? = _ := hn
    by_cases e : h = n
    · subst e; rw [List.getElem?_set_self hh] at hn; cases hn
      exact ⟨_, List.mem_of_getElem? (List.getElem?_set_self hh), rfl⟩
    · rw [List.getElem?_set_ne e] at hn
      exact ⟨Q', List.mem_of_getElem? (i := n) (by show (s.procs.set h _)[n]? = _; rw [List.getElem?_set_ne e]; exact hn), rfl⟩
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hQ
    have hn : (s.procs.set h _)[n]? = _ := hn
    by_cases e : h = n
    · subst e; rw [List.getElem?_set_self hh] at hn; cases hn
      exact ⟨k, List.mem_of_getElem? (List.getElem?_set_self hh)⟩
    · rw [List.getElem?_set_ne e] at hn
      exact ⟨Q.sk, List.mem_of_getElem? (i := n) (by show (s.procs.set h _)[n]? = _; rw [List.getElem?_set_ne e]; exact hn)⟩
theorem em_core_world {u : Msg} (h : Core c s x P u ρ) (l pr) : Core c { s with log := l, procs := pr } x P u ρ := by
  induction h with
  | first a b d e f g i sk Q q =>
    have a' : Static c { s with log := l, procs := pr } x _ := ⟨a.ok, a.place, a.hon, a.party, a.slot, a.idx, a.admit, a.kh, a.load, a.pk_lt, a.cts_places, a.draw, a.noload⟩
    exact .first a' b d e f g i sk Q q
  | run _ a b Q q ih => exact .run ih a b Q q
  | pass _ a b d e Q q ih => exact .pass ih a b d e Q q
  | seed _ a b d e f g i j Q q ih => exact .seed ih a b d e f g i j Q q
  | tz _ a b d e f g i Q q ih => exact .tz ih a b d e f g i Q q
  | tee _ a b d e f g Q q ih => exact .tee ih a b d e f g Q q
  | loaded _ a b d e f g Q q ih => exact .loaded ih a b d e f g Q q
  | storedK _ a b d e f g Q q ih => exact .storedK ih a b d e f g Q q
  | storedR _ a b d e f Q q ih => exact .storedR ih a b d e f Q q
theorem em_pinv_log (z₀ : RW K) {rid : Y} {k : Nat} {Q : RProc K} (hq : PInv c s x σ Q) (B : Ground c (after s h P rid k) x σ) :
    PInv c (after s h P rid k) x σ Q := by
  have ex : Ext s (after s h P rid k) :=
    ⟨fun _ _ h => h, fun _ _ h => h, List.prefix_rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
  have B₀ : Ground c s x σ := ⟨B.toBase.grow (.refl x) B.sound rfl, B.rids, B.named, fun Q h =>
    let ⟨P, u, ρ, a, b⟩ := B.two Q h; ⟨P, u, ρ, em_core_world a s.log s.procs, b⟩⟩
  exact (em_mono (z := z₀) (z' := z₀) ex (.refl x) (.refl σ) (.of rfl)).pinv B₀ hq
def emOut (h : Nat) (P : RProc K) (rid : Y) (vt : List (Id × Bytes)) (hh : List Bytes) (k : Nat) (σ : Sh K) (a : Bytes) : RAns K × Sh K :=
  (.sealed vt hh a, { σ with w := { σ.w.put h (eraseP { P with sk := k, round := P.round + 1 }) with
    log := .tagged P.hd rid P.i (P.round + 1) P.th :: σ.w.log } })
noncomputable def emLast (U : Setup) (P : RProc K) : List Id :=
  if Leaves U P then peers U P.hd P.i (P.round + 1) else []
theorem em_sEmit (hρ : ρ.P = eraseP P) (ph : Msg) (k₀ : Nat) : sEmit c.cd c.U c.cap c.nk c.cm σ h ρ ph hs =
    (loc c.cd c.nk c.cm σ (tagHashes P P.th false (emLast c.U P))).bind fun hh =>
    (sVtags c.cd c.U c.cap c.nk c.cm (eraseP P) P.th false (peers c.U P.hd P.i (P.round + 1)) σ).bind fun r =>
    (loc c.cd c.nk c.cm r.2 (getH (.vkey P.th P.i false ((peers c.U P.hd P.i (P.round + 1)).map fun j => (j, P.pk j))))).bind fun k =>
    .get fun b =>
    M.bind (emPick c (regSh r.2 (b.name k) { ρ with P := { eraseP { P with sk := k₀, round := P.round + 1 } with sk := k } }) b (b.name k)
      { ρ with P := { eraseP { P with sk := k₀, round := P.round + 1 } with sk := k } } (holder ph ρ.tl))
      fun u => (loc c.cd c.nk c.cm u.2 (getBytes (.seal k P.th P.i false u.1 hs))).bind fun a => .ret (emOut h P ρ.rid r.1 hh k u.2 a) := by
  obtain ⟨Q, _, _, _, _⟩ := ρ
  dsimp only at hρ; subst hρ; rfl
theorem em_assoc {Q A α β γ : Type} (T : Prog Q A α) (k : α → Prog Q A β) (l : β → Prog Q A γ) :
    (T.bind k).bind l = T.bind fun a => (k a).bind l := by
  induction T with
  | ret a => rfl
  | ask q f ih => simp only [Prog.bind, ih]
  | coin d f ih => simp only [Prog.bind, ih]
theorem em_emit (rid : Y) : emit c.U s h P rid m hs =
    (tagHashes P P.th false (emLast c.U P)).bind fun hh =>
    (each (fun j => (getBig (.eval (P.pk j) (.vtag P.i j P.th false))).map fun b : Big => (j, b.take 64))
      (peers c.U P.hd P.i (P.round + 1))).bind fun vt =>
    (getH (.vkey P.th P.i false ((peers c.U P.hd P.i (P.round + 1)).map fun j => (j, P.pk j)))).bind fun k =>
    (getBytes (.seal k P.th P.i false m hs)).map fun a => (RAns.sealed vt hh a, after s h P rid k) := by
  unfold emit wrap
  simp only [Prog.map, em_assoc, Prog.bind]
  rfl
theorem em_dull (P : RProc K) (a : Y) (w : Wt) (G : List Id) : AllQ (DryOr fun k => ∃ a j i, k = .thash a j i) (tagHashes P a w G) :=
  AllQ.each fun _ _ => (AllQ.getH (.inl rfl)).bind fun _ => (AllQ.getBig (.inr ⟨trivial, _, _, rfl, _, _, _, rfl⟩)).map _
theorem em_end {s₁ : RWorld K} {k : Nat} {ρ' : Rec K} (hh : h < s.procs.length) (ln : s.procs.length ≤ c.np) (B : Ground c s₁ x σ)
    (A : Anc σ P) {y' σ'' v'}
    (E : EmEnd c s₁ x σ z (after s h P ρ.rid k) { P with sk := k, round := P.round + 1 } m hs ρ' y' σ'' v')
    (sh : σ.w.put h (eraseP P) = (erase s).put h (eraseP P)) 
    (rest : ∀ (h' : Nat) Q, h' ≠ h → s.procs[h']? = some Q → ¬ Corrupted c.U Q.p → PInv c s₁ x σ Q)
    (vt hl a) : RInv c (after s h P ρ.rid k) y' (emOut h P ρ.rid vt hl k σ'' a).2 v' := by
  have I := E.inv
  have H : EmSh σ'' (emOut h P ρ.rid vt hl k σ'' a).2 := ⟨rfl, rfl, fun _ _ h => h⟩
  have M := em_mono (.refl (after s h P ρ.rid k)) (.refl y') H (.of (z := v') (z' := v') (y := y') rfl)
  refine ⟨⟨em_same I.toInv0 (.refl y') H rfl (.of rfl) I.same I.sound (fun _ _ _ _ _ h => h) rfl rfl (fun _ h _ _ => .inl h) fun _ _ h => .inl h,
    I.msgs, I.burns, I.warm⟩, ?_, fun Q hQ nf => M.pinv I.toInv0.ground ?_, by show (s.procs.set h _).length ≤ _; rw [List.length_set]; exact ln⟩
  · have sh' := congrArg (fun u : RWorld K => u.put h (eraseP { P with sk := k, round := P.round + 1 })) sh
    have lg : σ.w.log = s.log := congrArg (·.log) sh
    simp only [RWorld.put, List.set_set] at sh'
    show ({ σ''.w.put h (eraseP { P with sk := k, round := P.round + 1 }) with log := _ :: σ''.w.log } : RWorld K) = _
    rw [E.shw, lg]; unfold RWorld.put; rw [sh']; simp [erase, after, RWorld.put, List.map_set]
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hQ
    have hn : (s.procs.set h _)[n]? = _ := hn
    by_cases e : h = n
    · subst e; rw [List.getElem?_set_self hh] at hn; cases hn
      obtain ⟨u, co⟩ := E.sent.core'
      have sy := I.toInv0.says co
      exact ⟨sy.static, fun q => (by rw [sy.rid.1] at q; cases q), fun rid q _ _ => ⟨_, u, ρ', co, Option.some.inj (sy.rid.1.symm.trans q),
        E.mono.anc A, .inr ⟨m, hs, E.sent, E.sealed, E.entry⟩, .inl rfl⟩, fun q => by rw [sy.fresh.2.1] at q; cases q⟩
    · rw [List.getElem?_set_ne e] at hn
      exact E.mono.pinv B (rest n Q (fun q => e q.symm) hn nf)
end

theorem emit_of (K : Kem1) (hA : StAdvance K) : StEmit K := fun c s x σ z h P m hs ρ ph sk₀ hh ln I S A hρ sh shape rest => by
  have B := I.toInv0.ground
  have rest' : ∀ (h' : Nat) Q, h' ≠ h → s.procs[h']? = some Q → ¬ Corrupted c.U Q.p → PInv c (after s h P ρ.rid sk₀) x σ Q := fun h' Q a b d =>
    em_pinv_log z (rest h' Q a b d) B
  have lost : ∀ k, Doom c.U (after s h P ρ.rid sk₀) → Doom c.U (after s h P ρ.rid k) := fun _ d => d.mono fun _ h => h
  rw [em_sEmit hρ ph sk₀, em_emit]; rw [hρ] at sh
  refine Tri.bind ((Tri.loc (plain_tagHashes P _ _ _) I.same I.sound).post (Post.newP (em_dull P _ _ _))) fun hl x₁ hl' z₁ q => ?_
  obtain ⟨⟨e0, b, kn, _⟩, np⟩ := q
  subst e0
  have R : EmR z x₁ z₁ := ⟨by rw [b.w], by rw [b.w], by rw [b.w], b.used, fun _ h => kn ▸ h, fun _ h => .inl (kn ▸ h)⟩
  have M₀ := em_mono (.refl (after s h P ρ.rid sk₀)) b.grow (.refl σ) R
  have L₀ : EmLI c (after s h P ρ.rid sk₀) { P with sk := sk₀, round := P.round + 1 } m hs _ x₁ σ z₁ :=
    ⟨⟨em_same I.toInv0 b.grow (.refl σ) rfl R b.same b.sound b.vk b.pend.1 b.link (fun _ h _ _ => .inl (b.opened ▸ h))
      fun k v h => (np k v h).imp_right fun q => .inl (.inr q), b.opened ▸ I.msgs,
      fun _ _ _ _ h => (I.burns _ _ _ _ (b.opened ▸ h)).imp_right (·.grow b.grow), I.warm.grow I.sound b.grow⟩, S.grow (.refl _) b.grow, A⟩
  refine Tri.bind ((em_loop hA (C := { P with sk := sk₀, round := P.round + 1 }) (Pe := eraseP P) rfl rfl _ x₁ σ z₁
    (fun _ h => h) L₀).mono (fun _ _ _ _ h => h) fun vt y d => ?_) fun vt y r v q => ?_
  · intro u hu
    obtain ⟨a, _, hu⟩ := supp_run_bind hu
    obtain ⟨b, _, hu⟩ := supp_run_bind hu
    rw [Dist.supp_pure hu]; exact lost _ d
  obtain ⟨e1, L, M, hw, sent⟩ := q
  refine Tri.bind ((Tri.vkey L.inv.same L.inv.sound _ _ _ _ (em_one L) (fun e he => ?_) (L.inv.warm.at L.inv.sound _)).mono
    (fun _ _ _ _ h => h) fun _ _ d => d.elim) fun k y₁ k' v₁ q => ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    obtain ⟨_, co⟩ := L.sent.core'
    exact em_shape ((L.inv.toInv0.says co).pk j (peers_others hj))
  obtain ⟨e2, st, o⟩ := q
  subst e2
  refine Tri.get ?_
  rw [st.same.emName]
  have T := em_tail hA L (em_sk_after hh _ sk₀ k') sent st o shape
    (fun u a => .ret (emOut h P ρ.rid r.1 hl' k' u a)) (emOut h P ρ.rid r.1 hl' k') fun _ _ => rfl
  have T' := em_mapD (D := Lost c.U) (fun a => (RAns.sealed vt hl' a, after s h P ρ.rid k')) T fun a y' d => d
  refine Tri.mono T' (fun a y' b v' q => ?_) fun _ _ d => d
  obtain ⟨a₀, e3, σ', e4, E⟩ := q
  subst e3 e4
  exact ⟨by rw [e1]; rfl, em_end (ρ := ρ) hh ln B A (E.from (M₀.trans M) hw) sh rest' _ _ _⟩

end E2E.AR
