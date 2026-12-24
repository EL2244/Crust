import Model.AR.FmD
import Model.AR.BxG
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {cur cur' : Option (RProc K)} {s s' : RWorld K} {x y : SB K} {σ σ' : Sh K} {z z' : RW K} {P Q : RProc K}

theorem Moves.refl (I : Inv0 c cur s x σ z) (g : Grow x y) : Moves c σ s s y :=
  ⟨.refl s, rfl, rfl, rfl, fun _ h => .inl h, .inl rfl, .inl ⟨rfl, rfl⟩, fun Q h n => (I.stat Q h n).grow (.refl s) g,
    fun Q h => ⟨Q, h, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ h => h⟩
theorem Inv0.keepH (I : Inv0 c cur s x σ z) (M : Mono s x σ z s' y σ' z') (so : Sound y) (same : Same y z') (mv : Moves c σ s s' y)
    (e : σ' = { σ with w := σ'.w, recs := σ'.recs, frecs := σ'.frecs, shown := σ'.shown, precs := σ'.precs }) (hw : σ'.w.rids = σ.w.rids)
    (h1 : z'.w.1 = z.w.1) (h2 : z'.w.2.1 = z.w.2.1) (h3 : z'.w.2.2.2 = z.w.2.2.2) (hu : z'.used = z.used)
    (hk : ∀ k ∈ z'.known, k ∈ z.known ∨ (look y.1.opened k.1).isSome ∨ Hot y k.1) (kn : StaysKnown c cur s x σ cur' s' y σ')
    (sh : ∀ k ∈ σ'.shown, k ∈ σ.shown ∨ (valAt y.1 k.1 k.2).isSome) (S : Seals c cur' s' y σ')
    (hp : NewP x y (Allowed c cur' s' y σ' z')) : Inv0 c cur' s' y σ' z' := by
  have F : Hold c cur s x σ z s' y σ' z' := ⟨I, M, I.base.grow M.grow so mv.disk, by rw [e]⟩
  have E : SameI σ σ' := by rw [e]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  exact { toInvS := F.invS same (by rw [hw, I.rids, mv.rids]) E.two (by rw [e]) E.burnt mv.stat mv.keep kn sh S hp
          toInvG := F.invGH E.toSameG same mv.rids mv.cnt hu (.of_eq h3) fun k h => (hk k h).imp_right fun q => .inr (.inl q)
          toInvI := F.invI E mv hw h1 h2 h3 }
theorem Inv0.keep (I : Inv0 c cur s x σ z) (M : Mono s x σ z s' y σ' z') (so : Sound y) (same : Same y z') (mv : Moves c σ s s' y)
    (e : σ' = { σ with w := σ'.w, recs := σ'.recs, frecs := σ'.frecs, shown := σ'.shown, precs := σ'.precs }) (hw : σ'.w.rids = σ.w.rids)
    (h1 : z'.w.1 = z.w.1) (h2 : z'.w.2.1 = z.w.2.1) (h3 : z'.w.2.2.2 = z.w.2.2.2) (hu : z'.used = z.used)
    (hk : ∀ k ∈ z'.known, k ∈ z.known ∨ (look y.1.opened k.1).isSome) (kn : StaysKnown c cur s x σ cur' s' y σ')
    (sh : ∀ k ∈ σ'.shown, k ∈ σ.shown ∨ (valAt y.1 k.1 k.2).isSome) (S : Seals c cur' s' y σ')
    (hp : NewP x y (Allowed c cur' s' y σ' z')) : Inv0 c cur' s' y σ' z' :=
  I.keepH M so same mv e hw h1 h2 h3 hu (fun k h => (hk k h).imp_right .inl) kn sh S hp
theorem Mono.box (g : Grow x y) (hw : z'.w = z.w) (hu : z'.used = z.used) (hk : z'.known = z.known) : Mono s x σ z s y σ z' :=
  Mono.quiet (.refl s) g σ.w List.prefix_rfl [] (by rw [hw]) (by rw [hw]) (by rw [hw]) (fun _ h => hu ▸ h) fun _ h => hk ▸ h
structure SkOnly (s s' : RWorld K) : Prop where
  rest : s' = { s with procs := s'.procs }
  back : ∀ Q' ∈ s'.procs, ∃ Q ∈ s.procs, Q' = { Q with sk := Q'.sk }
  fwd : ∀ Q ∈ s.procs, ∃ k, { Q with sk := k } ∈ s'.procs
  cnt : s.procs.countP (·.rid.isSome) ≤ s'.procs.countP (·.rid.isSome)
theorem SkOnly.refl (s : RWorld K) : SkOnly s s := ⟨rfl, fun Q h => ⟨Q, h, rfl⟩, fun Q h => ⟨Q.sk, h⟩, Nat.le_refl _⟩
theorem static_sk (h : Static c s x P) (k : Nat) : Static c s x { P with sk := k } := by cases h; constructor <;> assumption
theorem SkOnly.moves (S : SkOnly s s') (I : Inv0 c cur s x σ z) (e : Ext s s') (g : Grow x y) : Moves c σ s s' y :=
  ⟨e, by rw [S.rest], by rw [S.rest], by rw [S.rest], fun a h => .inl (by rw [S.rest] at h; exact h), .inl (by rw [S.rest]),
    .inl ⟨by rw [S.rest], by rw [S.rest]⟩, fun Q' h n => by
      obtain ⟨Q, a, q⟩ := S.back Q' h; rw [q] at n ⊢; exact static_sk ((I.stat Q a n).grow e g) _,
    fun Q h => let ⟨_, a⟩ := S.fwd Q h; ⟨_, a, rfl, rfl⟩, S.cnt, fun _ _ _ h => by rw [S.rest] at h; exact h⟩
theorem Inv0.left (I : Inv0 c cur s x σ z) (M : Mono s x σ z s' y σ' z') (sk : SkOnly s s') (so : Sound y) (same : Same y z')
    (e : σ' = { σ with recs := σ'.recs, frecs := σ'.frecs, precs := σ'.precs }) (ez : z' = { z with x := z'.x }) (kn : StaysKnown c cur s x σ cur' s' y σ')
    (S : Seals c cur' s' y σ') (hp : NewP x y (Allowed c cur' s' y σ' z')) : Inv0 c cur' s' y σ' z' :=
  I.keep M so same (sk.moves I M.ext M.grow) (by rw [e]) (by rw [e]) (by rw [ez]) (by rw [ez]) (by rw [ez]) (by rw [ez])
    (fun k h => .inl (by rw [ez] at h; exact h)) kn (fun k h => .inl (by rw [e] at h; exact h)) S hp
theorem Both.mono (B : Both x z y z') (e : Ext s s') (w : RWorld K) (hw : σ.w.rids <+: w.rids) (l : List (GK K)) :
    Mono s x σ z s' y { σ with w := w, shown := l ++ σ.shown } z' :=
  Mono.quiet e B.grow w hw l (by rw [B.w]) (by rw [B.w]) (by rw [B.w]) (fun _ h => B.used ▸ h) B.known.1
theorem Inv0.frame (I : Inv0 c cur s x σ z) (B : Both x z y z') (mv : Moves c σ s s' y) (cu : cur = none ∨ cur = cur') (w : RWorld K)
    (hw : w.rids = s.rids) (l : List (GK K)) (hl : ∀ k ∈ l, (valAt y.1 k.1 k.2).isSome)
    (hp : NewP x y (Allowed c cur' s' y { σ with w := w, shown := l ++ σ.shown } z')) :
    Inv0 c cur' s' y { σ with w := w, shown := l ++ σ.shown } z' :=
  have M := B.mono (σ := σ) mv.ext w (by rw [hw, I.rids]; exact List.prefix_rfl) l
  I.keep M B.sound B.same mv rfl (hw.trans I.rids.symm) (by rw [B.w]) (by rw [B.w]) (by rw [B.w]) B.used
    (fun k h => (B.known.2 k h).imp_right (B.opened ▸ ·)) (known_same I.ground M cu)
    (fun k h => (List.mem_append.1 h).elim (fun q => .inr (hl k q)) .inl)
    (seals_keep I M (I.base.grow B.grow B.sound mv.disk) cu rfl rfl B.pend.1 B.opened B.link B.vk) hp
theorem Inv.frame (I : Inv c cur s x σ z) (B : Both x z y z') (mv : Moves c σ s s' y) (cu : cur = none ∨ cur = cur') (w : RWorld K)
    (hw : w.rids = s.rids) (l : List (GK K)) (hl : ∀ k ∈ l, (valAt y.1 k.1 k.2).isSome)
    (hp : NewP x y (Allowed c cur' s' y { σ with w := w, shown := l ++ σ.shown } z')) :
    Inv c cur' s' y { σ with w := w, shown := l ++ σ.shown } z' :=
  { toInv0 := I.toInv0.frame B mv cu w hw l hl hp, msgs := by rw [B.opened]; exact I.msgs
    burns := by rw [B.opened]; exact fun r i ids l h => (I.burns r i ids l h).imp_right (·.grow B.grow)
    warm := I.warm.grow I.sound B.grow }
theorem Inv.frame0 (I : Inv c cur s x σ z) (B : Both x z y z') (mv : Moves c σ s s' y) (cu : cur = none ∨ cur = cur')
    (hp : NewP x y (Allowed c cur' s' y σ z')) : Inv c cur' s' y σ z' := I.frame B mv cu σ.w I.rids [] (fun _ h => nomatch h) hp
theorem PInv.frame (h : PInv c s x σ P) (I : Inv0 c cur s x σ z) (B : Both x z y z') (e : Ext s s') (w : RWorld K) (hw : s.rids <+: w.rids)
    (l : List (GK K)) : PInv c s' y { σ with w := w, shown := l ++ σ.shown } P := (B.mono e w (I.rids ▸ hw) l).pinv I.ground h
theorem PInv.frame0 (h : PInv c s x σ P) (I : Inv0 c cur s x σ z) (B : Both x z y z') (e : Ext s s') : PInv c s' y σ P :=
  h.frame I B e σ.w (I.rids ▸ List.prefix_rfl) []

theorem Inv0.setw (I : Inv0 c cur s x σ z) (w : RWorld K) (hw : w.rids = s.rids) : Inv0 c cur s x { σ with w := w } z :=
  I.frame (.refl I.same I.sound) (.refl I (.refl x)) (.inr rfl) w hw [] (fun _ h => nomatch h) (.of_eq rfl _)
theorem Inv.setw (I : Inv c cur s x σ z) (w : RWorld K) (hw : w.rids = s.rids) : Inv c cur s x { σ with w := w } z :=
  { toInv0 := I.toInv0.setw w hw, msgs := I.msgs, burns := I.burns, warm := I.warm }
theorem PInv.setw (h : PInv c s x σ P) (I : Inv0 c cur s x σ z) (w : RWorld K) (hw : w.rids = s.rids) : PInv c s x { σ with w := w } P :=
  h.frame I (.refl I.same I.sound) (.refl s) w (hw ▸ List.prefix_rfl) []

theorem erase_get (h : Nat) : (erase s).procs[h]? = (s.procs[h]?).map eraseP := List.getElem?_map
theorem erase_put (h : Nat) (P : RProc K) : erase (s.put h P) = (erase s).put h (eraseP P) := by simp only [erase, RWorld.put, List.map_set]
theorem RInv.both (R : RInv c s x σ z) (B : Both x z y z') (N : NewP x y Dull) : RInv c s y σ z' :=
  ⟨R.inv.frame0 B (.refl R.inv.toInv0 B.grow) (.inl rfl) (N.mono fun _ d => d.allowed), R.shadow,
    fun P h n => (R.procs P h n).frame0 R.inv.toInv0 B (.refl s), R.len⟩
theorem RInv.allow (R : RInv c s x σ z) (B : Both x z y z') (N : NewP x y (Allowed c none s y σ z')) : RInv c s y σ z' :=
  ⟨R.inv.frame0 B (.refl R.inv.toInv0 B.grow) (.inl rfl) N, R.shadow, fun P h n => (R.procs P h n).frame0 R.inv.toInv0 B (.refl s), R.len⟩
theorem RInv.world (R : RInv c s x σ z) (e : Ext s s') (h1 : s'.procs = s.procs) (h2 : s'.disk = s.disk) (h3 : s'.rids = s.rids)
    (h4 : s'.marks = s.marks) (h5 : s'.kgs = s.kgs) (h6 : s'.bats = s.bats ∧ s'.blocks = s.blocks)
    (h7 : ∀ a ∈ s'.appr, a ∈ s.appr ∨ a.2.M.head? ≠ some 255) (h8 : ∀ hd p k, .wrote hd p k ∈ s'.log → .wrote hd p k ∈ s.log) :
    RInv c s' x { σ with w := erase s' } z :=
  have B := Both.refl R.inv.same R.inv.sound
  ⟨R.inv.frame B ⟨e, h2, h3, h4, h7, .inl h5, .inl h6, fun Q h n => (R.inv.stat Q (h1 ▸ h) n).grow e (.refl x),
      fun Q h => ⟨Q, h1 ▸ h, rfl, rfl⟩, by rw [h1]; exact Nat.le_refl _, h8⟩ (.inl rfl) (erase s') h3 [] (fun _ h => nomatch h) (.of_eq rfl _),
    rfl, fun P h n => (R.procs P (h1 ▸ h) n).frame R.inv.toInv0 B e (erase s') (h3 ▸ List.prefix_rfl) [], h1 ▸ R.len⟩
theorem countP_set {α : Type} (p : α → Bool) {l : List α} {h : Nat} {a b : α} (e : l[h]? = some a) (hp : p a = true → p b = true) :
    l.countP p ≤ (l.set h b).countP p := by
  induction l generalizing h with
  | nil => cases e
  | cons u l ih =>
    cases h with
    | zero => cases e; simp only [List.set_cons_zero, List.countP_cons]; cases q : p a <;> simp [q, hp]
    | succ n => simp only [List.set_cons_succ, List.countP_cons]; exact Nat.add_le_add_right (ih e) _
theorem moves_putF (I : Inv0 c cur s x σ z) (g : Grow x y) {h : Nat} {P' : RProc K} (hP : s.procs[h]? = some P)
    (st : ¬ Corrupted c.U P'.p → Static c s y P')
    (e : P'.nonce = P.nonce ∧ P'.sv = P.sv) (hr : P.rid.isSome → P'.rid.isSome) : Moves c σ s (s.put h P') y := by
  have ex : Ext s (s.put h P') := ⟨fun _ _ h => h, fun _ _ h => h, List.prefix_rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  refine ⟨ex, rfl, rfl, rfl, fun _ h => .inl h, .inl rfl, .inl ⟨rfl, rfl⟩, fun Q a n => ?_, fun Q a => ?_, countP_set _ hP hr, fun _ _ _ h => h⟩
  · rcases List.mem_or_eq_of_mem_set a with a | rfl
    · exact (I.stat Q a n).grow ex g
    · exact (st n).grow ex (.refl y)
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 a
    by_cases u : h = i
    · subst u; rw [hP] at hi; cases hi
      exact ⟨P', List.mem_iff_getElem?.2 ⟨h, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hP).1⟩, e⟩
    · exact ⟨Q, List.mem_iff_getElem?.2 ⟨i, (List.getElem?_set_ne u).trans hi⟩, rfl, rfl⟩
theorem moves_put (I : Inv0 c cur s x σ z) (g : Grow x y) {h : Nat} {P' : RProc K} (hP : s.procs[h]? = some P) (st : Static c s y P')
    (e : P'.nonce = P.nonce ∧ P'.sv = P.sv) (hr : P.rid.isSome → P'.rid.isSome) : Moves c σ s (s.put h P') y :=
  moves_putF I g hP (fun _ => st) e hr
theorem RInv.putF (R : RInv c s x σ z) {h : Nat} {P' : RProc K} (hP : s.procs[h]? = some P) (pi : ¬ Corrupted c.U P'.p → PInv c s x σ P')
    (e : P'.nonce = P.nonce ∧ P'.sv = P.sv) (hr : P.rid.isSome → P'.rid.isSome) :
    RInv c (s.put h P') x { σ with w := σ.w.put h (eraseP P') } z := by
  have B := Both.refl R.inv.same R.inv.sound
  have mv := moves_putF R.inv.toInv0 (.refl x) hP (fun n => (pi n).static) e hr
  refine ⟨R.inv.frame B mv (.inl rfl) (σ.w.put h (eraseP P')) R.inv.rids [] (fun _ h => nomatch h) (.of_eq rfl _), by rw [erase_put, R.shadow], fun Q a n => ?_,
    by show (s.procs.set h P').length ≤ _; rw [List.length_set]; exact R.len⟩
  refine PInv.frame ?_ R.inv.toInv0 B mv.ext (σ.w.put h (eraseP P')) (R.inv.rids ▸ List.prefix_rfl) []
  rcases List.mem_or_eq_of_mem_set a with a | rfl
  · exact R.procs Q a n
  · exact pi n
theorem RInv.put (R : RInv c s x σ z) {h : Nat} {P' : RProc K} (hP : s.procs[h]? = some P) (pi : PInv c s x σ P')
    (e : P'.nonce = P.nonce ∧ P'.sv = P.sv) (hr : P.rid.isSome → P'.rid.isSome) :
    RInv c (s.put h P') x { σ with w := σ.w.put h (eraseP P') } z := R.putF hP (fun _ => pi) e hr
theorem RInv.drop (R : RInv c s x σ z) {h : Nat} (hP : s.procs[h]? = some P) :
    RInv c (s.put h { P with dead := true }) x { σ with w := σ.w.put h (eraseP { P with dead := true }) } z :=
  R.putF hP (fun n => have q := R.procs P (List.mem_of_getElem? hP) n
    ⟨by cases q.static; constructor <;> assumption, fun _ q => (by cases q), fun _ _ q => (by cases q), q.dead_t⟩) ⟨rfl, rfl⟩ id
theorem RInv.wake (R : RInv c s x σ z) (q : RCmd K) : RInv c (s.wake q) x { σ with w := σ.w.wake q } z := by
  have k : ∀ l, RInv c { s with idle := l } x { σ with w := { σ.w with idle := l } } z := fun l => by
    have := R.world (s' := { s with idle := l }) ⟨fun _ _ h => h, fun _ _ h => h, List.prefix_rfl, fun _ h => h, fun _ h => h,
      fun _ h => h, fun _ h => h⟩ rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ (fun _ h => .inl h) fun _ _ _ h => h
    rw [R.shadow]; exact this
  have e : σ.w.idle = s.idle := by rw [R.shadow]; rfl
  cases q <;> first | exact R | (simp only [RWorld.wake, e]; exact k _)

end E2E.AR
