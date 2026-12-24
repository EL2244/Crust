import Model.TR.EzB
set_option autoImplicit true
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K] {c : Cx} {x y : SB K} {z : RW K} {σ : Sh K} {s s' : RWorld K} {P : RProc K}

theorem RInv.resh (R : RInv c s x σ z) : RInv c s x { σ with w := erase s } z := by rw [← R.shadow]; exact R
theorem okay_of {a : RAns K} (R : RInv c s' x { σ with w := erase s' } z) : Post c (.ret (a, s')) x (Okay c x σ z) :=
  Post.ret fun _ B => R.both B (.of_eq rfl _)
theorem okay_ask (R : RInv c s x σ z) {α : Type} {T : BP K α} {φ : α → RAns K} (hT : AllQ Dry T) :
    Post c (T.map fun a => (φ a, s)) x (Okay c x σ z) := (Post.dry hT).map fun _ _ p _ B => R.resh.both B (.of_eq p _)
theorem RInv.add (R : RInv c s x σ z) (B : Both x z y z') {l : List (Party × RRAp)} {u : List Nat} (pi : PInv c s y σ P)
    (len : s.procs.length < c.np) (N : NewP x y fun k => Dull k ∨ ∃ e per, k.2 = .nonce e per ∧ y.1.name P.sv = .der k.1 (.sv e per) ∧
      ∀ v, look y.1.priv k = some v → P.nonce = v.y) :
    RInv c { s with okRun := l, idle := u, procs := s.procs ++ [P] } y
      { σ with w := erase { s with okRun := l, idle := u, procs := s.procs ++ [P] } } z' := by
  have I := R.inv.toInv0
  have ex : Ext s { s with okRun := l, idle := u, procs := s.procs ++ [P] } :=
    ⟨fun _ _ h => h, fun _ _ h => h, List.prefix_rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
  refine ⟨R.inv.frame B ⟨ex, rfl, rfl, rfl, fun _ h => .inl h, .inl rfl, .inl ⟨rfl, rfl⟩, fun Q h => ?_,
    fun Q h => ⟨Q, List.mem_append_left _ h, rfl, rfl⟩, by simp [List.countP_append], fun _ _ _ h => h⟩ (.inl rfl)
    (erase { s with okRun := l, idle := u, procs := s.procs ++ [P] }) rfl [] (fun _ h => nomatch h) (N.mono fun k a => ?_), rfl,
    fun Q h => ?_, by show (s.procs ++ [P]).length ≤ _; simp; omega⟩
  · exact (List.mem_append.1 h).elim (fun h => (I.stat Q h).grow ex B.grow) fun h => List.mem_singleton.1 h ▸ pi.static.grow ex (.refl y)
  · rcases a with a | ⟨e, per, a, b, d⟩
    · exact a.allowed
    · refine ⟨fun _ _ _ q => (by rw [a] at q; cases q), fun _ _ _ q => (by rw [a] at q; cases q), fun _ _ _ _ _ q => (by rw [a] at q; cases q),
        fun _ _ v q w => ?_, fun _ _ _ q => (by rw [a] at q; cases q)⟩
      rw [a] at q; cases q
      exact ⟨P, List.mem_append_right _ List.mem_cons_self, d v w, b⟩
  · rcases List.mem_append.1 h with h | h
    · exact (R.procs Q h).frame I B ex (erase { s with okRun := l, idle := u, procs := s.procs ++ [P] }) List.prefix_rfl []
    · rw [List.mem_singleton.1 h]
      have G : Ground c s y σ := ⟨I.base.grow B.grow B.sound rfl, I.rids, I.ground.named,
        fun Q h => let ⟨P, u, ρ, a, b⟩ := I.two Q h; ⟨P, u, ρ, a.grow (.refl s) B.grow, b⟩⟩
      exact (Mono.quiet (z := z') (z' := z') ex (.refl y) _ (I.rids ▸ List.prefix_rfl) [] rfl rfl rfl (fun _ h => h) fun _ h => h).pinv G pi
theorem okay_hello (R : RInv c s x σ z) (l : List (Party × RRAp)) {p hd name per seed} (A : RAdmit c.U s p hd name)
    (h1 : p.2.val < (c.U.com p.1).N) (h2 : (c.U.com p.1).cor p.2 = false) (hk : hd.kind = .reshare → p.1 = hd.newDesc → hd.kh.isSome)
    (len : s.procs.length < c.np) : Post c (rhello c.U { s with okRun := l } p hd name per seed) x (Okay c x σ z) :=
  (post_hello R.inv.sound p hd name per seed).mono fun r y ⟨nc, cts, sv, e, D⟩ z' B => by
    have st := hello_static R.inv.toInv0.base B.grow A h1 h2 hk D
    obtain ⟨k, v, _, _, _, d4, d5, d6, _, d9⟩ := D
    rw [e]
    exact R.add B (u := s.idle) ⟨st, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, fun _ q => (by cases q),
      fun _ => rfl⟩ len (d9.mono fun k' q => .inr ⟨k.1, per, by rw [q], by rw [q]; exact d4, fun w a => by
        rw [q] at a; cases d5.symm.trans a; exact d6.symm⟩)
theorem okay_drop (R : RInv c s x σ z) {h : Nat} (hP : s.procs[h]? = some P) :
    RInv c (s.put h { P with dead := true }) x { σ with w := erase (s.put h { P with dead := true }) } z := by
  have := R.drop hP; rwa [R.shadow, ← erase_put] at this

theorem keeps_easy (c : Cx) (q : RCmd K) (h : EasyCmd q) : Keeps c q := fun s x σ z R => by
  have st : Post c (still s) x (Okay c x σ z) := okay_of R.resh
  have st' : ∀ s' : RWorld K, s' = { s with okRun := s'.okRun, appr := s'.appr } → (∀ a ∈ s'.appr, a ∈ s.appr) →
      Post c (still s') x (Okay c x σ z) := fun s' e ha => by
    rw [e]
    exact okay_of (R.world ⟨fun _ _ h => h, fun _ _ h => h, List.prefix_rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
      rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ (fun a h => .inl (ha a h)) fun _ _ _ h => h)
  cases q with
  | hash => exact easy_tri h R ((AllQ.getY (by trivial)).map _) (okay_ask R (.getY (by trivial)))
  | ro q =>
    rw [easy_eq h R.shadow]
    simp only [rstep, Prog.map]; rw [loc_bind]
    have e : ((loc c.cd c.nk c.cm σ (getBig (.ro q))).bind fun b => loc c.cd c.nk c.cm σ (.ret (RAns.big b, s))).bind
        (fun r => .ret (r.1, { σ with w := erase r.2 })) =
        (loc c.cd c.nk c.cm σ (getBig (.ro q))).bind fun b => (.ret (RAns.big b, { σ with w := erase s }) : SP K) :=
      funext fun _ => ez_sim _ _ _
    rw [e]
    refine Tri.bind (Tri.ro q R.inv.same R.inv.sound R.inv.toInv0.used_known) fun a y b v ⟨e, B, N⟩ =>
      Tri.ret ⟨by rw [e], R.resh.both B (N.mono fun k ⟨_, u, w⟩ => ?_)⟩
    refine ⟨fun _ _ _ _ e => ?_, fun _ _ _ _ _ e => ?_, fun _ _ e => ?_⟩ <;> rw [e] at u <;>
      rcases (opens_cases w).2 with a | a | a <;> rw [a] at u <;> cases u
  | ek => exact easy_tri h R ((AllQ.getEk (by trivial)).map _) (okay_ask R (.getEk (by trivial)))
  | okRun => exact easy_tri h R trivial (st' _ rfl fun _ h => h)
  | withdraw => exact easy_tri h R trivial (st' _ rfl fun _ h => (List.mem_filter.1 h).1)
  | setEk p e =>
    refine easy_tri h R trivial ?_
    simp only [rstep]; split
    · rename_i q
      refine okay_of (R.world ⟨fun _ _ h => h, fun p' e' h => ?_, List.prefix_rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
        rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ (fun _ h => .inl h) fun _ _ _ h => h)
      have : p' ≠ p := fun u => by rw [u, q.2] at h; cases h
      simp only [upd, this, if_false]; exact h
    · exact st
  | approve p a =>
    refine easy_tri h R ?_ ?_ <;> simp only [rstep] <;> split
    · trivial
    · trivial
    · exact st
    · rename_i q
      refine okay_of (R.world ⟨fun _ _ h => h, fun _ _ h => h, List.prefix_rfl, fun _ h => h, fun _ h => h, fun _ h => h,
        fun _ h => List.mem_cons_of_mem _ h⟩ rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ (fun b hb => ?_)
        fun _ _ _ h => (List.mem_cons.1 h).resolve_left fun e => by cases e)
      rcases List.mem_cons.1 hb with rfl | hb
      · exact .inr fun u => q (.inl u)
      · exact .inl hb
  | task p hd name per seed =>
    refine easy_tri h R ?_ ?_ <;> simp only [rstep] <;>
      generalize (if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2) = i <;> split
    · trivial
    · split
      · exact .fail
      · split
        · exact plain_hello _ _ _ _ _ _
        · split
          · exact plain_hello _ _ _ _ _ _
          · trivial
    · exact st
    · rename_i e
      have e := Classical.not_not.1 e
      split
      · exact Post.fail
      · rename_i len
        have len := Nat.lt_of_not_le len
        split
        · rename_i kb; exact okay_hello R s.okRun e.2.2.1 e.1 e.2.1 (fun q => by rw [kb] at q; cases q) len
        · split
          · rename_i u hu
            refine okay_hello R _ e.2.2.1 e.1 e.2.1 (fun q q' => ?_) len
            have g : RGrants p hd name u.2 := (by simpa using List.find?_some hu : _ ∧ _).2
            unfold RGrants at g; rw [if_neg (by rw [q]; exact fun e => by cases e)] at g
            exact (g.2.2 q').2.2
          · exact st
  | drop n =>
    refine easy_tri h R ?_ ?_ <;> simp only [rstep] <;> split
    · trivial
    · trivial
    · rename_i P e; exact okay_of (okay_drop R e)
    · exact st
  | copy n =>
    refine easy_tri h R ?_ ?_ <;> simp only [rstep] <;> split
    · split
      · exact .fail
      · trivial
    · trivial
    · rename_i P e
      split
      · exact Post.fail
      · rename_i len
        exact okay_of (R.add (.refl R.inv.same R.inv.sound) (l := s.okRun) (R.procs P (List.mem_of_getElem? e)) (Nat.lt_of_not_le len)
          (.of_eq rfl _))
    · exact st
  | handed n tags =>
    refine easy_tri h R ?_ ?_ <;> simp only [rstep] <;> split
    · split
      · trivial
      · unfold rhanded; dsimp only; split
        · trivial
        · exact (AllQ.each fun _ _ => .getBit (by rfl)).bind fun _ => trivial
    · trivial
    · rename_i P e
      split
      · exact st
      · unfold rhanded; dsimp only; split
        · exact st
        · exact (Post.dry (AllQ.each fun _ _ => .getBit (by rfl))).bind fun _ y p => Post.ret fun _ B =>
            okay_drop (R.both B (.of_eq p _)) e
    · exact st
  | _ => exact h.elim

end E2E.TR
