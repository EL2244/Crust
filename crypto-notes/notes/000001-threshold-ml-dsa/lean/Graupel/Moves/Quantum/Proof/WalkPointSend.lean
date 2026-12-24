import Graupel.Moves.Quantum.Proof.WalkPointSteps
/-! # A call that sends a capsule keeps the relation -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
open Classical Finset Common Common.Hop Adaptive.Tables
open Function hiding eval
open Graupel.Reshare.Moves.Rare (Sealed Paired more marks aim coinAt keyAt)
variable {E : Evaluator} {L : Line} {kem : Kem} {n : L.Place → ℕ} (F : Prims E L kem.CT) {σ : Seeded kem} {z : (box L σ n).Coins}
  {back : Bool} {ρ ρ' : Room L} {s s' : St kem n} {b d : Seat L} {ek : Seat L → kem.EK} (G : (w : Spot L kem.CT ⊕ Pt kem) → Both L kem w)

theorem store_send (r me fresh k tid) (g : Ring kem) : store F b.2 (.send r me fresh k tid d) g =
    call (R := Need.Ans) (Need.prf (coinAt b me) (keyAt g (coinAt b me)) (.capsule me fresh k tid)) >>= fun u =>
      call (R := Need.Ans) (Need.wrap d u) >>= fun y => pure (y.1, { g with sent := put g.sent r k (some y) }) := by
  unfold coinAt; generalize h : (if me.val < 128 then Under.held b.2 else Under.hk : Under kem.CT) = u
  by_cases o : me.val < 128 <;> simp only [o, if_true, if_false] at h <;> subst h <;> simp only [store, o, if_true, if_false] <;> rfl
theorem toward_wrapped (v : Vault L kem) (c k u i) : (more v [.wrapped c k b d u]).toward i = v.toward i + (decide (d = i)).toNat := by
  by_cases e : d = i <;> simp [Vault.toward, more, e]
variable (a : Tied σ z back ρ s s') (rc : ρ.C ⊆ ρ'.C) (rk : ∀ i, (decide (d = i)).toNat + ρ'.cap i ≤ ρ.cap i)
include a rc rk
theorem Tied.pass (c k) : Tied σ z back ρ' (grow s [.wrapped c k b d false]) (grow s' [.wrapped c k b d false]) :=
  have f : Formed [(.event (.wrapped c k b d false) : Mark L kem.CT)] := fun _ m _ _ _ u => by
    cases List.mem_singleton.1 m; exact (u.elim id nofun).elim
  { a with
    like := a.like.more rfl
    view := congrArg (_ :: ·) a.view
    formed := f.append a.formed
    formed' := f.append a.formed'
    log := fun y m => (List.mem_cons.1 m).elim (· ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (a.log y m)
    fallen := fun i m => rc (a.fallen i m)
    cap := fun i => by have := a.cap i; have := rk i; simp only [grow, toward_wrapped]; omega
    slots := fun y m => let ⟨p, q, r, t⟩ := a.slots y m
      ⟨p.trans_le ((toward_wrapped ..).symm ▸ Nat.le_add_right ..), q, r, List.mem_cons_of_mem _ t⟩
    wraps := fun c k i j m => a.wraps c k i j (by simpa [grow, more] using m)
    claims := fun h k x m => a.claims h k x (by simpa [grow, more] using m)
    noted := fun e x m => let ⟨p, q, y, r, t, u⟩ := a.noted e x m; ⟨p, q, y, r, t, List.mem_cons_of_mem _ u⟩
    blind := fun h k x m => a.blind h k x (by simpa [grow, more] using m)
    aimed := fun i r me tid d m => List.mem_cons_of_mem _ (a.aimed i r me tid d (by simpa [grow] using m)) }
theorem Tied.take (fb : b ∉ s.1.v.fallen) (fd : d ∉ s.1.v.fallen) {e : Slot L n} (h : e.1 = d) (h' : e.2.val = s.1.v.toward d) (x) :
    Tied σ z back ρ' (grow ({ s.1 with used := (e, b, x) :: s.1.used }, s.2) [.wrapped ((shown σ z).2 e) ((start z).key e) b d true])
      (grow ({ s'.1 with used := (e, b, x) :: s'.1.used }, s'.2) [.wrapped ((shown σ z).2 e) 0 b d true]) := by
  subst h
  have f {c k} : Formed [(.event (.wrapped c k b e.1 true) : Mark L kem.CT)] := fun _ m _ _ _ u => by
    cases List.mem_singleton.1 m; exact (u.elim id nofun).elim
  have ne (y) (m : y ∈ s.1.used) : y.1 ≠ e := fun u => by have := (a.slots y m).1; rw [u, h'] at this; exact lt_irrefl _ this
  exact { a with
    like := a.like.more rfl
    used := congrArg (_ :: ·) a.used
    view := congrArg (_ :: ·) a.view
    formed := f.append a.formed
    formed' := f.append a.formed'
    log := fun y m => (List.mem_cons.1 m).elim (· ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (a.log y m)
    fallen := fun i m => rc (a.fallen i m)
    cap := fun i => by have := a.cap i; have := rk i; simp only [grow, toward_wrapped]; omega
    slots := fun y m => by
      rcases List.mem_cons.1 m with rfl | m
      · refine ⟨by simp [grow, toward_wrapped, h'], by simp [grow, Shell.sender], iff_of_true ?_ ⟨fb, fd⟩, List.mem_cons_self⟩
        exact Option.eq_none_iff_forall_ne_some.2 fun u i => let ⟨y, m, j⟩ := (a.coin e u i).2; ne y m j
      · obtain ⟨p, q, r, t⟩ := a.slots y m
        refine ⟨p.trans_le ((toward_wrapped ..).symm ▸ Nat.le_add_right ..), Eq.trans ?_ q, r, List.mem_cons_of_mem _ t⟩
        simp only [grow, Shell.sender, List.find?_cons, (ne y m).symm, decide_false]
    wraps := fun c k i j m => (List.mem_cons.1 m).elim (fun u => by cases u; exact ⟨_, List.mem_cons_self, rfl⟩) fun m =>
      (a.wraps c k i j m).imp fun _ => .imp_left (List.mem_cons_of_mem _)
    coin := fun e u i => (a.coin e u i).imp_right (.imp fun _ => .imp_left (List.mem_cons_of_mem _))
    sent := fun i r k c p q u v => (a.sent i r k c p q u v).imp_right (.imp fun _ => .imp_left (List.mem_cons_of_mem _))
    claims := fun h k x m o => (a.claims h k x (by simpa [grow, more] using m) o).imp fun _ => .imp_left (List.mem_cons_of_mem _)
    noted := fun e x m => let ⟨p, q, y, r, t, u⟩ := a.noted e x m; ⟨p, q, y, List.mem_cons_of_mem _ r, t, List.mem_cons_of_mem _ u⟩
    blind := fun h k x m => a.blind h k x (by simpa [grow, more] using m)
    aimed := fun i r me tid d m => List.mem_cons_of_mem _ (a.aimed i r me tid d (by simpa [grow] using m)) }
omit rc rk
/-- The new capsule enters the store of its sender. -/
theorem Tied.put {r k c key key'} {o : Option (Seat L)} (new : o = none ∧ key' = key ∨
      ∃ y ∈ s.1.used, o = some y.1.1 ∧ nameOf σ z y = .capsule c b y.1.1 ∧ key = (start z).key y.1) :
    Tied σ z back ρ ({ s.1 with v := { s.1.v with
        ring := update s.1.v.ring b { s.1.v.ring b with sent := put (s.1.v.ring b).sent r k (some (c, key)) }
        dest := update s.1.v.dest b (put (s.1.v.dest b) r k o) } }, s.2)
      ({ s'.1 with v := { s'.1.v with
        ring := update s'.1.v.ring b { s'.1.v.ring b with sent := put (s'.1.v.ring b).sent r k (some (c, key')) }
        dest := update s'.1.v.dest b (put (s'.1.v.dest b) r k o) } }, s'.2) := by
  refine a.swap { a.like with dest := by rw [a.like.dest], ring := fun i => ?_ } ⟨rfl, rfl, rfl⟩ rfl (fun i => ⟨?_, (a.dk i).2⟩) a.links
    fun i r' k' c' p q u v => ?_
  all_goals by_cases e : i = b; swap
  · simp only [update_of_ne e]; exact a.like.ring i
  · subst e; simp only [update_self]
    refine ⟨(a.like.ring i).1, (a.like.ring i).2.1, (a.like.ring i).2.2.1, fun r' k' => ?_⟩
    by_cases j : (r', k') = (r, k)
    · cases j; simp [Reshare.put]
    · simp only [Rare.put_ne j]; exact (a.like.ring i).2.2.2 r' k'
  · simp only [update_of_ne e]; exact (a.dk i).1
  · subst e; simp only [update_self]; exact (a.dk i).1
  · simp only [update_of_ne e] at u v ⊢; exact a.sent _ _ _ _ _ _ u v
  · subst e; simp only [update_self] at u v ⊢
    by_cases j : (r', k') = (r, k)
    · cases j; simp only [Reshare.put, update_self, Option.some.injEq, Prod.mk.injEq] at u v ⊢
      obtain ⟨rfl, rfl⟩ := u; exact v.2 ▸ new
    · simp only [Rare.put_ne j] at u v ⊢; exact a.sent _ _ _ _ _ _ u v
omit a in
theorem slot_eq {e : Slot L n} {j h} (u : e.1 = d) (v : e.2.val = j) : (⟨d, j, h⟩ : Slot L n) = e := by
  obtain ⟨_, _, _⟩ := e; cases u; cases v; rfl
theorem Tied.send {r me fresh k tid} (o : ρ.Lets (.inl (.key b ek (.send r me fresh k tid d)))) :
    Next F z back ρ G (.inl (.key b ek (.send r me fresh k tid d))) s s' := by
  have fb : b ∉ s.1.v.fallen := fun m => o.1 (a.fallen b m)
  have kp : Kept (coinAt (kem := kem) b me) := by unfold coinAt; split <;> trivial
  have ke : keyAt (s'.1.v.ring b) (coinAt b me) = keyAt (s.1.v.ring b) (coinAt b me) := by
    unfold coinAt; split; exacts [congrFun (a.like.ring b).2.1 _, (a.like.ring b).1]
  have rk (i) : (decide (d = i)).toNat + (ρ.next (.inl (.key b ek (.send r me fresh k tid d)))).cap i ≤ ρ.cap i :=
    (Nat.add_sub_cancel' (o.2 i)).le
  have a₁ := (a.warn (.key b ek (.send r me fresh k tid d))).read (b := b) (k := keyAt (s.1.v.ring b) (coinAt b me)) (x := .capsule me fresh k tid) kp id
  obtain ⟨u, e, e'⟩ := a.need G (b := b) (ek := ek) (k := keyAt (s.1.v.ring b) (coinAt b me)) (x := .capsule me fresh k tid) kp id (.coinKey 0 0)
  generalize hg : marks s.1.v b (coinAt b me) (keyAt (s.1.v.ring b) (coinAt b me)) (.capsule me fresh k tid) = g at a₁ e e'
  have tw (v : Vault L kem) : (more v g).toward d = v.toward d := toward_more (fun _ _ _ _ _ m => Rare.quiet_marks _ (hg ▸ m)) d
  by_cases fd : d ∈ s.1.v.fallen
  · have t := (a₁.pass (next_le _).1 rk (b := b) (kem.encaps (ek d) u).1 (kem.encaps (ek d) u).2).put (b := b) (r := r) (k := k)
      (c := (kem.encaps (ek d) u).1) (key := (kem.encaps (ek d) u).2) (.inl ⟨rfl, rfl⟩)
    have fd' : d ∈ s'.1.v.fallen := a.like.fallen ▸ fd
    refine a.close F G (y := (kem.encaps (ek d) u).1) (g := _ :: g) (g' := _ :: g) ?_ ?_ rfl rfl t
    · simp only [real, slotted, fd, not_true, false_and, dite_false, stores, store_send, serve_seq, serve_call, eval_map, eval_bind]
      erw [e]
      simp only [supply, grow, more, fd, if_true, Vault.after, not_true, decide_false]; rfl
    · simp only [shells, store_send, serve_seq, serve_call, eval_map, eval_bind]
      erw [ke, e']
      simp only [needs, supply, grow, more, fd', if_true, Vault.after, not_true, decide_false, false_and, dite_false]; rfl
  have lt : s.1.v.toward d < if d.2.val < L.n d.1 then n d.1 else 0 := by
    have := a.cap d; have := o.2 d; simp only [Door.toward, decide_true, Bool.toNat_true] at this; omega
  let y : Slot L n := ⟨d, s.1.v.toward d, lt⟩
  have fd' : d ∉ s'.1.v.fallen := a.like.fallen ▸ fd
  have t := (a₁.take (next_le _).1 rk fb fd (e := y) rfl (tw _).symm (.capsule me fresh k tid)).put (b := b) (r := r) (k := k) (key' := 0)
    (.inr ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩)
  refine a.close F G (y := (shown σ z).2 y) (g := _ :: g) (g' := _ :: g) ?_ ?_ rfl rfl t
  · obtain ⟨h, i, j, l⟩ : ∃ h, s.1.v.label b (coinAt b me) = some h ∧ s.1.v.Hidden h ∧ Early h := by
      unfold coinAt; split
      exacts [⟨_, congrArg some (if_pos rfl), ⟨fb, fb⟩, trivial⟩, ⟨_, rfl, ⟨fb, fb⟩, trivial⟩]
    rw [real, slotted, dif_pos ⟨fd, lt⟩]
    simp only [stores, store_send, serve_seq, serve_call, eval_map, eval_bind,
      supply_eq _ _ _ _ _ _ (unlogged_coined _ _ _ _ _), Rare.aim_shut i j, hg, reading, Option.elim]
    simp only [coined, l, if_true, supply, grow, more, fd, if_false, Vault.after, a.keys, not_false_iff, decide_true]; rfl
  · simp only [shells, store_send, serve_seq, serve_call, eval_map, eval_bind]
    erw [ke, e']
    have w : (grow s' g).1.v.toward d = s.1.v.toward d := (tw _).trans a.like.toward
    rw [needs, dif_pos ⟨fd', w ▸ lt⟩, slot_eq (e := y) rfl w.symm]
    simp only [Vault.after, fd', if_false]; rfl
end Graupel.Reshare.Moves.Steady.Walk
