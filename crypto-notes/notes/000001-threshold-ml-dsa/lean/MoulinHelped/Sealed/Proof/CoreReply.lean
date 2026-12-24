import MoulinHelped.Sealed.Proof.CoreDeposit
noncomputable section
namespace MoulinHelped.Sealed.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ}
open Both

/-- A step that ends the batch: the logs grow and the process drops. -/
theorem quiet_end (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) {a a' b b' : Proc G} {new x wd} (tr : True' w.g new) (A : Apart (new ++ w.s.seen))
    (ok : (w.grown i p new (.step i run x (wd, stamp a b) [])).ProcOk i (aged a b) (aged a' b')) (dead : b.live = false) :
    Both.Inv ⟨w.g, ⟨w.S.log.add (.step i run x (wd, stamp a b) []), w.S.recs, update w.S.desk i (Both.placed (w.S.desk i) p (aged a b))⟩, { w.s with seen := new ++ w.s.seen },
      { w.booked i p (aged a' b') with log := w.B.log.add (.step i run x (wd, stamp a b) []) }, w.z, w.u, w.fedX, w.opened, w.fedY, w.told⟩ m := by
  have := ((h.mono (Nat.le_succ m)).grow (i := i) (p := p) (run := run) tr A).seat (p := p) hi ok (fun _ _ _ _ _ _ _ _ _ _ _ _ u => by cases dead.symm.trans u)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ u => by cases dead.symm.trans u
  rwa [seated_grown] at this
/-- A later reply of the batch. -/
theorem step_reply (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (r handed tags sum list) :
    w.Steps i run (.inr (.give p (.reply r handed tags sum list))) m := by
  by_cases go : ∃ a, (w.S.desk i).procs p = some a ∧ a.live ∧ a.waits
  swap
  · refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl hr ok => ?_
    obtain ⟨e, -⟩ := ok.1.mended (i := i) w.B
    obtain ⟨e₁, e₂, -⟩ := (ok.1.mended (i := i) w.B).public
    have lv : (w.B.mended i a').live = a.live := by rw [e]
    refine ⟨[], ?_, nofun, fun _ => ?_⟩ <;> simp only [Proc.take, lv, e₂] <;> split_ifs with u v
    all_goals first | rfl | exact rights_pure .. | exact (go ⟨a, hl, by simpa using u, v⟩).elim
  obtain ⟨a, hl, lv, wt⟩ := go
  obtain ⟨u, -⟩ | ⟨_, a', u, hr, ok⟩ := h.procs i hi p
  · cases hl.symm.trans u
  cases hl.symm.trans u
  have sh := ok.1.mended (i := i) w.B
  obtain ⟨H, at', -, kn, ps, ag, em, sn, age, dp, sp, gave, mem, -, nq⟩ := ok.waiting lv wt
  obtain ⟨μ, qk, e⟩ : ∃ μ qk, w.B.mended i a' = { a with memory := μ, quick := qk } := ⟨_, _, sh.1⟩
  have dp' := sh.public.1
  have tk (b : Proc G) (l) (e₁ : b.live = true) (e₂ : b.waits = true) : b.take i D l (w.S.desk i).armed (.reply r handed tags sum list) = b.reply i D l r handed tags sum list := by
    simp only [Proc.take, e₁, e₂, not_true, if_false, if_true]
  have tkL := tk a (mine w.S.recs i) lv wt
  have tkR := tk (w.B.mended i a') w.shares (by rw [e]; exact lv) (sh.public.2.1.trans wt)
  have st := Core.Sent.stage (x := a.sown i) ok.2.1 sn
  have dead {b b' : Proc G} {new wd} (s : Shadow b b') (d : b.live = false) (e₁ : b.t = a.t) (e₂ : b.source = a.source) (e₃ : b.nonce = a.nonce) :
      (w.grown i p new (.step i run (.inr (.give p (.reply r handed tags sum list))) (wd, stamp a b) [])).ProcOk i (aged a b) (aged (w.B.mended i a') b') :=
    ⟨(sh.aged s).1, by show Admits i _ b.t; rw [e₁]; exact ok.2.1, by
      show (Sum.inr (i, b.source), b.nonce) ∈ _; rw [e₂, e₃]; exact List.mem_append_right _ ok.2.2.1, fun u => by cases d.symm.trans u⟩
  have due (A : Apart w.s.seen) : dueIn w.g w.K w.B i (w.B.mended i a') sum ↔ dueOut w.g w.s i a sum := by
    unfold dueIn dueOut; rw [dp', e]; dsimp only; split_ifs with c
    · rfl
    obtain ⟨-, -, -, -, -, fm⟩ := h.gave_at A at' (gave fun u => c (by rw [dp, u]; rfl))
    rw [h.whole, dp]; exact (and_iff_right fm).symm
  by_cases bad : list i ≠ base w.g (.hash (partOf handed tags sum)) ∨ ¬ dueOut w.g w.s i a sum ∨ r.request.1 ≠ []
  · refine steps_some h hl hr (tkL ▸ left_bad bad) fun A _ => ⟨.nothing, { w.B.mended i a' with live := false }, _, w.z, w.u, w.fedX, w.opened, w.fedY, w.told,
      tkR ▸ right_bad h.static.shown (by rwa [due (fun x u y v => A x (.tail _ u) y (.tail _ v))]), (sh.aged (sh.live false)).2, acts_pure ..,
      quiet_end h hi (fun y u => by cases List.mem_singleton.1 u; rfl) A (dead (sh.live false) rfl rfl rfl rfl) rfl⟩
  obtain ⟨h₁, h₂, q⟩ : list i = base w.g (.hash (partOf handed tags sum)) ∧ dueOut w.g w.s i a sum ∧ r.request.1 = [] := by
    simpa only [not_or, not_not] using bad
  have own : Owned i a.memory := em ▸ owned_at (x := a.sown i) ok.2.1
  have L := left_good (D := D) (l := mine w.S.recs i) own h₁ h₂ q
  obtain ⟨th, eth⟩ : ∃ th, base w.g (.hash (viewOf a r list)) = th := ⟨_, rfl⟩
  obtain ⟨new, en⟩ : ∃ new, [heard w.g (viewOf a r list), heard w.g (partOf handed tags sum)] = new := ⟨_, rfl⟩
  have tr : True' w.g new := en ▸ fun y u => by
    rcases List.mem_cons.1 u with rfl | u
    exacts [rfl, by cases List.mem_singleton.1 u; rfl]
  have rv : (Sum.inl (viewOf a r list), th) ∈ new ++ w.s.seen := by rw [← en, ← eth]; exact .head _
  have rp : (Sum.inl (partOf handed tags sum), list i) ∈ new ++ w.s.seen := by rw [← en, h₁]; exact .tail _ (.head _)
  have sub : w.s.seen ⊆ new ++ w.s.seen := List.subset_append_right ..
  have ext (more : Seen G) : new ++ w.s.seen ⊆ more ++ new ++ w.s.seen := by rw [List.append_assoc]; exact List.subset_append_right ..
  dsimp only at L
  rw [eth, en] at L
  generalize ey : Hop.eval (answers (ora w.g) (streams w.g w.s.keys i a.rid) (fun j e => echo w.g w.s.keys i j th e) _) _ = y at L
  let x := a.sown i
  let H' : Hist G := (r, handed) :: H
  have core (A : Apart (new ++ w.s.seen)) : ∃ y' : Out G × Memory G, rights w.g (((w.B.mended i a').take i D w.shares (w.S.desk i).armed
        (.reply r handed tags sum list)).via (w.B.mock i)) (w.z, w.u) = rights w.g ((afterInner D i (took' (w.B.mended i a') th r y'.2) y'.1).via (w.B.mock i)) (w.z, w.u) ∧ Kin y.1.1 y'.1.1 ∧ Shade y.2 y'.2 ∧
      ((∀ m, y.1.1 ≠ .sent m) ∧ ¬ ready y.2 ∨ y.1.1 = (w.A a.t x H').1.1 ∧ y.2 = (w.A a.t x H').2 ∧
        (∀ b, y.1.1 = .sent b → y.1.2 = if i ∈ echoIn y.2 0 then fun j => echo w.g w.K i j th (b.entry j) else 0) ∧
        ∀ more ev, Apart (more ++ new ++ w.s.seen) → (w.grown i p (more ++ new) ev).At i a.t x th H' ∧ (w.grown i p (more ++ new) ev).Passed i a.t x th H') := by
    have A₀ : Apart w.s.seen := fun x u y v => A x (sub u) y (sub v)
    have wh (ne : H ≠ []) : w.B.Whole .view a.th (taggers a.t (H.length + 1)) := fun j mj => by
      by_cases c : j = i
      · exact c ▸ gave ne
      · unfold dueOut at h₂
        rw [if_neg fun u => ne (List.length_eq_zero_iff.1 (by omega)), dp, h.whole] at h₂
        exact h₂.2.1 j (by simp only [mem_sdiff, mem_erase] at mj ⊢; exact ⟨⟨c, mj.1⟩, mj.2⟩)
    have said : w.Spoke a.th i (w.msg a.t x H) := by
      by_cases ne : H = []
      · exact sp ne
      · have := (h.opened A₀ at' ne (wh ne) (gave ne)).1
        rwa [show w.word a.t (a.sown i) H = _ from (sn.word (x := a.sown i) ok.2.1).1] at this
    have made {j e} (mj : j ∈ echoIn a.memory 0) : (j, i, a.th, e) ∈ w.s.made ↔ (j, i, a.th, e) ∈ w.B.made := by
      refine h.made_iff A₀ at' (wh fun ne => ?_)
      rw [em, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.1 ne] at mj; cases mj
    have R := right_good (D := D) (l := w.shares) (σ := (w.z, w.u)) h.static.shown hi h₁ ((due A₀).2 h₂) q
    have ev : viewOf (w.B.mended i a') r list = viewOf a r list := by rw [viewOf, dp', e]
    have et : (w.B.mended i a').th = a.th := by rw [e]
    dsimp only at R
    rw [ev, eth, et] at R
    obtain ⟨y₀, my, ey₀⟩ := st.2.2.2.2.2.2.2.2.2.1
    have kin := shade_step (D := D) (o := ora w.g) (κ := streams w.g w.K i a.rid) (τ := fun j e => echo w.g w.K i j th e)
      (ok := fun j e y => decide ((j ∈ G.corrupt ∨ (j, i, a.th, e) ∈ w.s.made) ∧ y = echo w.g w.K j i a.th e))
      (c := if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ => dithers w.g (a.sown i) r.sid else 0) (κ' := 0) (τ' := fun _ _ => 0)
      (ok' := fun j e y => decide ((j ∈ G.corrupt ∨ (j, i, a.th, e) ∈ w.B.made) ∧ y = echo w.g w.K j i a.th e)) (c' := blank (w.B.mended i a') i) (k := 0)
      (y := .inr (.reply r handed tags)) (l := mine w.S.recs i) (l' := w.shares) sh.2.1
      (by rw [shares, h.static.kept, mine]; simp only [List.map_map]; exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs <;> rfl)
      (fun _ _ _ u => by
        cases u
        exact ⟨lastOf_mended ok.1 (em ▸ my) (ey₀ ▸ said), fun j mj e => decide_eq_decide.2 (by rw [made (mem_erase.1 mj).2])⟩) own
    dsimp only at kin
    rw [show Hop.eval (answers (ora w.g) (streams w.g w.K i a.rid) _ _) _ = y from ey] at kin
    refine ⟨_, tkR ▸ R, kin.1, kin.2, ?_⟩
    by_cases ps' : Passes' a.memory 0 i r handed tags fun j e y => decide ((j ∈ G.corrupt ∨ (j, i, a.th, e) ∈ w.s.made) ∧ y = echo w.g w.K j i a.th e)
    · have P := reply_pass (D := D) (o := ora w.g) (κ := streams w.g w.K i a.rid) (τ := fun j e => echo w.g w.K i j th e) (l := mine w.S.recs i)
        (c := if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ => dithers w.g (a.sown i) r.sid else 0) own ps'
      dsimp only at P
      rw [show Hop.eval (answers (ora w.g) (streams w.g w.K i a.rid) (fun j e => echo w.g w.K i j th e) _) _ = y from ey] at P
      have cn : (if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ => dithers w.g (a.sown i) r.sid else 0 : Sessions.Coins G) = coinsAt w.g a.t x H r :=
        if_congr (and_congr_left fun _ => by rw [dp]; simp) rfl rfl
      have bc : w.A a.t x H' = _ := batch_cons (e := (r, handed)) q
      rw [cn, em] at P
      refine .inr ⟨P.1.trans (by rw [bc]; rfl), P.2.1.trans (by rw [bc]; rfl), P.2.2, fun more ev A' => ⟨⟨rfl, hi, ok.2.1, Tied.mono (l := new ++ w.s.seen)
        (.next r handed tags sum _ th (at'.2.2.2.mono sub) (by rw [only, if_pos (by exact dp ▸ mem)]; exact rp) rv) (ext more)⟩, fun e₀ H₀ u => ?_⟩⟩
      obtain ⟨e₁, e₂⟩ := List.cons.inj (show (r, handed) :: H = e₀ :: H₀ from u)
      subst e₁; subst e₂
      refine ⟨mem, q, sn, fun v' bf => ?_⟩
      cases Before.unique A' bf ⟨_, _, ext more rv⟩
      refine ⟨(eq_or_ne H []).imp_right wh, fun y₁ m₁ => ?_⟩
      have m₂ : y₁ ∈ lastOf a.memory 0 := em ▸ m₁
      obtain ⟨u₁, u₂⟩ := ps' y₁ m₂
      refine ⟨u₁, fun k mk hk => (made ?_).1 ((of_decide_eq_true (u₂ k mk)).1.resolve_left hk)⟩
      rw [echoIn, show lastOf a.memory 0 = some y₁ from m₂]; exact (mem_erase.1 mk).2
    · have F := reply_fail (D := D) (o := ora w.g) (κ := streams w.g w.K i a.rid) (τ := fun j e => echo w.g w.K i j th e) (l := mine w.S.recs i)
        (c := if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ => dithers w.g (a.sown i) r.sid else 0) own ps'
      dsimp only at F
      rw [show Hop.eval (answers (ora w.g) (streams w.g w.K i a.rid) (fun j e => echo w.g w.K i j th e) _) _ = y from ey] at F
      refine .inl ⟨fun m u => ?_, by rw [F.2.1, em]; exact st.2.2.2.1⟩
      rcases F.1 with v | ⟨_, v⟩ <;> cases u.symm.trans v
  have stp {b : Proc G} (d : b.memory.batch.isSome) (e₁ : b.t = a.t) (e₂ : b.rid = a.rid) : stamp a b = some (a.t, a.rid, a.age) ∧ aged a b = { b with age := a.age + 1 } := by
    have : b.depth ≠ 0 := by simp [Proc.depth, d]
    exact ⟨by rw [stamp, if_neg this, e₁, e₂], by rw [aged, if_neg this]⟩
  have lock := Core.Sent.short (x := x) ok.2.1 sn
  obtain ⟨nonces, -, rr, -⟩ := at'.2.2.2.named
  have fin {more b b' wd} {s' : Mid G} {B z' u} (A : Apart (more ++ new ++ w.s.seen)) (zs : s'.seen = more ++ new ++ w.s.seen) (s₃ : aged a b = { b with age := a.age + 1 }) (er : b.rid = a.rid)
      (ev : Event (layered D)) (eev : ev = .step i run (.inr (.give p (.reply r handed tags sum list))) (wd, some (a.t, a.rid, a.age)) [])
      (eB : B.desk = (w.grown i p (more ++ new) ev).B.desk) (eL : B.log = w.B.log.add ev) (sp : B.spoke = w.B.spoke) (sa : ∀ c, c.1 ≠ th → B.said.lookup c = w.B.said.lookup c)
      (I : Both.Inv { w.grown i p (more ++ new) ev with s := s', B := B, z := z', u := u } m) (ks : s'.keys = w.K) (tr' : True' w.g (more ++ new))
      (ok' : Both.ProcOk { w.grown i p (more ++ new) ev with s := s', B := B, z := z', u := u } i (aged a b) b') :
      Both.Inv ⟨w.g, ⟨w.S.log.add ev, w.S.recs, update w.S.desk i (Both.placed (w.S.desk i) p (aged a b))⟩, s',
        shell B (w.booked i p b').desk (w.B.log.add ev), z', u, w.fedX, w.opened, w.fedY, w.told⟩ m := by
    subst eev
    have h₀ := (h.mono (Nat.le_succ m)).grow (i := i) (p := p) (run := run) (x := .inr (.give p (.reply r handed tags sum list))) (y := (wd, some (a.t, a.rid, a.age))) tr' A
    obtain ⟨-, lin⟩ := h.stepped (run := run) (x₀ := .inr (.give p (.reply r handed tags sum list))) (wd := wd) hl ok lv wt A
    have shut {k v₀ t x' th' H₁ c' ts msg} (bg : Both.Began { w.grown i p (more ++ new) _ with s := s', B := B, z := z', u := u } i k v₀ t x' th' H₁ c' ts msg)
        (o : (w.grown i p (more ++ new) (.step i run (.inr (.give p (.reply r handed tags sum list))) (wd, some (a.t, a.rid, a.age)) [])).Opened k v₀ i)
        (l : (ages (w.S.log.add (.step i run (.inr (.give p (.reply r handed tags sum list))) (wd, some (a.t, a.rid, a.age)) [])) i x'.rid).Nodup) (e : a.rid = x'.rid) : False :=
      h₀.unopened A (lin (e ▸ l)).2 (by omega) (ext more (sub rr)) o ⟨bg.1.1, hi, bg.1.2.2.1, by have := bg.1.2.2.2; rwa [show Mid.seen _ = _ from zs] at this⟩
        (zs ▸ bg.seen) (by have := bg.2.2.2.2.1; rwa [Both.A, show Both.K _ = w.K from ks] at this) e.symm
    have := I.seat (p := p) hi ok' (fun k v₀ t x' th' H₁ c' ts msg bg o l _ _ e _ => (shut bg ?_ l (er ▸ e)).elim)
      fun v v₀ t x' th' H₁ c' ts msg Y s bg sm l _ _ e _ => (shut bg ?_ l (er ▸ e)).elim
    · simp only [seated, eB, eL] at this
      simp only [grown, update_self, update_idem] at this
      exact this
    · cases k
      · have ne : v₀ ≠ th := fun u => by subst u; cases A.eq (zs ▸ bg.seen) (ext more rv)
        have o' : (B.said.lookup (v₀, i)).isSome := o
        rw [sa (v₀, i) ne] at o'; exact o'
      · exact (congrArg (fun l => (List.lookup (v₀, i) l).isSome = true) sp).mp o
    · obtain ⟨f₁, u₁⟩ := Option.isSome_iff_exists.1 s
      obtain ⟨v₁, _, _, _, _, _, _, _, _, _, b₁, o₁, sm₁, -⟩ := I.pads.record v i f₁ u₁
      obtain ⟨rfl, -⟩ := Summed.one (by show Apart s'.seen; rwa [zs]) b₁.seen bg.seen sm₁ sm
      exact (congrArg (fun l => (List.lookup (v₁, i) l).isSome = true) sp).mp o₁
  have mem₂ (late : lockAt a.t < H'.length + 1 → i ∈ a.t.holders) : i ∈ taggers a.t (H.length + 2) := by
    unfold taggers; split_ifs with c
    · by_cases sl : a.t.slots = 0
      · rw [holders_plain sl]; exact ok.2.1.2.2.1
      · exact late (by simp only [lockAt, if_neg sl, H', List.length_cons]; omega)
    · exact ok.2.1.2.2.1
  have bt (l : List (Broadcast G)) (e : l = H'.map (·.1)) (v : Inner G) : List.ofFn (D.wire.code a.t i l v) = List.ofFn (D.wire.code a.t i (H'.map (·.1)) v) := by rw [e]
  by_cases sn' : ∃ b, y.1.1 = .sent b
  swap
  · have ns : ∀ m, y.1.1 ≠ .sent m := fun m u => sn' ⟨m, u⟩
    have mb : madeBy i th 0 y = [] := by
      unfold madeBy; split
      exacts [(ns _ ‹_›).elim, rfl]
    by_cases rd : ready y.2
    swap
    · rw [after_ends ns (by exact rd), mb] at L
      refine steps_some (wd := (ends (took' a th r y.2) y.1.1).1) (b := (ends (took' a th r y.2) y.1.1).2) h hl hr (tkL ▸ L) fun A _ => ?_
      obtain ⟨y', R, kin, sd', -⟩ := core A
      have s₀ := sh.took (th := th) (r := r) sd'
      obtain ⟨e₁, e₂, ns', nz, cs⟩ := ends_kin kin ns s₀
      rw [after_ends ns' (by rw [s₀.public.2.2.1]; exact rd)] at R
      refine ⟨(ends (took' (w.B.mended i a') th r y'.2) y'.1.1).1, (ends (took' (w.B.mended i a') th r y'.2) y'.1.1).2, _, w.z, w.u, w.fedX, w.opened, w.fedY, w.told,
        R.trans (rights_pure ..), by rw [e₂, cs]; exact (sh.aged (s₀.live false)).2, by rw [e₁, truly_plain rfl nz]; exact acts_pure .., ?_⟩
      rw [e₂, cs]
      exact quiet_end h hi tr A (dead (s₀.live false) rfl rfl rfl rfl) rfl
    obtain ⟨c, pl, ec, res⟩ : ∃ c pl, y.2.phases 0 = some c ∧ c.result.join = some pl := by
      unfold ready at rd
      rcases e₀ : y.2.phases 0 with _ | c
      · rw [e₀] at rd; cases rd
      · rw [e₀] at rd; obtain ⟨pl, u⟩ := Option.isSome_iff_exists.1 rd; exact ⟨c, pl, rfl, u⟩
    have pp : pool (took' a th r y.2).memory = some (c, pl) := by show pool y.2 = _; simp [pool, ec, res]
    have mk : maskedOf c = pl.maskedKey := by rw [maskedOf, res]; rfl
    have qt : y.1.1 = .quiet := by
      by_cases ps' : Passes' a.memory 0 i r handed tags fun j e y => decide ((j ∈ G.corrupt ∨ (j, i, a.th, e) ∈ w.s.made) ∧ y = echo w.g w.K j i a.th e)
      · have P := reply_pass (D := D) (o := ora w.g) (κ := streams w.g w.K i a.rid) (τ := fun j e => echo w.g w.K i j th e) (l := mine w.S.recs i)
          (c := if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ => dithers w.g (a.sown i) r.sid else 0) own ps'
        dsimp only at P
        rw [show Hop.eval (answers (ora w.g) (streams w.g w.K i a.rid) (fun j e => echo w.g w.K i j th e) _) _ = y from ey] at P
        have cn : (if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ => dithers w.g (a.sown i) r.sid else 0 : Sessions.Coins G) = coinsAt w.g a.t x H r :=
          if_congr (and_congr_left fun _ => by rw [dp]; simp) rfl rfl
        have bc : w.A a.t x H' = _ := batch_cons (e := (r, handed)) q
        rw [cn, em] at P
        have e₁ : y.1.1 = (w.A a.t x H').1.1 := P.1.trans (by rw [bc]; rfl)
        have e₂ : y.2 = (w.A a.t x H').2 := P.2.1.trans (by rw [bc]; rfl)
        exact e₁.trans (ready_cases (x := x) ok.2.1 (e₂ ▸ rd)).2.2.1
      · have F := reply_fail (D := D) (o := ora w.g) (κ := streams w.g w.K i a.rid) (τ := fun j e => echo w.g w.K i j th e) (l := mine w.S.recs i)
          (c := if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ => dithers w.g (a.sown i) r.sid else 0) own ps'
        dsimp only at F
        rw [show Hop.eval (answers (ora w.g) (streams w.g w.K i a.rid) (fun j e => echo w.g w.K i j th e) _) _ = y from ey] at F
        exact (st.2.2.2.1 (by rw [← em, ← F.2.1]; exact rd)).elim
    rw [left_deposit qt pp, mb] at L
    dsimp only at L
    obtain ⟨v, ev⟩ : ∃ v, base w.g (.hash (.deposit a.rid pl.maskedKey)) = v := ⟨_, rfl⟩
    let more : Seen G := [heard w.g (.deposit a.rid pl.maskedKey)]
    have tr' : True' w.g (more ++ new) := fun y u => by
      rcases List.mem_cons.1 u with rfl | u
      exacts [rfl, tr y u]
    generalize ed : does w.g true true true i (.deposit (took' a th r y.2).rid _ _) _ = d at L
    generalize ez : does w.g true true true i (.close .view (took' a th r y.2).th _ _ _) _ = z at L
    have ds : d.2.seen = more ++ new ++ w.s.seen := by rw [← ed, does_deposit]; split_ifs <;> rfl
    have zs : z.2.seen = more ++ new ++ w.s.seen := by
      rw [← ez, does_close]; split
      exacts [ds, (closed_seen _).trans ds]
    refine steps_shell h hl hr (tkL ▸ L) fun A bu => ?_
    rw [zs] at A
    obtain ⟨y', R, kin, sd', alt⟩ := core fun x u y v => A x (ext more u) y (ext more v)
    obtain ⟨e₁, e₂, -, at₀⟩ := alt.resolve_left fun u => u.2 rd
    have rd' : ready (w.A a.t x H').2 := e₂ ▸ rd
    obtain ⟨ln, -, -, -, np, c₀, _, _, _, _, ec₀, -, -, pty, -⟩ := ready_stage (x := x) ok.2.1 sn rd'
    obtain rfl : c = c₀ := Option.some.inj (ec.symm.trans (e₂ ▸ ec₀))
    have hold : i ∈ a.t.holders := st.2.2.2.2.2.2.2.2.2.2.2 (by omega)
    have s₀ := sh.took (th := th) (r := r) sd'
    obtain ⟨c', ec', lk⟩ : ∃ c', y'.2.phases 0 = some c' ∧ Like c c' := by
      rcases sd'.phases 0 with ⟨u, -⟩ | ⟨_, c', u, u', l⟩
      · cases ec.symm.trans u
      · cases ec.symm.trans u; exact ⟨_, u', l⟩
    have qt' : y'.1.1 = .quiet := by
      rcases kin with ⟨u, -⟩ | ⟨_, _, u, -⟩ | ⟨_, _, _, _, u, -⟩
      exacts [u ▸ qt, (ns _ u).elim, by cases qt.symm.trans u]
    rw [right_deposit qt' (c := c') (p := pl) (by show pool y'.2 = _; simp [pool, ec', lk.result, res])] at R
    have bs : y.2.batch.isSome := e₂ ▸ (ready_cases (x := x) ok.2.1 rd').2.1
    generalize et : depositShare c.transcript.task i pl (update c.own .pad d.1) = term at ez bu ⊢
    obtain ⟨s₁, s₃⟩ := stp (b := termed (took' a th r y.2) c term) bs rfl rfl
    have d₁ : (took' a th r y.2).depth = H.length + 2 := by simp [Proc.depth, took', bs, ps]
    rw [s₁] at bu ⊢
    let ev₀ : Event (layered D) := .step i run (.inr (.give p (.reply r handed tags sum list))) (.sealed z.1, some (a.t, a.rid, a.age)) []
    let w₀ := w.grown i p (more ++ new) ev₀
    have h₀ : w₀.Inv m := (h.mono (Nat.le_succ m)).grow tr' A
    have good := good_signer (h.static.log ▸ h.static.bad) bu
    obtain ⟨ag', lin⟩ := h.stepped (run := run) (x₀ := .inr (.give p (.reply r handed tags sum list))) (wd := .sealed z.1) hl ok lv wt A
    obtain ⟨sv, nm, h₁⟩ := h₀.deposited (v := v) hG A (at₀ more ev₀ A).1 (at₀ more ev₀ A).2 rd' (e₂ ▸ ec) good (mk ▸ ev.symm) (by rw [mk, ← ev]; exact .head _)
    let w₁ : Both D := { w₀ with s := w₀.s.deposited a.rid v }
    rw [show base w.g (.hash (.deposit (took' a th r y.2).rid pl.maskedKey)) = v from ev, does_deposit, if_neg fun u => u.2 (by exact sv)] at ed
    have arm : ({ c with own := update c.own .part term } : Phase G) = armed w.g w.K a.t i a.rid c := by
      rw [← et, ← ed]; simp only [armed, res, Option.elim_some, ev]
      exact congrArg (fun y => ({ c with own := update c.own .part (depositShare c.transcript.task i pl (update c.own .pad y)) } : Phase G)) (pad_named hi hold nm)
    have eby : (took' a th r y.2).bytes i D (if i ∈ (took' a th r y.2).t.signers then {} else { sum := term }) 0 0 = bytesAt D w.g w.K w.S.recs a.t x H' th := by
      have ew : w.word a.t x H' = if i ∈ a.t.signers then {} else { sum := term } := by
        refine (if_pos rd').trans (if_ctx_congr Iff.rfl (fun _ => rfl) fun _ => ?_)
        rw [show (batchAt D w.g w.K w.S.recs a.t x H').2.phases 0 = some c from e₂ ▸ ec, Option.elim_some]
        exact congrArg (fun y : Vals => ({ sum := y } : Message G)) ((congrArg (·.own .part) arm.symm).trans (update_self Output.part term c.own))
      rw [bytesAt, show wordAt D w.g w.K w.S.recs a.t x H' = _ from ew]
      exact bytes_eq rfl (congrArg (r :: ·) ps) rfl (by rw [(ready_word rd').1]; rfl) fun k hk => by split_ifs at hk <;> cases hk
    let b' := termed (took' (w.B.mended i a') th r y'.2) c' (depositShare c'.transcript.task i pl (update c'.own .pad 0))
    have s₂ : Shadow (termed (took' a th r y.2) c term) b' := s₀.termed lk
    let f : Formed G := (aged (w.B.mended i a') b', handed)
    have sf : Shadow (aged a (termed (took' a th r y.2) c term)) f.1 := (sh.aged s₂).1
    have shf : Shade (w.A a.t x H').2 f.1.memory := by
      rw [← e₂]
      refine ⟨sd'.batch, fun k => ?_⟩
      by_cases k0 : k = 0
      · subst k0; exact .inr ⟨c, { c' with own := _ }, ec, update_self 0 _ y'.2.phases, ⟨lk.1, lk.2, lk.3, lk.4, lk.5, lk.6⟩⟩
      · rw [show f.1.memory.phases k = y'.2.phases k from update_of_ne k0 _ _]; exact sd'.phases k
    obtain ⟨B, z', u, eB, eL, sp', sa, T, I, g, ks, -⟩ := h₁.sealed (w := w₁) (f := f) (r := r) (la := true) (z := z) hG sd A (at₀ more ev₀ A).1 (at₀ more ev₀ A).2 kn (.inr rd')
      (mem₂ fun _ => hold) (fun k u => ag' k (by omega)) (by rw [sf.1]; rfl) (by rw [sf.1]; rfl) (by rw [sf.1]; rfl) (by rw [sf.1]; exact congrArg (r :: ·) ps) shf
      (fun l => ⟨(lin l).1, fun v' t' x' H₁ g a₁ er => by have := (lin l).2 v' t' x' H₁ g a₁ er; omega⟩) good
      (decide_eq_true (.inr (by rw [shade_ready shf]; exact rd'))) (by
        rw [← ez, d₁, eby, ← ed, show madeBy i th 0 (w₁.A a.t x H') = [] by simp only [madeBy, show (w₁.A a.t x H').1.1 = .quiet from e₁ ▸ qt]]; rfl)
    refine ⟨.sealed ([], [], []), b', B, z', u, w.fedX, w.opened, w.fedY, w.told, R, (sh.aged s₂).2.trans s₁, T, fin A zs s₃ rfl ev₀ rfl eB eL sp' sa I ks tr'
      ⟨sf, ok.2.1, by show _ ∈ z.2.seen; rw [zs]; exact ext more (sub ok.2.2.1), fun _ => .inr ⟨H', ?_⟩⟩⟩
    have a₁ : Both.At { w₀ with s := z.2, B := B, z := z', u := u } i a.t x th H' := ⟨rfl, hi, ok.2.1, by show Tied z.2.seen _ _ _ _; rw [zs]; exact (at₀ more ev₀ A).1.2.2.2⟩
    have g' := (I.seals.gave ..).1 g
    obtain ⟨f₁, e₄⟩ := Option.isSome_iff_exists.1 g'
    obtain ⟨t₁, x₁, r₁, H₁, a₂, p₂, k₂, -⟩ := I.records.view _ _ f₁ e₄
    obtain ⟨rfl, rfl, eH⟩ := At.same (w := { w₀ with s := z.2, B := B, z := z', u := u }) (by show Apart z.2.seen; rwa [zs]) a₁ a₂
    rw [← eH] at p₂
    rw [s₃]
    have eA : batchAt D w.g z.2.keys w.S.recs a.t x H' = w.A a.t x H' := by rw [ks]; rfl
    refine ⟨a₁, p₂, k₂, congrArg (r :: ·) ps, ag', .inr ⟨hold, (congrArg (fun y => ready y.2 = true) eA).mpr rd', g', (congrArg (·.batch) e₂).trans (congrArg (·.2.batch) eA.symm), armed w.g w.K a.t i a.rid c, fun _ => False, ?_,
      by rw [spend_none, ← arm]; exact update_self 0 _ y.2.phases, fun k => .inl ⟨(update_of_ne (f := y.2.phases) (Nat.succ_ne_zero k) (some { c with own := update c.own .part term })).trans (e₂ ▸ np k), nq k⟩⟩⟩
    show ((batchAt D w.g z.2.keys w.S.recs a.t x H').2.phases 0).map (armed w.g z.2.keys a.t i a.rid) = _
    rw [eA, ks, ← e₂, ec]; rfl
  obtain ⟨b, eb⟩ := sn'
  rw [left_sent eb] at L
  dsimp only at L
  generalize ez : does w.g true true true i (.close .view (took' a th r y.2).th _ _ _) _ = z at L
  have zs : z.2.seen = new ++ w.s.seen := by
    rw [← ez, does_close]; split_ifs
    exacts [rfl, closed_seen _]
  refine steps_shell h hl hr (tkL ▸ L) fun A bu => ?_
  rw [zs] at A
  obtain ⟨y', R, kin, sd', alt⟩ := core A
  obtain ⟨e₁, e₂, e₃, at₀⟩ := alt.resolve_left fun u => u.1 b eb
  obtain ⟨b', eb'⟩ : ∃ b', y'.1.1 = .sent b' := by
    rcases kin with ⟨-, u | ⟨_, u⟩⟩ | ⟨_, b', -, u⟩ | ⟨_, _, _, _, u, -⟩
    all_goals first | exact ⟨_, u⟩ | cases eb.symm.trans u
  rw [right_sent eb'] at R
  have sn₁ : w.Sent a.t x H' := ⟨b, e₁ ▸ eb⟩
  have st₁ := Core.Sent.stage (x := x) ok.2.1 sn₁
  have s₀ := sh.took (th := th) (r := r) sd'
  rw [s₀.last (i := i)] at R
  obtain ⟨la, ela⟩ : ∃ la, lastIn i (took' a th r y.2) = la := ⟨_, rfl⟩
  rw [ela] at R ez bu ⊢
  have s₂ := s₀.live (¬ la)
  have bs : y.2.batch.isSome := e₂ ▸ st₁.2.2.2.2.1
  obtain ⟨s₁, s₃⟩ := stp (b := { took' a th r y.2 with live := ¬ la }) bs rfl rfl
  have d₁ : (took' a th r y.2).depth = H.length + 2 := by simp [Proc.depth, took', bs, ps]
  have mem₁ := mem₂ st₁.2.2.2.2.2.2.2.2.2.2.2
  have eby : (took' a th r y.2).bytes i D b (seeds w.g ((took' a th r y.2).sown i)) y.1.2 = bytesAt D w.g w.K w.S.recs a.t x H' th := by
    have : b = w.msg a.t x H' := by rw [Both.msg, msgAt, ← e₁, eb]; rfl
    rw [e₃ b eb, e₂, st₁.2.2.2.2.2.2.2.2.1, this, bytesAt, (sn₁.word (x := x) ok.2.1).1, (sn₁.word (x := x) ok.2.1).2]
    exact bt (r :: a.past) (congrArg (r :: ·) ps) _
  have emb : madeBy i th 0 y = madeBy i th 0 (w.A a.t x H') := by simp only [madeBy, e₁, e₂]
  rw [s₁] at bu ⊢
  let ev : Event (layered D) := .step i run (.inr (.give p (.reply r handed tags sum list))) (.sealed z.1, some (a.t, a.rid, a.age)) []
  let w₀ := w.grown i p new ev
  have h₀ : w₀.Inv m := (h.mono (Nat.le_succ m)).grow tr A
  obtain ⟨ag', lin⟩ := h.stepped (run := run) (x₀ := .inr (.give p (.reply r handed tags sum list))) (wd := .sealed z.1) hl ok lv wt A
  rw [d₁, eby, emb] at ez
  let f : Formed G := (aged (w.B.mended i a') { took' (w.B.mended i a') th r y'.2 with live := ¬ la }, handed)
  have sf : Shadow (aged a { took' a th r y.2 with live := ¬ la }) f.1 := (sh.aged s₂).1
  have nr : ready f.1.memory = false := by rw [sf.public.2.2.1]; exact Bool.eq_false_iff.2 (e₂ ▸ st₁.2.2.2.1 :)
  obtain ⟨B, z', u, eB, eL, sp', sa, T, I, g, ks, -⟩ := h₀.sealed (w := w₀) (f := f) (r := r) (la := la) (z := z) hG sd A (at₀ [] ev A).1 (at₀ [] ev A).2 kn (.inl sn₁)
    mem₁ (fun k u => ag' k (by omega)) (by rw [sf.1]; rfl) (by rw [sf.1]; rfl) (by rw [sf.1]; rfl) (by rw [sf.1]; exact congrArg (r :: ·) ps) (e₂ ▸ sf.2.1)
    (fun l => ⟨(lin l).1, fun v' t' x' H₁ g a₁ er => by have := (lin l).2 v' t' x' H₁ g a₁ er; omega⟩) (good_signer (h.static.log ▸ h.static.bad) bu)
    (by rw [nr]; cases la <;> rfl) ez
  refine ⟨.sealed ([], [], []), { took' (w.B.mended i a') th r y'.2 with live := ¬ la }, B, z', u, w.fedX, w.opened, w.fedY, w.told, R, (sh.aged s₂).2.trans s₁, T,
    fin (more := []) A zs s₃ rfl ev rfl eB eL sp' sa I ks tr ⟨sf, ok.2.1, by show _ ∈ z.2.seen; rw [zs]; exact sub ok.2.2.1, fun lv₁ => .inr ⟨H', ?_⟩⟩⟩
  have a₁ : Both.At { w₀ with s := z.2, B := B, z := z', u := u } i a.t x th H' := ⟨rfl, hi, ok.2.1, by show Tied z.2.seen _ _ _ _; rw [zs]; exact (at₀ [] ev A).1.2.2.2⟩
  have g' := (I.seals.gave ..).1 g
  obtain ⟨f₁, e₄⟩ := Option.isSome_iff_exists.1 g'
  obtain ⟨t₁, x₁, r₁, H₁, a₂, p₂, k₂, -⟩ := I.records.view _ _ f₁ e₄
  obtain ⟨rfl, rfl, eH⟩ := At.same (w := { w₀ with s := z.2, B := B, z := z', u := u }) (by show Apart z.2.seen; rwa [zs]) a₁ a₂
  rw [← eH] at p₂
  rw [s₃] at lv₁ ⊢
  refine ⟨a₁, p₂, k₂, congrArg (r :: ·) ps, ag', .inl ⟨?_, ?_, congrArg (· + 1) age, nofun, fun _ => g', mem₁, fun n c => ?_, nq⟩⟩
  · show y.2 = (batchAt D w.g z.2.keys w.S.recs a.t x H').2; rw [ks]; exact e₂
  · show Core.Sent D w.g z.2.keys w.S.recs a.t x H'; rw [ks]; exact sn₁
  · have : la = true := ela ▸ decide_eq_true ⟨n, c⟩
    subst this; cases lv₁
end MoulinHelped.Sealed.Core
