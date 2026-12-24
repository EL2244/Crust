import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreReplyA
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ}
open Both

/-- A step that sends nothing under a seal: the logs grow and the process moves on. -/
theorem quiet_end (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) {a a' b b' : Proc G} {new x wd} (tr : True' w.g new) (A : Apart (new ++ w.s.seen))
    (ok : (w.grown i p new (.step i run x (wd, stamp a b) [])).ProcOk i (aged a b) (aged a' b'))
    (line : let w₀ := w.grown i p new (.step i run x (wd, stamp a b) [])
      ∀ v₀ t x th H c ts msg, w₀.Began i v₀ t x th H c ts msg → (w₀.B.said.lookup (v₀, i)).isSome → w₀.Line i x.rid → (aged a b).live → (aged a b).depth ≠ 0 →
      (aged a b).rid = x.rid → w₀.opened (v₀, i) < (aged a b).age → (aged a b).th = th ∧ ready (aged a b).memory ∧ ∀ τ ∈ ts, Spent (aged a b) τ) :
    Both.Inv ⟨w.g, ⟨w.S.log.add (.step i run x (wd, stamp a b) []), w.S.recs, update w.S.desk i (Both.placed (w.S.desk i) p (aged a b))⟩, { w.s with seen := new ++ w.s.seen },
      { w.booked i p (aged a' b') with log := w.B.log.add (.step i run x (wd, stamp a b) []) }, w.z, w.u, w.fedX, w.opened⟩ m := by
  have := ((h.mono (Nat.le_succ m)).grow (i := i) (p := p) (run := run) tr A).seat (p := p) hi ok line
  rwa [seated_grown] at this
/-- A later reply of the batch. -/
theorem step_reply (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (r handed tags sum list ob) :
    w.Steps i run (.inr (.give p (.reply r handed tags sum list ob))) m := by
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
  obtain ⟨H, at', -, kn, ps, ag, em, sn, age, dp, sp, gave, mem, nc⟩ := ok.waiting lv wt
  obtain ⟨μ, e⟩ : ∃ μ, w.B.mended i a' = { a with memory := μ } := ⟨_, sh.1⟩
  have dp' := sh.public.1
  have tk (b : Proc G) (l) (e₁ : b.live = true) (e₂ : b.waits = true) : b.take i D l (w.S.desk i).armed (.reply r handed tags sum list ob) = b.reply i D l r handed tags sum list ob := by
    simp only [Proc.take, e₁, e₂, not_true, if_false, if_true]
  have tkL := tk a (mine w.S.recs i) lv wt
  have tkR := tk (w.B.mended i a') w.shares (by rw [e]; exact lv) (sh.public.2.1.trans wt)
  have st := Core.Sent.stage (x := a.sown i) ok.2.1 sn
  have dead {b b' : Proc G} {new wd} (s : Shadow b b') (d : b.live = false) (e₁ : b.t = a.t) (e₂ : b.source = a.source) (e₃ : b.nonce = a.nonce)
      (e₄ : commits b.memory → commits a.memory) :
      (w.grown i p new (.step i run (.inr (.give p (.reply r handed tags sum list ob))) (wd, stamp a b) [])).ProcOk i (aged a b) (aged (w.B.mended i a') b') :=
    ⟨(sh.aged s).1, by show Admits i _ b.t; rw [e₁]; exact ok.2.1, by
      show (Sum.inr (i, b.source), b.nonce) ∈ _; rw [e₂, e₃]; exact List.mem_append_right _ ok.2.2.1, fun u => (u.elim (fun u => by cases d.symm.trans u) fun u => nc (e₁ ▸ u.1) (e₄ u.2)).elim⟩
  have due (A : Apart w.s.seen) : dueIn w.g w.K w.B i (w.B.mended i a') sum ↔ dueOut w.g w.s i a sum := by
    unfold dueIn dueOut; rw [dp', e]; dsimp only; split_ifs with c
    · rfl
    obtain ⟨-, -, -, -, -, fm⟩ := h.gave_at A at' hi (gave fun u => c (by rw [dp, u]; rfl))
    rw [h.whole, dp]; exact (and_iff_right fm).symm
  by_cases bad : list i ≠ base w.g (.hash (.part ob)) ∨ ¬ dueOut w.g w.s i a sum ∨ r.request.1 ≠ []
  · refine steps_some h hl hr (tkL ▸ left_bad bad) fun A _ => ⟨.nothing, { w.B.mended i a' with live := false }, _, w.z, w.u, w.fedX, w.opened,
      tkR ▸ right_bad h.static.shown (by rwa [due (Heard.Apart.mono A (List.subset_cons_self ..))]), (sh.aged (sh.live false)).2, acts_pure ..,
      quiet_end h hi (fun y u => by cases List.mem_singleton.1 u; rfl) A (dead (sh.live false) rfl rfl rfl rfl id) fun _ _ _ _ _ _ _ _ _ _ _ u => by cases u⟩
  obtain ⟨h₁, h₂, q⟩ : list i = base w.g (.hash (.part ob)) ∧ dueOut w.g w.s i a sum ∧ r.request.1 = [] := by
    simpa only [not_or, not_not] using bad
  have own : Owned i a.memory := em ▸ owned_at (x := a.sown i) ok.2.1
  have L := left_good (D := D) (l := mine w.S.recs i) (handed := handed) (tags := tags) h₁ h₂ q
  obtain ⟨th, eth⟩ : ∃ th, base w.g (.hash (viewOf a r list).raw) = th := ⟨_, rfl⟩
  obtain ⟨new, en⟩ : ∃ new, [heard w.g (viewOf a r list), heard w.g (partOf a i handed tags sum ob)] = new := ⟨_, rfl⟩
  have tr : True' w.g new := en ▸ fun y u => by
    rcases List.mem_cons.1 u with rfl | u
    exacts [rfl, by cases List.mem_singleton.1 u; rfl]
  have rv : (Sum.inl (viewOf a r list), th) ∈ new ++ w.s.seen := by rw [← en, ← eth]; exact .head _
  have rp : (Sum.inl (partOf a i handed tags sum ob), list i) ∈ new ++ w.s.seen := by rw [← en, h₁]; exact .tail _ (.head _)
  have sub : w.s.seen ⊆ new ++ w.s.seen := List.subset_append_right ..
  dsimp only at L
  rw [eth, en] at L
  generalize ey : Hop.eval (answers (ora w.g) (streams w.g w.s.vault.keys i a.rid) (fun _ _ => 0) _) _ = y at L
  let x := a.sown i
  let H' : Hist G := (r, handed) :: H
  have core (A : Apart (new ++ w.s.seen)) : ∃ y' : Out G × Memory G, rights w.g (((w.B.mended i a').take i D w.shares (w.S.desk i).armed
        (.reply r handed tags sum list ob)).via (w.B.mock i)) (w.z, w.u) = .pure (some (match y'.1.1 with
          | .sent _ => (.sealed ([], [], []), { took' (w.B.mended i a') th r y'.2 with live := ¬ lastIn i (took' (w.B.mended i a') th r y'.2) })
          | z => ends (took' (w.B.mended i a') th r y'.2) z), w.z, w.u) ∧ Kin y.1.1 y'.1.1 ∧ Shade y.2 y'.2 ∧
      ((∀ m, y.1.1 ≠ .sent m) ∧ ¬ ready y.2 ∨ y.1.1 = (w.A a.t x H').1.1 ∧ y.2 = (w.A a.t x H').2 ∧
        ∀ ev, (w.grown i p new ev).At i a.t x th H' ∧ (w.grown i p new ev).Passed i a.t x th H') := by
    have A₀ : Apart w.s.seen := Heard.Apart.mono A sub
    have wh (ne : H ≠ []) : w.B.Whole .view a.th (taggers a.t (H.length + 1)) := fun j mj => by
      by_cases c : j = i
      · exact c ▸ gave ne
      · unfold dueOut at h₂
        rw [if_neg fun u => ne (List.length_eq_zero_iff.1 (by omega)), dp, h.whole] at h₂
        exact h₂.2.1 j (by simp only [mem_sdiff, mem_erase] at mj ⊢; exact ⟨⟨c, mj.1⟩, mj.2⟩)
    have said : w.Spoke a.th i (w.msg a.t x H) := by
      by_cases ne : H = []
      exacts [sp ne, (h.opened A₀ at' ne (wh ne) (gave ne)).1]
    have made {j e} (mj : j ∈ echoIn a.memory 0) (hj : j ∉ G.corrupt) : (j, i, a.th, e) ∈ w.s.made ↔ (j, i, a.th, e) ∈ w.B.made := by
      refine h.made_iff A₀ at' (wh fun ne => ?_) hj
      rw [em, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.1 ne] at mj; cases mj
    have R := right_good (D := D) (l := w.shares) (σ := (w.z, w.u)) (handed := handed) (tags := tags) h.static.shown hi h₁ ((due A₀).2 h₂) q
    have ev : viewOf (w.B.mended i a') r list = viewOf a r list := by rw [viewOf, dp', e]
    have et : (w.B.mended i a').th = a.th := by rw [e]
    dsimp only at R
    rw [ev, eth, et, sh.2.face 0] at R
    obtain ⟨y₀, my, ey₀⟩ := st.2.2.2.2.2.2.2.2.2.1
    have kin := shade_step (D := D) (o := ora w.g) (κ := streams w.g w.K i a.rid) (τ := fun _ _ => 0)
      (ok := passing D w.g w.K w.s.made i a.th (faceOf a.memory 0))
      (c := if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ => dithers w.g (a.sown i) r.sid else 0) (κ' := 0) (τ' := fun _ _ => 0)
      (ok' := passing D w.g w.K w.B.made i a.th (faceOf a.memory 0)) (c' := blank (w.B.mended i a') i) (k := 0)
      (y := .inr (.reply r handed tags)) (l := mine w.S.recs i) (l' := w.shares) sh.2
      (by rw [shares, h.static.kept, mine]; simp only [List.map_map]; exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs <;> rfl)
      (fun _ _ _ u => by
        cases u
        exact ⟨lastOf_mended ok.1 (em ▸ my) (ey₀ ▸ said), fun j mj e => decide_eq_decide.2 (and_congr_left' (or_congr_right' fun hj => made (mem_erase.1 mj).2 hj)).symm⟩) own
    dsimp only at kin
    rw [show Hop.eval (answers (ora w.g) (streams w.g w.K i a.rid) _ _) _ = y from ey] at kin
    refine ⟨_, tkR ▸ R, kin.1, kin.2, ?_⟩
    by_cases ps' : Passes' a.memory 0 i r handed tags (passing D w.g w.K w.s.made i a.th (faceOf a.memory 0))
    · have P := reply_pass (D := D) (o := ora w.g) (κ := streams w.g w.K i a.rid) (τ := fun _ _ => 0) (l := mine w.S.recs i)
        (c := if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ => dithers w.g (a.sown i) r.sid else 0) own ps'
      dsimp only at P
      rw [show Hop.eval (answers (ora w.g) (streams w.g w.K i a.rid) (fun _ _ => 0) _) _ = y from ey] at P
      have cn : (if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ => dithers w.g (a.sown i) r.sid else 0 : Sessions.Coins G) = coinsAt w.g a.t x H r :=
        if_congr (and_congr_left fun _ => by rw [dp]; simp) rfl rfl
      have bc : w.A a.t x H' = _ := batch_cons (e := (r, handed)) q
      rw [cn, em] at P
      refine .inr ⟨P.1.trans (by rw [bc]; rfl), P.2.1.trans (by rw [bc]; rfl), fun ev => ⟨⟨rfl, hi, ok.2.1,
        .next r handed tags sum ob _ th (at'.2.2.2.mono sub) (by show (_, only _ _ _) ∈ _; rw [only, if_pos (by exact dp ▸ mem)]; exact rp) rv⟩, fun e₀ H₀ u => ?_⟩⟩
      obtain ⟨e₁, e₂⟩ := List.cons.inj (show (r, handed) :: H = e₀ :: H₀ from u)
      subst e₁; subst e₂
      refine ⟨mem, q, sn, fun v' bf => ?_⟩
      cases Before.unique A bf ⟨_, _, rv⟩
      refine ⟨(eq_or_ne H []).imp_right wh, fun y₁ m₁ => ?_⟩
      have m₂ : y₁ ∈ lastOf a.memory 0 := em ▸ m₁
      obtain ⟨u₁, u₂⟩ := ps' y₁ m₂
      refine ⟨u₁, fun k mk hk => (made ?_ hk).1 (by have := (of_decide_eq_true (u₂ k mk)).1.resolve_left hk; rwa [em] at this)⟩
      rw [echoIn, show lastOf a.memory 0 = some y₁ from m₂]; exact (mem_erase.1 mk).2
    · have F := reply_fail (D := D) (o := ora w.g) (κ := streams w.g w.K i a.rid) (τ := fun _ _ => 0) (l := mine w.S.recs i)
        (c := if a.depth = 1 ∧ i ∈ a.t.rounders then fun _ => dithers w.g (a.sown i) r.sid else 0) own ps'
      dsimp only at F
      rw [show Hop.eval (answers (ora w.g) (streams w.g w.K i a.rid) (fun _ _ => 0) _) _ = y from ey] at F
      refine .inl ⟨fun m u => ?_, by rw [F.2.1, em]; exact st.2.2.2.1⟩
      rcases F.1 with v | ⟨_, v⟩ <;> cases u.symm.trans v
  have stp {b : Proc G} (d : b.memory.batch.isSome) (e₁ : b.t = a.t) (e₂ : b.rid = a.rid) : stamp a b = some (a.t, a.rid, a.age) ∧ aged a b = { b with age := a.age + 1 } := by
    have : b.depth ≠ 0 := by simp [Proc.depth, d]
    exact ⟨by rw [stamp, if_neg this, e₁, e₂], by rw [aged, if_neg this]⟩
  by_cases sn' : ∃ b, y.1.1 = .sent b
  swap
  · have ns : ∀ m, y.1.1 ≠ .sent m := fun m u => sn' ⟨m, u⟩
    have mb : madeBy D i th 0 y = [] := by
      unfold madeBy; split
      exacts [(ns _ ‹_›).elim, rfl]
    rw [left_ends (y := (retag D w.g w.s.vault.keys i th 0 y).1) ns, mb] at L
    refine steps_some (wd := (ends (took' a th r y.2) y.1.1).1) (b := (ends (took' a th r y.2) y.1.1).2) h hl hr (tkL ▸ L) fun A _ => ?_
    obtain ⟨y', R, kin, sd', alt⟩ := core A
    obtain ⟨e₁, s₂, ns', nz, cs⟩ := ends_kin kin ns (sh.took (th := th) (r := r) sd')
    refine ⟨(ends (took' (w.B.mended i a') th r y'.2) y'.1.1).1, (ends (took' (w.B.mended i a') th r y'.2) y'.1.1).2, _, w.z, w.u, w.fedX, w.opened, ?_, (sh.aged s₂).2,
      by rw [e₁, truly_plain rfl nz]; exact acts_pure .., ?_⟩
    · rw [R]; generalize y'.1.1 = v at ns' ⊢
      cases v <;> first | rfl | exact (ns' _ rfl).elim
    rcases cs with cs | ⟨cs, rd⟩
    · rw [cs] at s₂ ⊢
      exact quiet_end h hi tr A (dead s₂ rfl rfl rfl rfl (by subst ey; exact reply_commits ns)) fun _ _ _ _ _ _ _ _ _ _ _ u => by cases u
    rw [cs] at s₂ ⊢
    obtain ⟨-, e₂, at₀⟩ := alt.resolve_left fun u => u.2 rd
    have rd' : ready (w.A a.t x H').2 := e₂ ▸ rd
    obtain ⟨ln, -, -, -, np, c, _, _, _, _, ec, -⟩ := ready_stage (x := x) ok.2.1 sn rd'
    have bs : (took' a th r y.2).memory.batch.isSome := Option.isSome_iff_ne_none.2 fun u => by
      cases ec.symm.trans ((owned_at (x := x) ok.2.1).2.2 (e₂ ▸ u) 0)
    obtain ⟨s₁, s₃⟩ := stp bs rfl rfl
    obtain ⟨ag', lin⟩ := h.stepped (run := run) (x₀ := .inr (.give p (.reply r handed tags sum list ob))) (wd := (ends (took' a th r y.2) y.1.1).1) hl ok lv wt A
    refine quiet_end h hi tr A ⟨(sh.aged s₂).1, ok.2.1, sub ok.2.2.1, fun _ => .inr ⟨H', ?_⟩⟩ ?_
    · rw [s₁, s₃]
      exact ⟨(at₀ _).1, (at₀ _).2, kn, congrArg (r :: ·) ps, ag', .inr ⟨st.2.2.2.2.2.2.2.2.2.2.2 (by omega), rd', congrArg (·.batch) e₂, c, fun _ => False, ec,
        by rw [spend_none]; exact e₂ ▸ ec, fun k => .inl (e₂ ▸ np k)⟩⟩
    · rw [s₁, s₃]
      intro w₀ v₀ t x' th' H₁ c' ts msg bg s l _ _ er lt
      have := (lin (show (ages w₀.S.log i a.rid).Nodup by rw [show a.rid = x'.rid from er]; exact l)).1 v₀ t x' th' H₁ c' ts msg bg.1 bg.2.2.2.2.1 bg.2.2.2.2.2.2 s er.symm
      exact (Nat.not_lt.2 this lt).elim
  obtain ⟨b, eb⟩ := sn'
  rw [left_sent (y := (retag D w.g w.s.vault.keys i th 0 y).1) eb] at L
  dsimp only at L
  generalize ez : does w.g true true i (.close .view (took' a th r y.2).th _ _ _) _ = z at L
  have zs : z.2.seen = new ++ w.s.seen := by
    rw [← ez, does_close]; split_ifs
    exacts [rfl, closed_seen _]
  refine steps_shell h hl hr (tkL ▸ L) fun A bu => ?_
  rw [zs] at A
  obtain ⟨y', R, kin, sd', alt⟩ := core A
  obtain ⟨e₁, e₂, at₀⟩ := alt.resolve_left fun u => u.1 b eb
  obtain ⟨b', eb'⟩ : ∃ b', y'.1.1 = .sent b' := by
    rcases kin with ⟨-, u | ⟨_, u⟩⟩ | ⟨_, b', -, u⟩ | ⟨_, _, _, _, u, -⟩
    all_goals first | exact ⟨_, u⟩ | cases eb.symm.trans u
  rw [eb'] at R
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
  have mem₁ : i ∈ taggers a.t (H.length + 2) := by
    unfold taggers; split_ifs with c
    · by_cases sl : a.t.slots = 0
      · rw [signers_plain sl]; exact ok.2.1.2.2.1
      · exact st₁.2.2.2.2.2.2.2.2.2.2.2 (by simp only [lockAt, if_neg sl, H', List.length_cons]; omega)
    · exact ok.2.1.2.2.1
  have eby : (took' a th r y.2).bytes i D b (seeds w.g ((took' a th r y.2).sown i)) (retag D w.g w.s.vault.keys i th 0 y).1.2 = bytesAt D w.g w.K w.S.recs a.t x H' th := by
    have : b = w.msg a.t x H' := by rw [Both.msg, msgAt, ← e₁, eb]; rfl
    rw [show (retag D w.g w.s.vault.keys i th 0 y).1.2 = tagsOn D w.g w.K i th (faceOf y.2 0) b by simp only [retag, eb], e₂, this]
    have bt (l : List (Broadcast G)) (e : l = H'.map (·.1)) (v : Inner G) : List.ofFn (D.wire.code a.t i l v) = List.ofFn (D.wire.code a.t i (H'.map (·.1)) v) := by rw [e]
    exact bt (r :: a.past) (congrArg (r :: ·) ps) _
  have emb : madeBy D i th 0 y = madeBy D i th 0 (w.A a.t x H') := by simp only [madeBy, e₁, e₂]
  rw [s₁] at bu ⊢
  let ev : Event (layered D) := .step i run (.inr (.give p (.reply r handed tags sum list ob))) (.sealed z.1, some (a.t, a.rid, a.age)) []
  let w₀ := w.grown i p new ev
  have h₀ : w₀.Inv m := (h.mono (Nat.le_succ m)).grow tr A
  obtain ⟨ag', lin⟩ := h.stepped (run := run) (x₀ := .inr (.give p (.reply r handed tags sum list ob))) (wd := .sealed z.1) hl ok lv wt A
  have ag₀ : w₀.s.Agrees .view th (taggers a.t (H.length + 2)) := (h₀.agrees A (at₀ ev).1).1 nofun
  rw [d₁, eby, emb, does_close, if_neg fun u => u.2 (by exact ag₀)] at ez
  let f : Formed G := (aged (w.B.mended i a') { took' (w.B.mended i a') th r y'.2 with live := ¬ la }, handed, H')
  have tru (d l) : acts w.g (truly i (w.B.mended i a') f.1 (.reply r handed tags sum list ob) (.sealed ([], [], []))) (shell w.B d l) (w.z, w.u) =
      acts w.g (sealing i f) (shell w.B d l) (w.z, w.u) := by
    have hh : (w.B.formed.lookup (.view, a.th, i)).elim [] (·.2.2) = H := by
      cases c : w.B.formed.lookup (.view, a.th, i) with
      | none =>
        by_contra ne
        have : (w.B.formed.lookup (.view, a.th, i)).isSome := gave fun e => ne (by rw [e]; rfl)
        rw [c] at this; cases this
      | some f₀ => exact h.records.hist _ _ _ _ _ _ c at'
    refine (acts_then _ (acts_get ..)).trans ?_
    rw [show (w.B.mended i a').th = a.th by rw [e], show (shell w.B d l).formed = w.B.formed from rfl, hh]
  have sf : Shadow (aged a { took' a th r y.2 with live := ¬ la }) f.1 := (sh.aged s₂).1
  have fl : decide (¬ f.1.live) = la := by cases la <;> rfl
  have fin {B z' u} (eB : B.desk = w₀.B.desk) (eL : B.log = w₀.B.log) (sa : ∀ c, c.1 ≠ th → B.said.lookup c = w.B.said.lookup c)
      (I : Both.Inv { w₀ with s := z.2, B := B, z := z', u := u } m) (g : z.2.Gave .view th i) (ks : z.2.vault.keys = w.K) :
      Both.Inv ⟨w.g, ⟨w.S.log.add ev, w.S.recs, update w.S.desk i (Both.placed (w.S.desk i) p (aged a { took' a th r y.2 with live := ¬ la }))⟩, z.2,
        shell B (w.booked i p f.1).desk (w.B.log.add ev), z', u, w.fedX, w.opened⟩ m := by
    have a₁ : Both.At { w₀ with s := z.2, B := B, z := z', u := u } i a.t x th H' := ⟨rfl, hi, ok.2.1, by show Tied z.2.seen _ _ _ _; rw [zs]; exact (at₀ ev).1.2.2.2⟩
    have g' := (I.seals.gave ..).1 g
    obtain ⟨f₁, e₄⟩ := Option.isSome_iff_exists.1 g'
    obtain ⟨t₁, x₁, r₁, H₁, a₂, p₂, k₂, -⟩ := I.records.view _ _ f₁ hi e₄
    obtain ⟨rfl, rfl, eH⟩ := At.same (w := { w₀ with s := z.2, B := B, z := z', u := u }) (by show Apart z.2.seen; rwa [zs]) a₁ a₂
    rw [← eH] at p₂
    have := I.seat (p := p) hi (a := aged a { took' a th r y.2 with live := ¬ la }) (a' := f.1) ⟨sf, ok.2.1, by
      show _ ∈ z.2.seen; rw [zs]; exact sub ok.2.2.1, fun _ => .inr ⟨H', ?_⟩⟩ ?_
    · simp only [seated, eB, eL] at this
      simp only [w₀, grown, update_self, update_idem] at this
      exact this
    · rw [s₃]
      refine ⟨a₁, p₂, k₂, congrArg (r :: ·) ps, ag', .inl ⟨?_, ?_, congrArg (· + 1) age, nofun, fun _ => g', mem₁, fun lv₁ n c => ?_⟩⟩
      · show y.2 = (batchAt D w.g z.2.vault.keys w.S.recs a.t x H').2; rw [ks]; exact e₂
      · show Core.Sent D w.g z.2.vault.keys w.S.recs a.t x H'; rw [ks]; exact sn₁
      · have : la = true := ela ▸ decide_eq_true ⟨n, c⟩
        subst this; cases lv₁
    · rw [s₃]
      intro v₀ t x' th' H₁ c' ts msg bg s l _ _ er lt
      have o : (Sum.inl (.opening th' ts msg), v₀) ∈ new ++ w.s.seen := zs ▸ bg.2.2.2.2.2.2
      have ne : v₀ ≠ th := fun u => by subst u; cases A.eq o rv
      have := (lin (show (ages w₀.S.log i a.rid).Nodup by rw [show a.rid = x'.rid from er]; exact l)).1 v₀ t x' th' H₁ c' ts msg ⟨bg.1.1, hi, bg.1.2.2.1, by have := bg.1.2.2.2; rwa [show Mid.seen _ = _ from zs] at this⟩
        (by have := bg.2.2.2.2.1; rwa [Both.A, show Both.K _ = w.K from ks] at this) o (by rw [← sa (v₀, i) ne]; exact s) er.symm
      exact (Nat.not_lt.2 this lt).elim
  refine ⟨.sealed ([], [], []), { took' (w.B.mended i a') th r y'.2 with live := ¬ la }, ?_⟩
  by_cases again : w.B.Gave .view th i
  · obtain ⟨f₁, e₄⟩ := Option.isSome_iff_exists.1 again
    obtain ⟨t₁, x₁, r₁, H₁, a₂, -, -, -, -, -, -, -, -, -, -, -, se, -⟩ := h₀.records.view _ _ f₁ hi e₄
    obtain ⟨rfl, rfl, eH⟩ := At.same (w := w₀) A (at₀ ev).1 a₂
    rw [← eH] at se
    have I := h₀.remade (new := madeBy D i th 0 (w.A a.t x H')) fun c mc => by
      simp only [madeBy, ← e₁, eb] at mc
      split_ifs at mc with ec
      · obtain ⟨k, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 mc)
        have := h₀.tags.given i a.t x th H' (at₀ ev).1 again (st₁.2.2.2.2.2.2.2.2.1 ▸ ec) k
        rwa [show w₀.msg a.t x H' = b from (congrArg bodyOf (e₁.symm.trans eb) :)] at this
      · cases mc
    let w₁ : Both D := { w₀ with s := { w₀.s with made := madeBy D i th 0 (w.A a.t x H') ++ w₀.s.made } }
    have g₁ : w₁.s.Gave .view th i := (h.seals.gave ..).2 again
    have cl (y) : w₁.s.closed w.g true i .view th (taggers a.t (H.length + 2)) y = w₁.s := if_pos g₁
    have z₁ : z.1 = _ := (congrArg Prod.fst ez.symm).trans (sealed_eq (w := w₁) (x := f) (i := i) (l := .view) (v := th) (S := taggers a.t (H.length + 2))
      (m := bytesAt D w.g w.K w.S.recs a.t x H' th) I.seals la (bytesAt D w.g w.K w.S.recs a.t x H' th))
    have z₂ : z.2 = w₁.s := (congrArg Prod.snd ez.symm).trans (cl _)
    refine ⟨w₀.B, w.z, w.u, w.fedX, w.opened, R, (sh.aged s₂).2.trans s₁, fun d l => ?_, fin rfl rfl (fun _ _ => rfl) (z₂ ▸ I) (z₂ ▸ g₁) (z₂ ▸ rfl)⟩
    refine (tru d l).trans ?_
    rw [sealing_on, show f.1.th = th by rw [sf.1]; rfl, show f.1.t = a.t by rw [sf.1]; rfl, show f.1.depth = H.length + 2 from sf.public.1.trans d₁]
    unfold sealingOn
    refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_marking (b := shell w.B d l) (K := w.K) h.static.shown ..)).trans ?_)
    refine (acts_neg (by exact not_not.2 again)).trans ((acts_then _ (acts_get ..)).trans ((acts_pure ..).trans ?_))
    rw [z₁, fl, show w₁.s.closed w₁.g true i .view th (taggers a.t (H.length + 2)) _ = w₁.s from cl _, show marks (shell w.B d l) w.g w.K i .view th (taggers a.t (H.length + 2)) f = shell w.B d l from if_pos again,
      show marks w₁.B w₁.g w₁.K i .view th (taggers a.t (H.length + 2)) f = w₁.B from if_pos again, show (shell w.B d l).sent.lookup (th, i) = _ from se]
    rfl
  · have snd : w₀.Sending i a.t x th r H f := ⟨(at₀ ev).1, (at₀ ev).2, kn, sn₁, mem₁, fun k u => ag' k (by omega), by rw [sf.1]; rfl, by rw [sf.1]; rfl, by rw [sf.1]; rfl,
      by rw [sf.1]; exact congrArg (r :: ·) ps, e₂ ▸ sf.2, again, fun l => ⟨(lin l).2.1, fun v' t' x' H₁ g a₁ er => by
        have := (lin l).2.2 v' t' x' H₁ g a₁ er; omega⟩, good_signer (h.static.log ▸ h.static.bad) bu, rfl⟩
    obtain ⟨B, z', u, eB, eL, sa, T, I⟩ := h₀.sealing (w := w₀) hG sd A snd
    rw [fl] at T
    have z₁ : z.1 = (w₀.tagged' i a.t x th r H f).s.sealedAt w.g true i .view th (taggers a.t (H.length + 2)) la (bytesAt D w.g w.K w.S.recs a.t x H' th) :=
      congrArg Prod.fst ez.symm
    have z₂ : z.2 = (w₀.tagged' i a.t x th r H f).s := congrArg Prod.snd ez.symm
    refine ⟨B, z', u, w.fedX, w.opened, R, (sh.aged s₂).2.trans s₁, fun d l => by rw [z₁]; exact (tru d l).trans (T d l), fin eB eL sa (z₂ ▸ I) (z₂ ▸ closed_gave.2 (.inl rfl)) (z₂ ▸ closed_keys _)⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
