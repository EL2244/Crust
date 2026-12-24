import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartPremises
open Shared.Gauss Moulin.Engine Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}

def keyPt (X : Tables) (rho : Key) (T : Vec 6 Fq) : Point :=
  Sum.inr (Fun.hash (encode (label "key" :: [List.ofFn rho, packT T, X.imageOf rho T])))

theorem lowerAct_hashPt {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {y : Bytes}
    {b b' : Lower k last} {l l' : List Point} {v : (Fun.hash y).Ans} (h : LowerAct k last X (.fn (.hash y)) (b, l) v (b', l')) :
    v = X.call (.hash y) ∧ b' = b ∧ l' = l ++ [Sum.inr (Fun.hash y)] := by
  obtain ⟨pts, hm, hl⟩ := h
  have e : (Hop.raise ((onBytesFed k last).host (.fn (.hash y)) b)).via (toPointB k last) =
      Prog.ask (Sum.inr (Fun.hash y) : Point) fun v => Prog.ret (v, b) := by
    rw [lowerProg_fn]; rfl
  have hm2 := tracedAt_mem_of_eq X.pt e _ _ hm
  simp only [tracedAt, PMF.support_map, PMF.support_pure, Set.image_singleton, Set.mem_singleton_iff] at hm2
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm2
  exact ⟨rfl, rfl, hl⟩

section
variable {k : Kit G} {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {X : Tables} {d : Hosts G}
  {z : Lower k last × List Point}

theorem wpL_hashedPt {P : Option Bytes → Hosts G → Lower k last × List Point → Prop} (w : String) (parts : List Bytes)
    (u : P (some (hashAtX X w parts)) (d.saw [encode (label w :: parts)])
      (z.1, z.2 ++ [Sum.inr (Fun.hash (encode (label w :: parts)))])) :
    WpL k last X (hashed w parts) d z P := by
  rintro r d' z' ⟨y, z₁, v, e, e'⟩
  obtain ⟨b, l⟩ := z
  obtain ⟨b₁, l₁⟩ := z₁
  obtain ⟨ey, eb, eq⟩ := lowerAct_hashPt v
  cases e; cases e'; subst ey; subst eb; subst eq
  exact u
end

theorem readTask_kind_of {dd v : Bytes} {kind : Fin 256} {rest : List Bytes} {x : TaskOf}
    (hdec : decodeParts dd = some (v :: [kind] :: rest)) (hx : readTask dd = some x) : x.kind = kind.val := by
  simp only [readTask, hdec, Option.bind_some, List.getD_cons_succ, List.getD_cons_zero] at hx
  split_ifs at hx <;> (obtain rfl := Option.some_inj.1 hx.symm; rfl)

theorem starting_keyPt (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (j : Party G) (dd : Bytes)
    (d : Hosts G) (b : Lower k last) (l : List Point) (y : Option Bytes) (d' : Hosts G) (b' : Lower k last)
    (l' : List Point) (h : Approvals.Path (LowerAct k last X) (starting k j dd d) (b, l) (y, d') (b', l'))
    {g : Option (Grant G)} {rr : Report} (hN : StartNeeds k X d j dd g rr) {x : TaskOf} (hx : readTask dd = some x)
    (hk : x.kind ≠ 1) : keyPt X rr.rho rr.t ∈ l' := by
  suffices hw : WpL k last X (starting k j dd) d (b, l)
      (fun _ _ z' => ∀ g rr, StartNeeds k X d j dd g rr → keyPt X rr.rho rr.t ∈ z'.2) from hw y d' (b', l') h g rr hN
  unfold starting
  rw [wpL_bind, wpL_get]
  simp only
  split
  · rename_i parts v kind K roster sts nm more hdec
    have hxk : x.kind = kind.val := readTask_kind_of hdec hx
    rw [wpL_bind, wpL_need]
    refine ⟨fun hap => ?_, fun hap => ?_⟩
    · simp only
      split
      · rename_i r hr
        by_cases hk1 : kind ≠ 1
        · rw [if_pos hk1, wpL_bind]
          unfold Report.keyHash
          rw [wpL_bind]
          refine wpL_ora ?_
          simp only
          rw [wpL_bind]
          refine wpL_hashed _ _ fun q1 => ?_
          simp only
          refine wpL_hashedPt _ _ ?_
          simp only
          have hin : ∀ (l0 : List Point), keyPt X r.rho r.t ∈
              (l ++ [Sum.inl (Moulin.Proof.Box.Ora.a r.rho)] ++ q1 ++
                [Sum.inr (Fun.hash (encode (label "key" :: [List.ofFn r.rho, pack [(true, 1536)] (ofQ (nth r.t)),
                  hashAtX X "image" [pack [(true, 1536)] (ofQ (nth ((X.ora (.a r.rho)).app fun n =>
                    (ofQ (nth r.t) n).2)))]])))]) ++ l0 := by
            intro l0
            apply List.mem_append_left
            apply List.mem_append_right
            exact List.mem_singleton_self _
          have hrr : ∀ g' rr', StartNeeds k X d j dd g' rr' → rr' = r := by
            intro g' rr' hN'
            obtain ⟨hg', -, hrr', -⟩ := (startNeeds_iff k hdec _ _).1 hN'
            subst hg'
            rw [← hrr'] at hr
            exact Option.some_inj.1 hr
          rw [wpL_bind, wpL_need]
          refine ⟨fun hn => ?_, fun hn => ?_⟩
          · simp only
            rw [wpL_bind, wpL_pass]
            intro y0 z' hact
            obtain ⟨pts, -, hl'⟩ := hact
            cases y0 with
            | none =>
              intro g' rr' hN'
              obtain rfl := hrr g' rr' hN'
              simp only [id] at *
              rw [hl']
              simpa [List.append_assoc] using hin pts
            | some m =>
              simp only [id]
              rw [wpL_bind, wpL_modify]
              simp only
              rw [wpL_pure]
              intro g' rr' hN'
              obtain rfl := hrr g' rr' hN'
              rw [hl']
              simpa [List.append_assoc] using hin pts
          · intro g' rr' hN'
            obtain rfl := hrr g' rr' hN'
            obtain ⟨-, -, -, hkh⟩ := (startNeeds_iff k hdec _ _).1 hN'
            exact absurd (hkh hk1) hn
        · exfalso
          have : kind = 1 := not_not.1 hk1
          exact hk (by rw [hxk, this]; rfl)
      · rename_i hr
        rw [wpL_failure]
        intro g' rr' hN'
        obtain ⟨hg', -, hrr, -⟩ := (startNeeds_iff k hdec _ _).1 hN'
        subst hg'
        rw [← hrr] at hr
        exact absurd rfl (hr rr')
    · intro g' rr' hN'
      obtain ⟨hg', hap', -⟩ := (startNeeds_iff k hdec _ _).1 hN'
      subst hg'
      exact absurd hap' hap
  · rename_i hno
    rw [wpL_failure]
    rintro g' rr' ⟨v, kind, K, roster, sts, nm, more, hdec, -⟩
    exact absurd hdec (hno _ _ _ _ _ _ _)

section
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {pq : QParts B W}

theorem start_hjr {d : Drawn} {r : Rest} {n : ℕ} {hist : List Point}
    {w : World (partyQ (G := G) pq) (Tables.of k r d)} {t : Beside k N fin out last}
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) {h : Party G} {q : SignerQ B W} {p : Proc G}
    (hq : w.proc h = some q) (hp : t.st.procs h = some p) {box : Box} {dd : Bytes} {tk : Asked} {place : ℕ}
    {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk true =
      some (place, need, true))
    {x : TaskOf} (hx : readTask dd = some x) {j : Party G} (hjh : k.host j = h)
    {g : Option (Grant G)} {rr : Report} (hN : StartNeeds k (Tables.of k r d) t.held j dd g rr)
    {parts : List Bytes} {task : MoulinMajority.Task G} {keys : Party G → ℕ}
    (hT : testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys)) (hjn : j ∈ task.receivers)
    {asked : List Point} (hpt : keyPt (Tables.of k r d) rr.rho rr.t ∈ asked) (hnc : ¬ Collides (Tables.of k r d) hist asked)
    (hks : ∀ e ∈ t.st.stored, keyPt (Tables.of k r d) e.rho e.t ∈ hist)
    (hjs : ∀ a e, q.party.approvals.new a = some e → ∃ (rho : Key) (T : Vec 6 Fq),
      e.1.key = List.ofFn rho ++ packT T ∧ keyPt (Tables.of k r d) rho T ∈ hist) :
    ∃ y ∈ t.wires.stored, y.2.1 = tk.keyShare.getD [] ∧
      (({ p with calls := p.calls + 1 } : Proc G).keyFor true x).1 = y.2.2.1.rho ∧
      (({ p with calls := p.calls + 1 } : Proc G).keyFor true x).2 = y.2.2.1.t := by
  obtain ⟨hpt', -, -, -, -⟩ := (ht.procs h).2 q p hq hp
  have fits := (taskIn_eq_some.1 htk).1
  obtain ⟨jq, rfl⟩ : ∃ jq, need = .join jq := by
    rcases need_kind htk hadm with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, jq, h1, -⟩
    · cases h1
    · cases h1
    · cases h1
    · exact ⟨jq, h1⟩
  obtain ⟨hk3, -⟩ := need_join hadm
  obtain ⟨sz, kd, kb, ros, sts, nm, more, ρ, hdec, -, hρ, hcase⟩ := testsOf_three hT
  have hda := decode_asked htk
  rw [hdec] at hda
  simp only [Option.some.injEq, List.cons.injEq] at hda
  obtain ⟨-, hkd, -, hros, -, hnm, hmore⟩ := hda
  have hkv : kd.val = 3 := by
    have : kd = tk.kind := by simpa using hkd
    rw [this, hk3]
  rcases hcase with ⟨h1, -⟩ | ⟨-, -, h2, -⟩ | ⟨nw, ykey, xh, ρ', -, hm, hheld, hρ', -, -, hyk, htask, -⟩
  · omega
  · omega
  subst hm
  have hxh := List.find?_some hheld
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hxh
  have hxhm := List.mem_of_find?_eq_some hheld
  obtain ⟨hg, -, hrr, hkh⟩ := (startNeeds_iff k hdec g rr).1 hN
  obtain ⟨-, -, hkey⟩ := hkh (by omega)
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hkey
  have hyk' : (Tables.of k r d).keyHash rr.rho rr.t = (Tables.of k r d).keyHash xh.2.2.1.rho xh.2.2.1.t := by
    rw [← hkey, hyk]; rfl
  obtain ⟨e, he, -, -, f3, f4, -⟩ := ht.wire.recsOf xh hxhm
  have hkx : keyPt (Tables.of k r d) xh.2.2.1.rho xh.2.2.1.t ∈ hist := by rw [f3, f4]; exact hks e he
  obtain ⟨e1, e2⟩ := keyHash_eq_of hnc hpt (List.mem_append_left _ hkx) hyk'
  refine ⟨xh, hxhm, by rw [hxh.1, hnm], ?_⟩
  obtain ⟨nm0, hrec0⟩ : ∃ nm0, tk.keyShare = some nm0 := by
    rcases fits.kind with ⟨h1, -⟩ | ⟨h2, hr, -⟩ | ⟨-, hr, -⟩ | ⟨-, hr, -⟩
    · exfalso; rw [h1] at hk3; exact absurd hk3 (by decide)
    · exfalso; rw [h2] at hk3; exact absurd hk3 (by decide)
    · exact Option.isSome_iff_exists.1 hr
    · exact Option.isSome_iff_exists.1 hr
  have hnm0 : nm = nm0 := by rw [hnm, hrec0]; rfl
  subst hnm0
  have hnw0 : tk.new = some nw := by
    rw [Asked.more, fits.pack_none (by intro e; rw [e] at hk3; cases hk3)] at hmore
    cases hn : tk.new with
    | none => rw [hn] at hmore; cases hk2 : tk.key <;> simp [hk2] at hmore
    | some v => rw [hn] at hmore; cases hk2 : tk.key <;> simp [hk2] at hmore; rw [hmore.1]
  have hnml : nm.length = 64 := fits.long nm (by simp [hrec0])
  have hnwl : nw.length = 64 := fits.long nw (by simp [hnw0])
  have hneed := admit_need (any_plain hadm nofun)
  unfold PartyQ.needOf at hneed
  have hjq : q.party.approvals.joined tk = some jq := by
    split at hneed
    · cases hneed
    · obtain ⟨y, -, e⟩ := Option.map_eq_some_iff.1 hneed; cases e
    · obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 hneed
      obtain ⟨nr', -, e'⟩ := Option.map_eq_some_iff.1 e; cases e'
    · obtain ⟨jq', hjq', e⟩ := Option.map_eq_some_iff.1 hneed
      simp only [NeedQ.join.injEq] at e; subst e; exact hjq'
    · cases hneed
  unfold ApprovalsQ.joined at hjq
  obtain ⟨pr, hpr, hnew⟩ := Option.bind_eq_some_iff.1 hjq
  obtain ⟨⟨jq', m⟩, happr, e⟩ := Option.map_eq_some_iff.1 hnew
  simp only at e
  rw [e] at happr
  obtain ⟨nm', nw', hrn', hnw', rfl⟩ := pairOf_some hpr
  rw [hrec0] at hrn'; obtain rfl := Option.some_inj.1 hrn'
  rw [hnw0] at hnw'; obtain rfl := Option.some_inj.1 hnw'
  obtain ⟨-, e0, hl0, -, -, hko⟩ := (hpt'.mem.joining nm nw hnml hnwl).2 _ _ happr
  have hk0 : jq.key = List.ofFn e0.2.2.rho ++ packT e0.2.2.t := by
    unfold keyOf at hko
    split at hko
    · next hx0 => have := Classical.choose_spec hx0; rw [Option.some_inj.1 hko] at this; exact this.symm
    · cases hko
  have hjoin : (G.committee j, nw) ∈ t.held.committees := by
    have hjh' : G.committee j = ρ' := by
      rw [htask] at hjn
      simpa [Task.receivers, Setup.members] using hjn
    obtain ⟨x', hx', ex'⟩ := Option.map_eq_some_iff.1 hρ'
    have hx'm : x' ∈ t.st.committees := by rw [← ht.wire.committees]; exact List.mem_of_find?_eq_some hx'
    have hx'2 : x'.2.2 = nw := by simpa using List.find?_some hx'
    rw [ht.committees.duty]
    exact List.mem_map.2 ⟨x', hx'm, by rw [hjh', ← ex', hx'2]⟩
  have hkd3 : kd = 3 := Fin.ext hkv
  have hJ : (¬ (kd = 2 ∨ kd = 4) ∧ (G.committee j, if kd = 3 then [nw, ykey].headD [] else ros) ∈ t.held.committees) := by
    refine ⟨by rw [hkd3]; decide, ?_⟩
    rw [if_pos hkd3]; exact hjoin
  rw [if_pos (by simpa using hJ)] at hrr
  obtain ⟨gr, rfl, hgrr⟩ : ∃ gr, g = some gr ∧ gr.r = rr := by
    cases hgg : g with
    | none => rw [hgg] at hrr; cases hrr
    | some gr => rw [hgg] at hrr; exact ⟨gr, rfl, (Option.some_inj.1 hrr).symm⟩
  rw [if_neg (by rw [hkd3]; decide)] at hg
  have hgrm : gr ∈ t.held.grants := List.mem_of_find?_eq_some hg.symm
  have hgrp := List.find?_some hg.symm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgrp
  obtain ⟨hgh, hgj, hgn, hgw⟩ := hgrp
  have hmarks : Marks h true (digOf nm, digOf nw) gr := by
    refine ⟨hgh.trans hjh, ?_, by rw [hgn]; exact (Rust.ofFn_fix 64 nm hnml).symm, ?_⟩
    · rw [hgj]; simpa using hJ
    · rw [hgw, if_pos hkd3]; exact (Rust.ofFn_fix 64 nw hnwl).symm
  obtain ⟨nG, -, hGA⟩ := hpt'.grants
  obtain ⟨-, z, hzk, hzh⟩ := hGA.file (digOf nm, digOf nw) gr hgrm hmarks (jq, m) (by rw [happr]; rfl)
  obtain ⟨rho, T, hjk, hpk⟩ := hjs (digOf nm, digOf nw) (jq, m) happr
  have hz := keyBytes_inj (hzk.trans hjk)
  obtain ⟨r1, r2⟩ := keyHash_eq_of hnc hpt (List.mem_append_left _ hpk) (by rw [← hgrr, ← hzh, hz.1, hz.2])
  have he0 := keyBytes_inj (hk0.symm.trans hjk)
  have hxe : x = ⟨tk.kind.val, tk.committee, nm, if tk.kind.val = 3 then tk.new.getD [] else []⟩ := by
    have := readTask_of_taskIn htk; rw [hx, hrec0] at this; exact Option.some_inj.1 this
  subst hxe
  simp only [Proc.keyFor, if_true, hk3, hnw0, Option.getD_some, hl0, Option.elim]
  exact ⟨he0.1.trans (r1.symm.trans e1), he0.2.trans (r2.symm.trans e2)⟩
end

section
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) (M : ℕ)
theorem start_hjr_path (hpq : pq.Sound) (hG : G.Ok) (hk : k.Ok) (hw64 : System.Platform.numBits = 64) (hR : Reach k M)
    (d : Drawn) (h : Party G) (new : Bool) (dd : Bytes) (f : Fault) (c : ℕ) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) (Tables.of k r d)) (t : Beside k N fin out last) (u : Fin 3 → Sixty)
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (hn : n < M) (q : SignerQ B W) (p : Proc G)
    (hq : w.proc h = some q) (hp : t.st.procs h = some p) (hpass : w.Passes k N h (if new then .join dd else .start dd))
    (hbelow : t.below.1.2.2.1.runs.length ≤ t.st.links ∧
      (∀ c, (t.below.1.2.2.1.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = c) ≤
        if c = 0 then t.st.keysLed else if c = 2 then t.st.resharingsLed else t.st.links) ∧
      (∀ y ∈ t.wires.stored, ∃ z ∈ t.state.stored, z.1 = y.1 ∧ z.2.1 = y.2.2.1) ∧
      (t.below.2.2.2.length ≤ 256 * t.st.keygen ∧ 256 * t.st.keygen ≤ k.m) ∧ t.below.2.1.pk = w.pk)
    {tk : Asked} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d)
      { q.party with host := q.party.host.enter ⟨u, f, w.disk h, c⟩ } dd tk new = some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    {b0 : Lower k last} {l0 : List Point} {y : Option Bytes} {d2 : Hosts G} {b2 : Lower k last} {l2 : List Point}
    (hh2 : GateRun k last (Tables.of k r d) (.inl (.inr (.start j dd))) (t.held, b0, l0) y (d2, b2, l2))
    (hnc : ¬ Collides (Tables.of k r d) hist l2)
    (hks : ∀ e ∈ t.st.stored, keyPt (Tables.of k r d) e.rho e.t ∈ hist)
    (hjs : ∀ a e, q.party.approvals.new a = some e → ∃ (rho : Key) (T : Vec 6 Fq),
      e.1.key = List.ofFn rho ++ packT T ∧ keyPt (Tables.of k r d) rho T ∈ hist) :
    new = true → ∃ y ∈ t.wires.stored, y.2.1 = tk.keyShare.getD [] ∧
      (({ p with calls := p.calls + 1 } : Proc G).keyFor true x).1 = y.2.2.1.rho ∧
      (({ p with calls := p.calls + 1 } : Proc G).keyFor true x).2 = y.2.2.1.t := by
  intro hnew
  subst hnew
  obtain ⟨x', j', g, rr, hx', hj', -, -, hN, parts, task, keys, hT, -, -, -⟩ :=
    t1_admit k N fin out last pq r hpq hG hw64 hR d n hn hist w t ht h q p hq hp true dd ⟨u, f, w.disk h, c⟩ rfl hpass
      hk.2.2.1 htk hadm hbelow.1 hbelow.2.1 hbelow.2.2.1 hbelow.2.2.2.1 hbelow.2.2.2.2
  rw [hx] at hx'; obtain rfl := Option.some_inj.1 hx'
  rw [hj] at hj'; obtain rfl := Option.some_inj.1 hj'
  have hjh := start_host hk.2.2.1 ht hpass.1 hj
  have hjn := ((admit_side k N fin out last pq r hG d n hist w t ht h q p hq hp true dd _ rfl hpass hk.2.2.1 htk hadm hx hj
    parts task keys hT).2 rfl).1
  have hk3 : x.kind ≠ 1 := by
    have hkv : tk.kind.val = 3 := by
      rcases need_kind htk hadm with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨hk3, -, -⟩
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact hk3
    have hxe := readTask_of_taskIn htk
    rw [hx] at hxe
    rw [Option.some_inj.1 hxe]
    show tk.kind.val ≠ 1
    omega
  have hpt := starting_keyPt k last (Tables.of k r d) j dd t.held b0 l0 y d2 b2 l2 hh2 hN hx hk3
  exact start_hjr ht hq hp htk hadm hx hjh hN hT hjn hpt hnc hks hjs
end
end Refine.MoulinMajorityFull
