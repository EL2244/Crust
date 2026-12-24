import MoulinUnaided.Proof.Whole.Channels.LateWitStep
open MoulinUnaided.Box MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit.Few
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf replied crew)
open MoulinUnaided.Whole.DigestLayer (Book)
open MoulinUnaided.Whole.Pairwise.Path (high Run walk_keyed)
variable {G : MoulinUnaided.Box.Setup} {k : Kit G} {ρ₀ : ℕ} {K : ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N} {sl : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Slot k.N}
  (OK : (z : (W G).K.Z) → (W G).K.V z) (OG : Point (E G) → Val (E G)) (s : Crs (E G)) {X : Board k}

variable {OK OG s} {z : (W G).K.σ}
structure Good (k : Kit G) (ρ₀ : ℕ) (dr : MoulinUnaided.Whole.Pairwise.Drawn k.N) (sl : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Slot k.N) : Prop where
  honest : Disjoint ((task (G := G) ρ₀).old ∪ (task (G := G) ρ₀).new) G.C
  cap : #(G.on ρ₀) ≤ k.nb
  key : ∀ a, k.K.key (dr.pk a)
  ct : ∀ s, k.K.ct (dr.table s).1 ∧ k.K.dec (dr.sk (k.N.host s.receiver)) (dr.table s).1 = (dr.table s).2
  slot : ∀ j ∈ (task (G := G) ρ₀).old, ∀ i ∈ Others ρ₀ j, ∀ u : MoulinUnaided.Whole.Pairwise.Notes k.N (T G), u.used j i = 0 → u.slot j i = some (sl j i)
variable (g : Good k ρ₀ dr sl) {c : ℕ} {j : MoulinUnaided.Box.Party G}
include g
theorem Good.ends {i} (hj : j ∈ (task (G := G) ρ₀).old) (hi : i ∈ Others ρ₀ j) : (sl j i).sender = j ∧ (sl j i).receiver = i := by
  have := g.slot j hj i hi .init rfl
  unfold Notes.slot at this
  split at this
  · rw [← Option.some.inj this]; exact ⟨rfl, rfl⟩
  · cases this
theorem Good.sym (b) (hb : b ∈ (task (G := G) ρ₀).old ∪ (task (G := G) ρ₀).new) (a)
    (ha : a ∈ (task (G := G) ρ₀).old ∪ (task (G := G) ρ₀).new) (ne : b ≠ a) : Wit.key k ρ₀ dr sl b a = Wit.key k ρ₀ dr sl a b := by
  have e1 := g.ends (mem_all.1 hb) (mem_erase.2 ⟨ne.symm, ha⟩)
  have e2 := g.ends (mem_all.1 ha) (mem_erase.2 ⟨ne, hb⟩)
  exact pairs_hold _ _ _ _ _ _ _ _ _ (e1.1.trans e2.2.symm) (e1.2.trans e2.1.symm) fun z => (g.ct z).2
omit g in
theorem seats_len : (seatsOf (G := G) ρ₀).length = #(G.on ρ₀) := by
  rw [seatsOf, parties, old_new, sdiff_self, List.length_append, length_sort, length_sort]
  rfl
theorem Good.lt (hc : (seatsOf ρ₀)[c]? = some j) : c < k.nb :=
  ((List.getElem?_eq_some_iff.1 hc).1.trans_eq seats_len).trans_le g.cap
theorem Good.free (hc : (seatsOf ρ₀)[c]? = some j) : j ∉ G.C := disjoint_left.1 g.honest (mem_all.2 (seat_old hc))
theorem play_start (ht : (task (G := G) ρ₀).Ok) (hR : 0 < G.coins) (hc : (seatsOf ρ₀)[c]? = some j) (B : Begun K ρ₀ X c) {r e}
    (h : Enter.Hops (crew (scene (ρ k) s (task ρ₀)) j) r) (hr : r ≠ .inl none) (hw : waits r = none) :
    ∃ y X', Plays K dr OK OG s z (go (.start j (task ρ₀) 0) e) X y X' ∧ Begun K ρ₀ X' (c + 1) ∧ Pos k ρ₀ sl X' [] 0 j r c ∧
      Told k ρ₀ K dr sl [] j r y ∧ ∀ c' < c, X'.w.runs[c']? = X.w.runs[c']? ∧ X'.u.own c' = X.u.own c' := by
  have ho := seat_old hc
  have lt := (List.getElem?_eq_some_iff.1 hc).1
  obtain ⟨x, m⟩ := starts (K := (W G).on (pure 0)) (O := OK) (ρ := ρ k) (s := s) (w := X.w) (z := z) ht (mem_sdiff.2 ⟨ho, g.free hc⟩)
    (B.len.1 ▸ g.lt hc) (fun e => ⟨List.eq_nil_of_length_eq_zero (B.len.1.trans (by
      by_contra h0
      rw [honest, Enter.honest_old g.honest] at e
      have h1 : (seatsOf ρ₀)[0]? = some j := by rw [← List.head?_eq_getElem?, seatsOf, parties, List.head?_append, e]; rfl
      exact Enter.seat_ne h1 hc h0 rfl)), hR⟩) h hr
  have bl : X.b.runs.length = c := by rw [B.book]; simp [lt.le]
  have d := MoulinUnaided.Engine.Witness.Walk.below (A := k.A) (nb := k.nb) (b := X.b) (x := .start j (task ρ₀) 0) (a := ⟨c, j, task ρ₀, .start⟩)
    (done := .started) (b' := { X.b with runs := X.b.runs ++ [began k ρ₀ j] }) (looks (OK := OK)) (fun _ _ => by rw [Book.aim, bl])
    (fun _ _ => if_pos ⟨ht, mem_sdiff.2 ⟨mem_all.2 ho, g.free hc⟩, bl ▸ g.lt hc, nofun⟩)
    ((does (acts_both (OG := OG) (K := K) (u := X.c) 0 (g.free hc) (B.len.2 ▸ g.lt hc) ho ho m)).cmap _)
    fun v v' e e' => by rw [Book.note, if_pos (by simp [e, e', seenOf])]; rfl
  obtain ⟨y, u', p, a1, a2, a3, a4, a5, a6⟩ := Path.starts' (S := MoulinUnaided.Whole.DigestLayer.sight k.A (stack k idle)) (K := k.K) (f := k.A.through k.f)
    (k := dr) (e := e) (u := X.u) (v := X.v) d (g.lt hc) (by simp [B.keys.1]) g.honest rfl rfl rfl fun i hi =>
      ⟨g.key _, by rw [g.slot j ho i ((keyed_iff ho).1 hi) _ (B.used c le_rfl j hc i)]; rfl⟩
  have own (i) (hi : i ∈ Others ρ₀ j) := a6 i ((keyed_iff ho).2 hi) _ (g.slot j ho i hi _ (B.used c le_rfl j hc i))
  refine ⟨_, ⟨u', _, _, _, X.v⟩, Under.call (walk_keyed p), ⟨by simp [B.len], B.passed, fun x hx => ?_, fun c' l i hi => ?_, ?_,
    ⟨a3.trans B.keys.1, B.keys.2.1, fun c => a2 ▸ B.keys.2.2.1 c, fun w => a1 ▸ B.keys.2.2.2 w⟩, fun c' l i hi i' => ?_,
    fun j' i h' => ?_, fun x hx => ?_⟩,
    ⟨⟨⟨j, (task ρ₀, []), x, 0, none, 0, none, none⟩, by simp [← B.len.1], rfl, rfl, rfl, rfl⟩, ⟨by rw [B.book]; rfl, a2 ▸ B.keys.2.2.1 c⟩, by simp,
      fun _ => ⟨a1 ▸ B.keys.2.2.2 _, fun i hi => (own i hi).1⟩, by simp [B.passed.2]⟩,
    ⟨rfl, rfl, fun _ => ⟨by simp [nonce, began], fun i hi => (own i hi).2⟩, by simp [sends, hw], by simp⟩,
    fun c' l => ⟨List.getElem?_append_left (B.len.1 ▸ l), a4 c' l.ne⟩⟩
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hx; rfl
    · exact B.kept x hx
  · rw [B.len.1, List.lookup_cons]
    rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
    · rw [beq_false_of_ne l.ne]; exact B.made c' l i hi
    · rw [beq_self_eq_true, Option.some.inj (hc.symm.trans hi)]
  · rw [B.book, List.take_add_one, hc]; simp
  · rw [a5 i i' (.inl (Enter.seat_ne hc hi (by omega)))]; exact B.used c' (by omega) i hi i'
  · rw [a5 j' i (h'.imp (fun n e => n (e ▸ ho)) fun n e => n (mem_all.1 (mem_erase.1 ((keyed_iff ho).1 e)).2))]
    exact B.spare j' i h'
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hx; exact B.len.1.trans_lt (Nat.lt_succ_self c)
    · exact (B.low x hx).trans (Nat.lt_succ_self c)

theorem act_reply {cs giv giv' m k' r' b held v} (B : Glob k ρ₀ K dr sl X (b :: cs)) (hc : (seatsOf ρ₀)[c]? = some j)
    (P : Pos k ρ₀ sl X cs giv j (.inr (m, k')) c) {r : MoulinUnaided.Box.Party G → Halt G}
    (M : ∀ e ∈ m.echo, ∀ i ∈ (task (G := G) ρ₀).old, At X.w e (task ρ₀, cs) i (sentOf (r i)).dealing ∧
      X.c.sent.lookup (i, e, (task ρ₀, cs)) = some op ∧ b.aux i = op ∧ cs.getLast?.elim [] (·.aux i) = listing (K i) 0)
    (h2 : cs = [] → b.aux j = listing (K j) 0 ∧ b.nonces = fun i => if i ∈ seatsOf ρ₀ then .inl ((seatsOf ρ₀).idxOf i) else .inr 0)
    (hO : ∀ e ∈ m.echo, ∀ a, OG (a, e, 0) = v)
    (hg : giv' = if m.echo = some .one then ∑ i ∈ (task (G := G) ρ₀).old, (sentOf (r i)).dealing (some j) else giv)
    (hk : ∀ y, (∀ e ∈ m.echo, y = v.1) →
      Enter.Hops (k' ⟨b.body, held, giv', y, if m.echo = some .four then v.2 else 0, none⟩) r') (hne : r' ≠ .inl none) :
    ∃ a uc w, Does (ρ k) OK OG ((stack k idle).act (.reply c b held 0)) (st s K X.c X.w z)
        (some (.inl (((sentOf r').body, fun i => if i ∈ (task (G := G) ρ₀).new ∩ G.C then (sentOf r').dealing (some i) else 0), opened r')))
        (st s K uc w z) ∧ a.party = j ∧ a.dg = (task ρ₀, b :: cs) ∧ a.rest = none ∧ a.given = giv' ∧
      w.runs = X.w.runs.set c (landed a r') ∧ w.passed = [] ∧ (∀ x ∈ uc.kept, x ∈ X.c.kept) ∧ uc.made = X.c.made ∧
      (∀ e ds i σ, i ≠ j ∨ ds.length ≠ cs.length + 1 → At X.w e (task ρ₀, ds) i σ → At w e (task ρ₀, ds) i σ) ∧
      (∀ e, (r'.isLeft ∧ e = .final) ∨ waits r' = some e → At w e (task ρ₀, b :: cs) j (sentOf r').dealing) ∧
      uc.sent = (waits r').toList.map (fun e => ((j, e, (task ρ₀, b :: cs)), op)) ++ X.c.sent := by
  obtain ⟨a, ha, rfl, hd, h3, rfl⟩ := P.run
  have ho := seat_old hc
  obtain ⟨h, hh⟩ : ∃ h, ((task (G := G) ρ₀).old.sort (· ≤ ·)).head? = some h :=
    Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort _).2 ho)))
  have hh' : h ∈ (task (G := G) ρ₀).old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  have old := Enter.honest_old g.honest
  have pc (e : Echo) : e.pieces (task (G := G) ρ₀) = (task ρ₀).old := by cases e <;> rfl
  let w₁ := m.echo.elim X.w fun n => X.w.fix n (task ρ₀, cs) v
  have same : w₁.runs = X.w.runs ∧ w₁.passed = X.w.passed ∧ ∀ e d i σ, At X.w e d i σ → At w₁ e d i σ := by
    unfold w₁; cases m.echo; exacts [⟨rfl, rfl, fun _ _ _ _ => id⟩, ⟨rfl, rfl, fun _ _ _ _ h => h.fix v⟩]
  let a₁ := landed a (.inr (m, k'))
  have mv := replies (K := (W G).on (pure 0)) (O := OK) (ρ := ρ k) (s := s) (w := w₁) (z := z) (c := c) (a := a₁) (b := b)
    (held := held) (r := r') (g := v.2) (giv := giv') (same.1 ▸ ha) rfl h3 (fun e => by
      have e : cs = [] := (congrArg Prod.snd hd).symm.trans e
      obtain ⟨l1, l2⟩ := List.getElem?_eq_some_iff.1 hc
      refine ⟨by
        have := (show (seatsOf ρ₀).Nodup from Enter.seats_nodup (task ρ₀)).idxOf_getElem c l1
        simp [(h2 e).2, a₁, landed, ← l2, this], fun i n hi => ?_⟩
      rw [(h2 e).2] at hi
      dsimp only at hi
      split at hi
      · cases hi; rw [same.1, B.len]; exact List.idxOf_lt_length_iff.2 ‹_›
      · cases hi) (fun n hn i hi => by
      obtain ⟨τ, e, -⟩ := same.2.2 _ _ _ _ (M n hn i (mem_all.1 (Enter.senders_sub _ n (hd ▸ (mem_sdiff.1 hi).1 :)))).1
      exact (show a₁.dg = _ from hd) ▸ e ▸ rfl) (fun e => by
      simp only [w₁, e, Option.elim_some, World.fix, if_true, show a₁.dg = _ from hd, List.lookup_cons_self]) (by
      rw [hg, show a₁.dg = _ from hd]
      refine ite_congr rfl (fun e => ?_) fun _ => rfl
      rw [show (task (G := G) ρ₀, cs).1.old \ (E G).C = _ from old]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨τ, -, e', q, -⟩ := same.2.2 _ _ _ _ (M _ e i hi).1
      rw [e', ← q]; rfl) (hk _ fun e he => by
      simp only [w₁, Option.mem_def.1 he, Option.elim_some, Option.getD_some, show a₁.dg = _ from hd]
      exact (M e he h hh').1.coin (by rw [honest]; exact old.symm ▸ hh) v) hne
  have lt : c < w₁.runs.length := (List.getElem?_eq_some_iff.1 (same.1 ▸ ha)).1
  have dg : (replied a₁ b giv').dg = (task ρ₀, b :: cs) := by simp [replied, a₁, landed, hd]
  obtain ⟨uc, sh, q1, q2, q3⟩ : ∃ uc, Shows X.c c a.party (task ρ₀, b :: cs) (waits r') (opened r') uc ∧
      (∀ x ∈ uc.kept, x ∈ X.c.kept) ∧ uc.made = X.c.made ∧
      uc.sent = (waits r').toList.map (fun e => ((a.party, e, (task ρ₀, b :: cs)), op)) ++ X.c.sent := by
    rcases hw : waits r' with _ | e
    · exact ⟨X.c, .inl ⟨rfl, by simp [opened, hw], rfl⟩, fun _ => id, rfl, rfl⟩
    refine ⟨_, .inr ⟨e, rfl, (0, 0), pc e ▸ ho, by unfold Digest.under; split <;> rfl, ?_, ?_, by simp [opened, hw, op], rfl⟩,
      fun x hx => (List.mem_filter.1 hx).1, rfl, rfl⟩
    · refine List.lookup_eq_none_iff.2 fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      refine bne_iff_ne.2 fun e => ?_
      have := P.fresh x hx (congrArg Prod.fst e).symm
      rw [← e] at this
      exact Nat.not_succ_le_self _ this
    · rcases hl : X.c.kept.lookup (c, MoulinUnaided.Whole.LatticeCommit.number e) with _ | y
      · exact .inl rfl
      · exact .inr (congrArg some (B.kept (_, y) (mem_of_lookup hl)))
  have sn := seen_of (X := X) ha
  rw [show a.dg = _ from hd] at sn
  have tst (n) (hn : n ∈ m.echo) := tests.2.1 _ K X.c a.party n (task ρ₀, cs) b (fun _ _ => (0, 0))
    (fun i hi => ⟨(M n hn i (pc n ▸ hi)).2.2.2.trans
        (have o : i ∈ (task (G := G) ρ₀).old := pc n ▸ hi; own_both o o _).symm, (M n hn i (pc n ▸ hi)).2.2.1⟩) fun i hi => by
      rw [show Digest.under (task ρ₀, cs) n = (task ρ₀, cs) by unfold Digest.under; split <;> rfl]
      exact (M n hn i (pc n ▸ (mem_sdiff.1 hi).1)).2.1
  have act := acts_reply (name := sidOf) (W := W G) (ρ := ρ k) (OK := OK) (s := s) (z := z) (held := held) (OG := OG) (K := K) (u := X.c) (off := 0) (w' := { w₁ with
      runs := w₁.runs.set c (landed (replied a₁ b giv') r'), tags := Enter.tagged (replied a₁ b giv') r' ++ w₁.tags }) (y := Walk.sight (replied a₁ b giv') r') (e' := waits r')
    (d' := (task ρ₀, b :: cs)) sn (fun e => (B.made c _ hc).trans (congrArg some (h2 e).1.symm)) (fun n hn => (tst n hn).1) ho (by
      have : ((waits (.inr (m, k'))).elim X.w fun n => X.w.fix n (task ρ₀, cs)
          (OG (sidOf (Digest.near (task ρ₀, cs)), n, ∑ i ∈ n.pieces (task ρ₀), piece (b.aux i)))) = w₁ := by
        show m.echo.elim _ _ = m.echo.elim _ _
        rcases he : m.echo with _ | n
        · rfl
        have z0 : ∑ i ∈ n.pieces (task (G := G) ρ₀), piece (b.aux i) = 0 := (tst n he).2.trans (sum_const_zero ..)
        simp only [Option.elim_some, z0, hO n he]
      erw [this]
      exact mv) (by
      rw [seenOf, List.getElem?_map, List.getElem?_set_self lt, ← dg]
      rcases r' with _ | _ <;> rfl) sh
  have act' := (does act).cmap (MoulinUnaided.Whole.BaseView.flown (W G) (MoulinUnaided.Whole.BaseLayer.side k.pk))
  simp only [Walk.sight, dg] at act'
  refine ⟨replied a₁ b giv', uc, _, act', rfl, dg, rfl, rfl,
    congrArg (List.set · _ _) same.1, same.2.1.trans B.passed, q1, q2, fun e ds i σ ne h => (same.2.2 _ _ _ _ h).other (a := replied a₁ b giv')
      (ne.imp id fun ne e => ne (by rw [dg] at e; exact Digest.length_of_near e)) _, fun e he => ?_, q3⟩
  rw [← dg]
  rcases r' with o | ⟨m', k''⟩
  · obtain rfl : e = .final := he.elim (·.2) nofun
    exact at_head (τ := ⟨a.party, .final, _, 0, none⟩) rfl
  · have he : m'.echo = some e := he.resolve_left (by simp)
    refine at_head (τ := ⟨a.party, e, _, m'.dealing, m'.coin⟩) (l := w₁.tags) ?_
    have : a.party ∈ e.senders (task (G := G) ρ₀) := by cases e <;> first | exact mem_all.2 ho | exact ho
    simp [Enter.tagged, he, Option.filter, dg, show (replied a₁ b giv').party = a.party from rfl, this]
end Moulin.Proof.Late.Wit.Few
