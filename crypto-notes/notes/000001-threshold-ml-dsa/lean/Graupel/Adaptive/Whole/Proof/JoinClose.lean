import Graupel.Adaptive.Whole.Proof.JoinSend
/-! # The join: the last message, and the pads of a corrupted party -/
noncomputable section
namespace Graupel.Falls.Wide.Scene
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
variable {E : Evaluator} {G : Scene E} {m m' M : Memory E} {w : Left E} {s : Store E} {t : Low}
  {B : Fixed E} {a : Attempt} {H : Finset Party} {x z : Input E} {j : Party}

theorem touch_send {b : Book (Input E)} (n : x ≠ z) : (G.touched (b.send (Input.name G.P) Input.set z j) x).out x = (G.touched b x).out x ∧
    (b.send (Input.name G.P) Input.set z j).sent x = b.sent x := by
  refine ⟨?_, (Book.send_sent ..).trans (if_neg n)⟩
  simp only [Book.touch_out, Book.send_marked, Book.send_out, Book.send_seen, n, false_or, false_and, if_false]
/-- The list of released messages after a step that may give a lock. -/
def freedAt (G : Scene E) (m : Memory E) (c : Prop) (B : Fixed E) (a : Attempt) (H : Finset Party) (μ : Bytes) (l' : Fin P4) : List Bytes :=
  if c ∧ ∀ k ∈ H, ∃ y ∈ m.live k B a, frees G.P G.κ y l' then μ :: m.freed else m.freed
theorem note_left {c : Prop} [Decidable c] {μ l'} : (if c then G.codeL.note m B a H μ l' else m) = { m with freed := G.freedAt m c B a H μ l' } := by
  unfold Code.note freedAt
  by_cases q : c <;> by_cases q' : ∀ k ∈ H, ∃ y ∈ m.live k B a, frees G.P G.κ y l'
  · rw [if_pos q, if_pos (And.intro q q')]; exact if_pos q'
  · rw [if_pos q, if_neg fun d : c ∧ _ => q' d.2]; exact if_neg q'
  all_goals rw [if_neg q, if_neg fun d => q d.1]
theorem note_right {c : Prop} [Decidable c] {μ l'} : (if c then G.codeR.note m B a H μ l' else m) =
    { m with freed := (if c then G.codeR.note m B a H μ l' else m).freed } := by
  unfold Code.note; split_ifs <;> rfl
theorem freed_sub {c μ l'} : m.freed ⊆ G.freedAt m c B a H μ l' := by
  unfold freedAt; split_ifs; exacts [List.subset_cons_self .., List.Subset.refl _]
theorem input_seen (g : Good G.P m) {k} (h : m.input G.P k B a .response = some x) : x ∈ m.book.seen ∧ x.batch = B := by
  refine ⟨?_, (g.chain.input h).1⟩
  simp only [Memory.input, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨y, e, v, d, rfl⟩ := h
  exact g.pads.seen (g.pads.closed d e).2
theorem closed_some {k d} (h : m.input G.P k B a d = some x) (n : d = .lock ∨ d = .response) : (m.tries k B a).closed ≠ none := fun e => by
  rcases n with rfl | rfl <;> simp [Memory.input, e] at h

theorem goal_close (j B a v') : G.Goal (.close j B a v') := fun m w s t l z n => by
  simp only [Code.serve, show Memory.live { m with freed := l } j B a = m.live j B a from rfl, free_iff]
  have no : G.J t (pure (none, m, w)) (pure (none, { m with freed := l }, s)) (G.Post (ρ := Option (LockShare × ResponseShare))) :=
    .ret (.inr ⟨rfl, ⟨l, rfl⟩, z⟩)
  split; swap; · exact no
  rename_i y l' e ev
  by_cases g : m.Free j ∧ (m.tries j B a).told ∧ (m.tries j B a).closed = none
  swap; · rw [if_neg g, if_neg g]; exact no
  rw [if_pos g, if_pos g, note_left]
  obtain ⟨d1, d2, d3, d4, bd, -⟩ := z.good.chain.live e
  obtain ⟨⟨_, str, _, _, b⟩, W, o, p⟩ := y
  dsimp only at d1 d2 d3 d4 bd; subst d1 d2 d3 d4
  rename_i j a
  set y : Live E := ⟨⟨j, str, W.toFixed, a, b⟩, W, o, p⟩
  set xz := y.onResponse G.P v'; set xl := y.onLock G.P v' l'
  set b₁ := m.book.send (Input.name G.P) Input.set xz j; set b₂ := b₁.send (Input.name G.P) Input.set xl j
  set m₀ := m.put j W.toFixed a { m.tries j W.toFixed a with closed := some (v', l') }
  generalize hf : G.freedAt _ _ _ _ _ _ _ = fr
  have st := Step.close (P := G.P) fr e ev g.1 g.2.1 g.2.2 (hf ▸ freed_sub (m := { m₀ with book := b₂ }))
  have r := z.good.grows st; have g' := z.good.step st
  change Step G.P m { m₀ with book := b₂, freed := fr } at st
  generalize hm : ({ m₀ with book := b₂, freed := fr } : Memory E) = m' at st r g'
  have bk : m'.book = b₂ := hm ▸ rfl
  by_cases bad : m'.book.bad
  · exact .lost (leaves_map (P := fun r => r.2.1 = m') _ fun _ => rfl) fun _ q _ _ => .inl (.inr (.inl (q ▸ bad)))
  have nb : ¬ m.book.bad := fun q => bad (r.book.bad q)
  have lv : ∀ k B a, m'.live k B a = m.live k B a := hm ▸ live_put (m := m) rfl ⟨rfl, rfl⟩
  have nx : G.Next m m' := ⟨r, lv, hm ▸ rfl, by simp [bk, b₂, b₁]⟩
  have jH : j ∈ W.t.signers \ m.book.marked := mem_sdiff.2 ⟨(z.good.slots.signer bd).1, g.1.2⟩
  have cj : (m'.tries j W.toFixed a).closed = some (v', l') := by subst hm; simp [m₀, Memory.put_tries]
  have ne : xl ≠ xz := nofun
  have calm : m'.falling = none := hm ▸ g.1.1
  have hon {x} (q : x ∈ m'.book.seen) (d : x.batch = W.toFixed) : m'.book.honest Input.set x = W.t.signers \ m.book.marked := by
    rw [← Book.touch_of_mem (name := Input.name G.P) (set := Input.set) q, honest_eq g' calm, Input.set, d, nx.marked]
  have back {x} (k : x.masked = .response) (c : Closed m' x) : Closed { m with book := b₁ } x := closed_send (by rintro rfl; cases k) bk c
  have fresh {d} (k : d = .lock ∨ d = .response) (x) (a1 : x.batch = W.toFixed) (a2 : x.attempt = a) (a3 : x.masked = d) (_ : Closed m x)
      (u : j ∈ m.book.sent x) : False :=
    closed_some (a1 ▸ a2 ▸ a3 ▸ (sent_live z.good u (by rcases k with k | k <;> simp [a3, k])).1) k g.2.2
  let M : Memory E := Memory.put { m with freed := l } j W.toFixed a { m.tries j W.toFixed a with closed := some (v', l') }
  obtain ⟨t₁, law₁, k₁, kl⟩ : ∃ t₁, ((G.touched m.book xz).Last Input.set xz j → lawWith G.right (s.total G.P M xz (W.t.signers \ m.book.marked)) t =
        .pure (∑ k ∈ W.t.signers \ m.book.marked, G.worth m' xz k, t₁)) ∧
      let t' := if (G.touched m.book xz).Last Input.set xz j then t₁ else t
      G.After m' s.tossed t t' ∧ t'.1.locked = t.1.locked := by
    by_cases c : (G.touched m.book xz).Last Input.set xz j
    swap
    · refine ⟨t, (absurd · c), ?_⟩
      rw [if_neg c]
      refine ⟨⟨rfl, rfl, z.flags.grows r (fun _ _ => id) nx.count nx.marked fun x k q => closed_send ?_ rfl (back k q)⟩, rfl⟩
      rintro rfl; exact c ((last_closed (m' := { m with book := b₁ }) rfl).1 (back k q))
    have cl := (last_closed (m' := { m with book := b₁ }) rfl).2 c
    have gr := Book.grows_send (name := Input.name G.P) (set := Input.set) b₁ xl j
    have cl' : Closed m' xz := by
      rw [Closed, bk]; exact ⟨gr.seen cl.1, (sdiff_subset_sdiff Subset.rfl (gr.out _ cl.1)).trans (cl.2.trans (gr.sent _ cl.1))⟩
    obtain ⟨t₁, a1, a2, a3⟩ := closing_response (M := M) (a := a) (o := o) (v' := v') z nx g'.chain rfl ⟨j, jH⟩ (fun k q => by
      by_cases d : k = j
      · subst d; simp only [Memory.input, lv, e, cj]; rfl
      · exact r.input (before (x := xz) z.good g.1.1 nofun c (mem_erase.2 ⟨d, q⟩)).2.2)
      (Option.not_isSome_iff_eq_none.1 fun q => let ⟨_, q⟩ := Option.isSome_iff_exists.1 q
        not_given (d := .response) z nb nofun (live_settled z e) jH (fresh (.inr rfl)) ((z.flags.sealed _ _ q).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩))
      cl' (hon cl'.1 rfl) (fun x k q => (Classical.em _).imp id fun d => closed_send d rfl (back k q))
      (fun _ => at'_put (m := { m with freed := l }) rfl) rfl fun _ => hm ▸ rfl
    exact ⟨t₁, fun _ => a3, by rw [if_pos c]; exact ⟨a1, a2⟩⟩
  generalize ht : (if (G.touched m.book xz).Last Input.set xz j then t₁ else t) = t' at k₁ kl
  obtain ⟨o1, o2⟩ := touch_send (G := G) (b := m.book) (j := j) ne
  have lq : (G.touched m.book xl).Last Input.set xl j → Closed m' xl := fun c => (last_closed bk).2 (by
    rw [Book.Last, Book.honest, o1, Book.touch_sent, o2]; rw [Book.Last, Book.touch_sent] at c; exact c)
  obtain ⟨t₂, law₂, k₂⟩ : ∃ t₂, ((G.touched m.book xl).Last Input.set xl j → lawWith G.right (s.total G.P M xl (W.t.signers \ m.book.marked)) t' =
        .pure (∑ k ∈ W.t.signers \ m.book.marked, G.worth m' xl k, t₂)) ∧
      G.After m' s.tossed t (if (G.touched m.book xl).Last Input.set xl j then t₂ else t') := by
    by_cases c : (G.touched m.book xl).Last Input.set xl j
    swap; · exact ⟨t, (absurd · c), by rwa [if_neg c]⟩
    obtain ⟨t₂, a1, a2⟩ := closing_lock (M := M) (a := a) (o := o) (v' := v') z nx g' bad k₁ rfl ⟨j, jH⟩ (fun k q => by
      by_cases d : k = j
      · subst d; simp only [Memory.input, lv, e, cj]; rfl
      · exact r.input (before (x := xl) z.good g.1.1 nofun c (mem_erase.2 ⟨d, q⟩)).2.2)
      (fun q => not_given (d := .lock) z nb nofun (live_settled z e) jH (fresh (.inl rfl)) (z.flags.locked _ (kl ▸ q))) (lq c)
      (fun k _ x q => (hon (input_seen g' q).1 (input_seen g' q).2).le) fun q => by
        have h := hon (lq c).1 rfl
        rw [bk] at h
        subst hm; rw [← hf, freedAt, if_pos ⟨(erase_subset ..).trans (lq c).2, by rw [h]; rw [ev] at q; exact q⟩]
        exact List.mem_cons_self
    exact ⟨t₂, fun _ => a2, by rwa [if_pos c]⟩
  have wz : G.worth m' xz j = (0, 0, 0, y.responseV G.top G.coins G.P (G.κ.2 j) v' l') := by
    simp only [worth, Memory.worthV, xz, Live.onResponse, Input.batch, Input.attempt, y, r.live e, ev]; rfl
  have wl : G.worth m' xl j = (0, 0, y.lockV G.top G.coins G.P (G.κ.2 j) v' l', 0) := by
    simp only [worth, Memory.worthV, xl, Live.onLock, Input.batch, Input.attempt, y, r.live e, ev]; rfl
  refine J.map (mid := fun a b t' => a.1 = b.1 ∧ G.Inv m' a.2 b.2 t') (J.left (run_response G.left_top (fun z _ => G.left_read z) rfl ..)
    (J.bind (J.send (M := M) (v := G.worth m' xz) z.tied.edge (by rw [z.tied.book]; rfl) (by rw [z.tied.book]; rfl)
      (honest_eq z.good g.1.1).symm fun c => ⟨jH, fun k q => let u := before (x := xz) z.good g.1.1 nofun c q
        z.tied.worth z.good r _ k u.1 u.2.1, law₁ c⟩) ?_)) fun _ _ _ q => .inr ⟨by rw [q.1], by subst hm; exact ⟨_, note_right⟩, q.2⟩
  rintro ⟨p₁, _⟩ ⟨_, _⟩ _ ⟨u₁, rfl, rfl, rfl, rfl⟩
  erw [ht]
  refine J.left (run_lock G.left_top (fun z _ => G.left_read z) rfl ..) (J.bind (J.send (M := M) (v := G.worth m' xl) z.tied.edge
    (by rw [z.tied.book]; exact o1) (by rw [z.tied.book]; exact o2) (honest_eq z.good g.1.1).symm fun c => ⟨jH, fun k q => ?_, law₂ c⟩) ?_)
  · have u := before (x := xl) z.good g.1.1 nofun c q
    show update s.inner xz _ xl k = _ + update w.pads.2.2 xz _ xl k
    rw [update_of_ne ne, update_of_ne ne]; exact z.tied.worth z.good r _ k u.1 u.2.1
  rintro ⟨p₂, _⟩ ⟨_, _⟩ _ ⟨u₂, rfl, rfl, rfl, rfl⟩
  refine .ret ⟨by rw [wz, wl]; rfl, ?_⟩
  subst hm
  exact z.pads st rfl (fun _ _ _ => at'_put (m := m) (y := { m.tries j W.toFixed a with closed := some (v', l') }) rfl) rfl rfl rfl rfl
    (tries_put (m := m) ⟨rfl, rfl⟩) nx.marked z.tied.edge (by rw [z.tied.book])
    (inner_send z.good r (inner_send z.good r (z.tied.worth z.good r) fun _ _ => z.good.pads.seen) fun x k q => by
      rw [Book.send_seen]; rw [Book.send_sent] at q; split_ifs at q with d; exacts [.inl d, .inr (z.good.pads.seen q)]) k₂.1 k₂.2.1 k₂.2.2

/-! ## The pads of a corrupted party -/
/-- The pads of i with the signers H, where the one with the least signer is solved for the sum u, and the table after them. -/
def solve (i : Party) (H : Finset Party) (u : Pads) (v : Party → Pads) : Party → Pads :=
  update v (lead H) (Up.signed i (lead H) (u - ∑ k ∈ H.erase (lead H), Up.signed i k (v k)))
def wrote (n : Masked × Context) (i : Party) (H : Finset Party) (e : Party → Pads) (old : Edge → Option Pads) (z : Edge) : Option Pads :=
  if z.1 = n ∧ z.2.1 = i ∧ z.2.2 ∈ H ∧ i < z.2.2 then some (e z.2.2) else if z.1 = n ∧ z.2.2 = i ∧ z.2.1 ∈ H ∧ z.2.1 < i then some (e z.2.1) else old z
theorem same_response (z : G.Inv m w s t) {j k x x' y} (h : m.input G.P j B a .lock = some y) (h' : m.input G.P k B a .lock = some y)
    (e : m.input G.P j B a .response = some x) (e' : m.input G.P k B a .response = some x') : x = x' := by
  simp only [Memory.input, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h h' e e'
  obtain ⟨Y, a1, v, a2, rfl⟩ := h; obtain ⟨Y', b1, v', b2, q⟩ := h'
  obtain ⟨_, c1, _, c2, rfl⟩ := e; obtain ⟨_, d1, _, d2, rfl⟩ := e'
  cases a1.symm.trans c1; cases a2.symm.trans c2; cases b1.symm.trans d1; cases b2.symm.trans d2
  obtain ⟨q1, q2, q3, q4, -⟩ := Input.lock.inj q
  obtain ⟨_, h, -, -, e, -, f, -⟩ := z.live a1; obtain ⟨_, h', -, -, e', -, f', -⟩ := z.live b1
  cases e.symm.trans e'
  rw [Live.onResponse, Live.onResponse, q1, q2, q3, q4, ← f, ← f']
theorem goal_sync (j B a k) : G.Goal (.sync j B a k) := fun m w s t l z n => by
  simp only [Code.serve, show Memory.input G.P { m with freed := l } j B a = m.input G.P j B a from rfl]
  have no : G.J t (pure ((), m, w)) (pure ((), { m with freed := l }, s)) G.Post := .ret (.inr ⟨rfl, ⟨l, rfl⟩, z⟩)
  split; swap; · exact no
  rename_i i x fl e
  by_cases g : x ∈ m.book.seen ∧ i ∈ m.book.honest Input.set x ∧ ((m.book.honest Input.set x).erase i).Nonempty ∧
    (k = .lock → ∀ z ∈ m.input G.P j B a .response, i ∉ m.book.honest Input.set z)
  swap; · rw [if_neg g, if_neg g]; exact no
  rw [if_pos g, if_pos g]
  obtain ⟨rfl, rfl, rfl⟩ := z.good.chain.input e
  set H := (m.book.honest Input.set x).erase i
  set m₁ : Memory E := { m with book := m.book.drop Input.set x i }
  have mi := z.good.pads.falling i fl
  have only {y k} (q : y ∈ m.book.seen) (u : k ∈ m.book.honest Input.set y) (d : k ≠ i) : k ∉ m.book.marked := fun c =>
    d (Option.some.inj ((z.good.pads.synced y q k c u).symm.trans fl))
  have hH : H = x.batch.t.signers \ m.book.marked := Subset.antisymm
    (fun k u => mem_sdiff.2 ⟨(mem_sdiff.1 (mem_of_mem_erase u)).1, only g.1 (mem_of_mem_erase u) (ne_of_mem_erase u)⟩) fun k u =>
    mem_erase.2 ⟨fun d => (mem_sdiff.1 u).2 (d ▸ mi), sdiff_subset_sdiff Subset.rfl ((z.good.pads.out x).trans inter_subset_left) u⟩
  let c := i ∉ m.book.sent x ∧ m.book.Last Input.set x i
  obtain ⟨fr, sub, eL, hf⟩ : ∃ fr, m.freed ⊆ fr ∧ (match x with
      | .lock W _ v' .. => if c then G.codeL.note m₁ x.batch x.attempt H W.μ ((v' x.attempt).getD 0) else m₁
      | _ => m₁) = { m₁ with freed := fr } ∧ ∀ W o v' a ct hs, x = .lock W o v' a ct hs → c →
      (∀ k ∈ H, ∃ y ∈ m.live k W.toFixed a, frees G.P G.κ y ((v' a).getD 0)) → W.μ ∈ fr := by
    cases x with
    | lock W o v' a ct hs =>
      refine ⟨_, freed_sub (m := m₁), note_left, fun _ _ _ _ _ _ d q q' => ?_⟩
      cases d; rw [freedAt]; erw [if_pos (And.intro q q')]; exact List.mem_cons_self
    | _ => exact ⟨_, List.Subset.refl _, rfl, nofun⟩
  have st := Step.sync (P := G.P) fr fl g.1 g.2.1 g.2.2.1 sub
  have r := z.good.grows st; have g' := z.good.step st
  set m' : Memory E := { m with book := m.book.drop Input.set x i, freed := fr }
  have nb : ¬ m.book.bad := fun q => n (.inr (.inl q))
  have nb' : ¬ m'.book.bad := by simpa [m', Book.drop, nb] using ⟨g.1, mi, g.2.1, g.2.2.1.ne_empty⟩
  have nx : G.Next m m' := ⟨r, fun _ _ _ => rfl, rfl, rfl⟩
  have hon : m'.book.honest Input.set x = H := by
    rw [Book.honest, Book.drop_out, if_pos rfl, sdiff_insert]; rfl
  have off {y} (d : y ≠ x) : m'.book.honest Input.set y = m.book.honest Input.set y := by rw [Book.honest, Book.drop_out, if_neg d]; rfl
  have new (y) (q : Closed m' y) : y = x ∨ Closed m y := (Classical.em _).imp id fun d => ⟨q.1, off d ▸ q.2⟩
  have still (q : ¬ c) : G.After m' s.tossed t t := ⟨rfl, rfl, z.flags.grows r (fun _ _ => id) rfl rfl fun y _ u => (new y u).elim (fun d => by
    subst d
    have u' : H ⊆ m.book.sent y := hon ▸ u.2
    exact ⟨g.1, (insert_erase g.2.1).ge.trans (insert_subset (by_contra fun d => q ⟨d, u'⟩) u')⟩) id⟩
  have fin (u : Pads) (t') (k : G.After m' s.tossed t t') : G.J t'
      ((fun v => ((), (⟨m.book.drop Input.set x i, wrote (x.name G.P) i H (solve i H u v) w.pads.2.1,
        update w.pads.2.2 x fun k => w.pads.2.2 x k + Up.signed i k (solve i H u v k)⟩ : Pad.State (pads G.P)))) <$> sample (unif (Party → Pads)))
      ((fun v => { s with
        edge := wrote (x.name G.P) i H (solve i H u v) w.pads.2.1
        inner := update s.inner x fun k => s.inner x k + Up.signed i k (solve i H u v k) }) <$> sample (unif (Party → Pads)))
      fun a b t' => G.Inv m' { w with pads := (a.2.book, a.2.edge, a.2.inner) } b t' := by
    refine J.draw _ fun v => .ret ?_
    refine z.pads st rfl (fun _ _ _ => rfl) rfl rfl rfl rfl (fun _ _ _ => ⟨rfl, rfl⟩) rfl rfl rfl (fun y k u v => ?_) k.1 k.2.1 k.2.2
    have := z.tied.worth z.good r y k u (sdiff_subset_sdiff Subset.rfl (r.book.out y (z.good.pads.seen u)) v)
    by_cases d : y = x
    · subst d; simp only [update_self, this, add_assoc]
    · simpa only [update_of_ne d] using this
  refine J.map (mid := fun a b t' => G.Inv m' a b t') (J.mapLeft (J.mapLeft ?_)) fun a b t' q => .inr ⟨rfl, ?_, (congrArg (G.Inv · a b t') eL).mpr q⟩
  swap
  · suffices ∃ f, _ = { m' with freed := f } from this.imp fun f h => h.trans (congrArg (fun M : Memory E => { M with freed := f }) eL).symm
    cases x; any_goals exact ⟨l, rfl⟩
    exact ⟨_, note_right⟩
  simp only [Pad.idealHost, codeR, imitating, Store.sync, z.tied.book, z.tied.edge]
  by_cases i1 : i ∈ m.book.sent x
  · rw [if_pos i1, if_pos i1]
    refine .left (G.L.ret _) (.right (b := w.pads.2.2 x i) (w' := t) ?_ (fin _ _ (still fun q => q.1 i1)))
    refine (G.R t).same ((G.R t).map _ (run_worth (fun z _ => G.right_top t z) (fun y q => G.right_look (q ▸ z.flags.fallen ▸ mi))
      { m with freed := l } x (fun _ _ _ q => (at'_data q).1) fun _ _ _ q => (Chain.live (m := m) z.good.chain q).1)) ?_
    rw [z.tied.inner x i i1 g.2.1, z.tied.share i mi]; exact add_sub_cancel_left ..
  rw [if_neg i1, if_neg i1]
  by_cases i2 : m.book.Last Input.set x i
  swap
  · rw [if_neg i2, if_neg i2]; exact J.draw _ fun u => fin u _ (still fun q => i2 q.2)
  rw [if_pos i2, if_pos i2]
  have nw : x.masked ≠ .w := fun d => by
    cases x <;> first | cases d | skip
    exact i1 (z.good.pads.whole _ _ g.1 g.2.1)
  have sent (k) (q : k ∈ H) := (sent_live z.good (i2 q) nw).1
  have cl : Closed m' x := ⟨g.1, hon ▸ i2⟩
  obtain ⟨j', jH⟩ := g.2.2.1
  obtain ⟨-, y', ey⟩ := sent_live z.good (i2 jH) nw
  have ng := not_given z nb nw (live_settled z ey) (hH ▸ jH) fun x' a1 a2 a3 cl' u => by
    have := (sent_live z.good u (a3 ▸ nw)).1
    rw [a1, a2, a3, sent _ jH] at this
    cases this; exact i1 (cl'.2 g.2.1)
  obtain ⟨t₁, k₁, law⟩ : ∃ t₁, G.After m' s.tossed t t₁ ∧ lawWith G.right (s.total G.P { m with freed := l } x H) t =
      .pure (∑ k ∈ H, G.worth m' x k, t₁) := by
    cases x with
    | w => exact absurd rfl nw
    | value W o a ct =>
      exact closing_value z nx hH ⟨_, jH⟩ sent (fun q => ng (z.flags.told _ q)) cl fun y d q => (new y q).resolve_left (by rintro rfl; cases d)
    | response W o v' a ct =>
      obtain ⟨t₁, a1, -, a2⟩ := closing_response (M := { m with freed := l }) z nx g'.chain hH ⟨_, jH⟩ sent
        (Option.not_isSome_iff_eq_none.1 fun q => let ⟨_, q⟩ := Option.isSome_iff_exists.1 q
          ng ((z.flags.sealed _ _ q).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)) cl hon (fun y _ => new y) (fun _ => rfl) rfl fun _ => rfl
      exact ⟨t₁, a1, a2⟩
    | lock W o v' a ct hs =>
      refine closing_lock z nx g' nb' ⟨rfl, rfl, z.flags.grows r (fun _ _ => id) rfl rfl fun y d q =>
        (new y q).resolve_left (by rintro rfl; cases d)⟩ hH ⟨_, jH⟩ sent (fun q => ng (z.flags.locked _ q)) cl (fun k q y d k' u => ?_)
        (hf _ _ _ _ _ _ rfl ⟨i1, i2⟩)
      have d : m.input G.P k W.toFixed a .response = some y := d
      obtain ⟨y₀, d₀⟩ : ∃ y₀, m.input G.P j W.toFixed a .response = some y₀ := by
        simp only [Memory.input, Input.batch, Input.attempt, Input.masked, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
        obtain ⟨Y, a1, v, a2, -⟩ := e; exact ⟨_, Y, a1, v, a2, rfl⟩
      cases same_response z e (sent k q) d₀ d
      rw [off (by rintro rfl; cases (z.good.chain.input d).2.2)] at u
      exact hH ▸ mem_sdiff.2 ⟨by have := (mem_sdiff.1 u).1; rwa [Input.set, (input_seen z.good d).2] at this, only (input_seen z.good d).1 u fun q => g.2.2.2 rfl _ d₀ (q ▸ u)⟩
  refine .left (G.L.ret _) (.right (b := -∑ k ∈ H, w.pads.2.2 x k) (w' := t₁) ?_ (fin _ _ k₁))
  rw [lawWith_map, law, PMF.pure_map, sum_congr rfl fun k q => z.tied.worth z.good r x k (i2 q) (mem_of_mem_erase q), sum_add_distrib]
  exact congrArg (fun v => PMF.pure (v, t₁)) (sub_add_cancel_left ..)
end Graupel.Falls.Wide.Scene
