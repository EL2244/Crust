import Graupel.Moves.Proof.JoinSend
/-! # Across resharing, the join: the last message -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Scene
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {E : Evaluator} {L : Line} {G : Scene E L} {m m' M : Memory E L} {w : Left E L} {s : Store E L} {t : Low L}
  {B : Fixed E L} {a : Attempt} {H : Finset Party} {x z : Input E L} {j : Party}

theorem touch_send {b : Book (Input E L)} (n : x ≠ z) : (G.touched (b.send (Input.name G.P) Input.set z j) x).out x = (G.touched b x).out x ∧
    (b.send (Input.name G.P) Input.set z j).sent x = b.sent x := by
  refine ⟨?_, (Book.send_sent ..).trans (if_neg n)⟩
  simp only [Book.touch_out, Book.send_marked, Book.send_out, Book.send_seen, n, false_or, false_and, if_false]
/-- The list of released messages after a step that may give a lock. -/
def freedAt (G : Scene E L) (m : Memory E L) (c : Prop) (B : Fixed E L) (a : Attempt) (H : Finset Party) (μ : Bytes) (l' : Fin P4) :
    List Bytes := if c ∧ ∀ k ∈ H, ∃ y ∈ m.live k B a, frees G.P G.κ y l' then μ :: m.freed else m.freed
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
theorem input_seen (g : Good G.P m) {k} (h : m.input G.P k B a .response = some x) : x ∈ (m.book B.t.c).seen ∧ x.batch = B := by
  refine ⟨?_, (g.chain.input h).1⟩
  simp only [Memory.input, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨y, e, v, d, rfl⟩ := h
  exact g.pads.seen (g.pads.closed d e).2
theorem closed_some {k d} (h : m.input G.P k B a d = some x) (n : d = .lock ∨ d = .response) : (m.tries k B a).closed ≠ none := fun e => by
  rcases n with rfl | rfl <;> simp [Memory.input, e] at h

theorem goal_close (j B a v') : G.Goal (.close j B a v') := fun m w s t l z n => by
  simp only [Code.serve, show Memory.live { m with freed := l } j B a = m.live j B a from rfl]
  split; swap; · exact z.no _
  rename_i y l' e ev
  refine J.ite Iff.rfl (fun g => ?_) fun _ => z.no _
  rw [note_left]
  obtain ⟨d1, d2, d3, d4, bd, -⟩ := z.good.chain.live e
  obtain ⟨⟨_, str, _, _, b⟩, W, o, p⟩ := y
  dsimp only at d1 d2 d3 d4 bd; subst d1 d2 d3 d4
  rename_i j a
  set y : Live E L := ⟨⟨j, str, W.toFixed, a, b⟩, W, o, p⟩
  set xz := y.onResponse G.P v'; set xl := y.onLock G.P v' l'
  set b₀ := m.book W.t.c with h₀
  set b₁ := b₀.send (Input.name G.P) Input.set xz j; set b₂ := b₁.send (Input.name G.P) Input.set xl j
  set m₀ := m.put j W.toFixed a { m.tries j W.toFixed a with closed := some (v', l') }
  generalize hf : G.freedAt _ _ _ _ _ _ _ = fr
  have st := Step.close (P := G.P) fr e ev g.1 g.2.1 g.2.2 (hf ▸ freed_sub (m := { m₀ with book := update m.book W.t.c b₂ }))
  have r := z.good.grows st; have g' := z.good.step st
  change Step G.P m { m₀ with book := update m.book W.t.c b₂, freed := fr } at st
  change Grows m { m₀ with book := update m.book W.t.c b₂, freed := fr } at r
  change Good G.P { m₀ with book := update m.book W.t.c b₂, freed := fr } at g'
  generalize hm : ({ m₀ with book := update m.book W.t.c b₂, freed := fr } : Memory E L) = m' at st r g'
  have bk : m'.book = update m.book W.t.c b₂ := hm ▸ rfl
  have bk' : m'.book W.t.c = b₂ := (congrFun bk _).trans (update_self ..)
  let m₁ : Memory E L := { m with book := update m.book W.t.c b₁ }
  have bk₁ : m₁.book W.t.c = b₁ := update_self ..
  have two : m'.book = update m₁.book W.t.c ((m₁.book W.t.c).send (Input.name G.P) Input.set xl j) := by
    rw [bk, bk₁]; exact (update_idem ..).symm
  have nb : ¬ m.bad := fun q => n (.inl q)
  have lv : ∀ k B a, m'.live k B a = m.live k B a := hm ▸ live_put (m := m) rfl ⟨rfl, rfl⟩
  have nx : G.Next m m' := ⟨r, lv, hm ▸ rfl, books_eq (·.marked) bk ((Book.send_marked ..).trans (Book.send_marked ..)), hm ▸ rfl⟩
  have jH : j ∈ W.t.signers \ b₀.marked := mem_sdiff.2 ⟨(z.good.slots.signer bd).1, g.1.2⟩
  have cj : (m'.tries j W.toFixed a).closed = some (v', l') := by subst hm; simp [m₀, Memory.put_tries]
  have ne : xl ≠ xz := nofun
  have calm : m'.falling = none := hm ▸ g.1.1
  have hon {x} (q : x ∈ (m'.book W.t.c).seen) (d : x.batch = W.toFixed) : (m'.book W.t.c).honest Input.set x = W.t.signers \ b₀.marked := by
    rw [← Book.touch_of_mem (name := Input.name G.P) (set := Input.set) q, honest_eq g' calm, Input.set, d, nx.marked]
  have back {c x} (k : x.masked = .response) (q : Closed m' c x) : Closed m₁ c x := closed_send (by rintro rfl; cases k) two q
  have old {c x} (k : x.masked = .response) (q : Closed m' c x) (d : x ≠ xz) : Closed m c x := closed_send (m' := m₁) d rfl (back k q)
  have fresh {d} (k : d = .lock ∨ d = .response) (x) (a1 : x.batch = W.toFixed) (a2 : x.attempt = a) (a3 : x.masked = d)
      (_ : Closed m W.t.c x) (u : j ∈ b₀.sent x) : False :=
    closed_some (a1 ▸ a2 ▸ a3 ▸ (sent_live z.good u (by rcases k with k | k <;> simp [a3, k])).1) k g.2.2
  let M : Memory E L := Memory.put { m with freed := l } j W.toFixed a { m.tries j W.toFixed a with closed := some (v', l') }
  obtain ⟨t₁, law₁, k₁, kl⟩ : ∃ t₁, ((G.touched b₀ xz).Last Input.set xz j → lawWith G.right (s.total G.P M xz (W.t.signers \ b₀.marked)) t =
        .pure (∑ k ∈ W.t.signers \ b₀.marked, G.worth m' xz k, t₁)) ∧
      let t' := if (G.touched b₀ xz).Last Input.set xz j then t₁ else t
      G.Later m' s.tossed t t' ∧ t'.1.locked = t.1.locked := by
    by_cases c : (G.touched b₀ xz).Last Input.set xz j
    swap
    · refine ⟨t, (absurd · c), ?_⟩
      rw [if_neg c]
      refine ⟨nx.later z fun d x k q => old k q ?_, rfl⟩
      rintro rfl
      cases g'.pads.home _ _ q.1
      exact c ((last_closed bk₁).1 (back k q))
    have cl := (last_closed bk₁).2 c
    have gr := Book.grows_send (name := Input.name G.P) (set := Input.set) b₁ xl j
    have cl' : Closed m' W.t.c xz := by
      rw [Closed, bk₁] at cl
      rw [Closed, bk']; exact ⟨gr.seen cl.1, (sdiff_subset_sdiff Subset.rfl (gr.out _ cl.1)).trans (cl.2.trans (gr.sent _ cl.1))⟩
    obtain ⟨t₁, a1, a2, a3⟩ := closing_response (M := M) (a := a) (o := o) (v' := v') z nx g'.chain rfl ⟨j, jH⟩ (fun k q => by
      by_cases d : k = j
      · subst d; simp only [Memory.input, lv, e, cj]; rfl
      · exact r.input (before (x := xz) z.good g.1.1 nofun c (mem_erase.2 ⟨d, q⟩)).2.2)
      (Option.not_isSome_iff_eq_none.1 fun q => let ⟨_, q⟩ := Option.isSome_iff_exists.1 q
        not_given (d := .response) z nb nofun (live_settled z e) jH (fresh (.inr rfl)) ((z.flags.sealed _ _ q).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩))
      cl' (hon cl'.1 rfl) (fun _ x k q => (Classical.em _).imp id (old k q))
      (fun _ => at'_put (m := { m with freed := l }) rfl) rfl fun _ => hm ▸ rfl
    exact ⟨t₁, fun _ => a3, by rw [if_pos c]; exact ⟨a1, a2⟩⟩
  generalize ht : (if (G.touched b₀ xz).Last Input.set xz j then t₁ else t) = t' at k₁ kl
  obtain ⟨o1, o2⟩ := touch_send (G := G) (b := b₀) (j := j) ne
  have lq : (G.touched b₀ xl).Last Input.set xl j → Closed m' W.t.c xl := fun c => (last_closed bk').2 (by
    rw [Book.Last, Book.honest, o1, Book.touch_sent, o2]; rw [Book.Last, Book.touch_sent] at c; exact c)
  obtain ⟨t₂, law₂, k₂⟩ : ∃ t₂, ((G.touched b₀ xl).Last Input.set xl j → lawWith G.right (s.total G.P M xl (W.t.signers \ b₀.marked)) t' =
        .pure (∑ k ∈ W.t.signers \ b₀.marked, G.worth m' xl k, t₂)) ∧
      G.Later m' s.tossed t (if (G.touched b₀ xl).Last Input.set xl j then t₂ else t') := by
    by_cases c : (G.touched b₀ xl).Last Input.set xl j
    swap; · exact ⟨t, (absurd · c), by rwa [if_neg c]⟩
    obtain ⟨t₂, a1, a2⟩ := closing_lock (M := M) (a := a) (o := o) (v' := v') z nx g' (hm ▸ nb) k₁ rfl ⟨j, jH⟩ (fun k q => by
      by_cases d : k = j
      · subst d; simp only [Memory.input, lv, e, cj]; rfl
      · exact r.input (before (x := xl) z.good g.1.1 nofun c (mem_erase.2 ⟨d, q⟩)).2.2)
      (fun q => not_given (d := .lock) z nb nofun (live_settled z e) jH (fresh (.inl rfl)) (z.flags.locked _ (kl ▸ q))) (lq c)
      (fun k _ x q => (hon (input_seen g' q).1 (input_seen g' q).2).le) fun q => by
        have h := hon (lq c).1 rfl
        have last := (lq c).2
        rw [bk'] at h last
        subst hm; rw [← hf, freedAt, if_pos ⟨(erase_subset ..).trans last, by rw [h]; rw [ev] at q; exact q⟩]
        exact List.mem_cons_self
    exact ⟨t₂, fun _ => a2, by rwa [if_pos c]⟩
  have wz : G.worth m' xz j = (0, 0, 0, y.responseV G.top G.coins G.P (G.κ.2 (W.t.c, j)) v' l') := by
    simp only [worth, Memory.worthV, xz, Live.onResponse, Input.batch, Input.attempt, y, r.live e, ev]; rfl
  have wl : G.worth m' xl j = (0, 0, y.lockV G.top G.coins G.P (G.κ.2 (W.t.c, j)) v' l', 0) := by
    simp only [worth, Memory.worthV, xl, Live.onLock, Input.batch, Input.attempt, y, r.live e, ev]; rfl
  have pb : w.pads.1 W.t.c = b₀ := congrFun z.tied.book _
  refine J.map (mid := fun a b t' => a.1 = b.1 ∧ G.Inv m' a.2 b.2 t') (J.left (run_response G.left_top (fun z _ => G.left_read z) rfl ..)
    (J.bind (J.send (M := M) (c := W.t.c) (v := G.worth m' xz) rfl z.tied.edge (by rw [pb]; rfl) (by rw [pb]; rfl)
      (honest_eq z.good g.1.1).symm fun c => ⟨jH, fun k q => let u := before (x := xz) z.good g.1.1 nofun c q
        z.tied.worth z.good r _ _ k u.1 u.2.1, law₁ c⟩) ?_)) fun _ _ _ q => .inr ⟨by rw [q.1], by subst hm; exact ⟨_, note_right⟩, q.2⟩
  rintro ⟨p₁, _⟩ ⟨_, _⟩ _ ⟨u₁, rfl, rfl, rfl, rfl⟩
  erw [ht]
  refine J.left (run_lock G.left_top (fun z _ => G.left_read z) rfl ..) (J.bind (J.send (M := M) (c := W.t.c) (v := G.worth m' xl) rfl z.tied.edge
    (by dsimp only; rw [update_self, pb]; exact o1) (by dsimp only; rw [update_self, pb]; exact o2) (honest_eq z.good g.1.1).symm
    fun c => ⟨jH, fun k q => ?_, law₂ c⟩) ?_)
  · have u := before (x := xl) z.good g.1.1 nofun c q
    show update s.inner xz _ xl k = _ + update w.pads.2.2 W.t.c _ W.t.c xl k
    rw [update_self, update_of_ne ne, update_of_ne ne]; exact z.tied.worth z.good r _ _ k u.1 u.2.1
  rintro ⟨p₂, _⟩ ⟨_, _⟩ _ ⟨u₂, rfl, rfl, rfl, rfl⟩
  refine .ret ⟨by rw [wz, wl]; rfl, ?_⟩
  have home : Homed w.pads.1 := z.tied.book ▸ homed z.good
  exact z.pads st (hm ▸ rfl) (hm ▸ fun _ _ _ => at'_put (m := m) (y := { m.tries j W.toFixed a with closed := some (v', l') }) rfl) (hm ▸ rfl)
    (hm ▸ rfl) (hm ▸ rfl) (hm ▸ rfl) (hm ▸ tries_put (m := m) ⟨rfl, rfl⟩) nx.marked z.tied.edge (by rw [two, z.tied.book])
    (inner_send rfl (inner_send rfl (z.tied.book ▸ z.tied.worth z.good r) home) (home.send rfl)) k₂.1 k₂.2.1 k₂.2.2
end Graupel.Reshare.Moves.Wide.Scene
