import Refine.SeedEngine.Proof.Honest.LinkRunBase
/-! # What holds of the link in a run -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.LinkRun
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Batch.Proof.Whole
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {T : Table} {aes : Cipher} {k : ℕ → keys.Keys} {done : ℕ} {g : Bytes} {x z x' y : ℕ → Party} {m reply : ℕ → Bytes}
  {c c' : Coordinator} {d : Dealer}
variable {a : ℕ} {id g3 : Bytes} {j n : ℕ}

/-- The points of holder j with the values of the table, and the second coin. -/
def seat (T : Table) (j : ℕ) : Mem := ⟨T.points j, T.values, T.publics, T.handed, []⟩
def coinOf (P : Plan) (T : Table) (id : Bytes) : ℕ → Expo := chi (coinTape P id T.mem 1)
/-- What holder j has done in the link, where n is twice the last round, plus one after prepare. -/
structure Did (P : Plan) (T : Table) (a : ℕ) (id g3 : Bytes) (j n : ℕ) (x : Party) (y : Linked) : Prop where
  link : x.link = some y
  quot : 2 * (a + 1) < n → ∀ d ∈ dealers P, d.owner.val = j → ∀ u ∈ d.sums.val, T.values u.quotients.val = bitsOfK P y T.mem d u
  hand : n = 2 * (a + 1) + 1 → ∀ d ∈ dealers P, d.owner.val = j → ∀ u ∈ d.sums.val, x.mem.handed u.gaps.val = noteOf P y T.mem d u
  note : 2 * (a + 2) ≤ n → ∀ d ∈ dealers P, d.owner.val = j → ∀ u ∈ d.sums.val, replyAt P T.mem u.gaps.val = noteOf P y T.mem d u
  list : 2 * (a + 3) < n → ∀ d ∈ dealers P, d.owner.val = j →
    T.values (listWire P d) = (enterList P y g3 (coinOf P T id) T.mem d).values (listWire P d)
  coin : 2 * (a + 3) < n → n ≤ 2 * (a + 4) → y.coin = some (g3, coinOf P T id)
  rows : 2 * (a + 4) < n → ∀ d ∈ dealers P, ∀ w ∈ [d.left.val, d.right.val, d.claims.val, d.last.val],
    T.points j w = (rowsOf P y g3 (coinOf P T id) (seat T j)).points w

theorem Did.prepare (ok : RunOk P) (hP : OnFields P) (L : LinkOk P) (dl : Dealing P) {l : Link} (hl : P.link = some l) {b b' : Party} {y : Linked}
    (h : Did P T l.after.val id g3 j (2 * done) b y) (s1 : b.plan = P) (s2 : b.me = j) (s3 : b.done = done) (s4 : b.rid = id)
    (hj : j ∈ members (preparers P)) (e : b.prepare = .ok (.ok (), b')) (cov : T.Covers j b'.mem) :
    ∃ y', Did P T l.after.val id (if done = l.after.val + 3 then b.g else g3) j (2 * done + 1) b' y' := by
  have pr : b.Prepares := by rw [Party.Prepares, s1, s2]; exact (Finset.mem_filter.1 hj).2
  obtain ⟨u, e, u1, u2, u3, u4, u5⟩ := prepare_link (s1 ▸ ok) (s1 ▸ hP) pr e
  have cu : T.Covers j u.mem := ⟨u2 ▸ cov.points, u3 ▸ cov.values, u4 ▸ cov.publics⟩
  have at' (i : ℕ) : AtLink P i done ↔ done = l.after.val + i := by simp [AtLink, hl]
  have f1 : b.form.link = some y := h.link
  have f2 : b.form.plan = P := s1
  have f3 : b.form.done = done := s3
  have f4 : b.form.me = j := s2
  have f5 : b.form.rid = id := s4
  have f6 : b.form.g = b.g := rfl
  rw [s1] at u5
  unfold Party.linkStep at e
  simp only [f1, f2, f3, f4, f5, f6, at'] at e
  generalize b.form = w at *
  split at e
  · rename_i c
    obtain ⟨nd, e⟩ := need_bind.1 e
    have e := halts_pure.1 e
    unfold linkSums at e
    split at e
    swap
    · cases e
    rename_i mm em
    split at em
    swap
    · cases em
    cases em
    obtain rfl := (Prod.mk.inj e).2
    have at3 (d) (hd : d ∈ dealers P) := enterK_at (L.dealers d hd) (dl.wires d hd).2.2.1 y w.mem
    have eq (d) (hd : d ∈ dealers P) (o : d.owner.val = j) (u) (hu : u ∈ d.sums.val) :
        bitsOfK P y w.mem d u = bitsOfK P y T.mem d u ∧ noteOf P y w.mem d u = noteOf P y T.mem d u := by
      have old (v) (hv : v ∈ nuWires d ++ numberWires P d) (ne : ∀ u ∈ d.sums.val, v ≠ u.quotients.val) : w.mem.values v = T.values v := by
        have := cu.values v
        rw [← o, dealsOnce_holds P dl.once d hd] at this
        dsimp only at this
        rw [(at3 d hd).1 v ne] at this
        exact this (nd d hd o v hv)
      exact sums_congr (old _ (List.mem_append_left _ (List.mem_map_of_mem hu)) fun u' hu' => (nu_apart (L.dealers d hd) hu hu').2)
        fun v hv => old v (List.mem_append_right _ hv) fun u' hu' e => (dl.wires d hd).2.2.1 u' hu' (e ▸ hv)
    refine ⟨y, u1, fun _ d hd o u hu => ?_, fun _ d hd o u hu => ?_, by omega, by omega, by omega, by omega⟩
    · have := cu.values u.quotients.val
      rw [← o, dealsOnce_holds P dl.once d hd] at this
      dsimp only at this
      rw [((at3 d hd).2 u hu).1] at this
      rw [← this nofun, (eq d hd o u hu).1]
    · rw [u5 _ _ ((L.dealers d hd).sums u hu).2.1.2.2.1, ← o, dealsOnce_holds P dl.once d hd]
      exact ((at3 d hd).2 u hu).2.trans (eq d hd o u hu).2
  split at e
  · rename_i c
    obtain ⟨nd, e⟩ := need_bind.1 e
    obtain ⟨⟨y', mm⟩, em, e⟩ := draws_bind.1 e
    obtain rfl := (Prod.mk.inj (halts_pure.1 e)).2
    unfold linkProve at em
    dsimp only at em
    split at em
    swap
    · cases em
    cases em
    clear e
    dsimp only at cu u1
    have pub : ∀ f : Mem → Dealer → Mem, (∀ a d, (f a d).publics = a.publics) → (asDealer P j f w.mem).publics = w.mem.publics := fun f hf => by
      unfold asDealer
      exact List.foldlRecOn (motive := fun a : Mem => a.publics = w.mem.publics) _ _ rfl fun a ha d _ => (hf a d).trans ha
    have ec : chi (coinTape P id w.mem 1) = coinOf P T id := by
      have e0 : replyAt P (asDealer P j (enterList P y b.g (chi (coinTape P id w.mem 1))) w.mem) (coinPlace P 1) =
          replyAt P w.mem (coinPlace P 1) := by unfold replyAt; rw [pub (enterList P y b.g _) fun _ _ => rfl]
      have := replyAt_eq (P := P) (p := coinPlace P 1) cu (e0 ▸ nd.2.1)
      rw [coinOf, coinTape, coinTape, ← e0, this]
    rw [if_pos c]
    refine ⟨_, u1, fun _ => h.quot (by omega), by omega, fun _ => h.note (by omega), fun _ d hd o => ?_, fun _ _ => by rw [ec], by omega⟩
    obtain ⟨w1, ⟨r, i, w2⟩, w3, w4, -⟩ := list_facts hP (L.dealers d hd)
    have old (v) (hv : v ∈ listMask P d :: leafWires P d) : w.mem.values v = T.values v := by
      have ne : v ≠ listWire P d := by
        rintro rfl
        rcases List.mem_cons.1 hv with c | c
        · rw [← c, w4] at w2; cases w2
        · obtain ⟨_, t⟩ := Link.leaf_is L (L.dealers d hd) c
          have := t.2.1.symm.trans w3.2.1; cases this
      have := cu.values v
      rw [← o, dealsOnce_holds P dl.once d hd] at this
      simp only [enterList, Function.update_of_ne ne] at this
      exact this (nd.2.2 d hd o v hv)
    have := cu.values (listWire P d)
    rw [← o, dealsOnce_holds P dl.once d hd] at this
    simp only [enterList, Function.update_self] at this ⊢
    rw [← this nofun, ec, leaves_congr (b := T.mem) fun v hv => old v (List.mem_cons_of_mem _ hv), old _ List.mem_cons_self]
    rfl
  rename_i c3
  rw [if_neg c3]
  split at e
  · rename_i c
    obtain ⟨nd, e⟩ := need_bind.1 e
    obtain rfl := (Prod.mk.inj (halts_pure.1 e)).2
    have hc := h.coin (by omega) (by omega)
    refine ⟨_, u1, fun _ => h.quot (by omega), by omega, fun _ => h.note (by omega), fun _ => h.list (by omega), by omega, fun _ d hd v hv => ?_⟩
    simp only [linkRows, hc, Option.elim] at cu
    have far (d) (hd : d ∈ dealers P) (v) (hv : v ∈ listWire P d :: leafWires P d) : w.mem.points v = T.points j v := by
      have := cu.points v
      rw [rows_other fun d' hd' c => ?_] at this
      · exact this ((nd.2.2 d hd).2.2 v hv)
      · obtain ⟨r1, r2, r3, r4⟩ := (L.dealers d' hd').rows
        have : (node P v).ring = .K ∧ (node P v).op = .Given := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at c
          rcases c with rfl | rfl | rfl | rfl
          exacts [⟨r1.1.2.1, r1.2⟩, ⟨r2.1.2.1, r2.2⟩, ⟨r3.1.2.1, r3.2⟩, ⟨r4.1.2.1, r4.2⟩]
        rcases List.mem_cons.1 hv with rfl | c
        · rw [(list_facts hP (L.dealers d hd)).2.2.2.1] at this; cases this.2
        · obtain ⟨_, t⟩ := Link.leaf_is L (L.dealers d hd) c
          rw [t.2.1] at this; cases this.1
    have r1 := fun u hu => replyAt_eq (p := u.gaps.val) cu ((nd.2.2 d hd).2.1 u hu)
    have r2 := replyAt_eq (p := d.list.val) cu (nd.2.2 d hd).1
    have := rows_congr (y := y) (g := g3) (χ := coinOf P T id) (a := w.mem) (b := seat T j) dl.apart hd (far d hd) r1 r2 v hv
    refine Eq.trans ?_ this
    refine (cu.points v ?_).symm
    obtain ⟨a1, a2, a3, a4⟩ := Joined.rows_at (y := y) (g := g3) (χ := coinOf P T id) dl.apart hd w.mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · rw [a1]; nofun
    · rw [a2]; nofun
    · rw [a3]; nofun
    · rw [a4]; nofun
  · obtain rfl := (Prod.mk.inj (halts_pure.1 e)).2
    exact ⟨y, u1.trans f1, fun _ => h.quot (by omega), by omega, fun _ => h.note (by omega), fun _ => h.list (by omega),
      by omega, fun _ => h.rows (by omega)⟩

theorem Did.gift {l : Link} (hl : P.link = some l) {b b' : Party} {y : Linked} (h : Did P T l.after.val id g3 j (2 * done) b y)
    (s1 : b.plan = P) (s3 : b.done = done) (e : Gift b b') : ∃ y', Did P T l.after.val id g3 j (2 * done) b' y' := by
  cases e with
  | factors i v c =>
    have : done = l.after.val + 1 := by have := c.2.1; simpa [AtLink, hl, s1, s3] using this
    exact ⟨_, by rw [Party.giveFactors, h.link]; rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | _ => exact ⟨y, h.link, h.quot, by omega, h.note, h.list, h.coin, h.rows⟩

theorem Did.take (hP : OnFields P) (F : FlowOk P) (pl : Placed P) (L : LinkOk P) {l : Link} (hl : P.link = some l) {w : Linked}
    (h : Did P T l.after.val id g3 j (2 * done + 1) (z j) w) (hj : j ∈ allTargets P)
    (thr : Through P T aes k done g z x' m reply fun j => (y j).mem) (e : (x' j).take aes (k j) (reply j) = .ok (.ok (), y j)) :
    ∃ w', Did P T l.after.val id g3 j (2 * (done + 1)) (y j) w' := by
  obtain ⟨b, a1, a2⟩ := thr.sending.round hj thr.round
  obtain ⟨s1, s2, -⟩ := thr.sending.state j hj
  obtain ⟨-, -, -, parts, -, -, a3⟩ := Party.round_ok (s1 ▸ hP) (by have := thr.round; rw [s1]; omega) a1
  have t : (x' j).stage = .Sent ∧ (x' j).plan = P ∧ (x' j).done = done ∧ (x' j).link = some w := by
    rw [a2, a3]; exact ⟨rfl, s1, by simpa using s2, h.link⟩
  obtain ⟨-, link, cs, i, e1, -, e2⟩ := took_facts (t.2.1 ▸ hP.unguarded) t.1 e
  have e3 : (y j).link = link := by rw [e2]
  unfold Party.weigh at e1
  simp only [opened, t.2.1, t.2.2.1, t.2.2.2] at e1
  split at e1
  · rename_i c
    have : done = l.after.val := by simpa [AtLink, hl] using c
    obtain ⟨v, -, e4⟩ := halts_map.1 (need_bind.1 e1).2
    exact ⟨v, e3.trans e4.symm, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · refine ⟨w, e3.trans (halts_pure.1 e1).symm, fun _ => h.quot ?_, by omega, fun _ d hd o u hu => ?_, fun _ => h.list (by omega),
      fun _ _ => h.coin (by omega) (by omega), fun _ => h.rows (by omega)⟩
    · omega
    · by_cases c : done = l.after.val + 1
      · have D := L.dealers d hd
        obtain ⟨lt, kind, ring, -⟩ := (D.sums u hu).2.1
        have hp : u.gaps.val ∈ places P (done + 1) := (hP.mem_places (by omega) thr.round).2
          ⟨lt, by rw [((F.link l hl).2.2.2.2 d hd).2.2.2.2.1 u hu, c]⟩
        rw [after_public hP pl thr hp (Relay.unpacked_of_kind hP.toPlain lt (by rw [kind]; nofun) (by rw [kind]; nofun))
          (by rw [kind]; nofun) (by rw [IsLoose, kind]; nofun) (by rw [ring, tieRing]; split <;> nofun) (note_facts hP D hu).2.2.2.1,
          note_sum thr.sending thr.round D hu hp, o, h.hand (by omega) d hd o u hu]
      · exact h.note (by omega) d hd o u hu

end Refine.SeedEngine.Batch.Proof.LinkRun
