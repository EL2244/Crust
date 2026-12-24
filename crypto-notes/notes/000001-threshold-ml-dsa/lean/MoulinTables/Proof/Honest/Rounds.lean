import MoulinTables.Proof.Honest.Serve

/-! # One list: asking in order, Reclaim and the signature -/
noncomputable section
namespace MoulinTables.Honest
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment Valid)
variable {p : Profile} {α : Type} {H : Bytes → Out} {key : Key} {G : Guide p} {V : Vault p} {l : Listing p}
  {C C' : Finset p.Party} {Q : ℕ} {g : Draws p} {B₀ : Book p} {s : Book p × Vault p}

theorem asks_late (n : Name) (m i : ℕ) : Only Late (asks (p := p) n m i) := by
  induction m generalizing i with
  | zero => trivial
  | succ m ih => exact only_bind (only_call trivial) fun _ => by split; exacts [trivial, ih _]
theorem rounds_late (S : List p.Party) (n : Name) (κ : Toss) (plan D i) : Only Late (rounds S n κ plan D i) := by
  induction plan generalizing D i with
  | nil => trivial
  | cons more plan ih =>
    exact only_bind (only_mapM (fun j => show Only Late (ask (.step j n κ D more)) from only_call trivial) _) fun _ =>
      only_bind (asks_late ..) fun _ => by split; exacts [trivial, ih _ _]
theorem Bad.stays {m : Adversary p α} (hm : Only Late m) (h : Bad H key G V l s.2) : All H key C C' Q G g m s fun _ t => Bad H key G V l t.2 :=
  let ⟨i, a, b, c⟩ := h; (All.late hm s).mono fun _ _ k => ⟨i, a, k.drawn _ b, c⟩

variable (H key G V l) in
/-- The value that a pass releases. -/
def zAt (i : ℕ) : Vec 5 Fq := l.positions[i]?.elim 0 fun x => (V.nonces x.attempt).mask + modq (scale (cAt H key G V l i) key.2.1)
theorem asks_run (hk : B₀.key = some key.pub) {sent done asked n : ℕ} (h : Phase H key G V l C B₀ sent done asked none s) (hn : asked + n = sent)
    (no : ∀ i < asked, ¬ PassAt H key G V l i) : All H key C C' Q G g (asks l.coin n asked) s fun o t =>
      (o = none ∧ Phase H key G V l C B₀ sent done sent none t ∧ ∀ i < sent, ¬ PassAt H key G V l i) ∨
      ∃ i < sent, o = some (i, zAt H key G V l i) ∧ PassAt H key G V l i ∧ (∀ i' < i, ¬ PassAt H key G V l i') ∧
        Phase H key G V l C B₀ sent done (i + 1) (some i) t := by
  induction n generalizing asked s with
  | zero => obtain rfl : asked = sent := hn; exact .pure (.inl ⟨rfl, h, no⟩)
  | succ n ih =>
    obtain ⟨tr, htr, re⟩ := h.noted
    have a := h.le
    have e := List.getElem?_eq_getElem (show asked < l.positions.length by omega)
    have one : All H key C C' Q G g (ask (.ask l.coin)) s fun z t => if PassAt H key G V l asked then
        z = some (some (zAt H key G V l asked)) ∧ Phase H key G V l C B₀ sent done (asked + 1) (some asked) t
        else z = some none ∧ Phase H key G V l C B₀ sent done (asked + 1) none t := .ask (h.frame.key.trans hk) fun r hr => by
      simp only [Book.act, re, Option.elim_some, e, List.getElem?_map, List.getElem?_range (show asked < done by omega), Option.map_some] at hr
      rw [if_pos ⟨by omega, trivial⟩] at hr
      obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      rw [law_vault] at hy
      have hy := (PMF.mem_support_pure_iff _ _).1 hy
      have pa : PassAt H key G V l asked ↔ (s.2.kits l.positions[asked].kit).Passes .three (index p.seeds (dAt H key G V l asked)) := by
        simp only [PassAt, e, Option.mem_def, Option.some.injEq, exists_eq_left', Vault.Passes, dAt, Option.elim_some, h.keeps.kits]
      obtain ⟨steps, z, loc⟩ := h.loc
      have next (q) (hq : y.1.map (fun _ => asked) = q) : Phase H key G V l C B₀ sent done (asked + 1) q (s.1.note l.coin
          ⟨l, V.coins l.coin, (List.range done).map fun i => (cAt H key G V l i, dAt H key G V l i), tr, sent, asked + 1, y.1.map fun _ => asked⟩, y.2) := by
        rw [hy]
        exact ⟨{ h.keeps with }, h.frame.note _ _, ⟨steps, z, fun j hj => (loc j hj).note _ _⟩, ⟨tr, htr, by simp [Book.note, ← hq, hy]⟩, h.le, h.picked⟩
      split_ifs with c
      · have : y.1 = some (zAt H key G V l asked) := by rw [hy]; simp only [if_pos (pa.1 c), zAt, e, Option.elim_some, h.keeps.nonces]
        exact ⟨congrArg some this, next _ (by rw [this]; rfl)⟩
      · have : y.1 = none := by rw [hy]; exact if_neg (mt pa.2 c)
        exact ⟨congrArg some this, next _ (by rw [this]; rfl)⟩
    refine one.bind fun z t i => ?_
    split_ifs at i with c
    · rw [i.1]; exact .pure (.inr ⟨asked, by omega, rfl, c, no, i.2⟩)
    · rw [i.1]; exact ih i.2 (by omega) fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (no j) (· ▸ c)

theorem empty_round (hk : B₀.key = some key.pub) {done : ℕ} (h : Phase H key G V l C B₀ done done done none s) :
    All H key C C' Q G g ((l.signers \ C).toList.mapM fun j => ask (.step j l.coin (V.coins l.coin) [] 0)) s fun o t =>
      t = s ∧ (o.getLastD none).join.getD [] = [] := by
  obtain ⟨steps, -, loc⟩ := h.loc
  refine (All.mapM (Inv := fun _ o t => t = s ∧ ∀ x ∈ o, x = none) _ [] [] (fun d j rest o t e i => ?_) ⟨rfl, by simp⟩).mono fun o t i => ⟨i.1, ?_⟩
  · obtain ⟨rfl, i⟩ := i
    refine .ask (h.frame.key.trans hk) fun r hr => ?_
    simp only [Book.act, (loc j (split_toList e).1).list, Option.elim_some] at hr
    rw [if_neg (by simp)] at hr
    rw [mem_lawWith_pure.1 hr]
    exact ⟨rfl, fun x hx => (List.mem_append.1 hx).elim (i x) List.mem_singleton.1⟩
  · rcases List.eq_nil_or_concat o with rfl | ⟨o, x, rfl⟩
    · rfl
    · simp [i.2 x (by simp)]

variable (H key G V l C B₀) in
/-- The list has stopped at the pass `i`, with `done` masked positions. -/
def Stopped (i done : ℕ) (t : Book p × Vault p) : Prop := PassAt H key G V l i ∧ (∀ i' < i, ¬ PassAt H key G V l i') ∧
  ∃ sent, i < sent ∧ Phase H key G V l C B₀ sent done (i + 1) (some i) t
theorem rounds_run (hk : B₀.key = some key.pub) (ne : (l.signers \ C).Nonempty) (plan : List ℕ) {sent done : ℕ}
    (h : Phase H key G V l C B₀ sent done sent none s) (hm : done + plan.sum = l.positions.length) (no : ∀ i < sent, ¬ PassAt H key G V l i) :
    All H key C C' Q G g (rounds (l.signers \ C).toList l.coin (V.coins l.coin) (plan ++ [0]) ((List.range' sent (done - sent)).map (dAt H key G V l)) sent) s
      fun o t => Bad H key G V l t.2 ∨
        (o = none ∧ ∀ i < l.positions.length, ¬ PassAt H key G V l i ∧ Drawn V l t.2 i ∧ pickAt H key G V l i ≠ none) ∨
        ∃ i done, o = some (i, zAt H key G V l i, done) ∧ Stopped H key G V l C B₀ i done t := by
  have one {s sent done more rest} (h : Phase H key G V l C B₀ sent done sent none s) (hm : done + more ≤ l.positions.length)
      (no : ∀ i < sent, ¬ PassAt H key G V l i) {P} (bad : ∀ o t, Bad H key G V l t.2 → P o t)
      (stop : ∀ i t, Stopped H key G V l C B₀ i (done + more) t → P (some (i, zAt H key G V l i, done + more)) t)
      (go : ∀ t, Phase H key G V l C B₀ done (done + more) done none t → (∀ i < done, ¬ PassAt H key G V l i) → All H key C C' Q G g
        (rounds (l.signers \ C).toList l.coin (V.coins l.coin) rest ((List.range' done (done + more - done)).map (dAt H key G V l)) done) t P) :
      All H key C C' Q G g (rounds (l.signers \ C).toList l.coin (V.coins l.coin) (more :: rest)
        ((List.range' sent (done - sent)).map (dAt H key G V l)) sent) s P := by
    have le := h.le.1
    have len : sent + ((List.range' sent (done - sent)).map (dAt H key G V l)).length = done := by simp; omega
    have st : All H key C C' Q G g ((l.signers \ C).toList.mapM fun j => ask (.step j l.coin (V.coins l.coin)
        ((List.range' sent (done - sent)).map (dAt H key G V l)) more)) s fun o t => Bad H key G V l t.2 ∨ (Phase H key G V l C B₀ done (done + more) sent none t ∧
        (o.getLastD none).join.getD [] = (List.range' done more).map (dAt H key G V l)) := by
      by_cases hp : 0 < done - sent + more
      · exact step_round hk ne h hm hp
      · obtain rfl : more = 0 := by omega
        obtain rfl : sent = done := by omega
        rw [Nat.sub_self]; exact (empty_round hk h).mono fun o t i => .inr ⟨i.1 ▸ h, i.2⟩
    rw [rounds]
    refine st.bind fun o t i => ?_
    rcases i with i | ⟨i, e⟩
    · exact (i.stays (only_bind (asks_late ..) fun _ => by split; exacts [trivial, rounds_late ..])).mono bad
    refine (asks_run hk i len no).bind fun x u j => ?_
    rcases j with ⟨rfl, j, no⟩ | ⟨k, a, rfl, b, c, j⟩
    · simp only [e, len]; simpa using go u j no
    · simp only [len]; exact .pure (stop k u ⟨b, c, done, a, j⟩)
  induction plan generalizing sent done s with
  | nil =>
    refine one h (by simpa using hm.le) no (fun _ _ => .inl) (fun i t x => .inr (.inr ⟨i, _, rfl, x⟩)) fun t i no => .pure (.inr (.inl ⟨rfl, fun j hj => ?_⟩))
    have : j < done := by simp at hm; omega
    exact ⟨no j this, i.picked j this⟩
  | cons more plan ih =>
    rw [List.sum_cons] at hm
    exact one h (by omega) no (fun _ _ => .inl) (fun i t x => .inr (.inr ⟨i, _, rfl, x⟩)) fun t i no => ih i (by omega) no

variable (l) in
/-- The marks after Reclaim on position `i`. -/
def after (i done : ℕ) (m : Item → Option Mark) (y : Item) : Option Mark :=
  if marks l done m y = some (.listed l.coin) ∨ marks l done m y = some (.masked l.coin) then some (if marks l done m y = some (.listed l.coin) ∧
    ∃ x ∈ l.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit then .free else .spent) else marks l done m y
theorem reclaim_round (hk : B₀.key = some key.pub) {i done : ℕ} (h : Stopped H key G V l C B₀ i done s) :
    All H key C C' Q G g ((l.signers \ C).toList.forM fun j => ask (.reclaim j l.coin i)) s fun _ t => t.2 = s.2 ∧
      Frame l (l.signers \ C) B₀ t.1 ∧ ∀ j ∈ l.signers \ C, t.1.mark j = after l i done (B₀.mark j) := by
  obtain ⟨-, -, sent, hi, h⟩ := h
  obtain ⟨steps, -, loc⟩ := h.loc
  obtain ⟨tr, -, re⟩ := h.noted
  refine (All.forM (Inv := fun d t => t.2 = s.2 ∧ Frame l (l.signers \ C) B₀ t.1 ∧ t.1.records = s.1.records ∧ ∀ j ∈ l.signers \ C,
      if j ∈ d then t.1.mark j = after l i done (B₀.mark j) else t.1.mark j = s.1.mark j ∧ t.1.lists j = s.1.lists j) _ []
    (fun d j rest t e x => ?_) ⟨rfl, h.frame, rfl, by simp⟩).mono fun _ t x => ⟨x.1, x.2.1, fun j hj => by
      simpa only [List.nil_append, mem_toList, hj, if_true] using x.2.2.2 j hj⟩
  obtain ⟨hj, hd, -⟩ := split_toList e
  obtain ⟨a, fr, rc, m⟩ := x
  have mj := m j hj
  rw [if_neg hd] at mj
  refine .ask (fr.key.trans hk) fun r hr => ?_
  simp only [Book.act, mj.2, (loc j hj).list] at hr
  rw [if_pos ⟨hi, .inr ⟨_, rc ▸ re, rfl, rfl⟩⟩] at hr
  rw [mem_lawWith_pure.1 hr]
  refine ⟨a, ⟨fr.key, fr.took, fun i hi => (update_of_ne (ne_of_mem_of_not_mem hj hi).symm ..).trans (fr.mark i hi), fr.called⟩, rc, fun i hi => ?_⟩
  by_cases c : i = j
  · subst c
    rw [if_pos (by simp)]
    simp only [Book.leave, Book.setMarks, update_self, Book.In, mj.1, (loc i hj).mark]
    funext y; simp only [after, viewAt]; congr
  · simpa only [List.mem_append, List.mem_singleton, c, or_false, Book.leave, Book.setMarks, update_of_ne c] using m i hi

theorem firstAdmitted_eq (c : Fin 16 → Chal) : firstAdmitted c = (firstRank c).map c := by
  rw [firstAdmitted, firstRank, List.find?_map]; rfl
variable (H key G V l) in
/-- The position and the rank of the pick. -/
def Chosen (i : ℕ) (x : Position) (j : Fin 16) : Prop := l.positions[i]? = some x ∧ firstRank (chalAt H key l x (plusAt G V l i)) = some j
theorem Chosen.c {i x j} (h : Chosen H key G V l i x j) : cAt H key G V l i = chalAt H key l x (plusAt G V l i) j := by
  simp [cAt, pickAt, h.1, firstAdmitted_eq, h.2]
theorem chosen_of {i} (h : pickAt H key G V l i ≠ none) : ∃ x j, Chosen H key G V l i x j := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨x, a, b⟩ := Option.bind_eq_some_iff.1 e
  rw [firstAdmitted_eq] at b
  obtain ⟨j, b, -⟩ := Option.map_eq_some_iff.1 b
  exact ⟨x, j, a, b⟩
theorem law_accepts (pk : PK) (m : Bytes) (σ : Sig) (s) : ∃ b : Prop, lawWith (host H key C C' Q G g) (accepts hashed 55 pk m σ) s = PMF.pure (b, s) ∧
    (b ↔ Valid H pk m σ) := by
  have e : (accepts hashed 55 pk m σ : Adversary p Prop) = (accepts call 55 pk m σ : Common.P Prop).via hashed := by simp [via_accepts']
  refine ⟨_, by rw [e, law_via law_hashed]; simp only [accepts, verify, recompute, digest]; exact PMF.pure_map _ _, ?_⟩
  simp only [Valid, accepts, verify, recompute, digest, pure_bind]
  exact ⟨fun h => congrArg pure (eq_true h), fun h => of_eq_true (Prog.ret.inj h)⟩

variable (H key G V l C B₀) in
/-- What serving a list gives. -/
def Served (sums : List Sums) (o : Option Result) (t : Book p × Vault p) : Prop := Bad H key G V l t.2 ∨
  (o = none ∧ ∀ i < l.positions.length, ¬ PassAt H key G V l i ∧ Drawn V l t.2 i ∧ pickAt H key G V l i ≠ none) ∨
  ∃ i done x j, Chosen H key G V l i x j ∧ PassAt H key G V l i ∧ (∀ i' < i, ¬ PassAt H key G V l i') ∧ i < done ∧ done ≤ l.positions.length ∧
    (∀ i' < done, Drawn V l t.2 i' ∧ pickAt H key G V l i' ≠ none) ∧ Frame l (l.signers \ C) B₀ t.1 ∧
    (∀ j ∈ l.signers \ C, t.1.mark j = after l i done (B₀.mark j)) ∧
    let σ := sigAt H key V l x (plusAt G V l i) j (sums.getD x.attempt 0)
    o = some ⟨i, done, σ, if Valid H key.pub.pk l.msg σ then some σ else none⟩
variable (C) in
/-- The last part of a list, after the requests. -/
def finish (k : Public) (sums : List Sums) (l : Listing p) (toss : Toss) : Option (ℕ × Vec 5 Fq × ℕ) → Adversary p (Option Result)
  | none => pure none
  | some (i, z, masked) => do
    (l.signers \ C).toList.forM fun j => ask (.reclaim j l.coin i)
    let some x := l.positions[i]? | pure none
    let y ← ask (.plus toss l i); let mu ← digest hashed k.pk l.msg
    let h ← each 16 fun j => challengeOf hashed mu (p.candidate k.1.2 x.commit y j)
    let some j := firstRank fun j => (h j).2 | pure none
    let σ := p.assemble k x y j (h j).1 (h j).2 (sums.getD x.attempt 0).1 z
    pure (some ⟨i, masked, σ, if ← accepts hashed 55 k.pk l.msg σ then some σ else none⟩)
theorem serveList_eq (k : Public) (sums : List Sums) (l : Listing p) (plan : List ℕ) : serveList C k sums l plan =
    ((l.signers \ C).toList.mapM fun j => ask (.list j l)) >>= fun o => let toss := (o.getLastD none).join.getD 0
      rounds (l.signers \ C).toList l.coin toss (plan ++ [0]) [] 0 >>= finish C k sums l toss := by
  refine congrArg _ (funext fun o => congrArg _ (funext fun r => ?_))
  rcases r with _ | ⟨i, z, m⟩ <;> rfl
theorem finish_late (k : Public) (sums : List Sums) (l : Listing p) (toss r) : Only Late (finish C k sums l toss r) := by
  have hs (x) : Only Late (hashed (p := p) x) := only_call trivial
  rcases r with _ | ⟨i, z, m⟩
  · trivial
  simp only [finish, challengeOf, digest, accepts, verify, recompute]
  refine only_bind (only_forM (fun j => show Only Late (ask (.reclaim j l.coin _)) from only_call trivial) _) fun _ => ?_
  split
  · next x e =>
    refine only_bind (only_call (List.getElem?_eq_some_iff.1 e).1) fun _ => only_bind (only_bind (hs _) fun _ => only_bind (hs _) fun _ => trivial) fun _ =>
      only_bind (only_each fun _ => only_bind (hs _) fun _ => only_bind (hs _) fun _ => trivial) fun _ => ?_
    split
    · repeat first | exact trivial | exact hs _ | refine only_bind ?_ fun _ => ?_
    · trivial
  · trivial
theorem serve_late (k : Public) (sums : List Sums) (l : Listing p) (plan : List ℕ) : Only Late (serveList C k sums l plan) := by
  rw [serveList_eq]
  exact only_bind (only_mapM (fun j => show Only Late (ask (.list j l)) from only_call trivial) _) fun _ => only_bind (rounds_late ..) (finish_late _ _ _ _)
theorem All.det {β : Type} {m : Adversary p β} {f : β → Adversary p α} {b : β} {P} (h : lawWith (host H key C C' Q G g) m s = PMF.pure (b, s))
    (h' : All H key C C' Q G g (f b) s P) : All H key C C' Q G g (m >>= f) s P := fun r hr => by
  rw [lawWith_seq, h, PMF.pure_bind] at hr; exact h' r hr
theorem serve_run (h : Ready key l C B₀) (sums : List Sums) (plan : List ℕ) (hp : plan.sum = l.positions.length) :
    All H key C C' Q G g (serveList C key.pub sums l plan) (B₀, V) fun o t => l.msg ∈ t.1.signed ∧ Served H key G V l C B₀ sums o t := by
  rw [serveList_eq]
  refine ((list_round h).and (.late (only_mapM (fun j => show Only Late (ask (.list j l)) from only_call trivial) _) _)).bind
    fun o s ⟨⟨e, fr, loc, no, sg, toss⟩, kp⟩ => ?_
  simp only [toss]
  refine ((All.late (only_bind (rounds_late ..) (finish_late _ _ _ _)) s).mono fun _ _ k => k.signed sg).and ?_
  have ph : Phase H key G V l C B₀ 0 0 0 none s := ⟨kp, fr, ⟨[], fun _ => rfl, loc⟩, no, ⟨le_rfl, Nat.zero_le _⟩, by simp⟩
  refine (rounds_run h.key h.some plan ph (by simpa using hp) (by simp)).bind fun r t x => ?_
  rcases x with x | ⟨rfl, x⟩ | ⟨i, done, rfl, x⟩
  · exact (x.stays (finish_late _ _ _ _ _)).mono fun _ _ => .inl
  · exact .pure (.inr (.inl ⟨rfl, x⟩))
  rw [finish]
  refine (reclaim_round h.key x).bind fun _ u ⟨a, fr, m⟩ => ?_
  obtain ⟨pa, no, sent, hi, ph⟩ := x
  have le := ph.le
  obtain ⟨y, j, c⟩ := chosen_of (ph.picked i (by omega)).2
  simp only [c.1]
  refine All.bind (M := fun z w => z = plusAt G V l i ∧ w.1 = u.1 ∧ ∀ i' < done, Drawn V l w.2 i') (.ask (fr.key.trans h.key) fun r hr => ?_)
    fun z w ⟨e, b, dr⟩ => ?_
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    have k := quiet_keeps u.1 (c := vault (.plus (V.coins l.coin) l i)) (only_call (List.getElem?_eq_some_iff.1 c.1).1) _ z hz
    rw [law_vault] at hz
    exact ⟨by rw [(PMF.mem_support_pure_iff _ _).1 hz]; rfl, rfl, fun i' h' => k.drawn _ (a ▸ (ph.picked i' h').1)⟩
  subst e
  refine .det (law_digest law_hashed ..) (.det (law_each (a := fun j => (hashAt H key l y (plusAt G V l i) j, chalAt H key l y (plusAt G V l i) j))
    fun j => by rw [law_challenge law_hashed]; simp only [chalAt, hashAt, commitment, Key.pub]) ?_)
  simp only [c.2]
  have z : zAt H key G V l i = (V.nonces y.attempt).mask + modq (scale (chalAt H key l y (plusAt G V l i) j) key.2.1) := by simp only [zAt, c.1, c.c, Option.elim_some]
  obtain ⟨v, e, hv⟩ := law_accepts (H := H) (key := key) (C := C) (C' := C') (Q := Q) (G := G) (g := g) key.pub.pk l.msg
    (sigAt H key V l y (plusAt G V l i) j (sums.getD y.attempt 0)) w
  obtain rfl := propext hv
  rw [z]
  refine .det e (.pure (.inr (.inr ⟨i, done, y, j, c, pa, no, by omega, le.2, fun i' h' => ⟨dr i' h', (ph.picked i' h').2⟩, b ▸ fr, b ▸ m, rfl⟩)))

end MoulinTables.Honest
