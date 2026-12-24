import MoulinTables.Witness.Two.Engine.Top.Plan
import MoulinTables.Witness.Two.Engine.Honest.Serve
import MoulinTables.Witness.Two.Engine.Honest.MirrorBook

/-! # With cancelled noise and still shifts the list signs, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Top
open Common Common.KeyOnly Finset Function Classical
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Wire.Witness _root_.MoulinTables.Two.Wire.Clerk
open _root_.MoulinTables.Two.Honest (Guide Ext Chosen PassAt plusAt pickAt Drawn firstAdmitted_eq)
open Honest Honest.Mirror
open MoulinTables.Honest (still quiet quiet_rank quiet_chal quiet_formed)
open MoulinCores (Valid commitment)
namespace At
variable {p : Profile} {R : Rings p} {C' S : Finset p.Party} {Q r : ℕ} {ε : ℝ} {H : Bytes → Out} {key : Key} {msg : Bytes} {n : Name}
  {g : (z : Wire.Table R) → z.Val} {W : Vault p} {terms : List (Vec 6 Fq)} {y : p.Party → Pair} {α : Type}

/-- All shifts in the table are still. -/
def Stills (T : Toss × Listing p × ℕ → Option Plus) : Prop := ∀ x v, T x = some v → v = still
variable (H) in
/-- The answers to honest code. -/
def ans : (z : Bytes ⊕ Two.Ask p) → Two (fun _ => Out) Two.Ask.Reply z := fun | .inl z => H z | .inr (.plus ..) => still | .inr z => blank z
theorem soft {c : Two.Code p α} (hc : Only Soft c) {T} (hT : Stills T) : ∀ a ∈ (fixed (ans H) c).support,
    ∃ T', Stills T' ∧ (a, { W with shifts := T' }) ∈ (lawWith (faint H key) c { W with shifts := T }).support := by
  induction c generalizing T with
  | ret b => intro a ha; obtain rfl := (PMF.mem_support_pure_iff ..).1 ha; exact ⟨T, hT, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | draw l k ih =>
    intro a ha
    obtain ⟨b, hb, ha⟩ := (PMF.mem_support_bind_iff ..).1 ha
    obtain ⟨T', s, m⟩ := ih b (hc b hb) hT a ha
    exact ⟨T', s, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, m⟩⟩
  | ask z k ih =>
    intro a ha
    suffices one : ∃ T₁, Stills T₁ ∧ (ans H z, { W with shifts := T₁ }) ∈ (faint H key z { W with shifts := T }).support by
      obtain ⟨T₁, s, m⟩ := one
      obtain ⟨T', s', m'⟩ := ih _ (hc.2 _) s a ha
      exact ⟨T', s', (PMF.mem_support_bind_iff ..).2 ⟨_, m, m'⟩⟩
    rcases z with z | z
    · exact ⟨T, hT, (PMF.mem_support_pure_iff ..).2 rfl⟩
    have st := hc.1
    cases z
    case plus κ l i =>
      simp only [faint, Stays, if_true, Vault.answer, lookUp]
      cases e : T (κ, l, i) with
      | none =>
        refine ⟨_, fun x v h => ?_, (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨still, PMF.mem_support_uniformOfFintype _, rfl⟩, rfl⟩⟩
        simp only [update_apply] at h
        split_ifs at h
        exacts [(Option.some.inj h).symm, hT x v h]
      | some v =>
        obtain rfl := hT _ v e
        exact ⟨T, hT, (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩⟩
    all_goals first
      | exact ⟨T, hT, (PMF.mem_support_pure_iff ..).2 rfl⟩
      | exact nomatch st

variable (n key) in
/-- What the moves keep. -/
structure Level (D : Desk R) : Prop where
  book : Narrowed n D.committed key.pub D.book
  named : ∀ z, D.at' z = {}
theorem fixed_sent (σ : Wire.Setting R) (V : Vault p) (u : Pair) (j l) :
    fixed (oracles H g) (send ∅ C' σ (values key V) u j l) = .pure (sentAt g ∅ C' ⟨σ, values key V, 0, fun _ => u⟩ j l) :=
  fixed_send g ∅ C' ⟨σ, values key V, 0, fun _ => u⟩ H j l
theorem at_commit (j a) (D : Desk R) (sh) : wireAt H g key C' Q W y sh (.inr (.commit j a)) D =
    if D.Waits j a ∧ (a ∈ D.book.committed ∨ D.book.tries < Q) then .pure (some ⟨.commit a, Wire.Witness.commitOf ∅ C' g key D W a j (y j)⟩,
      { D with
        book := if a ∈ D.book.committed then D.book else { D.book with committed := insert a D.book.committed, tries := D.book.tries + 1 }
        committed := insert (j, a) D.committed }) else .pure (none, D) := by
  rw [wireAt]
  split_ifs <;> first | rfl | (rw [fixed_sent]; exact PMF.pure_map ..)

theorem one_move (hp : p.Ok) (hR : R.Ok ε) (hf : #C' = p.f) {x : Bytes ⊕ Move R} (hx : After x) {D : Desk R} (i : Level key n D) {T} (hT : Stills T) :
    ∀ o ∈ (wireAt H g key C' Q W y (fun _ _ => 4) x D).support, Level key n o.2 ∧
      ∃ T', Stills T' ∧ (o.1, o.2, { W with shifts := T' }) ∈ (wire H g key ∅ C' Q x (D, { W with shifts := T })).support := by
  intro o ho
  rcases x with z | z | ⟨j, a⟩ | ⟨j, m, l, k⟩ | ⟨x, named⟩
  · obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact ⟨i, T, hT, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · obtain ⟨_, h, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact ⟨i, T, hT, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · have law := law_commit (H := H) (g := g) (key := key) (C := ∅) (C' := C') (Q := Q) a j D { W with shifts := T } i.book.key (i.named _)
    rw [Clerk.play, lawWith_call] at law
    have sums := split_sums hp hR (empty_subset C') hf ({} : Named R) a
    have after : afterCommit ∅ Q D.book a (Named.split (R := R) C' {} a) = if a ∉ D.book.committed ∧ D.book.tries < Q then
        { D.book with committed := insert a D.book.committed, tries := D.book.tries + 1 } else D.book := by
      simp only [afterCommit, i.book.made, Set.mem_univ, sums, true_and, and_true]
    rw [at_commit] at ho
    rw [law]
    dsimp only
    rw [after]
    by_cases c : D.Waits j a ∧ (a ∈ D.book.committed ∨ D.book.tries < Q)
    · rw [if_pos c] at ho
      obtain rfl := (PMF.mem_support_pure_iff ..).1 ho
      have nb := i.book.grow (cm' := insert (j, a) D.committed) (Set.subset_insert ..)
      have full : y j ∈ (({} : Named R).noise C' a (W.attempts a).x j).support :=
        MoulinTables.Honest.mem_indep (fun _ => Gauss.mem_support_gauss (Two.Honest.dev_ne hp).1 _ _) fun _ => Gauss.mem_support_gauss (Two.Honest.dev_ne hp).2 _ _
      by_cases d : a ∈ D.book.committed
      · simp only [d, not_true, false_and, if_false, if_true, c.1, and_self]
        exact ⟨⟨nb, i.named⟩, T, hT, (PMF.mem_support_map_iff ..).2 ⟨_, full, rfl⟩⟩
      · simp only [d, not_false_eq_true, true_and, c.2.resolve_left d, if_true, if_false, c.1, Set.mem_insert_iff, true_or]
        exact ⟨⟨⟨nb.key, nb.made, nb.marks, nb.lists⟩, i.named⟩, T, hT, (PMF.mem_support_map_iff ..).2 ⟨_, full, rfl⟩⟩
    · rw [if_neg c] at ho
      obtain rfl := (PMF.mem_support_pure_iff ..).1 ho
      refine ⟨i, T, hT, ?_⟩
      rw [if_neg]
      · exact (PMF.mem_support_pure_iff ..).2 rfl
      · rintro ⟨w, e⟩
        split_ifs at e with d
        exacts [c ⟨w, .inr d.2⟩, c ⟨w, .inl e⟩]
  · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    have e (V : Vault p) := wire_show H g key ∅ C' Q j m l k D V
    simp only [Clerk.play, lawWith_call] at e
    have st : Book.step ∅ univ Q (.reclaim j m l) D.book = pure ((), Frame.still ∅ univ Q D.book (.reclaim j m l)) := by
      simp only [Frame.still, Book.step, i.book.key, Book.act]; rfl
    have ok := (act_keeps i.book ∅ univ Q (x := .reclaim j m l) trivial).2
    rw [show D.book.act ∅ univ Q key.pub (.reclaim j m l) = Book.step ∅ univ Q (.reclaim j m l) D.book by simp only [Book.step, i.book.key], st] at ok
    rw [e] at hu ⊢
    cases s : D.sentAt j m l with
    | none =>
      rw [s] at hu
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hu
      exact ⟨i, T, hT, (PMF.mem_support_pure_iff ..).2 rfl⟩
    | some a =>
      rw [s] at hu
      simp only [Option.elim_some, st, lawWith_pure, PMF.pure_map] at hu ⊢
      split_ifs at hu ⊢
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hu
        exact ⟨⟨ok.1, i.named⟩, T, hT, (PMF.mem_support_pure_iff ..).2 rfl⟩
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hu
        exact ⟨i, T, hT, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · have late : Frame.Late x := hx
    have same (V : Vault p) : wire H g key ∅ C' Q (.inr (.call x named)) (D, V) = lawWith (wire H g key ∅ C' Q) (relay' x) (D, V) := by
      have nn (B z) : D.note named B x z = D.note (fun _ => {}) B x z := by
        cases x <;> first | exact late.elim | rfl | cases z <;> rfl
      rw [relay', Clerk.play, lawWith_call, wire, wire, Wire.move, Wire.move]
      simp only [nn]
    rw [same]
    rw [wireAt] at ho
    by_cases ad : D.Admits x
    swap
    · rw [if_neg ad] at ho
      obtain rfl := (PMF.mem_support_pure_iff ..).1 ho
      rw [wire_refused _ _ _ _ _ _ _ _ _ ad]
      exact ⟨i, T, hT, (PMF.mem_support_pure_iff ..).2 rfl⟩
    rw [if_pos ad] at ho
    have kp := act_keeps i.book ∅ C' Q (x := x) (by cases x <;> first | exact late.elim | exact ad | trivial)
    rw [show D.book.act ∅ C' Q key.pub x = Book.step ∅ C' Q x D.book by cases x <;> first | exact late.elim | simp only [Book.step, i.book.key]] at kp
    obtain ⟨b, hb, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    obtain ⟨T₁, s₁, m₁⟩ := soft (H := H) (key := key) (W := W) kp.1 hT b hb
    have nb := (lawWith_leaves kp.2 _ _ m₁).1
    have n₁ : (D.note (fun _ => {}) b.2 x b.1).1 = { D with book := b.2 } := by
      obtain ⟨z, B⟩ := b
      cases x <;> first | exact late.elim | rfl | cases z <;> rfl
    rw [wire_call _ _ _ _ _ _ _ _ _ ad]
    rcases e : D.note (fun _ => {}) b.2 x b.1 with ⟨D', _ | ⟨j, l⟩⟩ <;> simp only [e] at ho n₁ <;> subst n₁
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 ho
      exact ⟨⟨nb, i.named⟩, T₁, s₁, (PMF.mem_support_bind_iff ..).2 ⟨_, m₁, by simp only [e]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
    · obtain ⟨c, hc, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
      rw [fixed_sent, PMF.pure_map] at ho
      obtain rfl := (PMF.mem_support_pure_iff ..).1 ho
      obtain ⟨T₂, s₂, m₂⟩ := soft (H := H) (key := key) (W := W) (picks_soft _ l) s₁ c hc
      exact ⟨⟨nb, i.named⟩, T₂, s₂, (PMF.mem_support_bind_iff ..).2 ⟨_, m₁, by
        simp only [e, Option.elim_some]; exact (PMF.mem_support_map_iff ..).2 ⟨_, m₂, rfl⟩⟩⟩
/-- Each end beside `wireAt` is an end of the game on messages. -/
theorem below (hp : p.Ok) (hR : R.Ok ε) (hf : #C' = p.f) {P : Wire.Player R α} (hP : Only After P) {D : Desk R} (i : Level key n D) {T} (hT : Stills T) :
    ∀ e ∈ (lawWith (wireAt H g key C' Q W y fun _ _ => 4) P D).support,
      ∃ T', Stills T' ∧ (e.1, e.2, { W with shifts := T' }) ∈ (lawWith (wire H g key ∅ C' Q) P (D, { W with shifts := T })).support := by
  induction P generalizing D T with
  | ret a => intro e he; obtain rfl := (PMF.mem_support_pure_iff ..).1 he; exact ⟨T, hT, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | draw l k ih =>
    intro e he
    obtain ⟨b, hb, he⟩ := (PMF.mem_support_bind_iff ..).1 he
    obtain ⟨T', s, m⟩ := ih b (hP b hb) i hT e he
    exact ⟨T', s, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, m⟩⟩
  | ask x k ih =>
    intro e he
    obtain ⟨o, ho, he⟩ := (PMF.mem_support_bind_iff ..).1 he
    obtain ⟨i', T₁, s₁, m₁⟩ := one_move hp hR hf hP.1 i hT o ho
    obtain ⟨T', s, m⟩ := ih _ (hP.2 _) i' s₁ e he
    exact ⟨T', s, (PMF.mem_support_bind_iff ..).2 ⟨_, m₁, m⟩⟩

/-! ## The sums -/
theorem commits_at (hQ : 1 ≤ Q) (D₀ : Desk R) (sh) (L : List p.Party) (nd : L.Nodup) (T : Tally R) (D : Desk R) (hs : D.setting [] = D₀.setting [])
    (hc : n ∈ D.book.committed ∨ D.book.tries = 0) (hw : ∀ j ∈ L, D.Waits j n) : ∀ e ∈ (lawWith (wireAt H g key C' Q W y sh) (commits n L T) D).support,
    e.1.book = T.book ∧ ∀ j, e.1.msg (.commit n) j = if j ∈ L then Wire.Witness.commitOf ∅ C' g key D₀ W n j (y j) else T.msg (.commit n) j := by
  induction L generalizing T D with
  | nil => intro e he; obtain rfl := mem_lawWith_pure.1 he; exact ⟨rfl, fun _ => rfl⟩
  | cons j L ih =>
    intro e he
    obtain ⟨o, ho, he⟩ := mem_lawWith_seq.1 he
    rw [Clerk.play, lawWith_call, at_commit, if_pos ⟨hw j (.head _), hc.imp_right fun z => by omega⟩] at ho
    obtain rfl := (PMF.mem_support_pure_iff ..).1 ho
    obtain ⟨jn, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨a, b⟩ := ih nd _ _ (by rw [← hs]; dsimp only; split_ifs <;> rfl) (.inl (by dsimp only; split_ifs with c; exacts [c, Set.mem_insert ..]))
      (fun l hl => ⟨by have := (hw l (.tail _ hl)).1; dsimp only; split_ifs <;> exact this, fun c => by
        rcases c with c | c
        · exact jn ((Prod.mk.inj c).1 ▸ hl)
        · exact (hw l (.tail _ hl)).2 c⟩) e he
    refine ⟨a, fun l => (b l).trans ?_⟩
    by_cases c : l ∈ L
    · rw [if_pos c, if_pos (List.mem_cons_of_mem _ c)]
    · rw [if_neg c]
      by_cases d : l = j
      · subst d
        simp only [Tally.add, update_self, List.mem_cons, true_or, if_true, Wire.Witness.commitOf, jobAt, hs]
      · simp only [Tally.add, update_self, update_of_ne d, List.mem_cons, d, c, or_self, if_false]
theorem sums_at (h : Ready' R C' S Q ε key n W terms) (zero : (W.attempts n).mask = 0) (h₁ : ∀ i, ∑ j ∈ p.wide n i, modq (y j).1 i = -offset 0 i)
    (h₂ : ∀ i, ∑ j ∈ p.narrow n i, modq (y j).2 i = 0) (sh) :
    ∀ e ∈ (lawWith (wireAt (R := R) H g key C' Q W y sh) (ending terms n R C' Q r S key.pub msg) { book := filled n p key.pub }).support,
      e.1.1.1 = quiet key.1.2 (W.attempts n).mask := by
  obtain ⟨hp, hR, hf, pan, -, hQ, -⟩ := h
  intro e he
  obtain ⟨x, hx, he⟩ := mem_lawWith_seq.1 he
  obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 he
  show x.1.1.1 = _
  rw [starting, serve_seq] at hx
  obtain ⟨u, hu, hx⟩ := mem_lawWith_seq.1 hx
  rw [serve_seq] at hx
  obtain ⟨v, -, hx⟩ := mem_lawWith_seq.1 hx
  obtain rfl := mem_lawWith_pure.1 hx
  show u.1.1.getD 0 = _
  rw [Two.ask, serve_call, clerk] at hu
  obtain ⟨t, ht, hu⟩ := mem_lawWith_seq.1 hu
  obtain ⟨b, m⟩ := commits_at hQ { book := filled n p key.pub } sh _ (nodup_toList _) _ _ rfl (.inr rfl)
    (fun j hj => ⟨by simp only [filled, if_pos (mem_sdiff.1 (mem_toList.1 hj)).1, if_true], Set.notMem_empty _⟩) t ht
  let cut (j : p.Party) : Pair := (fun i => if j ∈ p.wide n i then (y j).1 i else 0, fun i => if j ∈ p.narrow n i then (y j).2 i else 0)
  have s := sum_commits (g := g) (W := { book := filled n p key.pub }) (T := t.1) (y := cut) (Y := y) hp hR (empty_subset _) hf (pan n).1 (pan n).2.1 (fun _ => rfl) rfl W
    (fun j _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun j hj => Prod.ext (funext fun i => if_neg fun c => hj (mem_sdiff.2 ⟨(pan n).1 i c, notMem_empty _⟩))
      (funext fun i => if_neg fun c => hj (mem_sdiff.2 ⟨(pan n).2.1 i c, notMem_empty _⟩))) fun j hj => by rw [m j, if_pos (mem_toList.2 hj)]
  have sums := split_sums hp hR (empty_subset C') hf ({} : Named R) n
  have go : Item.attempt n ∈ (filled n p key.pub).made ∧ n ∉ (filled n p key.pub).committed ∧ (filled n p key.pub).tries < Q ∧
    (Named.split (R := R) C' {} n).Sums ∅ n := ⟨Set.mem_univ _, Set.notMem_empty _, hQ, sums⟩
  rw [mirror, b] at hu
  simp only [Book.step, show (filled n p key.pub).key = some key.pub from rfl, Book.act, if_pos go, vault, via_map, via_call, hears, Clerk.told] at hu
  obtain rfl := mem_lawWith_pure.1 hu
  show (_, _) = _
  rw [s, zero, quiet]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [Pi.sub_apply, Pi.neg_apply, ← h₁ i, modq, Prod.fst_sum, Finset.sum_apply, cut, Int.cast_sum, apply_ite (Int.cast (R := Fq)), Int.cast_zero,
      sum_ite_mem, univ_inter]
  · have := h₂ i
    simp only [modq] at this
    simp only [Pi.add_apply, modq, Prod.snd_sum, Finset.sum_apply, cut, Int.cast_sum, apply_ite (Int.cast (R := Fq)), Int.cast_zero, sum_ite_mem, univ_inter, this, zero_add]

/-! ## What an end tells -/
theorem told_end (h : Ready' R C' S Q ε key n W terms) {e}
    (he : e ∈ (lawWith (wire H g key ∅ C' Q) (ending terms n R C' Q r S key.pub msg) ({ book := filled n p key.pub }, W)).support)
    (tame : size (centred (e.1.1.1.1 + (W.attempts n).mask)) < 2 ^ 20 - 196) (wide : Wide ∅ C' g e.2.1.book) :
    e.1.1.2 = Honest.commitOf terms r key.pub e.1.1.1 ∧ msg ∈ e.2.1.book.signed ∧ let V : Vault p := { W with shifts := e.2.2.shifts }
      ∃ G, Ext G V ∧ Two.Honest.Told H key G V V (listAt n S msg e.1.1.2) (List.replicate (n + 1) e.1.1.1) e.1.2 := by
  have ⟨hp, hR, hf, _, hS, hQ, _, _, none'⟩ := h
  obtain ⟨x, hx, he⟩ := mem_lawWith_seq.1 he
  rw [Honest.served] at hx
  obtain ⟨⟨⟨s, w⟩, t⟩, ht, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  obtain ⟨⟨o', B, V'⟩, hu, eo, st⟩ := (both_opening (H := H) (g := g) (r := r) h).right ht
  obtain ⟨ew, eV, tk⟩ := opening_end hQ (split_sums hp hR (empty_subset _) hf {} n) hu
  dsimp only at eo st he ew eV tk
  subst eo eV
  dsimp only at ew tk
  subst ew
  obtain ⟨a, ha, ee⟩ := mem_lawWith_map.1 he
  rw [Honest.served] at ha
  obtain ⟨b, hb, ea⟩ := (PMF.mem_support_map_iff ..).1 ha
  have e₁ : e.1 = ((s, Honest.commitOf terms r key.pub s), b.1) := by rw [← ee, ← ea]
  have e₂ : e.2 = b.2.2 := by rw [← ee, ← ea]
  rw [e₁] at tame
  rw [e₂] at wide
  obtain ⟨c, hc, end'⟩ := (joint_list h tame (st.1.tied st.2.1)).right hb
  obtain ⟨ec, tc⟩ := end'.resolve_right fun x => x.2 wide
  obtain ⟨G, ex, sg, tl⟩ := ideal_told (ready (msg := msg) hp hS tk) rfl none' hc
  rw [e₁, e₂]
  dsimp only
  rw [← ec, tc.vault, ← tc.secrets]
  exact ⟨rfl, tc.twin.signed ▸ sg, G, ex, tl⟩
end At
open At

theorem signsAt : SignsAt := by
  intro p R C' S Q r ε H g key msg n W terms y h len rk hr hT h2 hc wide zero ps h₁ h₂ e he
  have ⟨hp, hR, hf, _, _, _, h1, _, none'⟩ := h
  have qs := sums_at h zero h₁ h₂ _ e he
  obtain ⟨T, st, m⟩ := below (W := W) (T := fun _ => none) hp hR hf (ending_after _) ⟨filled_narrowed, fun _ => rfl⟩ nofun e he
  rw [← none'] at m
  have tame : size (centred (e.1.1.1.1 + (W.attempts n).mask)) < 2 ^ 20 - 196 := by
    have := Rate.size_offset 0
    rw [qs, zero, show (quiet key.1.2 0).1 + 0 = -offset 0 by simp [quiet], size_neg]
    omega
  obtain ⟨ew, sg, G, ex, tl⟩ := told_end h m tame (wide _)
  dsimp only at ew sg ex tl
  set V : Vault p := { W with shifts := T } with hV
  set s := e.1.1.1
  let x₀ : Position := ⟨n, Honest.commitOf terms r key.pub s, n⟩
  rw [ew] at tl
  set l := listAt n S msg (Honest.commitOf terms r key.pub s) with hl
  obtain ⟨d, ld, sum, w⟩ := form (n := n) (S := S) (msg := msg) (r := r) (key := key) len s x₀ (by simp [listAt, x₀])
  have get : (List.replicate (n + 1) s).getD x₀.attempt 0 = quiet key.1.2 (V.masks.nonces x₀.attempt).mask := by
    rw [show (V.masks.nonces x₀.attempt).mask = (W.attempts n).mask from rfl, ← qs]; simp [List.getD, x₀]
  rw [get] at sum w
  have rank : firstRank (chalAt H key l x₀ still) = some 0 := quiet_rank rk hr (ld ▸ hT) sum w hc
  have at0 (dr : Drawn V l V 0) : plusAt G V l 0 = still := by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 dr
    exact (ex _ v hv).trans (st _ v hv)
  have ch (dr : Drawn V l V 0) : Chosen H key G V l 0 x₀ 0 := ⟨rfl, by rw [at0 dr]; exact rank⟩
  rcases tl with ⟨i, hi, dr, b⟩ | ⟨-, t⟩ | ⟨i, x, j, a, -, -, dr, eq⟩
  · obtain rfl : i = 0 := by simpa [l, listAt] using hi
    simp [pickAt, (ch dr).1, firstAdmitted_eq, (ch dr).2] at b
  · obtain ⟨no, dr, -⟩ := t 0 (by simp [l, listAt])
    refine absurd ((ch dr).pass.2 ?_) no
    rw [at0 dr, quiet_chal rk hr (ld ▸ hT) sum w]
    exact ps _
  · obtain rfl : i = 0 := by
      have := (List.getElem?_eq_some_iff.1 a.1).1
      simpa [l, listAt] using this
    obtain rfl : x₀ = x := Option.some.inj a.1
    have z := at0 (dr 0 le_rfl).1
    obtain rfl : j = 0 := Option.some.inj (a.2.symm.trans (by rw [z]; exact rank))
    have val := completes p.toProfile H key V.masks l x₀ still 0 _ _ d sum w (quiet_formed (H := H) (l := l) rk hr (ld ▸ hT) sum w h1 h2)
    rw [← get] at val
    rw [z] at eq
    exact ⟨_, by rw [eq]; exact if_pos val, val, sg⟩

end MoulinTables.Two.Run.Top
