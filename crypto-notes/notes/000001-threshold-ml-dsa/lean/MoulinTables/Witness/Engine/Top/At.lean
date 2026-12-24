import MoulinTables.Witness.Engine.Top.Plan
import MoulinTables.Witness.Engine.When.Serve
import MoulinTables.Witness.Engine.When.Book

/-! # With cancelled noise and still shifts the steps after the batch sign -/
noncomputable section
namespace MoulinTables.Run.Top
open Common Common.KeyOnly Finset Function Classical Wire Wire.Witness Wire.Clerk MoulinTables.Honest
open MoulinCores (Valid commitment)
open Run.Honest (filled After Soft Later)
open Run.When (Narrowed act_keeps filled_narrowed ending starting listAt commitOf)
variable {p : Profile} {R : Rings p} {C' S : Finset p.Party} {Q r : ℕ} {ε : ℝ} {H : Bytes → Out} {key : Key} {msg : Bytes}
  {g : (z : Wire.Table R) → z.Val} {W : Vault p} {terms : List (Vec 6 Fq)} {y : p.Party → Pair} {α : Type}
namespace At

/-- Each shift that was drawn is zero. -/
def Still (sh : Toss × Listing p × ℕ → Option Plus) : Prop := ∀ z v, sh z = some v → v = still
theorem soft_sub {c : MoulinTables.Code p α} (hc : Only Soft c) {sh} (hs : Still sh) {o}
    (ho : o ∈ (fixed (V := Two (fun _ => Out) Ask.Reply) (fun | .inl z => H z | .inr (.plus κ l i) => (fun _ => still) (κ, l, i) | .inr z => blank z) c).support) :
    ∃ sh', Still sh' ∧ (o, { W with shifts := sh' }) ∈ (lawWith (faint H key) c { W with shifts := sh }).support := by
  induction c generalizing sh with
  | ret a => exact ⟨sh, hs, by rw [(PMF.mem_support_pure_iff ..).1 ho]; exact mem_lawWith_pure.2 rfl⟩
  | draw l f ih =>
    obtain ⟨b, hb, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    obtain ⟨sh', a, e⟩ := ih b (hc b hb) hs ho
    exact ⟨sh', a, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, e⟩⟩
  | ask z f ih =>
    have go {sh₁} (h₁ : Still sh₁) {v} (e : o ∈ (fixed (V := Two (fun _ => Out) Ask.Reply)
          (fun | .inl z => H z | .inr (.plus κ l i) => (fun _ => still) (κ, l, i) | .inr z => blank z) (f v)).support)
        (m : (v, { W with shifts := sh₁ }) ∈ (faint H key z { W with shifts := sh }).support) :
        ∃ sh', Still sh' ∧ (o, { W with shifts := sh' }) ∈ (lawWith (faint H key) (.ask z f) { W with shifts := sh }).support := by
      obtain ⟨sh', a, e⟩ := ih v (hc.2 v) h₁ e
      exact ⟨sh', a, (PMF.mem_support_bind_iff ..).2 ⟨_, m, e⟩⟩
    rcases z with z | z
    · exact go hs ho ((PMF.mem_support_pure_iff ..).2 rfl)
    · by_cases s : Stays z = false
      · refine go hs (v := blank z) ?_ (by simp only [faint, s, Bool.false_eq_true, if_false]; exact (PMF.mem_support_pure_iff ..).2 rfl)
        cases z <;> first | exact ho | cases s
      · cases z <;> first | exact (s hc.1).elim | skip
        rename_i κ l i
        cases e : sh (κ, l, i) with
        | none =>
          refine go (sh₁ := update sh (κ, l, i) (some still)) (fun z v hv => ?_) ho ?_
          · by_cases c : z = (κ, l, i)
            · subst c; rw [update_self] at hv; exact (Option.some.inj hv).symm
            · rw [update_of_ne c] at hv; exact hs z v hv
          · refine (PMF.mem_support_map_iff ..).2 ⟨(still, update sh (κ, l, i) (some still)), ?_, rfl⟩
            simp only [lookUp, e, Option.elim_none]
            exact (PMF.mem_support_map_iff ..).2 ⟨still, PMF.mem_support_uniformOfFintype _, by congr!⟩
        | some v =>
          refine go hs ho ((PMF.mem_support_map_iff ..).2 ⟨(still, sh), ?_, rfl⟩)
          simp only [lookUp, e, Option.elim_some, hs _ _ e]
          exact (PMF.mem_support_pure_iff ..).2 rfl
theorem noise_full (ok : p.Ok) (m : Named R) (a x j y) : y ∈ (m.noise C' a x j).support := by
  have s₁ : 0 ≤ Row.three.smooth₁ := by unfold Row.smooth₁; positivity
  have s₂ : 0 ≤ Row.three.smooth₂ := by unfold Row.smooth₂; positivity
  have pos : p.dev.1 ≠ 0 ∧ p.dev.2 ≠ 0 := ⟨fun e => by have := ok.widths.2.2.1; rw [e] at this; nlinarith, fun e => by
    have := ok.widths.2.2.2; rw [e] at this; nlinarith⟩
  rw [PMF.mem_support_iff, Named.noise, Gauss.indep₂_apply]
  exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos pos.1 _ _).ne') (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos pos.2 _ _).ne')

/-- What the moves keep. -/
def Level (key : Key) (D : Desk R) : Prop := Narrowed 0 key.pub D.book ∧ ∀ y, D.at' y = {}
theorem one_move (hp : p.Ok) (hR : R.Ok ε) (hf : #C' = p.f) {D : Desk R} (i : Level key D) {sh} (hs : Still sh) {x : Bytes ⊕ Move R} (hx : After x) {e}
    (he : e ∈ (wireAt H g key C' Q W y (fun _ => still) x D).support) :
    Level key e.2 ∧ ∃ sh', Still sh' ∧ (e.1, e.2, { W with shifts := sh' }) ∈ (wire H g key ∅ C' Q x (D, { W with shifts := sh })).support := by
  rcases x with z | z | ⟨j, a⟩ | ⟨j, n, l, k⟩ | ⟨x, named⟩
  · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 he
    rw [(PMF.mem_support_pure_iff ..).1 hr]
    exact ⟨i, sh, hs, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 he
    rw [(PMF.mem_support_pure_iff ..).1 hr]
    exact ⟨i, sh, hs, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · rw [wireAt] at he
    rw [wire, Wire.move]
    by_cases w : D.Waits j a
    swap
    · rw [if_neg fun c => w c.1] at he
      rw [if_neg w, (PMF.mem_support_pure_iff ..).1 he]
      exact ⟨i, sh, hs, (PMF.mem_support_pure_iff ..).2 rfl⟩
    have sums := split_sums hp hR (empty_subset C') hf ({} : Named R) a
    let B := D.book
    let B' : Book p := if a ∈ B.committed then B else { B with committed := insert a B.committed, tries := B.tries + 1 }
    have b : ∃ y, lawWith (faint H key) (Book.step ∅ C' Q (.commit a (Named.split (R := R) C' {} a)) B) { W with shifts := sh } =
        .pure ((y, if a ∈ B.committed ∨ B.tries < Q then B' else B), { W with shifts := sh }) := by
      simp only [Book.step, show B.key = _ from i.1.key, Book.act, show B.made = _ from i.1.made, Set.mem_univ, sums, true_and, and_true, B']
      by_cases c : a ∈ B.committed
      · exact ⟨none, by simp only [c, not_true, false_and, if_false, true_or, if_true, lawWith_pure]⟩
      · by_cases c' : B.tries < Q
        · exact ⟨_, by simp only [c, c', not_false_eq_true, and_self, if_true, or_true, if_false, lawWith_map, vault, lawWith_call, faint, Stays,
            Bool.false_eq_true, PMF.pure_map]; rfl⟩
        · exact ⟨none, by simp only [c, c', and_false, if_false, or_self, lawWith_pure]⟩
    obtain ⟨y₀, b⟩ := b
    simp only [w, if_true, i.2]
    rw [fixed_bind, fixed_booked, i.2, b, PMF.pure_bind]
    dsimp only
    by_cases c : a ∈ B.committed ∨ B.tries < Q
    swap
    · rw [if_neg fun e => c e.2] at he
      rw [if_neg c, if_neg fun e => c (.inl e), (PMF.mem_support_pure_iff ..).1 he]
      exact ⟨i, sh, hs, (PMF.mem_support_pure_iff ..).2 rfl⟩
    have in' : a ∈ B'.committed := by simp only [B']; split_ifs with e; exacts [e, Set.mem_insert ..]
    rw [if_pos ⟨w, c⟩] at he
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 he
    refine ⟨⟨?_, i.2⟩, sh, hs, ?_⟩
    · dsimp only; split_ifs
      exacts [i.1, ⟨i.1.key, i.1.made, i.1.marks, i.1.lists⟩]
    · rw [if_pos c, if_pos in', fixed_bind, fixed_sample]
      refine (PMF.mem_support_bind_iff ..).2 ⟨y j, noise_full hp _ _ _ _ _, ?_⟩
      rw [fixed_bind]
      exact (PMF.mem_support_bind_iff ..).2 ⟨u, hu, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 he
    have e (V) := wire_show H g key ∅ C' Q j n l k D V
    simp only [Clerk.play, lawWith_call] at e
    rw [e] at hr ⊢
    cases a : D.kitAt j n l with
    | none =>
      rw [a] at hr
      rw [(PMF.mem_support_pure_iff ..).1 hr]
      exact ⟨i, sh, hs, (PMF.mem_support_pure_iff ..).2 rfl⟩
    | some κ =>
      rw [a, Option.elim_some] at hr
      simp only [Option.elim_some]
      split_ifs at hr ⊢
      · have st : Book.step ∅ univ Q (.reclaim j n l) D.book = pure ((), Frame.still ∅ univ Q D.book (.reclaim j n l)) := by
          simp only [Frame.still, Book.step, i.1.key, Book.act]; rfl
        have ok := (act_keeps i.1 ∅ univ Q (x := .reclaim j n l) trivial).2
        rw [← step_eq i.1.key, st] at ok
        rw [st, lawWith_pure, PMF.pure_map] at hr
        rw [(PMF.mem_support_pure_iff ..).1 hr, st]
        exact ⟨⟨ok.1, i.2⟩, sh, hs, by rw [lawWith_pure, PMF.pure_map]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
      · rw [(PMF.mem_support_pure_iff ..).1 hr]
        exact ⟨i, sh, hs, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · have late : Frame.Late x := hx
    have same (V) : wire H g key ∅ C' Q (.inr (.call x named)) (D, V) = lawWith (wire H g key ∅ C' Q) (relay' x) (D, V) := by
      have nn (B y) : D.note named B x y = D.note (fun _ => {}) B x y := by
        cases x <;> first | exact late.elim | rfl | cases y <;> rfl
      rw [relay', Clerk.play, lawWith_call, wire, wire, Wire.move, Wire.move]
      simp only [nn]
    simp only [same]
    rw [wireAt] at he
    by_cases ad : D.Admits x
    swap
    · rw [if_neg ad] at he
      rw [(PMF.mem_support_pure_iff ..).1 he]
      exact ⟨i, sh, hs, by rw [wire_refused _ _ _ _ _ _ _ _ _ ad]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
    have kp := act_keeps i.1 ∅ C' Q (x := x) (by cases x <;> first | exact late.elim | trivial)
    rw [← step_eq i.1.key] at kp
    rw [if_pos ad] at he
    obtain ⟨o, ho, he⟩ := (PMF.mem_support_bind_iff ..).1 he
    obtain ⟨sh', hs', m⟩ := soft_sub (key := key) (W := W) kp.1 hs ho
    have nb := (lawWith_leaves kp.2 _ _ m).1
    have n₁ : (D.note (fun _ => {}) o.2 x o.1).1 = { D with book := o.2 } := by
      obtain ⟨y, B⟩ := o
      cases x <;> first | exact late.elim | rfl | cases y <;> rfl
    have out : (e.1, e.2) = ((o.1, (D.note (fun _ => {}) o.2 x o.1).2.map (mailed g key ∅ C' (D.note (fun _ => {}) o.2 x o.1).1 { W with shifts := sh' })),
        (D.note (fun _ => {}) o.2 x o.1).1) := by
      rcases z : D.note (fun _ => {}) o.2 x o.1 with ⟨D', _ | ⟨j, l, chals⟩⟩ <;> simp only [z] at he
      · exact (PMF.mem_support_pure_iff ..).1 he
      · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 he
        erw [fixed_send g ∅ C' (jobAt key D' { W with shifts := sh' } 0 chals) H j l] at hu
        rw [(PMF.mem_support_pure_iff ..).1 hu]; rfl
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj out
    refine ⟨by rw [e₂, n₁]; exact ⟨nb, i.2⟩, sh', hs', ?_⟩
    rw [wire_call _ _ _ _ _ _ _ _ _ ad, e₁, e₂]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, m, rfl⟩
theorem run_sub (hp : p.Ok) (hR : R.Ok ε) (hf : #C' = p.f) {P : Wire.Player R α} (hP : Only After P) {D : Desk R} (i : Level key D) {sh} (hs : Still sh) {e}
    (he : e ∈ (lawWith (wireAt H g key C' Q W y fun _ => still) P D).support) :
    ∃ sh', Still sh' ∧ (e.1, e.2, { W with shifts := sh' }) ∈ (lawWith (wire H g key ∅ C' Q) P (D, { W with shifts := sh })).support := by
  induction P generalizing D sh with
  | ret a => exact ⟨sh, hs, by rw [mem_lawWith_pure.1 he]; exact mem_lawWith_pure.2 rfl⟩
  | draw l f ih =>
    obtain ⟨b, hb, he⟩ := (PMF.mem_support_bind_iff ..).1 he
    obtain ⟨sh', a, m⟩ := ih b (hP b hb) i hs he
    exact ⟨sh', a, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, m⟩⟩
  | ask x f ih =>
    obtain ⟨o, ho, he⟩ := (PMF.mem_support_bind_iff ..).1 he
    obtain ⟨i', sh₁, h₁, m₁⟩ := one_move hp hR hf i hs hP.1 ho
    obtain ⟨sh', a, m⟩ := ih _ (hP.2 _) i' h₁ he
    exact ⟨sh', a, (PMF.mem_support_bind_iff ..).2 ⟨_, m₁, m⟩⟩

/-! ## The sums -/
theorem commits {sh} (D₀ : Desk R) (L : List p.Party) (nd : L.Nodup) (D : Desk R) (hs : D.setting [] = D₀.setting []) (hw : ∀ j ∈ L, D.Waits j 0)
    (hc : 0 ∈ D.book.committed ∨ D.book.tries < Q) : ∀ e ∈ (lawWith (wireAt H g key C' Q W y sh) (L.mapM (commitBy 0)) D).support,
    e.1 = L.map fun j => plainAt ∅ C' g key D₀ W 0 j (y j) := by
  induction L generalizing D with
  | nil => intro e he; rw [List.mapM_nil] at he; rw [mem_lawWith_pure.1 he]; rfl
  | cons j L ih =>
    intro e he
    obtain ⟨hj, nd⟩ := List.nodup_cons.1 nd
    rw [List.mapM_cons] at he
    obtain ⟨a, ha, he⟩ := mem_lawWith_seq.1 he
    obtain ⟨b, hb, he⟩ := mem_lawWith_seq.1 he
    obtain ⟨c, hc', rfl⟩ := mem_lawWith_map.1 ha
    rw [Clerk.play, lawWith_call, wireAt, if_pos ⟨hw j (by simp), hc⟩] at hc'
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc'
    erw [fixed_send g ∅ C' (commitAt key D W fun _ => y j) H j (.commit 0)] at hu
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hu
    have := ih nd _ (Eq.trans (by simp only [Desk.setting, Desk.at']; split_ifs <;> rfl) hs) (fun i hi => ⟨?_, ?_⟩) (.inl ?_) b hb
    · rw [mem_lawWith_pure.1 he, List.map_cons, this]
      simp [sentAt, streamsAt, plainAt, secretsAt, commitAt, hs]
    · have := (hw i (by simp [hi])).1
      dsimp only; split_ifs <;> exact this
    · rintro (e | e)
      exacts [hj ((Prod.mk.inj e).1 ▸ hi), (hw i (by simp [hi])).2 e]
    · dsimp only; split_ifs with e; exacts [e, Set.mem_insert ..]
theorem sums_quiet (hp : p.Ok) (hR : R.Ok ε) (hf : #C' = p.f) (pan : ∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ ∀ i, p.narrow a i ⊆ p.preparers) (hQ : 1 ≤ Q)
    (y₁ : ∀ i, ∑ j ∈ p.wide 0 i, modq (y j).1 i = -offset 0 i) (y₂ : ∀ i, ∑ j ∈ p.narrow 0 i, modq (y j).2 i = 0) {sh e}
    (he : e ∈ (lawWith (wireAt H g key C' Q W y sh) (ending terms 0 R C' Q r S key.pub msg) { book := filled 0 p key.pub }).support) :
    e.1.1 = (quiet key.1.2 (W.nonces 0).mask, commitOf terms r key.pub (quiet key.1.2 (W.nonces 0).mask)) := by
  let D₀ : Desk R := { book := filled 0 p key.pub }
  let c (j : p.Party) : Pair := (fun i => if j ∈ p.wide 0 i then (y j).1 i else 0, fun i => if j ∈ p.narrow 0 i then (y j).2 i else 0)
  have tot := sum_commits (g := g) (C := ∅) hp hR (empty_subset _) hf (pan 0).1 (pan 0).2 (W := D₀) (key := key) (fun _ => rfl) rfl W (y := c) (Y := y)
    (fun j _ => ⟨fun _ => rfl, fun _ => rfl⟩) fun j hj => by
      rw [sdiff_empty] at hj
      exact Prod.ext (funext fun i => if_neg fun x => hj ((pan 0).1 i x)) (funext fun i => if_neg fun x => hj ((pan 0).2 i x))
  have q : (modq (∑ j, c j).1 - (W.nonces 0).mask, modq (∑ j, c j).2 + key.1.2.app (W.nonces 0).mask) = quiet key.1.2 (W.nonces 0).mask := by
    refine Prod.ext (congrArg (· - _) (funext fun i => ?_)) ((congrArg (· + _) (funext fun i => ?_)).trans (zero_add _))
    · rw [Pi.neg_apply, ← y₁]; simp [modq, c, Prod.fst_sum, Finset.sum_apply, apply_ite]
    · rw [Pi.zero_apply, ← y₂ i]; simp [modq, c, Prod.snd_sum, Finset.sum_apply, apply_ite]
  rw [q] at tot
  obtain ⟨x, hx, he⟩ := mem_lawWith_seq.1 he
  obtain ⟨a, -, rfl⟩ := mem_lawWith_map.1 he
  dsimp only
  rw [starting, serve_seq, ask, serve_call] at hx
  obtain ⟨b, hb, hx⟩ := mem_lawWith_seq.1 hx
  dsimp only at hx
  rw [serve_seq] at hx
  obtain ⟨m, hm, hb⟩ := mem_lawWith_seq.1 hb
  have em := commits D₀ _ (nodup_toList _) D₀ rfl (fun j hj => ⟨by
    have : j ∈ p.preparers := by simpa using hj
    simp [D₀, filled, this], Set.notMem_empty _⟩) (.inr hQ) m hm
  have sums := split_sums hp hR (empty_subset C') hf ({} : Named R) 0
  have st : Book.step ∅ C' Q (.commit 0 (Named.split (R := R) C' {} 0)) (filled 0 p key.pub) = (fun e => (some e,
      { filled 0 p key.pub with committed := insert 0 (filled 0 p key.pub).committed, tries := (filled 0 p key.pub).tries + 1 })) <$>
      vault (.commit 0 ∅ (Named.split (R := R) C' {} 0)) := by
    rw [step_eq (k := key.pub) rfl, Book.act, if_pos ⟨Set.mem_univ _, Set.notMem_empty _, hQ, sums⟩]
  rw [mirror, st] at hb
  have eb : b.1.1 = some m.1.sum := by rw [mem_lawWith_pure.1 hb]; rfl
  obtain ⟨d, -, hx⟩ := mem_lawWith_seq.1 hx
  rw [mem_lawWith_pure.1 hx, eb, em, tot]; rfl
/-- Shifts are drawn for positions of lists alone. -/
theorem tidy_end (hp : p.Ok) (hR : R.Ok ε) (hf : #C' = p.f) (pan : ∀ a, (∀ i, p.wide a i ⊆ p.preparers) ∧ ∀ i, p.narrow a i ⊆ p.preparers)
    (hS : S ⊆ p.preparers ∧ #S = p.T) (hQ : 1 ≤ Q) (h1 : size key.2.1 ≤ 4) (zero : ∀ a, (W.nonces a).mask = 0) (none' : W.shifts = fun _ => none) {e}
    (he : e ∈ (lawWith (wire H g key ∅ C' Q) (ending terms 0 R C' Q r S key.pub msg) ({ book := filled 0 p key.pub }, W)).support)
    (tame : size (centred (e.1.1.1.1 + (W.nonces 0).mask)) < 2 ^ 20 - 196) (wide : ∀ B, Wide ∅ C' g B) : Tidy e.2.2 := by
  obtain ⟨x, hx, he⟩ := mem_lawWith_seq.1 he
  rw [When.served] at hx
  obtain ⟨⟨⟨s, w⟩, t⟩, ht, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  obtain ⟨⟨o', B, V'⟩, hu, eo, st⟩ := (When.both_opening (H := H) (g := g) (Q := Q) (r := r) (n := 0) (V := W) (terms := terms) hp hR hf pan h1).right ht
  obtain ⟨ew, eV, tk⟩ := When.opening_end hQ (split_sums hp hR (empty_subset _) hf {} 0) hu
  dsimp only at eo st he ew eV tk
  subst eo eV
  dsimp only at ew tk
  subst ew
  obtain ⟨a, ha, ee⟩ := mem_lawWith_map.1 he
  rw [When.served] at ha
  obtain ⟨b, hb, ea⟩ := (PMF.mem_support_map_iff ..).1 ha
  have e₁ : e.1 = ((s, commitOf terms r key.pub s), b.1) := by rw [← ee, ← ea]
  have e₂ : e.2 = b.2.2 := by rw [← ee, ← ea]
  rw [e₁] at tame
  obtain ⟨c, hc, end'⟩ := (When.joint_list (Q := Q) hp hR hf h1 (fun a _ => zero a) tame (st.1.tied st.2.1)).right hb
  obtain ⟨-, tc⟩ := end'.resolve_right fun x => x.2 (wide _)
  have : ((c.1, c.2.1), c.2.2) ∈ (lawWith (beside H key) ((serveList ∅ key.pub (List.replicate (0 + 1) s) (listAt 0 S msg (commitOf terms r key.pub s)) [1]).serve
      (parties ∅ C' Q) B) V').support := by
    rw [lawWith_serve]; exact (PMF.mem_support_map_iff ..).2 ⟨c, hc, rfl⟩
  obtain ⟨G, -, this⟩ := mem_guided.1 this
  rw [lawWith_serve] at this
  obtain ⟨c', hc', e'⟩ := (PMF.mem_support_map_iff ..).1 this
  obtain rfl : c' = c := by
    simp only [Prod.mk.injEq] at e'
    exact Prod.ext e'.1.1 (Prod.ext e'.1.2 e'.2)
  rw [e₂, tc.vault]
  exact (When.told (When.ready (msg := msg) hp hS tk) rfl none' hc').2.1
end At
open At

theorem signsAt : SignsAt := by
  intro p R C' S Q r ε H g key msg W terms y hp hR hf pan hS cS hQ rk hr h₂ len' h1 h2 hc wide zero none' pass y₁ y₂ e he
  have es := sums_quiet hp hR hf pan hQ y₁ y₂ he
  obtain ⟨sh, hs, m⟩ := run_sub hp hR hf (When.ending_after _) ⟨filled_narrowed, fun _ => rfl⟩ (sh := W.shifts) (by rw [none']; nofun) he
  set s := quiet key.1.2 (W.nonces 0).mask with qs
  have tame : size (centred (s.1 + (W.nonces 0).mask)) < 2 ^ 20 - 196 := by
    have := Rate.size_offset 0
    rw [qs, zero, show (quiet key.1.2 0).1 + 0 = -offset 0 by simp [quiet], size_neg]
    omega
  have sv := (When.serving p R C' S Q r ε H g key msg 0 W terms hp hR hf pan ⟨hS, cS⟩ hQ h1 (fun a _ => zero a) none' len' _ m (by
    dsimp only; rw [es]; exact tame) (wide _)).1
  dsimp only at sv
  rw [es] at sv
  dsimp only at sv
  let V : Vault p := { W with shifts := sh }
  let x₀ : Position := ⟨0, commitOf terms r key.pub s, 0⟩
  let l := listAt 0 S msg (commitOf terms r key.pub s)
  obtain ⟨d, len, sum, w⟩ := When.form (n := 0) (S := S) (msg := msg) (r := r) (key := key) len' s x₀ (by simp [listAt, x₀])
  have get : (List.replicate (0 + 1) s).getD x₀.attempt 0 = quiet key.1.2 (V.nonces x₀.attempt).mask := rfl
  rw [get] at sum w
  have rank : firstRank (chalAt H key l x₀ still) = some 0 := quiet_rank rk hr (len ▸ h₂) sum w hc
  have fm := quiet_formed (H := H) (l := l) rk hr (len ▸ h₂) sum w h1 h2
  have td := tidy_end hp hR hf pan ⟨hS, cS⟩ hQ h1 zero none' m (by dsimp only; rw [es]; exact tame) wide
  have all : AllPicked H key V l := fun i u hu => by
    obtain rfl : i = 0 := by
      have := td (V.coins l.coin) l i (fun x => nomatch (show some u = none from hu.symm.trans x))
      simpa [l, listAt] using this
    obtain rfl := hs _ _ hu
    exact ⟨x₀, 0, rfl, hu, rank⟩
  obtain ⟨x, u, j, ⟨px, pu, pj⟩, ps⟩ := sv.2 all 0 (by simp [listAt]) fun _ h => absurd h (Nat.not_lt_zero _)
  obtain rfl : x₀ = x := Option.some.inj px
  obtain rfl := hs _ _ pu
  obtain rfl : j = 0 := Option.some.inj (pj.symm.trans rank)
  obtain ⟨o, ho, -, -, fin⟩ := ps (by rw [quiet_chal (V := V) rk hr (len ▸ h₂) sum w]; exact pass _)
  obtain ⟨sg, val⟩ := fin (len ▸ fm)
  exact ⟨_, by rw [show e.1.2 = some o from ho]; exact sg, val, sv.1⟩

end MoulinTables.Run.Top
