import Graupel.Keygen.Joins.Proof.Wire.Hosts
import Graupel.Keygen.Links.Proof.Sim.Pad
import Graupel.Keygen.Links.Proof.Sim.Vow
import Graupel.Keygen.Links.Proof.Sim.Deal
import Graupel.Keygen.Links.Proof.Sim.Stores
/-! # The message of each round, and the store -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open MoulinUnaided (shareBits)
open Whole.Order (update_twice)
open Deal
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {v : Early} {W : World Λ} {i : Party} {κ : ℕ} {a : Seat Λ} {w : View} {m : Mid Λ}
  {loads : Table → Prop} {α : Type} {F : After Λ.Hist α}

/-! ## Padded messages -/
variable (N C F) in
def restIdeal (b : Seat Λ) (κ : ℕ) (y : Whole.Message) (t : Tables Λ) (u : Padded) : Moves F (Message × Seat Λ × Tables Λ) :=
  let z : Message := { padded := used κ (y.padded + u + t.sides N C b.me κ b.hist), shown := y.shown, list := y.list }
  let t' := { t with said := update t.said κ (update (t.said κ) b.me (t.names b.me, b.hist)) }
  if κ = 28 then (fun r => ({ z with tags := r.1 }, { b with round := κ }, r.2)) <$> running C F (b.tagsTo N .weights) t'
  else pure (z, { b with round := κ }, t')
theorem dress_pad (p : PadRound κ) (b : Seat Λ) (y : Whole.Message) (t : Tables Λ) : dress T N C F b κ y t =
    (if t.Split N C b.me κ b.hist then sample (unif Padded) else pure 0) >>= restIdeal N C F b κ y t := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl : κ = 23 ∨ κ = 25 ∨ κ = 26 ∨ κ = 27 ∨ κ = 28 ∨ κ = 29 := by unfold PadRound at p; omega
  all_goals
    unfold restIdeal
    simp only [dress]
    split_ifs <;> rfl
/-- **The padded messages.** -/
theorem speaks_pad (κ : ℕ) (p : PadRound κ) : Speaks κ := by
  intro Λ T N C loads α F v W i a w m n g _ c r d _
  have q := p; unfold PadRound at q
  obtain rfl := r.me
  have e : ∀ (x : Prop) [Decidable x] (s : Played F × Answers), lawWith (game T N C loads F)
      (if x then sample (unif Padded) else pure 0) s = (if x then unif Padded else .pure 0).map (·, s) := fun x _ s => by
    split_ifs
    exacts [rfl, by rw [PMF.pure_map]; rfl]
  have := (pad_stage c r p d).bind (S := Said T N C F v W a.me n g) (f := fun y => lawWith (lower N C v) (restReal T N a κ y.1) y.2)
    (g := fun z => lawWith (game T N C loads F)
      (restIdeal N C F a.face κ ((W.noted T N C a.me κ a).send T N C a.me κ w z.1).1 W.m.t.bare z.2)
      ((n, ((W.noted T N C a.me κ a).send T N C a.me κ w z.1).2, g), W.o)) ?_
  · rw [speak_pad p, r.share c (by omega)]
    simp only [dress_pad p, lawWith_seq, e, PMF.bind_bind, PMF.bind_map, comp_def] at this ⊢
    exact this
  rintro ⟨x, o, m'⟩ - ⟨u, u'⟩ - ⟨ex, eo, et, k⟩
  dsimp only at ex eo et k ⊢
  simp only [restReal, restIdeal, show a.face.me = a.me from rfl, show a.face.hist = a.hist from rfl,
    show W.m.t.bare.names a.me = W.m.t.names a.me from rfl]
  rw [← et, Order.send_padded, r.body c p _ u, ← ex, eo]
  split_ifs with h
  · subst h
    rw [lawWith_map, lawWith_map]
    refine Exact.map (Exact.imp (tags_tied (loads := loads) (F := F) k a .weights ((update_twice ..).trans (if_pos ⟨rfl, rfl⟩)) _) ?_)
    rintro y - _ - ⟨rfl, o, k'⟩
    exact ⟨rfl, rfl, o, _, _, rfl, k'⟩
  · exact .pure ⟨rfl, rfl, rfl, _, _, rfl, k⟩

/-! ## Commitments and openings -/
section
variable (y : Whole.Message) (t : Tables Λ)
theorem dress_vow : dress T N C F a.face 30 y t = sample (unif Vow) >>= fun c =>
    (fun r => ({ vow := c, tags := r.1 }, { a.face with round := 30, vow := c }, r.2)) <$> running C F (a.tagsTo N (.vow c)) t := rfl
theorem dress_opening : dress T N C F a.face 31 y t = sample (unif Digest) >>= fun z =>
    (fun r => ({ opening := z, tags := r.1 }, { a.face with round := 31, opening := z }, r.2)) <$>
      running C F (a.tagsTo N (.opening z)) { t with com := (update t.com (Λ.sid a.hist.1, a.me, z)
        (a.vow.1, a.vow.2 - shareBits (y.padded + t.sides N C a.me 31 a.hist.back).2.2.2)) } := rfl
end
/-- **The commitments.** -/
theorem speaks_vow : Speaks 30 := by
  intro Λ T N C loads α F v W i a w m n g _ c r _ e
  obtain rfl := e (by omega)
  obtain rfl := r.me
  have rr := r.round
  refine .right fun u _ => ?_
  rw [speak_vow, dress_vow, r.share c (by omega), lawWith_seq, lawWith_sample_seq, lower_prim, Mid.answer]
  simp only [(((c.now a.me).vowed (by omega)).1 (by omega) :), Mid.fix_new _ _ r.mem ((c.now a.me).unfixed 31 (r.fresh c le_rfl)).1,
    PMF.bind_map, PMF.bind_bind, comp_def, lawWith_map]
  refine .left fun z hz => .same fun y _ => ?_
  have k := c.send (u := u) r (r.vowed c y hz)
  have et : W.m.t.bare = (W.m.fixedAt a.me 31 a.hist (W.s.share T a.me w 31) z).t.bare := by
    simp only [Tables.bare, Mid.fixedAt, update_idem]
  rw [et]
  refine Exact.map (Exact.imp (tags_tied (loads := loads) (F := F) k a (.vow y)
    ⟨(update_twice ..).trans (if_pos ⟨rfl, rfl⟩), by simp only [World.sends, update_self]⟩ _) ?_)
  rintro y - _ - ⟨rfl, o, k'⟩
  exact ⟨rfl, rfl, o, _, _, rfl, k'⟩

/-- **The openings.** -/
theorem speaks_opening : Speaks 31 := by
  intro Λ T N C loads α F v W i a w m n g _ c r _ e
  obtain rfl := e (by omega)
  obtain rfl := r.me
  have rr := r.round
  obtain ⟨-, -, -, f⟩ := r.fixed c
  have more : W.m.more 31 a.me = 0 := by
    rcases ((c.sent _ _ _ ((r.vows rfl).2 _ r.mem).1).vow rfl).2.2 with e | ⟨k, hk, h, e, n⟩
    · exact e
    · exact absurd (Option.some.inj (e.symm.trans ((r.vows rfl).2 k hk).1)) n
  have vowed := ((c.now a.me).vowed (by omega)).2 (by omega)
  rw [← r.hist.1 (by omega), ← r.kept.1] at vowed
  rw [speak_opening, lawWith_seq, lower_prim, Mid.answer]
  simp only [dress_opening, vowed, Mid.reveal_new r.mem (f _ r.mem) ((c.now a.me).unsent 31 (r.fresh c le_rfl)).2, more, add_zero, lawWith_sample_seq,
    PMF.bind_map, PMF.bind_bind, comp_def, lawWith_map, Order.send_padded]
  refine Exact.bind (last_tie (World.padded_free (a := a) (w := w) c (.inr rfl)) fun l => World.padded_last r.mem (r.opens c l)) ?_
  rintro x - u - e
  refine .same fun y _ => ?_
  have k := c.send (u := u) r (c.opened _ y (some (Λ.sid a.hist.1, a.vow, W.m.t.sides N C a.me 31 a.hist.back, some y)))
  rw [e] at k ⊢
  refine Exact.map (Exact.imp (tags_tied (loads := loads) (F := F) k a (.opening y)
    ⟨(update_twice ..).trans (if_pos ⟨rfl, rfl⟩), by simp only [World.sends, update_self]⟩ _) ?_)
  rintro y - _ - ⟨rfl, o, k'⟩
  exact ⟨rfl, rfl, o, _, _, rfl, k'⟩

/-! ## Dealt points -/
theorem speaks_deal : Speaks 24 := by
  intro Λ T N C loads α F v W i a w m n g _ c r _ hm
  obtain rfl := hm (by omega)
  obtain rfl := r.me
  obtain rfl := r.view.1 (by omega)
  have fresh : ¬ (W.log a.me 24).isSome := by rw [r.fresh c le_rfl]; exact Bool.false_ne_true
  refine .of_support fun y hy y' hy' => ?_
  obtain ⟨u, -, hy'⟩ := (PMF.mem_support_bind_iff ..).1 hy'
  obtain rfl := mem_lawWith_pure.1 hy'
  have close : ∀ {z : Message} {f p m'}, W.Spoke T N C v a.me 24 a a.view (Order.padded T N C (W.noted T N C a.me 24 a) a.me 24 a.view u)
      { a with round := 24, draw := f, points := p } m' → m'.t = W.m.t → ∀ z', z = z' →
      Said T N C F v W a.me n g ((z, { a with round := 24, draw := f, points := p }), W.o, m')
        ((z', { a.face with round := 24 }, W.m.t.bare), (n, ((W.noted T N C a.me 24 a).send T N C a.me 24 a.view u).2, g), W.o) :=
    fun s t _ e => ⟨e, by rw [← t]; rfl, rfl, _, _, rfl, c.send r s⟩
  by_cases hi : a.me.val < T
  swap
  · have e : a.speak T N 24 = pure ({}, { a with round := 24 }) := if_neg hi
    rw [e, mem_lawWith_pure] at hy
    subst hy
    refine close (spoke_deal c (.refl ..) a.draw a.points (absurd · hi) (by rw [r.points, if_pos le_rfl, if_neg hi])
      (absurd · hi)) rfl _ ?_
    have s : ((W.noted T N C a.me 24 a).send T N C a.me 24 a.view u).1.rows = 0 := by
      simp only [Run.send, hi, and_false, if_false, Nat.reduceEqDiff]
    rw [s]
    refine congrArg (fun z => ({ sealed := z } : Message)) (funext fun j => (if_neg fun q => hi q.1).symm)
  have e : a.speak T N 24 = (do
      let f : Draw := { a.draw with e := errors (← prim (.errors a.me a.hist)) }
      let deal := through T N a.me f.dealt (← among (· ∈ follows T N a.me) fun j => prim (.point a.me j true a.hist))
      let c ← among (fun j => Peer N a.me j ∧ j ∉ follows T N a.me) fun j => prim (.encrypt a.me j a.hist (deal j))
      pure ({ rows := f.rows a.view.table, sealed := c }, { a with round := 24, draw := f, points := deal a.me })) := if_pos hi
  have unread := unread c fresh
  have unused := unused c fresh
  rw [e] at hy
  obtain ⟨y₁, h₁, hy⟩ := mem_lawWith_seq.1 hy
  obtain ⟨m₁, e₁, d₁, k₁, u₁⟩ : ∃ m₁, W.m.draw v ⟨.inr (.errors a.hist.1 a.me a.hist), some ⟨.errors a.me, .refl _⟩⟩ =
      .pure (v (.errors a.me), m₁) ∧ Mid.Drew a.me 24 W.m m₁ ∧ (∀ x, m₁.read (.inl x) = W.m.read (.inl x)) ∧
      ∀ x, x ≠ .errors a.me → m₁.used x = W.m.used x := by
    have q : ReadAt (Λ := Λ) a.me 24 (.inr (.errors a.hist.1 a.me a.hist)) := ⟨rfl, rfl⟩
    exact ⟨_, Mid.draw_new (unread _ q) (unused (.errors a.me) ⟨rfl, rfl⟩), Mid.drew_new (unread _ q) q ⟨rfl, rfl⟩,
      fun x => by simp, fun x h => update_of_ne h ..⟩
  rw [lower_errors, e₁, PMF.pure_map, PMF.mem_support_pure_iff] at h₁
  subst h₁
  have t₁ : m₁.t = W.m.t := by rw [d₁.rest]
  obtain ⟨⟨st, o₂, m₂⟩, h₂, hy⟩ := mem_lawWith_seq.1 hy
  have x₂ := planted_loop (κ := 24) (fun j => (a.me, j, .point a.hist.1 a.hist)) (.stream a.me) (fun _ => .refl _)
    (fun _ y => y.2.1) (fun _ _ e => congrArg (·.2.1) e) (fun _ _ e => by cases e; rfl) (fun j o m => lower_give ..)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) (fun j => ⟨(k₁ _).trans (unread _ ⟨rfl, rfl⟩),
      fun q => unused (.stream a.me j) ⟨rfl, rfl⟩ ((u₁ (.stream _ _) (by simp)).mp q)⟩) _ h₂
  dsimp only at x₂
  obtain ⟨rfl, d₂, k₂, u₂, v₂⟩ := x₂
  have t₂ : m₂.t = W.m.t := by rw [d₂.rest]; exact t₁
  rw [t₁] at v₂
  have draw : ({ a.draw with e := errors (v (.errors a.me)).2.1 } : Draw) = drawOf v a.me := by rw [r.draw hi, if_pos le_rfl]; rfl
  have deal : through T N a.me (drawOf v a.me).dealt st = (W.noted T N C a.me 24 a).dealing T N C a.me := by
    funext x
    rw [Run.dealing, show (W.noted T N C a.me 24 a).draws = drawOf v from c.first.1]
    refine congrFun (through_congr _ fun j hj => ((v₂ j).1.trans (if_pos hj)).trans ?_) x
    split_ifs
    · rw [World.noted]; dsimp only; rw [if_pos rfl, update_self]
    · exact (congrFun₂ c.first.2.1 a.me j).symm
  dsimp only at hy
  rw [draw, deal] at hy
  obtain ⟨⟨sl, o₃, m₃⟩, h₃, hy⟩ := mem_lawWith_seq.1 hy
  have x₃ := planted_loop (κ := 24) (fun j => (a.me, j, .encrypt a.hist.1 a.hist)) (.sealed a.me)
    (fun j => less ((W.noted T N C a.me 24 a).dealing T N C a.me j)) (fun j y => (W.noted T N C a.me 24 a).dealing T N C a.me j + y.2.1)
    (fun _ _ e => congrArg (·.2.1) e) (fun _ _ e => by cases e; rfl) (fun j o m => lower_encrypt ..)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
    (fun j => ⟨(k₂ _ fun _ h => by simp [Tables.at] at h).trans ((k₁ _).trans (unread _ ⟨rfl, rfl⟩)),
      fun q => unused (.sealed a.me j) ⟨rfl, rfl⟩ ((u₁ (.sealed _ _) (by simp)).mp ((u₂ (.sealed _ _) (by simp)).mp q))⟩) _ h₃
  dsimp only at x₃
  obtain ⟨rfl, d₃, -, -, v₃⟩ := x₃
  obtain rfl := mem_lawWith_pure.1 hy
  rw [t₂] at v₃
  refine close (spoke_deal c ((d₁.trans d₂).trans d₃) _ _ (fun _ => rfl) (if_pos hi).symm fun _ k hk => ?_)
    (by rw [d₃.rest]; exact t₂) _ ?_
  · obtain ⟨ne, hk⟩ := mem_erase.1 hk
    obtain ⟨lt, hc⟩ := mem_honest.1 hk
    split_ifs with q
    · exact d₃.read _ _ ((v₂ k).2 q hc)
    · exact (v₃ k).2 ⟨⟨lt, ne⟩, q⟩ hc
  have s : ((W.noted T N C a.me 24 a).send T N C a.me 24 a.view u).1 =
      { padded := Order.padded T N C (W.noted T N C a.me 24 a) a.me 24 a.view u, rows := (W.s.draws a.me).rows a.view.table
        points := fun c => if c ∈ C ∧ c.val < N ∧ c ∉ follows T N a.me then (W.noted T N C a.me 24 a).dealing T N C a.me c else 0 } :=
    if_pos ⟨rfl, hi⟩
  rw [s, c.first.1]
  refine congrArg (fun z => ({ rows := _, sealed := z } : Message)) (funext fun j => (v₃ j).1.trans ?_)
  by_cases q : Peer N a.me j ∧ j ∉ follows T N a.me
  · refine (if_pos q).trans (Eq.trans ?_ (if_pos ⟨hi, q⟩).symm)
    by_cases hj : j ∈ C
    · rw [if_pos hj, if_pos hj]; dsimp only; rw [if_pos ⟨hj, q.1.1, q.2⟩]; rfl
    · rw [if_neg hj, if_neg hj]
      exact (add_sub_cancel _ (v (.sealed a.me j)).2.1).trans (congrFun₂ c.first.2.2.2 a.me j).symm
  · exact (if_neg q).trans (if_neg fun z => q z.2).symm

/-! ## The store -/
theorem stores : Storing := by
  intro Λ T N C loads α F v W i r sealed b u c hi last heard zero faces a s
  have n := c.now i
  have me : a.me = i := n.me
  unfold Seat.store
  rw [lawWith_seq]
  refine .left fun x hx => ?_
  rw [me] at hx
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ := stored_keys _ _ _ _ (fun j p q => c.open' last heard p q hi) x hx
  obtain ⟨y, o, m⟩ := x
  dsimp only at x₁ x₂ x₃ x₄ x₅ x₆ ⊢
  subst x₁ x₅
  have new : ∀ z, m.read (.inr (.coinKey a.me a.hist z)) = none := fun z =>
    (x₃ _).trans (by_contra fun q => by have : (W.a a.me).round = 32 := c.due _ q; rw [me] at this; omega)
  have free : ¬ m.used (.coin a.me) := fun q => by
    rw [me, x₄] at q; have : (W.a i).round = 32 := c.spent _ q; omega
  rw [lawWith_seq, lower_prim, Mid.answer, Mid.draw_new (new _) free, PMF.pure_map, PMF.pure_map, PMF.pure_bind, lawWith_seq]
  have d := fun z y => x₂.trans (Mid.drew_new (y := y) (n := .coin a.me) (new z) ⟨me, rfl⟩ ⟨me, rfl⟩)
  have c' := fun z y => c.store (sealed := sealed) hi last heard zero faces (d z y) fun j p q =>
    (Mid.drew_new (i := i) (κ := 32) (y := y) (n := .coin a.me) (new z) ⟨me, rfl⟩ ⟨me, rfl⟩).read _ _ (x₆ j p q)
  have et : m.t = W.m.t := congrArg (·.t) x₂.rest
  have tied := fun z y => tags_tied (loads := loads) (F := F) (c' z y) a (.stored a.group)
    (me ▸ c.logged (j := i) (ι := 23) (by omega) (by omega) (by omega)) u
  rw [← PMF.bind_pure (lawWith (game T N C loads F) _ u), ← et]
  refine (tied _ _).bind fun p _ p' _ ⟨q₁, q₂, q₃⟩ => .pure ⟨by rw [q₁], by rw [q₁], by rw [q₁], q₂, ?_, et ▸ q₃⟩
  obtain ⟨⟨k, k₁, k₂⟩, k₃⟩ := (c' 0 (v (.coin i))).full _ rfl
  obtain ⟨κ, view⟩ := (c.view (by omega) (by omega)).2.2 last
  have group := k₂.trans ((c' 0 (v (.coin i))).group k₁ (k := i) (by dsimp only; rw [update_self]))
  dsimp only at group k₃
  rw [update_self] at group
  have points : a.points = W.s.points T N C i := by
    have := n.points (by omega) (by omega); rwa [if_neg (by omega), if_neg (by omega)] at this
  rw [view, et, inside, Run.secrets]
  dsimp only
  rw [Secrets.mk.injEq]
  refine ⟨me, rfl, rfl, rfl, group.symm, by rw [points]; rfl, funext fun j => ?_⟩
  have keys : s.keys = keyOf v := c.first.2.2.1
  obtain ⟨lt, good⟩ := mem_honest.1 hi
  rw [me, keys, keyOf]
  by_cases e : j = i
  · rw [e, update_self, if_pos lt, if_neg good, min_self, max_self, if_pos rfl]; rfl
  rw [update_of_ne e, keyFor]
  refine if_ctx_congr (and_iff_left e) (fun _ => if_ctx_congr Iff.rfl (fun q => ?_) fun _ => (if_neg fun q => e ?_).symm) fun _ => rfl
  · have := k₃ i hi j q
    rw [update_self, et] at this; exact this.symm
  · exact (inf_eq_sup.1 q).symm
theorem speaks (κ : ℕ) (l : 23 ≤ κ) (l' : κ ≤ 31) : Speaks κ := by
  by_cases a : κ = 24
  · exact a ▸ speaks_deal
  by_cases b : κ = 30
  · exact b ▸ speaks_vow
  by_cases c : κ = 31
  · exact c ▸ speaks_opening
  exact speaks_pad κ (by unfold PadRound; omega)
end Graupel.Keygen.Links.Joins
