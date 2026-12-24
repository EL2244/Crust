import KeyMoves.Bytes.Proof.PlanMove

/-! # The parts of a move, joined -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {α β : Type}
namespace Case
variable {X : Case F} {C : Picks (On T)} {i : Bool} {x : Act (On T)}

theorem Says.step {b e tr} {z : Held T} {p : Tr F α} {Q} (h : X.Says C i b z.1.1 e p Q) (mu : X.Mute C i p) (a : X.At C i b (e, z) tr) {f : α → Tr F β}
    (n : X.Notes (X.reply C i (p >>= f) (e, z)).2.1) :
    ∃ c e', X.reply C i (p >>= f) (e, z) = X.reply C i (f c) (e', z) ∧ X.At C i b (e', z) tr ∧ e.book ≤ e'.book ∧ Q c e' := by
  rw [reply_bind] at n ⊢
  obtain ⟨_, a', -, l, q⟩ := h (e, z) tr a (.refl _) le_rfl (reply_notes _ _ n)
  have := mu.out (e, z)
  generalize X.reply C i p (e, z) = r at *
  obtain ⟨c, e', z'⟩ := r
  cases this
  exact ⟨c, e', rfl, ⟨a'.pub, a.trace⟩, l.le, q⟩
/-- The relation after an act that was taken. -/
theorem Base.after {k k₁ u v s s' tr y S a c s₂ tr₂} (b : X.Base C k u s s' tr) (w : X.Wf v) (f : X.Fine v.book) (g : X.Grows (fun σ => X.Calm s' tr σ ∨ S c σ) u v)
    (p : X.Post C i u s' tr y S v a c) (t : Trace X.G.D (X.G.picks C) k₁ (s₂ :: tr₂)) (sub : c.2 :: s' :: tr <:+ s₂ :: tr₂) (o : Over c.2 s₂) :
    X.Base C k₁ v a.2.2 s₂ tr₂ := by
  have sub' : s' :: tr <:+ s₂ :: tr₂ := (List.suffix_cons _ _).trans sub
  have up := t.before (sub'.subset List.mem_cons_self)
  have up₁ := (t.suffix sub nofun).before (s := s') (by simp)
  have up₂ := t.before (sub.subset List.mem_cons_self)
  have same : s₂.bound = c.2.bound ∧ s₂.logs.sigs = c.2.logs.sigs := by rw [o.1]; exact ⟨rfl, rfl⟩
  refine ⟨w, f.toGood, b.zero, o.1 ▸ p.rel.logs _, fun z => ⟨fun m => ?_, fun m => p.sealed z (same.1 ▸ m)⟩, fun z m => ?_, fun σ m => ?_, ?_, t⟩
  · rcases g.sealed z m with m | ⟨-, m' | m'⟩
    · exact up.bound.subset ((b.sealed z).1 m)
    · exact (m'.2.2 _ rfl).elim
    · obtain ⟨z', hz, e⟩ := List.mem_map.1 (p.sound _ m')
      rw [same.1, ← (f.sealed z m).2 z' (p.sealed z' hz) e]; exact hz
  · rcases mem_signs (p.signed ▸ m) with m | ⟨n, m, e⟩
    · exact (b.sigs z m).imp fun _ h => ⟨up.sigs h.1, h.2.up g.le⟩
    · obtain ⟨w', rfl, has⟩ := p.sigs _ m
      exact ⟨_, same.2 ▸ List.mem_of_mem_drop m, by rw [e, dig_H]; exact stays_name has f.toFit⟩
  · rcases g.new σ m with m | m | m
    exacts [(b.sound σ m).later t sub', m.1.later t sub', (p.sound σ m).later t sub]
  · rcases p.linked with n | l
    · exact b.linked.later b.sound up g fun k c => c.elim (fun c => c.2.1 trivial) (n k)
    · rw [o.1]; exact { l with }

theorem mute_signs (l signed) : X.Mute C i (Tr.signs X.G l signed) := by
  induction l generalizing signed with
  | nil => exact .pure _
  | cons y l ih =>
    refine .bind ?_ fun _ => (Mute.read _).bind fun _ => (ih _).bind fun _ => .pure _
    unfold Tr.digest; cases X.G.word y.2; exacts [.pure _, .get _]
theorem MidOk.move (h : X.MidOk C i x) (hb : Tr.barred x = false) (ev) : X.MoveOk C i (.act x ev) := by
  rintro ⟨⟨⟨s, m⟩, k⟩, u⟩ ⟨⟨vs, sv⟩, e, ⟨s', m'⟩, k'⟩ inv
  obtain rfl : vs = s'.veil := inv.view
  obtain rfl : k' = k := inv.keys
  by_cases w : Wire x
  swap
  · simp only [onBytes, onTable, toldB, told, Tr.move, world, w, false_and, if_false, lift, via_pure, serve_pure, map_pure, solve_pure]
    exact fun _ _ => ⟨trivial, inv⟩
  rw [told_act w, (mid_handed ..).1, onTable, solve_map]
  show (fun q => X.Notes q.2.1 → _ → _ = q.1.1 ∧ X.Inv C i _ (q.1.2, q.2)) (X.reply C i (Tr.move X.G (.act x ev) ⟨s'.veil, sv⟩) (e, (s', m'), k'))
  intro notes good
  dsimp only at notes good ⊢
  obtain ⟨tr, base⟩ : ∃ tr, ∀ k, Agree s'.births (if i then 0 else k') k → X.Base C k u s s' tr := inv.base
  have b := base _ fun _ _ => rfl
  have a₀ : X.At C i u.book (e, (s', m'), k') tr := ⟨inv.pub, fun k c => (base k c).trace⟩
  rw [Tr.move, if_pos ⟨w, hb⟩] at notes ⊢
  obtain ⟨b₀, e₁, q, a₁, l₁, rfl, nt⟩ := (Says.note b.fine).step (.note ..) a₀ notes
  rw [q] at notes ⊢; clear q
  obtain ⟨o, P, A, M, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h k' u s s' m m' tr _ ev ⟨b, inv.mode, nt.kept, nt.le, a₁.pub.open, w⟩ inv.named
  obtain ⟨n, hA, ready⟩ := ahead_next b.wf (good.down (run_le (u := { X.ahead s x u with mode := modeOf X.G s x (X.ahead s x u).book })
    (run_le (run_le b.wf.fit.got _).1 _).1 _).2) h1 h2 h5
  generalize X.ahead s x u = u₁ at *
  have pr {e' : Desk F} (l : e.book ≤ e'.book) (σ) (c : u.book.Has σ) (d : Prompt σ) : e'.book.Has σ := (inv.prompt σ c d).up l
  have b₁ := b.grow n.toGrows n.wf n.fine n.signed (fun σ c => c.elim Calm.fits (h4 σ)) (.inl (by rw [inv.mode]))
  have a₂ : X.At C i u₁.book (e₁, (s', m'), k') tr := ⟨a₁.pub.up n.le, a₁.trace⟩
  obtain ⟨_, e₂, q, a₃, l₂, rfl⟩ := (h3 _ e₁ ⟨s'.veil, sv⟩ rfl n.le n.fine (pr l₁)).step (Mute.parts _ ev x _ (.tag .common .none)).1 a₂ notes
  rw [q, List.take_of_length_le h2] at notes ⊢; clear q
  have sg : sv = u₁.signed := inv.signed.trans n.signed.symm
  obtain ⟨_, e₃, q, a₄, l₃, rfl, proved⟩ := (Says.passes_all (v := ⟨s'.veil, sv⟩) n.fine rfl ready (sg ▸ b₁.sigs)).step (.mapM _ fun y => (Mute.parts _ ev x x y).2.1) a₃ notes
  rw [q] at notes ⊢; clear q
  obtain ⟨y', e₄, q, a₅, l₄, hM, pads⟩ := (h6 _ e₃ ⟨s'.veil, sv⟩ rfl n.le n.fine hA (pr (by order))).step (Mute.parts _ ev x _ (.tag .common .none)).2.2 a₄ notes
  rw [q] at notes ⊢; clear q
  have pr₁ (σ) (c : u₁.book.Has σ) (d : Prompt σ) : e₄.book.Has σ :=
    (n.new σ c).elim (fun c => pr (by order) σ c d) fun c' => c'.elim (fun c' => (c'.2.1 d).elim) fun c' => pads σ c' c d
  obtain ⟨S, d⟩ := h8 { u₁ with mode := modeOf X.G s x u₁.book } y' e₄ (b₁.moded _) n.le rfl hA hM a₅.pub fun c y m => proved y m (sg ▸ c y m) e₄ l₄ a₅.pub
  obtain ⟨w₂, res⟩ := d (b₁.moded _).wf good
  generalize X.run _ _ = r at *
  obtain ⟨r, u₂⟩ := r
  have f₂ : X.Fine u₂.book := ⟨good, w₂.fit⟩
  have refused (hr : r = none) (g : X.Grows (X.Calm s' tr) { u₁ with mode := modeOf X.G s x u₁.book } u₂ ∧ u₂.signed = u₁.signed) (nt : X.Notes e₄) :
      X.Inv C i (((s, m), k'), { u₂ with mode := {} }) (⟨s'.veil, sv⟩, e₄, (s', m'), k') :=
    ⟨⟨tr, fun k c => { ((b₁.moded _).next ⟨g.1, w₂, f₂, g.2⟩).moded _ with trace := (base k c).trace }⟩, rfl, inv.named.up f₂ (n.le.trans g.1.le), rfl,
      a₅.pub.up g.1.le, fun σ c d => (g.1.new σ c).elim (fun c => pr₁ σ c d) fun c => (c.2.1 d).elim, nt, rfl, sg.trans g.2.symm⟩
  have test : (((o.getD []).map fun n => decide (X.Pass sv ev n)).all id = true ∧ ¬ Tr.Capped (F := F) s'.veil (e₁.book.act X.G s'.veil x)) ↔
      (∀ n ∈ o.getD [], X.Pass u₁.signed ev n) ∧ ¬ Tr.Capped (F := F) s'.veil (e₁.book.act X.G s'.veil x) := by simp [sg]
  by_cases ok : (∀ n ∈ o.getD [], X.Pass u₁.signed ev n) ∧ ¬ Tr.Capped (F := F) s'.veil (e₁.book.act X.G s'.veil x)
  swap
  · rw [if_neg ok] at res; rw [if_neg (mt test.1 ok)] at notes ⊢
    rcases r with _ | a
    exacts [⟨rfl, refused rfl res notes⟩, res.elim]
  rw [if_pos ok] at res; rw [if_pos (test.2 ok), reply_bind, reply_act, (mid_handed (F := F) _ ev _).2] at notes ⊢
  rcases c : val X.t (midT (X.G.picks C) i X.G.D k' y' (s', m')) with _ | c' <;> rw [c] at res notes <;> rcases r with _ | a
  · exact ⟨rfl, refused rfl res notes⟩
  · exact res.elim
  · exact res.elim
  obtain ⟨g, p, nm, moved⟩ := res
  obtain ⟨l, out, form⟩ := p.form
  have t₁ : ∀ k, Agree c'.2.1.births (if i then 0 else y'.handed k') k → Trace X.G.D (X.G.picks C) k (c'.2.1 :: s' :: tr) :=
    moved.elim (fun c k a => by rw [c.1, c.2] at a; rw [c.1]; exact .stay (a₀.trace k a)) (trace_step a₀.trace)
  have a₆ : X.At C i u₂.book (e₄, c'.2, y'.handed k') (s' :: tr) := ⟨(a₅.pub.up g.le).later ((t₁ _ fun _ _ => rfl).before (by simp)), t₁⟩
  dsimp only at notes ⊢
  rw [reply_bind] at notes ⊢
  obtain ⟨tr₂, a₇, sub, lt, rfl, told⟩ := form e₄ pr₁ _ _ a₆ (.refl _) le_rfl (reply_notes _ _ notes)
  generalize X.reply C i (Tr.form ..) _ = r at *
  obtain ⟨l, e₅, z⟩ := r
  dsimp only at notes a₇ sub lt told out ⊢
  obtain ⟨_, e₆, q, a₈, l₆, rfl⟩ := (Says.signs (l := c'.2.1.veil.logs.sigs.drop s'.veil.logs.sigs.length) f₂ p.sigs).step (mute_signs ..) a₇ notes
  rw [q, reply_bind, reply_look] at notes ⊢
  have hk : z.2 = x.handed k' := lt.keys.trans (by rw [h7 _ _ _ hM])
  have out : a.2.1 = _ := out
  refine ⟨by simp only [Option.map_some, show a.1 = c'.1 from p.vals, out, sg]; rfl, ⟨tr₂, fun k c => ?_⟩, rfl, ?_, hk, a₈.pub, fun σ c d => ?_, notes, rfl, ?_⟩
  · exact (Base.after (b₁.moded _) w₂ f₂ g p (a₈.trace k c) sub lt.shows).moded _
  · exact lt.named ▸ nm f₂ g.le
  · refine Book.Has.up ?_ l₆
    rcases g.new σ c with c | c' | c'
    exacts [(pr₁ σ c d).up lt.le, (c'.2.1 d).elim, told σ c' c d]
  · exact (by rw [sg]; exact p.signed.symm)
theorem moveOk_act (hb : Tr.barred x = false) (h : X.StepOk C i x) (h' : i = true → readsKey x = true → X.ReadOk C x) (ev) : X.MoveOk C i (.act x ev) := by
  refine MidOk.move ?_ hb ev
  by_cases c : i = false ∨ readsKey x = false
  · exact h.mid c
  · simp only [not_or, Bool.not_eq_false] at c
    obtain ⟨rfl, c⟩ := c
    exact (h' rfl c).mid c
end Case

end KeyMoves.Bytes
