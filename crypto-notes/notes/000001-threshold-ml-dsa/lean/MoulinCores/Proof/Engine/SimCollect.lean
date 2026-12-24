import MoulinCores.Proof.Engine.SimCollectDesks
import SeedEngine.Proof.Sharing

/-! # A signer takes a pass: both sides agree -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame
namespace Over.Collect
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}
variable {s : F.Home C C'} {f : (F.setting C C').Func} {c : F.Copy C C'} {T : Tab (ZV F C C')}
variable {j : p.Party} {m n : ℕ} {o : F.Order} {rid : F.Dg} {B : (F.setting C C').Record} {r : MoulinCores.Request p}
variable {out out' : (F.setting C C').Result} {y : (F.setting C C').Outs} {W : Desk F.rings} {V : Vault p} {yy : Name → p.Party → Vec 5 Fq}

/-- The weights of the honest signers sum to one. -/
theorem units (G : Given X) (o : F.Order) (y : (F.setting C C').Outs) (a : ℕ) : ∑ l ∈ p.signers o.crew \ C, (o.split y a).unit l = 1 := by
  obtain ⟨sh, zero, -⟩ := SeedEngine.Proof.fills _ _ F.short.pts _ (F.short.isSlot (F.nonceSlot a)) C'.1 1 0
  have fill (l) : F.short.pts.fill (F.short.slot (F.nonceSlot a)) C'.1 1 0 l = F.short.pts.phi (F.short.slot (F.nonceSlot a)) C'.1 (F.short.pts.x l) := by simp [Points.fill]
  have sz := G.profile.sizes
  have sum := SeedEngine.Proof.interpolates _ _ F.short.pts (F.short.slot (F.nonceSlot a)) (p.signers o.crew) _ _ _ (by rw [C'.2, sz.2.2]; omega)
    (let ⟨g, a, b, c⟩ := sh; ⟨g, a, b, fun l _ => c l trivial⟩)
  simp only [fill] at sum zero
  rw [← F.short.one, ← sum, map_sum]
  refine sum_subset sdiff_subset fun l hl hc => ?_
  have : l ∈ C'.1 := G.setting.within (by simpa [hl] using hc)
  show F.short.pr (_ * F.short.pts.phi (F.short.slot (F.nonceSlot a)) C'.1 (F.short.pts.x l)) = 0
  rw [zero l this]; simp

/-- The reply of the terms in a result is the named one. -/
theorem shown_terms (vs : ValuesShown) (G : Given X) (hs : Sound X key.2.1 f T) {name} (t : Takes s f name j m n o rid B r out y)
    {a : F.Index} (ha : o.Has .attempts a) : out.shown (.terms a) = B.named (.terms a) := by
  obtain ⟨rid', B', y', got, u₁, u₂, -, u⟩ := hs.passed j m out t.stand
  obtain rfl := (hs.first rid B o _ y t.at'.2.2.1 t.at'.2.2.2 t.first).2.2 rid' B' y' u₁ u₂
  obtain rfl : B = B' := Option.some.inj (t.at'.2.2.1.symm.trans u₁)
  have done := (hs.first rid' B o _ y t.at'.2.2.1 t.at'.2.2.2 t.first).1
  have req := prog_eq hs t.at'
  obtain ⟨o₁, e₁, -, -, -, -, fair, -⟩ := hs.request rid' B t.at'.2.2.1
  have fair := fair (f.streams B.req.prog rid')
  rw [req] at fair
  have role : (o.program' (X.layout o)).role (.terms a) = _ := if_pos ha
  have round : (o.program' (X.layout o)).round (.terms a) = o.sends := by
    have role' : o.role (X.layout o) (.terms a) = _ := if_pos ha
    simp only [Order.program', role']; rfl
  have deep : o.sends ≤ B.stage := le_trans (show _ ≤ Order.depth _ from (le_max_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (by simp only [Order.depth, ha.1]; exact le_max_right _ _)))) done.stage
  have run := (vs p F C C' X o key.2.1 (B.hand (f.streams B.req.prog rid')) (B.privs 0) B.named B.stage G (size_le hs t.at') fair).2.2.2 (.terms a)
    (by simp only [Program.Formed, role, not_false_eq_true])
  rw [round, if_pos ⟨Nat.succ_pos _, deep⟩] at run
  rw [u 0, (hs.result_fit valuesLoose G u₁ ..).1, ← run]
  simp only [Record.result, Record.run, req]
  show (o.program' (X.layout o)).showing _ _ _ (.terms a) = _
  simp only [Program.showing, Program.pub, role]
  rfl

theorem others_eq {t t' : F.Streams} {s₁} (l : Link C' o t s₁ t') {a : F.Index} (ha : o.Has .attempts a) (P : p.Party → Prop) (i : Place) :
    o.others (C' := C') t' P a i = o.others (C' := C') t P a i :=
  sum_congr rfl fun h hh => congrArg number (l.dither a h i ha (mem_filter.1 hh).2.1).symm

/-- The dealers in `C⁺` read known streams alone. -/
theorem agrees_dealt {t t' : F.Streams} (k : ∀ U, U ≠ C' → t U = t' U) (a e g) :
    Agrees (o.dealt (C' := C') t' a e) (o.dealt (C' := C') t a e) g := by
  unfold Agrees Order.dealt
  dsimp only
  split_ifs with few
  · refine ⟨rfl, fun d hd => ?_⟩
    have hd : o.dealer (a, g, d) ∈ C'.1 := (mem_filter.1 hd).2
    have same {β : Type} [AddCommMonoid β] (y : F.Sources × F.Values → β) : ∑ U : Sets p.Party p.f with o.dealer (a, g, d) ∉ U.1, y (t' U) =
        ∑ U : Sets p.Party p.f with o.dealer (a, g, d) ∉ U.1, y (t U) :=
      sum_congr rfl fun U hU => congrArg y (k U fun z => (mem_filter.1 hU).2 (z ▸ hd)).symm
    simp only [same (·.1.xi (a, g, d)), fun i => same (·.2 (.input (a, g, d) (.inl i)))]
  · exact ⟨rfl, fun _ _ => rfl⟩
theorem stands (R : Rel N X key ((s, f), T) ((c, W, V, yy), T)) (q : s.desk.book.requests[n]? = some r) (a : ℕ) :
    Stands s f c.name n r (c.standing n a) a := fun g n' o' rid' B' a' e A b => by
  have front : c.toFront = s.toFront := R.front
  obtain ⟨B₁, b₁, b₂⟩ := R.twin.record A.2.2.1
  have q' : c.desk.book.requests[n]? = some r := by rw [show c.desk = s.desk from congrArg (·.desk) front]; exact q
  have o₁ : c.orders[n']? = some o' := by rw [show c.orders = s.orders from congrArg (·.orders) front]; exact A.1
  have o₂ : c.name n' = some rid' := A.2.1
  have ent : c.entered (n', (a' : ℕ)) = o'.dealt (C' := C') (c.func.streams B'.req.prog rid') a' (some B'.named) := by
    simp only [Copy.entered, Copy.under, o₁, o₂, a'.2, dite_true, Fin.eta]
    rw [show c.func.records rid' = some B₁ from b₁, b₂.named, b₂.req]; rfl
  have := agrees_dealt (o := o') (R.twin.link rid' B' o' A.2.2.1 A.2.2.2 b).known a' (some B'.named) g
  rw [← ent] at this
  simp only [Agrees, Copy.standing, q', Option.map_some, Option.getD_some, e]
  exact ⟨this.1, fun d hd => (if_pos (this.1 ▸ hd)).trans (this.2 d hd)⟩

theorem law_pass (vs : ValuesShown) (G : Given X) (R : Rel N X key ((s, f), T) ((c, W, V, yy), T))
    (t : Takes s f c.name j m n o rid B r out y) (e : out.shown = out'.shown) :
    law (serveWire N key (c.pass j n out') (W, V, yy)) T = .pure (((), desk s j n o r y W (Order.sumOfCells · out'.shown),
      vaultAt W V n (count o) (Order.sumOfCells · out'.shown) (fun a i => o.others (C' := C') (c.func.streams B.req.prog rid) (fun _ => True) a i)
        (fun a => F.named (c.standing n a)) F.most, yy), T) := by
  have front : c.toFront = s.toFront := R.front
  have h := R.names; have d := R.desks; have hs := R.sound
  have done := (hs.first rid B o _ y t.at'.2.2.1 t.at'.2.2.2 t.first).1
  obtain ⟨B', b₁, b₂⟩ := R.twin.record t.at'.2.2.1
  obtain ⟨pk, hk⟩ := Option.ne_none_iff_exists'.1 (key_some h t.at')
  obtain ⟨e₁, e₂, e₃, -⟩ := h.request n o r t.at'.1 t.request
  have wb {β : Type} (g : Book p → β) : g W.book = g (graft s.desk.book W.book) := congrArg g d.book
  have hk' : W.book.key = some pk := (wb (·.key)).trans hk
  have hr' : W.book.requests[n]? = some r := (wb (·.requests[n]?)).trans t.request
  have last (J : F.Index → Vec 6 ℕ) (V : Vault p) := serve_pass (N := N) (key := key) (C' := C') (W := deskAt W n (count o) J F.most) (V := V)
    (y := yy) (j := j) (points := o.split y) (named := holds o s.named y) hk' hr' ⟨(wb (·.status j n)).trans t.joined,
      fun l hl => (wb (·.status l n)).trans_ne (busy G hs h t.at' done.born.1 (e₂ ▸ (mem_sdiff.1 hl).1) (mem_sdiff.1 hl).2),
      fun z => by rw [show (deskAt W n (count o) J F.most).book.spoiled = ∅ from (wb (·.spoiled)).trans h.plain.1] at z; exact z,
      fun z hz => (d.made z).2 ⟨o, rid, B, r, by rw [new_batch hz]; exact ⟨t.at', done.born, t.request, hz⟩⟩,
      fun a i hi => .inr ((new_rounded hs h t (n, i)).2 ⟨rfl, a, hi⟩), fun _ i _ => e₂ ▸ units G o y i⟩
  have o₁ : c.orders[n]? = some o := by rw [show c.orders = s.orders from congrArg (·.orders) front]; exact t.at'.1
  have o₂ : c.name n = some rid := t.at'.2.1
  have o₃ : c.named = s.named := congrArg (·.named) front
  have o₄ : (((c.func.records rid).bind (·.first)).map (·.2)).getD 0 = y := by
    rw [show c.func.records rid = some B' from b₁, Option.bind_some, ← b₂.first, t.first]; rfl
  have o₅ : c.under rid = c.func.streams B.req.prog rid := by
    rw [Copy.under, show c.func.records rid = some B' from b₁, b₂.req]; rfl
  simp only [Copy.pass, o₁, o₂, o₃]
  erw [o₄]
  split_ifs with a
  · have cnt : count o = o.size := if_pos a
    rw [serveWire_bind, law_bind, law_rounds (nm := fun a => F.named (c.standing n a)) o hk' hr' fun i hi _ => ⟨(d.started _).2 ⟨o, rid, B, t.at', done.born, a, hi⟩, ?_, fun l => ?_⟩,
      PMF.pure_bind, serveWire_bind, ← cnt, last]
    · rw [o₅]; rfl
    · ext l
      rw [d.entered, e₂, mem_sdiff]
      constructor
      · rintro ⟨o', rid', B'', u, -, -, v, w⟩
        obtain ⟨rfl, rfl, rfl⟩ := at_unique t.at' u
        obtain ⟨o₁, -, -, -, -, -, -, -, z⟩ := hs.request rid B t.at'.2.2.1
        exact ⟨v, (z l (((hs.given rid B o t.at'.2.2.1 t.at'.2.2.2 l).1 _ w).2.1)).1⟩
      · exact fun u => ⟨o, rid, B, t.at', a, hi, u.1, done.given l ((G.frame.roles o.crew).1 u.1) u.2 _ (Nat.succ_pos _)
          (.sends a)⟩
    · have g := done.grid i l ⟨a, hi⟩
      have q : Order.reply i out'.shown l = Order.reply i B.named l := by
        simp only [Order.reply, ← e, shown_terms vs G hs t ⟨a, hi⟩]
      have sz := G.frame.engine.1.sizes
      refine ⟨?_, Dvd.intro_left _ rfl⟩
      show Order.reply i out'.shown l * 2 ^ (p.r - p.r₂) < 2 ^ p.r
      rw [q, show 2 ^ p.r = 2 ^ p.r₂ * 2 ^ (p.r - p.r₂) by rw [← pow_add]; congr 1; omega]
      exact Nat.mul_lt_mul_of_pos_right g (by positivity)
  · have cnt : count o = 0 := if_neg a
    have w : W = deskAt W n (count o) (Order.sumOfCells · out'.shown) F.most := by simp [deskAt, Fresh, cnt]
    have v (υ nm) : vaultAt W V n (count o) (Order.sumOfCells · out'.shown) υ nm F.most = V := by simp [vaultAt, Fresh, cnt]
    rw [v]
    conv_lhs => rw [w]
    rw [serveWire_bind, last]; rfl
end Over.Collect
open Over Over.Collect

theorem simCollect (vs : ValuesShown) (vo : ValuesOut) : SimCollect := by
  intro p F C C' X N key x G hx
  rcases x with _ | _ | _ | _ | ⟨j, m⟩ | _ | _ | _ <;> try exact hx.elim
  refine agree_of fun s f c W V yy T R => ?_
  have front : c.toFront = s.toFront := R.front
  have idle : Coupled (Next₂ N X key) 1 0 (law (pure ((False : Prop), s, f)) T) (law (pure ((False : Prop), c, W, V, yy)) T) :=
    Coupled.pure ⟨rfl, R⟩
  have st := R.twin.stand j m
  simp only [lateLeft, Over.left, turnWith, Frame.turn, served, lateMove, starMove, Copy.move, front]
  rcases e : (s.runs j m).bind fun n => (s.desk.book.requests[n]?).map (n, ·) with _ | ⟨n, r⟩
  · exact idle
  obtain ⟨e₁, e₂⟩ : s.runs j m = some n ∧ s.desk.book.requests[n]? = some r := by
    obtain ⟨k, u, v⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨r', v, w⟩ := Option.map_eq_some_iff.1 v
    cases w; exact ⟨u, v⟩
  by_cases z : s.desk.book.status j n = .joined
  swap
  · simp only [if_neg z]
    cases c.func.stand j m <;> (try simp only [if_neg z]) <;> exact idle
  simp only [if_pos z, serveRuns_bind]
  erw [serveRuns_user]
  rcases a : f.stand j m with _ | _ | _ | _ | out <;> rcases b : c.func.stand j m with _ | _ | _ | _ | out' <;> rw [a, b] at st <;>
    simp only [user, a] <;> try first | exact idle | exact st.elim
  obtain ⟨o, rid, B, y, t⟩ := takes R.names e₁ e₂ z a
  have done := (R.sound.first rid B o _ y t.at'.2.2.1 t.at'.2.2.2 t.first).1
  have hJ (a) (ha : o.Has .attempts a) : Order.sumOfCells a out'.shown = Order.sumOfCells a B.named := by
    funext i; simp only [Order.sumOfCells, Order.reply, ← st.2, shown_terms vs G R.sound t ha]
  rw [if_pos z, serveWire_map, law_map _ (_ <$> _), law_map _ (serveWire ..), law_pass vs G R t st.2, PMF.pure_map, PMF.pure_map, ← st.1]
  exact Coupled.pure ⟨rfl, { R with
    tables := rfl, front := rfl, names := names R.sound R.names t, desks := desks R.sound R.names R.desks t hJ
    secrets := secrets vo G R.sound R.names R.desks R.secrets t hJ (fun a i ha =>
      congrArg _ (others_eq (R.twin.link rid B o t.at'.2.2.1 t.at'.2.2.2 done.born) ha _ i)) (stands R t.request) }⟩

end MoulinCores.Run
