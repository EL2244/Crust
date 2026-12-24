import Glaze.Game.Quantum.Proof.Pool.TiedCalls
/-! # Step 7 of a pool, with the step that takes the tag -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (coin sec toss oracle mid pooling)
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ} {Qa Qs Qr : ℕ}
  {i : Party Γ.ρ} {run : ℕ} {id : B32} {d : τ}

/-- What the step that takes the tag `t` says, and the state after it. -/
def readied (o : Hybrid.Own Γ) (id : B32) (t : Option Dig) : Said Γ × Hybrid.Own Γ := (o.1.pools id).elim (.refused, o) fun p =>
  if p.tag = none ∧ t ≠ none then (.done, { o.1 with pools := update o.1.pools id (some { p with tag := t }) }, o.2) else (.refused, o)
/-- The tag of a seat. -/
def seatTag (o : Option (Seat Γ)) : Option Dig := o.bind fun p => if p.step = 7 then some p.seed else none
theorem law_readied {σ : Type} {h : Host (Mid Γ ⊕ Bytes) (Two Mid.Ans fun _ => Out) σ} {s : σ} {t}
    (e : lawWith h (mid (.ask i (fun _ => none) (.tag id))) s = .pure (t, s)) (o) :
    lawWith h (Hybrid.within k i run (fun _ => none) (.inr (.ready id)) o) s = .pure (readied o id t, s) := by
  rw [Hybrid.within, control, readied]
  rcases o.1.pools id with _ | p
  · rfl
  · have : Hybrid.operating k i (fun _ => none) (.tag id) o.2 = (·, o.2) <$> mid (.ask i (fun _ => none) (.tag id)) := rfl
    simp only [op, serve_seq, serve_call, this, serve_pure, bind_map_left, Option.elim_some]
    rw [lawWith_map, lawWith_seq, e, PMF.pure_bind, lawWith_pure, PMF.pure_map]
    split_ifs <;> rfl
theorem asking_tag (sent) (u : Up Γ) : Hybrid.asking C Qa Qr i sent (.tag id) u = pure (seatTag (u.seats i id), u) := by
  simp only [Hybrid.asking, Ask.pool, seatTag]
  cases u.seats i id <;> rfl
theorem law_seven (hi : i ∉ C) (x) (w : Room Γ) : lawWith (topL g C D Qa Qr) (calling C Qa Qs Qr k (.step i run (.inr (.pool7 id x))) w.1) (w.2, d, ()) =
    (lawWith (deskL g D) ((kit₂ C).middle C Qa Qr (.inl (.pool i (g.tr k) id (.pool7 id x))) w.2) (d, ())).map fun r =>
      let y := readied (w.1.2 i) id (seatTag (r.1.2.1.seats i id))
      ((some (.inner y.1, []), w.1.1.add (.step i run (.inr (.pool7 id x)) (.inner y.1) []), update w.1.2 i y.2), r.1.2, r.2) := by
  rw [law_stepL, if_pos ((takes_pool rfl).2 hi), stepping_pool7, lawWith_seq, law_poolL, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  simp only [comp_def]
  rw [lawWith_map, law_readied (t := seatTag (r.1.2.1.seats i id)), PMF.pure_map, PMF.pure_map]
  rw [show r.2 = (r.2.1, ()) from rfl, law_plainL fun _ => rfl, upper, if_pos hi, asking_tag, lawWith_pure, PMF.pure_map]
theorem law_passedSeven (hi : i ∉ C) (x) {s : Hall Γ} {p'} (e : s.2.1.seats i id = some p') (tr : s.2.1.tr.getD (g.tr k) = g.tr k) :
    lawWith (deskR g C K k D Qa Qs Qr) (outside (.step i run (.inr (.pool7 id x)))) (d, s, ()) =
      (lawWith (lowR g C K) (pooling C i (g.tr k) id p' { s.2.1 with tr := some (g.tr k) } (.pool7 id x)) (s.2.2.1, s.2.2.2, ())).map fun r =>
        let y := readied (s.1.2 i) id (seatTag (r.1.2.seats i id))
        (some (.inner y.1, []), d, ((s.1.1.add (.step i run (.inr (.pool7 id x)) (.inner y.1) []), update s.1.2 i y.2), r.1.2, r.2.1, r.2.2.1), ()) := by
  rw [law_stepR, if_pos ((takes_pool rfl).2 hi), stepping_pool7, lawWith_seq, law_poolR _ _ hi e tr, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  simp only [comp_def]
  rw [lawWith_map, law_readied (t := seatTag (r.1.2.seats i id)), PMF.pure_map, PMF.pure_map]
  rw [law_midR, upper, if_pos hi, asking_tag, lawWith_pure, PMF.pure_map]
variable {o : Party Γ.ρ → Hybrid.Own Γ} {seats seats' : Party Γ.ρ → B32 → Option (Seat Γ)} {c c' : Clerk Γ}
theorem Owed.refused (a : Owed o seats c) : readied (o i) id (seatTag (seats i id)) = (.refused, o i) := by
  unfold readied
  rcases e : (o i).1.pools id with _ | P
  · rfl
  · obtain ⟨p, x, -, -, -, y, -⟩ := a i id P e
    rw [Option.elim_some, if_neg fun z => ?_]
    rw [x, seatTag, Option.bind_some] at z
    split_ifs at z with u
    exacts [y u z.1, z.2 rfl]
theorem Owed.ready (a : Owed o seats c) (bl : c'.block = c.block) {p p₂ : Seat Γ} (e : seats i id = some p) (e₂ : seats' i id = some p₂)
    (others : ∀ j id', ¬ (j = i ∧ id' = id) → seats' j id' = seats j id') (set : p₂.set = p.set) (size : p₂.size = p.size) (one : 1 ≤ p₂.step) :
    Owed (update o i (readied (o i) id (seatTag (seats' i id))).2) seats' c' := fun j id' P h => by
  by_cases u : j = i ∧ id' = id
  · obtain ⟨rfl, rfl⟩ := u
    rw [update_self, readied] at h
    rcases v : (o j).1.pools id' with _ | P₀ <;> rw [v] at h
    · cases v.symm.trans h
    · obtain ⟨p₀, x, y⟩ := a j id' P₀ v
      obtain rfl := Option.some.inj (e.symm.trans x)
      rw [Option.elim_some] at h
      split_ifs at h with z
      · obtain rfl : _ = P := by simpa using h
        exact ⟨p₂, e₂, set.trans y.1, size.trans y.2.1, one, fun _ => z.2, y.2.2.2.2.1, bl ▸ y.2.2.2.2.2⟩
      · obtain rfl := Option.some.inj (v.symm.trans h)
        exact ⟨p₂, e₂, set.trans y.1, size.trans y.2.1, one, fun s n => z ⟨n, by simp [e₂, seatTag, s]⟩, y.2.2.2.2.1, bl ▸ y.2.2.2.2.2⟩
  · have : (o j).1.pools id' = some P := by
      by_cases v : j = i
      · subst v
        rw [update_self, readied] at h
        rcases v : (o j).1.pools id with _ | P₀ <;> rw [v] at h
        · exact h
        · rw [Option.elim_some] at h
          split_ifs at h
          · exact (update_of_ne (fun y => u ⟨rfl, y⟩) ..).symm.trans h
          · exact h
      · rwa [update_of_ne v] at h
    obtain ⟨p₀, x, y⟩ := a j id' P this
    exact ⟨p₀, (others j id' u).trans x, y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, bl ▸ y.2.2.2.2.2⟩
variable {u u' : Up Γ} {co co' : CoinSt Γ} {b b' : Bureau Γ} {T : Tab (Ora₂.Ans (Γ := Γ))} {p p' : Seat Γ} {q : Chair Γ}
theorem Core.keyed (B : Core g C K k (u, co, b) c (u', co', T)) : Core g C K k ({ u with tr := some (g.tr k) }, co, b) c (u', co', T) :=
  ⟨{ B.toBase with tr := rfl }, B.tossed, B.checked⟩
/-- A seat moves on from step 4 or later, and keeps its lists. -/
theorem Core.moveOn (B : Core g C K k (u, co, b) c (u', co', T)) (e : u.seats i id = some p) (four : 4 ≤ p.step) {st cs p₂'}
    (a : Later c b.value co c' b'.value co) (ch : ∀ j id', ¬ (j = i ∧ id' = id) → c'.chair j id' = c.chair j id')
    (z : Sits g C K c' b'.value co i id { p with step := st, commits := cs } p₂') (lists : c'.toLists = b'.toLists) (keys : b'.K = K) (key : c'.key = k)
    (pair : c'.pair = c.pair) (marks : Marks g C (Owner c') c' b'.value b'.listed) (w : c'.written = c.written)
    (op : ∀ h : Label Γ, h.1 ≠ 2 → c'.opened h = c.opened h) :
    Core g C K k (Up.sit { u with tr := some (g.tr k) } i id { p with step := st, commits := cs }, co, b') c'
      (Up.sit { u' with tr := some (g.tr k) } i id p₂', co', T) := by
  have other {j id' p₀} (x : (Up.sit { u with tr := some (g.tr k) } i id { p with step := st, commits := cs }).seats j id' = some p₀) :
      j = i ∧ id' = id ∧ p₀ = { p with step := st, commits := cs } ∨ u.seats j id' = some p₀ := by
    by_cases y : j = i ∧ id' = id
    · obtain ⟨rfl, rfl⟩ := y
      exact .inl ⟨rfl, rfl, Option.some.inj (x.symm.trans (seats_sit ..))⟩
    · exact .inr ((seats_sit_ne _ _ y).symm.trans x)
  refine ⟨B.toBase.next i id a (fun j id' y => ⟨seats_sit_ne _ _ y, seats_sit_ne _ _ y, ch j id' y, rfl⟩) (.inr ⟨_, _, seats_sit .., seats_sit .., z⟩)
    B.board B.joins rfl rfl B.coins B.lam B.fit lists keys key (pair ▸ B.pair) marks (B.pages.later a B.marks marks w), fun j id' p₀ x => ?_, fun j id' p₀ x => ?_⟩
  · rcases other x with ⟨rfl, rfl, rfl⟩ | x
    · exact fun _ => B.tossed' (p := p) a marks e (fun _ => op _ (by simp)) (by omega)
    · exact B.tossed' a marks x fun _ => op _ (by simp)
  · rcases other x with ⟨rfl, rfl, rfl⟩ | x
    · exact fun _ => B.checked' (p := p) a marks e (fun _ => op _ (by simp)) four
    · exact B.checked' a marks x fun _ => op _ (by simp)
theorem shiftOf_chair (e : c.chair i id = some q) : shiftOf c (2, id, i) = q.shift := by simp [shiftOf, e]
theorem gives_namedL {σ} : ∃ v, Gives (lowL g C D σ) (NearL co b d) (coin (.named id)) v := ⟨_, gives_coinL (.pure _)⟩
theorem gives_namedR : ∃ v, Gives (lowR g C K) (· = (co, T, ())) (coin (.named id)) v := ⟨_, gives_coinR (.pure _)⟩
/-- The openings that the clerk passes on. -/
def passed (c : Clerk Γ) (id : B32) (q : Chair Γ) (x : Party Γ.ρ → Ext × B32) (l : Party Γ.ρ) : Ext × B32 :=
  if c.made (2, id, l) = some (q.commits l) then ((x l).1 - (c.chair l id).elim 0 (·.shift), (x l).2) else q.stand l
theorem passed_fits {own value listed} (m : Marks g C own c value listed) (z : Sits g C K c value co i id p p') (six : p.step = 6) (e : c.chair i id = some q)
    (f : Faces C q p p') {x : Party Γ.ρ → Ext × B32} (fine : ∀ l ∈ p.set, Fine c.toLists (2, id, l) (x l).1 (x l).2 (p.commits l)) :
    (∀ l ∈ p.set, g.tab ((2, id, l), passed c id q x l) = p'.commits l) ∧ ∑ l ∈ p.set, (passed c id q x l).1 = ∑ l ∈ p.set, (x l).1 := by
  obtain ⟨a, s⟩ := z.commits six q e
  refine ⟨fun l hl => ?_, ?_⟩
  · have a := a l hl
    rw [passed, f.commits]
    split_ifs at a ⊢ with y
    · obtain ⟨-, v, w⟩ := m.opened _ _ (not_not.1 fun n => fine l hl (.inl ⟨y, n⟩))
      rw [a, (m.made _ _ y).2.1, ← show (x l).2 = _ from v, ← show (x l).1 = _ from w]; rfl
    · exact a.2.symm
  · rw [← sub_eq_zero, ← sum_sub_distrib, ← s]
    refine sum_congr rfl fun l hl => ?_
    have a := a l hl
    rw [passed, f.commits]
    split_ifs at a ⊢ with y
    · simp [shiftOf]
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 a.1
      rw [foundValue, hv, not_not.1 fun n => fine l hl (.inr ⟨y, v, hv, n⟩)]; rfl
theorem stepped_pool7 (x) : Stepped g C K k D Qa Qs Qr (.step i run (.inr (.pool7 id x))) := fun w c s d a => by
  rw [clerking_pool rfl]
  by_cases hi : i ∈ C
  · rw [law_stepL, if_neg fun h => h.1 hi, if_pos hi]; exact .pure fun _ => ⟨rfl, rfl, a⟩
  rw [if_neg hi, law_seven hi]
  obtain ⟨lo, u, co, b⟩ := w
  obtain ⟨lo', u', co', T⟩ := s
  have refuse {u₁ b₁} (d : τ) (e : u₁.seats = u.seats) (B : Core g C K k (u₁, co, b₁) c (u', co', T)) :
      let y := readied (lo.2 i) id (seatTag (u₁.seats i id))
      some (Said₂.inner y.1, ([] : List (Note (types Γ)))) = some (.inner .refused, []) ∧ d = d ∧ Knit g C K k
        ((lo.1.add (.step i run (.inr (.pool7 id x)) (.inner y.1) []), update lo.2 i y.2), u₁, co, b₁) c (lo', u', co', T) := by
    rw [e, a.owed.refused]
    exact ⟨rfl, rfl, (Agree.pool _ rfl _).symm.trans a.log, a.own.trans (update_eq_self ..).symm, e ▸ a.owed.self i, B⟩
  rcases e : c.chair i id with _ | q
  · rw [middle_empty _ _ fun p v => ?_]
    · exact (congrArg (Until _ _ · _) (PMF.pure_map ..)).mpr (.pure fun _ => refuse d rfl a.core)
    · obtain ⟨p', -, z⟩ := a.core.seat v
      by_contra n
      simpa [e] using z.chair (by omega)
  obtain ⟨p, p', e₁, e₂, z, one, f⟩ := a.core.ofChair e
  refine Until.map_left ?_
  rw [Option.elim_some, clerkPool, Kit.middle, e₁, Option.elim_some, Clerk.before]
  dsimp only
  by_cases six : p.step = 6
  swap
  · rw [if_neg six, if_neg (by rw [f.step]; omega)]; exact .pure fun _ => refuse d rfl a.core
  rw [if_pos six, if_pos (by rw [f.step, six]; rfl), law_throughPool _ _ hi e₁ a.core.tr, bind_map_left, lawWith_seq, pooling, lawWith_seq, f.set]
  refine Until.map_left ((looks (σ := 0) (co := co) (id := id) a.core.lists 2 p.set x q.commits (lo', u', co', T)).bind
    (fun r h => lawWith_inv (stays_low 0) _ h) ?_)
  rintro ⟨v, co₁, b₁, _⟩ ⟨ok, d₁, _⟩ - ⟨⟨e₀, m, rfl⟩, rfl, hok, fine⟩
  obtain rfl : co = co₁ := e₀.symm
  dsimp only at hok fine ⊢
  rw [f.commits] at hok
  by_cases y : ok
  swap
  · rw [if_neg fun n => y (hok.2 n.2), if_neg y]; exact .pure fun _ => refuse d₁ rfl (a.core.kin m).keyed
  obtain ⟨fit, sum⟩ := passed_fits a.core.marks z six e f (x := x) fun l hl => by rw [a.core.lists, ← hok.1 y l hl]; exact fine l hl
  rw [if_pos ⟨six, hok.1 y⟩, if_pos y]
  let st := if ∑ l ∈ p.set, (x l).1 = 0 then 7 else 8
  have left : Gives (lowL g C D 0) (NearL co b d₁) (if ∑ l ∈ p.set, (x l).1 = 0 then do
        toss (.ready id p.seed (Up.Sound C { u with tr := some (g.tr k) } id p (← coin (.named id))))
        pure (some (Said₂.inner (Γ := Γ) .done), Up.sit { u with tr := some (g.tr k) } i id { p with step := 7 })
      else pure (some (.inner .done), Up.sit { u with tr := some (g.tr k) } i id { p with step := 8 }))
      (some (.inner .done), Up.sit { u with tr := some (g.tr k) } i id { p with step := st }) := by
    unfold st
    split_ifs
    · exact gives_namedL.choose_spec.seq ((gives_readyL _ _ _).seq (.pure _))
    · exact .pure _
  have right : Gives (lowR g C K) (· = (co', T, ())) (pooling C i (g.tr k) id p' { u' with tr := some (g.tr k) } (.pool7 id (passed c id q x)))
      (some (.inner .done), Up.sit { u' with tr := some (g.tr k) } i id { p' with step := st }) := by
    refine (Gives.members fun l _ => gives_askR ((2, id, l), passed c id q x l)).seq ?_
    rw [if_pos ⟨z.step.trans six, fun l hl => (if_pos hl).trans (fit l (z.set ▸ hl))⟩, z.set, sum]
    unfold st
    split_ifs
    · exact gives_namedR.choose_spec.seq ((gives_readyR _ _ _).seq (.pure _))
    · exact .pure _
  obtain ⟨⟨co₂, b₂, _⟩, ⟨e₀, m₂, rfl⟩, l⟩ := left (co, b₁, d₁, ()) ⟨rfl, m, rfl⟩
  obtain rfl : co = co₂ := e₀.symm
  erw [l]
  rw [lawWith_seq]
  erw [law_passedSeven hi _ e₂ a.core.tr', right.law]
  rw [PMF.pure_map, PMF.pure_bind]
  have tag : seatTag ((Up.sit { u' with tr := some (g.tr k) } i id { p' with step := st }).seats i id) =
      seatTag ((Up.sit { u with tr := some (g.tr k) } i id { p with step := st }).seats i id) := by simp only [seats_sit, seatTag, Option.bind_some, z.seed]
  have st7 : 7 ≤ st := by unfold st; split_ifs <;> omega
  have sh := shiftOf_chair e
  simp only [tag, e, Option.getD_some, Clerk.after, map_pure, show lo'.2 = lo.2 from a.own]
  refine .pure fun _ => ⟨rfl, rfl, (Agree.pool _ rfl _).symm.trans (a.log.trans (.pool _ rfl _)), rfl,
    a.owed.ready rfl e₁ (seats_sit ..) (fun _ _ y => seats_sit_ne _ _ y) rfl rfl (by show 1 ≤ st; omega), ?_⟩
  refine (a.core.kin m₂).moveOn e₁ (by omega) (.sit fun _ => sh.symm) (fun _ _ y => chair_sit_ne _ _ y) ?_ (a.core.kin m₂).lists (a.core.kin m₂).keys a.core.key rfl
    (((a.core.kin m₂).marks.sit (q := { q with step := 7 }) fun _ => ⟨sh.symm, by show 5 ≤ 7; omega⟩).owners
      (Owner.sit (q := { q with step := 7 }) fun q₀ y _ => ⟨by show 2 ≤ 7; omega, by rw [Option.some.inj (y.symm.trans e)]⟩)) rfl fun _ _ => rfl
  rw [m₂.2.2.1]
  exact { z with
    step := rfl
    free := fun n => absurd n (by show ¬ st < 3; omega)
    empty := fun n => absurd n (by show ¬ st = 0; omega)
    chair := fun _ => ⟨_, chair_sit .., { f with step := by show 7 = min st 7; omega, share := fun _ => f.share (by omega) }⟩
    first := fun _ => z.first one
    fifth := fun _ => z.fifth (by omega)
    lines := fun _ => z.lines (by omega)
    seeded := fun _ => z.seeded (by omega)
    commits := fun n => absurd n (by show ¬ st = 6; omega) }
end Glaze.Game.Quantum.Pool
