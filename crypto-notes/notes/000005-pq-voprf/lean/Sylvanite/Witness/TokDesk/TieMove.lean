import Sylvanite.Witness.TokDesk.TieStep
import Sylvanite.Witness.TokDesk.TieNames
/-!
One move of the machine on both sides: the relations `Sits`, `Both` and `Mid` between the two sides, what a move
leaves alone (`Stays`), and the theorem `moves`.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk.Weak
open Final hiding Bytes
open Final.Model Final.Scheme Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind Tok.Client Function

def code (x : Cred ℕ Unit) : Bytes := be 8 x.inp.nonce ++ x.inp.keyId ++ x.inp.digest ++ x.ext
noncomputable def hv (x : Cred ℕ Unit) (ν : Nonce) : Cl.V :=
  (toVec (headerOf ⟨x.inp.kind, List.ofFn ν, x.inp.digest, x.inp.keyId, []⟩ x.ext)).getD (.new _)
noncomputable def shows : Act → Toy machine.Action
  | .header x => (fun ν => .Header (hv x ν)) <$> Comp.coin (PMF.uniformOfFintype Nonce)
  | a => pure (rust (erA a))

theorem hv_val {x} (h : CO x) (n : x.inp.nonce < 2 ^ 64) (ν) : vV (hv x ν) = written (code x) (List.ofFn ν) ∧ beVal ((code x).take 8) = x.inp.nonce := by
  obtain ⟨⟨k, j, d, i⟩, u, e, z⟩ := x
  obtain ⟨a, b, c, f⟩ := h
  dsimp only at *; subst a f
  have l : (headerOf ⟨K.value, List.ofFn ν, d, i, []⟩ []).length ≤ Usize.max := sm <| by
    have := b64_length_le (Token.enc ⟨K.value, List.ofFn ν, d, i, []⟩)
    simp [headerOf, extText, ascii, Token.enc, Token.input, b, c] at this ⊢; omega
  refine ⟨?_, by simp only [code, List.append_assoc]; rw [List.take_left' (by simp), beVal_be _ _ (by omega)]⟩
  have p : ((code ⟨⟨K.value, j, d, i⟩, u, [], z⟩).drop 8).take 32 = i := by
    simp only [code, List.append_assoc]; rw [List.drop_left' (by simp), List.take_left' c]
  have q : (code ⟨⟨K.value, j, d, i⟩, u, [], z⟩).drop 40 = d := by
    simp only [code, List.append_nil]; rw [List.drop_left' (by simp [c])]
  have r : (code ⟨⟨K.value, j, d, i⟩, u, [], z⟩).drop 72 = [] := by simp [code, b, c]
  simp only [hv, written, p, q, r, toVec, dif_pos l, List.take_of_length_le b.le, Option.getD_some]
  simpa using Un.bytesV_from _

/-- The object of the simulator that stands for `s`. -/
structure Sits (c : Config L) (s : Seat L) (z : Ind.Seat) : Prop where
  good : Good c s.opened s.pos s.todo
  mem : z.mem = s.mem
  busy : s.todo.ends = false → ∃ b, z.busy = some b ∧ b.pos = hollow (erP s.pos) ∧ b.todo = rust (erA s.todo) ∧ b.swap = writes (erA s.todo) ∧
    b.began.val = s.began ∧ b.drawn = s.drawn ∧ b.opened = s.opened ∧ (raises s.todo → s.drawn = false → s.last ≤ b.asked + 300)

abbrev Back := ((ℕ → Whole) × Ind.Notes) × Kernel
def Both (w : St L) (T : Back) : Prop := (∀ n, Same (w.users n) (T.1.1 n)) ∧ Shares w T.1.2 T.2

/-- Stage and deadline are those for the action. -/
def Planned (s : Seat L) (now : ℕ) : Prop := let stop := s.began + if s.op = 1 then 3600 else 300
  s.last = (if raises s.todo ∧ s.drawn = false then min stop (now + 300) else stop) ∧
  s.stage = match s.todo with
    | .header _ | .count _ | .fail _ => if s.holds then .release else .idle
    | .swap r .. => if r = 0 then .peek else .pass
    | .swapW .. => if s.op = 1 then .barred else .pass
    | .list => .list
    | .read _ | .readW | .get .. | .post .. => .pass
    | _ => .idle

structure Kinded (s : Seat L) : Prop where
  visit : s.op = 0 → s.pos = .idle ∨ Taking s.pos
  other : s.op ≠ 0 → ¬ Taking s.pos ∧ ∀ x, s.todo ≠ .header x
  shown : s.op ≠ 0 → s.mem.shown = false

/-- What moves of `s` leave alone. -/
structure Stays (i : ℕ) (w : St L) (s : Seat L) (T : Back) (w' : St L) (s' : Seat L) (T' : Back) : Prop where
  rest : w'.seats = w.seats ∧ w'.count = w.count ∧ w'.now = w.now
  others : ∀ n, n ≠ s.owner → w'.users n = w.users n ∧ T'.1.1 n = T.1.1 n
  clerk : let u := w.users s.owner; let u' := w'.users s.owner; u'.cfg = u.cfg ∧ u'.lease = u.lease ∧ u'.bar = u.bar
  tabs : ∀ j, j ≠ i → (T'.1.1 s.owner).seats true j = (T.1.1 s.owner).seats true j
  seat : s'.owner = s.owner ∧ s'.op = s.op ∧ s'.site = s.site ∧ s'.started = s.started ∧ s'.holds = s.holds ∧ s'.shelf = s.shelf ∧
    s'.began = s.began ∧ s'.version = s.version ∧ s'.till = s.till ∧ s'.mem.shown = s.mem.shown

theorem Stays.refl {i w s T} : Stays i w s T w s T := ⟨⟨rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl, by simp⟩
theorem Stays.trans {i w s T w' s' T' w'' s'' T''} (a : Stays i w s T w' s' T') (b : Stays i w' s' T' w'' s'' T'') : Stays i w s T w'' s'' T'' := by
  have e := a.seat.1
  refine ⟨⟨b.rest.1.trans a.rest.1, b.rest.2.1.trans a.rest.2.1, b.rest.2.2.trans a.rest.2.2⟩, fun n x => ?_, ?_, fun j x => ?_, ?_⟩
  · have := b.others n (e ▸ x); have := a.others n x; simp_all
  · have := b.clerk; have := a.clerk; simp_all
  · have := b.tabs j x; rw [e] at this; exact this.trans (a.tabs j x)
  · have := b.seat; have := a.seat; simp_all

/-- In the middle of a step. -/
structure Mid (c : Config L) (h N : ℕ) (t : Tape) (w : St L) (s : Seat L) (T : Back) : Prop where
  both : Both w T
  pure : Unshown (w.set h s) t N
  sits : Sits c s ((T.1.1 s.owner).seats true (3 * h + s.shelf))
  kind : Kinded s
  token : ∀ x, s.todo = .header x → t x.inp.nonce = none ∧ x.inp.nonce < 2 ^ 64 ∧ ∀ ν, Unshown (w.set h s) (update t x.inp.nonce (some ν)) N

noncomputable def cutB (s : Seat L) (y : Next L ℕ Unit Purse) (now : ℕ) : Next L ℕ Unit Purse :=
  if (s.began + 3000 < now ∨ now + 3000 < s.began) ∧ (raises y.2.2 ∧ s.drawn = false ∨ posts y.2.2) then stop y.1 .network else y
theorem entered (s : Seat L) (y now) : let s' := s.enter {} y now; (s'.mem, s'.pos, s'.todo) = cutB s y now ∧ Planned s' now := by
  simp only [Seat.enter, Planned, cutB]
  generalize (if (s.began + 3000 < now ∨ now + 3000 < s.began) ∧ (raises y.2.2 ∧ s.drawn = false ∨ posts y.2.2) then stop y.1 .network else y) = x
  obtain ⟨_, _, a⟩ := x
  refine ⟨trivial, trivial, ?_⟩
  cases a <;> simp
  split <;> simp [*]

theorem Rep.facts {a r} (h : Rep a r) (d) : ended r = a.ends ∧ counts r = raises a ∧ inward r = within a ∧ Engine.asks (some r) = (a matches .random _) ∧
    draws r = (a matches .random _ | .blind ..) ∧ (timed d r ↔ raises a ∧ d = false ∨ posts a) ∧
    (r matches .Read _ | .Swap ..) = (a matches .read _ | .swap .. | .readW | .swapW ..) := by
  cases h
  case swap o => rcases o with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [timed, raises, posts], rfl⟩
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [timed, raises, posts], rfl⟩

variable {mac hm} {c : Config L} {h N : ℕ} {t : Tape} {w : St L} {s : Seat L} {T : Back}

theorem seat_eq (hc : Set' c) {y : Next L ℕ Unit Purse} (g : Good c s.opened y.2.1 y.2.2) (a : Whole) (i) {b : Busy} (now : U64) (σ) (k : Kernel)
    (bb : b.began.val = s.began) (bd : b.drawn = s.drawn) (bo : b.opened = s.opened) : let s' := s.enter {} y now.val
    ∃ z, flat (core toyX false (Z mac hm).r) (seated (M := M₀) (Leak := Unit) () a true i b now σ (erN y)) k =
      (fun r => (([r], { a with seats := put a.seats true i z }, σ), k)) <$> shows s'.todo ∧ Sits c s' z ∧ Planned s' now.val ∧
      (z.busy.any (·.drawn) = s.drawn ∨ s'.todo.ends) ∧ (z.busy.map (·.pos) = if s'.todo.ends then none else some (hollow (erP s'.pos))) ∧
      ((s'.mem, s'.pos, s'.todo) = y ∨ (s'.mem, s'.pos, s'.todo) = stop y.1 .network ∧ (raises y.2.2 ∨ posts y.2.2)) := by
  intro s'
  obtain ⟨r, rp⟩ := g.rep hc
  have f := rp.facts s.drawn
  have er' : (erN y).2.2 = erA y.2.2 := rfl
  obtain ⟨x, hx, gx, e, alt⟩ : ∃ x : Next L ℕ Unit Purse, (s'.mem, s'.pos, s'.todo) = x ∧ Good c s.opened x.2.1 x.2.2 ∧ Visits.cut b now (erN y) = erN x ∧
      (x = y ∨ x = stop y.1 .network ∧ (raises y.2.2 ∨ posts y.2.2)) := by
    refine ⟨_, (entered ..).1, ?_⟩
    simp only [cutB, Visits.cut, er', rp.rust, bd, f.2.2.2.2.2.1, Stale, bb]
    split
    · rename_i q; exact ⟨er nofun, rfl, .inr ⟨rfl, q.2.imp_left And.left⟩⟩
    · exact ⟨g, rfl, .inl rfl⟩
  obtain ⟨r', rp'⟩ := gx.rep hc
  have f' := rp'.facts s.drawn
  have m : s'.mem = x.1 := congrArg (·.1) hx
  have p : s'.pos = x.2.1 := congrArg (·.2.1) hx
  have u : s'.todo = x.2.2 := congrArg (·.2.2) hx
  have pl : Planned s' now.val := (entered ..).2
  have en : ended (rust (erN x).2.2) = x.2.2.ends := (congrArg ended rp'.rust).trans f'.1
  refine ⟨Visits.landed b now (erN x), ?_, ⟨by rw [p, u]; exact gx, m.symm, fun q => ?_⟩, pl, ?_, ?_, hx ▸ alt⟩
  · unfold seated Visits.landed
    change flat _ ((fun o => ([o], _, σ)) <$> (match (Visits.cut b now (erN y)).2.2 with | .header x => _ | x => pure (rust x))) _ = _
    rw [u, e]
    unfold Visits.cut at e
    simp only [e]
    generalize (⟨(erN x).1, _⟩ : Ind.Seat) = v
    obtain ⟨_, _, z⟩ := x
    cases z
    case' read | swap | readW | swapW | list | get | post | random | «seal» | check | validate | load | blind | finalize | count | fail => rfl
    simp only [erN, Next.map, Action.map, shows, text, mint, Ind.flat_map, Ind.flat_bind, Functor.map_map]
    erw [Ind.flat_coin]
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
    refine congrArg _ (funext fun ν => ?_)
    erw [Ind.flat_call]
    simp only [Sylvanite.Ind.core]
    split <;> rfl
  · rw [u] at q
    refine ⟨{ b with pos := hollow (erN x).2.1, todo := rust (erN x).2.2, swap := writes (erN x).2.2, asked := now.val }, by rw [Visits.landed, en, q]; rfl, by rw [p]; rfl, by rw [u]; rfl, by rw [u]; rfl, bb, bd, bo, fun a b => ?_⟩
    have := pl.1; rw [if_pos ⟨a, b⟩] at this; exact this ▸ min_le_right ..
  · rw [u, Visits.landed, en]; cases x.2.2.ends <;> simp [bd]
  · rw [u, p, Visits.landed, en]; cases x.2.2.ends <;> rfl

def ghost {N} (p q : At L N Unit) (x : Issued × Option Bytes) : Issued × Option Bytes := match p, q with
  | .list .., .dueSwap p => p.key.elim x fun e => (update x.1 (p.now / day + 1) e.key, e.key)
  | _, _ => x
theorem move_eq {ev fault now e w' s'} (ho : perform {} w s ev fault now = (e, w', s')) : move {} c w s ev fault now =
    let y := step c s.mem s.pos e; let g := ghost s.pos y.2.1 (w'.issued, w'.newest)
    ({ w' with issued := g.1, newest := g.2 }, Seat.enter {} { s' with drawn := s.drawn || s.todo matches .random _ } y now) := by
  simp only [move, ho, ghost]
  generalize (step c s.mem s.pos e) = y
  obtain ⟨_, q, _⟩ := y
  cases s.pos <;> cases q <;> try rfl
  rename_i p; dsimp only; cases p.key <;> rfl

theorem moves (hc : Set' c) (m : Mid c h N t w s T) (n : N < 2 ^ 63) (ne : s.todo.ends = false) (sh : s.shelf < 3) {cf : accept.Config × Fin 3001}
    (cu : (w.users s.owner).cfg = some cf) (ce : cfgV (completed cf.1) = c) (cs : cf.1.sealed = false) (ev fault) {now : U64}
    (rd : Ind.Reads 300 w.now cf.2 now) (lt : raises s.todo → now.val ≤ s.last) :
    let o := move {} c w s (event ev) fault now.val
    ∃ T', flat (Z mac hm).under (send s.owner (.step true (3 * h + s.shelf) ev fault now)) T = (fun r => (some r, T')) <$> shows o.2.todo ∧
      Mid c h (N + 16) t o.1 o.2 T' ∧ Stays (3 * h + s.shelf) w s T o.1 o.2 T' ∧ Planned o.2 now.val ∧
      let z := ((T'.1.1 s.owner).seats true (3 * h + s.shelf)).busy
      (z.any (·.drawn) = o.2.drawn ∨ o.2.todo.ends) ∧ (z.map (·.pos) = if o.2.todo.ends then none else some (hollow (erP o.2.pos))) ∧
      (o.1.issued, o.1.newest) = ghost s.pos o.2.pos (w.issued, w.newest) ∧
      (o.1.users s.owner).key = match s.pos, s.todo with
        | .keySwap _ k, .swap r x _ => if (w.users s.owner).records r = x ∧ fault ≠ some false then some k.key else (w.users s.owner).key
        | _, _ => (w.users s.owner).key := by
  obtain ⟨⟨a, σ⟩, k⟩ := T
  obtain ⟨b, hb, b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := m.sits.busy ne
  obtain ⟨r, rp⟩ := m.sits.good.rep hc
  have f := rp.facts s.drawn
  obtain ⟨d, a', σ', k', pe, sa, sh', st, no⟩ := performs (mac := mac) (hm := hm) (b := b) rp ev fault now.val (m.both.1 _) m.both.2 (m.pure.wo s.owner s.shelf) b₃ b₆
    (by rw [b₁]; cases s.pos <;> rfl) m.pure.hit
  have np : s.pos ≠ .idle := fun e => by
    have := m.sits.good; rw [e] at this; revert this ne; cases s.todo <;> simp [Good, Action.ends]
  obtain ⟨g, mv⟩ := good_step (m := s.mem) hc m.sits.good np d.fits
  obtain ⟨e, w', s', ho⟩ : ∃ e w' s', perform {} w s (event ev) fault now.val = (e, w', s') := ⟨_, _, _, rfl⟩
  simp only [ho] at d pe sa sh' g mv
  simp only [move_eq ho]
  generalize hy : step c s.mem s.pos e = y at *
  obtain ⟨o', rfl⟩ : ∃ o', s' = { s with opened := o' } := ⟨_, d.seat⟩
  obtain ⟨z, se, si, pl, dz, pz, alt⟩ := seat_eq (mac := mac) (hm := hm) (s := { s with opened := o', drawn := s.drawn || s.todo matches .random _ }) hc g a' (3 * h + s.shelf)
    (b := { b with opened := o', drawn := b.drawn || Engine.asks (some b.todo) }) now σ' k' b₄ (by simp [b₅, b₂, rp.rust, f.2.2.2.1]) rfl
  generalize hs : Seat.enter {} { s with opened := o', drawn := s.drawn || s.todo matches .random _ } y now.val = s'' at *
  have sv : s''.owner = s.owner ∧ s''.op = s.op ∧ s''.site = s.site ∧ s''.started = s.started ∧ s''.holds = s.holds ∧ s''.shelf = s.shelf ∧
      s''.began = s.began ∧ s''.version = s.version ∧ s''.till = s.till ∧ s''.drawn = (s.drawn || s.todo matches .random _) := by subst hs; simp [Seat.enter]
  have mv' : Moves s.pos s.mem e (s''.mem, s''.pos, s''.todo) := by
    rcases alt with q | ⟨q, u⟩ <;> rw [q]
    · exact mv
    · refine ⟨List.nil_sublist _, fun _ _ _ => rfl, mv.shown, nofun, nofun, nofun, fun x => ⟨.inl rfl, (mv.taking.2 x).2⟩⟩
  generalize hw : ghost s.pos y.2.1 (w'.issued, w'.newest) = gh
  have pm := m.pure.moved (w'' := { w' with issued := gh.1, newest := gh.2 }) (s'' := s'') n m.sits.good d mv' ⟨rfl, rfl, rfl⟩ ⟨sv.1, sv.2.2.2.2.2.1, rfl, rfl⟩
  have fl : filled c σ b ((a s.owner).no, true, 3 * h + s.shelf) = erP s.pos := by
    have g := m.sits.good
    unfold filled; rw [b₁]
    cases q : s.pos <;> rw [q] at g <;> first | rfl | exact g.elim | skip
    simp only [erP, At.map, hollow, b₆, show ∀ j, σ.reqs j = [] from m.both.2.reqs, g.2.2.1]
  have i3 : (3 * h + s.shelf) % 3 = s.shelf := by omega
  refine ⟨((update a s.owner { a' with seats := put a'.seats true (3 * h + s.shelf) z }, σ'), k'), ?_,
    ⟨⟨fun i => ?_, ⟨sh'.1, sh'.2, sh'.3, sh'.4, sh'.5, sh'.6, sh'.7⟩⟩, pm.1, ?_, ?_, pm.2⟩, ⟨?_, fun i x => ?_, ?_, fun j x => ?_, ?_⟩, pl, ?_, ?_, ?_, ?_⟩
  · rw [under_send, one_step (cf := (cf.1, cf.2.val)) (by rw [(m.both.1 _).cfg, cu]; rfl) hb (m.both.2.time ▸ rd)
      (fun x => by have := b₇ (by rw [← f.2.1, ← rp.rust, ← b₂]; exact x.1) (b₅ ▸ x.2.1); have := lt (by rw [← f.2.1, ← rp.rust, ← b₂]; exact x.1); have := x.2.2; omega)]
    rw [i3, b₂, rp.rust]
    erw [pe]
    simp only [pure_bind, cs, keep_plain, ce, fl, show ((a s.owner).seats true (3 * h + s.shelf)).mem = s.mem from m.sits.mem]
    rw [b₂, rp.rust] at se
    erw [show Client.step c s.mem (erP s.pos) (erE e) = erN y from hy ▸ (map_step ..).symm, se, Functor.map_map]
    rfl
  · dsimp only
    by_cases q : i = s.owner
    · subst q; rw [update_self]; exact ⟨sa.1, sa.2, sa.3, sa.4, sa.5, sa.6⟩
    · rw [update_of_ne q, d.others i q]; exact m.both.1 i
  · simpa only [sv.1, sv.2.2.2.2.2.1, update_self, put_self] using si
  · refine ⟨fun q => ?_, fun q => ?_, fun q => mv'.shown.trans (m.kind.3 (sv.2.1 ▸ q))⟩ <;> rw [sv.2.1] at q
    · exact (mv'.taking.2 ((m.kind.1 q).resolve_left np)).1
    · exact ⟨fun x => (m.kind.2 q).1 (mv'.taking.1 x), fun x u => (m.kind.2 q).1 ((mv'.header x u).1 ▸ trivial)⟩
  · exact ⟨d.rest.1, d.rest.2.1, d.rest.2.2.1⟩
  · exact ⟨d.others i x, update_of_ne x ..⟩
  · exact d.clerk
  · simp only [update_self]; rw [put_other _ _ (by simp [x]), st]
  · exact ⟨sv.1, sv.2.1, sv.2.2.1, sv.2.2.2.1, sv.2.2.2.2.1, sv.2.2.2.2.2.1, sv.2.2.2.2.2.2.1, sv.2.2.2.2.2.2.2.1, sv.2.2.2.2.2.2.2.2.1, mv'.shown⟩
  · simpa only [update_self, put_self, sv.2.2.2.2.2.2.2.2.2] using dz
  · simpa only [update_self, put_self] using pz
  · subst hw
    rw [← d.rest.2.2.2.1, ← d.rest.2.2.2.2]
    rcases alt with q | ⟨q, u⟩
    · rw [show s''.pos = y.2.1 from congrArg (·.2.1) q]
    · rw [show s''.pos = .idle from congrArg (·.2.1) q]
      unfold ghost
      split
      · rename_i p _ e; rw [e] at g; obtain ⟨-, -, _, _, -, -, v⟩ := g; rw [v] at u; simp [raises, posts] at u
      · split
        · rename_i e; cases e
        · rfl
  · exact d.key

end Sylvanite.Tok.Desk.Weak
