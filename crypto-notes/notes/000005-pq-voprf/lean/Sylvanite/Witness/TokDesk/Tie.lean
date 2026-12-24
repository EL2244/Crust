import Sylvanite.Witness.TokDesk.TieGive
import Sylvanite.Proof.Impl.Tokens.DeskRefine
import Sylvanite.Proof.Impl.Tokens.DeskFacts
/-! Against adversaries of cost below 2^50, the plain member of the family is `coarse` over the simulator, hence the ideal
client, and loses none of the three games. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk.Weak
open Final hiding Bytes
open Final.Model Final.Scheme Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Sylvanite.Ind Tok.Client Function
set_option maxRecDepth 8000
variable {mac hm} {h N : ℕ} {t : Tape} {w : St L} {s : Seat L} {T : Back} {g : Hall lists} {H : Empty → Unit} {cl : Clerk} {cf : accept.Config × Fin 3001}

theorem World.more {N'} (W : World N w t g T) (l : N ≤ N') : World N' w t g T := { W with pure := W.pure.more l }

/-- Only object `h` and its owner's lease and bar have changed; the object keeps position, action, owner and shelf. -/
theorem World.tweak (W : World N w t g T) (hs : w.seats h = some s) (cu : (w.users s.owner).cfg = some cf) {s' cl'} (l : ℕ × ℕ) (b : Bool)
    (e : s'.pos = s.pos ∧ s'.todo = s.todo ∧ s'.owner = s.owner ∧ s'.shelf = s.shelf) (d : Desks (cfgV (completed cf.1)) h s' cl' (T.1.1 s.owner)) :
    World N ((w.store s.owner { w.users s.owner with lease := l, bar := b }).set h s') t
      ((g.store s.owner { g.users s.owner with lease := l, bar := b }).set h cl') T := by
  have us (n) : let u := (w.store s.owner { w.users s.owner with lease := l, bar := b }).users n
      u.cfg = (w.users n).cfg ∧ u.records = (w.users n).records ∧ u.stock = (w.users n).stock := by
    by_cases x : n = s.owner <;> simp [St.store, x]
  refine ⟨fun n => ?_, W.rest, ⟨fun n => ?_, W.both.2.1, W.both.2.2, W.both.2.3, W.both.2.4, W.both.2.5, W.both.2.6, W.both.2.7⟩,
    W.pure.frame (h := h) (fun n => (us n).2.2) rfl (fun j x => update_of_ne x ..) (fun z x => .inr ⟨s, hs, ?_⟩) le_rfl,
    fun n c x => W.valid n c ((us n).1 ▸ x :), fun n x => ?_, fun j x => ?_, fun j z x => ?_⟩
  · have := W.users n
    by_cases x : n = s.owner <;> simp_all [St.store, St.set, Hall.store, Hall.set]
  · have a := W.both.1 n; obtain ⟨p, q, r⟩ := us n
    exact ⟨q ▸ a.1, q ▸ a.2, q ▸ a.3, r ▸ a.4, q ▸ a.5, p ▸ a.6⟩
  · simp only [St.set, update_self, Option.some.injEq] at x; exact x ▸ e
  · have ne : n ≠ s.owner := by rintro rfl; cases cu.symm.trans ((us _).1.symm.trans x)
    simp only [St.set, St.store, update_of_ne ne] at x ⊢; exact W.blank n x
  · have ne : j ≠ h := by rintro rfl; simp [St.set] at x
    simp only [St.set, St.store, update_of_ne ne] at x
    exact ⟨(update_of_ne ne ..).trans (W.free j x).1, (W.free j x).2⟩
  · by_cases q : j = h
    · subst q
      simp only [St.set, update_self, Option.some.injEq] at x; subst x
      exact ⟨cl', cf, update_self .., e.2.2.1 ▸ (us _).1.trans cu, e.2.2.1 ▸ d⟩
    simp only [St.set, St.store, update_of_ne q] at x
    obtain ⟨c, k, a, b, d⟩ := W.seats j z x
    exact ⟨c, k, (update_of_ne q ..).trans a, (us _).1.trans b, d⟩

theorem store_self (n) : w.store n (w.users n) = w ∧ g.store n (g.users n) = g := by simp [St.store, Hall.store]

theorem timely_iff {b d} (l : b < 2 ^ 63) : ({} : Mach L).timely b d ↔ b - b % 86400 + 86400 - 7200 ≤ d + 604800 ∧ d ≤ b - b % 86400 + 86400 + 86400 := by
  have : b - b % 86400 + 86400 - 7200 ≤ Client.top := by unfold Client.top; omega
  simp only [decide_eq_true_eq, le_min_iff, this, and_true, day]

theorem filed_eq {c : accept.Config} (v : valid c) {b : ℕ} (l : b < 2 ^ 63) (ok : Desk.Sound (completed c)) (ev) :
    event ((val (desk.filed (completed c) (Visits.reading b 0 0) ev)).getD failed) = (match event ev with
      | .bytes t => if 8 ≤ t.length ∧ ({} : Mach L).timely b (beVal (t.take 8)) then .bytes t else .failed .directory
      | e => e) := by
  obtain ⟨-, -, -, p, q⟩ := valid_set v
  have r : (Visits.reading b 0 0).val = b := reading_val (by omega)
  have p' : (completed c).period.val = 86400 ∧ (completed c).window.val = 604800 := by
    unfold completed; cases (val (kind.kind c.kind.value)).join <;> exact ⟨p, q⟩
  cases ev <;> try rfl
  rename_i x
  obtain ⟨y, e, f⟩ := WP.spec_imp_exists (timely_spec ok (Visits.reading b 0 0) (by rw [r]; exact l) x.deref)
  obtain ⟨o, e', f'⟩ := WP.spec_imp_exists (get64_spec x.deref)
  simp only [desk.filed, e, bind_tc_ok, event, eventV, BEvent.plain, Event.map]
  have k : y = true ↔ 8 ≤ (vV x).length ∧ ({} : Mach L).timely b (beVal ((vV x).take 8)) := by
    rw [f, e', r, p'.1, p'.2]
    rcases o with _ | ⟨δ, rest⟩
    · refine ⟨fun ⟨_, _, z, _⟩ => by simp at z, fun z => ?_⟩
      have := z.1; simp [bytesV] at this f'; omega
    have : beVal ((vV x).take 8) = δ.val := by
      rw [show vV x = be 8 δ.val ++ bytesV rest.val by simpa [alloc.vec.Vec.deref] using f'.2.2, List.take_left' (by simp), beVal_be _ _ (by scalar_tac)]
    have hl : 8 ≤ (vV x).length := by simpa [bytesV] using f'.1
    simp only [this, hl, Result.ok.injEq, Option.some.injEq, Prod.mk.injEq, true_and, timely_iff l]
    exact ⟨fun ⟨_, _, ⟨u, _⟩, z⟩ => u ▸ z, fun z => ⟨_, _, ⟨rfl, rfl⟩, z⟩⟩
  cases y
  · rw [if_neg (k.not.1 (by simp))]; rfl
  · rw [if_pos (k.1 rfl)]; rfl

theorem sound_of {c : accept.Config} (v : valid c) : Desk.Sound (completed c) := by
  obtain ⟨a, -, -, p, -⟩ := valid_set v
  have k := a.ok
  have e : (completed c).period = c.period := by unfold completed; cases (val (kind.kind c.kind.value)).join <;> rfl
  refine ⟨by simpa [cfgV, bytesV] using k.issuer, by simpa [cfgV] using k.cells.1, fun x hx => ?_, by rw [e, p]; decide⟩
  have := k.cells.2 (cellV x) (List.mem_map_of_mem hx)
  simp only [a.kind, k_facts, cellV, vV, bytesV, List.length_map, Bool.false_eq_true, if_false, List.map_eq_nil_iff] at this
  exact ⟨by have := this.1; simp; omega, by simp [this.2]⟩

theorem World.stage (W : World N w t g T) (hs : w.seats h = some s) (cu : (w.users s.owner).cfg = some cf) (d : Desks (cfgV (completed cf.1)) h s cl (T.1.1 s.owner))
    (sg : s.stage ≠ .idle) (st : Stage) (ve ti ho) (k : s.op = 0 → ho = false ∧ (st = .idle ∨ st = .pass)) (e : st ≠ .idle → st ≠ .release → s.todo.ends = false) :
    Desks (cfgV (completed cf.1)) h { s with stage := st, version := ve, till := ti, holds := ho } { cl with stage := st, version := ve, till := ti, holds := ho } (T.1.1 s.owner) ∧
    ∀ {w' g'} l b, w' = w.store s.owner { w.users s.owner with lease := l, bar := b } → g' = g.store s.owner { g.users s.owner with lease := l, bar := b } →
      World N (w'.set h { s with stage := st, version := ve, till := ti, holds := ho }) t (g'.set h { cl with stage := st, version := ve, till := ti, holds := ho }) T := by
  obtain ⟨td, si, -, up⟩ := d.busy sg
  have D : Desks _ h { s with stage := st, version := ve, till := ti, holds := ho } { cl with stage := st, version := ve, till := ti, holds := ho } (T.1.1 s.owner) :=
    ⟨⟨d.same.1, d.same.2.1, d.same.2.2.1, d.same.2.2.2.1, d.same.2.2.2.2.1, d.same.2.2.2.2.2.1, rfl, rfl, rfl⟩, ⟨d.now.1, d.now.2.1, rfl⟩, d.small, d.mem,
      ⟨⟨d.kind.1.1, d.kind.1.2, d.kind.1.3⟩, k⟩, fun z => ⟨td, ⟨si.good, si.mem, si.busy⟩, e z, up⟩⟩
  exact ⟨D, fun l b hw hg => hw ▸ hg ▸ W.tweak (s' := { s with stage := st, version := ve, till := ti, holds := ho }) hs cu l b ⟨rfl, rfl, rfl, rfl⟩ D⟩

theorem goes (W : World N w t g T) (n : N + 288 < 2 ^ 63) (hs : w.seats h = some s) (cu : (w.users s.owner).cfg = some cf)
    (d : Desks (cfgV (completed cf.1)) h s cl (T.1.1 s.owner)) (sg : s.stage ≠ .idle) {now : U64} (rd : Ind.Reads 300 w.now cf.2 now) (x : Reply)
    (q : s.stage ≠ .pass) (q' : s.stage ≠ .release) (lt : now.val ≤ s.last) {w' g'} (l b) (hw : w' = w.store s.owner { w.users s.owner with lease := l, bar := b })
    (hg : g' = g.store s.owner { g.users s.owner with lease := l, bar := b }) (ve ti ho) (ok ok' : Prop) [Decidable (x.fault = none ∧ ok)] [Decidable (x.fault = none ∧ ok')] (e : ok ↔ ok') (st : Stage) :
    let s' := { s with version := ve, till := ti, holds := ho }
    let c' := { cl with version := ve, till := ti, holds := ho, stage := s.stage }
    let o := if x.fault = none ∧ ok then (Seat.emit {} now.val { s' with stage := st }, w'.set h { s' with stage := st })
      else give {} (cfgV (completed cf.1)) w' h s' (.failed (.oprf 0)) (some false) x.broken now.val
    Lf H (Ends (N + 288) o.2) (dr o.1 t) (flat (Z mac hm).under (if x.fault = none ∧ ok' then pure ({ c' with stage := st }.emit now, g'.set h { c' with stage := st })
      else Desk.give day g' h c' failed (some false) x.broken now) T) := by
  intro s' c'
  obtain ⟨td, si, ne, -⟩ := d.busy sg
  have o : s.op ≠ 0 := fun z => by rcases (d.kind.2 z).2 with y | y; exacts [sg y, q y]
  have tw (st) := W.stage hs cu d sg st ve ti ho (fun z => (o z).elim) fun _ _ => ne q'
  by_cases y : x.fault = none ∧ ok'
  · rw [if_pos y, if_pos ⟨y.1, e.2 y.2⟩]
    have y := emit_eq (valid_set (W.valid _ _ cu).1).1 (tw st).1 si.good td (d.kind.1.2 o).2 now
    dsimp only
    erw [y.2]
    exact Lf.pure ⟨y.1.symm, ((tw st).2 l b hw hg).more (by omega)⟩
  · rw [if_neg y, if_neg fun z => y ⟨z.1, e.1 z.2⟩]
    exact gives (s := s') ((tw _).2 l b hw hg) n (by subst hw; simpa [s', St.store] using cu) ⟨sg, q'⟩ (by subst hw; exact rd) lt failed _ _

theorem answers (W : World N w t g T) (n : N + 288 < 2 ^ 63) (hs : w.seats h = some s) (hc : g.clerks h = some cl) (cu : (w.users s.owner).cfg = some cf)
    (sg : s.stage ≠ .idle) {now : U64} (rd : Ind.Reads 300 w.now cf.2 now) (x : Reply) :
    let o := answer {} (cfgV (completed cf.1)) w h s x now.val
    Lf H (Ends (N + 288) o.2) (dr o.1 t) (flat (Z mac hm).under (Desk.answer day g h cl cf.1 x now) T) := by
  obtain ⟨cl', cf', a, b, d⟩ := W.seats h s hs
  obtain rfl : cl = cl' := Option.some.inj (hc.symm.trans a)
  obtain rfl : cf = cf' := Option.some.inj (cu.symm.trans b)
  have v := (W.valid _ _ cu).1
  obtain ⟨sc, -⟩ := valid_set v
  obtain ⟨td, si, ne, up⟩ := d.busy sg
  obtain ⟨r, rp⟩ := si.good.rep sc
  have u := W.users s.owner
  have tw := W.stage hs cu d sg
  have go := @goes mac hm h N t w s T g H cl cf W n hs cu d sg now rd x
  have w₀ : w = w.store s.owner { w.users s.owner with lease := (w.users s.owner).lease, bar := (w.users s.owner).bar } := (store_self (g := g) _).1.symm
  have g₀ : g = g.store s.owner { g.users s.owner with lease := (w.users s.owner).lease, bar := (w.users s.owner).bar } := by
    rw [← u.2.1, ← u.2.2.1]; exact (store_self (w := w) _).2.symm
  have W₀ := (tw s.stage s.version s.till s.holds d.kind.2 fun _ => ne).2 _ _ w₀ g₀
  have W₁ {w' g'} := (tw .idle s.version s.till s.holds (fun z => ⟨(d.kind.2 z).1, .inl rfl⟩) (absurd rfl)).2 (w' := w') (g' := g')
  have gv {ev ev' f f'} (a : ev' = event ev) (b : f' = f) (x : Reply) (y z) : let o := give {} (cfgV (completed cf.1)) w h s ev' f' x.broken now.val
      Lf H (Ends (N + 288) o.2) (dr o.1 t) (flat (Z mac hm).under (Desk.give day g h { cl with stage := s.stage, version := s.version, till := s.till, holds := s.holds } ev f (Reply.broken x) now) T) :=
    a ▸ b ▸ gives W₀ n cu ⟨sg, y⟩ rd z _ _ _
  have fe := filed_eq v d.small.2 (sound_of v) x.ev
  have y (z : s.stage = .release) := told_eq sc si.good (d.kind.1.2 fun o => by rcases (d.kind.2 o).2 with y | y <;> rw [z] at y <;> cases y).2 now.val
  obtain ⟨owner, op, site, started, shelf, began, last, version, till, dead, stage, holds, todo⟩ := cl
  obtain ⟨⟨e₁, -, -, e₂, e₃, e₄, e₅, e₆, e₇⟩, e₈, e₉, e₀⟩ := And.intro d.same d.now
  clear tw ne up si d a hc b hs
  obtain ⟨owner', op', site', started', dead', holds', drawn, shelf', began', last', version', till', stage', mem, pos, act, opened⟩ := s
  dsimp only at *
  subst e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₀ td
  by_cases lt : last < now.val
  · simp only [answer, Desk.answer, if_pos lt]
    exact Lf.pure ⟨rfl, (W₁ _ _ w₀ g₀).more (by omega)⟩
  have le := not_lt.1 lt
  cases stage <;> simp only [answer, Desk.answer, if_neg lt, u.2.1, u.2.2.1, if_true]
  case idle => exact (sg rfl).elim
  case pass => exact gv rfl (by rw [rp.rust]; cases rp <;> rfl) x nofun le
  case list => exact gv fe.symm rfl x nofun le
  case barring =>
    by_cases y : x.fault ≠ some false
    · simp only [if_pos y]; exact go nofun nofun le (w.users owner).lease true rfl rfl version till holds True True .rfl .pass
    · simp only [if_neg y]; exact go nofun nofun le _ _ w₀ g₀ version till holds True True .rfl .pass
  case unbar =>
    by_cases y : x.fault ≠ some false
    · simp only [if_pos y]; exact go nofun nofun le (w.users owner).lease false rfl rfl version till holds True True .rfl .pass
    · simp only [if_neg y]; exact go nofun nofun le _ _ w₀ g₀ version till holds True True .rfl .pass
  case barred => exact go nofun nofun le _ _ w₀ g₀ version till holds ((!(w.users owner).bar) = true) ((w.users owner).bar = false) (by simp) .pass
  case peek => exact go nofun nofun le _ _ w₀ g₀ (x.fault.elim (w.users owner).lease.1 fun _ => version) (w.users owner).lease.2 holds _ ((w.users owner).lease.2 < now.val) decide_eq_true_iff .take
  case take =>
    by_cases y : (w.users owner).lease = (version, till) ∧ x.fault ≠ some false
    · simp only [if_pos y]; exact go nofun nofun le (version + 1, began + 3900) (w.users owner).bar rfl rfl version till _ _ ((w.users owner).lease = (version, till)) decide_eq_true_iff .unbar
    · simp only [if_neg y]; exact go nofun nofun le _ _ w₀ g₀ version till _ _ ((w.users owner).lease = (version, till)) decide_eq_true_iff .unbar
  case release =>
    erw [(y rfl).2]
    refine Lf.pure ⟨(y rfl).1, .more ?_ (Nat.le_add_right ..)⟩
    by_cases z : x.fault ≠ some false
    · simp only [if_pos z]; exact W₁ (version + 2, 0) (w.users owner).bar rfl rfl
    · simp only [if_neg z]; exact W₁ _ _ w₀ g₀

def Tied (N : ℕ) (x : (St L × Tape) × Unit) (y : Hall lists × Back) : Prop := World N x.1.1 x.1.2 y.1 y.2
variable (mac hm) in
abbrev Step (H : Empty → Unit) (N : ℕ) (q : Query lists) (x : (St L × Tape) × Unit) (y : Hall lists × Back) : Prop :=
  Lf H (fun o o' => o.1 = o'.1 ∧ Tied N o.2 o'.2) (stack (σ := Unit) nofun (dressed {} valid) q x) ((Z mac hm).left q y)

theorem of_ends {o : Option Out × St L} {c : Toy ((Option Out × Hall lists) × Back)} (e : Lf H (Ends N o.2) (dr o.1 t) c) :
    Lf H (fun a b => a.1 = b.1 ∧ Tied N a.2 b.2) ((fun o => (o.1.1, o.1.2, o.2)) <$> flat (σ := Unit) nofun ((fun x => (x.1, o.2, x.2)) <$> dress o.1 t) ())
      ((fun o => (o.1.1, o.1.2, o.2)) <$> c) := by
  have : ((fun o => (o.1.1, o.1.2, o.2)) <$> flat (σ := Unit) nofun ((fun x => (x.1, o.2, x.2)) <$> dress o.1 t) ()) =
      (fun x => (x.1, (o.2, x.2), ())) <$> dr o.1 t := by rw [dr, Ind.flat_map, Functor.map_map, Functor.map_map]; rfl
  rw [this]
  exact Lf.map e

theorem World.find (W : World N w t g T) (h) : (∃ s cl c, w.seats h = some s ∧ g.clerks h = some cl ∧ (w.users s.owner).cfg = some c ∧ (g.users cl.owner).cfg = some c ∧
    Desks (cfgV (completed c.1)) h s cl (T.1.1 s.owner)) ∨ w.seats h = none ∧ g.clerks h = none := by
  rcases e : w.seats h with _ | s
  · exact .inr ⟨rfl, (W.free h e).1⟩
  · obtain ⟨cl, c, a, b, d⟩ := W.seats h s e
    exact .inl ⟨s, cl, c, rfl, a, b, by rw [d.same.1, (W.users _).1, b], d⟩

theorem read_at (W : World N w t g T) {j} (l : j ≤ 300) : (Visits.reading w.now cf.2 j).val = w.now + cf.2 + j ∧ Ind.Reads 300 w.now cf.2 (Visits.reading w.now cf.2 j) := by
  have := W.rest.2.2.2.2; have := cf.2.2
  have e : (Visits.reading w.now cf.2 j).val = w.now + cf.2 + j := reading_val (by omega)
  exact ⟨e, by rw [Ind.Reads, e]; omega⟩

theorem step_go (W : World N w t g T) (n : N + 288 < 2 ^ 63) (x) : Step mac hm H (N + 288) (.go h x) ((w, t), ()) (g, T) := by
  obtain ⟨s, cl, c, a, b, d, e, D⟩ | ⟨a, b⟩ := W.find h
  swap; · simp only [Step, stack, dressed, box, Ctx.left, hall, a, b]; exact Lf.pure ⟨rfl, W.more (by omega)⟩
  obtain ⟨-, -, st, -⟩ := valid_set (W.valid _ _ d).1
  have ad : (match event x.ev with | .bytes t => t.drop 8 != listing && t != be 8 0 ++ older.json | _ => false : Bool) ↔ ¬ feed.Admits g.now x := by
    simp only [Feed.Admits, feed, listing_eq]
    cases x.ev <;> simp [event, eventV, BEvent.plain, Event.map]
  by_cases q : cl.stage = .idle ∨ 300 < x.jitter ∨ cl.stage = .list ∧ ¬ feed.Admits g.now x
  · simp only [Step, stack, dressed, box, Ctx.left, hall, a, b, d, e, Option.bind_some, Option.map_some]
    erw [if_pos q, if_pos (by erw [ad, ← D.now.2.2]; exact q)]; exact Lf.pure ⟨rfl, W.more (by omega)⟩
  rw [Step, left_go (Z := Z mac hm) b e q]
  simp only [stack, dressed, box, a, d, Option.bind_some, Option.map_some]
  rw [if_neg (by erw [ad, ← D.now.2.2]; exact q)]
  obtain ⟨r, rd⟩ := read_at (cf := c) W (j := x.jitter) (by omega)
  rw [st, ← r, W.rest.2.1]
  exact of_ends (answers W n a b d (fun z => q (.inl (D.now.2.2.trans z))) rd x)

theorem starts (W : World N w t g T) (hs : w.seats h = some s) (cu : (w.users s.owner).cfg = some cf) (d : Desks (cfgV (completed cf.1)) h s cl (T.1.1 s.owner))
    {now : U64} (rd : Ind.Reads 300 w.now cf.2 now) (lo : now.val < 8280000) (f : Str) {sh} (l : sh < 3) (ns : ¬ (s.started ∧ s.op ≠ 0)) (e : s.op = 0 → s.mem.shown → sh = s.shelf) :
    let s₀ := { s with started := true, began := now.val, drawn := false, opened := [], shelf := sh }
    let s' := s₀.enter {} (start (cfgV (completed cf.1)) s.mem s.op (bv f) s.site now.val) now.val
    let o := finish {} h now.val (w, if decide (s.op = 3) then { s' with stage := .barring } else s')
    let c := { cl with started := true, began := now.val, shelf := sh }
    Lf H (Ends N o.2) (dr o.1 t) (flat (Z mac hm).under (send cl.owner (.begin true (3 * h + sh) cl.op f cl.site.deref now) >>= fun next =>
      let c := next.elim { c with stage := .idle } fun y => let c' := c.plan y false now.val; if cl.op = 3#u8 then { c' with stage := .barring } else c'
      let o := next.bind fun _ => c.emit now
      pure (o, g.set h { c with dead := o.isNone })) T) := by
  obtain ⟨⟨a, σ⟩, k⟩ := T
  obtain ⟨sc, -⟩ := valid_set (W.valid _ _ cu).1
  obtain ⟨gd, ow, tk, t0, mm, -, np, nh, ns', nw, f3⟩ := good_start (m := s.mem) sc s.op (bv f) s.site now.val
  generalize hy : (start (cfgV (completed cf.1)) s.mem s.op (bv f) s.site now.val : Next L ℕ Unit Purse) = y at *
  intro s₀ s' o c
  have me (i) (li : i < 3) : ((a s.owner).seats true (3 * h + i)).mem = s.mem ∨ i ≠ sh ∧ s.mem.shown := by
    rcases d.mem i li with x | ⟨x, z | z⟩
    exacts [.inl x, (ns z).elim, .inr ⟨e (by_contra fun o => by simp [d.kind.1.3 o] at z) z ▸ x, z⟩]
  obtain ⟨z, se, si, pl, dz, -, alt⟩ := seat_eq (mac := mac) (hm := hm) (s := s₀) sc gd (a s.owner) (3 * h + sh)
    (b := ⟨.idle, .List, none, now, 0, false, []⟩) now σ k rfl rfl rfl
  have al : (s'.mem, s'.pos, s'.todo) = y := alt.resolve_right fun x => by
    have := x.2; revert this ns' np; cases y.2.2 <;> simp [raises, posts]
  have m₁ : s'.mem = y.1 := congrArg (·.1) al
  have p₁ : s'.pos = y.2.1 := congrArg (·.2.1) al
  have u₁ : s'.todo = y.2.2 := congrArg (·.2.2) al
  have o3 : cl.op = 3#u8 ↔ s.op = 3 := by rw [← d.same.2.1]; exact ⟨fun e => e ▸ rfl, fun e => UScalar.eq_of_val_eq e⟩
  let T' : Back := ((update a s.owner { a s.owner with seats := put (a s.owner).seats true (3 * h + sh) z }, σ), k)
  have E : flat (Z mac hm).under (send cl.owner (.begin true (3 * h + sh) cl.op f cl.site.deref now)) ((a, σ), k) = (fun r => (some r, T')) <$> shows s'.todo := by
    rw [under_send, d.same.1]
    simp only [Ctx.one, simulate, show (a s.owner).cfg = some (cf.1, cf.2.val) by rw [(W.both.1 _).cfg, cu]; rfl]
    rw [if_pos ⟨W.both.2.time ▸ rd, Nat.zero_le _, lo⟩, d.same.2.1, (me sh l).resolve_right (·.1 rfl),
      show bytesV cl.site.deref.val = s.site by simpa [alloc.vec.Vec.deref] using d.same.2.2.1]
    erw [show start (cfgV (completed cf.1)) s.mem s.op (bv f) s.site now.val = erN y from hy ▸ (map_start ..).symm, se, Functor.map_map]
    rfl
  have ws : w.set h s = w := by simp [St.set, ← hs]
  have bo : Both w T' := ⟨fun n => by
    by_cases x : n = s.owner
    · subst x; have := W.both.1 s.owner; simp only [T', update_self]; exact ⟨this.1, this.2, this.3, this.4, this.5, this.6⟩
    · simp only [T', update_of_ne x]; exact W.both.1 n, W.both.2⟩
  rw [Ind.flat_bind, E, bind_map_left]
  simp only [Ind.flat_pure', bind_pure_comp, Option.elim, Option.bind, o3]
  have := finishes (H := H) (s := s) (cl := c) (g' := g) (dw := false) (now := now) (s' := s') (T' := T') (ws.symm ▸ W) cu (3 * h + sh) (by omega)
    ⟨⟨rfl, rfl, rfl⟩, fun n x => ⟨rfl, update_of_ne x ..⟩, ⟨rfl, rfl, rfl⟩, fun j x => by simp only [T', update_self]; exact Tok.Ind.put_other _ _ (by simp [x]), by simp⟩ rfl
    (N' := N) ⟨bo, W.pure.frame (h := h) (fun _ => rfl) rfl (fun j x => update_of_ne x ..) (fun v x => .inl (by
        simp only [St.set, update_self, Option.some.injEq] at x; subst x; rw [p₁, u₁]; exact ⟨ow, nw⟩)) le_rfl,
      by rw [show (T'.1.1 s'.owner).seats true (3 * h + s'.shelf) = z from (by simp [T', put_self] : (T'.1.1 s.owner).seats true (3 * h + sh) = z)]; exact si,
      ⟨fun x => p₁ ▸ t0 x, fun x => ⟨fun v => x (tk (p₁ ▸ v)).1, u₁ ▸ nh⟩,
        fun x => by rw [m₁, mm fun v => x (tk v).1]; exact d.kind.1.3 x⟩, fun x v => (nh x (u₁ ▸ v)).elim⟩ pl (.inl rfl)
    ⟨d.same.1, d.same.2.1, d.same.2.2.1, rfl, rfl, rfl, d.same.2.2.2.2.2.2⟩ ⟨l, lo.trans (by decide)⟩ (fun x => (d.kind.2 x).1) (fun i li => ?_) (fun x => ?_)
    (fun n => ⟨rfl, rfl, rfl, (W.users n).2.2.2⟩) ⟨rfl, rfl, W.rest.2.2.1, W.rest.2.2.2.1, fun _ => rfl⟩ (decide (s.op = 3)) fun x => ?_
  · by_cases u : s.op = 3
    · simp only [o, u, decide_true, if_true] at this ⊢; exact this
    · simp only [o, u, decide_false, Bool.false_eq_true, if_false] at this ⊢; exact this
  · by_cases q : i = sh
    · subst q; left; simp only [T', update_self, put_self]; exact si.mem
    simp only [T', update_self, Tok.Ind.put_other _ _ (show ¬ (true = true ∧ 3 * h + i = 3 * h + sh) by omega)]
    by_cases o : s.op = 0
    swap; · exact .inr ⟨q, .inl ⟨rfl, o⟩⟩
    by_cases v : Taking y.2.1
    · exact .inr ⟨q, .inr (m₁ ▸ (tk v).2.2)⟩
    · rw [m₁, mm v]; exact (me i li).imp_right fun x => ⟨q, .inr x.2⟩
  · by_cases o : s.op = 0
    · refine .inr (m₁ ▸ (tk ((t0 o).resolve_left fun v => ?_)).2.2)
      have := x o; rw [u₁] at this; rw [v] at gd; revert gd this; cases y.2.2 <;> simp [Good, Action.ends]
    · exact .inl ⟨rfl, o⟩
  · have := of_decide_eq_true x
    exact ⟨this, by rw [f3 this] at gd; exact u₁.trans gd⟩

theorem step_start (W : World N w t g T) (f j) : Step mac hm H N (.start h f j) ((w, t), ()) (g, T) := by
  obtain ⟨s, cl, c, a, b, d, e, D⟩ | ⟨a, b⟩ := W.find h
  swap; · simp only [Step, stack, dressed, box, Ctx.left, hall, a, b]; exact Lf.pure ⟨rfl, W⟩
  obtain ⟨sc, -, st, -⟩ := valid_set (W.valid _ _ d).1
  have op (k : U8) : cl.op = k ↔ s.op = k.val := by rw [← D.same.2.1]; exact ⟨fun e => e ▸ rfl, fun e => UScalar.eq_of_val_eq e⟩
  have o0 : cl.op = 0#u8 ↔ s.op = 0 := op _
  have o1 : cl.op = 1#u8 ↔ s.op = 1 := op _
  have o3 : cl.op = 3#u8 ↔ s.op = 3 := op _
  have fl : f.length = (bv f).length := by simp [bytesV]
  have gn : g.now.1 = w.now := congrArg _ W.rest.2.1
  simp only [Step, stack, dressed, box, Ctx.left, hall, a, b, d, e, Option.bind_some, Option.map_some]
  have c₁ : (j ≤ 300 ∧ Within lim 600 g.now.1 ∧ (cl.stage = .idle ∨ cl.op = 0#u8) ∧ cl.dead = false) ↔
      j ≤ 300 ∧ w.now + 900 < 8280000 ∧ (s.stage = .idle ∨ s.op = 0) ∧ s.dead = false := by
    rw [gn, D.now.2.2, D.now.2.1, o0]; simp [Within, lim]
  by_cases q : j ≤ 300 ∧ w.now + 900 < 8280000 ∧ (s.stage = .idle ∨ s.op = 0) ∧ s.dead = false
  swap; · erw [if_pos q, if_pos (mt c₁.1 q)]; exact Lf.pure ⟨rfl, W⟩
  erw [if_neg (not_not.2 q), if_neg (not_not.2 (c₁.2 q))]
  obtain ⟨r, rd⟩ := read_at (cf := c) W q.1
  erw [← r, gn]
  have lo : (Visits.reading w.now c.2 j).val < 8280000 := by have := (W.valid _ _ d).2.2; omega
  generalize Visits.reading w.now c.2 j = now at *
  generalize hx : ((bv f).headD 0).toNat = x
  have c₂ : (cl.started ∧ cl.op ≠ 0#u8 ∨ cl.op = 1#u8 ∧ ¬ (3600 ≤ now.val % day ∧ now.val % day < day - 7200) ∨ cl.op = 3#u8 ∧ ¬ (f.length = 1 ∧ x < 3)) ↔
      s.started ∧ s.op ≠ 0 ∨ s.op = 1 ∧ ¬ ({} : Mach L).due now.val ∨ s.op = 3 ∧ ¬ ((bv f).length = 1 ∧ x < 3) := by
    simp only [D.same.2.2.2.1, ne_eq, o0, o1, o3, fl, decide_eq_true_eq]
  by_cases z : s.started ∧ s.op ≠ 0 ∨ s.op = 1 ∧ ¬ ({} : Mach L).due now.val ∨ s.op = 3 ∧ ¬ ((bv f).length = 1 ∧ x < 3)
  · erw [if_pos z, if_pos (c₂.2 z)]; exact Lf.pure ⟨rfl, W⟩
  erw [if_neg z, if_neg (mt c₂.1 z)]
  have uw (n) (T : Back) : flat (Z mac hm).under (whole n) T = pure (T.1.1 n, T) := rfl
  have ns : ¬ (s.started ∧ s.op ≠ 0) := fun y => z (.inl y)
  have sh : (if cl.op = 3#u8 then x else if cl.op = 1#u8 then (now.val / day + 1) % 3 else if ((T.1.1 cl.owner).seats true (3 * h + cl.shelf)).mem.shown then cl.shelf else now.val / day % 3) =
      if s.op = 3 then x else if s.op = 0 ∧ s.mem.shown then s.shelf else (now.val / day + if s.op = 1 then 1 else 0) % 3 := by
    have k := D.kind.1.3
    rw [D.same.1, D.same.2.2.2.2.1, (D.mem _ D.small.1).resolve_right (·.1 rfl)]
    simp only [o1, o3]
    by_cases u : s.op = 0 <;> by_cases v : s.op = 1 <;> simp_all
  rw [Ind.flat_bind, uw, pure_bind, sh, st]
  simp only [and_true]
  have := starts (mac := mac) (hm := hm) (H := H) W a d D rd lo f (sh := if s.op = 3 then x else if s.op = 0 ∧ s.mem.shown then s.shelf else (now.val / day + if s.op = 1 then 1 else 0) % 3)
    (by split_ifs with u; exacts [(not_not.1 fun y => z (.inr (.inr ⟨u, y⟩))).2, D.small.1, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)]) ns (fun u v => by simp [u, v])
  simp only [decide_eq_true_eq] at this
  exact of_ends this

theorem mem_eq (W : World N w t g T) {n} (cu : (w.users n).cfg = some cf) :
    (w.users n).mem ({} : Mach L) w.newest w.now cf = (g.users n).mem day (T.1.1 n) g.newest g.now.1 cf := by
  have a := W.both.1 n; have u := W.users n
  obtain ⟨-, -, st, -⟩ := valid_set (W.valid _ _ cu).1
  simp only [Holder.mem, Shelf.mem, a.dir, a.stock, u.2.1, u.2.2.2, W.rest.2.1, W.rest.2.2.2.1, st, erW, Wallet.map, List.countP_map]
  rfl

theorem World.now (W : World N w t g T) {x} (l : x < 2 ^ 62) : World N { w with now := x } t { g with now := (x, ()) } ((T.1.1, { T.1.2 with time := x }), T.2) :=
  ⟨W.users, ⟨W.rest.1, rfl, W.rest.2.2.1, W.rest.2.2.2.1, l⟩, ⟨W.both.1, rfl, W.both.2.2, W.both.2.3, W.both.2.4, W.both.2.5, W.both.2.6, W.both.2.7⟩,
    W.pure.frame (h := 0) (fun _ => rfl) rfl (fun _ _ => rfl) (fun _ e => .inr ⟨_, e, rfl, rfl, rfl, rfl⟩) le_rfl, W.valid, W.blank, W.free, W.seats⟩

theorem step_ask (W : World N w t g T) (x) : Step mac hm H N (.ask x) ((w, t), ()) (g, T) := by
  obtain ⟨⟨a, σ⟩, k⟩ := T
  have e : feed.pass x g.now = (x.elim (fun t => if w.now < t ∧ t < 2 ^ 62 then t else w.now) fun _ => w.now, ()) := by
    rw [W.rest.2.1]; cases x; exacts [by simp only [Feed.pass, Sum.elim]; exact (apply_ite (·, ()) ..).symm, rfl]
  have l : w.now ≤ x.elim (fun t => if w.now < t ∧ t < 2 ^ 62 then t else w.now) (fun _ => w.now) ∧
      x.elim (fun t => if w.now < t ∧ t < 2 ^ 62 then t else w.now) (fun _ => w.now) < 2 ^ 62 := by
    have := W.rest.2.2.2.2
    cases x <;> simp only [Sum.elim]; (split <;> omega); omega
  simp only [Step, stack, dressed, box, Ctx.left, hall]
  erw [e, Ind.flat_map, Ind.flat_call]
  generalize x.elim (fun t => if w.now < t ∧ t < 2 ^ 62 then t else w.now) (fun _ => w.now) = y at l
  refine Lf.pure ⟨congrArg ((y, ()), ·) W.rest.2.2.1.symm, ?_⟩
  show World N _ t _ ((a, { σ with time := max σ.time y }), k)
  rw [max_eq_right (W.both.2.time.trans_le l.1)]
  exact W.now l.2

theorem step_look (W : World N w t g T) (n) : Step mac hm H N (.look n) ((w, t), ()) (g, T) := by
  refine Lf.pure ⟨?_, W⟩
  show (w.users n).cfg.map _ = (g.users n).cfg.map _
  rw [(W.users n).1]
  rcases e : (w.users n).cfg with _ | c
  exacts [rfl, congrArg (fun m => some (c.1, m)) (mem_eq W e)]

theorem step_make (W : World N w t g T) (n op site) : Step mac hm H N (.make n h op site) ((w, t), ()) (g, T) := by
  have c : (g.clerks h = none ∧ (g.users n).cfg.isSome ∧ op ∈ [0#u8, 1#u8, 3#u8]) ↔ (w.seats h).isNone ∧ (w.users n).cfg.isSome ∧ op.val ∈ [0, 1, 3] := by
    rw [(W.users n).1]
    refine and_congr ?_ (and_congr_right' ?_)
    · obtain ⟨_, _, _, a, b, -⟩ | ⟨a, b⟩ := W.find h <;> simp [a, b]
    · have e (k : U8) : op = k ↔ op.val = k.val := ⟨fun e => e ▸ rfl, UScalar.eq_of_val_eq⟩
      simp only [List.mem_cons, List.not_mem_nil, e]; rfl
  simp only [Step, stack, dressed, box, Ctx.left, hall]
  by_cases q : (w.seats h).isNone ∧ (w.users n).cfg.isSome ∧ op.val ∈ [0, 1, 3]
  swap; · erw [if_neg q, if_neg (mt c.1 q)]; exact Lf.pure ⟨rfl, W⟩
  erw [if_pos q, if_pos (c.2 q)]
  obtain ⟨cf, cu⟩ := Option.isSome_iff_exists.1 q.2.1
  have fr := W.free h (Option.isNone_iff_eq_none.1 q.1)
  refine Lf.pure ⟨rfl, W.users, W.rest, W.both.set .., W.pure.frame (h := h) (fun _ => rfl) rfl (fun j x => update_of_ne x ..) (fun v x => .inl ?_) le_rfl,
    W.valid, W.blank, fun j x => ?_, fun j z x => ?_⟩
  · simp only [St.set, update_self, Option.some.injEq] at x; subst x; exact ⟨rfl, nofun⟩
  · have ne : j ≠ h := by rintro rfl; simp [St.set] at x
    simp only [St.set, update_of_ne ne] at x
    exact ⟨(update_of_ne ne ..).trans (W.free j x).1, (W.free j x).2⟩
  · by_cases e : j = h
    · subst e
      simp only [St.set, update_self, Option.some.injEq] at x; subst x
      exact ⟨_, cf, update_self .., cu, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨Nat.zero_lt_succ _, Nat.two_pow_pos _⟩, fun i l => .inl (fr.2 n i l),
        ⟨⟨fun _ => .inl rfl, fun _ => ⟨nofun, nofun⟩, fun _ => rfl⟩, fun _ => ⟨rfl, .inl rfl⟩⟩, absurd rfl⟩
    simp only [St.set, update_of_ne e] at x
    obtain ⟨c, k, a, b, d⟩ := W.seats j z x
    exact ⟨c, k, (update_of_ne e ..).trans a, b, d⟩

theorem step_setup (W : World N w t g T) (n c lead) : Step mac hm H N (.setup n c lead) ((w, t), ()) (g, T) := by
  obtain ⟨⟨a, σ⟩, k⟩ := T
  obtain ⟨y, ry, hy⟩ := WP.spec_imp_exists (roomy_spec c)
  have rm : val (desk.roomy c) = some true ↔ 86400 ≤ c.period.val ∧ c.period.val ≤ 2 ^ 32 ∧ 2 * c.cells.length ≤ c.failures.val := by
    rw [← hy, ry]; simp [val]
  have sa := W.both.1 n
  simp only [Step, stack, dressed, box, Ctx.left, hall]
  by_cases q : (w.users n).cfg = none ∧ w.count < 9 ∧ lead.val ≤ 600 ∧ valid c ∧ (True → c.cells.length ≤ c.failures.val / 2)
  · have v := q.2.2.2.1
    simp only [valid, decide_eq_true_eq] at v
    erw [if_pos q, if_pos ⟨(W.users n).1.trans q.1, ⟨W.rest.1 ▸ q.2.1, v.1, v.2.1, q.2.2.1, v.2.2.1, v.2.2.2.1⟩,
      rm.2 (by have := q.2.2.2.2 trivial; rw [v.2.2.2.1, day]; omega)⟩, Ind.flat_map, under_send]
    simp only [Ctx.one, simulate]
    erw [if_pos ⟨by rw [sa.cfg, q.1]; rfl, ⟨W.both.2.users ▸ q.2.1, v.1, trivial⟩, v.2.2.2.2⟩]
    have us (i) : let u := (w.store n { cfg := some (c, lead) }).users i; i ≠ n ∧ u = w.users i ∨ i = n ∧ u = { cfg := some (c, lead) } := by
      by_cases e : i = n <;> simp [St.store, e]
    have bl := W.blank n q.1
    have ow (j s) (e : w.seats j = some s) : s.owner ≠ n := fun z => by
      obtain ⟨_, _, -, b, -⟩ := W.seats j s e; rw [z, q.1] at b; cases b
    refine Lf.pure ⟨rfl, fun i => ?_, ⟨congrArg (· + 1) W.rest.1, W.rest.2⟩, ⟨fun i => ?_, W.both.2.1, congrArg (· + 1) W.both.2.2, W.both.2.3, W.both.2.4, W.both.2.5, W.both.2.6, W.both.2.7⟩,
      W.pure.frame (h := 0) (fun i => ?_) rfl (fun _ _ => rfl) (fun _ e => .inr ⟨_, e, rfl, rfl, rfl, rfl⟩) le_rfl, fun i z e => ?_, fun i e => ?_, fun j e => ?_, fun j s e => ?_⟩
    · have := W.users i
      by_cases e : i = n <;> simp_all [St.store, Hall.store, Ind.ack]
    · by_cases e : i = n
      · subst e; simp only [St.store, update_self]; rw [bl] at sa; exact ⟨sa.1, sa.2, sa.3, sa.4, sa.5, rfl⟩
      · simp only [St.store, update_of_ne e]; exact W.both.1 i
    · rcases us i with ⟨-, e⟩ | ⟨rfl, e⟩ <;> erw [e]; rw [bl]
    · rcases us i with ⟨-, u⟩ | ⟨rfl, u⟩ <;> erw [u] at e
      exacts [W.valid i z e, by cases e; exact ⟨q.2.2.2.1, trivial, q.2.2.1⟩]
    · rcases us i with ⟨-, u⟩ | ⟨rfl, u⟩ <;> erw [u] at e ⊢
      exacts [W.blank i e, nomatch e]
    · refine ⟨(W.free j e).1, fun i x l => ?_⟩
      have := (W.free j e).2 i x l
      by_cases u : i = n
      · subst u; simpa only [update_self] using this
      · simpa only [update_of_ne u] using this
    · obtain ⟨cl, z, b, u, d⟩ := W.seats j s e
      exact ⟨cl, z, b, by simpa only [St.store, update_of_ne (ow j s e)] using u, by simpa only [update_of_ne (ow j s e)] using d⟩
  · erw [if_neg q]
    split <;> rename_i p
    swap; · exact Lf.pure ⟨rfl, W⟩
    erw [Ind.flat_map, under_send]
    simp only [Ctx.one, simulate]
    erw [if_neg fun z => q ⟨(W.users n).1.symm.trans p.1, W.rest.1 ▸ p.2.1.1, p.2.1.2.2.2.1,
      by simp only [valid, decide_eq_true_eq]; exact ⟨p.2.1.2.1, p.2.1.2.2.1, p.2.1.2.2.2.2.1, p.2.1.2.2.2.2.2, z.2.2⟩, fun _ => by have := (rm.1 p.2.2).2.2; omega⟩]
    refine Lf.pure ⟨rfl, ?_⟩
    show World N w t g ((update a n (a n), σ), k)
    rwa [update_eq_self]

theorem self_cl {G RG α} (c : M₀.Adv G RG α) : classical M₀ c = c := by
  induction c with
  | pure a => rfl
  | query q k ih => rcases q with (e | e) | q; exacts [e.elim, e.elim, congrArg (Comp.query _) (funext ih)]
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem World.init : World 0 {} (fun _ => none) { now := (0, ()) } ((fun _ => {}, {}), {}) :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, Nat.two_pow_pos _⟩,
    ⟨fun _ => ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => Nat.zero_le _, rfl⟩, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩, .init,
    fun _ _ e => (nomatch e), fun _ _ => rfl, fun _ _ => ⟨rfl, fun _ _ _ => rfl⟩, fun _ _ e => nomatch e⟩

theorem tie (A : Game M₀ lists Bool) {m} (hA : Calls A cost m) (hm : m < 2 ^ 50) :
    game (plain L) A = simulated lim 300 (fun _ => True) K toyX 3#u8 toyShort toyMac (coarse feed lim 600 day fine A) := by
  have one (sc : Secrets) : withCore toyX false (lim.stores * lim.failures * lim.windows : ℕ)
      ((Ind.simulator lim 300 (fun _ => True) 3#u8 K toyX.one toyShort (macOf toyMac) M₀ Unit).play (coarse feed lim 600 day fine A)) = game (plain L) A := by
    have c := close_at Pointwise.rom (A := A) (f := stack (σ := Unit) nofun (dressed {} valid)) (g := (Z (macOf toyMac) fun _ _ => rfl).left)
      (fun H n y z => ∃ N, N + 16 * n < 2 ^ 60 ∧ Tied N y z) (fun _ => False) (fun _ _ _ _ x => x.elim)
      (fun H _ q n ⟨⟨w, t⟩, _⟩ ⟨g, T⟩ ⟨N, b, W⟩ => by
        have : Step (macOf toyMac) (fun _ _ => rfl) H (N + 16 * cost q) q ((w, t), ()) (g, T) := by
          cases q
          exacts [step_setup W _ _ _, step_make W _ _ _, (step_start W _ _).mono fun _ _ e => ⟨e.1, e.2.more (Nat.le_add_right ..)⟩,
            step_go W (by simp only [cost] at b; omega) _, step_ask W _, step_look W _]
        exact this.mono fun _ _ e => .inr ⟨e.1, _, by omega, e.2⟩) hA
      (s := (({}, fun _ => none), ())) (t := ({ now := (0, lists.init) }, (fun _ => {}, {}), {}))
      fun H => ⟨0, by omega, World.init⟩
    rw [pr_eq_zero (by simp)] at c
    rw [withCore, Simulator.play, serve_stack _ _ (simulator_cl (M := M₀) K lim 300 3#u8 (macOf toyMac) toyShort _ toyX.one), coarse, game,
      serve_stack _ (dressed (plain L) valid) (k' := dressed (plain L) valid) fun _ _ => (self_cl _).symm]
    erw [serve_stack _ _ (hall_cl (M := M₀) feed lim 600 day fine)]
    exact (close_zero c).symm
  simp only [Ind.simulated, keying, one, PMF.bind_const]

/-- The plain member is the ideal client with its simulator. -/
theorem plain_ideal (A : Game M₀ lists Bool) {m} (hA : Calls A cost m) (hm : m < 2 ^ 50) :
    game (plain L) A = idealized feed lim 600 day K fine toyX 3#u8 toyShort A :=
  (tie A hA hm).trans (refines toyX feed lim 600 day K fine _ _ toyMac _ _ A m Pointwise.rom (fun H _ => toy_keeps H) consistent rfl hA (by omega)).1

theorem plain_swap (A) {m} (hA : ∀ b, Calls (exchanged lists 600 day b A) cost m) (hm : m < 2 ^ 50) :
    game (plain L) (exchanged lists 600 day false A) = game (plain L) (exchanged (α := Bool) lists 600 day true A) := by
  rw [plain_ideal _ (hA _) hm, plain_ideal _ (hA _) hm, idealized, idealized, (facts feed lim 600 day K _ le_rfl).1]

theorem plain_single (A) {m} (hA : ∀ b, Calls (single lists 600 day b A) cost m) (hm : m < 2 ^ 50) :
    game (plain L) (single lists 600 day false A) = game (plain L) (single (α := Bool) lists 600 day true A) := by
  rw [plain_ideal _ (hA _) hm, plain_ideal _ (hA _) hm, idealized, idealized, (facts feed lim 600 day K _ le_rfl).2.1]

theorem plain_spread (A) {m} (hA : Calls (spread 600 day K A) cost m) (hm : m < 2 ^ 50) : game (plain L) (spread 600 day K A) true = 0 := by
  rw [plain_ideal _ hA hm, idealized, (facts feed lim 600 day K _ le_rfl).2.2, withCore, serve_map, Functor.map_map]
  erw [run_map']
  simp [PMF.map_apply]

end Sylvanite.Tok.Desk.Weak
