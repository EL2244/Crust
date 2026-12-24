import Refine.Nilas.Proof.Seeded.Twin
import Refine.Nilas.Proof.Seeded.Book
import Common.Tools.Law
/-! # The game on the streams and the core on the real box: the relation, and the moves that draw nothing -/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas Classical Function
open Refine.Nilas.Code

variable (weak : Bool) (K : ℕ) (u : (c : Cell) → c.Ans) {Y : Setting} (C : Calls Y) (g : Y.Table) (a : Rho × Mat)
/-- The real box at the tables `u`. -/
def boxAt : (x : Ask ⊕ Empty) → Desk → PMF (Two Ask.Reply Nothing x × Desk)
  | .inl x, d => Common.fixed u (realHost weak K x d)
  | .inr e, _ => e.elim
def onGame (x : Move Y) (s : State) : PMF (x.Reply × State) := Common.fixed g (host weak C.X (C.O g a) u x s)
abbrev onCore : (x : Move Y) → Core × Desk → PMF (x.Reply × Core × Desk) := under (boxAt weak K u) (coreHost weak C g)
theorem law_step (c : Core) (x : Code.Move Y) (d : Desk) :
    lawWith (boxAt weak K u) (step C g c x) d = (onCode C g c.a x c.code).map (·, d) := by
  unfold step onCode
  induction Code.host C.X (C.O g c.a) x c.code with
  | ret v => exact (PMF.pure_map (·, d) v).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _

/-- The records of the runs, the lines and the desk. -/
structure Noted (s : Code.State) (c : Core) (d : Desk) : Prop where
  length : d.shares.length = c.lines.length
  shares : ∀ ℓ : ℕ, ∀ L ∈ c.lines[ℓ]?, ∃ D, d.shares[ℓ]? = some (handle weak L.p ℓ, L.rest, D) ∧ ∀ r ∈ s.runs ℓ, ∀ r' ∈ c.code.runs ℓ,
    r.share.2 = D ∧ (r.share, r.nonces) = L.drawn weak (u (.inr (handle weak L.p ℓ))) (hedgeOf D) (r'.share, r'.nonces)
  shown : ∀ h ∈ d.shown, if weak then h ∈ c.code.corrupt else ∃ L ∈ c.lines[h]?, L.p ∈ c.code.corrupt
  nonces : ∀ e ∈ d.nonces, ∃ L ∈ c.lines[e.1]?, ∃ j < L.seeds.length, e.2.1.drop 128 = Nilas.le 4 j
structure Inv (ps : List Party) (n : ℕ) (s : State) (c : Core) (d : Desk) : Prop where
  (at' : c.a = a) (ok : c.ok) (parties : c.code.parties = ps) (twin : Twin C g a ps s.code c.code)
  (alike : Alike ps s.code.parties)
  (lasting : ∀ p : ℕ, ∀ x ∈ s.code.parties[p]?, x.lasting = if weak then u (.inr p) else 0)
  (hedged : Hedged s.code) (sound : Sound C g a ps c.code) (booked : Booked Y c.lines c.code)
  (offered : ∀ e, e ∈ s.offered ↔ e ∈ c.lines.map fun L => (L.p, L.rest))
  (room : ps.length + c.code.next + n ≤ K) (noted : Noted weak u s.code c d)
abbrev Goes (ps : List Party) (n : ℕ) (x : Move Y) (s : State) (c : Core) (d : Desk) : Prop :=
  Coupled (fun r r' => r.1 = r'.1 ∧ Inv weak K u C g a ps n r.2 r'.2.1 r'.2.2) 1 0 (onGame weak u C g a x s)
    (onCore weak K u C g x (c, d))

variable {weak K u C g a} {ps : List Party} {n : ℕ} {s : State} {c : Core} {d : Desk}
theorem Twin.same {s s' : Code.State} (h : Twin C g a ps s s') : s.corrupt = s'.corrupt ∧ s.next = s'.next ∧ s.log = s'.log ∧
    s.coins = s'.coins ∧ s.broke = false ∧ s'.broke = false ∧ ∀ ℓ, (s.runs ℓ).map (·.p) = (s'.runs ℓ).map (·.p) := by
  obtain ⟨gh, t, m, r, r'⟩ := h
  refine ⟨r.corrupt.trans r'.corrupt.symm, r.next.trans r'.next.symm, r.log.trans r'.log.symm, r.coins.trans r'.coins.symm,
    r.sound, r'.sound, fun ℓ => ?_⟩
  have h := r.runs ℓ
  have h' := r'.runs ℓ
  simp only [dress] at h h'
  rcases e1 : s.runs ℓ with _ | x <;> rcases e2 : s'.runs ℓ with _ | x' <;> rcases e3 : t.runs ℓ with _ | y <;>
    rcases e4 : m.runs ℓ with _ | z <;> rw [e1, e3, e4] at h <;> rw [e2, e3, e4] at h' <;> first | exact h.elim | exact h'.elim | rfl | skip
  exact congrArg some (h.1.symm.trans h'.1)
theorem onRun_corrupt {s : Code.State} {ℓ f} : (onRun ℓ s f).2.corrupt = s.corrupt := by
  unfold onRun; split
  · split; · rfl
    split <;> rfl
  · rfl
theorem quiet_corrupt {x : Code.Move Y} (hx : Quiet x) {s : Code.State} {y} (hy : y ∈ (onCode C g a x s).support) :
    y.2.corrupt = s.corrupt := by
  cases x with
  | point z => cases (PMF.mem_support_pure_iff ..).1 hy; rfl
  | offer => exact hx.elim
  | commit => exact hx.elim
  | corrupt => exact hx.elim
  | «open» ℓ request τ => cases (PMF.mem_support_pure_iff ..).1 hy; split; exacts [onRun_corrupt, rfl]
  | answer ℓ n request => cases (PMF.mem_support_pure_iff ..).1 hy; exact onRun_corrupt
  | reveal ℓ n request ctx M =>
    cases (PMF.mem_support_pure_iff ..).1 hy
    have := onRun_corrupt (s := s) (ℓ := ℓ) (f := @reveal (C.X (C.O g a)) n request ctx M)
    split
    · next e _ => rw [e] at this; exact this
    · exact this
  | finish ℓ request =>
    obtain ⟨rnd, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    cases (PMF.mem_support_pure_iff ..).1 hy
    have := onRun_corrupt (s := s) (ℓ := ℓ) (f := @finish (C.X (C.O g a)) request rnd)
    split
    · next e _ => rw [e] at this; exact this
    · exact this
  | other p ctx M =>
    simp only [onCode, Code.host] at hy
    split at hy
    · split at hy
      · obtain ⟨rnd, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
        cases (PMF.mem_support_pure_iff ..).1 hy
        split <;> rfl
      · cases (PMF.mem_support_pure_iff ..).1 hy; rfl
    · cases (PMF.mem_support_pure_iff ..).1 hy; rfl

/-- A quiet move, after which the core's lines are `f y`. They differ from the old ones in key ids alone. -/
theorem goes_quiet (H : Claim) (ok : Y.Ok) (good : Good C g a ps) {x : Code.Move Y} (hx : Quiet x) (h : Inv weak K u C g a ps n s c d)
    (f : x.Reply → List Line) (hf : ∀ y (ℓ : ℕ), (f y)[ℓ]?.map (fun L => (L.p, L.rest, L.seeds)) = c.lines[ℓ]?.map fun L => (L.p, L.rest, L.seeds))
    (hb : ∀ y ∈ (onCode C g a x c.code).support, Booked Y (f y.1) y.2 ∧ ghost y.2 = ghost c.code ∧ y.2.next = c.code.next) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv weak K u C g a ps n r.2 r'.2.1 r'.2.2) 1 0
      ((onCode C g a x s.code).map fun r => (r.1, (⟨r.2, s.offered⟩ : State)))
      ((onCode C g a x c.code).map fun y => (y.1, { c with code := y.2, lines := f y.1 }, d)) := by
  refine Coupled.map ((coupled_support (twin_quiet C g a H ok good hx h.twin h.alike (h.parties ▸ fun _ => rfl))).mono
    (fun y y' ⟨⟨e, tw⟩, hy, hy'⟩ => ⟨e, ?_⟩) le_rfl le_rfl)
  obtain ⟨k1, k2⟩ := quiet_keeps C g a hx hy
  obtain ⟨b1, b2, b3⟩ := hb y' hy'
  obtain ⟨gh, t, m, r, -⟩ := h.twin
  have back : ∀ ℓ : ℕ, ∀ L ∈ (f y'.1)[ℓ]?, ∃ L' ∈ c.lines[ℓ]?, L'.p = L.p ∧ L'.rest = L.rest ∧ L'.seeds = L.seeds := fun ℓ L hL => by
    have := hf y'.1 ℓ
    rw [Option.mem_def.1 hL] at this
    obtain ⟨L', e1, e2⟩ := Option.map_eq_some_iff.1 this.symm
    cases Prod.mk.inj e2 with | intro e2 e3 => exact ⟨L', e1, e2, Prod.mk.inj e3⟩
  have forth : ∀ ℓ : ℕ, ∀ L' ∈ c.lines[ℓ]?, ∃ L ∈ (f y'.1)[ℓ]?, L'.p = L.p ∧ L'.rest = L.rest ∧ L'.seeds = L.seeds := fun ℓ L' hL => by
    have := hf y'.1 ℓ
    rw [Option.mem_def.1 hL] at this
    obtain ⟨L, e1, e2⟩ := Option.map_eq_some_iff.1 this
    cases Prod.mk.inj e2.symm with | intro e2 e3 => exact ⟨L, e1, e2, Prod.mk.inj e3⟩
  have cor := quiet_corrupt hx hy'
  refine ⟨h.at', h.ok, (quiet_keeps C g a hx hy').1.trans h.parties, tw, k1 ▸ h.alike, k1 ▸ h.lasting,
    quiet_hedged H hx r h.hedged hy, sound_move C g a ps H ok good x h.sound y' hy', b1, fun e => (h.offered e).trans ?_,
    b3 ▸ h.room, h.noted.length.trans (h.booked.length.trans (b3.symm.trans b1.length.symm)), fun ℓ L hL => ?_, fun j hj => ?_,
    fun e he => ?_⟩
  · rw [List.mem_map, List.mem_map]
    simp only [List.mem_iff_getElem?]
    exact ⟨fun ⟨L', ⟨ℓ, hL⟩, e⟩ => (forth ℓ L' hL).elim fun L ⟨h1, h2, h3, _⟩ => ⟨L, ⟨ℓ, h1⟩, by rw [← h2, ← h3, e]⟩,
      fun ⟨L, ⟨ℓ, hL⟩, e⟩ => (back ℓ L hL).elim fun L' ⟨h1, h2, h3, _⟩ => ⟨L', ⟨ℓ, h1⟩, by rw [h2, h3, e]⟩⟩
  · obtain ⟨L', h1, h2, h3, h4⟩ := back ℓ L hL
    obtain ⟨D, e1, e2⟩ := h.noted.shares ℓ L' h1
    refine ⟨D, by rw [e1, h2, h3], fun x hx x' hx' => ?_⟩
    have q := congrFun b2 ℓ
    rw [ghost, ghost, Option.mem_def.1 hx'] at q
    obtain ⟨z', hz', q⟩ := Option.map_eq_some_iff.1 q.symm
    have q' := k2 ℓ x hx
    have some := h.twin.same.2.2.2.2.2.2 ℓ
    rw [hz'] at some
    obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.1 some
    rw [ghostOf, hz] at q'
    obtain ⟨w1, w2⟩ := e2 z hz z' hz'
    obtain ⟨q1, q2⟩ := Prod.mk.inj q'
    obtain ⟨-, q3⟩ := Prod.mk.inj q
    rw [q1, q2, ← q3, w2]
    exact ⟨w1, by rw [h2]; simp only [Line.drawn, h3, h4]⟩
  · have := h.noted.shown j hj
    dsimp only; rw [cor]
    split
    · rwa [if_pos ‹_›] at this
    · rw [if_neg ‹_›] at this
      obtain ⟨L', h1, h2⟩ := this
      obtain ⟨L, e1, e2, -⟩ := forth j L' h1
      exact ⟨L, e1, e2 ▸ h2⟩
  · obtain ⟨L', h1, j, h2, h3⟩ := h.noted.nonces e he
    obtain ⟨L, e1, -, -, e2⟩ := forth _ L' h1
    exact ⟨L, e1, j, e2 ▸ h2, h3⟩
theorem onCore_map {x : Move Y} {z : Code.Move Y} (f : z.Reply × Code.State → x.Reply × Core)
    (e : coreHost weak C g x c = f <$> step C g c z) :
    onCore weak K u C g x (c, d) = (onCode C g c.a z c.code).map fun y => ((f y).1, (f y).2, d) := by
  rw [onCore, under, e, lawWith_map, law_step, PMF.map_comp, PMF.map_comp]; rfl
theorem goes_plain (H : Claim) (ok : Y.Ok) (good : Good C g a ps) {x : Code.Move Y} (hx : Quiet x) (hp : Move.Plain x)
    (h : Inv weak K u C g a ps n s c d) : Goes weak K u C g a ps n (.code x) s c d := by
  have := goes_quiet H ok good hx h (fun _ => c.lines) (fun _ _ => rfl) fun y hy =>
    let k := plain_booked C g a ps H ok good h.sound h.booked x hp y hy; ⟨k.1, k.2.1, k.2.2.1⟩
  have e1 : onGame weak u C g a (.code x) s = (onCode C g a x s.code).map fun r => (r.1, (⟨r.2, s.offered⟩ : State)) := by
    cases x <;> first | exact hx.elim | exact hp.elim | exact fixed_bind ..
  have e2 : onCore weak K u C g (.code x) (c, d) = (onCode C g a x c.code).map fun y => (y.1, { c with code := y.2 }, d) := by
    rw [← h.at']
    refine onCore_map (x := .code x) (z := x) (fun y => (y.1, { c with code := y.2 })) ?_
    cases x <;> first | exact hx.elim | exact hp.elim | rfl
  rw [Goes, e1, e2]; exact this
theorem goes_open (H : Claim) (ok : Y.Ok) (good : Good C g a ps) (ℓ request τ) (h : Inv weak K u C g a ps n s c d) :
    Goes weak K u C g a ps n (.code (.open ℓ request τ)) s c d := by
  have := goes_quiet (x := .open ℓ request τ) H ok good trivial h (openLines g Y.T c.lines ℓ request τ) (fun y j => by
      unfold openLines
      split
      · split
        · rw [List.getElem?_modify]; cases c.lines[j]? <;> simp only [Option.map_eq_map, Option.map_none, Option.map_some]
          split <;> rfl
        · rfl
      · rfl) fun y hy =>
    let k := open_booked C g a ps H ok good h.sound h.booked ℓ request τ y hy; ⟨k.1, k.2.1, k.2.2.1⟩
  have e1 : onGame weak u C g a (.code (.open ℓ request τ)) s =
    (onCode C g a (.open ℓ request τ) s.code).map fun r => (r.1, (⟨r.2, s.offered⟩ : State)) := fixed_bind ..
  have e2 : onCore weak K u C g (.code (.open ℓ request τ)) (c, d) = (onCode C g a (.open ℓ request τ) c.code).map
      fun y => (y.1, { c with code := y.2, lines := openLines g Y.T c.lines ℓ request τ y.1 }, d) := by
    rw [← h.at']
    exact onCore_map (x := .code (.open ℓ request τ)) (z := .open ℓ request τ)
      (fun y => (y.1, { c with code := y.2, lines := openLines g Y.T c.lines ℓ request τ y.1 })) rfl
  rw [Goes, e1, e2]; exact this

/-! ## A corruption -/
theorem law_show {h : ℕ} (hh : h < K) (d : Desk) : lawWith (boxAt weak K u) (box' (.show h)) d = PMF.pure
    ((u (.inr h), fun ℓ => if d.Under h ℓ then hedgeOf (d.bytes ℓ) else 0), { d with shown := h :: d.shown }) := by
  rw [box', lawWith_call, boxAt, realHost, if_pos hh]; rfl
theorem law_shows {α β : Type} (k : α → ℕ) (f : α → Dig × (ℕ → Dig) → β) (l : List α) (hl : ∀ x ∈ l, k x < K) (d : Desk) :
    lawWith (boxAt weak K u) (l.mapM fun x => f x <$> box' (.show (k x))) d = PMF.pure
      (l.map fun x => f x (u (.inr (k x)), fun ℓ => if d.Under (k x) ℓ then hedgeOf (d.bytes ℓ) else 0),
        { d with shown := (l.map k).reverse ++ d.shown }) := by
  induction l generalizing d with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons, lawWith_seq, lawWith_map, law_show (hl x List.mem_cons_self), PMF.pure_map, PMF.pure_bind, lawWith_seq,
      ih fun y hy => hl y (List.mem_cons_of_mem _ hy), PMF.pure_bind]
    simp only [lawWith_pure, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]; rfl
theorem runs_of (s : Code.State) (p : ℕ) (P : ℕ → Bool) (l : List ℕ) (h : ∀ ℓ ∈ l, ∃ r ∈ s.runs ℓ, decide (r.p = p) = P ℓ) :
    (l.filterMap fun ℓ => ((s.runs ℓ).filter (·.p = p)).map fun r => (r.share, r.nonces)) = (l.filter P).map (ghostOf s) := by
  induction l with
  | nil => rfl
  | cons ℓ l ih =>
    obtain ⟨r, hr, e⟩ := h ℓ List.mem_cons_self
    rw [List.filterMap_cons, List.filter_cons, ih fun j hj => h j (List.mem_cons_of_mem _ hj), Option.mem_def.1 hr,
      Option.filter_some, e]
    cases P ℓ
    · rfl
    · simp only [if_true, Option.map_some, List.map_cons, ghostOf, Option.mem_def.1 hr, Option.elim]
instance : Inhabited Line := ⟨⟨0, [], 0, []⟩⟩
theorem zipIdx_eq (l : List Line) : l.zipIdx = (List.range l.length).map fun ℓ => (l[ℓ]!, ℓ) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_zipIdx] at h1
  simp [h1]
theorem goes_corrupt (H : Claim) (ok : Y.Ok) (good : Good C g a ps) (p : ℕ) (h : Inv weak K u C g a ps n s c d) :
    Goes weak K u C g a ps n (.code (.corrupt p)) s c d := by
  obtain rfl := h.at'
  obtain rfl := h.parties
  obtain ⟨s1, s2, s3, s4, -, -, s5⟩ := h.twin.same
  have al := h.alike p
  have bk := plain_booked C g _ _ H ok good h.sound h.booked (.corrupt p) trivial
  have sd := sound_move C g _ _ H ok good (.corrupt p) h.sound
  simp only [Goes, onGame, onCore, under, host, coreHost]
  rw [lawWith_seq, law_step]
  simp only [onCode, Code.host] at bk sd ⊢
  rcases e1 : c.code.parties[p]? with _ | x <;> rcases e2 : s.code.parties[p]? with _ | x' <;> rw [e1, e2] at al <;> try (cases al; done)
  · refine Eq.mpr (congrArg (Coupled _ 1 0 _) (?_ : _ = PMF.pure (none, c, d))) (Coupled.pure ⟨rfl, h⟩)
    refine (congrArg (PMF.map _) ((PMF.bind_map ..).trans (PMF.pure_bind ..))).trans (PMF.pure_map ..)
  rw [e1] at bk sd
  have pK : p < K := by have := (List.getElem?_eq_some_iff.1 e1).1; have := h.room; omega
  let P : ℕ → Bool := fun ℓ => decide (c.lines[ℓ]!.p = p)
  have line : ∀ ℓ < c.code.next, c.lines[ℓ]? = some c.lines[ℓ]! ∧ ∃ r ∈ s.code.runs ℓ, ∃ r' ∈ c.code.runs ℓ,
      r.p = c.lines[ℓ]!.p ∧ r'.p = c.lines[ℓ]!.p := fun ℓ hl => by
    obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 fun e => absurd ((h.booked.none ℓ).1 e) (by omega)
    obtain ⟨L, hL, e, -⟩ := h.booked.runs ℓ r' hr'
    have q := s5 ℓ
    rw [hr'] at q
    obtain ⟨r, hr, q⟩ := Option.map_eq_some_iff.1 q
    have : c.lines[ℓ]! = L := by rw [List.getElem!_eq_getElem?_getD, Option.mem_def.1 hL]; rfl
    exact ⟨this ▸ hL, r, hr, r', hr', by rw [this, e, q], by rw [this, e]⟩
  have r1 := runs_of s.code p P (List.range c.code.next) fun ℓ hl =>
    let ⟨_, r, hr, _, _, e, _⟩ := line ℓ (List.mem_range.1 hl); ⟨r, hr, by rw [e]⟩
  have r2 := runs_of c.code p P (List.range c.code.next) fun ℓ hl =>
    let ⟨_, _, _, r, hr, _, e⟩ := line ℓ (List.mem_range.1 hl); ⟨r, hr, by rw [e]⟩
  let mine := (List.range c.code.next).filter P
  have r3 : (c.lines.zipIdx.filter (·.1.p = p)).zip (mine.map (ghostOf c.code)) =
      mine.map fun ℓ => ((c.lines[ℓ]!, ℓ), ghostOf c.code ℓ) := by
    rw [zipIdx_eq, List.filter_map, h.booked.length]; exact List.zip_map'
  have inMine : ∀ ℓ ∈ mine, ℓ < c.code.next ∧ c.lines[ℓ]!.p = p := fun ℓ hl =>
    ⟨List.mem_range.1 (List.mem_filter.1 hl).1, of_decide_eq_true (List.mem_filter.1 hl).2⟩
  let d₁ : Desk := if weak then { d with shown := p :: d.shown } else d
  have first : ∀ {α : Type} (k : Dig → Over α), lawWith (boxAt weak K u) (if weak then (·.1) <$> box' (.show p) >>= k else pure 0 >>= k) d =
      lawWith (boxAt weak K u) (k (if weak then u (.inr p) else 0)) d₁ := fun k => by
    cases weak
    · rfl
    · rw [if_pos rfl, lawWith_seq, lawWith_map, law_show pK, PMF.pure_map, PMF.pure_bind]; rfl
  have same : d₁.shares = d.shares ∧ d₁.nonces = d.nonces := by cases weak <;> exact ⟨rfl, rfl⟩
  let c' : Core := { c with code := { c.code with corrupt := p :: c.code.corrupt } }
  let d₂ : Desk := { d₁ with shown := (mine.map fun ℓ => handle weak c.lines[ℓ]!.p ℓ).reverse ++ d₁.shown }
  refine Eq.mpr (congrArg (Coupled _ 1 0 _) (?_ : _ = PMF.pure (some ({ x.kept with lasting := if weak then u (.inr p) else 0 },
    coinsOf p c.code.coins, mine.map (ghostOf s.code)), c', d₂))) (Coupled.pure ⟨?_, ?_⟩)
  · refine (congrArg (PMF.map _) ((PMF.bind_map ..).trans (PMF.pure_bind ..))).trans ?_
    simp only [comp, r2]
    rw [first, lawWith_seq, r3, law_shows (fun x : (Line × ℕ) × _ => handle weak x.1.1.p x.1.2)
      (fun x r => x.1.1.drawn weak r.1 (r.2 x.1.2) x.2) _ (fun x hx => by
        obtain ⟨ℓ, hl, rfl⟩ := List.mem_map.1 hx
        obtain ⟨l1, l2⟩ := inMine ℓ hl
        have := h.room
        unfold handle; split; exacts [l2 ▸ pK, by dsimp only; omega]), PMF.pure_bind, lawWith_pure, PMF.pure_map]
    simp only [List.map_map]
    refine congrArg PMF.pure (Prod.ext (congrArg (fun l => some (_, _, l)) (List.map_congr_left fun ℓ hl => ?_)) ?_)
    · obtain ⟨l0, r, hr, r', hr', -⟩ := line ℓ (inMine ℓ hl).1
      obtain ⟨D, e, k⟩ := h.noted.shares ℓ _ l0
      have un : d₁.Under (handle weak c.lines[ℓ]!.p ℓ) ℓ := ⟨_, same.1 ▸ e, rfl⟩
      simp only [comp, if_pos un, Desk.bytes, same.1, e, Option.elim, ghostOf, Option.mem_def.1 hr, Option.mem_def.1 hr']
      exact (k r hr r' hr').2.symm
    · rfl
  · dsimp only
    rw [s2, r1, s4, ← h.lasting p x' e2]
    obtain ⟨q1, q2⟩ := Prod.mk.inj (Option.some.inj al)
    simp only [Party.kept, q1, q2]; rfl
  · obtain ⟨gh, t, m, r, r'⟩ := h.twin
    have bk := bk _ ((PMF.mem_support_pure_iff ..).2 rfl)
    have sd := sd _ ((PMF.mem_support_pure_iff ..).2 rfl)
    have grow : ∀ {s : Code.State}, Code.Rel (Y := Y) (C.O g c.a) c.code.parties (dress gh c.code.parties s) t m →
        Code.Rel (Y := Y) (C.O g c.a) c.code.parties (dress gh c.code.parties { s with corrupt := p :: s.corrupt })
          { t with corrupt := p :: t.corrupt } { m with corrupt := p :: m.corrupt } :=
      fun r => ⟨r.sound, r.keys, congrArg _ r.corrupt, congrArg _ r.noted, r.next, r.counted, r.log, r.runs, rfl, r.coins⟩
    refine ⟨h.at', h.ok, h.parties, ⟨gh, _, _, grow r, grow r'⟩, h.alike, h.lasting, h.hedged, sd,
      bk.1, h.offered, h.room, same.1 ▸ h.noted.length, same.1 ▸ h.noted.shares, fun j hj => ?_,
      same.2 ▸ h.noted.nonces⟩
    have old : j ∈ d.shown → if weak then j ∈ p :: c.code.corrupt else ∃ L ∈ c.lines[j]?, L.p ∈ p :: c.code.corrupt := fun hj => by
      have := h.noted.shown j hj
      cases weak
      · exact this.imp fun L hL => ⟨hL.1, List.mem_cons_of_mem _ hL.2⟩
      · exact List.mem_cons_of_mem _ this
    rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨ℓ, hl, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hj)
      obtain ⟨l1, l2⟩ := inMine ℓ hl
      cases weak
      · exact ⟨_, (line ℓ l1).1, List.mem_cons.2 (.inl l2)⟩
      · exact List.mem_cons.2 (.inl l2)
    · cases weak
      · exact old hj
      · exact (List.mem_cons.1 hj).elim (fun e => List.mem_cons.2 (.inl e)) old
end Refine.Nilas.Seeded
