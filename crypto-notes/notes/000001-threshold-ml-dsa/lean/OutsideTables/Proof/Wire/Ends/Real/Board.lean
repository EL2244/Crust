import OutsideTables.Proof.Wire.Ends.Real.Eval

/-! # With all noises drawn at Commit, the game is the caller beside the real board -/
noncomputable section
namespace OutsideTables.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Fp Split)
open MoulinCores (coupled_binds coupled_maps)
variable {p : Profile} {R : Rings p} (g : (z : U R) → UV R z) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (key : Key)

/-! ## The steps of the book -/
theorem fixed_booked (gate x) (W : Desk R) (V : Vault p) : fixed (beside' (hashOf g) (tv g)) (Wire.booked C Cs cap key gate x (W, V)) =
    (stepped (hashOf g) key C Cs cap gate x W.book V).map fun o => (o.1.1, { W with book := o.1.2 }, o.2) := by
  rw [Wire.booked, fixed_map, fixed_serve]
  congr 2
  funext z V
  rcases z with z | z
  · rfl
  · simp only [beside, half, fixed_ite, fixed_sample, fixed_pure]
/-- The tests of Commit, and the book after it. -/
def Counts (u : Split p.helpers) (n : Name) (B : Book p) : Prop := B.key ≠ none ∧ .attempt n ∈ B.made ∧ n ∉ B.committed ∧ B.tries < cap ∧ u.Sums C n
def counted (B : Book p) (n : Name) : Book p := { B with committed := insert n B.committed, tries := B.tries + 1 }
theorem stepped_commit (H gate n u) (B : Book p) (V) : stepped H key C Cs cap gate (.commit n u) B V =
    .pure (if Counts C cap u n B then (some 0, counted B n) else (none, B), V) := by
  unfold stepped stepBy Book.step Counts
  cases e : B.key with
  | none => simp only [ne_eq, not_true, false_and, if_false]; rfl
  | some k =>
    simp only [Book.act, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    split_ifs
    · rw [lawWith_map, law_vault]; simp only [counted, e]; exact PMF.pure_map ..
    · rfl

/-! ## The game with all noises drawn at Commit -/
def strict (x : Move R) (s : State R) : PMF (x.Reply × State R) := fixed g (strictMove C C' Cs cap key x s)
def soonStep (ν : Named R) (n : Name) (t : State R) : PMF (State R) := if Counts C cap (ν.split C' n) n t.desk.book then
    (noises C (ν.split C' n) n (t.vault.items.nonces n).x).map fun y => { t.after (counted t.desk.book n) t.vault with noise := update t.noise n y }
  else .pure t
def soonLoop (ν : Named R) (b : Name) : List ℕ → State R → PMF (State R)
  | [], t => .pure t
  | i :: l, t => (soonStep C C' cap ν (nameOf b i) t).bind (soonLoop ν b l)
/-- The hand-off on the noises of the state. -/
def gives (a : p.Helper) (b : Name) (x : Order p) (ν : Named R) (t : State R) : PMF (Option (Handed R) × State R) :=
  (handOf (tv g) C Cs (pointsOf (tv g) C' (truth key t.vault) ν b a) ν t.desk.matrix a b x fun n => pure (t.noise n a)).map fun u =>
    (some u, t.gave a b (some u.sealed))
def soon : (x : Move R) → State R → PMF (x.Reply × State R)
  | .hand a b ν, s => (s.desk.book.orders b).elim (.pure (none, s)) fun x => if s.desk.Ready C a b x then
      (soonLoop C C' cap (s.desk.naming b ν) b (List.range x.attempts) s).bind fun t => let t := t.naming b (s.desk.naming b ν)
        if ∀ i < x.attempts, nameOf b i ∈ t.desk.book.committed then gives g C C' Cs key a b x (s.desk.naming b ν) t else .pure (none, t)
    else .pure (none, s)
  | x, s => strict g C C' Cs cap key x s
/-- The law of the noise of one maker. -/
def noiseOf (s : State R) (n : Name) (a : p.Helper) : PMF Pair :=
  if a ∈ C then pure 0 else ((s.desk.naming n.unpair.1).split C' n).noise n (s.vault.items.nonces n).x a
/-- No hand-off was sent, and the laws of the noises stand. -/
def Still (s s' : State R) : Prop := s'.desk.handed = s.desk.handed ∧ s'.desk.book.committed = s.desk.book.committed ∧ s'.noise = s.noise ∧
  ∀ n ∈ s.desk.book.committed, noiseOf C C' s' n = noiseOf C C' s n
def Rel (s : State R) (u : State R × Board R) : Prop := u.1 = s ∧ Inv C Cs cap key s u.2 ∧ u.2.set = fun _ => none

/-! ## The posts -/
abbrev real : Host R := board C Cs cap (realForm C C' Cs)
variable {C C' Cs cap key} {B : Board R}
theorem fixed_read (z) (e : B.set = fun _ => none) : fixed (fun z => g (.inr z)) (B.read z : Work R _) = .pure (tv g (.oracle z)) := by
  simp only [Notes.read, e, Option.elim]; rfl
theorem hear_core (z v) : core { B with toNotes := B.hear z v } = core B ∧ (B.hear z v).set = B.set := by cases z <;> exact ⟨rfl, rfl⟩
theorem post_send {j l} (h : B.Allows C Cs cap (.send j l)) : lawWith (under' g (real C C' Cs cap)) (post (.inr (.send j l))) B =
    (sendOf (tv g) C Cs j l).map fun m => (m, B.note j l m) := by
  rw [under_post, fixed_cells]
  simp only [real, board, if_pos h, realForm, fixed_map, fixed_lift, fixed_send]
theorem post_mac (b a j s) : lawWith (under' g (real C C' Cs cap)) (post (.inr (.mac b a j s))) B = .pure (tv g (.mac b a j s), B) := by
  rw [under_post, fixed_cells]
  rw [real, board, if_pos (show B.Allows C Cs cap (.mac b a j s) from trivial)]; rfl
theorem post_seeds {j l e} (h : B.Allows C Cs cap (.seeds j l e)) (z : B.set = fun _ => none) : ∃ B', core B' = core B ∧ B'.set = B.set ∧
    lawWith (under' g (real C C' Cs cap)) (post (.inr (.seeds j l e))) B =
      .pure ((fun t => tv g (.oracle (.commit l.coin (p.keeper (.coin l.coin) t) (e t)))) = l.sealed, B') := by
  have keep (L : List p.Place) (c : p.Place → Long) (B : Board R) : let M := L.foldl (fun M t => M.hear (.commit l.coin (p.keeper (.coin l.coin) t) (e t)) (c t)) B.toNotes
      core { B with toNotes := M } = core B ∧ M.set = B.set := by
    induction L generalizing B with
    | nil => exact ⟨rfl, rfl⟩
    | cons t L ih => exact ih { B with toNotes := B.hear (.commit l.coin (p.keeper (.coin l.coin) t) (e t)) (c t) }
  refine ⟨_, (keep (List.finRange _) (fun t => tv g (.oracle (.commit l.coin (p.keeper (.coin l.coin) t) (e t)))) B).1, (keep _ _ B).2, ?_⟩
  rw [under_post, fixed_cells]
  simp only [real, board, if_pos h, Notes.reads, fixed_map, fixed_each, fun y => fixed_read g y z, each_pure, PMF.pure_map, realForm, false_imp_iff, and_true]
theorem post_show {j l i b κ c} (h : B.Allows C Cs cap (.show j l i b κ c)) (z : B.set = fun _ => none) :
    lawWith (under' g (real C C' Cs cap)) (post (.inr (.show j l i b κ c))) B =
      .pure ((fun t => tv g (.oracle (.show (l.at i).attempt (p.keeper (.attempt (l.at i).attempt) t) b (κ t)))) = c, B) := by
  rw [under_post, fixed_cells]
  simp only [real, board, if_pos h, fixed_map, fixed_each, fun y => fixed_read g y z, each_pure, PMF.pure_map, realForm, false_imp_iff, and_true]

/-! ## The moves -/
variable {g} {s : State R}
theorem goes_keeps {H gate x r} {B B' : Book p} {V V'} (h : Goes H key C Cs cap (half key) gate B V x r B' V') (hx : ∀ a u, x ≠ .commit a u) :
    B'.committed = B.committed ∧ ∀ n, .attempt n ∈ B.made → V'.items.nonces n = V.items.nonces n := by
  have gr {V V' : Vault p} (e : Grown V V') (n) : V'.items.nonces n = V.items.nonces n := by rw [e.1]
  cases h with
  | nonce _ h => exact ⟨rfl, fun a m => update_of_ne (fun e => by subst e; exact h m) ..⟩
  | commit => exact (hx _ _ rfl).elim
  | plus _ e => exact ⟨rfl, fun a _ => gr e a⟩
  | failed _ e => exact ⟨rfl, fun a _ => gr e a⟩
  | mask _ _ _ e => exact ⟨rfl, fun a _ => gr e a⟩
  | masks _ _ _ e => exact ⟨rfl, fun a _ => gr e a⟩
  | _ => exact ⟨rfl, fun _ _ => rfl⟩
theorem goes_still {H gate x r B' V'} (k : Kept C Cs cap key s) (h : Goes H key C Cs cap (half key) gate s.desk.book s.vault x r B' V')
    (hx : ∀ a u, x ≠ .commit a u) : Still C C' s (s.after B' V') :=
  ⟨rfl, (goes_keeps h hx).1, rfl, fun n hn => funext fun a => by
    simp only [noiseOf, State.after, (goes_keeps h hx).2 n (k.committed n hn).1, Desk.naming]⟩
theorem lawWith_each {X τ β : Type} {A : X → Type} {G : (x : X) → τ → PMF (A x × τ)} {n : ℕ} {f : Fin n → Prog X A β} {v : Fin n → β} {t : τ}
    (h : ∀ i, lawWith G (f i) t = .pure (v i, t)) : lawWith G (each n f) t = .pure (v, t) := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    rw [each, lawWith_seq, h, PMF.pure_bind, lawWith_seq, ih fun i => h i.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun w => PMF.pure (w, t)) (Fin.cons_self_tail v)
/-- Neither the key, Commit nor a release. -/
def Mild : Call p → Prop | .key | .commit .. | .ask .. => False | _ => True
theorem Mild.notKey {x : Call p} (h : Mild x) : x ≠ .key := by rintro rfl; exact h
theorem Mild.commit {x : Call p} (h : Mild x) (a u) : x ≠ .commit a u := by rintro rfl; exact h
theorem Mild.ask {x : Call p} (h : Mild x) (n i) : x ≠ .ask n i := by rintro rfl; exact h
variable (K : Keeps (R := R) C Cs cap key (hashOf g)) (i : Inv C Cs cap key s B) (z : B.set = fun _ => none)
include K i z
/-- What a move keeps. -/
abbrev Both {β : Type} (s : State R) (a : β × State R) (b : (β × State R) × Board R) : Prop :=
  a.1 = b.1.1 ∧ Rel C Cs cap key a.2 (b.1.2, b.2) ∧ Still C C' s a.2
/-- A step with a test, which sends nothing. -/
theorem tested {gate} (x : Call p) (hx : ∀ r B' e, sends (R := R) B' e x r = none) (h : Mild x)
    (h₄ : ∀ j b w c, x = .take j b w c → gate → ∀ y ∈ s.desk.book.orders b, ∀ a ∉ C, s.given b a = some (own c b y a)) :
    Coupled (Both (C := C) (C' := C') (Cs := Cs) (cap := cap) (key := key) s) 1 0
      ((fixed (beside' (hashOf g) (tv g)) (Wire.booked C Cs cap key gate x (s.desk, s.vault))).map fun r => (r.1, { s with desk := r.2.1, vault := r.2.2 }))
      (lawWith (under' g (real C C' Cs cap)) (booked C Cs cap key gate x s) B) := by
  rw [under_booked, fixed_booked, PMF.map_comp]
  refine coupled_maps _ fun o ho => ?_
  have go := goes (fair_half key) i.1.pub x _ ho
  have := K.step s B gate x _ _ _ 0 i h.notKey h.commit h.ask h₄ go
  rw [hx] at this
  exact ⟨rfl, ⟨rfl, this, z⟩, goes_still i.1 go h.commit⟩
theorem sent {x e} (h : Mild x) (h₄ : ∀ j b w c, x ≠ .take j b w c) :
    Coupled (Both (C := C) (C' := C') (Cs := Cs) (cap := cap) (key := key) s) 1 0
      ((fixed (beside' (hashOf g) (tv g)) (Wire.sending C Cs cap key x e (s.desk, s.vault))).map fun r => (r.1, { s with desk := r.2.1, vault := r.2.2 }))
      (lawWith (under' g (real C C' Cs cap)) (sending C Cs cap key x e s) B) := by
  rw [Wire.sending, sending, fixed_bind, lawWith_seq, fixed_booked, under_booked, PMF.bind_map, PMF.bind_map, PMF.map_bind]
  refine coupled_binds _ fun o ho => ?_
  have go := goes (fair_half key) i.1.pub x _ ho
  have := K.step s B True x _ _ _ e i h.notKey h.commit h.ask (fun _ _ _ _ u => (h₄ _ _ _ _ u).elim) go
  have st := goes_still (C' := C') i.1 go h.commit
  simp only [comp_apply, State.after] at this st ⊢
  generalize sends o.1.2 e x o.1.1 = m at this
  obtain _ | ⟨j, l⟩ := m
  · simp only [Option.elim, fixed_pure, lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, ⟨rfl, this, z⟩, st⟩
  · simp only [Option.elim, fixed_map, lawWith_map, fixed_send, post_send g this.1, PMF.map_comp]
    exact coupled_maps _ fun m _ => ⟨rfl, ⟨rfl, K.core _ _ _ this.2 rfl, z⟩, st⟩
/-- Each move but a hand-off. -/
theorem other (x : Move R) (hx : ∀ a b ν, x ≠ .hand a b ν) : Coupled (Both (C := C) (C' := C') (Cs := Cs) (cap := cap) (key := key) s) 1 0
    (strict g C C' Cs cap key x s) (lawWith (under' g (real C C' Cs cap)) (outerMove C C' Cs cap key x s) B) := by
  have same : Still C C' s s := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  cases x with
  | hand => exact (hx _ _ _ rfl).elim
  | oracle y =>
    simp only [strict, strictMove, wireMove, move, outerMove, fixed_map, fixed_tables, lawWith_map]
    erw [under_post, fixed_cells, fixed_look]
    simp only [real, board, if_pos (show B.Allows C Cs cap (.oracle y) from trivial), fixed_map, fixed_read g y z, PMF.pure_map]
    exact .pure ⟨rfl, ⟨rfl, K.core _ _ _ i (hear_core ..).1, (hear_core ..).2.trans z⟩, same⟩
  | key named =>
    simp only [strict, strictMove, wireMove, move, outerMove, fixed_map, fixed_tables, fixed_bind, lawWith_seq, PMF.map_bind, fixed_pure]
    erw [fixed_booked, under_booked]
    rw [PMF.bind_map, PMF.bind_map]
    refine coupled_binds _ fun o ho => ?_
    have go := goes (fair_half key) i.1.pub _ _ ho
    have st := goes_still (C' := C') i.1 go (by rintro _ _ ⟨⟩)
    simp only [comp_apply, PMF.pure_map]
    generalize o.1.1 = r, o.1.2 = B', o.2 = V' at go st
    rcases e : s.desk.book.key with _ | k <;> rcases r with _ | k'
    case none.some =>
      have := (K.keys s B _ _ _ (named k') i go).2
      simp only [e] at this
      obtain ⟨rfl, n, this⟩ := this
      have c : s.desk.book.committed = ∅ := Set.eq_empty_of_forall_notMem fun m hm => by
        obtain ⟨ν, hν⟩ := Option.ne_none_iff_exists'.1 (i.1.committed m hm).2.1
        exact (i.1.named _ ν hν).1 e
      dsimp only
      rw [lawWith_seq]
      erw [under_post, fixed_cells]
      simp only [real, board, lawWith_pure, if_true]
      erw [if_pos n, fixed_pure, PMF.pure_bind]
      refine Coupled.pure ?_
      exact ⟨rfl, ⟨rfl, this, z⟩, rfl, st.2.1, rfl, by simp [c]⟩
    all_goals
      have := (K.keys s B _ _ _ s.desk.key i go).2
      simp only [e] at this
      simp only [lawWith_pure, reduceCtorEq, if_false, if_true]
      refine Coupled.pure ?_
      exact ⟨rfl, ⟨rfl, this, z⟩, st⟩
  | enrol a S =>
    simp only [strict, strictMove, wireMove, move, outerMove, fixed_map, fixed_tables, fixed_ite]
    split_ifs with c
    swap
    · simp only [fixed_pure, PMF.pure_map]; exact .pure ⟨rfl, ⟨rfl, i, z⟩, same⟩
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 c.2.1
    have bk : B.key = some (keyed key s.desk.key) := by rw [i.2.stored, hk]; rfl
    have al : B.Allows C Cs cap (.enrol a S) := ⟨c.1, by simp [bk], c.2.2⟩
    rw [lawWith_map]
    erw [under_post, fixed_cells]
    simp only [real, board, if_pos al, realForm, fixed_map, fixed_bind, fixed_points, fixed_board_points, fixed_lift, fixed_enrol, PMF.pure_bind,
      PMF.pure_map]
    refine .pure ⟨congrArg some (congrFun (congrFun (congrFun (rows_congr ?_ (by rintro _ ⟨⟩) (by rintro _ _ _ ⟨⟩)) _) _) _), ⟨rfl, i, z⟩, same⟩
    simp only [pointsOf, Mine.fill, truth, Board.values, Board.desk, Desk.naming, bk, keyed, Option.map_some, Option.getD_some]
  | take j b w c mac =>
    simp only [strict, strictMove, outerMove, fixed_bind, fixed_map, fixed_tables, fixed_booked, PMF.map_comp, lawWith_seq, macsHold]
    rcases e : s.desk.book.orders b with _ | y
    · simp only [Option.elim, fixed_pure, lawWith_pure, PMF.pure_bind, false_and]
      exact tested K i z (.take j b w c) (fun _ _ _ => rfl) trivial fun _ _ _ _ _ => False.elim
    · have v : lawWith (under' g (real C C' Cs cap)) (each p.M fun a => if a ∈ C then pure 0 else post (.inr (.mac b a j (own c b y a)))) B =
          .pure (fun a => if a ∈ C then 0 else tv g (.mac b a j (own c b y a)), B) :=
        lawWith_each fun a => by split_ifs; exacts [rfl, post_mac g ..]
      have v' : (each p.M fun a => fixed (beside' (hashOf g) (tv g)) (if a ∈ C then pure 0 else look (.mac b a j (own c b y a)))) =
          .pure (fun a => if a ∈ C then (0 : Word) else tv g (.mac b a j (own c b y a))) := by
        rw [← each_pure]; congr 1; funext a; split_ifs <;> rfl
      simp only [Option.elim, fixed_map, fixed_each, lawWith_map]
      erw [v, v']
      simp only [PMF.pure_map, PMF.pure_bind, Option.mem_def, Option.some.injEq, forall_eq']
      refine tested K i z (.take j b w c) (fun _ _ _ => rfl) trivial ?_
      rintro _ _ _ _ ⟨⟩ h y' hy; cases e.symm.trans hy; exact h.2
  | seeds j n e =>
    simp only [strict, strictMove, wireMove, move, outerMove, fixed_bind, fixed_map, fixed_tables, fixed_booked, PMF.map_comp, PMF.map_bind,
      lawWith_seq, seedsHold]
    rcases ho : s.desk.book.lists j n with _ | o
    · simp only [Option.elim, fixed_pure, lawWith_pure, PMF.pure_bind]
      exact tested K i z (.seeds j n e) (fun _ _ _ => rfl) trivial (by rintro _ _ _ _ ⟨⟩)
    · obtain ⟨rfl, al⟩ := K.seeds s B j n o e i ho
      obtain ⟨B', c₁, c₂, c₃⟩ := post_seeds (C' := C') g al z
      simp only [Option.elim, fixed_map, fixed_each]
      erw [c₃, each_pure]
      simp only [PMF.pure_map, PMF.pure_bind]
      exact tested K (K.core _ _ _ i c₁) (c₂.trans z) (.seeds j _ e) (fun _ _ _ => rfl) trivial (by rintro _ _ _ _ ⟨⟩)
  | answer j n k e =>
    simp only [strict, strictMove, wireMove, move, outerMove, fixed_map, fixed_tables, lawWith_map, PMF.map_comp]
    have := sent (C' := C') K i z (x := .answer j n k) (e := e) trivial (by rintro _ _ _ _ ⟨⟩)
    intro F F' h1 hF
    have := this (fun r => F (r.1.2, r.2)) (fun r => F' ((r.1.1.2, r.1.2), r.2)) (fun _ => h1 _) fun a b h => hF _ _ ⟨congrArg Prod.snd h.1, h.2⟩
    simpa only [mean_map, comp_apply] using this
  | «show» j n k b κ =>
    simp only [strict, strictMove, wireMove, move, outerMove, fixed_bind, fixed_map, fixed_tables, fixed_booked, PMF.map_comp, PMF.map_bind,
      lawWith_seq, tokensHold]
    rcases ho : s.desk.book.lists j n with _ | o
    · simp only [Desk.shown, ho, Option.map_none, Option.elim, fixed_pure, lawWith_pure, PMF.pure_bind]
      exact tested K i z (.show j n k b) (fun _ _ _ => rfl) trivial (by rintro _ _ _ _ ⟨⟩)
    · obtain ⟨c, hc⟩ : ∃ c, s.desk.shown j n k b = some c := by simp [Desk.shown, ho]
      simp only [hc, Option.elim, fixed_map, fixed_each]
      erw [each_pure]
      simp only [PMF.pure_map, PMF.pure_bind]
      split_ifs with u
      · obtain ⟨c₁, al⟩ := K.shows s B j n o k b κ c i ho u hc
        rw [lawWith_seq]
        erw [post_show g al z]
        rw [PMF.pure_bind, c₁]
        exact tested K i z (.show j n k b) (fun _ _ _ => rfl) trivial (by rintro _ _ _ _ ⟨⟩)
      · have same (gate : Prop) : Book.step C Cs cap gate (.show j n k b) s.desk.book = Book.step C Cs cap False (.show j n k b) s.desk.book := by
          unfold Book.step; cases s.desk.book.key <;> simp only [Book.act, Book.onList, ho, Option.elim, u, false_and, if_false]
        rw [pure_bind]
        rw [show ∀ gate, Wire.booked C Cs cap key gate (.show j n k b) (s.desk, s.vault) = Wire.booked C Cs cap key False (.show j n k b) (s.desk, s.vault)
          from fun gate => by rw [Wire.booked, same]; rfl]
        exact tested K i z (.show j n k b) (fun _ _ _ => rfl) trivial (by rintro _ _ _ _ ⟨⟩)
  | call x =>
    simp only [strict, strictMove, wireMove, move, outerMove, fixed_map, fixed_tables, fixed_ite]
    split_ifs with c
    · exact sent K i z (by cases x <;> first | trivial | exact c) (by rintro _ _ _ _ rfl; exact c)
    · simp only [fixed_pure, PMF.pure_map]; exact .pure ⟨rfl, ⟨rfl, i, z⟩, same⟩

omit K i z in
theorem under_commit (h : Host R) (ν n) (t : State R) :
    lawWith (under' g h) (committing C C' Cs cap key ν n t) B = (soonStep C C' cap ν n t).map (·, B) := by
  rw [committing, lawWith_seq, under_booked, stepped_commit, PMF.pure_map, PMF.pure_bind, soonStep]
  by_cases c : Counts C cap (ν.split C' n) n t.desk.book
  · simp only [if_pos c, reduceCtorEq, if_false, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [if_neg c, if_true, lawWith_pure, PMF.pure_map]; rfl
omit i z in
theorem step_mid {b x ν k} (hk : k < x.attempts) {t : State R} (m : Mid C cap s b x t) :
    ∀ t' ∈ (soonStep C C' cap ν (nameOf b k) t).support, Mid C cap s b x t' := fun t' h => by
  unfold soonStep at h
  split_ifs at h with c
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact ((K.commit s t b x k _ _ _ _ m hk (.commit c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 ((PMF.mem_support_pure_iff ..).2 rfl))).2.2 (by simp)).2.2 _ y hy
  · rwa [(PMF.mem_support_pure_iff ..).1 h]
omit i z in
theorem loop_mid {b x ν} (l : List ℕ) (hl : ∀ k ∈ l, k < x.attempts) {t : State R} (m : Mid C cap s b x t) :
    ∀ t' ∈ (soonLoop C C' cap ν b l t).support, Mid C cap s b x t' := by
  induction l generalizing t with
  | nil => exact fun t' h => (PMF.mem_support_pure_iff ..).1 h ▸ m
  | cons k l ih =>
    intro t' h
    obtain ⟨u, hu, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact ih (fun k e => hl k (List.mem_cons_of_mem _ e)) (step_mid K (hl k List.mem_cons_self) m u hu) t' h
omit K i z in
theorem under_loop (h : Host R) (ν b) (l : List ℕ) (t : State R) :
    lawWith (under' g h) (l.foldlM (fun s k => committing C C' Cs cap key ν (nameOf b k) s) t) B = (soonLoop C C' cap ν b l t).map (·, B) := by
  induction l generalizing t with
  | nil => exact (PMF.pure_map (·, B) t).symm
  | cons k l ih => rw [List.foldlM_cons, lawWith_seq, under_commit, PMF.bind_map, soonLoop, PMF.map_bind]; exact congrArg _ (funext ih)
theorem handed (a b ν) : Coupled (fun r (r' : (Option (Handed R) × State R) × Board R) => r.1 = r'.1.1 ∧ Rel C Cs cap key r.2 (r'.1.2, r'.2)) 1 0
    (soon g C C' Cs cap key (.hand a b ν) s) (lawWith (under' g (real C C' Cs cap)) (outerMove C C' Cs cap key (.hand a b ν) s) B) := by
  simp only [soon, outerMove]
  rcases e : s.desk.book.orders b with _ | x
  · exact .pure ⟨rfl, rfl, i, z⟩
  simp only [Option.elim]
  split_ifs with rd
  swap
  · exact .pure ⟨rfl, rfl, i, z⟩
  rw [lawWith_seq, under_loop, PMF.bind_map]
  refine coupled_binds _ fun t ht => ?_
  have m := loop_mid K _ (fun k => List.mem_range.1) (K.mid s B b x i) t ht
  obtain ⟨i', nm, go⟩ := K.hand s t B a b x ν i e rd m
  set ν := s.desk.naming b ν
  simp only [comp_apply]
  by_cases all : ∀ k < x.attempts, nameOf b k ∈ t.desk.book.committed
  swap
  · erw [if_neg all, if_neg all]; exact .pure ⟨rfl, rfl, i', z⟩
  obtain ⟨al, next⟩ := go all
  set t := t.naming b ν
  set J := jobOf key t b x ν
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 rd.2.1
  have tk : t.desk.book.key = some k := by simp only [t, State.naming]; rw [m.desk]; exact hk
  have bk : B.key = some (keyed key t.desk.key) := by rw [i'.2.stored, tk]; rfl
  have w : (B.withJob b J).jobs b = some J ∧ (B.withJob b J).key = B.key ∧ (B.withJob b J).handed = B.handed ∧ (B.withJob b J).given = B.given ∧
      (B.withJob b J).set = B.set := by
    unfold Board.withJob
    split_ifs with n
    · exact ⟨update_self .., rfl, rfl, rfl, rfl⟩
    · exact ⟨al.2.2.2.2.2.resolve_right fun u => n u.1, rfl, rfl, rfl, rfl⟩
  have n₁ : (B.withJob b J).desk.naming b = ν := by
    rw [← nm]; simp only [Desk.naming, Board.desk, w.1, w.2.1, bk, keyed, Option.map_some, Option.getD_some, t, State.naming, update_self]; rfl
  have n₂ : (B.withJob b J).matrix = t.desk.matrix := by
    simp only [Board.matrix, Desk.matrix, w.2.1, bk, tk, i'.1.pub k tk]; rfl
  have pst : lawWith (under' g (real C C' Cs cap)) (post (.inr (.hand a b J))) B =
      (handOf (tv g) C Cs (pointsOf (tv g) C' ((B.withJob b J).values b) ν b a) ν t.desk.matrix a b x fun n => pure (J.noise n a)).map fun u =>
        (some u, { B.withJob b J with
          handed := insert (a, b) (B.withJob b J).handed
          given := update (B.withJob b J).given b (update ((B.withJob b J).given b) a (some u.sealed)) }) := by
    rw [under_post, fixed_cells]
    simp only [real, board, if_pos al, realForm, fixed_map, fixed_bind, fixed_board_points, fixed_lift, fixed_hand, PMF.pure_bind, PMF.map_comp, n₁, n₂]
    rfl
  erw [if_pos all, if_pos all, lawWith_map, pst]
  rw [gives, PMF.map_comp, hand_congr (m' := pointsOf (tv g) C' ((B.withJob b J).values b) ν b a) (noise' := fun n => pure (J.noise n a))]
  · refine coupled_maps _ fun u _ => ⟨rfl, rfl, K.core _ _ _ (next u.sealed) ?_, w.2.2.2.2.trans z⟩
    simp only [core, gave, comp_apply, w.2.2.1, w.2.2.2.1]
  · simp only [pointsOf, Mine.fill, truth, Board.values, w.2.1, bk, keyed, Option.map_some, Option.getD_some]
  · intro k hk
    have : x.Has b (.attempt (nameOf b k)) := ⟨by simp [batch, named], by simpa [named] using hk⟩
    simp only [pointsOf, Mine.fill, Board.values, w.1, Option.map_some, Option.getD_some]
    simp only [J, jobOf, if_pos this, truth]
  · intro k hk
    have : x.Has b (.kit (nameOf b k)) := ⟨by simp [batch, named], by simpa [named] using hk⟩
    simp only [pointsOf, Mine.fill, Board.values, w.1, Option.map_some, Option.getD_some]
    simp only [J, jobOf, if_pos this, truth, and_self]
  · intro k hk
    have : x.Has b (.attempt (nameOf b k)) := ⟨by simp [batch, named], by simpa [named] using hk⟩
    simp only [J, jobOf, if_pos this]
/-- Each move keeps the relation. -/
theorem soon_board (x : Move R) : Coupled (fun r r' => r.1 = r'.1 ∧ Rel C Cs cap key r.2 r'.2) 1 0 (soon g C C' Cs cap key x s)
    (fixed g (boardMove C C' Cs cap key (real C C' Cs cap) x (s, B))) := by
  have fin {μ : PMF (x.Reply × State R)} (c : Coupled (fun r (r' : (x.Reply × State R) × Board R) => r.1 = r'.1.1 ∧ Rel C Cs cap key r.2 (r'.1.2, r'.2)) 1 0 μ
      (lawWith (under' g (real C C' Cs cap)) (outerMove C C' Cs cap key x s) B)) :
      Coupled (fun r r' => r.1 = r'.1 ∧ Rel C Cs cap key r.2 r'.2) 1 0 μ (fixed g (boardMove C C' Cs cap key (real C C' Cs cap) x (s, B))) := by
    rw [fixed_boardMove, ← PMF.map_id μ]; exact Coupled.map c
  by_cases hx : ∀ a b ν, x ≠ .hand a b ν
  · have : soon g C C' Cs cap key x s = strict g C C' Cs cap key x s := by cases x <;> first | rfl | exact (hx _ _ _ rfl).elim
    exact this ▸ fin ((other K i z x hx).mono (fun _ _ h => ⟨h.1, h.2.1⟩) le_rfl le_rfl)
  · push Not at hx
    obtain ⟨a, b, ν, rfl⟩ := hx
    exact fin (handed K i z a b ν)

end OutsideTables.Wire.Ends.Real
