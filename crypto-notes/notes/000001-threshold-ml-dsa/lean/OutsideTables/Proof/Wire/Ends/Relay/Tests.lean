import OutsideTables.Proof.Wire.Ends.Relay.Sends

/-! # Calls of `G`, the key, enrolment and the three tests on both sides -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position Fp index)
open MoulinCores (coupled_binds coupled_left coupled_maps coupled_seq)
variable {p : Profile} {R : Rings p} {g : (z : U R) → UV R z} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {key : Key}
  {s : State R} {Bd : Board R} {M : Notes R} {B : Book p} {V : Vault p} {β : Type} {gate gate' : Prop}

theorem last_post (x : Post R) : lawWith (last g C Cs cap) (post (.inr x)) Bd =
    (lawWith (lower g) (board C Cs cap (lockForm C Cs True) x Bd) ()).map Prod.fst := (under_post ..).trans (fixed_cells ..)
theorem step_pure {x : Call p} (hx : Still x) (hk : x ≠ .key) : ∃ o, Book.step C Cs cap gate x B = pure o := by
  unfold Book.step
  cases B.key with
  | none => cases x <;> first | exact ⟨_, rfl⟩ | exact (hk rfl).elim
  | some k => exact (act_quiet C Cs cap gate k hx).imp fun _ h => h.1
theorem close_none (h : B.Local Cs) {j n} (e : B.lists j n = none) : B.close j n = B := by
  have a (y) : ¬ B.In j n y := fun u => by obtain ⟨o, w, -⟩ := h.holds j n y u; simp [e] at w
  simp only [close, leave, setMarks, a, if_false, ← e, update_eq_self]
theorem map_eta {Q α β : Type} {A : Q → Type} (c : Prog Q A (α × β)) : (fun r => (id r.1, r.2)) <$> c = c := id_map c
/-- A failed Take is a timeout. -/
theorem fail_take {j b w c} : ∃ X r, Book.step C Cs cap False (.take j b w c) B = pure (False, X) ∧ Book.step C Cs cap gate' (.drop j b) B = pure (r, X) := by
  unfold Book.step
  cases B.key with
  | none => exact ⟨_, _, rfl, rfl⟩
  | some k =>
    refine ⟨B.dropped j b, True, ?_, rfl⟩
    simp only [act, if_false]
    split_ifs with u
    · rfl
    · simp only [dropped, Set.diff_singleton_eq_self u, update_eq_self]
/-- A failed test on a list closes it. -/
theorem fail_list (h : B.Local Cs) {x : Call p} {j n} (r : x.Reply → Prop) (f : Open p → Option (Book p)) (c : Prop × Book p → x.Reply × Book p)
    (hx : ∀ k, B.act C Cs cap gate k x = pure (c (B.onList j n f))) (hk : x ≠ .key) (hc : ∀ X, c (False, X) = (x.refuse, X))
    (no : ∀ o, B.lists j n = some o → f o = none) :
    ∃ X r, Book.step C Cs cap gate x B = pure (x.refuse, X) ∧ Book.step C Cs cap gate' (.close j n) B = pure (r, X) := by
  unfold Book.step
  cases B.key with
  | none => cases x <;> first | exact ⟨_, _, rfl, rfl⟩ | exact (hk rfl).elim
  | some k =>
    refine ⟨B.close j n, True, ?_, rfl⟩
    dsimp only
    rw [hx, ← hc, onList]
    rcases e : B.lists j n with _ | o
    · rw [close_none h e]; rfl
    · simp only [Option.elim, no o e]

variable (G : Given g C C' Cs cap key) (t : Tied C Cs cap key s Bd M B V)
include G t
/-- A step with a test, where `ok` is the test of the translator. -/
theorem tested_pair {x no : Call p} {ok : Prop} (f : x.Reply → Prop) (hx : Blind x ∧ Still x ∧ x ≠ .key ∧ ∀ B r, sends (R := R) B 0 x r = none)
    (hn : ∀ r, ¬ Loud no r ∧ ∀ a u, no ≠ .commit a u)
    (ht : ∀ j b w c, x = .take j b w c → gate → ∀ y ∈ s.desk.book.orders b, ∀ a ∉ C, s.given b a = some (own c b y a))
    (yes : ok → Book.step C Cs cap gate x B = Book.step C Cs cap (B.Lets x) x B)
    (fail : ¬ ok → ¬ f x.refuse ∧ ∃ X r, Book.step C Cs cap gate x B = pure (x.refuse, X) ∧ Book.step C Cs cap (B.Lets no) no B = pure (r, X)) :
    Pair g C Cs cap key ((fun r => (f r.1, r.2)) <$> booked C Cs cap key gate x s) Bd
      ((fun r => (r.1, r.2, M)) <$> tested C Cs cap ok x no f { s.desk with book := B }) B V := by
  obtain ⟨ρ, bk, sm⟩ := t.book
  have hc (a u) : x ≠ .commit a u := by rintro rfl; exact hx.2.1
  have both' {x' r r' X} (e : Book.step C Cs cap gate x B = pure (r, X)) (e' : Book.step C Cs cap (B.Lets x') x' B = pure (r', X)) (q : ¬ Loud x' r')
      (hc' : ∀ a u, x' ≠ .commit a u) (k : x'.Reply × Desk R → Prop × Desk R) (hk : ∀ W, k (r', W) = (f r, W)) :
      Pair g C Cs cap key ((fun r => (f r.1, r.2)) <$> booked C Cs cap key gate x s) Bd
        ((fun r => (r.1, r.2, M)) <$> k <$> both C Cs cap x' { s.desk with book := B }) B V := by
    have e₁ : ideal' g C Cs cap key x' B V = .pure ((r', X), V) := by rw [ideal', stepBy, e']; rfl
    have e₂ : stepped (hashOf g) key C Cs cap gate x s.desk.book s.vault = .pure ((r, swap X ρ), flat V) := by
      rw [stepped, stepBy, bk, step_swap hx.1, e, t.vault]; rfl
    have go := goes_pure (fair_true key) t.pub e₁
    obtain ⟨rc, kn⟩ := t.known.goes t.loc (fair_true key) (t.made G) go q
    have kp := G.keeps.step s Bd gate x _ _ _ 0 t.inv hx.2.2.1 hc (by rintro _ _ rfl; exact hx.1) ht (goes_pure (fair_half key) t.inv.1.pub e₂)
    rw [hx.2.2.2] at kp
    simp only [Pair, lawWith_map, under_booked, e₂]
    erw [law_both g x' { s.desk with book := B } V t.pub, e₁]
    simp only [PMF.pure_map, hk]
    exact .pure ⟨rfl, rfl, t.after kp (rc ▸ sm) (go.still hc') t.notes rfl rfl kn⟩
  unfold tested
  split_ifs with u
  · obtain ⟨⟨r, X⟩, e⟩ := step_pure (C := C) (Cs := Cs) (cap := cap) (B := B) (gate := gate) hx.2.1 hx.2.2.1
    exact both' e ((yes u).symm.trans e) (by cases x <;> first | exact hx.1.elim | exact id) hc _ fun _ => rfl
  · obtain ⟨a, X, r, e, e'⟩ := fail u
    exact both' e e' (hn r).1 (hn r).2 _ fun _ => by rw [eq_false a]

/-- A move on both sides. -/
abbrev Moves (g : (z : U R) → UV R z) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (key : Key) (x : Move R) (s : State R) (Bd : Board R)
    (M : Notes R) (B : Book p) (V : Vault p) : Prop :=
  Pair g C Cs cap key (outerMove C C' Cs cap key x s) Bd (relay C C' Cs cap x ({ s.desk with book := B }, M)) B V
/-- The relation reads neither the table of calls nor what was set. -/
theorem Tied.heard (L) : Tied C Cs cap key s { Bd with log := L } { M with log := L } B V :=
  ⟨G.keeps.core s Bd _ t.inv rfl, t.book, t.vault, t.noise, by rw [t.notes], t.images, t.known⟩
theorem move_oracle (z) : Moves g C C' Cs cap key (.oracle z) s Bd M B V := by
  have a := (G.read p R _ _ _ _ _ Bd.toNotes () (owns_lower g)).2.1 z
  have b := (G.read p R _ _ _ _ _ M (B, V) (owns_upper g C Cs cap key)).2.1 z
  have st : Bd.set = M.set := (congrArg Notes.set t.notes :)
  have lg : Bd.log = M.log := (congrArg Notes.log t.notes :)
  simp only [Moves, Pair, outerMove, relay, lawWith_map]
  erw [last_post, b]
  unfold board; rw [if_pos (show Bd.Allows C Cs cap (.oracle z) from trivial)]; erw [lawWith_map, a]
  simp only [PMF.pure_map, st]
  refine .pure ⟨rfl, rfl, ?_⟩
  cases z with
  | commit => simp only [Notes.hear, lg]; exact t.heard G _
  | _ => exact t
theorem move_enrol (a S) : Moves g C C' Cs cap key (.enrol a S) s Bd M B V := by
  obtain ⟨ρ, bk, -⟩ := t.book
  have k : s.desk.book.key = B.key := by rw [bk]; rfl
  simp only [Moves, Pair, outerMove, relay, k]
  split_ifs with u
  swap; · exact .pure ⟨rfl, rfl, t⟩
  have al : Bd.Allows C Cs cap (.enrol a S) := ⟨u.1, by rw [t.inv.2.stored, k]; simpa using u.2.1, u.2.2⟩
  have a₁ := (G.read p R _ _ _ _ _ M () (owns_lower g)).2.2.1 (.enrol S) a
  have a₂ := (G.read p R _ _ _ _ _ M (B, V) (owns_upper g C Cs cap key)).2.2.1 (.enrol S) a
  simp only [lawWith_map]
  erw [last_post, a₂]
  simp only [board, if_pos al, lockForm, rowForm, lawWith_map, a₁, PMF.pure_map]
  exact .pure ⟨rfl, rfl, t⟩
theorem move_key (named) : Moves g C C' Cs cap key (.key named) s Bd M B V := by
  obtain ⟨ρ, bk, sm⟩ := t.book
  have k : s.desk.book.key = B.key := by rw [bk]; rfl
  have j := joint_blind (H := hashOf g) (key := key) (C := C) (Cs := Cs) (cap := cap) (x := .key) (B := B) (gate := True) trivial nofun Iff.rfl ρ V
  rw [← bk, ← t.vault] at j
  simp only [Moves, Pair, outerMove, relay, lawWith_seq, lawWith_map]
  erw [under_booked, law_both g .key { s.desk with book := B } V t.pub, j]
  rw [PMF.map_comp, PMF.map_comp, PMF.bind_map, ← PMF.bind_pure_comp]
  refine coupled_binds _ fun o ho => ?_
  have go := goes (fair_true key) t.pub _ V ho
  obtain ⟨rc, kn⟩ := t.known.goes t.loc (fair_true key) (t.made G) go id
  have kp (y) := (G.keeps.keys s Bd _ _ _ y t.inv (goes (fair_half key) t.inv.1.pub _ _ (mem_map j ho))).2
  simp only [comp_apply, k] at kp ⊢
  obtain ⟨⟨r, B'⟩, V'⟩ := o
  rcases hk : B.key with _ | k₀ <;> rcases r with _ | k₁ <;> simp only [hk] at kp ⊢
  · exact .pure ⟨rfl, rfl, t.after (kp s.desk.key) (rc ▸ sm) (go.still nofun) t.notes rfl rfl kn⟩
  · obtain ⟨rfl, al, i⟩ := kp (named k₁)
    rw [lawWith_seq]; erw [last_post]
    unfold board; rw [if_pos (show Bd.Allows C Cs cap (.key _) from al)]
    simp only [lawWith_pure, PMF.pure_map, PMF.pure_bind]
    exact .pure ⟨rfl, rfl, i, ⟨ρ, rfl, rc ▸ sm⟩, rfl, by rw [(go.still nofun).1, (go.still nofun).2]; exact t.noise, t.notes, t.images, kn⟩
  all_goals exact .pure ⟨rfl, rfl, t.after (kp s.desk.key) (rc ▸ sm) (go.still nofun) t.notes rfl rfl kn⟩
theorem move_take (j b w c mac) : Moves g C C' Cs cap key (.take j b w c mac) s Bd M B V := by
  obtain ⟨ρ, bk, sm⟩ := t.book
  have od : s.desk.book.orders = B.orders := by rw [bk]; rfl
  have gv : M.given = s.given := (congrArg Notes.given t.notes :).symm.trans t.inv.2.given
  have go (ok : Prop) (h : ok → ∀ y ∈ B.orders b, ∀ a ∉ C, s.given b a = some (own c b y a)) :
      Pair g C Cs cap key (booked C Cs cap key ok (.take j b w c) s) Bd
        ((fun r => (r.1, r.2, M)) <$> tested C Cs cap ok (.take j b w c) (.drop j b) id { s.desk with book := B }) B V := by
    have := tested_pair G t (gate := ok) (ok := ok) (x := .take j b w c) (no := .drop j b) id ⟨trivial, trivial, nofun, fun _ _ => rfl⟩ (fun _ => ⟨id, nofun⟩)
      (fun _ _ _ _ e => by cases e; exact od ▸ h) (fun u => ?_) fun u => ⟨id, by rw [eq_false u]; exact fail_take⟩
    · erw [map_eta] at this; exact this
    · obtain ⟨a, ha⟩ := G.honest
      have : B.Lets (.take j b w c) := fun y hy => by have := t.inv.1.ready (h u y hy a ha) (od ▸ hy); rwa [bk] at this
      rw [eq_true u, eq_true this]
  simp only [Moves, Pair, outerMove, relay, od, gv, lawWith_seq]
  rcases e : B.orders b with _ | x
  · simp only [Option.elim, lawWith_pure, PMF.pure_bind]; exact go False nofun
  let v (a : p.Helper) : Word := if a ∈ C then 0 else ownOf g (.mac b a j (own c b x a))
  have a₁ : lawWith (last g C Cs cap) (each p.M fun a => if a ∈ C then pure 0 else post (.inr (.mac b a j (own c b x a)))) Bd = .pure (v, Bd) := by
    have (n : ℕ) (f : Fin n → Outer R Word) (v : Fin n → Word) (h : ∀ i, lawWith (last g C Cs cap) (f i) Bd = .pure (v i, Bd)) :
        lawWith (last g C Cs cap) (each n f) Bd = .pure (v, Bd) := by
      induction n with
      | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
      | succ n ih =>
        rw [each, lawWith_seq, h, PMF.pure_bind, lawWith_seq, ih _ _ fun i => h i.succ, PMF.pure_bind, lawWith_pure]
        exact congrArg (fun w => PMF.pure (w, Bd)) (Fin.cons_self_tail v)
    refine this _ _ _ fun a => ?_
    simp only [v]; split_ifs
    · rfl
    · erw [last_post]
      unfold board; rw [if_pos (show Bd.Allows C Cs cap (.mac ..) from trivial)]
      erw [lawWith_map, (G.read p R _ _ _ _ _ M () (owns_lower g)).1]; simp only [PMF.pure_map]
  have r := G.read p R _ _ _ _ _ M (B, V) (owns_upper g C Cs cap key)
  have a₂ := r.2.2.2.1 _ _ (fun a => if a ∈ C then pure 0 else mine (.mac b a j (own c b x a))) v fun a => by
    simp only [v]; split_ifs; exacts [rfl, r.1 _]
  simp only [Option.elim, lawWith_map]
  erw [a₁, a₂]
  simp only [PMF.pure_map, PMF.pure_bind]
  have := go (mac = ∑ a, v a ∧ ∀ a ∉ C, s.given b a = some (own c b x a)) fun u y hy => by rw [e] at hy; cases hy; exact u.2
  simpa only [Pair, lawWith_map] using this
theorem seeds_pair {j n e ok} (h : ok → (gate ↔ B.Lets (.seeds j n e))) (h' : ¬ ok → ¬ gate) :
    Pair g C Cs cap key (booked C Cs cap key gate (.seeds j n e) s) Bd
      ((fun r => (r.1, r.2, M)) <$> tested C Cs cap ok (.seeds j n e) (.close j n) id { s.desk with book := B }) B V := by
  have := tested_pair G t (gate := gate) (ok := ok) (x := .seeds j n e) (no := .close j n) id ⟨trivial, trivial, nofun, fun _ _ => rfl⟩ (fun _ => ⟨id, nofun⟩)
    nofun (fun u => by rw [propext (h u)]) fun u => ⟨id, fail_list t.loc id _ id (fun _ => rfl) nofun (fun _ => rfl) fun o _ => if_neg fun a => h' u a.2⟩
  erw [map_eta] at this; exact this
theorem move_seeds (j n e) : Moves g C C' Cs cap key (.seeds j n e) s Bd M B V := by
  obtain ⟨ρ, bk, sm⟩ := t.book
  have ls : s.desk.book.lists = B.lists := by rw [bk]; rfl
  simp only [Moves, Pair, outerMove, relay, ls, lawWith_seq]
  rcases ho : B.lists j n with _ | o
  · simp only [Option.elim, lawWith_pure, PMF.pure_bind]; exact seeds_pair G t nofun fun _ => id
  obtain ⟨rfl, al⟩ := G.keeps.seeds s Bd j n o e t.inv (ls ▸ ho)
  have st : Bd.set = M.set := (congrArg Notes.set t.notes :)
  have lg : Bd.log = M.log := (congrArg Notes.log t.notes :)
  obtain ⟨v, hv⟩ : ∃ v : p.Place → Long, ∀ y, v y = (M.set (.commit o.list.coin (p.keeper (.coin o.list.coin) y) (e y))).getD
    (ownOf g (.oracle (.commit o.list.coin (p.keeper (.coin o.list.coin) y) (e y)))) := ⟨_, fun _ => rfl⟩
  have a₁ := (G.read p R _ _ _ _ _ Bd.toNotes () (owns_lower g)).2.2.2.2 _ e o.list.coin (· = o.list.sealed) v fun y => (hv y).trans (by rw [st])
  have a₂ := (G.read p R _ _ _ _ _ M (B, V) (owns_upper g C Cs cap key)).2.2.2.2 _ e o.list.coin (· = o.list.sealed) v hv
  simp only [Option.elim]
  erw [last_post, a₂]
  unfold board; rw [if_pos al]; erw [lawWith_map, a₁]
  simp only [PMF.pure_map, PMF.pure_bind, lg, lockForm, true_implies]
  refine seeds_pair G (t.heard G _) (gate := v = o.list.sealed ∧ Bd.settled o.list = some e) (ok := v = o.list.sealed) (fun u => ⟨fun a => ?_, fun ⟨r, a, o', b, c, d, f⟩ => ⟨u, ?_⟩⟩) fun u a => u a.1
  · obtain ⟨r, b, c⟩ := t.known.settled _ _ a.2
    have := (t.known.recs _ r b).2.2.2
    rw [c, a.2] at this
    split_ifs at this with q
    exact ⟨r, b, o, ho, c, q, Option.some.inj this⟩
  · obtain rfl : o = o' := Option.some.inj (ho.symm.trans b)
    rw [← c, (t.known.recs _ r a).2.2.2, if_pos d, f]
theorem show_pair {j n i b ok} (h : ok → Book.step C Cs cap gate (.show j n i b) B = Book.step C Cs cap (B.Lets (.show j n i b)) (.show j n i b) B)
    (h' : ¬ ok → ¬ gate) : Pair g C Cs cap key (booked C Cs cap key gate (.show j n i b) s) Bd
      ((fun r => (r.1, r.2, M)) <$> tested C Cs cap ok (.show j n i b) (.close j n) id { s.desk with book := B }) B V := by
  have := tested_pair G t (gate := gate) (ok := ok) (x := .show j n i b) (no := .close j n) id ⟨trivial, trivial, nofun, fun _ _ => rfl⟩ (fun _ => ⟨id, nofun⟩)
    nofun h fun u => ⟨id, fail_list t.loc id _ id (fun _ => rfl) nofun (fun _ => rfl) fun o _ => if_neg fun a => h' u a.2.2⟩
  erw [map_eta] at this; exact this
theorem move_show (j n i b κ) : Moves g C C' Cs cap key (.show j n i b κ) s Bd M B V := by
  obtain ⟨ρ, bk, sm⟩ := t.book
  have ls : s.desk.book.lists = B.lists := by rw [bk]; rfl
  have sh : Desk.shown { s.desk with book := B } j n i b = s.desk.shown j n i b := by simp only [Desk.shown, bk]; rfl
  simp only [Moves, Pair, outerMove, relay, sh, lawWith_seq]
  rcases ho : B.lists j n with _ | o
  · simp only [Desk.shown, ls, ho, Option.map_none, Option.elim, lawWith_pure, PMF.pure_bind]; exact show_pair G t nofun fun _ => id
  obtain ⟨c, hc⟩ : ∃ c, s.desk.shown j n i b = some c := by simp only [Desk.shown, ls, ho, Option.map_some]; exact ⟨_, rfl⟩
  have st : Bd.set = M.set := (congrArg Notes.set t.notes :)
  let v (y : p.Place) : Word := (M.set (.show c.1 (p.keeper (.attempt c.1) y) b (κ y))).getD (ownOf g (.oracle (.show c.1 (p.keeper (.attempt c.1) y) b (κ y))))
  have r := G.read p R _ _ _ _ _ M (B, V) (owns_upper g C Cs cap key)
  have a₂ := r.2.2.2.1 _ _ (fun y => M.read (.show c.1 (p.keeper (.attempt c.1) y) b (κ y))) v fun y => r.2.1 _
  simp only [ls, ho, hc, Option.elim]
  erw [lawWith_map, a₂]
  simp only [PMF.pure_map, PMF.pure_bind]
  split_ifs with u
  swap
  · rw [pure_bind]
    refine show_pair G t (fun _ => ?_) fun _ => id
    simp only [Book.step, act, onList, ho, Option.elim, u, false_and]
  obtain ⟨e, al⟩ := G.keeps.shows s Bd j n o i b κ c t.inv (ls ▸ ho) u hc
  have r' := G.read p R _ _ _ _ _ Bd.toNotes () (owns_lower g)
  have a₁ := r'.2.2.2.1 _ _ (fun y => Bd.read (.show c.1 (p.keeper (.attempt c.1) y) b (κ y))) v fun y => (r'.2.1 _).trans (by rw [st])
  rw [lawWith_seq]; erw [last_post]
  unfold board; rw [if_pos al]; dsimp only; rw [lawWith_map, ← e]
  erw [a₁]
  simp only [PMF.pure_map, PMF.pure_bind, lockForm, true_implies]
  refine show_pair G t (fun w => ?_) fun w a => w a.1
  rw [propext (show (v = c.2 ∧ (o.list, i, b) ∈ Bd.released) ↔ B.Lets (.show j n i b) from ⟨fun a => ?_, fun ⟨r, a, o', d, f, q⟩ => ⟨w, ?_⟩⟩)]
  · obtain ⟨r, d, f⟩ := t.known.released _ _ _ a.2
    rw [(t.loc.opened _ _ _ ho).coin] at d
    exact ⟨r, d, o, ho, f, ((t.known.verdicts _ r i d).1 b).2 (f ▸ a.2)⟩
  · obtain rfl : o = o' := Option.some.inj (ho.symm.trans d)
    exact f ▸ ((t.known.verdicts _ r i a).1 b).1 q

end OutsideTables.Wire.Ends
