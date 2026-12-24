import OutsideTables.Proof.Wire.Ends.Base

/-! # The three games as programs on one family of oracles -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α β σ τ Z : Type} {V : Z → Type}

/-! ## A family of oracles inside the large one -/
variable (R) in
structure Into (ν : (z : Z) → PMF (V z)) where
  e : Z → U R
  inj : Injective e
  out : ∀ z, UV R (e z) → V z
  same : ∀ z, (law R (e z)).map (out z) = ν z
namespace Into
variable {ν : (z : Z) → PMF (V z)} (I : Into R ν)
def read (z : Z) : Low R (V z) := I.out z <$> call (R := UV R) (I.e z)
def cut (T : Tab (UV R)) : Tab V := fun z => (T (I.e z)).map (I.out z)
theorem cut_off {T T' : Tab (UV R)} {y} (e : ∀ x, x ≠ y → T' x = T x) (h : ∀ z, I.e z ≠ y) : I.cut T' = I.cut T := funext fun z => by rw [cut, e _ (h z)]; rfl
variable (other : Tab (UV R) → β) (ho : ∀ T T' z, (∀ x, x ≠ I.e z → T' x = T x) → other T' = other T)
include ho
theorem one (z : Z) (T : Tab (UV R)) : (lawWith (ro (law R)) (I.read z) T).map (fun r => (r.1, I.cut r.2, other r.2)) =
    (ro ν z (I.cut T)).map fun r => (r.1, r.2, other T) := by
  rw [read, lawWith_map, lawWith_call, PMF.map_comp]
  rcases h : T (I.e z) with _ | v
  · rw [ro_none _ h, ro_none ν (show I.cut T z = none by rw [cut, h]; rfl), ← I.same, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (Prod.ext (funext fun y => ?_) (ho _ _ z fun x hx => by simp [update_apply, hx])))
    by_cases e : y = z
    · subst e; simp [cut]
    · simp [cut, e, I.inj.ne e]
  · rw [ro_some _ h, ro_some ν (show I.cut T z = some (I.out z v) by rw [cut, h]; rfl), PMF.pure_map, PMF.pure_map]; rfl
theorem run (c : Prog Z V α) (T : Tab (UV R)) : (lawWith (ro (law R)) (c.via I.read) T).map (fun r => (r.1, I.cut r.2, other r.2)) =
    (lawWith (ro ν) c (I.cut T)).map fun r => (r.1, r.2, other T) := by
  induction c using Prog.induction_do generalizing T with
  | hp a => simp only [via_pure, lawWith_pure, PMF.pure_map]
  | hs γ l k ih => simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind, ih]
  | hc z k ih =>
    rw [via_bind, via_call, lawWith_seq, lawWith_call_seq, PMF.map_bind, PMF.map_bind]
    simp only [ih]
    have := congrArg (PMF.bind · fun r : V z × Tab V × β => (lawWith (ro ν) (k r.1) r.2.1).map fun u => (u.1, u.2, r.2.2)) (I.one other ho z T)
    simpa only [PMF.bind_map, comp_def] using this
end Into

variable (R) in
def intoHash : Into R fun _ : Bytes => unif Out := ⟨.inl, Sum.inl_injective, fun _ => id, fun _ => PMF.map_id _⟩
variable (R) in
def intoCells : Into R (Cell.law R) := ⟨.inr, Sum.inr_injective, fun _ => id, fun _ => PMF.map_id _⟩
variable (R) in
def intoOwn : Into R (Own.law (R := R)) := ⟨fun z => .inr (.inr z), fun _ _ e => by simpa using e, fun _ => id, fun _ => PMF.map_id _⟩
/-- The cell of a table. -/
def place : Table R → Cell R | .oracle z => .inr (.oracle z) | .mac b a j s => .inr (.mac b a j s) | z => .inl (.inr z)
variable (R) in
def intoTables : Into R (Table.law (R := R)) where
  e z := .inr (place z)
  inj a b e := by cases a <;> cases b <;> simp_all [place]
  out z := match z with
    | .oracle _ | .rows _ | .parts _ | .seeds _ | .makers _ | .pads _ | .mac .. | .locks | .guards _ => id
  same z := by cases z <;> exact PMF.map_id _
theorem read_hash : (intoHash R).read = hashed := funext fun _ => id_map _
theorem read_cells (c : Work R α) : c.via (intoCells R).read = cells c := congrArg c.via (funext fun _ => id_map _)
theorem read_own (z : Own R) : (intoOwn R).read z = cells (mine z) := (id_map _).trans (via_call ..).symm
theorem read_tables (z : Table R) : (intoTables R).read z = cells (cellOf z) := by cases z <;> exact (id_map _).trans (via_call ..).symm
/-- The table of the hash. -/
abbrev hashes : Tab (UV R) → Bytes → Option Out := (intoHash R).cut
abbrev rom := ro (V := fun _ : Bytes => Out) fun _ => unif Out
theorem lazy_hashed (c : P α) (T : Tab (UV R)) : lazy (law R) (c.via hashed) T = lazy (fun _ => unif Out) c (hashes T) := by
  have := congrArg (PMF.map Prod.fst) ((intoHash R).run (fun _ => ()) (fun _ _ _ _ => rfl) c T)
  simpa only [PMF.map_comp, read_hash, comp_def, ← MoulinCores.Blur.lazy_ro, lazy_eq_lawWith] using this

/-- Private oracles beside a host `G` are cells beside code `k` that acts as `G`. -/
theorem keeps_run {Q : Type} {A : Q → Type} {ν : (z : Z) → PMF (V z)} (I : Into R ν) {G : (x : Q) → τ → PMF (A x × τ)}
    {k : (x : Q ⊕ Z) → σ → Low R (Two A V x × σ)} (abs : σ → Tab (UV R) → τ) (off : ∀ s T T' z, (∀ x, x ≠ I.e z → T' x = T x) → abs s T' = abs s T)
    (left : ∀ x s T, (lawWith (ro (law R)) (k (.inl x) s) T).map (fun r => (r.1.1, I.cut r.2, abs r.1.2 r.2)) =
      (G x (abs s T)).map fun r => (r.1, I.cut T, r.2))
    (right : ∀ z s, k (.inr z) s = (·, s) <$> I.read z) (c : Prog (Q ⊕ Z) (Two A V) α) (s : σ) (T : Tab (UV R)) :
    (lawWith (ro (law R)) (c.serve k s) T).map (fun r => (r.1.1, I.cut r.2, abs r.1.2 r.2)) = lawWith (under G (keeps ν)) c (I.cut T, abs s T) := by
  rw [← lawWith_abs (h := under (ro (law R)) k) (fun u => (I.cut u.2, abs u.1 u.2)) (fun x u => ?_) c (s, T), lawWith_serve, PMF.map_comp]
  · rfl
  rcases x with x | z
  · simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; exact left x u.1 u.2
  · have := I.one (abs u.1) (off u.1) z u.2
    simp only [under, right, lawWith_map, PMF.map_comp] at this ⊢
    refine this.trans ?_
    simp only [keeps]
    rcases e : I.cut u.2 z with _ | v
    · rw [ro_none ν e]; simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
    · rw [ro_some ν e]; simp only [lawWith_pure, PMF.pure_map]

/-- A whole run, through a host that reads less of the tables. -/
theorem chance_whole (E : Event p α) (P' : Player R α) {k : Key → (x : Move R) → σ → Low R (x.Reply × σ)} {s view}
    (L : Key → (x : Bytes ⊕ Move R) → τ → PMF (Two (fun _ => Out) Move.Reply x × τ)) (abs : σ × Tab (UV R) → τ) (back : τ → (Book p × Vault p) × (Bytes → Option Out))
    (step : ∀ key x u, (under (ro (law R)) (hostOf (k key)) x u).map (fun r => (r.1, abs r.2)) = L key x (abs u))
    (ends : ∀ u, back (abs u) = (view u.1, hashes u.2)) : chance (whole E P' k s view) = mean (ideal Stock.key) fun key =>
      mean (lawWith (L key) P' (abs (s, fun _ => none))) fun r => let v := back r.2
        lazy (fun _ => unif Out) (E key r.1 v.1.2.items v.1.1.key v.1.1.called v.1.1.signed) v.2 True := by
  rw [chance, whole, MoulinCores.Blur.lazy_seq, bind_true, lawWith_sample, mean_map]
  refine mean_congr _ fun key _ => ?_
  rw [MoulinCores.Blur.lazy_seq, bind_true, mean_lawWith_serve, ← lawWith_abs abs (step key), mean_map]
  refine mean_congr _ fun r _ => ?_
  simp only [ending, lazy_hashed, ends]
theorem pr_seq (c : P α) (f : α → P Prop) (T) : lazy (fun _ => unif Out) (c >>= f) T True =
    mean (lawWith rom c T) fun r => lazy (fun _ => unif Out) (f r.1) r.2 True := by rw [MoulinCores.Blur.lazy_seq, bind_true]

variable (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (E : Event p α) (P' : Player R α)
/-! ## The game on messages -/
def wireHost (key : Key) : (x : Bytes ⊕ Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (Two (fun _ => Out) Move.Reply x × Desk R × Vault p)
  | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr x, s => move C C' Cs cap key x s
theorem tables_run (c : With R Bytes (fun _ => Out) α) (T : Tab (UV R)) : (lawWith (ro (law R)) (tables c) T).map
    (fun r => (r.1, (intoTables R).cut r.2, hashes r.2)) = lawWith (under rom (keeps Table.law)) c ((intoTables R).cut T, hashes T) := by
  have := keeps_run (intoTables R) (G := rom) (σ := Unit)
    (k := fun x s => (·, s) <$> match x with | .inl z => hashed z | .inr z => cells (cellOf z)) (fun _ => hashes)
    (fun _ _ _ _ e => (intoHash R).cut_off e fun _ => Sum.inl_ne_inr) (fun x _ T => by
      have := congrArg (PMF.map fun r => (r.1, r.2.2, r.2.1)) ((intoHash R).one (intoTables R).cut (fun _ _ _ e => (intoTables R).cut_off e fun _ => Sum.inr_ne_inl) x T)
      simp only [lawWith_map, PMF.map_comp, read_hash] at this ⊢; exact this) (fun z _ => by rw [read_tables]) c () T
  rwa [serve_still, lawWith_map, PMF.map_comp] at this
theorem normal_wire : Pr (onWire C C' Cs cap E P') = (chance (wireGame C C' Cs cap E P')).toReal := by
  rw [wireGame, chance_whole E P' (fun key => under (under rom (keeps Table.law)) (wireHost C C' Cs cap key))
    (fun u => (u.1, (intoTables R).cut u.2, hashes u.2)) (fun t => ((t.1.1.book, t.1.2), t.2.2)) (fun key x u => ?_) fun _ => rfl, Pr, law_eq_lazy, onWire, pr_seq,
    lawWith_sample, mean_map]
  · refine congrArg _ (mean_congr _ fun key _ => ?_)
    rw [pr_seq, run, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
    rfl
  have e : hostOf (wireMove C C' Cs cap key) x u.1 = tables (wireHost C C' Cs cap key x u.1) := by
    rcases x with z | x
    · simp only [hostOf, wireHost, tables, via_map, via_call]
    · rfl
  rw [under, under, e, ← tables_run, PMF.map_comp, PMF.map_comp]
  rfl

/-! ## The caller beside a board -/
def absorbing : (x : Bytes ⊕ Post R) → (Bytes → Option Out) → Caller R (Two (fun _ => Out) Post.Reply x × (Bytes → Option Out))
  | .inl z, T => sample (rom z T)
  | .inr x, T => (·, T) <$> call x
theorem below_run (h : Host R) (c : Outer R α) (B : Board R) (T : Tab (UV R)) : (lawWith (ro (law R)) (c.serve (below h) B) T).map
    (fun r => (r.1.1, hashes r.2, r.1.2, (intoCells R).cut r.2)) =
    lawWith (under (under (ro (Cell.law R)) h) absorbing) c (hashes T, B, (intoCells R).cut T) := by
  rw [← lawWith_abs (h := under (ro (law R)) (below h)) (fun u => (hashes u.2, u.1, (intoCells R).cut u.2)) (fun x u => ?_) c (B, T), lawWith_serve, PMF.map_comp]
  · rfl
  rcases x with z | x
  · have := congrArg (PMF.map fun r => (r.1, r.2.1, u.1, r.2.2))
      ((intoHash R).one (intoCells R).cut (fun _ _ _ e => (intoCells R).cut_off e fun _ => Sum.inr_ne_inl) z u.2)
    simp only [under, below, absorbing, lawWith_map, lawWith_sample, PMF.map_comp, read_hash] at this ⊢; exact this
  · have := congrArg (PMF.map fun r => (r.1.1, r.2.2, r.1.2, r.2.1))
      ((intoCells R).run hashes (fun _ _ _ e => (intoHash R).cut_off e fun _ => Sum.inl_ne_inr) (h x u.1) u.2)
    simp only [under, below, absorbing, lawWith_map, lawWith_call, PMF.map_comp, read_cells] at this ⊢; exact this
theorem under_hashes (h : Host R) (c : P α) (t) : (lawWith (under (under (ro (Cell.law R)) h) absorbing) (c.via fun z => post (.inl z)) t).map Prod.fst =
    lazy (fun _ => unif Out) c t.1 := by
  have := congrArg (PMF.map Prod.fst) (lawWith_abs (h := fun z t => lawWith (under (under (ro (Cell.law R)) h) absorbing) (post (.inl z)) t) Prod.fst (h' := rom)
    (fun z t => by simp only [post, lawWith_call, under, absorbing, lawWith_sample, PMF.map_comp]; exact PMF.map_id _) c t)
  rwa [PMF.map_comp, ← lawWith_via, ← MoulinCores.Blur.lazy_ro] at this
theorem normal_board (h : Host R) : odds h (absorb (outer C C' Cs cap E P')) = (chance (boardGame C C' Cs cap E P' h)).toReal := by
  have a : absorb (outer C C' Cs cap E P') = Prod.fst <$> (outer C C' Cs cap E P').serve absorbing fun _ => none := by unfold absorb; congr 2
  rw [boardGame, chance_whole E P' (fun key => under (under (under (ro (Cell.law R)) h) absorbing) (outerHost C C' Cs cap key))
    (fun u => (u.1.1, hashes u.2, u.1.2, (intoCells R).cut u.2)) (fun t => ((t.1.desk.book, t.1.vault), t.2.1)) (fun key x u => ?_) fun _ => rfl, odds, a,
    MoulinCores.Blur.lazy_ro, ← mean_ind_true, mean_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve, outer,
    mean_lawWith_sample_seq]
  · refine congrArg _ (mean_congr _ fun key _ => ?_)
    rw [mean_lawWith_seq, mean_lawWith_serve]
    refine mean_congr _ fun r _ => ?_
    dsimp only
    rw [← under_hashes h _ r.2.2, ← mean_ind_true, mean_map]
  have e : hostOf (boardMove C C' Cs cap key h) x u.1 = (fun r => (r.1.1, r.1.2, r.2)) <$> (outerHost C C' Cs cap key x u.1.1).serve (below h) u.1.2 := by
    rcases x with z | x
    · simp only [hostOf, outerHost, post, serve_map, serve_call, below, Functor.map_map]
    · rfl
  rw [under, under, e, ← below_run, lawWith_map, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl

/-! ## The translator on the ideal steps -/
def bookHost : (x : Bytes ⊕ Call p) → Book p → Code p (Two (fun _ => Out) Call.Reply x × Book p)
  | .inl x, B => (·, B) <$> hash x
  | .inr x, B => Book.step C Cs cap (B.Lets x) x B
def relayHost : (x : Bytes ⊕ Move R) → Desk R × Notes R → Relay R (Two (fun _ => Out) Move.Reply x × Desk R × Notes R)
  | .inl z, s => (·, s) <$> pass (.inl z)
  | .inr x, s => relay C C' Cs cap x s
theorem guard_eq (key : Key) : guard (R := R) (p := p) key = fun x V => (keeper key x V).via hashed := by
  funext x V
  rcases x with x | x
  · simp only [guard, keeper, via_map, via_call]
  · rfl
theorem above_run (key : Key) (c : Relay R α) (s : Book p × Vault p) (T : Tab (UV R)) : (lawWith (ro (law R)) (c.serve (above C Cs cap key) s) T).map
    (fun r => (r.1.1, (intoOwn R).cut r.2, r.1.2.1, r.1.2.2, hashes r.2)) =
    lawWith (under (under (under rom (keeper key)) (bookHost C Cs cap)) (keeps Own.law)) c ((intoOwn R).cut T, s.1, s.2, hashes T) := by
  refine keeps_run (intoOwn R) (k := above C Cs cap key) (fun s T => (s.1, s.2, hashes T)) (fun _ _ _ _ e => by rw [hashes, (intoHash R).cut_off e fun _ => Sum.inl_ne_inr]) (fun x s T => ?_)
    (fun z _ => by rw [read_own]; rfl) c s T
  have e : above (R := R) C Cs cap key (.inl x) s = (fun r => (r.1.1, r.1.2, r.2)) <$> ((bookHost C Cs cap x s.1).serve (keeper key) s.2).via hashed := by
    rcases x with z | x
    · simp only [above, bookHost, hash, serve_map, serve_call, keeper, via_map, via_call, Functor.map_map]
    · rw [via_serve, ← guard_eq]; rfl
  have := congrArg (PMF.map fun r => (r.1.1.1, r.2.2, r.1.1.2, r.1.2, r.2.1))
    ((intoHash R).run (intoOwn R).cut (fun _ _ _ e => (intoOwn R).cut_off e fun _ => Sum.inr_ne_inl) ((bookHost C Cs cap x s.1).serve (keeper key) s.2) T)
  rw [e, lawWith_map, PMF.map_comp, under, PMF.map_comp]
  rw [read_hash, PMF.map_comp, PMF.map_comp, lawWith_serve, PMF.map_comp] at this
  exact this
theorem normal_steps : Pr (onSteps C Cs cap E (translate C C' Cs cap P')) = (chance (stepsGame C C' Cs cap E P')).toReal := by
  have a : translate C C' Cs cap P' = Prod.fst <$> aside Own.law (P'.serve (relayHost C C' Cs cap) ({}, {})) := by unfold translate; congr 3
  have b (A : Adversary p α) : around C Cs cap A = A.serve (bookHost C Cs cap) {} := by unfold around; congr 1
  rw [stepsGame, chance_whole E P' (fun key => under (under (under (under rom (keeper key)) (bookHost C Cs cap)) (keeps Own.law)) (relayHost C C' Cs cap))
    (fun u => (u.1.1, (intoOwn R).cut u.2, u.1.2.1, u.1.2.2, hashes u.2)) (fun t => ((t.2.2.1, t.2.2.2.1), t.2.2.2.2)) (fun key x u => ?_) fun _ => rfl,
    Pr, law_eq_lazy, onSteps, pr_seq, lawWith_sample, mean_map]
  · refine congrArg _ (mean_congr _ fun key _ => ?_)
    rw [pr_seq, b, a, aside, mean_lawWith_serve, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
    rfl
  have e : hostOf (stepsMove C C' Cs cap key) x u.1 = (fun r => (r.1.1, r.1.2, r.2)) <$> (relayHost C C' Cs cap x u.1.1).serve (above C Cs cap key) u.1.2 := by
    rcases x with z | x
    · simp only [hostOf, relayHost, pass, serve_map, serve_call, above, Functor.map_map]
    · rfl
  rw [under, under, e, ← above_run, lawWith_map, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl

theorem normal : Normal := fun _ _ C C' Cs cap _ E P' => ⟨normal_wire C C' Cs cap E P', normal_board C C' Cs cap E P', normal_steps C C' Cs cap E P'⟩

end OutsideTables.Wire.Ends
