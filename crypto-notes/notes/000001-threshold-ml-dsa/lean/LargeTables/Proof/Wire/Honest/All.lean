import LargeTables.Proof.Wire.Honest.Host

/-! # Honest runs on messages: what late calls keep, and facts on all ends -/
noncomputable section
namespace LargeTables.Wire.Calm
open Common Common.KeyOnly SeedEngine Finset Function Classical Clerk
open MoulinTables (Name Item Sums Plus lookUp)
open MoulinCores (Chal)
open LargeTables.Signer.Honest (Guide Late act_late only_bind only_map only_call only_each only_pure leaves_bind leaves_all)
variable {p : Profile} {R : Rings p} {α β : Type} {H : Bytes → Out} {g : Tables R} {C C' : Finset p.Party} {Q : ℕ} {key : Key}

def LateTurn : Bytes ⊕ Turn R → Prop
  | .inl _ | .inr (.move (.hash _)) | .inr (.move (.release ..)) | .inr (.move (.show ..)) | .inr (.move (.late (.plus ..)))
  | .inr (.move (.late (.list ..))) | .inr (.move (.late (.number ..))) => True
  | _ => False
structure Kept (s t : Stock R) : Prop where
  (vault : t.vault = s.vault) (mine : t.desk.mine = s.desk.mine) (grows : Grows s.desk.shifts t.desk.shifts) (signed : s.desk.book.signed ⊆ t.desk.book.signed)
theorem Kept.refl (s : Stock R) : Kept s s := ⟨rfl, rfl, fun _ _ h => h, List.Subset.refl _⟩
theorem Kept.trans {s t u : Stock R} (a : Kept s t) (b : Kept t u) : Kept s u :=
  ⟨b.vault.trans a.vault, b.mine.trans a.mine, fun x y e => b.grows x y (a.grows x y e), List.Subset.trans a.signed b.signed⟩
theorem step_signed {x : Call p} (hx : Late (.inr x)) (B : Book p) : Leaves (fun r => B.signed ⊆ r.2.signed) (Book.step C Q x B) := by
  unfold Book.step
  split
  · exact (act_late _ B hx).2
  · cases x <;> first | exact hx.elim | exact List.Subset.refl _
theorem still_signed {x : Call p} (hx : Late (.inr x)) (B : Book p) : B.signed ⊆ (still C Q B x).signed := by
  have := step_signed (C := C) (Q := Q) hx B
  unfold still
  split
  · next e => rw [e] at this; exact this
  · exact List.Subset.refl _
theorem below_step (x : Bytes ⊕ Turn R) (s : Stock R) (hx : LateTurn x) : (∀ r ∈ (below H g C Q C' key x s).support, Kept s r.2) ∧
    ∀ G, Agrees G s.desk.shifts → ∃ r ∈ (below H g C Q C' key x s).support, Agrees G r.2.desk.shifts := by
  have det {x : Bytes ⊕ Turn R} {a} (e : below H g C Q C' key x s = PMF.pure a) (k : Kept s a.2) (t : a.2.desk.shifts = s.desk.shifts) :
      (∀ r ∈ (below H g C Q C' key x s).support, Kept s r.2) ∧
      ∀ G, Agrees G s.desk.shifts → ∃ r ∈ (below H g C Q C' key x s).support, Agrees G r.2.desk.shifts :=
    ⟨fun r hr => by rw [e] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact k, fun G h => ⟨a, e ▸ (PMF.mem_support_pure_iff _ _).2 rfl, t ▸ h⟩⟩
  have booked {x : Bytes ⊕ Turn R} {y : Call p} (hy : Late (.inr y)) {f : (y.Reply × Book p) × Shifts p → _}
      (e : below H g C Q C' key x s = (lawWith (calm H) (Book.step C Q y s.desk.book) s.desk.shifts).map fun r => (f r, Stock.on s r.1.2 r.2)) :
      (∀ r ∈ (below H g C Q C' key x s).support, Kept s r.2) ∧
      ∀ G, Agrees G s.desk.shifts → ∃ r ∈ (below H g C Q C' key x s).support, Agrees G r.2.desk.shifts := by
    rw [e]
    refine ⟨fun r hr => ?_, fun G h => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨rfl, rfl, calm_grows _ _ z hz, lawWith_leaves (step_signed hy _) _ z hz⟩
    · obtain ⟨z, hz, a⟩ := calm_some (H := H) (Book.step C Q y s.desk.book) h
      exact ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩, a⟩
  rcases x with z | x
  · exact det rfl (.refl _) rfl
  cases x <;> first | exact hx.elim | skip
  next x =>
  cases x with
  | hash z => exact det (below_hash ..) (.refl _) rfl
  | commit => exact hx.elim
  | release j n D c π =>
    refine det (below_release ..) ?_ ?_ <;> cases s.desk.book.next j n D c <;> simp only [Option.elim_none, Option.elim_some] <;> try split_ifs
    all_goals first | exact .refl _ | rfl | exact ⟨rfl, rfl, fun _ _ h => h, still_signed (x := .release j n D c) trivial _⟩
  | «show» j n i k =>
    refine det (below_show ..) ?_ ?_ <;> cases s.desk.shown j n i <;> simp only [Option.elim_none, Option.elim_some] <;> try split_ifs
    all_goals first | exact .refl _ | rfl | exact ⟨rfl, rfl, fun _ _ h => h, List.Subset.refl _⟩
  | late y =>
    cases y <;> first | exact hx.elim | skip
    · exact booked (y := .plus ..) trivial (below_plus ..)
    · exact booked (y := .list ..) trivial (below_list ..)
    · exact booked (y := .number ..) trivial (below_number ..)

variable {named : Item → Named R} {e : Name → Vec 5 Fq}
theorem clerk_late {x : Bytes ⊕ Call p} (hx : Late x) (T : Tally R) :
    Only LateTurn (clerk C named e x T) ∧ Leaves (fun r => T.log ⊆ r.2.log) (clerk C named e x T) := by
  have r := List.Subset.refl T.log
  have op (z : Hash R) : Only LateTurn (opens z) := only_call trivial
  have add (j m) : (T.add j m).log = T.log := rfl
  rcases x with z | x
  · exact ⟨only_map _ (only_call trivial), fun _ => r⟩
  cases x <;> first | exact hx.elim | simp only [clerk]
  · exact ⟨only_map _ (only_call trivial), fun _ => r⟩
  · exact ⟨only_bind (only_call trivial) fun _ => trivial, fun o => by cases o <;> exact r⟩
  · refine ⟨only_bind (only_call trivial) fun o => ?_, (leaves_bind _ _).2 (leaves_all _ fun o => ?_)⟩
    · split
      · split_ifs
        · exact only_map _ (only_bind (only_each fun _ => by split_ifs; exacts [only_map _ (op _), trivial]) fun _ => trivial)
        · trivial
      · trivial
    · split
      · split_ifs
        · exact (leaves_bind _ _).2 ((leaves_bind _ _).2 (leaves_all _ fun _ => r))
        · exact r
      · exact r
  · refine ⟨only_bind (only_call trivial) fun _ => trivial, (leaves_bind _ _).2 (leaves_all _ fun o => ?_)⟩
    split <;> exact r
  · cases T.released _ _ with
    | none => exact ⟨trivial, r⟩
    | some v =>
      exact ⟨only_bind (only_bind (only_each fun _ => by split_ifs; exacts [op _, trivial]) fun _ => only_bind (only_each fun _ => op _) fun _ => trivial)
        fun _ => trivial, (leaves_bind _ _).2 (leaves_all _ fun _ => List.subset_cons_self _ _)⟩
  · exact ⟨only_map _ (only_call trivial), fun _ => r⟩

structure Keeps (s t : St R) : Prop extends Kept s.2 t.2 where log : s.1.log ⊆ t.1.log
theorem Keeps.refl (s : St R) : Keeps s s := ⟨.refl _, List.Subset.refl _⟩
theorem Keeps.trans {s t u : St R} (a : Keeps s t) (b : Keeps t u) : Keeps s u := ⟨a.toKept.trans b.toKept, List.Subset.trans a.log b.log⟩
theorem mem_host {x : Bytes ⊕ Call p} {s : St R} {r} : r ∈ (host H g C Q C' key named e x s).support ↔
    ((r.1, r.2.1), r.2.2) ∈ (lawWith (below H g C Q C' key) (clerk C named e x s.1) s.2).support :=
  (PMF.mem_support_map_iff _ _ _).trans ⟨fun ⟨_, hz, e⟩ => e ▸ hz, fun h => ⟨_, h, rfl⟩⟩
theorem late_keeps {m : Adversary p α} (hm : Only Late m) (s : St R) : ∀ r ∈ (lawWith (host H g C Q C' key named e) m s).support, Keeps s r.2 :=
  run_keeps (K := Keeps) .refl (fun _ _ _ => .trans) (fun x s hx r hr =>
    ⟨run_keeps (K := Kept) .refl (fun _ _ _ => .trans) (fun x s hx => (below_step x s hx).1) (clerk_late hx _).1 _ _ (mem_host.1 hr),
      lawWith_leaves (clerk_late hx _).2 _ _ (mem_host.1 hr)⟩) hm s
theorem late_some {m : Adversary p α} (hm : Only Late m) {s : St R} {G : Guide p} (h : Agrees G s.2.desk.shifts) :
    ∃ r ∈ (lawWith (host H g C Q C' key named e) m s).support, Agrees G r.2.2.desk.shifts :=
  run_some (I := fun s : St R => Agrees G s.2.desk.shifts) (fun x s hx i => by
    obtain ⟨r, hr, j⟩ := run_some (I := fun s : Stock R => Agrees G s.desk.shifts) (fun x s hx => (below_step (H := H) (g := g) (C := C) (C' := C')
      (Q := Q) (key := key) x s hx).2 G) (clerk_late (C := C) (named := named) (e := e) hx s.1).1 i
    exact ⟨(r.1.1, r.1.2, r.2), mem_host.2 hr, j⟩) hm h

/-- The shifts follow G, and either the locks are known to be sealed or the log shows it. -/
def Good (G : Guide p) (sealed : Prop) (sums : List Sums) (s : St R) : Prop := Agrees G s.2.desk.shifts ∧ (sealed ∨ Shut sums s.2.vault s.1.log)
theorem Good.back {G sealed sums} {s t : St R} (h : Good G sealed sums t) (k : Keeps s t) : Good G sealed sums s :=
  ⟨h.1.back k.grows, h.2.imp_right fun a y hy => k.vault ▸ a y (k.log hy)⟩
variable (H g C Q C' key named) in
/-- Each good end of the part m meets P. -/
def All (G : Guide p) (sealed : Prop) (sums : List Sums) (m : Adversary p α) (s : St R) (P : α → St R → Prop) : Prop :=
  ∀ r ∈ (lawWith (host H g C Q C' key named fun a => (sums.getD a 0).1) m s).support, Good G sealed sums r.2 → P r.1 r.2
variable {G : Guide p} {sealed : Prop} {sums : List Sums} {s : St R} {P : α → St R → Prop}
theorem All.pure {a : α} (h : P a s) : All H g C C' Q key named G sealed sums (pure a) s P := fun r hr _ => by rw [mem_lawWith_pure.1 hr]; exact h
theorem All.bind {m : Adversary p β} {f : β → Adversary p α} {M : β → St R → Prop} (h : All H g C C' Q key named G sealed sums m s M)
    (late : ∀ b, Only Late (f b)) (h' : ∀ b t, M b t → All H g C C' Q key named G sealed sums (f b) t P) :
    All H g C C' Q key named G sealed sums (m >>= f) s P := fun r hr k => by
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  exact h' _ _ (h y hy (k.back (late_keeps (late _) _ r hr))) r hr k
theorem All.mono {m : Adversary p α} {P' : α → St R → Prop} (h : All H g C C' Q key named G sealed sums m s P) (i : ∀ a t, P a t → P' a t) :
    All H g C C' Q key named G sealed sums m s P' := fun r hr k => i _ _ (h r hr k)
theorem All.and {m : Adversary p α} {P' : α → St R → Prop} (h : All H g C C' Q key named G sealed sums m s P)
    (h' : All H g C C' Q key named G sealed sums m s P') : All H g C C' Q key named G sealed sums m s fun a t => P a t ∧ P' a t :=
  fun r hr k => ⟨h r hr k, h' r hr k⟩
theorem All.late {m : Adversary p α} (hm : Only Late m) (s : St R) : All H g C C' Q key named G sealed sums m s fun _ t => Keeps s t :=
  fun r hr _ => late_keeps hm s r hr
theorem All.ask {x : Call p} {P : x.Reply → St R → Prop} (h : ∀ r ∈ (lawWith (below H g C Q C' key) (clerk C named (fun a => (sums.getD a 0).1) (.inr x) s.1) s.2).support,
    Good G sealed sums (r.1.2, r.2) → P r.1.1 (r.1.2, r.2)) : All H g C C' Q key named G sealed sums (ask x) s P := fun r hr k => by
  rw [LargeTables.ask, lawWith_call] at hr
  exact h _ (mem_host.1 hr) k
theorem All.det {m : Adversary p β} {f : β → Adversary p α} {b : β}
    (h : lawWith (host H g C Q C' key named fun a => (sums.getD a 0).1) m s = PMF.pure (b, s))
    (h' : All H g C C' Q key named G sealed sums (f b) s P) : All H g C C' Q key named G sealed sums (m >>= f) s P := fun r hr => by
  rw [lawWith_seq, h, PMF.pure_bind] at hr; exact h' r hr
theorem All.mapM {ι : Type} {f : ι → Adversary p α} (late : ∀ i, Only Late (f i)) {Inv : List ι → List α → St R → Prop} (l done : List ι) (out : List α)
    (step : ∀ d j rest o t, done ++ l = d ++ j :: rest → Inv d o t → All H g C C' Q key named G sealed sums (f j) t fun a u => Inv (d ++ [j]) (o ++ [a]) u)
    (h : Inv done out s) : All H g C C' Q key named G sealed sums (l.mapM f) s fun o u => Inv (done ++ l) (out ++ o) u := by
  induction l generalizing done out s with
  | nil => rw [List.mapM_nil]; exact .pure (by simpa using h)
  | cons j l ih =>
    rw [List.mapM_cons]
    refine (step done j l out s rfl h).bind (fun _ => only_bind (Signer.Honest.only_mapM late _) fun _ => trivial) fun a t i => ?_
    refine (ih (done ++ [j]) (out ++ [a]) (fun d j' rest o t e => step d j' rest o t (by simpa using e)) i).bind (fun _ => trivial) fun o u i => .pure ?_
    simpa using i
theorem All.forM {ι : Type} {f : ι → Adversary p Unit} (late : ∀ i, Only Late (f i)) {Inv : List ι → St R → Prop} (l done : List ι)
    (step : ∀ d j rest t, done ++ l = d ++ j :: rest → Inv d t → All H g C C' Q key named G sealed sums (f j) t fun _ u => Inv (d ++ [j]) u)
    (h : Inv done s) : All H g C C' Q key named G sealed sums (l.forM f) s fun _ u => Inv (done ++ l) u := by
  induction l generalizing done s with
  | nil => exact .pure (by simpa using h)
  | cons j l ih =>
    refine (step done j l s rfl h).bind (fun _ => Signer.Honest.only_forM late _) fun a t i => ?_
    simpa using ih (done ++ [j]) (fun d j' rest t e => step d j' rest t (by simpa using e)) i
theorem law_hashed (x : Bytes) (s : St R) : lawWith (host H g C Q C' key named e) (LargeTables.hashed x) s = PMF.pure (H x, s) := by
  rw [LargeTables.hashed, lawWith_call]
  show (lawWith _ ((·, s.1) <$> call (R := Two (fun _ => Out) Turn.Reply) (.inl x)) s.2).map _ = _
  rw [lawWith_map, lawWith_call]
  exact (PMF.map_comp _ _ _).trans (PMF.pure_map _ _)

end LargeTables.Wire.Calm
