import OutsideTables.Proof.Wire.Rows.Sums

/-! # Rows are uniform: the two boards step by step -/
noncomputable section
namespace OutsideTables.Wire.RowStep
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Sim)
open MoulinTables (Name Item Position)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Holder} {ε ε' : ℝ} {B : Board R} {T T' : Cells R} {z : Home p}

/-! ## Parts of a step -/
theorem common {α : Type} {q : Work R α} (h : Only Common' q) (i : Tied C' Cs B T T') : Cp (Cell.law R) (Tied C' Cs B) T T' q q Same :=
  Cp.only (fun _ => shared) h i
theorem only_tab (z : Table R) (h : Common' (.inl (.inr z))) : Only Common' (tab z) := only_call h
theorem only_mine (z : Own R) (h : Common' (.inr z)) : Only Common' (mine z : Work R z.Val) := only_call h
theorem reading (c : Cell R) (h : Common' c) (i : Tied C' Cs B T T') :
    Cp (Cell.law R) (Tied C' Cs B) T T' (call c) (call c) fun v v' U _ => v = v' ∧ U c = some v := Cp.cell (shared h) i
theorem points_cp (b a) (i : Tied C' Cs B T T') :
    Cp (Cell.law R) (Tied C' Cs B) T T' (B.points C' b a) (B.points C' b a) fun m _ U _ => Holding C' B U b a m := by
  refine Cp.bind (reading lockAt trivial i) fun lock _ U U' e i _ _ => ?_
  refine Cp.bind (Cp.each (Q := fun j (g g' : GuardP R × Guard2 R) U _ => g = g' ∧ U (guardAt (nameOf b j)) = some (α := Cell.Val R (guardAt (nameOf b j))) g) (fun _ _ _ _ _ _ _ e x _ => ⟨e.1, x _ _ e.2⟩)
    (fun j _ _ i _ _ => reading (guardAt (nameOf b j)) trivial i) i) fun g _ W W' f i x _ => ?_
  exact .pure i ⟨lock, g, x _ _ e.2, fun j => (f j).2, rfl⟩
theorem rows_cp (few : #Cs < p.T) {a} {m : Mine R} {kits} (s : Settled B T z) (e : m.packed kits z a = packs C' B T z a) (i : Tied C' Cs B T T') :
    Cp (Cell.law R) (Tied C' Cs B) T T' (m.rows kits z a (signersOf B z \ Cs) <$> tab (.rows z)) (rowsOf z a) Same :=
  Cp.map ((tie few s i).mono fun _ _ _ _ h _ _ _ => h.2.rows e)
theorem gift_cp (few : #Cs < p.T) {a n} {m : Mine R} (ν A y) (s : Settled B T (.attempt n)) (e : m.packed 0 (.attempt n) a = packs C' B T (.attempt n) a)
    (i : Tied C' Cs B T T') : Cp (Cell.law R) (Tied C' Cs B) T T' (lift (gift C Cs m ν A a (signersOf B (.attempt n)) n y))
      (mine (.rows (.attempt n)) >>= fun _ => rowGift C Cs ν A a (signersOf B (.attempt n)) n y) Same := by
  rw [lift_gift]
  refine (tie few s i).bind fun r w U U' h i _ _ => ?_
  rw [rowGift, lift_gift, bind_assoc]
  refine Cp.junk (c := streamAt (.attempt n)) (free i _) i fun v W' i x => ?_
  rw [← bind_pure_comp, bind_map_left]
  refine (common (only_tail C Cs ν A a _ n y) i).same fun t _ _ i _ x' => ?_
  rw [rowsOf, bind_map_left]
  exact Cp.drawn (c := rowAt (.attempt n)) (x' _ _ (x _ _ h.1)) (.pure i (by rw [h.2.rows e]))
theorem hand_cp {g g' : Name → Work R (Gift R × (Bool → Word))} {k k' : ℕ → Work R (Rows R)} {c : Name → Work R Long} {a b} {x : Order p} (B₀ : Board R)
    (hg : ∀ j U U', Tied C' Cs B U U' → Ext T U → Cp (Cell.law R) (Tied C' Cs B) U U' (g (nameOf b j)) (g' (nameOf b j)) Same)
    (hk : ∀ j U U', Tied C' Cs B U U' → Ext T U → Cp (Cell.law R) (Tied C' Cs B) U U' (k j) (k' j) Same) (hc : ∀ n, Only Common' (c n))
    (i : Tied C' Cs B T T') : Cp (Cell.law R) (Tied C' Cs B) T T' (handBy C Cs g k c a b x B₀) (handBy C Cs g' k' c a b x B₀)
      fun r r' _ _ => r = r' ∧ r.2.key = B₀.key ∧ r.2.jobs = B₀.jobs ∧ r.2.who = B₀.who := by
  refine (Cp.each_same (fun j U U' i x _ => .ite (fun _ => (hg j U U' i x).same fun _ _ _ i _ _ => (Cp.sample _ i).same fun _ _ _ i _ _ => .pure i rfl)
    fun _ => .pure i rfl) i).same fun _ _ _ i x _ => ?_
  refine (Cp.each_same (fun j U U' i y _ => .ite (fun _ => hk j U U' i (x.trans y)) fun _ => .pure i rfl) i).same fun _ _ _ i _ _ => ?_
  refine Cp.same (common (only_each fun _ => only_ite (hc _) (only_pure _)) i) fun _ _ _ i _ _ => ?_
  refine Cp.same (common (only_each fun _ => only_ite ?_ (only_pure _)) i) fun _ _ _ i _ _ => .pure i ⟨rfl, rfl, rfl, rfl⟩
  exact only_call trivial
theorem total_cp (F : Fine C C' Cs R ε ε') (l : Label R)
    (s : ∀ g, signersOf B (homes (R := R) l.listing.signers l.position g) = l.listing.signers ∧ Settled B T (homes (R := R) l.listing.signers l.position g))
    (hg : T (guardAt l.position.kit) ≠ none) (i : Tied C' Cs B T T') : Cp (Cell.law R) (Tied C' Cs B) T T' (fromStreams C Cs l)
      ((each 3 fun g => mine (.rows (homes (R := R) l.listing.signers l.position g))) >>= fun _ => fromRows C Cs l B) Same := by
  have lock : T' lockAt = some (lockOf T) := by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (s 0).2.2.1
    rw [← i.1 lockAt trivial, lockOf, hv]; rfl
  have guard : T' (guardAt l.position.kit) = some (guardOf T l.position.kit) := by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hg
    rw [← i.1 (guardAt _) trivial, guardOf, hv]; rfl
  refine (Cp.each (Q := fun g r w _ U' => U' (rowAt (homes (R := R) l.listing.signers l.position g)) = some w ∧
      Rowed C' Cs B T (homes (R := R) l.listing.signers l.position g) r w)
    (fun _ _ _ _ _ _ _ e _ x => ⟨x _ _ e.1, e.2⟩) (fun g U U' i x _ => ?_) i).bind fun r w U U' h i _ x => ?_
  · have t := (s g).2.grows (C' := C') (.refl B) x
    exact (tie F.few t.1 i).mono fun r w _ _ e _ _ _ => ⟨e.1, fun a k => t.2.2 ▸ e.2 a k⟩
  refine Cp.drawn (c := lockAt) (x _ _ lock) (Cp.drawn (c := guardAt _) (x _ _ guard) ?_)
  refine Cp.same (common (only_tab _ trivial) i) fun π _ _ i _ y => ?_
  refine Cp.same (common (only_tab _ trivial) i) fun e _ W' i _ y' => ?_
  simp only [rest, bind_assoc, pure_bind]
  refine Cp.drawn_each (w := w) (fun g => (lawWith_call _ _ _).trans (ro_some _ (y' _ _ (y _ _ (h g).1)))) (.pure i ?_)
  rw [← honest_sum, ← honest_sum]
  exact sum_shares F l _ _ fun g => ⟨(s g).1, (h g).2⟩
theorem send_cp {t t' : (l : Label R) → l.Msg → Board R → Work R l.Msg} {j l} (h : ∀ u, Cp (Cell.law R) (Tied C' Cs B) T T' (t l u B) (t' l u B) Same)
    (i : Tied C' Cs B T T') : Cp (Cell.law R) (Tied C' Cs B) T T' (sendBy Cs t j l B) (sendBy Cs t' j l B)
      fun r r' _ _ => r = r' ∧ (r.2 = B ∨ r.2 = B.note j l r.1) := by
  unfold sendBy
  refine .ite (fun _ => .pure i ⟨rfl, .inl rfl⟩) fun _ => ?_
  refine .draw _ fun u => ?_
  dsimp only
  split_ifs
  · exact (Cp.map (S := Same) ((h u).mono fun _ _ _ _ e _ _ _ => by rw [e])).same fun _ _ _ i _ _ => .pure i ⟨rfl, .inr rfl⟩
  · exact Cp.pure i ⟨rfl, .inr rfl⟩

/-! ## The invariant -/
def Good (B : Board R) (l : Label R) : Prop := #l.listing.signers = p.T ∧
  (∀ y ∈ l.listing.items, ∃ J ∈ B.jobs (batch y), J.order.Has (batch y) y ∧ J.order.signers = l.listing.signers) ∧
  (l = .list l.listing ∨ l.position ∈ l.listing.positions)
structure Inv (B : Board R) (T : Cells R) : Prop where
  jobs : ∀ b, B.jobs b ≠ none → B.key ≠ none ∧ T lockAt ≠ none ∧ Stands B T b
  who : ∀ l j, j ∈ B.who l → Good B l
theorem Good.grows {B' : Board R} {l} (h : Good B l) (g : Grows B B') : Good B' l := ⟨h.1, fun y hy =>
  let ⟨J, a, b⟩ := h.2.1 y hy; ⟨J, (g.2 _ (by simp [show B.jobs _ = some J from a])).trans a, b⟩, h.2.2⟩
theorem Inv.same {B' : Board R} {U} (h : Inv B T) (e : Ext T U) (k : B.key ≠ none → B'.key = B.key) (j : B'.jobs = B.jobs) (w : B'.who = B.who) :
    Grows B B' ∧ Inv B' U :=
  have g : Grows B B' := ⟨k, fun _ _ => j ▸ rfl⟩
  ⟨g, fun b hb => let ⟨a, l, s⟩ := h.jobs b (j ▸ hb); ⟨k a ▸ a, (e.ne l).symm ▸ l, (s.grows g e).1⟩, fun l i hi => (h.who l i (w ▸ hi)).grows g⟩
theorem good_of {j l} (h : Inv B T) (s : B.Sends C j l) : Good B l := by
  cases l with
  | list l => exact ⟨s.1, fun y hy => let ⟨J, a, b, c, _⟩ := s.2.2.1 y hy; ⟨J, a, b, c⟩, .inl rfl⟩
  | mask l i π =>
    refine ⟨(h.who _ _ s.1).1, (h.who _ _ s.1).2.1, .inr ?_⟩
    show l.at i ∈ l.positions
    rw [Listing.at, List.getD_eq_getElem _ _ s.2.1]; exact List.getElem_mem _
  | «open» l i π v => exact ⟨(h.who _ _ s.1).1, (h.who _ _ s.1).2.1, .inr ((h.who _ _ s.1).2.2.resolve_left nofun)⟩
  | answer l i π v e => exact ⟨(h.who _ _ s.1).1, (h.who _ _ s.1).2.1, .inr ((h.who _ _ s.1).2.2.resolve_left nofun)⟩
  | respond l i π v => obtain ⟨e, s⟩ := s; exact ⟨(h.who _ _ s).1, (h.who _ _ s).2.1, .inr ((h.who _ _ s).2.2.resolve_left nofun)⟩
theorem settled_of {l : Label R} (h : Inv B T) (g : Good B l) (m : l.position ∈ l.listing.positions) :
    (∀ g, signersOf B (homes (R := R) l.listing.signers l.position g) = l.listing.signers ∧ Settled B T (homes (R := R) l.listing.signers l.position g)) ∧
    T (guardAt l.position.kit) ≠ none := by
  obtain ⟨J, a, -, a'⟩ := g.2.1 (.attempt l.position.attempt) (List.mem_flatMap.2 ⟨_, m, by simp⟩)
  obtain ⟨J', b, b'', b'⟩ := g.2.1 (.kit l.position.kit) (List.mem_flatMap.2 ⟨_, m, by simp⟩)
  have a : B.jobs l.position.attempt.unpair.1 = some J := a
  have b : B.jobs l.position.kit.unpair.1 = some J' := b
  obtain ⟨k, lock, s⟩ := h.jobs _ (by rw [a]; nofun)
  obtain ⟨-, -, s'⟩ := h.jobs _ (by rw [b]; nofun)
  have e : signersOf B (.attempt l.position.attempt) = l.listing.signers := by simp only [signersOf, Home.batch, a]; exact a'
  have e' (t) : signersOf B (.kits l.position.kit.unpair.1 t) = l.listing.signers := by simp only [signersOf, Home.batch, b]; exact b'
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    exacts [⟨rfl, k, lock, g.1, trivial⟩, ⟨e, k, lock, e ▸ g.1, s⟩, ⟨e' _, k, lock, e' _ ▸ g.1, s'⟩]
  · obtain ⟨⟨J'', c, f⟩, s'⟩ := s'
    obtain rfl : J' = J'' := Option.some.inj (b.symm.trans c)
    have := s' _ (b''.2.trans_le f.2.2.1)
    rwa [show named (.kit l.position.kit) = l.position.kit from rfl, nameOf, Nat.pair_unpair] at this
theorem who_hear (M : Notes R) (z v) : (M.hear z v).who = M.who := by cases z <;> rfl
theorem only_read (M : Notes R) (z) : Only Common' (M.read z : Work R z.Val) := by
  unfold Notes.read; cases M.set z
  exacts [only_call trivial, trivial]

theorem withJob_facts {b} {J : Job R} (job : B.jobs b = some J ∨ B.jobs b = none) : (B.withJob b J).key = B.key ∧ (B.withJob b J).who = B.who ∧
    (B.withJob b J).jobs b = some J ∧ ∀ c ≠ b, (B.withJob b J).jobs c = B.jobs c := by
  by_cases n : B.jobs b = none
  · rw [Board.withJob, if_pos n]; exact ⟨rfl, rfl, update_self b (some J) B.jobs, fun c h => update_of_ne h (some J) B.jobs⟩
  · rw [Board.withJob, if_neg n]; exact ⟨rfl, rfl, job.resolve_right n, fun _ _ => rfl⟩

/-! ## The steps -/
/-- Equal replies and boards, with the invariant. -/
def Done {α : Type} (B : Board R) : α × Board R → α × Board R → Cells R → Cells R → Prop := fun r r' U _ => r = r' ∧ Grows B r.2 ∧ Inv r.2 U
theorem enrol_cp (F : Fine C C' Cs R ε ε') {a S} (k : B.key ≠ none) (hS : #S = p.T) (i : Tied C' Cs B T T') :
    Cp (Cell.law R) (Tied C' Cs B) T T' ((leftForm C C' Cs).enrol a S B) ((rightForm C C' Cs).enrol a S B) Same := by
  refine (points_cp 0 a i).bind fun m _ U U' h i x _ => ?_
  have e : lift (enrol Cs m a S) = m.rows 0 (.enrol S) a (S \ Cs) <$> tab (.rows (.enrol S)) := by simp only [lift, enrol, look, via_map, via_call]
  rw [e]
  exact rows_cp F.few (z := .enrol S) ⟨k, h.lock, hS, trivial⟩ (h.packed nofun) i
theorem handing_cp (F : Fine C C' Cs R ε ε') {a b} {J : Job R} (k : B.key ≠ none) (fits : J.order.Fits) (at' : B.jobs b = some J) (i : Tied C' Cs B T T') :
    Cp (Cell.law R) (Tied C' Cs B) T T' ((leftForm C C' Cs).hand a b J B) ((rightForm C C' Cs).hand a b J B) fun r r' U _ =>
      (r = r' ∧ r.2.key = B.key ∧ r.2.jobs = B.jobs ∧ r.2.who = B.who) ∧ U lockAt ≠ none ∧ Stands B U b := by
  refine (points_cp b a i).bind fun m _ U U' h i x _ => ?_
  have st {W} (e : Ext U W) (z : Home p) (hz : z.batch = b) (sg : signersOf B z = J.order.signers) : Settled B W z :=
    ⟨k, (h.ext e).lock, sg ▸ fits.1, by
      have : Stands B W z.batch := hz ▸ ⟨⟨J, at', fits⟩, (h.ext e).guard⟩
      cases z <;> first | trivial | exact this⟩
  have sa (j) : signersOf B (.attempt (nameOf b j)) = J.order.signers := by simp only [signersOf, Home.batch, Nat.unpair_pair, at']; rfl
  have sk (j) : signersOf B (.kits b j) = J.order.signers := by simp only [signersOf, Home.batch, at']; rfl
  refine (hand_cp B (fun j W W' i e => ?_) (fun j W W' i e => ?_) (only_sealing Cs _ a _) i).mono fun r _ W _ e _ y _ =>
    ⟨e, (h.ext y).lock, ⟨J, at', fits⟩, (h.ext y).guard⟩
  · have hb : (Home.attempt (nameOf b j) : Home p).batch = b := congrArg Prod.fst (Nat.unpair_pair b j)
    rw [← sa j]
    exact gift_cp F.few _ _ _ (st e _ hb (sa j)) (Holding.packed (hb.symm ▸ h.ext e) nofun) i
  · rw [← sk j]
    refine rows_cp F.few (st e _ rfl (sk j)) (Holding.packed (z := .kits b j) (h.ext e) ?_) i
    rintro _ _ -
    exact ⟨by simp only [kitsOf, Home.batch, at']; rfl, fits.2.2.1⟩
theorem sending_cp (F : Fine C C' Cs R ε ε') {j l} (inv : Inv B T) (s : B.Sends C j l) (i : Tied C' Cs B T T') :
    Cp (Cell.law R) (Tied C' Cs B) T T' ((leftForm C C' Cs).send j l B) ((rightForm C C' Cs).send j l B) (Done B) := by
  have gd := good_of inv s
  refine (send_cp (t := fun l _ _ => leftTotal C Cs l) (t' := fun l _ B => rightTotal C Cs B l) (fun u => ?_) i).mono fun r _ U _ e _ x _ => ⟨e.1, ?_⟩
  · cases l
    case list l => exact common (only_map _ (only_tab _ trivial)) i
    all_goals
      have s := settled_of inv gd (gd.2.2.resolve_left nofun)
      simp only [leftTotal, rightTotal]
      exact total_cp F _ s.1 s.2 i
  · rcases e.2 with e | e <;> rw [e]
    · exact inv.same x (fun _ => rfl) rfl rfl
    · refine ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, (inv.same (B' := B) x (fun _ => rfl) rfl rfl).2.jobs, fun l' j' h => ?_⟩
      by_cases q : l' = l
      · exact q ▸ gd
      · exact inv.who l' j' (by simpa only [Board.note, update_of_ne q] using h)
theorem who_fold {β : Type} (f : β → Oracle R) (v : (t : β) → (f t).Val) (ts : List β) (M : Notes R) :
    (ts.foldl (fun M t => M.hear (f t) (v t)) M).who = M.who := by
  induction ts generalizing M with
  | nil => rfl
  | cons t ts ih => exact (ih _).trans (who_hear ..)

theorem step (F : Fine C C' Cs R ε ε') (cap : ℕ) (x : Post R) (inv : Inv B T) (i : Tied C' Cs B T T') : ∃ B₁,
    Cp (Cell.law R) (Tied C' Cs B₁) T T' (board C Cs cap (leftForm C C' Cs) x B) (board C Cs cap (rightForm C C' Cs) x B) (Done B₁) := by
  unfold board
  by_cases al : B.Allows C Cs cap x
  swap
  · rw [if_neg al, if_neg al]; exact ⟨B, .pure i ⟨rfl, .refl _, inv⟩⟩
  rw [if_pos al, if_pos al]
  cases x with
  | oracle z => exact ⟨B, .map ((common (only_read _ z) i).mono fun _ _ _ _ e _ x _ => ⟨by rw [e], inv.same x (fun _ => rfl) rfl (who_hear ..)⟩)⟩
  | mac b a j s => exact ⟨B, .map ((common (only_mine (.mac b a j s) trivial) i).mono fun _ _ _ _ e _ x _ => ⟨by rw [e], inv.same x (fun _ => rfl) rfl rfl⟩)⟩
  | key K => exact ⟨B, .pure i ⟨rfl, inv.same (.refl _) (fun h => absurd al h) rfl rfl⟩⟩
  | enrol a S => exact ⟨B, .map ((enrol_cp F al.2.1 al.2.2 i).mono fun _ _ _ _ e _ x _ => ⟨by rw [e], inv.same x (fun _ => rfl) rfl rfl⟩)⟩
  | hand a b J =>
    obtain ⟨-, k, fits, -, -, job⟩ := al
    obtain ⟨key, who, at', off⟩ := withJob_facts (job.imp_right And.left)
    have g : Grows B (B.withJob b J) := ⟨fun _ => key, fun c hc => by
      by_cases e : c = b
      exacts [e ▸ at'.trans (job.resolve_right fun h => hc (e ▸ h.1)).symm, off c e]⟩
    refine ⟨B.withJob b J, .map ((handing_cp F (key ▸ k) fits at' (i.grows g)).mono fun r _ U _ e _ x _ => ⟨by rw [e.1.1], ?_⟩)⟩
    refine Inv.same (B := B.withJob b J) ⟨fun c hc => ⟨key ▸ k, e.2.1, ?_⟩, fun l j hj => (inv.who l j (who ▸ hj)).grows g⟩ (.refl _)
      (fun _ => e.1.2.1) e.1.2.2.1 e.1.2.2.2
    by_cases q : c = b
    exacts [q ▸ e.2.2, ((inv.jobs c (off c q ▸ hc)).2.2.grows g x).1]
  | send j l => exact ⟨B, sending_cp F inv al.2 i⟩
  | seeds j l e =>
    refine ⟨B, .map (.map ((common ?_ i).mono fun c _ _ _ e _ x _ => ⟨by rw [e]; rfl, inv.same x (fun _ => rfl) rfl (who_fold ..)⟩))⟩
    exact only_each fun _ => only_read _ _
  | «show» j l i' b κ c =>
    refine ⟨B, .map ((common ?_ i).mono fun _ _ _ _ e _ x _ => ⟨by rw [e]; rfl, inv.same x (fun _ => rfl) rfl rfl⟩)⟩
    exact only_each fun _ => only_read _ _
def Rel (C' : Finset p.Helper) (Cs : Finset p.Holder) (s s' : Board R × Cells R) : Prop := s.1 = s'.1 ∧ Inv s.1 s.2 ∧ Tied C' Cs s.1 s.2 s'.2
theorem sim (F : Fine C C' Cs R ε ε') (cap : ℕ) :
    Sim (Rel C' Cs) (under (ro (Cell.law R)) (board C Cs cap (leftForm C C' Cs))) (under (ro (Cell.law R)) (board C Cs cap (rightForm C C' Cs))) := by
  rintro x ⟨B, T⟩ ⟨_, T'⟩ ⟨rfl, inv, i⟩
  obtain ⟨B₁, h⟩ := step F cap x inv i
  exact Coupled.map (Coupled.mono h (fun r r' e => ⟨by rw [e.1.1], by rw [e.1.1], e.1.2.2, e.2.1.grows e.1.2.1⟩) le_rfl le_rfl)

end RowStep
open RowStep in
theorem stepRows : StepRows := fun p R C C' Cs cap ε ε' E g u F _ => by
  rw [add_zero]
  refine (to_left C C' Cs cap E).trans ((odds_le ((sim F cap).under ?_) E).trans (from_right C C' Cs cap E))
  exact ⟨rfl, ⟨fun _ h => absurd rfl h, fun _ _ h => by simp at h⟩, fun _ _ => rfl, fun _ => .inl ⟨rfl, rfl⟩⟩

end OutsideTables.Wire
