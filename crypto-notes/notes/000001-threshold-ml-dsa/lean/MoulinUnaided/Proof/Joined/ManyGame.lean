import MoulinUnaided.Proof.Joined.ManyFill
/-! # The game with draws ahead, lazily and at the naming -/
noncomputable section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same
variable {G : ℕ} {Q : Caps} {C : Finset ℕ}

abbrev Sh := Res × Board rounds
def fetchE (bad : ℕ → Prop) (i sid : ℕ) (t : Task) (new : Bool) (z : Res) : Prog Oracle Oracle.Answer (Option Fetched × Res) :=
  (z.1.may bad i sid t new).elim (pure (none, z)) fun N => (z.1.drawn sid).elim
    ((fun f => (some (f i), z.1.give i sid new f, moved z.2.1 sid t, update z.2.2 sid none)) <$>
      (z.2.2 sid).elim (sample (totals (keyAt z.2.1 sid t) t) >>= fun x => deliver bad t N x <$> sample (Extra.law t.size))
        fun F => pure (F (keyAt z.2.1 sid t)))
    fun f => pure (some (f i), z.1.give i sid new f, z.2)
/-- How the calls of an honest step are answered. -/
def link (bad : ℕ → Prop) (i : ℕ) : (y : Call) → Sh → Prog Oracle Oracle.Answer (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds) y × Sh)
  | .inl (.inl x), z => .ask x fun r => .ret (r, z)
  | .inl (.inr (.fetch sid t new)), z => (fun r => (r.1, r.2, z.2)) <$> fetchE bad i sid t new z.1
  | .inl (.inr (.name ..)), z => pure ((), z)
  | .inr y, z => pure ((Board.act bad i y z.2).1, z.1, (Board.act bad i y z.2).2)
theorem fetch_same (i sid t new) (z : Res) : (fetchE (· ∈ C) i sid t new z).Same (sample (fetchP C i sid t new z)) := by
  have one {α : Type} (a : α) : (pure a : Prog Oracle Oracle.Answer α).Same (sample (.pure a)) := by
    simpa only [bind_pure] using (Prog.Same.sample_pure (Q := Oracle) (R := Oracle.Answer) a pure).symm
  rw [fetchE, fetchP]
  cases z.1.may (· ∈ C) i sid t new with
  | none => exact one _
  | some N =>
    cases z.1.drawn sid with
    | some f => exact one _
    | none =>
      refine .trans (Prog.Same.map ?_ _) (map_sample ..)
      cases z.2.2 sid with
      | some F => exact one _
      | none => exact (Prog.Same.right _ fun x => map_sample ..).trans (sample_seq ..)
def fillSh (C : Finset ℕ) (L : List ℕ) (z : Sh) : PMF Sh := (fill C L z.1).map (·, z.2)
theorem comm_still {α : Type} (L) (p : Board rounds → Prog Oracle Oracle.Answer (α × Board rounds)) (z : Sh) :
    Comm (fillSh C L) (fun z => (fun r => (r.1, z.1, r.2)) <$> p z.2) z := by
  simp only [Comm, bind_map_left, fillSh]
  refine .trans (Prog.Same.right _ fun r => ((map_sample ..).symm.map _)) (.trans ?_ (Prog.Same.sample_map ..).symm)
  simp only [Functor.map_map, ← bind_pure_comp]
  simp only [LawfulMonad.bind_assoc, pure_bind]
  exact (Prog.Same.sample_comm _ (p z.2) fun b r => pure (r.1, b, r.2)).symm
theorem comm_link (i L) (y z) (hy : isName y = false) : Comm (fillSh C L) (link (· ∈ C) i y) z := by
  rcases y with (x | (_ | ⟨sid, t, new⟩)) | y
  · exact comm_still L (fun b => (·, b) <$> call x) z
  · cases hy
  · refine .trans (Prog.Same.left ((fetch_same ..).map _) _) (.trans ?_ (Prog.Same.right _ fun z => ((fetch_same ..).map _).symm))
    simp only [bind_map_left, fillSh]
    refine .trans (Prog.Same.right _ fun r => map_sample ..) (.trans (sample_seq ..)
      (.trans (.of_eq (congrArg _ ?_)) (.trans (sample_seq ..).symm (Prog.Same.right _ fun z => (map_sample ..).symm))))
    have := congrArg (PMF.map fun r : Option Fetched × Res => (r.1, r.2, z.2)) (fetch_fill (C := C) i sid t new L z.1)
    simpa only [PMF.map_bind, PMF.map_comp, PMF.bind_map, comp_def] using this
  · exact comm_still L (fun b => pure (Board.act (· ∈ C) i y b)) z
/-- What an honest step keeps of the resource. -/
def Stays (z z' : Res) : Prop := z'.1.named = z.1.named ∧ z'.1.count = z.1.count ∧ z'.2.1.key = z.2.1.key ∧
  (∀ sid, z.1.named sid = none → z'.1.drawn sid = z.1.drawn sid) ∧ ∀ sid, z.2.2 sid = none → z'.2.2 sid = none
theorem Stays.refl (z : Res) : Stays z z := ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ => id⟩
theorem link_stays {bad i} (z₀ : Res) (y) (z : Sh) (_ : isName y = false) (h : Stays z₀ z.1) : Leaves (fun r => Stays z₀ r.2.1) (link bad i y z) := by
  rcases y with (x | (_ | ⟨sid, t, new⟩)) | y
  · exact fun _ => h
  · exact h
  · refine Leaves.map _ ?_
    rw [fetchE]
    cases hm : z.1.1.may bad i sid t new with
    | none => exact h
    | some N =>
      have give (f k T) (hk : k.key = z.1.2.1.key) (hT : ∀ j, z.1.2.2 j = none → T j = none) : Stays z₀ (z.1.1.give i sid new f, k, T) :=
        ⟨h.1, h.2.1, hk.trans h.2.2.1, fun j hj => (update_of_ne (fun e => by rw [← h.1, e, may_named hm] at hj; cases hj) ..).trans
          (h.2.2.2.1 j hj), fun j hj => hT j (h.2.2.2.2 j hj)⟩
      cases z.1.1.drawn sid with
      | some f => exact give _ _ _ rfl fun _ => id
      | none => exact Leaves.map _ (Leaves.of_forall (fun f => give f (moved z.1.2.1 sid t) (update z.1.2.2 sid none) rfl fun j hj => by
          by_cases e : j = sid
          exacts [by rw [e, update_self], (update_of_ne e ..).trans hj]) _)
  · exact h
abbrev St (Q : Caps) := Log (scheme Q) × (ℕ → Machine) × Sh
/-- The moves other than namings. -/
def host (Q : Caps) (C : Finset ℕ) : (x : Move (scheme Q)) → St Q → Prog Oracle Oracle.Answer (x.Reply × St Q)
  | .oracle z, u => .ask z fun r => .ret (r, u)
  | .step i n x, u => if ¬ u.1.Corrupt i ∧ (model Q).allows u.1 i n x ∧ (x.isLeft → ∀ t, ¬ u.1.Started i n t) then .draw (PMF.pure ()) fun _ =>
      (fun r => (some r.1.1, u.1.add (.step i n x r.1.1.1 r.1.1.2), @update _ _ (fun _ _ => propDecidable _) u.2.1 i r.1.2, r.2)) <$>
        ((u.2.1 i).step i n x).serve (link (· ∈ C) i) u.2.2
    else pure (none, u)
  | .corrupt _, u => pure (none, u)
  | .ideal c (.inl (.name ..)), u => pure (if ∀ i ∈ c, u.1.Corrupt i then some () else none, u)
  | .ideal c (.inl (.fetch ..)), u => pure (if ∀ i ∈ c, u.1.Corrupt i then some none else none, u)
  | .ideal c (.inr (.inl y)), u => pure (if ∀ i ∈ c, u.1.Corrupt i then some (Act.idle (τ := τ) y) else none, u)
  | .ideal c (.inr (.inr y)), u => pure (if ∀ i ∈ c, u.1.Corrupt i then
      (some (u.2.2.2.look (· ∈ C) y).1, u.1, u.2.1, u.2.2.1, (u.2.2.2.look (· ∈ C) y).2) else (none, u))
def St.on (u : St Q) (z : Res) : St Q := (u.1, u.2.1, z, u.2.2.2)
/-- The game that draws at the first fetch, and the one that draws at the naming. -/
def lazily (G : ℕ) (Q : Caps) (C : Finset ℕ) : (x : Move (scheme Q)) → St Q → Prog Oracle Oracle.Answer (x.Reply × St Q)
  | .ideal c (.inl (.name sid t N)), u => pure (if ∀ i ∈ c, u.1.Corrupt i then (some (), u.on (named G Q C sid t N u.2.2.1)) else (none, u))
  | x, u => host Q C x u
def eager (G : ℕ) (Q : Caps) (C : Finset ℕ) : (x : Move (scheme Q)) → St Q → Prog Oracle Oracle.Answer (x.Reply × St Q)
  | .ideal c (.inl (.name sid t N)), u => let z := named G Q C sid t N u.2.2.1
    if ∀ i ∈ c, u.1.Corrupt i then
      if Takes G Q C u.2.2.1.1 sid t then (fun F => (some (), u.on (setAhead z sid F))) <$> sample (ahead C z.2.1 sid t N)
      else pure (some (), u.on z)
    else pure (none, u)
  | x, u => host Q C x u
theorem lazily_of {x : Move (scheme Q)} (h : ¬ Move.names x) : lazily G Q C x = host Q C x ∧ eager G Q C x = host Q C x := by
  rcases x with _ | _ | _ | ⟨c, (_ | _) | _⟩ <;> first | exact ⟨rfl, rfl⟩ | exact absurd trivial h
theorem host_stays (hN : NoName) (x : Move (scheme Q)) (u : St Q) :
    Leaves (fun r => Stays u.2.2.1 r.2.2.2.1 ∧ ∀ i, r.2.1.Corrupt i ↔ u.1.Corrupt i) (host Q C x u) := by
  have refl : Stays u.2.2.1 u.2.2.1 ∧ ∀ i, u.1.Corrupt i ↔ u.1.Corrupt i := ⟨.refl _, fun _ => .rfl⟩
  rcases x with z | ⟨i, n, x⟩ | i | ⟨c, (_ | _) | y | y⟩
  · exact fun _ => refl
  · rw [host]; split_ifs
    · exact fun _ => Leaves.map _ ((leaves_serve (B := fun z : Sh => Stays u.2.2.1 z.1) (link_stays _) _ (hN ..) _ refl.1).mono fun r hr =>
        ⟨hr, fun j => by simp [Log.Corrupt, Log.add]⟩)
    · exact refl
  all_goals first | exact refl | (rw [host]; split_ifs <;> exact refl)
def fillSt (C : Finset ℕ) (L : List ℕ) (u : St Q) : PMF (St Q) := (fillSh C L u.2.2).map fun z => (u.1, u.2.1, z)
theorem comm_host (hN : NoName) (x : Move (scheme Q)) (L) (u : St Q) : Comm (fillSt C L) (host Q C x) u := by
  refine .trans ?_ (Prog.Same.sample_map ..).symm
  refine .trans (Prog.Same.right _ fun r => ((map_sample ..).symm.map _)) ?_
  simp only [Functor.map_map]
  have still (p : Board rounds → Prog Oracle Oracle.Answer (x.Reply × Board rounds))
      (hp : ∀ z : Sh, host Q C x (u.1, u.2.1, z) = (fun r => (r.1, u.1, u.2.1, z.1, r.2)) <$> p z.2) :
      (host Q C x u >>= fun r => (fun a => (r.1, r.2.1, r.2.2.1, a)) <$> sample (fillSh C L r.2.2.2)).Same
        (sample (fillSh C L u.2.2) >>= fun a => host Q C x (u.1, u.2.1, a)) := by
    have := (comm_still (C := C) L p u.2.2).then fun r => pure (r.1, u.1, u.2.1, r.2)
    simp only [bind_map_left, bind_pure_comp, Functor.map_map] at this
    simp only [show host Q C x u = _ from hp u.2.2, hp, bind_map_left]
    exact this
  rcases x with z | ⟨i, n, x⟩ | i | ⟨c, (_ | _) | y | y⟩
  · exact still (fun b => (·, b) <$> call z) fun _ => rfl
  · by_cases h : ¬ u.1.Corrupt i ∧ (model Q).allows u.1 i n x ∧ (x.isLeft → ∀ t, ¬ u.1.Started i n t)
    swap
    · exact still (fun b => pure (none, b)) fun _ => if_neg h
    simp only [host, if_pos h]
    refine .trans (Prog.Same.sample_pure () _) (.trans ?_ (Prog.Same.right _ fun z => (Prog.Same.sample_pure () _).symm))
    have := (comm_serve (comm_link (C := C) i L) _ (hN i n x (u.2.1 i)) u.2.2).then fun r =>
      pure (some r.1.1, u.1.add (.step i n x r.1.1.1 r.1.1.2), @update _ _ (fun _ _ => propDecidable _) u.2.1 i r.1.2, r.2)
    simp only [bind_pure_comp] at this
    refine .trans (.of_eq ?_) this
    exact bind_map_left (m := Prog Oracle Oracle.Answer) ..
  · exact still (fun b => pure (none, b)) fun _ => rfl
  · exact still (fun b => pure (if ∀ i ∈ c, u.1.Corrupt i then some () else none, b)) fun _ => rfl
  · exact still (fun b => pure (if ∀ i ∈ c, u.1.Corrupt i then some none else none, b)) fun _ => rfl
  · exact still (fun b => pure (if ∀ i ∈ c, u.1.Corrupt i then some (Act.idle (τ := τ) y) else none, b)) fun _ => rfl
  · refine still (fun b => pure (if ∀ i ∈ c, u.1.Corrupt i then (some (b.look (· ∈ C) y).1, (b.look (· ∈ C) y).2) else (none, b))) fun z => ?_
    simp only [host]; split_ifs <;> rfl
theorem takes_iff {b : Prep} {sid t} (N) : Takes G Q C b sid t ↔ b.named sid = none ∧ (b.nameUpTo G Q (· ∈ C) sid t N).named sid = some (t, N) := by
  refine and_congr_right fun h => ?_
  unfold name Prep.nameUpTo; dsimp only; split_ifs <;> simp [h]
theorem upTo_of_not {b : Prep} {sid t} (N) (h : ¬ Takes G Q C b sid t) : b.nameUpTo G Q (· ∈ C) sid t N = b := by
  rw [takes_iff N] at h
  unfold Prep.nameUpTo at h ⊢; dsimp only at h ⊢; split_ifs at h ⊢ with c
  exacts [absurd ⟨c.1, update_self ..⟩ h, rfl]
/-- The two games give each adversary one result. -/
theorem lazy_eager (hN : NoName) {α β : Type} (k : α → Log (scheme Q) → Prog Oracle Oracle.Answer β)
    (p : Prog (Move (scheme Q)) Move.Reply α) (u : St Q) (L) (hL : ∀ sid ∈ L, u.2.2.1.1.named sid ≠ none)
    (hd : ∀ sid, u.2.2.1.1.named sid = none → u.2.2.1.1.drawn sid = none ∧ u.2.2.1.2.2 sid = none) :
    (p.serve (lazily G Q C) u >>= fun r => k r.1 r.2.1).Same
      (sample (fillSt C L u) >>= fun u' => p.serve (eager G Q C) u' >>= fun r => k r.1 r.2.1) := by
  induction p generalizing u L with
  | ret a =>
    refine .trans ?_ (Prog.Same.sample_map ..).symm
    exact (Prog.Same.sample_const _ (k a u.1)).symm
  | draw d f ih =>
    refine .trans (Prog.Same.right (sample d) fun b => ih b u L hL hd) ?_
    exact Prog.Same.sample_comm d _ fun b u' => (f b).serve (eager G Q C) u' >>= fun r => k r.1 r.2.1
  | ask x f ih =>
    have e (h) (u : St Q) : ((Prog.ask x f).serve h u >>= fun r => k r.1 r.2.1) =
        h x u >>= fun r => (f r.1).serve h r.2 >>= fun r => k r.1 r.2.1 := LawfulMonad.bind_assoc (h x u) _ _
    simp only [e]
    by_cases hn : Move.names x
    swap
    · rw [(lazily_of hn).1, (lazily_of hn).2]
      refine .trans (same_leaves (host_stays hN x u) fun r hr => ih r.1 r.2 L (fun sid h => hr.1.1 ▸ hL sid h) fun sid h => ?_)
        ((comm_host hN x L u).then fun r => (f r.1).serve (eager G Q C) r.2 >>= fun r => k r.1 r.2.1)
      have h' : u.2.2.1.1.named sid = none := hr.1.1 ▸ h
      exact ⟨(hr.1.2.2.2.1 sid h').trans (hd sid h').1, hr.1.2.2.2.2 sid (hd sid h').2⟩
    rcases x with _ | _ | _ | ⟨c, (⟨sid, t, N⟩ | _) | _⟩ <;> first | exact hn.elim | skip
    have open' (L) (u : St Q) (F : St Q → Prog Oracle Oracle.Answer β) : (sample (fillSt C L u) >>= F).Same
        (sample (fill C L u.2.2.1) >>= fun z => F (u.on z)) := .trans (Prog.Same.sample_map ..) (Prog.Same.sample_map ..)
    refine .trans ?_ (open' ..).symm
    by_cases h1 : ∀ i ∈ c, u.1.Corrupt i
    swap
    · rw [lazily, if_neg h1]
      refine ((ih none u L hL hd).trans (open' ..)).trans (Prog.Same.right _ fun z => .of_eq ?_)
      rw [eager, if_neg (by exact h1)]; rfl
    rw [lazily, if_pos h1, pure_bind]
    have nk := upTo_keeps (G := G) (Q := Q) (C := C) u.2.2.1.1 sid t N
    have back (j) (h : (u.2.2.1.1.nameUpTo G Q (· ∈ C) sid t N).named j = none) : u.2.2.1.1.named j = none :=
      by_contra fun c => c ((nk.2.2 j (.inl c)).symm.trans h)
    have hd' (j) (h : (u.2.2.1.1.nameUpTo G Q (· ∈ C) sid t N).named j = none) := And.intro
      ((congrFun nk.1 j).trans (hd j (back j h)).1) (hd j (back j h)).2
    by_cases h2 : Takes G Q C u.2.2.1.1 sid t
    swap
    · refine ((ih (some ()) (u.on (named G Q C sid t N u.2.2.1)) L (fun j hj => mt (back j) (hL j hj)) hd').trans (open' ..)).trans ?_
      show (sample (fill C L (named G Q C sid t N u.2.2.1)) >>= _).Same _
      rw [name_fill L _ hL]
      refine .trans (Prog.Same.sample_map ..) (Prog.Same.sample_right _ fun z hz => .of_eq ?_)
      rw [eager, if_pos (by exact h1), if_neg (by rw [show (u.on z).2.2.1.1 = _ from (fill_keeps L _ z hz).1]; exact h2)]; rfl
    refine ((ih (some ()) (u.on (named G Q C sid t N u.2.2.1)) (sid :: L) (fun j hj => ?_) hd').trans (open' ..)).trans ?_
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact fun e => nomatch ((takes_iff N).1 h2).2.symm.trans e
      · exact mt (back j) (hL j hj)
    show (sample (fill C (sid :: L) (named G Q C sid t N u.2.2.1)) >>= _).Same _
    rw [fill, name_fill L _ hL, PMF.bind_map]
    refine .trans (Prog.Same.sample_bind ..) (Prog.Same.sample_right _ fun z hz => ?_)
    obtain ⟨k1, -, k3⟩ := fill_keeps L _ z hz
    have w : Waits (named G Q C sid t N z) sid (t, N) := ⟨by rw [named, k1]; exact ((takes_iff N).1 h2).2,
      by rw [named, k1]; exact (congrFun nk.1 sid).trans (hd sid h2.1).1, (k3 sid h2.1).trans (hd sid h2.1).2⟩
    rw [comp_apply, fillOne_draw w, eager, if_pos (by exact h1), if_pos (by rw [show (u.on z).2.2.1.1 = _ from k1]; exact h2), bind_map_left]
    exact Prog.Same.sample_map ..
end MoulinUnaided.Joined.Many
