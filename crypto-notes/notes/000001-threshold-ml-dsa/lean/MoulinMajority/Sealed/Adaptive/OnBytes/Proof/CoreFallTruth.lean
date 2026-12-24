import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallAmong
/-! # A fall: the shut strings of the party -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V} {w : Both D} {m : ℕ} {j : Party G}
variable {g : Fix G} {K : Keys G} {u : Shelf G} {F : List (Party G)} {z : GameState G}

section
variable [Bad]
/-- A run key with a fallen end is read as it is. -/
theorem rights_fallenKey (st : Stocked g F u) (mj : j ∈ F) (k rid) :
    rights g (aid (.runKey rid (pairOf j k))) (z, u) = .pure (runKey g K j k rid, z, u) := by
  have op : Opened F (pairOf j k) := by rcases le_total j k with e | e <;> simp [Opened, pairOf, e, mj]
  show fixed g ((_ <$> up (Aid.serve _ _)) >>= _) = _
  rw [Aid.serve]
  split_ifs with l o
  · obtain ⟨y, my, e⟩ := st.out rid _ l (min_le_max) op
    rcases f : u.keys.find? (fun y => (y.1, y.2.1) = (rid, pairOf j k)) with _ | y'
    · exact absurd (List.find?_eq_none.1 f y my) (by simp [e])
    have e' : (y'.1, y'.2.1) = (rid, pairOf j k) := by simpa using List.find?_some f
    have := st.keys y' (List.mem_of_find?_eq_some f)
    rw [(Prod.mk.inj e').1, (Prod.mk.inj e').2] at this
    exact congrArg (fun v => PMF.pure (v, z, u)) ((congrArg (fun o : Option (Dig × (Party G × Party G) × Dig) => o.elim 0 fun y => y.2.2) f).trans this)
  · rfl
  · exact (o (st.fallen ▸ op)).elim
theorem rights_seedsOf (st : Stocked g F u) (mj : j ∈ F) (s th) : rights g (aid (.seedsOf j s th)) (z, u) = .pure (g (.inl (.seeds j s th)), z, u) := by
  show fixed g ((_ <$> up (Aid.serve _ _)) >>= _) = _
  rw [Aid.serve, if_pos (st.fallen ▸ mj)]; rfl
/-- The inner steps that run again are those of the party. -/
theorem rights_rerun {recs : Shares G} {t : Task G} {x : Sown G} {d σ} (H : Hist G)
    (hd : ∀ e, H.getLast? = some e → d = coinsAt g t x [] e.1) :
    rights g (rerun D x.i (mine recs x.i) (streams g K x.i x.rid) d t H) σ = .pure (batchAt D g K recs t x H, σ) := by
  have one {α : Type} {p : Code G α} (s : MoulinMajority.Sessions.Still p) : rights g (p.via (calmly (streams g K x.i x.rid))) σ = .pure (Hop.eval (calm g K x.i x.rid) p, σ) :=
    rights_still (fun y => by cases y <;> rfl) s
  induction H with
  | nil => exact one (still_step ..)
  | cons e H ih =>
    rw [rerun, batchAt]
    split_ifs with q n
    · rfl
    · subst n; rw [hd e rfl]; exact (rights_then _ (ih nofun)).trans (one (still_step ..))
    · rw [coinsAt, if_neg fun c => n c.1]
      exact (rights_then _ (ih fun e' u => hd e' (by rwa [List.getLast?_cons_of_ne_nil n]))).trans (one (still_step ..))
theorem truth_failed (st : Stocked g F u) (mj : j ∈ F) (b : Books D) (l) (f : Formed G) :
    rights g (truth b j l f .failed) (z, u) = .pure (disclosed g K f.1.t (f.1.sown j), z, u) :=
  (rights_then _ (rights_seedsOf st mj ..)).trans (rights_then _ (rights_mapM _ fun k _ => rights_fallenKey (K := K) st mj k _))
theorem truth_view (st : Stocked g F u) (mj : j ∈ F) (b : Books D) {recs : Shares G} (f : Formed G) (ne : f.2.2 ≠ []) (short : f.2.2.length ≤ 32)
    (past : f.1.past = f.2.2.map (·.1)) :
    rights g (truth b j (mine recs j) f .view) (z, u) = .pure (bytesAt D g K recs f.1.t (f.1.sown j) f.2.2 f.1.th, z, u) := by
  obtain ⟨e, he⟩ : ∃ e, f.2.2.getLast? = some e := ⟨_, List.getLast?_eq_some_getLast ne⟩
  have salt : f.1.past.getLastD {} = e.1 := by rw [past, List.getLastD_eq_getLast?, List.getLast?_map, he]; rfl
  refine (rights_then _ (rights_seedsOf st mj ..)).trans ((rights_then _ (rights_each (v := streams g K j f.1.rid) fun k =>
    (rights_then _ (rights_fallenKey (K := K) st mj k _)).trans rfl)).trans ?_)
  have tail : rights g (do
      let y ← rerun D j (mine recs j) (streams g K j f.1.rid) (coinsAt g f.1.t (f.1.sown j) [] e.1) f.1.t (f.2.2.take 32)
      let m := bodyOf y.1.1
      pure (f.1.bytes j D m (seeds g (f.1.sown j)) (← if j ∈ (faceOf y.2 0).echo then each G.n fun k => b.echo j k f.1.th (D.wire.said (faceOf y.2 0) j (m.entry k)) else pure 0)) : Calls G _) (z, u) =
      .pure (bytesAt D g K recs f.1.t (f.1.sown j) f.2.2 f.1.th, z, u) := by
    rw [List.take_of_length_le short]
    refine (rights_then _ (rights_rerun (x := f.1.sown j) _ fun e' u => by cases he.symm.trans u; rfl)).trans ?_
    have same (a b : Proc G) (e₁ : a.t = b.t) (e₂ : a.past = b.past) (m s τ) : a.bytes j D m s τ = b.bytes j D m s τ := by
      cases a; cases b; cases e₁; cases e₂; rfl
    by_cases c : j ∈ (faceOf (batchAt D g K recs f.1.t (f.1.sown j) f.2.2).2 0).echo
    · refine (congrArg (rights g · (z, u)) (if_pos c)).trans ((rights_then _ (rights_each (v := fun k =>
        echo g K j k f.1.th (D.wire.said (faceOf (batchAt D g K recs f.1.t (f.1.sown j) f.2.2).2 0) j ((msgAt D g K recs f.1.t (f.1.sown j) f.2.2).entry k))) fun _ => rfl)).trans (congrArg (fun v => PMF.pure (v, z, u)) ?_))
      rw [bytesAt, tagsOn, if_pos (by exact c)]; exact same f.1 { t := f.1.t, source := f.1.source, nonce := f.1.nonce, past := f.2.2.map (·.1) } rfl past ..
    · refine (congrArg (rights g · (z, u)) (if_neg c)).trans (congrArg (fun v => PMF.pure (v, z, u)) ?_)
      rw [bytesAt, tagsOn, if_neg (by exact c)]; exact same f.1 { t := f.1.t, source := f.1.source, nonce := f.1.nonce, past := f.2.2.map (·.1) } rfl past ..
  rw [salt]
  split_ifs with c
  · refine (rights_then _ (rights_map _ (rights_each (v := dithers g (f.1.sown j) e.1.sid) fun _ => rfl))).trans ?_
    rw [coinsAt, if_pos ⟨rfl, c⟩] at tail; exact tail
  · rw [coinsAt, if_neg fun u => c u.2] at tail; exact tail
theorem acts_open (b : Books D) (l v S y σ) : acts g (opening l v S j y) b σ =
    .pure ((⟨⟩, { b with pads := ((l, sum g K l v S j, v, j), shifted (g (.inl (.cover l v j))) (List.replicate 48 0 ++ y)) :: b.pads }), σ) :=
  (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ (rights_map _ (rights_mapM (v := fun k => mark g K l k j v) _ fun _ _ => rfl)))).trans
    ((acts_then _ (acts_lift _ (rights_cell ..))).trans (acts_set ..)))
theorem acts_tell (b₀ : Books D) (l) {σ} (y : (Label × Dig × Party G) × Formed G → Bytes) (L : List ((Label × Dig × Party G) × Formed G))
    (h : ∀ r ∈ L, rights g (truth b₀ j l r.2 r.1.1) σ = .pure (y r, σ)) (b : Books D) :
    acts g (forIn L PUnit.unit fun r _ => (do
        opening r.1.1 r.1.2.1 (among r.2 r.1.1) j (← (truth b₀ j l r.2 r.1.1 : Calls G _)); pure (ForInStep.yield PUnit.unit) : Deed D _)) b σ =
      .pure ((⟨⟩, { b with pads := (L.map fun r => ((r.1.1, sum g K r.1.1 r.1.2.1 (among r.2 r.1.1) j, r.1.2.1, j),
        shifted (g (.inl (.cover r.1.1 r.1.2.1 j))) (List.replicate 48 0 ++ y r))).reverse ++ b.pads }), σ) := by
  induction L generalizing b with
  | nil => rfl
  | cons r L ih =>
    rw [List.forIn_cons]
    have one : acts g (do
        opening r.1.1 r.1.2.1 (among r.2 r.1.1) j (← (truth b₀ j l r.2 r.1.1 : Calls G _)); pure (ForInStep.yield PUnit.unit) : Deed D _) b σ = _ :=
      (acts_then _ (acts_lift _ (h r (.head _)))).trans ((acts_then _ (acts_open (K := K) b r.1.1 r.1.2.1 (among r.2 r.1.1) (y r) σ)).trans (acts_pure ..))
    refine (acts_then _ one).trans ((ih (fun r m => h r (.tail _ m)) _).trans ?_)
    simp
end
namespace Both
/-- A record of a standing party: its set, its seal, and what a run of the code gives. -/
theorem Inv.record [o : Bad] (h : w.Inv m) (hj : j ∉ G.corrupt) {l v f} (e : w.B.formed.lookup (l, v, j) = some f) : ∃ y, w.Held l v j (OnBytes.among f l) y ∧
    ∀ F u, Stocked w.g F u → j ∈ F → ∀ (c : Bad) z, @rights c G _ w.g (truth w.B j (mine w.S.recs j) f l) (z, u) = .pure (y, z, u) := by
  cases l with
  | view =>
    obtain ⟨t, x, r, H, a, -, -, sn, -, -, rfl, rfl, rfl, pa, sh, hd, -⟩ := h.records.view v j f hj e
    have hi := h.records.hist _ _ _ _ _ _ e a
    have ad : Admits (f.1.sown j).i (mine w.S.recs (f.1.sown j).i) f.1.t := a.2.2.1
    have b : f.1.memory.batch.isSome := by
      have := (Sent.stage ad sn).2.2.2.2.1
      rcases sh.batch with ⟨e, -⟩ | ⟨_, _, -, e, -⟩
      · rw [e] at this; cases this
      · rw [e]; rfl
    have lt : ((r, f.2.1) :: H).length ≤ 32 := by have := Sent.short ad sn; unfold lockAt at this; split at this <;> omega
    refine ⟨_, by rw [OnBytes.among, Proc.depth, if_pos b, pa, List.length_map]; exact hd, fun F u st mj c z => ?_⟩
    rw [← hi] at lt pa ⊢
    exact @truth_view G V D j w.g w.K u F z c st mj w.B _ f (by rw [hi]; nofun) lt pa
  | failed =>
    obtain ⟨t, x, v', H, -, -, -, -, -, -, rfl, rfl, -, hd, -⟩ := h.records.fail v j f hj e
    exact ⟨_, hd, fun F u st mj c z => @truth_failed G V D j w.g w.K u F z c st mj w.B _ f⟩
theorem Falls.telling (h : w.Falls m j) {u : Shelf G} (_ : u.sown = w.u.sown) (_ : u.listed = w.u.listed) (st : Stocked w.g (w.s.vault.fallen ++ [j]) u) :
    ∃ new : List ((Label × Mark × Dig × Party G) × Stream), (∀ (c : Bad) (b : Books D) z, @acts c G V Unit D w.g (telling w.B j (mine w.S.recs j)) b (z, u) =
      .pure ((⟨⟩, { b with pads := new ++ b.pads }), z, u)) ∧
    ∀ l y v i P, new.lookup (l, y, v, i) = some P ↔ i = j ∧ ∃ S, w.s.formed.lookup (l, v, j) = some S ∧ w.s.held.lookup (l, v, j) = some (y, P) ∧
      ¬ @Mid.Whole G w.s (at' w.s.vault.fallen) l v S := by
  letI := at' w.s.vault.fallen
  have I := h.inv
  have hj : j ∉ G.corrupt := fun c => h.new ((I.static.fallen j).2 c)
  have wh (l v S) : w.s.Whole l v S ↔ w.B.Whole l v S := forall₂_congr fun k _ => I.seals.gave l v k
  let L := (shutIn w.B).filter (·.1.2.2 = j)
  have inL {r} : r ∈ L ↔ r ∈ w.B.formed ∧ ¬ w.B.Whole r.1.1 r.1.2.1 (among r.2 r.1.1) ∧ r.1.2.2 = j := by
    simp only [L, shutIn, List.mem_filter, decide_eq_true_eq, and_assoc]
    rw [h.vault]
  have all (r) : ∃ y, r ∈ L → w.s.formed.lookup r.1 = some (among r.2 r.1.1) ∧ w.s.held.lookup r.1 =
      some (sum w.g w.K r.1.1 r.1.2.1 (among r.2 r.1.1) j, shifted (w.g (.inl (.cover r.1.1 r.1.2.1 j))) (List.replicate 48 0 ++ y)) ∧
      ∀ (c : Bad) z, @rights c G _ w.g (truth w.B j (mine w.S.recs j) r.2 r.1.1) (z, u) = .pure (y, z, u) := by
    by_cases mr : r ∈ L
    swap; · exact ⟨[], fun c => (mr c).elim⟩
    obtain ⟨⟨l, v, k⟩, f⟩ := r
    obtain ⟨mf, n, rfl⟩ : _ ∧ _ ∧ k = j := inL.1 mr
    have e := lookup_of_mem I.seals.once mf
    obtain ⟨y, hd, r⟩ := I.record hj e
    refine ⟨y, fun _ => ⟨hd.1, hd.2.resolve_right fun c => n fun i mi => ?_, r _ u st (by simp)⟩⟩
    by_cases q : i = k
    · rw [q, Books.Gave, show w.B.formed.lookup (l, v, k) = _ from e]; rfl
    · exact (I.seals.gave ..).1 (c.2 i (by simp only [mem_sdiff, mem_erase] at mi ⊢; exact ⟨⟨q, mi.1⟩, mi.2⟩))
  choose y hy using all
  refine ⟨_, fun c b z => (acts_then _ (@acts_tell G V D j w.g w.K c w.B _ _ y L (fun r mr => (hy r mr).2.2 c z) b)).trans rfl, ?_⟩
  have out {l y' v i P} (e : ((L.map fun r => ((r.1.1, sum w.g w.K r.1.1 r.1.2.1 (among r.2 r.1.1) j, r.1.2.1, j),
      shifted (w.g (.inl (.cover r.1.1 r.1.2.1 j))) (List.replicate 48 0 ++ y r))).reverse).lookup (l, y', v, i) = some P) :
      i = j ∧ ∃ S, w.s.formed.lookup (l, v, j) = some S ∧ w.s.held.lookup (l, v, j) = some (y', P) ∧ ¬ w.s.Whole l v S := by
    obtain ⟨⟨⟨l', v', k⟩, f⟩, mr, e⟩ := List.mem_map.1 (List.mem_reverse.1 (lookup_mem e))
    obtain ⟨-, n, rfl⟩ : _ ∧ _ ∧ k = j := inL.1 mr
    cases e
    exact ⟨rfl, _, (hy _ mr).1, (hy _ mr).2.1, mt (wh ..).1 n⟩
  refine fun l y' v i P => ⟨out, ?_⟩
  rintro ⟨rfl, S, e₁, e₂, n⟩
  obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 ((I.seals.gave l v i).1 (by rw [Mid.Gave, e₁]; rfl))
  obtain ⟨_, hd, -⟩ := I.record hj e
  cases e₁.symm.trans hd.1
  have mr : ((l, v, i), f) ∈ L := inL.2 ⟨lookup_mem e, mt (wh ..).2 n, rfl⟩
  cases e₂.symm.trans (hy _ mr).2.1
  rcases c : List.lookup _ _ with _ | P'
  · exact absurd (List.lookup_eq_none_iff.1 c _ (List.mem_reverse.2 (List.mem_map_of_mem mr))) (by simp)
  · obtain ⟨-, _, -, e₃, -⟩ := out c
    cases e₂.symm.trans e₃; rfl
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
