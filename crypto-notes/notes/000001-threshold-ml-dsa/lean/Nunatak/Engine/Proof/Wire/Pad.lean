import Nunatak.Engine.Proof.Wire.Views
/-! # Fresh pads hide the bodies

While no two transcripts of different batches have one name, each body between honest signers takes a pad that nothing has
read, so its bytes are uniform. -/
noncomputable section
namespace Nunatak.Engine.Wire
open Classical Function Common Nunatak.Protocol
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {W : World} {F : Field₂} {M : EtaMac} {L : ℕ} {C : Code F M L} {c : Corruption} {keys : Party → PairKey}
  {υ α β : Type} {g : (y : W.Q ⊕ Call F M) → υ → PMF (Two W.R (Call.Reply F M) y × υ)} {N m : ℕ}

/-- The names given so far. -/
def given' (TH : HashTab) : Set Sid := {nm | ∃ s T, TH (.name s T) = some nm}
/-- No two batches share a name of a pad, and `m` more names fit in the budget `N`. -/
structure NameOk (N m : ℕ) (TH : HashTab) : Prop where
  coll : ∀ s T s' T' nm, TH (.name s T) = some nm → TH (.name s' T') = some nm → s = s'
  size : (given' TH).encard + m ≤ N
theorem NameOk.mono {TH : HashTab} {m' : ℕ} (h : NameOk N m TH) (l : m' ≤ m) : NameOk N m' TH :=
  ⟨h.coll, le_trans (by gcongr) h.size⟩
theorem name_bad {TH : HashTab} (ok : NameOk N (m + 1) TH) (s : Sid) (T : Bytes) :
    mean (ro Hash.ν (.name s T) TH) (fun r => ind (¬ NameOk N m r.2)) ≤ N / 2 ^ 512 := by
  rcases h : TH (.name s T) with _ | v
  · rw [ro_none _ h, mean_map, ← card_sid]
    refine le_trans (mean_ind_mono _ fun nm _ b => ?_) (mean_unif_set (given' TH) N (le_self_add.trans ok.size))
    by_contra hn
    have old : ∀ s' T' x, update TH (.name s T) (some nm) (.name s' T') = some x →
        TH (.name s' T') = some x ∨ (s' = s ∧ x = nm) := fun s' T' x e => by
      by_cases q : Hash.name s' T' = .name s T
      · cases q; rw [update_self] at e; cases e; exact .inr ⟨rfl, rfl⟩
      · rw [update_of_ne q] at e; exact .inl e
    refine b ⟨fun s1 T1 s2 T2 x e1 e2 => ?_, ?_⟩
    · rcases old _ _ _ e1 with a1 | ⟨a1, b1⟩ <;> rcases old _ _ _ e2 with a2 | ⟨a2, b2⟩
      · exact ok.coll _ _ _ _ _ a1 a2
      · exact absurd ⟨_, _, b2 ▸ a1⟩ hn
      · exact absurd ⟨_, _, b1 ▸ a2⟩ hn
      · rw [a1, a2]
    · have : given' (update TH (.name s T) (some nm)) ⊆ insert nm (given' TH) := fun x ⟨s', T', e⟩ =>
        (old _ _ _ e).elim (fun e => .inr ⟨_, _, e⟩) fun e => .inl e.2
      refine le_trans ?_ ok.size
      calc _ ≤ (given' TH).encard + 1 + m := by gcongr; exact (Set.encard_le_encard this).trans (Set.encard_insert_le _ _)
        _ = _ := by push_cast; ring
  · rw [ro_some _ h, mean_pure, ind_neg (not_not.2 (ok.mono (by omega)))]; simp
theorem NameOk.mac {TH : HashTab} (ok : NameOk N m TH) {k i x} {r} (hr : r ∈ (ro Hash.ν (.mac k i x) TH).support) :
    NameOk N m r.2 := by
  have e : ∀ s T, r.2 (.name s T) = TH (.name s T) := fun s T => (ro_facts hr).2.2 _ (by simp)
  exact ⟨by simpa only [e] using ok.coll, by simpa only [given', e] using ok.size⟩
section Steps
variable {Rel : α × PadTab L × HashTab × υ → β × PadTab L × HashTab × υ → Prop} {ε : ℝ≥0∞} {TP TP' : PadTab L} {TH : HashTab} {e : υ}
theorem cp_name (ok : NameOk N (m + 1) TH) {s T} {f : Sid → P₂ W F M L α} {f' : Sid → P₂ W F M L β}
    (h : ∀ nm TH', Holds TH TH' → TH' (.name s T) = some nm → NameOk N m TH' →
      Coupled Rel 1 ε (lawWith (base L g) (f nm) (TP, TH', e)) (lawWith (base L g) (f' nm) (TP', TH', e))) :
    Coupled Rel 1 (N / 2 ^ 512 + ε) (lawWith (base L g) (hash₂ (.name s T) >>= f) (TP, TH, e))
      (lawWith (base L g) (hash₂ (.name s T) >>= f') (TP', TH, e)) := by
  rw [law_hash, law_hash]
  have first : Coupled (fun r r' => r = r' ∧ r ∈ (ro Hash.ν (.name s T) TH).support ∧ NameOk N m r.2) 1 (N / 2 ^ 512)
      (ro Hash.ν (.name s T) TH) (ro Hash.ν (.name s T) TH) := fun φ φ' h1 h2 => by
    rw [one_mul]
    exact (mean_le_add_bad _ (B := fun r => ¬ NameOk N m r.2) h1 fun r hr b => h2 r r ⟨rfl, hr, not_not.1 b⟩).trans
      (by gcongr; exact name_bad ok s T)
  simpa using first.bind fun r r' ⟨q, hr, o⟩ => q ▸ h r.1 r.2 (ro_facts hr).1 (ro_facts hr).2.1 o
theorem cp_mac (ok : NameOk N m TH) {k i x} {f : Tag → P₂ W F M L α} {f' : Tag → P₂ W F M L β}
    (h : ∀ t TH', Holds TH TH' → NameOk N m TH' →
      Coupled Rel 1 ε (lawWith (base L g) (f t) (TP, TH', e)) (lawWith (base L g) (f' t) (TP', TH', e))) :
    Coupled Rel 1 ε (lawWith (base L g) (hash₂ (.mac k i x) >>= f) (TP, TH, e))
      (lawWith (base L g) (hash₂ (.mac k i x) >>= f') (TP', TH, e)) := by
  rw [law_hash, law_hash]
  exact coupled_same _ fun r hr => h r.1 r.2 (ro_facts hr).1 (ok.mac hr)
theorem cp_lift {γ : Type} {P : γ → Prop} {p : Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) γ} (hp : Leaves P p)
    {f : γ → P₂ W F M L α} {f' : γ → P₂ W F M L β} {TH' : HashTab} (h : ∀ a e', P a →
      Coupled Rel 1 ε (lawWith (base L g) (f a) (TP, TH, e')) (lawWith (base L g) (f' a) (TP', TH', e'))) :
    Coupled Rel 1 ε (lawWith (base L g) (p.via lift₂ >>= f) (TP, TH, e)) (lawWith (base L g) (p.via lift₂ >>= f') (TP', TH', e)) := by
  rw [law_lift, law_lift]
  exact coupled_same _ fun r hr => h r.1 r.2 (lawWith_leaves hp _ r hr)
end Steps

/-- Each pad read so far is that of a body sent. -/
def PadsOk (z : RState F M) (TP : PadTab L) (TH : HashTab) : Prop :=
  ∀ p nm i j, TP (p, nm, i, j) ≠ none → ∃ r v T n, vw z r = some v ∧ v.me = i ∧ n < v.mine.length ∧ n ≤ 1024 ∧ j = toIndex n ∧
    TH (.name v.sid T) = some nm
theorem PadsOk.mono {z z' : RState F M} {TP : PadTab L} {TH TH' : HashTab} {i out} (h : PadsOk z TP TH) (m : Moved z z' i out)
    (t : Holds TH TH') : PadsOk z' TP TH' := fun p nm i j e => by
  obtain ⟨r, v, T, n, h1, h2, h3, h4, h5, h6⟩ := h p nm i j e
  obtain ⟨v', h1', lt⟩ := m.fwd r v h1
  exact ⟨r, v', T, n, h1', lt.me.trans h2, h3.trans_le lt.mine.length_le, h4, h5, lt.sid ▸ t _ _ h6⟩
variable [EarlyRule] {Fw : PairKey → Sid → Record F M L} {a : Rho × Mat} {s : Pair} {piece : Party → ModPair}
/-- The relation of the two games: one state, but for the table of pads. -/
def PadInv (C : Code F M L) (c : Corruption) (Fw : PairKey → Sid → Record F M L) (keys : Party → PairKey) (N m : ℕ)
    (x x' : (Shown × U F M) × PadTab L × HashTab × υ) : Prop :=
  x.1 = x'.1 ∧ x.2.2 = x'.2.2 ∧ Good C c (seeds Fw) keys x.1.2.1 x.1.2.2 ∧ PadsOk x.1.2.1 x.2.1 x.2.2.1 ∧ NameOk N m x.2.2.1
/-- The same on results. -/
def PadRel (C : Code F M L) (c : Corruption) (Fw : PairKey → Sid → Record F M L) (keys : Party → PairKey) (N m : ℕ)
    (r r' : (α × Shown × U F M) × PadTab L × HashTab × υ) : Prop :=
  Slipped C c Fw keys (r'.1.2, r'.2) ∨ (r.1.1 = r'.1.1 ∧ PadInv C c Fw keys N m (r.1.2, r.2) (r'.1.2, r'.2))
omit [EarlyRule] in
theorem reply_state (send) (i S r) : Leaves (fun y => y.2.2 = r.2) (reply (W := W) C c Fw keys send i S r) := by
  unfold reply; split
  · exact leaves_ite (fun _ => leaves_map (leaves_mono (leaves_true _) fun _ _ => rfl))
      fun _ => leaves_map (leaves_mono (leaves_true _) fun _ _ => rfl)
  · rfl
omit [EarlyRule] in
theorem pad_reply {z z' : RState F M} {st st' : RandState F M} {i y} (S : Shown) (stp : Stepped C c (seeds Fw) keys z st z' st' i (Sends y))
    (cap : Sends y → ∀ v, vw z i = some v → ¬ Foe c v → v.theirs.length < 1024) {TP TP' : PadTab L} {TH : HashTab} {e : υ}
    (po : PadsOk z TP TH) (ok : NameOk N (m + 1) TH) :
    Coupled (PadRel C c Fw keys N m) 1 (N / 2 ^ 512)
      (lawWith (base L g) (reply C c Fw keys (sendReal C) i S (y, (z', st'))) (TP, TH, e))
      (lawWith (base L g) (reply C c Fw keys (sendGhost C) i S (y, (z', st'))) (TP', TH, e)) := by
  by_cases l : z'.slips = []
  swap
  · refine (Coupled.of_forall _ fun r hr _ => .inl ?_).mono (fun _ _ h => h) le_rfl (by simp)
    have := lawWith_leaves (reply_state (sendGhost C) i S (y, (z', st'))) _ r hr
    unfold Slipped; rw [this]; exact ⟨stp.good, l⟩
  unfold reply
  split
  swap
  · exact (Coupled.pure (.inr ⟨rfl, rfl, rfl, stp.good, po.mono stp.moved (.refl _), ok.mono (by omega)⟩)).mono
      (fun _ _ h => h) le_rfl (by simp)
  rename_i b₀ d w b e1 e2
  dsimp only at e1 e2 ⊢
  by_cases foe : Foe c w
  · simp only [if_pos foe, wrap, foePad, map_bind, pure_bind, map_pure]
    rw [← add_zero ((N : ℝ≥0∞) / 2 ^ 512)]
    exact cp_name ok fun nm TH1 h1 _ o1 => cp_mac o1 fun t TH2 h2 o2 =>
      .pure (.inr ⟨rfl, rfl, rfl, stp.good, po.mono stp.moved (h1.trans h2), o2⟩)
  obtain ⟨v', hv', hn, ln, hb, tk, sid, me, plan, -, lt, cp⟩ := stp.moved.last (C := C) ⟨b₀, d, e1⟩ e2
  have n1024 : w.mine.length ≤ 1024 := by
    rcases q : vw z i with _ | v
    · simp [q] at cp; omega
    · obtain ⟨v'', h'', lt'⟩ := stp.moved.fwd i v q
      rw [hv'] at h''; cases h''
      have := cap ⟨b₀, d, e1⟩ v q fun f => foe (by unfold Foe; rw [me, plan]; exact lt'.foe.2 f)
      simp [q] at cp; omega
  have law := stp.good.law hv' _ hn
  rw [hb, ← tk, ← me, ← plan] at law
  simp only [if_neg foe, sendReal, sendGhost, sendIdeal, wrap, map_bind, map_pure]
  rw [← add_zero ((N : ℝ≥0∞) / 2 ^ 512)]
  refine cp_name ok fun nm TH1 h1 hnm o1 => cp_mac o1 fun t TH2 h2 o2 => ?_
  have new : TP (w.plan.roles 0, nm, w.me, toIndex w.mine.length) = none := by
    by_contra ne
    obtain ⟨r₀, v₀, T, n₀, q1, q2, q3, q4, q5, q6⟩ := po _ _ _ _ ne
    obtain ⟨v₁, q1', lt₁⟩ := stp.moved.fwd r₀ v₀ q1
    have sd : v₀.sid = w.sid := o1.coll _ _ _ _ _ (h1 _ _ q6) hnm
    have := (stp.good.vw_one l q1' hv' (by rw [lt₁.sid, sd, sid])).2 (by rw [lt₁.me, q2, me])
    subst this
    have := lt v₀ q1
    have := toIndex_inj n1024 q4 q5
    omega
  rw [law_pad, ro_none _ new, PMF.bind_map, fresh, Functor.map_map, lawWith_map, lawWith_sample, PMF.map_comp]
  have len : (C.enc w.plan w.me (placeAfter w.mine) b ++ List.ofFn t).length =
      (C.enc w.plan w.me (placeAfter w.mine) b.shape).length + 32 := by simp [law.2.1]
  have cpl := (Coupled.of_eq (map_addPad (L := L) len (by rw [← law.2.1]; exact law.2.2))).of_map
  intro φ φ' b1 b2
  rw [mean_bind, mean_map]
  refine cpl _ _ (fun P => mean_le_one _ b1) fun P x q => ?_
  simp only [Function.comp_def, lawWith_pure, mean_pure]
  refine b2 _ _ (.inr ⟨by rw [q], by rw [q], rfl, stp.good, fun p' nm' i' j' ne => ?_, o2⟩)
  by_cases q' : (p', nm', i', j') = (w.plan.roles 0, nm, w.me, toIndex w.mine.length)
  · cases q'
    exact ⟨i, v', _, _, hv', me.symm, hn, n1024, rfl, sid ▸ h2 _ _ hnm⟩
  · exact po.mono stp.moved (h1.trans h2) p' nm' i' j' (by simpa only [Function.update, dif_neg q'] using ne)
/-- What each call of the forger spends of the budget of names. -/
def nameCost : (W.Q ⊕ Call F M) ⊕ Ask F M → ℕ
  | .inr (.hash (.name ..)) => 1 | .inr (.part ..) | .inr (.bytes ..) => 2 | _ => 0
theorem pad_step (x) (t t' : (Shown × U F M) × PadTab L × HashTab × υ) (n : ℕ) (hn : nameCost x ≤ n)
    (inv : PadInv C c Fw keys N n t t') :
    Coupled (fun r r' => Slipped C c Fw keys r'.2 ∨ (r.1 = r'.1 ∧ PadInv C c Fw keys N (n - nameCost x) r.2 r'.2)) 1
      (nameCost x * (N / 2 ^ 512))
      (under (base L g) (mid C c Fw a s piece keys recvNone (sendReal C)) x t)
      (under (base L g) (mid C c Fw a s piece keys recvNone (sendGhost C)) x t') := by
  obtain ⟨⟨S, z, st⟩, TP, TH, e⟩ := t
  obtain ⟨t', TP', x'⟩ := t'
  obtain ⟨rfl, rfl, gd, po, ok⟩ := inv
  dsimp only at gd po ok
  refine Coupled.map ?_
  show Coupled (PadRel C c Fw keys N (n - nameCost x)) 1 _ _ _
  have two : ((2 : ℕ) : ℝ≥0∞) * (N / 2 ^ 512) = N / 2 ^ 512 + N / 2 ^ 512 := by push_cast; ring
  have sp : ∀ i m TH', Holds TH TH' → NameOk N m TH' → Coupled (PadRel C c Fw keys N m) 1 (N / 2 ^ 512)
      (lawWith (base L g) (spoilt c Fw a s piece keys i S (z, st)) (TP, TH', e))
      (lawWith (base L g) (spoilt c Fw a s piece keys i S (z, st)) (TP', TH', e)) := fun i m TH' h o => by
    simp only [spoilt, map_eq_pure_bind]
    exact (cp_lift (spoil_step gd i) fun r e' q => .pure (.inr ⟨rfl, rfl, rfl, q.good, po.mono q.moved h, o⟩)).mono
      (fun _ _ h => h) le_rfl (by simp)
  rcases x with y | (⟨sd, T⟩ | ⟨k, i, x⟩) | ⟨y, hy⟩ | ⟨i, x, mac⟩ | ⟨i, x⟩
  · simp only [mid, map_eq_pure_bind, nameCost, Nat.cast_zero, zero_mul]
    exact cp_lift (oracle_step gd y 0) fun r e' q => .pure (.inr ⟨rfl, rfl, rfl, q.good, po.mono q.moved (.refl _), ok⟩)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [mid, map_eq_pure_bind, nameCost, Nat.cast_one, one_mul]
    rw [← add_zero ((N : ℝ≥0∞) / 2 ^ 512)]
    exact cp_name ok fun nm TH1 h1 _ o1 => .pure (.inr ⟨rfl, rfl, rfl, gd, po.mono (.of_eq (fun _ => rfl) 0) h1, o1⟩)
  · simp only [mid, map_eq_pure_bind, nameCost, Nat.cast_zero, zero_mul]
    exact cp_mac ok fun t TH1 h1 o1 => .pure (.inr ⟨rfl, rfl, rfl, gd.ext (ext_noteKey ..),
      po.mono (.of_eq (vw_runs (ext_noteKey z st k).runs) 0) h1, o1⟩)
  · simp only [mid, map_eq_pure_bind, nameCost, Nat.cast_zero, zero_mul]
    exact cp_lift (apart_step gd y hy 0) fun r e' q => .pure (.inr ⟨rfl, rfl, rfl, q.good, po.mono q.moved (.refl _), ok⟩)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine (cp_lift (part_step' gd i x mac) fun r e' q => pad_reply S q.1 (fun o v h => by rw [q.2 o] at h; cases h) po (ok.mono (m' := n + 1) (Nat.le_succ _))).mono
      (fun _ _ h => h) le_rfl ?_
    rw [nameCost, two]; exact le_self_add
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have ok1 := ok.mono (m' := n + 1) (Nat.le_succ _)
  have ok0 := ok1.mono (m' := n) (Nat.le_succ _)
  have stay : Coupled (PadRel C c Fw keys N n) 1 (N / 2 ^ 512 + N / 2 ^ 512)
      (lawWith (base L g) (pure ((none : Option (Option Bytes × Bool)), (S, z, st))) (TP, TH, e))
      (lawWith (base L g) (pure (none, (S, z, st))) (TP', TH, e)) :=
    (Coupled.pure (.inr ⟨rfl, rfl, rfl, gd, po, ok0⟩)).mono (fun _ _ h => h) le_rfl (by simp)
  simp only [mid, nameCost, two, Nat.add_sub_cancel]
  split
  swap; · exact stay
  rename_i v hv
  split
  swap; · exact stay
  unfold onBytes
  by_cases foe : Foe c v
  · simp only [if_pos foe, unwrap]
    split
    swap; · exact (sp i n TH (.refl _) ok0).mono (fun _ _ h => h) le_rfl le_self_add
    simp only [foePad, bind_assoc, pure_bind]
    refine cp_name ok fun nm TH1 h1 _ o1 => cp_mac o1 fun t TH2 h2 o2 => ?_
    split
    · exact cp_lift (body_step gd i _) fun r e' q => pad_reply S q
        (fun _ v' h' nf => absurd (by rw [hv] at h'; cases h'; exact foe) nf) (po.mono (.of_eq (fun _ => rfl) 0) (h1.trans h2)) o2
    · exact sp i n TH2 (h1.trans h2) (o2.mono (by omega))
  · simp only [if_neg foe, recvNone, pure_bind]
    split
    · rename_i h
      exact (cp_lift (relay_step gd i) fun r e' q => pad_reply S q
        (fun _ v' h' _ => by rw [hv] at h'; cases h'; exact h.1) po ok1).mono (fun _ _ h => h) le_rfl le_self_add
    · exact (sp i n TH (.refl _) ok0).mono (fun _ _ h => h) le_rfl le_self_add
end Nunatak.Engine.Wire
