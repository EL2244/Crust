import MoulinUnaided.Proof.Released.Calm
import MoulinUnaided.Proof.Released.Renote
import MoulinUnaided.Statement.Counts
/-! # A response of the core means that each honest signer noted its release at round 4 -/
noncomputable section
namespace MoulinUnaided.Released
open Common Common.Threshold Common.Channels Moulin Classical Function Middle Middle.OnCore Finset
open IdealSigner (Oracle)
open _root_.MoulinUnaided.Core (Secrets Public)
variable {g : Table} {Q : Caps} {bad : ℕ → Prop} {J J' : Joint} {K K' : Book} {w w' : Log (scheme Q)} {st st' : ℕ → Machine}

/-- Party j released for the request r and the mark y. -/
def Did (w : Log (scheme Q)) (j : ℕ) (r : Request τ) (y : Bytes) : Prop := ∃ n, w.Started j n (.sign r) ∧ w.Noted j n (.release y)
/-- The pick of attempt k of the batch sid on the returned W. -/
def Picks (g : Table) (bad : ℕ → Prop) (J : Joint) (sid : ℕ) (t : Task) (k : Slot) (msg : Bytes) (W : Fin 768 → Fp) (p : Pick) : Prop :=
  pickAt g t.key msg (unpack W + J.pub g bad sid t k) = some p
def Four (g : Table) (bad : ℕ → Prop) (J : Joint) (w : Log (scheme Q)) (a : rounds.At) (j : ℕ) : Prop :=
  ∀ k msg σ L, a.1.attempt = some (k, msg) → a.1.view = .sum σ :: L → ∃ old h S z p W, J.Drawn a.1.sid (.batch old h S z) ∧ .W W ∈ L ∧
    Picks g bad J a.1.sid (.batch old h S z) k msg W p ∧ Did w j ⟨h, S, msg, .attempt a.1.sid k⟩ p.ct
def Runs (g : Table) (bad : ℕ → Prop) (J : Joint) (w : Log (scheme Q)) (i : ℕ) (m : Machine) : Prop :=
  ∀ n sid a msg c L, m.runs n = some (.online sid a msg c L) → ∃ old h S z, J.Drawn sid (.batch old h S z) ∧ i ∈ S ∧
    w.Started i n (.sign ⟨h, S, msg, .attempt sid a⟩) ∧ ∀ p W, c = some p → .W W ∈ L → Picks g bad J sid (.batch old h S z) a msg W p
structure Late (g : Table) (bad : ℕ → Prop) (J : Joint) (st : ℕ → Machine) (K : Book) (w : Log (scheme Q)) : Prop where
  opened : ∀ sid k msg, K.opened (sid, k) = some msg → ∃ t L, J.Named sid t ∧ J.Sent (t.lead bad) sid k msg L
  answered : ∀ msg ∈ K.answered, ∃ sid old h S z k y, J.Drawn sid (.batch old h S z) ∧
    ∀ j ∈ S, ¬ bad j → Did w j ⟨h, S, msg, .attempt sid k⟩ y
  four : ∀ a j, (J.B.sent a j).isSome → Four g bad J w a j
  runs : ∀ i, ¬ bad i → Runs g bad J w i (st i)
  signer : ∀ i n y, w.Noted i n (.release y) → ∃ r, w.Started i n (.sign r) ∧ i ∈ r.signers
/-- The log grows. -/
def Longer (w w' : Log (scheme Q)) : Prop := (∀ i n c, w.Started i n c → w'.Started i n c) ∧ ∀ i n y, w.Noted i n y → w'.Noted i n y
theorem Stays.keeps (e : Stays J.b J'.b) {sid t} (d : J.Drawn sid t) : J'.Drawn sid t := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 d.2
  exact ⟨d.1.imp fun _ => e.1 _ _, by rw [e.2 _ _ hf]; rfl⟩
theorem Stays.picks (e : Stays J.b J'.b) {sid t k msg W p} (d : J.Drawn sid t) (h : Picks g bad J sid t k msg W p) :
    Picks g bad J' sid t k msg W p := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 d.2
  simpa only [Picks, Joint.pub, Middle.lead, hf, e.2 _ _ hf] using h
theorem Did.mono {j r y} (h : Did w j r y) (l : Longer w w') : Did w' j r y := h.imp fun _ q => ⟨l.1 _ _ _ q.1, l.2 _ _ _ q.2⟩
theorem Four.mono {a j} (h : Four g bad J w a j) (e : Stays J.b J'.b) (l : Longer w w') : Four g bad J' w' a j := fun k msg σ L p q =>
  let ⟨o, x, S, z, y, W, d, m, c, u⟩ := h k msg σ L p q; ⟨o, x, S, z, y, W, e.keeps d, m, e.picks d c, u.mono l⟩
theorem Runs.mono {i m} (h : Runs g bad J w i m) (e : Stays J.b J'.b) (l : Longer w w') : Runs g bad J' w' i m := fun n sid a msg c L q =>
  let ⟨o, x, S, z, d, mem, s, p⟩ := h n sid a msg c L q; ⟨o, x, S, z, e.keeps d, mem, l.1 _ _ _ s, fun y W u v => e.picks d (p y W u v)⟩
theorem Late.grows {N} (L : Late g bad J st K w) (e : Stays J.b J'.b) (G : Grew N J.B J'.B) (l : Longer w w')
    (four : ∀ a j, N a j → Four g bad J' w' a j) (runs : ∀ i, ¬ bad i → Runs g bad J' w' i (st' i))
    (signer : ∀ i n y, w'.Noted i n (.release y) → w.Noted i n (.release y) ∨ ∃ r, w'.Started i n (.sign r) ∧ i ∈ r.signers) :
    Late g bad J' st' K w' := by
  refine ⟨fun sid k msg q => ?_, fun msg q => ?_, fun a j q => (G.1 a j q).elim (fun q => (L.four a j q).mono e l) (four a j), runs,
    fun i n y q => (signer i n y q).elim (fun q => (L.signer i n y q).imp fun _ => .imp_left (l.1 _ _ _)) id⟩
  · obtain ⟨t, V, n, t', S, s⟩ := L.opened sid k msg q
    exact ⟨t, V, n.imp fun _ => e.1 _ _, t', S, G.2 _ _ s⟩
  · obtain ⟨sid, o, h, S, z, k, y, d, a⟩ := L.answered msg q
    exact ⟨sid, o, h, S, z, k, y, e.keeps d, fun j hj n => (a j hj n).mono l⟩
/-- The look at a complete sum. -/
theorem Late.gains {s} (F : J.Inv g bad Q s) (L : Late g bad J st K w) {a : rounds.At} (kn : Memo.Known J.b a)
    (full : (J.B.look bad (.sum a)).1.isSome) {k msg} (q : a.1.attempt = some (k, msg)) (G : Gains a.1.sid k msg a.1.view K K') :
    Late g bad J st K' w := by
  obtain ⟨⟨sid, t, att, V⟩, S⟩ := a
  obtain rfl : S = t.S := congrArg Prod.snd kn.1
  obtain rfl : att = _ := q
  have all := total_some (bad := bad) full
  have lead := all _ (Task.Fit.honest (F.started.fit _ _ kn.2))
  have sent : J.Sent (t.lead bad) sid k msg V := ⟨_, _, lead⟩
  refine ⟨fun sid' k' m e => (G.1 _ _ e).elim (L.opened _ _ _) ?_, fun m hm => (G.2 m hm).elim (L.answered m) ?_, L.four, L.runs, L.signer⟩
  · rintro ⟨e, rfl⟩; cases e; exact ⟨t, V, kn.2, sent⟩
  rintro ⟨⟨σ, V', suf⟩, hm⟩
  obtain rfl : m = msg := hm.elim (fun e => by
    obtain ⟨t', V'', n, u⟩ := L.opened _ _ _ e
    obtain rfl := n.unique kn.2
    exact (F.board.path _ _ _ _ _ _ _ u sent).1) id
  obtain ⟨-, -, d, old, h, S, z, D, dw, (rfl : t = _), -, -, path⟩ := F.board.sent _ _ lead
  have p4 := path.suffix suf (List.cons_ne_nil _ _)
  cases p4 with
  | @four W v _ _ =>
    obtain rfl : V = _ := (suf.eq_of_length_le (by cases path <;> simp)).symm
    obtain ⟨_, _, _, _, p, W', d', mem, pk, -⟩ := L.four _ _ lead _ _ _ _ rfl rfl
    cases d.1.unique d'.1
    refine ⟨sid, old, h, S, z, k, p.ct, d, fun j hj hon => ?_⟩
    obtain ⟨_, _, _, _, p', W'', d'', mem', pk', u⟩ := L.four _ _ (all j (mem_filter.2 ⟨hj, hon⟩)) _ _ _ _ rfl rfl
    cases d.1.unique d''.1
    obtain rfl : W' = W := by simpa using mem
    obtain rfl : W'' = W' := by simpa using mem'
    cases pk.symm.trans pk'
    exact u
theorem release_mem {n x m l y} (h : .release y ∈ notes n x m l) : releases n x m = some y := by
  rcases List.mem_append.1 h with h | h
  · simpa using (List.mem_filter.1 h).2
  · obtain ⟨z, hz, e⟩ := List.mem_map.1 h
    cases e; exact Option.mem_toList.1 hz
theorem key_mem {n x m l k} : .key k ∈ notes n x m l ↔ .key k ∈ l := by simp [notes]
theorem releases_some {n x m y} (h : releases n x m = some y) : ∃ sid a msg c L, m.runs n = some (.online sid a msg c L) := by
  unfold releases at h
  split at h
  · split at h
    exacts [⟨_, _, _, _, _, ‹_›⟩, nomatch h]
  · cases h
attribute [local irreducible] pickAt pubDigits unpack in
/-- A step of the honest party i. -/
theorem Late.step {s i n x o l cmd} {m' : Machine} (S : Sound g bad J s i (st i) cmd) (L : Late g bad J st K w) (hon : ¬ bad i)
    (e : Stays J.b J'.b) (G : Grew (fun a j => j = i ∧ Fourth n (st i) x a) J.B J'.B) (next : Next g n (st i) x m')
    (h₁ : st' i = m') (h₂ : ∀ j, j ≠ i → st' j = st j) : Late g bad J' st' K (w.add (.step i n x o (notes n x (st i) l))) := by
  have lg : Longer w (w.add (.step i n x o (notes n x (st i) l))) :=
    ⟨fun _ _ _ q => started_add.2 (.inl q), fun _ _ _ q => noted_add.2 (.inl q)⟩
  have R := L.runs i hon
  refine L.grows e G lg ?_ (fun j hj => ?_) fun j k y q => (noted_add.1 q).imp_right ?_
  · rintro a _ ⟨rfl, f⟩ k msg σ V q q'
    obtain ⟨p, v, W, b, run, rfl, ld, mem⟩ := f k msg σ V q q'
    obtain ⟨old, h, S', z, d, -, sd, pk⟩ := R _ _ _ _ _ _ run
    refine ⟨old, h, S', z, p, W, e.keeps d, mem, e.picks d (pk p W rfl (by simp)), n, lg.1 _ _ _ sd, noted_add.2 (.inr ⟨rfl, rfl, ?_⟩)⟩
    simp [notes, releases, run, ld]
  · by_cases c : j = i
    swap; · rw [h₂ j c]; exact (L.runs j hj).mono e lg
    subst c; rw [h₁]
    intro n' sid a msg c V q
    rcases next _ _ _ _ _ _ q with q | ⟨rfl, ⟨rfl, h, S', rfl, b, ld, rfl, rfl⟩ | ⟨c₀, V₀, y, run, rfl, how⟩⟩
    · exact R.mono e lg _ _ _ _ _ _ q
    · obtain ⟨S', k, t, mem, ps, -⟩ := S.loaded _ _ ld
      exact ⟨b.old, b.hold, S', k, e.keeps (t ▸ ps.1.1), mem, started_add.2 (.inr ⟨rfl, rfl, by rw [t]; rfl⟩), nofun⟩
    · obtain ⟨old, h, S', z, d, mem, sd, pk⟩ := R _ _ _ _ _ _ run
      refine ⟨old, h, S', z, e.keeps d, mem, lg.1 _ _ _ sd, fun p W u v => e.picks d ?_⟩
      rcases how with ⟨rfl, no⟩ | ⟨W', b, rfl, rfl, ld, pc⟩
      · exact pk p W u ((List.mem_cons.1 v).resolve_left fun c => no _ c.symm)
      · obtain ⟨_, _, t, -, ps, pub⟩ := S.loaded _ _ ld
        obtain rfl : W = W' := by simpa using v
        have t' : b.task = _ := ps.1.1.1.unique d.1
        obtain rfl : b.hold = h := by rw [t] at t'; cases t'; rfl
        rw [Joint.Pubs, t'] at pub
        rw [pub, t'] at pc
        exact pc.symm.trans u
  · rintro ⟨rfl, rfl, q⟩
    obtain ⟨sid, a, msg, c, V, run⟩ := releases_some (release_mem q)
    obtain ⟨old, h, S', z, -, mem, sd, -⟩ := R _ _ _ _ _ _ run
    exact ⟨_, lg.1 _ _ _ sd, mem⟩

/-- The late log beside the log of the reduction. -/
structure Beside (v : Log (MoulinUnaided.shadow Q)) (w : Log (scheme Q)) : Prop where
  twin : Twin v w
  keys : ∀ i n k, v.Noted i n (.key k) ↔ w.Noted i n (.key k)
theorem late_move {z : Both Q} (F : Fine g bad z) (L : Late g bad z.joint z.1.state K w) (T : Beside z.1.log w) (x : Move (scheme Q)) :
    ∀ r ∈ (srvK g Q (MoulinUnaided.coreHost Q (un x) z.1) (z.2, K)).support,
      Late g bad (Both.joint (r.1.2, r.2.1)) r.1.2.state r.2.2 (grow z.1.state w x r.1.1) ∧ Beside r.1.2.log (grow z.1.state w x r.1.1) := by
  have e : z.1.log.Corrupt = bad := down_corrupt.symm.trans F.log.corrupt
  have same (J') (s : Stays z.joint.b J'.b) {N} (G : Grew N z.joint.B J'.B) (no : ∀ a j, ¬ N a j) : Late g bad J' z.1.state K w :=
    L.grows s G ⟨fun _ _ _ => id, fun _ _ _ => id⟩ (fun a j q => (no a j q).elim)
      (fun i hi => (L.runs i hi).mono s ⟨fun _ _ _ => id, fun _ _ _ => id⟩) fun _ _ _ => .inl
  intro r hr
  cases x with
  | oracle y => cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨L, T⟩
  | corrupt i =>
    simp only [MoulinUnaided.coreHost, MoulinUnaided.toShadow] at hr; erw [serve_call] at hr
    simp only [Model.answer, capped, Model.static, false_and, if_false] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨L, T⟩
  | ideal c y =>
    simp only [MoulinUnaided.coreHost, MoulinUnaided.toShadow] at hr; erw [serve_call] at hr
    change r ∈ (srvK g Q (if ∀ i ∈ c, z.1.log.Corrupt i then _ <$> (MoulinUnaided.shadow Q).ideal z.1.log.Corrupt c (.inl y) z.1.shared else _) _).support at hr
    rw [e] at hr
    by_cases h : ∀ i ∈ c, bad i
    swap; · rw [if_neg h] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨L, T⟩
    rw [if_pos h, srvK_map] at hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine ⟨?_, T⟩
    obtain ⟨⟨G, s⟩, -⟩ := srvK_keeps (c := fun _ => false) (I := fun _ => True)
      (fun _ _ _ _ => id) (Prog.Calls.none _ 0) (leaves_and (ideal_grew c y _) (ideal_stays c y _)) (z.2, K) trivial v hv
    have base := same (Both.joint (⟨z.1.log, z.1.state, v.1.2⟩, v.2.1)) s G fun a j q => q.2.1 (h j q.1)
    by_cases q : ∀ a, y ≠ .inr (.inr (.sum a))
    · rw [(srvK_calm (ideal_calm c y q _) (Core.leaves_true _) _ v hv).2]; exact base
    push Not at q
    obtain ⟨a, rfl⟩ := q
    erw [srvK_map] at hv
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
    rcases sum_book _ _ _ a _ u hu with q | ⟨kn, full, k, msg, q, G'⟩
    · rw [show u.2.2 = K from q]; exact base
    · have := L.gains F.inv kn full q G'
      exact this.grows s G ⟨fun _ _ _ => id, fun _ _ _ => id⟩ (fun a j q => (q.2.1 (h j q.1)).elim)
        (fun i hi => (L.runs i hi).mono s ⟨fun _ _ _ => id, fun _ _ _ => id⟩) fun _ _ _ => .inl
  | step i n x =>
    simp only [MoulinUnaided.coreHost, MoulinUnaided.toShadow] at hr; erw [serve_call] at hr
    by_cases h : ¬ z.1.log.Corrupt i ∧ (capped (MoulinUnaided.shadow Q) Q).allows z.1.log i n x ∧ (x.isLeft → ∀ t, ¬ z.1.log.Started i n t)
    swap; · rw [show (capped (MoulinUnaided.shadow Q) Q).answer (.step i n x) z.1 = _ from if_neg h] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨L, T⟩
    rw [show (capped (MoulinUnaided.shadow Q) Q).answer (.step i n x) z.1 = _ from if_pos h] at hr
    obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    change r ∈ (srvK g Q (((MoulinUnaided.shadow Q).step i n x () (z.1.state i)).serve ((MoulinUnaided.shadow Q).link z.1.log.Corrupt i) z.1.shared >>= _)
      (z.2, K)).support at hr
    rw [e] at hr h
    rw [srvK_bind, step_shadow, serve_seq, srvK_bind] at hr
    obtain ⟨v, hv, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨u, hu, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
    cases (PMF.mem_support_pure_iff ..).1 hr
    obtain ⟨next, k, G, s⟩ := along_run (step_next x) _ _ u hu
    obtain ⟨o, rfl⟩ : ∃ o, v = ((((o, u.1.1.1.2), u.1.1.2), u.1.2), u.2) := by
      obtain ⟨⟨⟨⟨_ | ⟨sid, sd, l⟩, l'⟩, m'⟩, sh⟩, σ⟩ := u <;> exact ⟨_, (PMF.mem_support_pure_iff ..).1 hv⟩
    refine ⟨?_, ⟨corrupt_add.trans (T.twin.1.trans corrupt_add.symm), ?_⟩, fun j k y => ?_⟩
    · rw [show u.2.2 = K from k]
      exact L.step (F.sound i h.1) h.1 s G next (@update_self _ _ (fun a b => propDecidable (a = b)) i u.1.1.2 z.1.state) fun j c => @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ c u.1.1.2 z.1.state
    · funext j k t; exact propext (started_add.trans (T.twin.2 ▸ started_add.symm))
    · exact noted_add.trans (((T.keys j k y).or (and_congr_right' (and_congr_right' key_mem.symm))).trans noted_add.symm)
end MoulinUnaided.Released
