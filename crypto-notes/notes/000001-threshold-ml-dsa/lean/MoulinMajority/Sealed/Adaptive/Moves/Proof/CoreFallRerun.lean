import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallDefs
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreInner
/-! # A fall: the true messages of the party -/
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown gone shows)
variable {G : Setup} {α β : Type} {W : Gear G}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (corrupt_at lookup_of_mem lookup_mem coinsAt calm dithers)
variable {w : Both W} {m : ℕ} {j : Party G} {g : Fix G} {K : Lens G} {u : Shelf G} {F : List (Party G)} {σ : Under G} {o : Origin G}

section
variable [Bad]
theorem rights_seedsOf {N} (st : Stocked (narrow g) N F u) (mj : j ∈ F) (s th d z used) :
    rights g (aid (.seedsOf j s th)) (d, z, u, used) = .pure (cellAt g (.seeds j s th), d, z, u, used) := by
  refine (rights_aid (.seedsOf j s th)).trans ?_
  simp only [Aid.under, Aid.serve, if_pos (st.fallen ▸ mj : j ∈ u.fallen)]; exact PMF.pure_map ..
theorem rights_behind (y : Moves.Held G) (s th) : rights g (y.behind j s th) σ = .pure (extraAt g (.wide j s th), σ) := by
  obtain ⟨d, z, v, used⟩ := σ
  unfold Held.behind; cases y.wide s th <;> exact PMF.pure_map ..
theorem rights_calmly {κ} {p : Code G α} (s : Still p) :
    rights g (p.via (calmly κ)) σ = .pure (Hop.eval (answers (ora g) κ (fun _ _ => 0) fun _ _ _ => true) p, σ) :=
  rights_still (c := fun _ => false) (fun y _ => by cases y; exacts [rights_oracle .., rights_pure .., rights_pure .., rights_pure ..]) s (no_calls _)
/-- The inner steps that run again are those of the party. -/
theorem rights_rerun {g' : OnBytes.Core.Fix G} (e : OnBytes.Core.ora g' = ora g) {recs : Shares G} {t : Task G} {x : Sown G} {d} (H : Path G)
    (hd : ∀ y, H.getLast? = some y → d = coinsAt g' t x [] y.1) :
    rights g (rerun W x.i (mine recs x.i) (OnBytes.Core.streams g' noKeys x.i x.rid) d t H) σ = .pure (batchAt (formOf W) g' noKeys recs t x (flat H), σ) := by
  induction H with
  | nil => exact (rights_calmly (still_step ..)).trans (by rw [← e]; rfl)
  | cons y H ih =>
    rw [rerun, flat_cons, batchAt, calm, e]
    split_ifs with q n
    · exact rights_pure ..
    · subst n; rw [hd y rfl]; exact (rights_then _ (ih nofun)).trans (rights_calmly (still_step ..))
    · rw [coinsAt, if_neg fun c => n (flat_nil.1 c.1)]
      exact (rights_then _ (ih fun e' u => hd e' (by rwa [List.getLast?_cons_of_ne_nil n]))).trans (rights_calmly (still_step ..))
theorem rights_rerunKey {a : Proc G} (e₁ : a.t = o.t) (e₂ : a.rid = o.x.rid) (κ) (y : Moves.Held G) (H : Path G) :
    rights g (rerunKey o.x.i a o.share κ (y.behind o.x.i o.x.s) H) σ = .pure (keyRun g o κ H, σ) := by
  induction H with
  | nil => rw [rerunKey, e₁]; exact rights_map _ (rights_calmly (still_dealt ..))
  | cons x H ih =>
    rw [rerunKey, keyRun, e₁, e₂]
    refine (rights_then _ ih).trans ?_
    by_cases q : ∀ b, (keyRun g o κ H).1.1 ≠ .sent b
    · rw [if_pos q, if_pos q]; exact rights_pure ..
    rw [if_neg q, if_neg q]; dsimp only
    generalize commits (keyRun g o κ H).2.1 = n
    have yes : rights g (wideOf <$> y.behind o.x.i o.x.s x.2.2 >>= fun w => (replied o.x.i o.t (keyRun g o κ H).2.1 o.share o.x.rid w x.1 x.2.1 0).via (calmly κ)) σ = _ :=
      (rights_then _ (rights_map _ (rights_behind ..))).trans (rights_calmly (still_replied ..))
    have no := rights_calmly (g := g) (σ := σ) (κ := κ) (still_replied o.x.i o.t (keyRun g o κ H).2.1 o.share o.x.rid 0 x.1 x.2.1 0)
    by_cases c : (∃ ρ, o.t = .keygen ρ) ∧ n = true
    · rw [if_pos, if_pos]; exact yes
      all_goals obtain ⟨⟨ρ, e⟩, c⟩ := c; rw [e]; exact ⟨rfl, c⟩
    · rw [if_neg, if_neg]; exact no
      all_goals refine fun u => c ⟨?_, u.2⟩; have := u.1; revert this; cases o.t <;> simp
/-- The bytes that party j sealed, for a batch or a key run. -/
def truthAt (batch : Bool) (b : Books W) (j : Party G) (shown : Moves.Held G) (x : Formed G) (l : Label) : Deeds G Bytes := do
  let a := x.seat.proc; let key (k : Party G) := b.under j k (x.seat.ring k) x.seat.ring.new (.run a.rid (pairOf j k))
  let seeds ← if batch then aid (.seedsOf j a.source a.first) else pure 0
  if l matches .failed then pure (disclosure ((places a.t j).map seeds) (← (partners a.t j).mapM key)) else
  let κ ← each G.n fun k => let h := x.seat.ring k
    if ¬ batch ∧ b.chest.Noted j k h a.rid then (b.ref a.rid j k + ·) <$> if b.chest.truth.lookup (a.rid, pairOf j k) = some h then pure 0 else do
      pure (← extra (.off h a.rid j k), ← extra (.off h a.rid k j))
    else if batch then do let y ← key k; pure (← b.ask (.streams y (nums none ∅ j k)), ← b.ask (.streams y (nums none ∅ k j)))
    else do pure (← b.flow j k h x.seat.ring.new a.rid (j, k), ← b.flow j k h x.seat.ring.new a.rid (k, j))
  let v := (keyIn a.t).elim 0 fun k => if j ∈ a.t.parties then shown.share k else 0
  let y ← if batch then do
      let salt := (a.past.getLastD {}).sid
      let d : Sessions.Coins G ← if j ∈ a.t.rounders then (fun v _ => v) <$> each 64 fun c => ditherAt j <$> aid (.ask (.dither (seeds c) a.rid salt (G.point j) c)) else pure 0
      rerun W j ((keyIn a.t).toList.map (j, ·, v)) κ d a.t (x.path.take 32)
    else (fun y => (y.1, y.2.1)) <$> rerunKey j a v κ (shown.behind j a.source) (x.path.take 32)
  let m := bodyOf y.1.1; let f := faceOf y.2 0
  pure (a.bytes j (formOf W) m seeds (← if j ∈ f.echo then each G.n fun k => b.echo j x.seat.ring k true a.th (W.said f j (m.entry k)) else pure 0))
theorem truth_eq (b : Books W) (j y f l) : truth b j y f l = truthAt (isBatch f.seat.proc.t) b j y f l := by rw [isBatch_iff]; rfl
/-- What the books read for party o.x.i under its names. -/
structure Reads (g : Fix G) (K : Lens G) (b : Books W) (y : Moves.Held G) (o : Origin G) (σ : Under G) : Prop where
  (lit : Lit g b K) (uses : ∀ k, Entered b.chest o.x.i k (o.ring k))
  seeds : rights g (aid (.seedsOf o.x.i o.x.s o.x.th)) σ = .pure (seeds g o.x, σ)
  key : ∀ k, rights g (b.under o.x.i k (o.ring k) o.ring.new (.run o.x.rid (pairOf o.x.i k))) σ =
    .pure (K.tag o.x.i k (o.ring k) o.ring.new (.run o.x.rid (pairOf o.x.i k)), σ)
  share : (keyIn o.t).elim 0 (fun k => if o.x.i ∈ o.t.parties then y.share k else 0) = o.share
  noted : ¬ isBatch o.t → ∀ k, b.chest.Noted o.x.i k (o.ring k) o.x.rid → streams g K o k = b.ref o.x.rid o.x.i k +
    if b.chest.truth.lookup (o.x.rid, pairOf o.x.i k) = some (o.ring k) then 0 else (extraAt g (.off (o.ring k) o.x.rid o.x.i k), extraAt g (.off (o.ring k) o.x.rid k o.x.i))
  batch : isBatch o.t → ∀ k, let x := K.tag o.x.i k (o.ring k) o.ring.new (.run o.x.rid (pairOf o.x.i k))
    streams g K o k = (streamAt g b.chest x (nums none ∅ o.x.i k), streamAt g b.chest x (nums none ∅ k o.x.i))
  flow : ¬ isBatch o.t → ∀ k, ¬ b.chest.Noted o.x.i k (o.ring k) o.x.rid →
    rights g (b.flow o.x.i k (o.ring k) o.ring.new o.x.rid (o.x.i, k)) σ = .pure ((streams g K o k).1, σ) ∧
    rights g (b.flow o.x.i k (o.ring k) o.ring.new o.x.rid (k, o.x.i)) σ = .pure ((streams g K o k).2, σ)
variable {b : Books W} {y : Moves.Held G} {f : Formed G}
theorem truth_failed (R : Reads g K b y o σ) (bt : isBatch o.t) (fo : Both.Follows o.x.i o f.seat) : rights g (truth b o.x.i y f .failed) σ = .pure (disclosed g K o, σ) := by
  obtain ⟨e₁, e₂, e₃⟩ := fo
  have s : f.seat.proc.source = o.x.s ∧ f.seat.proc.first = o.x.th ∧ f.seat.proc.rid = o.x.rid := by rw [← e₂]; exact ⟨rfl, rfl, rfl⟩
  rw [truth_eq, e₁, bt]; unfold truthAt; dsimp only; rw [e₁, e₃, s.1, s.2.1, s.2.2, if_pos rfl]
  refine (rights_then _ R.seeds).trans ((rights_then _ (rights_mapM _ fun k _ => R.key k)).trans ((rights_pure ..).trans ?_))
  simp only [disclosed, OnBytes.Core.runKey, seen_key]
theorem truth_view (R : Reads g K b y o σ) (fo : Both.Follows o.x.i o f.seat) (ok : o.t.Ok) (mem : o.x.i ∈ everyone o.t) (sn : Sent W g K o f.path) (ne : f.path ≠ [])
    (past : f.seat.proc.past = f.path.map (·.1)) : rights g (truth b o.x.i y f .view) σ = .pure (bytesAt W g K o f.path f.seat.proc.th, σ) := by
  obtain ⟨e₁, e₂, e₃⟩ := fo
  have s : f.seat.proc.source = o.x.s ∧ f.seat.proc.first = o.x.th ∧ f.seat.proc.rid = o.x.rid := by rw [← e₂]; exact ⟨rfl, rfl, rfl⟩
  have short : f.path.length ≤ 32 := by
    by_cases bt : isBatch o.t
    · have := (sn.stage ok mem).2.2.1 bt; rw [lock, if_pos bt] at this; unfold OnBytes.Core.lockAt at this; split at this <;> omega
    · have := (((sent_key bt).1 sn).stage bt ok mem).2.2.1; unfold writeK at this; split at this <;> omega
  have κ (k) : rights g (if ¬ isBatch o.t = true ∧ b.chest.Noted o.x.i k (o.ring k) o.x.rid then (b.ref o.x.rid o.x.i k + ·) <$>
        if b.chest.truth.lookup (o.x.rid, pairOf o.x.i k) = some (o.ring k) then pure 0 else do
          pure (← extra (.off (o.ring k) o.x.rid o.x.i k), ← extra (.off (o.ring k) o.x.rid k o.x.i))
      else if isBatch o.t = true then do
        let x ← b.under o.x.i k (o.ring k) o.ring.new (.run o.x.rid (pairOf o.x.i k))
        pure (← b.ask (.streams x (nums none ∅ o.x.i k)), ← b.ask (.streams x (nums none ∅ k o.x.i)))
      else do pure (← b.flow o.x.i k (o.ring k) o.ring.new o.x.rid (o.x.i, k), ← b.flow o.x.i k (o.ring k) o.ring.new o.x.rid (k, o.x.i))) σ = .pure (streams g K o k, σ) := by
    have off (a a') : rights g (extra (.off (o.ring k) o.x.rid a a')) σ = .pure (extraAt g (.off (o.ring k) o.x.rid a a'), σ) := by
      obtain ⟨d, z, v, used⟩ := σ; exact PMF.pure_map ..
    by_cases c : ¬ isBatch o.t = true ∧ b.chest.Noted o.x.i k (o.ring k) o.x.rid
    · rw [if_pos c, R.noted c.1 k c.2]; split
      exacts [rights_map _ (rights_pure ..), rights_map _ ((rights_then _ (off ..)).trans ((rights_then _ (off ..)).trans (rights_pure ..)))]
    rw [if_neg c]; split
    · rw [R.batch ‹_› k]
      exact (rights_then _ (R.key k)).trans ((rights_then _ (rights_stream ..)).trans ((rights_then _ (rights_stream ..)).trans (rights_pure ..)))
    · have := R.flow ‹_› k fun n => c ⟨‹_›, n⟩
      exact (rights_then _ this.1).trans ((rights_then _ this.2).trans (rights_pure ..))
  have tail (sd : Fin 64 → Dig) (hs : ∀ c : Fin 64, ((msgAt W g K o f.path).seeds c).isSome → sd c = seeds g o.x c) : rights g (let x := runAt W g K o f.path; let v := bodyOf x.1.1; let a := faceOf x.2 0; do
      pure (f.seat.proc.bytes o.x.i (formOf W) v sd (← if o.x.i ∈ a.echo then each G.n fun k => b.echo o.x.i o.ring k true f.seat.proc.th (W.said a o.x.i (v.entry k)) else pure 0))) σ =
      .pure (bytesAt W g K o f.path f.seat.proc.th, σ) := by
    have same (τ) : f.seat.proc.bytes o.x.i (formOf W) (msgAt W g K o f.path) sd τ = ({ t := o.t, source := o.x.s, nonce := o.x.nonce, past := f.path.map (·.1) } : Proc G).bytes
        o.x.i (formOf W) (msgAt W g K o f.path) (seeds g o.x) τ := by
      have : (fun c : Fin 64 => ((msgAt W g K o f.path).seeds c).map fun _ => sd c) = fun c : Fin 64 => ((msgAt W g K o f.path).seeds c).map fun _ => seeds g o.x c :=
        funext fun c => by cases q : (msgAt W g K o f.path).seeds c; exacts [rfl, congrArg some (hs c (by rw [q]; rfl))]
      unfold Proc.bytes; rw [this]; generalize f.seat.proc = a at e₁ past; cases a; cases e₁; cases past; rfl
    dsimp only; split
    · rename_i c
      refine (rights_then _ (rights_each fun k => rights_echoAt R.lit (R.uses k) ..)).trans ((rights_pure ..).trans ?_)
      rw [bytesAt, tagsOn, if_pos c]; exact congrArg (fun v => PMF.pure (v, σ)) (same _)
    · rename_i c
      refine (rights_pure ..).trans ?_
      rw [bytesAt, tagsOn, if_neg c]; exact congrArg (fun v => PMF.pure (v, σ)) (same _)
  rw [truth_eq, e₁]; unfold truthAt; dsimp only; rw [List.take_of_length_le short, e₃, s.1, s.2.1, s.2.2]
  have re := rights_rerunKey (g := g) (σ := σ) e₁ s.2.2 (streams g K o) y f.path
  simp only [e₁, R.share]
  by_cases bt : isBatch o.t
  · obtain ⟨e, he⟩ : ∃ e, f.path.getLast? = some e := ⟨_, List.getLast?_eq_some_getLast ne⟩
    have salt : f.seat.proc.past.getLastD {} = e.1 := by rw [past, List.getLastD_eq_getLast?, List.getLast?_map, he]; rfl
    have re (d) (hd : d = coinsAt (seenBy g K o.x.i o.ring) o.t o.x [] e.1) :
        rights g (rerun W o.x.i ((keyIn o.t).toList.map (o.x.i, ·, o.share)) (streams g K o) d o.t f.path) σ = .pure (runAt W g K o f.path, σ) := by
      rw [run_batch bt, streams_batch bt]
      exact (congrArg (fun l => rights g (rerun W o.x.i l _ d o.t f.path) σ) mine_recs.symm).trans (rights_rerun ora_seen _ fun e' u => by cases he.symm.trans u; exact hd)
    have T := tail (seeds g o.x) fun _ _ => rfl
    rw [salt, if_pos bt]
    refine (rights_then _ R.seeds).trans ((rights_then _ (rights_each κ)).trans ?_)
    rw [if_pos bt]
    by_cases c : o.x.i ∈ o.t.rounders
    · rw [if_pos c]
      have one (n : Fin 64) : rights g (ditherAt o.x.i <$> aid (.ask (.dither (seeds g o.x n) o.x.rid e.1.sid (G.point o.x.i) n))) σ =
          .pure (dithers (seenBy g K o.x.i o.ring) o.x e.1.sid n, σ) := rights_map (ditherAt o.x.i) (rights_base (.dither (seeds g o.x n) o.x.rid e.1.sid (G.point o.x.i) n) σ)
      refine (rights_then _ (rights_map (fun v (_ : Party G) => v) (rights_each one))).trans ?_
      exact (rights_then _ (re _ (by rw [coinsAt, if_pos ⟨rfl, c⟩]))).trans T
    · rw [if_neg c]
      exact (rights_then _ (re _ (by rw [coinsAt, if_neg fun u => c u.2]))).trans T
  · have T := tail 0 fun c q => by
      rw [msgAt, run_key bt, (((sent_key bt).1 sn).stage bt ok mem).2.2.2.2.2.2.2.2.2.2.2.2.1 c] at q; cases q
    rw [if_neg bt]
    refine (rights_then _ (rights_each κ)).trans ?_
    rw [if_neg bt]
    exact (rights_then _ (rights_map _ re)).trans (by rw [← run_key bt]; exact T)
theorem acts_tell (b₀ : Books W) (lit : ∀ pads, Lit g { b with pads := pads } K) (v : Entry G → Bytes) (L : List (Entry G))
    (h : ∀ r ∈ L, rights g (truth b₀ j y r.2 r.1.1) σ = .pure (v r, σ) ∧ ∀ k, Entered b.chest j k (r.2.seat.ring k)) (pads) :
    acts g (forIn L PUnit.unit fun r _ => (do
        opening r.1.1 r.1.2.1 (among r.2 r.1.1) j r.2.seat.ring (← (truth b₀ j y r.2 r.1.1 : Deeds G _)); pure (ForInStep.yield PUnit.unit) : Work W _)) { b with pads := pads } σ =
      .pure ((⟨⟩, { b with pads := (L.map fun r => ((r.1.1, sum g K j r.2.seat.ring r.1.1 r.1.2.1 (among r.2 r.1.1), r.1.2.1, j),
        shifted (cellAt g (.cover r.1.1 r.1.2.1 j)) (List.replicate 48 0 ++ v r))).reverse ++ pads }), σ) := by
  induction L generalizing pads with
  | nil => exact acts_pure ..
  | cons r L ih =>
    rw [List.forIn_cons]
    have op : acts g (opening r.1.1 r.1.2.1 (among r.2 r.1.1) j r.2.seat.ring (v r)) { b with pads := pads } σ = .pure ((⟨⟩, { b with pads :=
        ((r.1.1, sum g K j r.2.seat.ring r.1.1 r.1.2.1 (among r.2 r.1.1), r.1.2.1, j), shifted (cellAt g (.cover r.1.1 r.1.2.1 j)) (List.replicate 48 0 ++ v r)) :: pads }), σ) :=
      (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ (rights_map _ (rights_mapM _ fun k _ => rights_markAt (lit pads) ((h r (.head _)).2 k) ..)))).trans
        ((acts_then _ (acts_lift _ (rights_cell ..))).trans (acts_set ..)))
    have one : acts g (do
        opening r.1.1 r.1.2.1 (among r.2 r.1.1) j r.2.seat.ring (← (truth b₀ j y r.2 r.1.1 : Deeds G _)); pure (ForInStep.yield PUnit.unit) : Work W _) { b with pads := pads } σ = _ :=
      (acts_then _ (acts_lift _ (h r (.head _)).1)).trans ((acts_then _ op).trans (acts_pure ..))
    refine (acts_then _ one).trans ((ih (fun r m => h r (.tail _ m)) _).trans ?_)
    simp
end
namespace Both
/-- The references after the fall. -/
theorem Falls.ref (h : w.Falls m j) {rid a k} (p : pairOf a k = pairOf j k ∨ pairOf a k = pairOf j a) (ja : a = j ∨ k = j) (mk : Marked w.s.toChest rid (pairOf a k)) :
    ((w.stocked j).refs.lookup (rid, a, k)).getD 0 = extraAt w.g (.flow rid a k) := by
  letI := OnBytes.Core.at' w.F
  have val : ∀ z ∈ w.refs j, z.2 = extraAt w.g (.flow z.1.1 z.1.2.1 z.1.2.2) ∧ ¬ Opened w.F (pairOf z.1.2.1 z.1.2.2) := fun z mz => by
    obtain ⟨l, ml, mz⟩ := List.mem_flatten.1 mz; obtain ⟨x, mx, rfl⟩ := List.mem_map.1 ml
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mz
    rcases mz with rfl | rfl
    exacts [⟨rfl, flowing_shut mx⟩, ⟨rfl, pair_comm j x.2.1 ▸ flowing_shut mx⟩]
  show ((w.B.refs ++ w.refs j).lookup _).getD 0 = _
  rw [List.lookup_append]
  by_cases op : Opened w.F (pairOf a k)
  · rw [show (w.refs j).lookup (rid, a, k) = none from List.lookup_eq_none_iff.2 fun z mz => bne_iff_ne.2 fun q => (val z mz).2 (by rw [← q]; exact op), Option.or_none,
      h.inv.names.refs, if_pos op]
    exact h.inv.static.fits.ref rid a k mk
  rw [show w.B.refs.lookup (rid, a, k) = none from List.lookup_eq_none_iff.2 fun z mz => bne_iff_ne.2 fun q => op (by have := h.inv.names.unref z mz; rwa [← q] at this),
    Option.none_or]
  obtain ⟨c, mc, e⟩ : ∃ c, w.s.toChest.mate j (pairOf a k) = some c ∧ ((a, k) = (j, c) ∨ (a, k) = (c, j)) := by
    unfold Chest.mate; rw [if_neg op]; unfold pairOf
    rcases le_total a k with le | le <;> simp only [min_eq_left, max_eq_right, min_eq_right, max_eq_left, le] <;> rcases ja with rfl | rfl <;> split_ifs <;> simp_all
  obtain ⟨x, mx, ex⟩ : ∃ x ∈ w.s.toChest.flowing j, x.1 = rid ∧ x.2.1 = c := by
    rcases mk with t | ⟨x, t⟩
    · obtain ⟨x, t⟩ := Option.isSome_iff_exists.1 t
      exact ⟨(rid, c, x, true), List.mem_append_left _ (List.mem_filterMap.2 ⟨_, lookup_mem t, by simp [mc]⟩), rfl, rfl⟩
    · exact ⟨(rid, c, x, false), List.mem_append_right _ (List.mem_filterMap.2 ⟨_, t, by simp [mc]⟩), rfl, rfl⟩
  rcases q : (w.refs j).lookup (rid, a, k) with _ | v
  · obtain ⟨rfl, rfl⟩ := ex
    rcases e with e | e <;> cases e
    · exact absurd (List.lookup_eq_none_iff.1 q _ (List.mem_flatten.2 ⟨_, List.mem_map_of_mem mx, .head _⟩)) (by simp)
    · exact absurd (List.lookup_eq_none_iff.1 q _ (List.mem_flatten.2 ⟨_, List.mem_map_of_mem mx, .tail _ (.head _)⟩)) (by simp)
  · exact (val _ (lookup_mem q)).1
/-- The keys that the fall shows belong to ordered pairs with the end j. -/
theorem Falls.unlocked (h : w.Falls m j) : Unlocked (w.struck j).toChest := fun y my => by
  letI := OnBytes.Core.at' w.F
  rcases List.mem_append.1 my with my | my
  · exact (h.inv.names.opened y my).imp_right fun c => c.imp (List.mem_append_left _) (List.mem_append_left _)
  obtain ⟨z, mz, rfl⟩ := List.mem_map.1 my
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (of_decide_eq_true (List.mem_filter.1 mz).2).2
  refine ⟨min_le_max, ?_⟩
  rcases (mate_shut e).2 with c | c <;> dsimp only <;> rw [c]
  exacts [.inl (List.mem_append_right _ (.head _)), .inr (List.mem_append_right _ (.head _))]
/-- After its fall, the books read the true values of party j. -/
theorem Falls.reads (h : w.Falls m j) (st : Stocked (narrow w.g) w.s.names (w.F ++ [j]) u) {v H} (a : @At (OnBytes.Core.at' w.F) G W w j o v H) (c : Bad) (z) :
    @Reads G W c w.g w.K (w.stocked j) (w.held j) o (w.d, z, u, w.used) := by
  letI := OnBytes.Core.at' w.F
  have I := h.inv
  obtain rfl : o.x.i = j := a.1
  have gr : Grows w.s.toChest (w.struck o.x.i).toChest := grows_fell (g := w.g) w.s.toChest true o.x.i
    (fun rid k => (w.g.extra (.flow rid o.x.i k), w.g.extra (.flow rid k o.x.i))) fun u th => w.g.extra (.wide o.x.i u th)
  have en (k) := gr.entered (a.2.2.2.2.2 k).1
  have op (k) : Opened (w.struck o.x.i).vault.fallen (pairOf o.x.i k) := opened_iff.2 (.inl (List.mem_append_right _ (.head _)))
  refine @Reads.mk G W c _ _ _ _ _ _ (@Fits.lit G W _ _ _ c h.fits _ rfl) en (@rights_seedsOf G _ _ _ _ c _ st (by simp) _ _ _ _ _)
    (fun k => @Fits.runKey G W _ _ _ _ _ _ c h.fits h.unlocked _ rfl _ _ _ (en k) (op k) st _ _ _) ?_ (fun kb k n => ?_) (fun bt k => ?_) fun kb k n => ?_
  · obtain ⟨κ, hd, -⟩ := a.2.2.2.2.1
    obtain ⟨name, -, ⟨e, q⟩ | ⟨k, κ', e, mp, lk, -⟩⟩ := heldIn_iff.1 hd
    · rw [(Prod.mk.inj q).1]; rcases e with e | e
      exacts [by rw [e]; rfl, by cases keyIn o.t <;> simp [e]]
    rw [e]
    have mr : (k, o.share, κ') ∈ (w.S.desk o.x.i).records := List.mem_map_of_mem (lookup_mem lk)
    obtain ⟨-, o', v', H', a', -, wr, -⟩ := I.stores.made _ a.2.1 _ (lookup_mem lk)
    have kb := (wrote_sent (W := W) a'.2.2.1 a'.mem wr).1
    obtain ⟨-, -, s₁, -, -, -, s₂, -⟩ := key_wrote kb a'.2.2.1 a'.mem ((wrote_key kb).symm.trans wr)
    obtain ⟨all, one⟩ := I.stores.game _ a.2.1 _ mr
    obtain ⟨x, mx⟩ := all o.x.i (mem_sdiff.2 ⟨by rw [s₂, ← a'.1]; exact s₁, a.2.1⟩)
    show (if o.x.i ∈ o.t.parties then if k ∈ w.d.stored then (((w.z.2.stored.filter fun y => y.1 = o.x.i).map Prod.snd).lookup k).getD 0 else 0 else 0) = o.share
    rw [if_pos mp, if_pos (I.static.tidy.stored ▸ List.mem_map_of_mem mx)]
    rcases q : ((w.z.2.stored.filter fun y => y.1 = o.x.i).map Prod.snd).lookup k with _ | x'
    · exact absurd (List.lookup_eq_none_iff.1 q _ (List.mem_map_of_mem (List.mem_filter.2 ⟨mx, by simp⟩))) (by simp)
    · obtain ⟨⟨i, y⟩, my, rfl⟩ := List.mem_map.1 (lookup_mem q)
      obtain ⟨my, rfl⟩ : _ ∧ i = o.x.i := by simpa using my
      exact (congrArg (Option.getD · 0) q).trans (one _ my)
  · have mk : Marked w.s.toChest o.x.rid (pairOf o.x.i k) := n.1.imp (fun t => Option.isSome_iff_exists.2 ⟨_, t⟩) fun t => ⟨_, t⟩
    rw [streams_real kb, Books.ref, h.ref (.inl rfl) (.inl rfl) mk, h.ref (.inr (pair_comm ..)) (.inr rfl) (pair_comm o.x.i k ▸ mk)]
    split
    · exact (h.fits.true _ _ _ _ n ‹_›).trans (add_zero _).symm
    · exact h.fits.off _ _ _ _ n ‹_›
  · have fl := (a.2.2.2.2.2 k).2
    rw [if_pos bt] at fl
    have none (n) : (w.struck o.x.i).flows.lookup (w.K.tag o.x.i k (o.ring k) o.ring.new (.run o.x.rid (pairOf o.x.i k)), n) = none :=
      List.lookup_eq_none_iff.2 fun y my => bne_iff_ne.2 fun q => by
        obtain ⟨rid, mr, kd⟩ : ∃ rid, (rid, y.1.1) ∈ (w.struck o.x.i).rks ∧ Kind w.s.seen rid true := by
          rcases List.mem_append.1 my with my | my
          · exact let ⟨rid, mr, kd⟩ := I.names.flows y my; ⟨rid, List.mem_append_right _ mr, kd⟩
          obtain ⟨y', m₁, rfl⟩ := List.mem_map.1 my
          obtain ⟨l, ml, m₂⟩ := List.mem_flatten.1 m₁; obtain ⟨x, mx, rfl⟩ := List.mem_map.1 ml
          refine ⟨x.1, List.mem_append_left _ (List.mem_map.2 ⟨x, mx, ?_⟩), ?_⟩
          · obtain ⟨z, -, rfl⟩ := List.mem_map.1 m₂; rfl
          · rcases List.mem_append.1 mx with mx | mx <;> obtain ⟨z, mz, e⟩ := List.mem_filterMap.1 mx <;> obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
            exacts [(I.names.truth z mz).1, (I.names.offs z mz).1]
        cases h.clean _ mr _ (List.mem_append_right _ fl.2.2) (by rw [← q])
        have := kd.unique h.apart.seen a.kind.1; rw [bt] at this; cases this
    rw [streams_batch bt]
    show _ = (streamAt w.g (w.struck o.x.i).toChest _ _, streamAt w.g (w.struck o.x.i).toChest _ _)
    simp only [streamAt, none, Option.getD_none, OnBytes.Core.streams, OnBytes.Core.runKey]; rw [seen_key]; rfl
  · have fl := (a.2.2.2.2.2 k).2
    rw [if_neg kb, if_neg (by exact n)] at fl
    rw [streams_real kb]; dsimp only
    rw [h.fits.opened _ _ _ _ _ (en k) (op k) n fl.1.1 fl.1.2 (List.mem_append_right _ fl.2.2.2)]
    exact ⟨@Fits.flow G W _ _ _ _ _ _ c h.fits h.unlocked _ rfl _ _ _ (en k) (op k) st _ _ _ _, @Fits.flow G W _ _ _ _ _ _ c h.fits h.unlocked _ rfl _ _ _ (en k) (op k) st _ _ _ _⟩
/-- A record of party j: its seal, and what a run of the code gives. -/
theorem Falls.record (h : w.Falls m j) (st : Stocked (narrow w.g) w.s.names (w.F ++ [j]) u) {l v f} (e : w.B.formed.lookup (l, v, j) = some f) :
    ∃ y, @Held (OnBytes.Core.at' w.F) G W w l v j (among f l) f.seat.ring y ∧ (∀ k, Entered (w.stocked j).chest j k (f.seat.ring k)) ∧
      ∀ (c : Bad) z, @rights c G _ w.g (truth (w.stocked j) j (w.held j) f l) (w.d, z, u, w.used) = .pure (y, w.d, z, u, w.used) := by
  letI := OnBytes.Core.at' w.F
  have hj : j ∉ G.corrupt := mt corrupt_at.1 h.new
  cases l with
  | view =>
    obtain ⟨o, r, H, a, -, -, sn, -, -, fo, -, th, fp, sh, -, -, hd, -⟩ := h.inv.records.view v j f hj e
    have hi := h.inv.records.hist _ _ _ _ _ e a
    have b : f.seat.proc.memory.batch.isSome := by
      have := (Sent.stage a.2.2.1 a.mem sn).2.2.2.2.1
      rcases sh.batch with ⟨e, -⟩ | ⟨_, _, -, e, -⟩
      · rw [e] at this; cases this
      · rw [e]; rfl
    have dp : f.seat.proc.depth = H.length + 1 + 1 := by simp [Proc.depth, b, fp]
    have R := h.reads st a; have mem := a.mem
    obtain rfl : o.x.i = j := a.1
    refine ⟨_, by rw [Moves.among, fo.1, dp, fo.2.2]; exact hd, fo.2.2 ▸ @Reads.uses G W (OnBytes.Core.at' w.F) _ _ _ _ _ _ (R _ w.z), fun c z => ?_⟩
    rw [← hi] at sn fp ⊢; rw [← th]
    exact @truth_view G W _ _ _ _ c _ _ _ (R c z) fo a.2.2.1 mem sn (by rw [hi]; nofun) fp
  | failed =>
    obtain ⟨o, v', H, a, bt, -, -, -, -, -, fo, -, hd, -⟩ := h.inv.records.fail v j f hj e
    have R := h.reads st a
    obtain rfl : o.x.i = j := a.1
    exact ⟨_, by rw [Moves.among, fo.1, fo.2.2]; exact hd, fo.2.2 ▸ @Reads.uses G W (OnBytes.Core.at' w.F) _ _ _ _ _ _ (R _ w.z),
      fun c z => @truth_failed G W _ _ _ _ c _ _ _ (R c z) bt (by exact ⟨fo.1, fo.2.1, fo.2.2⟩)⟩
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
