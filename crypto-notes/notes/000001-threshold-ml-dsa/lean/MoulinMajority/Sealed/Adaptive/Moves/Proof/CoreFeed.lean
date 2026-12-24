import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFeedA
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreMarkA
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {N E : Dig → Party G → Prop}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (lookup_mem lookup_at lookup_ne lockAt bytes_eq)
section
variable {g : Fix G} {K : Lens G} {d : Dict G} {z : GameState G} {u : Shelf G} {used : Used G} {x : Sown G}
theorem aid_show {y} (h : u.sown.lookup x = some y) (c) : rights g (aid (.showSeed x c)) (d, z, u, used) =
    .pure (y c, d, z, { u with released := (x.i, x.rid, c) :: u.released }, used) := by
  rw [rights_aid]; simp only [Aid.under, Aid.serve, h]; exact PMF.pure_map ..
theorem aid_dither (h : u.sown.lookup x = some (seeds g x)) (salt c) : rights g (aid (.dither x salt c)) (d, z, u, used) =
    .pure (base g (.dither (seeds g x c) x.rid salt (G.point x.i) c), d, z, u, used) := by
  rw [rights_aid]; simp only [Aid.under, h, Bool.false_eq_true, if_false]; exact PMF.pure_map ..
theorem aid_set (salt c y) : rights g (aid (.setDither x salt c y)) (d, z, u, used) = .pure ((), d, z, u, used) := by
  rw [rights_aid]; exact PMF.pure_map ..
theorem aid_bind (c) : ∃ y u', rights g (aid (.bindSeed x c)) (d, z, u, used) = .pure (y, d, z, u', used) ∧ (u' = u ∨ u'.sown = u.sown ++ [(x, seeds g x)]) ∧
    OnBytes.Core.Grown (narrow g) u u' := by
  by_cases fr : u.Free x ∧ x.i ∉ u.fallen
  · refine ⟨base g (.bindSeed (seeds g x c) x.nonce (G.point x.i) c), { u with sown := u.sown ++ [(x, seeds g x)] }, ?_, .inr rfl, ⟨rfl, rfl, List.Subset.refl _, fun _ => .inl⟩⟩
    rw [rights_aid]; simp only [Aid.under]; rw [if_neg (by simp [fr])]; exact PMF.pure_map ..
  · refine ⟨0, u, ?_, .inl rfl, .refl u⟩
    rw [rights_aid]; simp only [Aid.under, Aid.serve]; rw [if_pos (.inr fr), if_neg fr]; exact PMF.pure_map ..
theorem each_shelf {n : ℕ} {p : Fin n → Deeds G α} {a : Fin n → α} {P : Shelf G → Prop}
    (h : ∀ c (u : Shelf G), P u → ∃ u', rights g (p c) (d, z, u, used) = .pure (a c, d, z, u', used) ∧ P u') (e : P u) :
    ∃ u', rights g (each n p) (d, z, u, used) = .pure (a, d, z, u', used) ∧ P u' := by
  induction n generalizing u with
  | zero => exact ⟨u, (rights_pure ..).trans (congrArg (fun v => PMF.pure (v, d, z, u, used)) (funext fun j => j.elim0)), e⟩
  | succ k ih =>
    obtain ⟨u₁, r₁, e₁⟩ := h 0 u e
    obtain ⟨u₂, r₂, e₂⟩ := ih (fun c => h c.succ) e₁
    exact ⟨u₂, (rights_then _ r₁).trans ((rights_then _ r₂).trans ((rights_pure ..).trans (congrArg (fun v => PMF.pure (v, d, z, u₂, used)) (Fin.cons_self_tail a)))), e₂⟩
theorem acts_tagged' {b : Books W} (shown : Shows g b K) {κ} (us : Uses b.chest j κ) (S : Face G) (y σ) :
    acts g (tagged j κ v S y) b σ = .pure ((tagsOn W g K j κ v S y, { b with
      said := ((v, j), y) :: b.said, made := (if j ∈ S.echo then (List.finRange G.n).map fun k => (κ k, j, k, v, W.said S j (y.entry k)) else []) ++ b.made }), σ) := by
  unfold tagged tagsOn
  refine (acts_then _ (acts_get ..)).trans ?_
  split_ifs
  · exact (acts_then _ (acts_lift _ (rights_each fun k => rights_echo shown (us k) ..))).trans ((acts_then _ (acts_set ..)).trans (acts_pure ..))
  · exact (acts_then _ (acts_pure ..)).trans ((acts_then _ (acts_set ..)).trans (acts_pure ..))
theorem acts_yes {c : Prop} {_ : Decidable c} {p q : Work W α} {b σ} (h : c) : acts g (if c then p else q) b σ = acts g p b σ := by rw [if_pos h]
theorem acts_no {c : Prop} {_ : Decidable c} {p q : Work W α} {b σ} (h : ¬ c) : acts g (if c then p else q) b σ = acts g q b σ := by rw [if_neg h]
theorem fd_streams (b : isBatch o.t) : streams g K o = OnBytes.Core.streams (seenBy g K o.x.i o.ring) noKeys o.x.i o.x.rid := by
  obtain ⟨t, _⟩ := o; cases t <;> first | rfl | cases b
/-- The part of message for batches. -/
def batchMessage (j : Party G) (x : Formed G) (b : Books W) : Work W (Message G × Option (Option (Sown G × Dig))) :=
  let a := x.seat.proc; let r := a.past.headD {}; let salt := (a.past.getLastD {}).sid
  match b.failed.lookup (a.rid, j), b.base.lookup (a.rid, j) with
  | some keys, _ => do
    let d ← (if j ∈ a.t.rounders then nth <$> each 64 fun c => ditherAt j <$> aid (.dither (a.sown j) salt c) else pure 0 : Deeds G _)
    pure (a.memory.batch.elim {} fun y => y.log.head?.elim {} (·.1.body ⟨keys, y.own.received, d⟩), some none)
  | none, some p => match p.load with
    | some c => (bodyOf ·, none) <$> (deed (.next c r x.handed) : Deeds G _)
    | none => do
      let _ ← aid (.bindSeed (a.sown j) 0)
      let (y, n) ← (deed (.reply p.no r ⟨fun _ => none, x.handed, ∅⟩ (some (a.sown j, salt, false))) : Deeds G _)
      let drawn := p.drawn.getD (a.sown j, salt)
      setBase a.rid j { p with load := n, drawn := if y matches .sent _ then some drawn else p.drawn }
      pure (bodyOf y, some (some drawn))
  | none, none => pure ({}, none)
theorem message_batch (bt : isBatch f.seat.proc.t) (b σ) : acts g (message j f) b σ = acts g (batchMessage (W := W) j f b) b σ := by
  refine (acts_then _ (acts_get ..)).trans ((acts_no ?_).trans rfl)
  generalize f.seat.proc.t = t at bt; cases t <;> first | exact fun u => u rfl | cases bt
theorem message_key (kb : ¬ isBatch f.seat.proc.t) {b b' : Books W} {σ σ' y} (u : acts g (keyMessage j f) b σ = .pure ((y, b'), σ')) :
    acts g (message j f) b σ = .pure (((y, none), b'), σ') := by
  refine (acts_then _ (acts_get ..)).trans ((acts_yes ?_).trans ((acts_then (fun y => pure (y, none)) u).trans (acts_pure ..)))
  generalize f.seat.proc.t = t at kb; cases t <;> first | exact (kb rfl).elim | nofun
theorem seeds_batch (st : Seated o) (s : Sent W g K o H) {c : ℕ} {y} (h : (msgAt W g K o H).seeds c = some y) :
    isBatch o.t ∧ o.x.i ∈ o.t.rounders ∧ (runAt W g K o H).2.phases 0 = none := by
  by_cases b : isBatch o.t
  · rw [msgAt, fd_batch b] at h
    obtain ⟨p, -, q⟩ := OnBytes.Core.seeds_shown (fd_admits st.ok b st.mem) ((fd_sent b).1 s) h
    exact ⟨b, p, fd_batch (W := W) b ▸ q⟩
  · rw [msgAt, fd_key b, (((fd_goes b).1 s).stage b st.ok st.mem).2.2.2.2.2.2.2.2.2.2.2.2.1] at h; cases h
end
namespace Both
/-- The run of message in a batch. -/
theorem Wide.batch (hG : G.Ok) (sd : Sound w.g) (h : w.Wide m N E) (e : E v j) (fj : w.B.formed.lookup (.view, v, j) = some f)
    (a : w.At j o v H) (op : w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring) (bt : isBatch o.t) : ∃ base, ∃ σ : Under G, ∃ q,
    (∀ d l pads, acts w.g (message j f) (cased w.B d l pads) w.σ = .pure (((w.msg o H, q), { cased w.B d l pads with base := base }), σ)) ∧
    w.Fed j o v H base σ ∧ (σ.2.2.1 = w.u ∨ σ.2.2.1.sown = w.u.sown ++ [(o.x, seeds w.g o.x)]) ∧ (∀ c d, (w.msg o H).seeds c = some d → q.isSome) ∧
    (w.B.dealt.lookup (o.x.rid, j)).isSome ∧ OnBytes.Core.Grown (narrow w.g) w.u σ.2.2.1 := by
  have A := h.apart.1
  obtain ⟨o₀, r, H₀, a₀, ps, kn, sn, mj, -, ⟨ft, fx, -⟩, -, -, fp, sh, -, -, -, -, -, -, -, tip⟩ := h.view v j f a.2.1 fj
  obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a a₀
  obtain ⟨-, early, dl, tip⟩ := tip op e
  have dl := dl (.inr bt)
  have st := a.seated
  have ad := fd_admits st.ok bt st.mem
  have er : f.seat.proc.rid = o.x.rid := by rw [← fx]; rfl
  have hr : f.seat.proc.past.headD {} = r := by rw [fp]; rfl
  have nb : isBatch f.seat.proc.t := ft ▸ bt
  have reg (c : o.x.i ∈ o.t.rounders) : w.u.sown.lookup o.x = some (seeds w.g o.x) := by
    obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (kn.2 bt c)
    rw [u, ← (h.static.sown _ (lookup_mem u)).1]
  rcases nf : w.B.failed.lookup (o.x.rid, j) with _ | κ
  swap
  · refine ⟨w.B.base, w.σ, some none, fun d l pads => ?_, .inl ⟨.inl (by rw [nf]; rfl), rfl, rfl, rfl, rfl⟩, .inl rfl, fun _ _ _ => rfl, dl, .refl _⟩
    have sn' := (fd_sent bt).1 sn
    have eA : w.A o ((r, f.handed, v) :: H₀) = _ := fd_batch bt
    have ph : (w.A o ((r, f.handed, v) :: H₀)).2.phases 0 = none := Option.not_isSome_iff_eq_none.1 fun c => by
      have := (sn'.stage ad).1.1 (eA ▸ c); have := (early (by rw [nf]; rfl)).2; rw [fd_length] at *; simp at *; omega
    obtain ⟨o', a', -, er', eκ⟩ := (h.failed _ _ _ nf).2 a.2.1
    have es : ∀ k ∈ o.t.parties, κ k = OnBytes.Core.streams (seenBy w.g w.K o.x.i o.ring) noKeys o.x.i o.x.rid k := fun k mk => by
      obtain ⟨et, eq⟩ := At.rid A a a' er'.symm
      rw [eκ k (et ▸ mk), fd_streams (et ▸ bt), er', a'.1, a.1, ((eq rfl).2.2.2 bt).1]
    obtain ⟨b, hb, y, hy, body⟩ := OnBytes.Core.early_near ad sn' (List.cons_ne_nil _ _) (eA ▸ ph) es
    rw [← eA] at hb
    obtain ⟨u, -⟩ | ⟨b₁, b', u₁, u₂, lk, rc⟩ := sh.batch
    · rw [u] at hb; cases hb
    cases u₁.symm.trans hb
    obtain ⟨y', hy', ey⟩ : ∃ y', b'.log.head? = some y' ∧ y'.1 = y.1 := by
      have := lk.head; rw [show b.log.head? = some y from hy] at this; exact Option.map_eq_some_iff.1 this
    rw [message_batch nb]; unfold batchMessage; dsimp only
    simp only [er, nf]
    refine (acts_then _ (acts_lift (a := if o.x.i ∈ o.t.rounders then nth (OnBytes.Core.dithers (seenBy w.g w.K o.x.i o.ring) o.x (((flat ((r, f.handed, v) :: H₀)).map Prod.fst).getLastD {}).sid) else 0) (σ' := w.σ) _ ?_)).trans ?_
    · rw [ft, fx, fp, ← a.1, fd_fst]; split_ifs with c
      · exact rights_map _ (rights_each fun k => rights_map _ (aid_dither (reg c) ..))
      · exact rights_pure ..
    · rw [u₂, Option.elim_some, hy', Option.elim_some, ey, rc]
      refine (acts_pure ..).trans (congrArg (fun y => PMF.pure (((y, _), _), _)) ?_)
      rw [Both.msg, msgAt, fd_batch bt]; exact body.symm
  obtain ⟨p, bp⟩ := Option.isSome_iff_exists.1 ((h.dealt _).1 dl)
  obtain ⟨-, root, rt, -, tip⟩ := tip nf (fd_dry bt)
  obtain ⟨rd, mi⟩ := tip p bp
  rw [if_neg (by simp [bt])] at mi
  have hd := h.heard e a (fd_dry bt) ps sn op nf rt
  have q := (ps _ _ rfl).2.1 bt
  have mp : j ∈ o.t.parties := a.1 ▸ ad.2.2.1
  have shr : w.z.2.share o.t o.x.i = some o.share := a.1.symm ▸ share_game h.stores a mp (by
    generalize o.t = t at bt; cases t <;> first | (cases bt; done) | nofun)
  rcases ld : p.load with _ | c
  · obtain ⟨y₀, u₁, r₁, su, gr⟩ := aid_bind (g := w.g) (d := w.d) (z := w.z) (u := w.u) (used := w.used) (x := o.x) 0
    obtain ⟨d', z', fd, td, sid, sto, pl, tbl, tg⟩ := game_feed (W := W) (u := u₁) (used := w.used) hG h.static.tidy st bt mi sn q hd (fun c => by
      rcases su with rfl | su
      · exact reg c
      · rw [su, List.lookup_append, reg c]; rfl) shr
    simp only [ld] at fd
    obtain ⟨n, mvr, mv, ln, mi'⟩ := fd
    let dr := p.drawn.getD (o.x, ((r :: H₀.map (·.1)).getLastD {}).sid)
    let p' : Base G := { p with load := n, drawn := some dr }
    refine ⟨((o.x.rid, j), p') :: w.B.base, (d', z', u₁, w.used), some (some dr), fun d l pads => ?_, .inr ⟨nf, fd_dry bt, p, p', root, some p.no, bp, rt, fun k => ?_, rfl, rfl, rd,
      .inr rfl, ld ▸ mv, pl, td, sid, sto, tbl, ?_, .inl rfl, mi' _, a.1 ▸ tg⟩, su, fun _ _ _ => rfl, dl, gr⟩
    · rw [message_batch nb]; unfold batchMessage; dsimp only
      rw [fx, hr, fp]
      simp only [er, nf, bp, ld, List.map_cons]
      refine (acts_then _ (acts_lift _ r₁)).trans ((acts_then _ (acts_lift _ mvr)).trans ?_)
      obtain ⟨bd, eb⟩ := sn
      refine (acts_then _ (acts_modify ..)).trans ((acts_pure ..).trans ?_)
      rw [Both.msg, msgAt, eb]; rfl
    · split_ifs with c
      exacts [c ▸ lookup_at, lookup_ne c]
    · rcases ln with ⟨e₁, -⟩ | ⟨e₁, e₂⟩
      exacts [.inl (e₁.trans ld.symm), .inr ⟨e₁, by show _ < z'.2.runs.length; omega⟩]
  obtain ⟨d', z', fd, td, sid, sto, pl, tbl, tg⟩ := game_feed (W := W) (u := w.u) (used := w.used) hG h.static.tidy st bt mi sn q hd reg shr
  simp only [ld] at fd
  obtain ⟨mvr, mv, ln, mi'⟩ := fd
  refine ⟨w.B.base, (d', z', w.u, w.used), none, fun d l pads => ?_, .inr ⟨nf, fd_dry bt, p, p, root, none, bp, rt, fun k => ?_, rfl, rfl, rd, .inl rfl,
    ld ▸ mv, pl, td, sid, sto, tbl, .inl rfl, .inl rfl, mi', a.1 ▸ tg⟩, .inl rfl, fun c' d s => ?_, dl, .refl _⟩
  · rw [message_batch nb]; unfold batchMessage; dsimp only
    rw [hr]
    simp only [er, nf, bp, ld]
    exact (acts_then (fun y => pure (bodyOf y, none)) (acts_lift _ mvr)).trans (acts_pure ..)
  · split_ifs with c
    exacts [c ▸ bp, rfl]
  · have ph := (seeds_batch st sn s).2.2
    unfold Mirror OnBytes.Core.Mirror at mi'
    rw [ph] at mi'
    split at mi'
    · rw [ld] at mi'; cases mi'.1
    · rename_i u; cases u
    · exact mi'.elim
/-- The run of keyMessage once the run in the game has taken its first reply. -/
theorem Wide.key (hG : G.Ok) (sd : Sound w.g) (h : w.Wide m N E) (e : E v j) (fj : w.B.formed.lookup (.view, v, j) = some f)
    (a : w.At j o v H) (op : w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring) (kb : ¬ isBatch o.t) (dry : w.wrote o H = none)
    (dl : (w.B.dealt.lookup (o.x.rid, j)).isSome) : ∃ base, ∃ σ : Under G,
    (∀ d l pads, acts w.g (do
      let a := f.seat.proc; let r := a.past.headD {}
      let some p := (← get).base.lookup (a.rid, j) | pure {}
      if p.rounds then pure {} else
      match p.load with
      | some c => bodyOf <$> (deed (.next c r f.handed) : Deeds G _)
      | none => do
        let b ← get
        let named (k : Party G) := if k ∈ G.corrupt then a.memory.batch.map (·.own.streams k + b.ref a.rid j k) else none
        let (y, n) ← (deed (.reply p.no r ⟨named, f.handed, ∅⟩ (some (a.sown j, a.th, true))) : Deeds G _)
        setBase a.rid j { p with load := n }
        pure (bodyOf y) : Work W (Message G)) (cased w.B d l pads) w.σ = .pure ((w.msg o H, { cased w.B d l pads with base := base }), σ)) ∧
    w.Fed j o v H base σ ∧ σ.2.2.1 = w.u := by
  have A := h.apart.1
  obtain ⟨o₀, r, H₀, a₀, ps, kn, sn, mj, -, ⟨ft, fx, -⟩, sf, fv, fp, sh, -, -, -, -, -, -, -, tip⟩ := h.view v j f a.2.1 fj
  obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a a₀
  obtain ⟨no, early, -, tip⟩ := tip op e
  have st := a.seated
  have er : f.seat.proc.rid = o.x.rid := by rw [← fx]; rfl
  have hr : f.seat.proc.past.headD {} = r := by rw [fp]; rfl
  have nf : w.B.failed.lookup (o.x.rid, j) = none := Option.not_isSome_iff_eq_none.1 fun c => kb (early c).1
  obtain ⟨p, bp⟩ := Option.isSome_iff_exists.1 ((h.dealt _).1 dl)
  obtain ⟨-, root, rt, -, tip⟩ := tip nf dry
  obtain ⟨rd, mi⟩ := tip p bp
  have nr : ¬ p.rounds = true := fun c => by
    obtain ⟨o', root', -, -, rt', -, -, -, -, rn, -⟩ := h.base _ _ _ a.2.1 bp
    exact kb ((Prod.mk.inj (Option.some.inj (rt.symm.trans rt'))).1 ▸ (rn.1 c).1)
  have mi' : if H₀ = [] then Dealt w.g w.K o w.z root p ∧ ∀ k ∈ everyone o.t, k ∉ G.corrupt → streams w.g w.K o k = Core.early w.K o.x.i o.x.rid k else Mirror w.z (firstOf root o.x.rid) (fun _ => False) p (w.A o H₀).2 := by
    split_ifs with c
    · subst c; rw [if_pos ⟨kb, rfl⟩] at mi; refine ⟨mi, fun k _ hk => ?_⟩
      obtain ⟨n₁, n₂, n₃⟩ := a.noted h.static kb hk
      rw [streams_real kb, a.1, n₃]; exact h.static.fits.true _ _ _ _ n₁ (n₂.1 (h.sure a kb op k hk))
    · rwa [if_neg fun u => c u.2] at mi
  have new : (o.x.i, o.x.s, v) ∉ w.used := fun c => by
    rcases h.names.used _ c with ⟨t, nonces, u⟩ | u
    · exact a.ne_rid A u
    · rw [show w.B.said.lookup (v, o.x.i) = none from a.1.symm ▸ no] at u; cases u
  obtain ⟨b', hb'⟩ : ∃ b', f.seat.proc.memory.batch = some b' := by
    have := (((fd_goes kb).1 sn).stage kb st.ok st.mem).2.2.2.2.1
    rcases sh.batch with ⟨u, -⟩ | ⟨_, b', -, u, -⟩
    · rw [Both.A, fd_key kb] at u; rw [show (keyRun _ _ _ _).2.1.batch = none from u] at this; cases this
    · exact ⟨b', u⟩
  have nm (k) (hk : k ∈ G.corrupt) : (if k ∈ G.corrupt then f.seat.proc.memory.batch.map (·.own.streams k + w.B.ref o.x.rid j k) else none) =
      some (streams w.g w.K o k) := by
    rw [if_pos hk, hb', Option.map_some, sf kb b' hb', ref_eq h.static h.names hk, streams_key kb, a.1, Pi.add_apply, add_comm]
  obtain ⟨d', z', fd, td, sid, sto, pl, tbl, tg⟩ := game_key (W := W) (u := w.u) hG h.static.tidy st kb mi' sn dry (h.heard e a dry ps sn op nf rt)
    (fun mp nk => a.1.symm ▸ share_game h.stores a (a.1 ▸ mp) nk) new
    (named := fun k => if k ∈ G.corrupt then f.seat.proc.memory.batch.map (·.own.streams k + w.B.ref o.x.rid j k) else none) (fun _ c => if_neg c) fun _ k _ => nm k
  rcases ld : p.load with _ | c
  · simp only [ld] at fd
    obtain ⟨n, mvr, mv, ln, mi'⟩ := fd
    refine ⟨((o.x.rid, j), { p with load := n }) :: w.B.base, (d', z', w.u, (o.x.i, o.x.s, v) :: w.used), fun d l pads => ?_,
      .inr ⟨nf, dry, p, { p with load := n }, root, some p.no, bp, rt, fun k => ?_, rfl, rfl, rd,
      .inr rfl, ld ▸ mv, pl, td, sid, sto, tbl, ?_, .inr (by rw [a.1]), mi', a.1 ▸ tg⟩, rfl⟩
    · refine (acts_then _ (acts_get ..)).trans ?_
      rw [fx, hr, fv]
      simp only [er, bp, ld, if_neg nr]
      refine (acts_then _ (acts_get ..)).trans ?_
      rw [er, show (cased w.B d l pads).ref = w.B.ref from rfl]
      exact (acts_then _ (acts_lift _ mvr)).trans ((acts_then _ (acts_modify ..)).trans (acts_pure ..))
    · split_ifs with c
      exacts [c ▸ lookup_at, lookup_ne c]
    · rcases ln with ⟨e₁, -⟩ | ⟨e₁, e₂⟩
      exacts [.inl (e₁.trans ld.symm), .inr ⟨e₁, by show _ < z'.2.runs.length; omega⟩]
  simp only [ld] at fd
  obtain ⟨mvr, mv, ln, mi'⟩ := fd
  refine ⟨w.B.base, (d', z', w.u, w.used), fun d l pads => ?_, .inr ⟨nf, dry, p, p, root, none, bp, rt, fun k => ?_, rfl, rfl, rd, .inl rfl,
    ld ▸ mv, pl, td, sid, sto, tbl, .inl rfl, .inl rfl, mi', a.1 ▸ tg⟩, rfl⟩
  · refine (acts_then _ (acts_get ..)).trans ?_
    rw [hr]
    simp only [er, bp, ld, if_neg nr]
    exact (acts_then (fun y => pure (bodyOf y)) (acts_lift _ mvr)).trans (acts_pure ..)
  · split_ifs with c
    exacts [c ▸ bp, rfl]
/-- What follows the message: its tags and its seeds. -/
theorem Wide.rest (h : w.Wide m N E) (e : E v j) (fj : w.B.formed.lookup (.view, v, j) = some f)
    (a : w.At j o v H) (op : w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring) {base q} {σ : Under G} (fd : w.Fed j o v H base σ)
    (su : σ.2.2.1 = w.u ∨ isBatch o.t ∧ σ.2.2.1.sown = w.u.sown ++ [(o.x, seeds w.g o.x)]) (hq : ∀ c d, (w.msg o H).seeds c = some d → q.isSome)
    (dl : (w.B.dealt.lookup (o.x.rid, j)).isSome) (gr : OnBytes.Core.Grown (narrow w.g) w.u σ.2.2.1) : ∃ said made σ',
    (∀ d l pads {b₀ σ₀}, acts w.g (message j f) b₀ σ₀ = .pure (((w.msg o H, q), { cased w.B d l pads with base := base }), σ) →
      acts w.g (plain j f) b₀ σ₀ = .pure ((bytesAt W w.g w.K o H v, { cased w.B d l pads with said := said, made := made, base := base }), σ')) ∧
    (w.fed' said made w.B.dealt base σ').Wide m N (fun v' k => E v' k ∧ (v', k) ≠ (v, j)) ∧ ∀ c, c ≠ (v, j) → said.lookup c = w.B.said.lookup c := by
  obtain ⟨d₁, z, u₁, used⟩ := σ
  obtain ⟨o₀, r, H₀, a₀, -, kn, sn, -, -, ⟨ft, fx, fr⟩, -, fv, fp, sh, -⟩ := h.view v j f a.2.1 fj
  obtain ⟨rfl, rfl⟩ := At.same h.apart.1 h.static.seen a a₀
  let y := w.msg o ((r, f.handed, v) :: H₀)
  dsimp only at su gr
  have sw (x') (c : (w.u.sown.lookup x').isSome) : (u₁.sown.lookup x').isSome := by
    rcases su with rfl | su
    · exact c
    · rw [su.2, List.lookup_append]; simp [c]
  have ok : ∀ y ∈ u₁.sown, y.2 = seeds w.g y.1 ∧ ∃ κ₀ o, o.x = y.1 ∧ isBatch o.t ∧ Tied w.g w.s.seen w.s.sends κ₀ o y.1.th [] := fun y my => by
    rcases su with rfl | su
    · exact h.static.sown y my
    rw [su.2] at my
    rcases List.mem_append.1 my with my | my
    · exact h.static.sown y my
    · cases List.mem_singleton.1 my; obtain ⟨κ₀, -, td⟩ := a.2.2.2.2.1; exact ⟨rfl, κ₀, o, rfl, su.1, td.root⟩
  obtain ⟨u, sd', eu, gu⟩ := each_shelf (P := fun u => u.sown = u₁.sown ∧ OnBytes.Core.Grown (narrow w.g) u₁ u) (g := w.g) (d := d₁) (z := z) (used := used) (u := u₁) (a := fun c : Fin 64 => if (y.seeds c).isSome then seeds w.g o.x c else 0)
    (p := fun c : Fin 64 => match y.seeds c, q with
      | some d, some (some s) => do aid (.setDither s.1 s.2 c d); aid (.showSeed o.x c)
      | some _, some none => aid (.showSeed o.x c)
      | _, _ => pure 0) (fun c u' ⟨eu, gu⟩ => by
    rcases hc : y.seeds c with _ | d
    · exact ⟨u', rights_pure .., eu, gu⟩
    obtain ⟨bt, rn, -⟩ := seeds_batch a.seated sn hc
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (sw o.x (kn.2 bt rn))
    have es : s = seeds w.g o.x := (ok _ (lookup_mem hs)).1
    rw [← eu, es] at hs
    rcases q with _ | _ | s
    · cases hq _ _ hc
    · exact ⟨_, aid_show hs c, eu, gu.1, gu.2, gu.3, gu.4⟩
    · exact ⟨_, (rights_then _ (aid_set ..)).trans (aid_show hs c), eu, gu.1, gu.2, gu.3, gu.4⟩) ⟨rfl, .refl _⟩
  have ec : faceOf f.seat.proc.memory 0 = faceOf (w.A o ((r, f.handed, v) :: H₀)).2 0 := sh.face 0
  refine ⟨_, _, (d₁, z, u, used), fun d l pads b₀ σ₀ ms => ?_, h.after (y := y) (σ := (d₁, z, u, used)) (by rw [show u.sown = _ from eu]; exact sw) e fj a op rfl (by rw [← OnBytes.Core.face_echo₀])
    (by rw [show u.sown = _ from eu]; exact ok) (gr.trans gu) dl fd, fun c n => lookup_ne n⟩
  unfold plain
  refine (acts_then _ ms).trans ?_
  dsimp only
  refine (acts_then _ (acts_tagged' (K := w.K) (by exact h.static.shown) (by rw [fr]; exact h.static.uses a.uses) ..)).trans ?_
  rw [fx]
  refine (acts_then _ (acts_lift _ sd')).trans ((acts_pure ..).trans ?_)
  rw [fv, ec, fr]
  refine congrArg (fun b => PMF.pure ((b, _), _)) ?_
  exact bytes_eq ft fp a.1 (by rw [a.1]) fun c hc => if_pos hc
/-- Party j opens its message: it gives its reply to the game, reads the shown streams, or sends the empty echo after a write. -/
theorem Wide.feed (hG : G.Ok) (sd : Sound w.g) (h : w.Wide m N E) (e : E v j) (fj : w.B.formed.lookup (.view, v, j) = some f)
    (a : w.At j o v H) (op : w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring) : ∃ said made dealt base σ,
    (∀ d l pads, acts w.g (plain j f) (cased w.B d l pads) w.σ = .pure ((bytesAt W w.g w.K o H v,
      { cased w.B d l pads with said := said, made := made, dealt := dealt, base := base }), σ)) ∧
    (w.fed' said made dealt base σ).Wide m N (fun v' k => E v' k ∧ (v', k) ≠ (v, j)) ∧ ∀ c, c ≠ (v, j) → said.lookup c = w.B.said.lookup c := by
  by_cases bt : isBatch o.t
  · obtain ⟨base, σ, q, ms, fd, su, hq, dl, gr⟩ := h.batch hG sd e fj a op bt
    obtain ⟨said, made, σ', run, h', sa⟩ := h.rest e fj a op fd (su.imp_right fun u => ⟨bt, u⟩) hq dl gr
    exact ⟨said, made, w.B.dealt, base, σ', fun d l pads => run d l pads (ms d l pads), h', sa⟩
  obtain ⟨o₀, r, H₀, a₀, -, -, sn, -, -, ⟨ft, -⟩, -, -, -, -, fw, -, -, -, -, -, -, tip⟩ := h.view v j f a.2.1 fj
  obtain ⟨rfl, rfl⟩ := At.same h.apart.1 h.static.seen a a₀
  have st := a.seated
  have nb : ¬ isBatch f.seat.proc.t := ft ▸ bt
  have hq (c d) (s : (w.msg o ((r, f.handed, v) :: H₀)).seeds c = some d) : (none : Option (Option (Sown G × Dig))).isSome := (bt (seeds_batch st sn s).1).elim
  rcases wr : w.wrote o ((r, f.handed, v) :: H₀) with _ | y
  · obtain ⟨dealt, base₁, σ₁, fr, h₁, dl, eu⟩ := h.seeded hG sd e fj a op bt wr
    obtain ⟨base, σ, run₁, fd, eu'⟩ := Wide.key (w := w.fed' w.B.said w.B.made dealt base₁ σ₁) hG sd h₁ e fj a op bt wr dl
    obtain ⟨said, made, σ', run, h', sa⟩ := Wide.rest (w := w.fed' w.B.said w.B.made dealt base₁ σ₁) h₁ e fj a op fd (.inl eu') hq dl (eu' ▸ .refl _)
    refine ⟨said, made, dealt, base, σ', fun d l pads => run d l pads (message_key nb ?_), h', sa⟩
    unfold keyMessage
    rw [if_neg (by rw [fw, wr]; nofun)]
    exact (acts_then _ (acts_get ..)).trans ((acts_then _ (fr d l pads)).trans (run₁ d l pads))
  · obtain ⟨-, len, -, em, -⟩ := key_wrote bt st.ok st.mem ((fd_wrote bt).symm.trans wr)
    have dl := (tip op e).2.2.1 (.inl fun c => by
      subst c; obtain ⟨t, _⟩ := o; cases t <;> simp [writeK] at len)
    obtain ⟨said, made, σ', run, h', sa⟩ := h.rest (base := w.B.base) (σ := w.σ) e fj a op (.inl ⟨.inr (by rw [wr]; rfl), rfl, rfl, rfl, rfl⟩) (.inl rfl) hq dl (.refl _)
    refine ⟨said, made, w.B.dealt, w.B.base, σ', fun d l pads => run d l pads (message_key nb ?_), h', sa⟩
    unfold keyMessage
    rw [if_pos (by rw [fw, wr]; rfl), Both.msg, msgAt, fd_key bt, em]
    exact acts_pure ..
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
