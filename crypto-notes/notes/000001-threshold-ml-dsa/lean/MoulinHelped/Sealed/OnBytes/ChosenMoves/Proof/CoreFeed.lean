import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreReady
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CorePads
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreMarkA
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {E : Party G → Prop}
open MoulinHelped.Sealed.OnBytes.Core (lookup_mem lookup_at lookup_ne lockAt bytes_eq echoAt)
open MoulinHelped.Sealed.OnBytes.Core.Both (shade_ready shade_echo)
section
variable {g : Fix G} {K : Keys G} {d : Dict G} {z : GameState G} {u : Shelf G} {used : Used G} {x : Sown G}
theorem aid_show {y} (h : u.sown.lookup x = some y) (c) : rights g (aid (.showSeed x c)) (d, z, u, used) =
    .pure (y c, d, z, { u with released := (x.i, x.rid, c) :: u.released }, used) := by
  rw [rights_aid]; simp only [Aid.under, Aid.serve, h]; exact PMF.pure_map ..
theorem aid_dither (h : u.sown.lookup x = some (seeds g x)) (salt c) : rights g (aid (.dither x salt c)) (d, z, u, used) =
    .pure (base g (.dither (seeds g x c) x.rid salt (G.point x.i) c), d, z, u, used) := by
  rw [rights_aid]; simp only [Aid.under, h, Bool.false_eq_true, if_false]; exact PMF.pure_map ..
theorem aid_set (salt c y) : rights g (aid (.setDither x salt c y)) (d, z, u, used) = .pure ((), d, z, u, used) := by
  rw [rights_aid]; exact PMF.pure_map ..
theorem aid_bind (c) : ∃ y u', rights g (aid (.bindSeed x c)) (d, z, u, used) = .pure (y, d, z, u', used) ∧ (u' = u ∨ u'.sown = u.sown ++ [(x, seeds g x)]) := by
  by_cases fr : u.Free x
  · refine ⟨base g (.bindSeed (seeds g x c) x.nonce (G.point x.i) c), { u with sown := u.sown ++ [(x, seeds g x)] }, ?_, .inr rfl⟩
    rw [rights_aid]; simp only [Aid.under, fr, Bool.false_eq_true, not_true, or_self, if_false]; exact PMF.pure_map ..
  · refine ⟨0, u, ?_, .inl rfl⟩
    rw [rights_aid]; simp only [Aid.under, Aid.serve, fr, not_false_eq_true, or_true, if_true, if_false]; exact PMF.pure_map ..
theorem each_shelf {n : ℕ} {p : Fin n → Deeds G α} {a : Fin n → α} {s}
    (h : ∀ c (u : Shelf G), u.sown = s → ∃ u', rights g (p c) (d, z, u, used) = .pure (a c, d, z, u', used) ∧ u'.sown = s) (e : u.sown = s) :
    ∃ u', rights g (each n p) (d, z, u, used) = .pure (a, d, z, u', used) ∧ u'.sown = s := by
  induction n generalizing u with
  | zero => exact ⟨u, (rights_pure ..).trans (congrArg (fun v => PMF.pure (v, d, z, u, used)) (funext fun j => j.elim0)), e⟩
  | succ k ih =>
    obtain ⟨u₁, r₁, e₁⟩ := h 0 u e
    obtain ⟨u₂, r₂, e₂⟩ := ih (fun c => h c.succ) e₁
    exact ⟨u₂, (rights_then _ r₁).trans ((rights_then _ r₂).trans ((rights_pure ..).trans (congrArg (fun v => PMF.pure (v, d, z, u₂, used)) (Fin.cons_self_tail a)))), e₂⟩
theorem acts_tagged' {b : Books W} (shown : Shows b K) (κ) (S : Face G) (y σ) :
    acts g (tagged j κ v S y) b σ = .pure ((tagsOn W g K j κ v S y, { b with
      said := ((v, j), y) :: b.said, made := (if j ∈ S.echo then (List.finRange G.n).map fun k => (κ k, j, k, v, W.said S j (y.entry k)) else []) ++ b.made }), σ) := by
  unfold tagged tagsOn
  refine (acts_then _ (acts_get ..)).trans ?_
  split_ifs
  · exact (acts_then _ (acts_lift _ (rights_each fun k => rights_echo shown ..))).trans ((acts_then _ (acts_set ..)).trans (acts_pure ..))
  · exact (acts_then _ (acts_pure ..)).trans ((acts_then _ (acts_set ..)).trans (acts_pure ..))
theorem acts_yes {c : Prop} {_ : Decidable c} {p q : Act W α} {b σ} (h : c) : acts g (if c then p else q) b σ = acts g p b σ := by rw [if_pos h]
theorem acts_no {c : Prop} {_ : Decidable c} {p q : Act W α} {b σ} (h : ¬ c) : acts g (if c then p else q) b σ = acts g q b σ := by rw [if_neg h]
theorem fd_streams (b : isBatch o.t) : streams g K o = OnBytes.Core.streams (narrow g) (keysOf g K o.x.i o.ring) o.x.i o.x.rid := by
  obtain ⟨t, _⟩ := o; cases t <;> first | rfl | cases b
/-- The part of message for batches. -/
def batchMessage (j : Party G) (x : Formed G) (b : Books W) : Act W (Message G × Option (Option (Sown G × Dig))) :=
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
      setBase a.rid j { p with load := n, drawn := some drawn }
      pure (bodyOf y, some (some drawn))
  | none, none => pure ({}, none)
theorem message_batch (bt : isBatch f.seat.proc.t) (nr : ¬ ready f.seat.proc.memory) (b σ) : acts g (message j f) b σ = acts g (batchMessage (W := W) j f b) b σ := by
  refine (acts_then _ (acts_get ..)).trans ((acts_no ?_).trans ((acts_no nr).trans rfl))
  generalize f.seat.proc.t = t at bt; cases t <;> first | exact fun u => u rfl | cases bt
theorem message_key (kb : ¬ isBatch f.seat.proc.t) {b b' : Books W} {σ σ' y} (u : acts g (keyMessage j f) b σ = .pure ((y, b'), σ')) :
    acts g (message j f) b σ = .pure (((y, none), b'), σ') := by
  refine (acts_then _ (acts_get ..)).trans ((acts_yes ?_).trans ((acts_then (fun y => pure (y, none)) u).trans (acts_pure ..)))
  generalize f.seat.proc.t = t at kb; cases t <;> first | exact (kb rfl).elim | nofun
theorem acts_repeating {b : Books W} {σ σ' y c} {a : Proc G} (n : b.tail.lookup (a.rid, j, a.depth) = none)
    (mv : rights g (deed (.next c (pared a.t a.depth (a.past.headD {})) 0)) σ = .pure (y, σ')) :
    acts g (repeating j a c) b σ = .pure ((bodyOf y, { b with tail := ((a.rid, j, a.depth), bodyOf y) :: b.tail }), σ') := by
  unfold repeating
  refine (acts_then _ (acts_get ..)).trans ?_
  simp only [n]
  exact (acts_then _ ((acts_then (fun y => pure (bodyOf y)) (acts_lift _ mv)).trans (acts_pure ..))).trans ((acts_then _ (acts_modify ..)).trans (acts_pure ..))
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
theorem Half.batch (hG : G.Ok) (sd : Sound w.g) (h : w.Half m v i E) (e : E j) (fj : w.B.formed.lookup (.view, v, j) = some f)
    (a : w.At j o v H) (op : w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring) (bt : isBatch o.t) (sn : w.Sent o H) : ∃ base, ∃ σ : Under G, ∃ q,
    (∀ d l pads, acts w.g (message j f) (cased w.B d l pads) w.σ = .pure (((w.msg o H, q), { cased w.B d l pads with base := base }), σ)) ∧
    w.Fed j o v H base σ ∧ (σ.2.2.1 = w.u ∨ σ.2.2.1.sown = w.u.sown ++ [(o.x, seeds w.g o.x)]) ∧ (∀ c d, (w.msg o H).seeds c = some d → q.isSome) ∧
    (w.B.dealt.lookup (o.x.rid, j)).isSome := by
  have A := h.apart.1
  obtain ⟨o₀, r, H₀, a₀, ps, kn, -, mj, -, ⟨ft, fx, -⟩, -, -, fp, sh, -, -, -, -, -, -, -, tip⟩ := h.view v j f fj
  obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a a₀
  obtain ⟨-, early, dl, tip⟩ := tip op rfl e
  have dl := dl (.inr bt)
  have st := a.seated
  have ad := fd_admits st.ok bt st.mem
  have er : f.seat.proc.rid = o.x.rid := by rw [← fx]; rfl
  have hr : f.seat.proc.past.headD {} = r := by rw [fp]; rfl
  have nb : isBatch f.seat.proc.t := ft ▸ bt
  have nr : ¬ ready f.seat.proc.memory := fun c => sn.unready st.ok st.mem (shade_ready sh ▸ c)
  obtain ⟨ew, ee⟩ := sn.word st.ok st.mem
  have reg (c : o.x.i ∈ o.t.rounders) : w.u.sown.lookup o.x = some (seeds w.g o.x) := by
    obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (kn.2 bt c)
    rw [u, ← (h.static.sown _ (lookup_mem u)).1]
  rcases nf : w.B.failed.lookup (o.x.rid, j) with _ | κ
  swap
  · refine ⟨w.B.base, w.σ, some none, fun d l pads => ?_, .inl ⟨.inl (by rw [nf]; rfl), rfl, rfl, rfl, rfl, rfl⟩, .inl rfl, fun _ _ _ => rfl, dl⟩
    have sn' := (fd_sent bt).1 sn
    have eA : w.A o ((r, f.handed, v) :: H₀) = _ := fd_batch bt
    have ph : (w.A o ((r, f.handed, v) :: H₀)).2.phases 0 = none := Option.not_isSome_iff_eq_none.1 fun c => by
      have := (sn'.stage ad).1.1 (eA ▸ c); have := (early (by rw [nf]; rfl)).2; rw [fd_length] at *; simp at *; omega
    obtain ⟨b, hb, y, hy, body⟩ := OnBytes.Core.early_body_off ad sn' (List.cons_ne_nil _ _) (eA ▸ ph) (OnBytes.Core.off_lined _ _ _ _)
    rw [← eA] at hb
    obtain ⟨u, -⟩ | ⟨b₁, b', u₁, u₂, lk, rc⟩ := sh.batch
    · rw [u] at hb; cases hb
    cases u₁.symm.trans hb
    obtain ⟨y', hy', ey⟩ : ∃ y', b'.log.head? = some y' ∧ y'.1 = y.1 := by
      have := lk.head; rw [show b.log.head? = some y from hy] at this; exact Option.map_eq_some_iff.1 this
    obtain ⟨o', a', -, er', eκ, -⟩ := h.failed _ _ _ nf
    have es : κ = OnBytes.Core.lined (narrow w.g) (keysOf w.g w.K o.x.i o.ring) o.x.i o.x.rid := by
      obtain ⟨et, eq⟩ := At.rid A a a' er'.symm
      rw [eκ, lined, er', a'.1, a.1, ((eq rfl).2.2.2 bt).1]
    rw [message_batch nb nr]; unfold batchMessage; dsimp only
    simp only [er, nf]
    refine (acts_then _ (acts_lift (a := if o.x.i ∈ o.t.rounders then nth (OnBytes.Core.dithers (narrow w.g) o.x (((flat ((r, f.handed, v) :: H₀)).map Prod.fst).getLastD {}).sid) else 0) (σ' := w.σ) _ ?_)).trans ?_
    · rw [ft, fx, fp, ← a.1, fd_fst]; split_ifs with c
      · exact rights_map _ (rights_each fun k => rights_map _ (aid_dither (reg c) ..))
      · exact rights_pure ..
    · rw [u₂, Option.elim_some, hy', Option.elim_some, ey, rc, es]
      refine (acts_pure ..).trans (congrArg (fun y => PMF.pure (((y, _), _), _)) ?_)
      rw [Both.msg, msgAt, fd_batch bt]; exact body.symm
  obtain ⟨p, bp⟩ := Option.isSome_iff_exists.1 ((h.dealt _).1 dl)
  have na : ¬ w.Again j o v ((r, f.handed, v) :: H₀) := fun u => not_batch u.1.1 bt
  obtain ⟨-, root, rt, -, tip⟩ := (tip nf sn (fd_dry bt)).resolve_left na
  obtain ⟨⟨rd, -⟩, mi⟩ := tip p bp
  rw [if_pos bt] at mi
  have tb := (h.roots _ _ _ rt).2.2.2.2.2
  have hd := h.heard a ps (fun kb => (kb bt).elim) nf rt
  rw [gist_batch bt] at hd
  have q := (ps _ _ rfl).2.1 bt
  have mp : j ∈ o.t.parties := a.1 ▸ ad.2.2.1
  have shr : w.z.2.share o.t o.x.i = some o.share := a.1.symm ▸ share_game h.stores a mp (by
    generalize o.t = t at bt; cases t <;> first | (cases bt; done) | nofun)
  rcases ld : p.load with _ | c
  · obtain ⟨y₀, u₁, r₁, su⟩ := aid_bind (g := w.g) (d := w.d) (z := w.z) (u := w.u) (used := w.used) (x := o.x) 0
    obtain ⟨d', z', fd, td, sid, sto, pl, tbl, tg⟩ := game_feed (W := W) (u := u₁) (used := w.used) hG h.static.tidy st bt mi sn q hd tb (fun c => by
      rcases su with rfl | su
      · exact reg c
      · rw [su, List.lookup_append, reg c]; rfl) shr
    simp only [ld] at fd
    obtain ⟨n, mvr, mv, ln, mi'⟩ := fd
    let dr := p.drawn.getD (o.x, ((r :: H₀.map (·.1)).getLastD {}).sid)
    let p' : Base G := { p with load := n, drawn := some dr }
    refine ⟨((o.x.rid, j), p') :: w.B.base, (d', z', u₁, w.used), some (some dr), fun d l pads => ?_, .inr ⟨nf, fd_dry bt, ⟨sn, na, fun _ _ _ => .inl rfl, fun u => (u bt).elim⟩, p, p', root, some p.no, bp, rt, fun k => ?_, rfl, rfl, rd,
      .inr rfl, ld ▸ mv, pl, td, sid, sto, tbl, ?_, .inl rfl, (if_pos bt).mpr (mi' _), by rw [gist_batch bt, Both.word, ew, ee]; exact a.1 ▸ tg⟩, su, fun _ _ _ => rfl, dl⟩
    · rw [message_batch nb nr]; unfold batchMessage; dsimp only
      rw [fx, hr, fp]
      simp only [er, nf, bp, ld, List.map_cons]
      refine (acts_then _ (acts_lift _ r₁)).trans ((acts_then _ (acts_lift _ mvr)).trans ?_)
      exact (acts_then _ (acts_modify ..)).trans (acts_pure ..)
    · split_ifs with c
      exacts [c ▸ lookup_at, lookup_ne c]
    · rcases ln with ⟨e₁, -⟩ | ⟨e₁, e₂⟩
      exacts [.inl (e₁.trans ld.symm), .inr ⟨e₁, by show _ < z'.2.runs.length; omega⟩]
  obtain ⟨d', z', fd, td, sid, sto, pl, tbl, tg⟩ := game_feed (W := W) (u := w.u) (used := w.used) hG h.static.tidy st bt mi sn q hd tb reg shr
  simp only [ld] at fd
  obtain ⟨mvr, mv, ln, mi'⟩ := fd
  refine ⟨w.B.base, (d', z', w.u, w.used), none, fun d l pads => ?_, .inr ⟨nf, fd_dry bt, ⟨sn, na, fun _ _ _ => .inl rfl, fun u => (u bt).elim⟩, p, p, root, none, bp, rt, fun k => ?_, rfl, rfl, rd, .inl rfl,
    ld ▸ mv, pl, td, sid, sto, tbl, .inl rfl, .inl rfl, (if_pos bt).mpr mi', by rw [gist_batch bt, Both.word, ew, ee]; exact a.1 ▸ tg⟩, .inl rfl, fun c' d s => ?_, dl⟩
  · rw [message_batch nb nr]; unfold batchMessage; dsimp only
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
theorem Half.key (hG : G.Ok) (sd : Sound w.g) (h : w.Half m v i E) (e : E j) (fj : w.B.formed.lookup (.view, v, j) = some f)
    (a : w.At j o v H) (op : w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring) (kb : ¬ isBatch o.t) (dry : w.wrote o H = none)
    (nd : ¬ (Departs j o.t ∧ 3 ≤ H.length)) (dl : (w.B.dealt.lookup (o.x.rid, j)).isSome) : ∃ base tail, ∃ σ : Under G,
    (∀ d l pads, acts w.g (do
      let a := f.seat.proc; let r := a.past.headD {}
      let some p := (← get).base.lookup (a.rid, j) | pure {}
      if p.rounds then pure {} else
      match p.load with
      | some c => if Trails a.t a.depth then repeating j a c else bodyOf <$> (deed (.next c r f.handed) : Deeds G _)
      | none => do
        let named (k : Party G) := if k ∈ G.corrupt then a.memory.batch.map (·.own.streams k) else none
        let (y, n) ← (deed (.reply p.no r ⟨named, f.handed, ∅⟩ (some (a.sown j, a.th, true))) : Deeds G _)
        setBase a.rid j { p with load := n }
        pure (bodyOf y) : Act W (Message G)) (cased w.B d l pads) w.σ = .pure ((w.msg o H, { cased w.B d l pads with base := base, tail := tail }), σ)) ∧
    w.Fed j o v H base σ tail ∧ σ.2.2.1 = w.u := by
  have A := h.apart.1
  obtain ⟨o₀, r, H₀, a₀, ps, kn, sn, mj, -, ⟨ft, fx, -⟩, sf, fv, fp, sh, -, -, -, -, -, -, -, tip⟩ := h.view v j f fj
  obtain ⟨rfl, rfl⟩ := At.same A h.static.seen a a₀
  obtain ⟨no, early, -, tip⟩ := tip op rfl e
  replace sn := Core.Says.sent kb sn
  obtain ⟨ew, ee⟩ := word_key (W := W) (g := w.g) (K := w.K) (H := (r, f.handed, v) :: H₀) kb
  have st := a.seated
  have er : f.seat.proc.rid = o.x.rid := by rw [← fx]; rfl
  have hr : f.seat.proc.past.headD {} = r := by rw [fp]; rfl
  have nf : w.B.failed.lookup (o.x.rid, j) = none := Option.not_isSome_iff_eq_none.1 fun c => kb (early c).1
  obtain ⟨p, bp⟩ := Option.isSome_iff_exists.1 ((h.dealt _).1 dl)
  have nr : ¬ p.rounds = true := fun c => by
    obtain ⟨o', root', _, _, -, -, a', e', -, rn, -⟩ := h.base _ _ _ bp
    exact kb ((a'.rid A a e').1 ▸ (rn.1 c).1)
  have dp : f.seat.proc.depth = H₀.length + 2 := by
    have := (sn.stage st.ok st.mem).2.2.2.2.1
    rcases sh.batch with ⟨u, -⟩ | ⟨_, _, -, u, -⟩
    · rw [show (runAt W w.g w.K o _).2.batch = none from u] at this; cases this
    · simp [Proc.depth, u, fp]
  by_cases na : w.Again j o v ((r, f.handed, v) :: H₀)
  · refine ⟨w.B.base, w.B.tail, w.σ, fun d l pads => ?_, .inl ⟨.inr (.inr (.inl na)), rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨tr, tl, -, ⟨p', c, bp', ld⟩, -⟩ := na
    cases bp.symm.trans bp'
    refine (acts_then _ (acts_get ..)).trans ?_
    simp only [er, bp, ld, if_neg nr, ft, dp, if_pos (show Trails o.t (H₀.length + 2) from tr)]
    unfold repeating
    refine (acts_then _ (acts_get ..)).trans ?_
    simp only [er, dp, show w.B.tail.lookup (o.x.rid, j, H₀.length + 2) = _ from tl]
    refine (acts_then _ (acts_get ..)).trans ((acts_pure ..).trans ?_)
    simp only [show w.B.tail.lookup (o.x.rid, j, H₀.length + 2) = _ from tl, Option.getD_some]
  obtain ⟨-, root, rt, -, tip⟩ := (tip nf sn dry).resolve_left na
  obtain ⟨⟨rd, kp⟩, mi⟩ := tip p bp
  replace kp := kp kb
  have hd := h.heard a ps (fun _ => ⟨sn, op, rfl⟩) nf rt
  by_cases tr : Trails o.t (H₀.length + 2)
  · have lo := tr.2
    have hi := tail_short st.ok st.mem kb ((fd_goes kb).1 sn) tr.1
    rw [List.length_cons] at hi
    have stay := sn.stays st.ok st.mem (by rw [List.length_cons]; omega)
    have s₀ := (ps _ _ rfl).2.2.1
    obtain ⟨g₁, g₂, -, -, g₅⟩ := s₀.gist st.ok st.mem
    obtain ⟨l₁, -, -⟩ := s₀.listing st.ok st.mem tr.1 stay (by omega) (by omega)
    obtain ⟨k₁, k₂, k₃, k₄, -⟩ := sn.gist st.ok st.mem
    have mem : o.x.i ∈ storers o.t := by_contra fun u => stay ((departs_iff kb st.mem).2 u)
    rw [if_neg kb, if_neg fun c => by rw [c] at lo; simp at lo] at mi
    replace mi := mi.resolve_left fun u => stay (a.1.symm ▸ u.1)
    obtain ⟨c, ld⟩ : ∃ c, p.load = some c := by
      have ph := (g₁.listing st.ok st.mem tr.1 stay (by rw [gist_length]; omega) (by rw [gist_length]; omega)).2.2.1
      unfold Copy at mi
      split at mi
      · rename_i e _; rw [show (runAt W w.g w.K o _).2.phases 0 = none from e] at ph; cases ph
      · obtain ⟨c, mc, -⟩ := mi; exact ⟨c, mc⟩
      · exact mi.elim
    have eg : gist o.t ((r, f.handed, v) :: H₀) = (pared o.t (H₀.length + 2) r, 0, 0) :: gist o.t H₀ := by rw [gist_cons, if_pos tr]
    obtain ⟨d', z', mvr, mv, td, sid, -, e₁, pl, ln, sto, mi', tg⟩ := key_late (W := W) (u := w.u) (used := w.used) (r := pared o.t (H₀.length + 2) r) (h := 0) (v := 0)
      h.static.tidy st kb stay ld mi g₁ fun y my => by
        have := hd y my
        cases (show lastOf _ 0 = some y from my).symm.trans (g₅.trans l₁)
        simp only [Bool.false_eq_true, if_false] at this ⊢
        exact ⟨fun u => (pared_list mem).trans (this.1 u), fun k mk hk =>
          let ⟨b, x₁, x₂⟩ := this.2 k mk hk; ⟨b, x₁, x₂.trans (pared_list (mem_erase.1 mk).2).symm⟩⟩
    rw [← eg] at mvr mi' tg sto
    obtain ⟨none', kp'⟩ := kp.push (e := (r, f.handed, v)) tr
    obtain ⟨b, eb⟩ := k₁
    refine ⟨w.B.base, _, (d', z', w.u, w.used), fun d l pads => ?_, .inr ⟨nf, dry, ⟨sn, na, fun rid k d => ?_, fun _ => kp'⟩, p, p, root, none, bp, rt, fun k => ?_, rfl, rfl, rd, .inl rfl,
      ld ▸ mv, pl, td, sid, by rw [sto, k₃, show Core.wrote _ _ _ _ = none from dry]; rfl, by rw [e₁], .inl rfl, .inl rfl, (if_neg kb).mpr (.inr mi'), fun u => ?_⟩, rfl⟩
    · refine (acts_then _ (acts_get ..)).trans ?_
      simp only [er, bp, ld, if_neg nr, ft, dp, if_pos tr]
      refine (acts_repeating (by rw [er, dp]; exact none') (by rw [ft, dp, hr]; exact mvr)).trans ?_
      rw [er, dp, Both.msg, ← k₂]; rfl
    · by_cases q : (rid, k) = (o.x.rid, j)
      exacts [.inr q, .inl (lookup_ne fun u => q (by cases u; rfl))]
    · split_ifs with c
      exacts [c ▸ bp, rfl]
    · have := tg b eb (by rw [k₄, ← ee, a.1]; exact u)
      rw [Both.word, ew, ← k₂, msgAt, eb]; exact a.1 ▸ this
  have gp : gist o.t ((r, f.handed, v) :: H₀) = (r, f.handed, v) :: H₀ := gist_plain tr
  have gp₀ : gist o.t H₀ = H₀ := gist_plain fun u => tr (trails_mono u (by omega))
  rw [gp₀] at mi hd
  replace kp := kp.cons (e := (r, f.handed, v)) tr
  have mi' : if H₀ = [] then Dealt w.g o w.z root p ∧ ∀ k ∉ G.corrupt, o.sure k = true else Copy w.z (firstOf root o.x.rid) p (w.A o H₀).2 := by
    rw [if_neg kb] at mi
    split_ifs with c
    · subst c; rw [if_pos rfl] at mi; exact ⟨mi, h.sure a kb op⟩
    · rw [if_neg c] at mi; exact mi.resolve_left fun u => nd ⟨u.1, u.2.trans (Nat.le_succ _)⟩
  have new : (o.x.i, o.x.s, v) ∉ w.used := fun c => by
    rcases h.names.used _ c with ⟨t, nonces, u⟩ | u
    · exact a.ne_rid A u
    · rw [show w.B.said.lookup (v, o.x.i) = none from a.1.symm ▸ no] at u; cases u
  obtain ⟨b', hb'⟩ : ∃ b', f.seat.proc.memory.batch = some b' := by
    have := (((fd_goes kb).1 sn).stage kb st.ok st.mem).2.2.2.2.1
    rcases sh.batch with ⟨u, -⟩ | ⟨_, b', -, u, -⟩
    · rw [Both.A, fd_key kb] at u; rw [show (keyRun _ _ _ _).2.1.batch = none from u] at this; cases this
    · exact ⟨b', u⟩
  have nm : (fun k => if k ∈ G.corrupt then f.seat.proc.memory.batch.map (·.own.streams k) else none) =
      fun k => if k ∈ G.corrupt then some (shift w.g w.K o k) else none := by
    simp only [hb', Option.map_some, sf kb b' hb']
  obtain ⟨d', z', fd, td, sid, sto, pl, tbl, tg⟩ := game_key (W := W) (u := w.u) hG h.static.tidy st kb (fun u => nd ⟨a.1 ▸ u.1, Nat.succ_le_succ u.2⟩) mi' sn dry hd
    (h.roots _ _ _ rt).2.2.2.2.2 (fun mp nk => a.1.symm ▸ share_game h.stores a (a.1 ▸ mp) nk) new nm
  rcases ld : p.load with _ | c
  · simp only [ld] at fd
    obtain ⟨n, mvr, mv, ln, mi'⟩ := fd
    refine ⟨((o.x.rid, j), { p with load := n }) :: w.B.base, w.B.tail, (d', z', w.u, (o.x.i, o.x.s, v) :: w.used), fun d l pads => ?_,
      .inr ⟨nf, dry, ⟨sn, na, fun _ _ _ => .inl rfl, fun _ => kp⟩, p, { p with load := n }, root, some p.no, bp, rt, fun k => ?_, rfl, rfl, rd,
      .inr rfl, ld ▸ mv, pl, td, sid, sto, tbl, ?_, .inr (by rw [a.1]), (if_neg kb).mpr (.inr (gp.symm ▸ mi')), by rw [gp, Both.word, ew, ee]; exact a.1 ▸ tg⟩, rfl⟩
    · refine (acts_then _ (acts_get ..)).trans ?_
      rw [fx, hr, fv]
      simp only [er, bp, ld, if_neg nr]
      exact (acts_then _ (acts_lift _ mvr)).trans ((acts_then _ (acts_modify ..)).trans (acts_pure ..))
    · split_ifs with c
      exacts [c ▸ lookup_at, lookup_ne c]
    · rcases ln with ⟨e₁, -⟩ | ⟨e₁, e₂⟩
      exacts [.inl (e₁.trans ld.symm), .inr ⟨e₁, by show _ < z'.2.runs.length; omega⟩]
  simp only [ld] at fd
  obtain ⟨mvr, mv, ln, mi'⟩ := fd
  refine ⟨w.B.base, w.B.tail, (d', z', w.u, w.used), fun d l pads => ?_, .inr ⟨nf, dry, ⟨sn, na, fun _ _ _ => .inl rfl, fun _ => kp⟩, p, p, root, none, bp, rt, fun k => ?_, rfl, rfl, rd, .inl rfl,
    ld ▸ mv, pl, td, sid, sto, tbl, .inl rfl, .inl rfl, (if_neg kb).mpr (.inr (gp.symm ▸ mi')), by rw [gp, Both.word, ew, ee]; exact a.1 ▸ tg⟩, rfl⟩
  · refine (acts_then _ (acts_get ..)).trans ?_
    rw [hr]
    simp only [er, bp, ld, if_neg nr, ft, dp, if_neg tr]
    exact (acts_then (fun y => pure (bodyOf y)) (acts_lift _ mvr)).trans (acts_pure ..)
  · split_ifs with c
    exacts [c ▸ bp, rfl]
/-- What follows the message: its tags and its seeds. -/
theorem Half.rest (h : w.Half m v i E) (e : E j) (fj : w.B.formed.lookup (.view, v, j) = some f)
    (a : w.At j o v H) (op : w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring) {base q tail} {σ : Under G} (fd : w.Fed j o v H base σ tail)
    (su : σ.2.2.1 = w.u ∨ isBatch o.t ∧ σ.2.2.1.sown = w.u.sown ++ [(o.x, seeds w.g o.x)]) (hq : ∀ c d, (w.word o H).seeds c = some d → q.isSome)
    (dl : (w.B.dealt.lookup (o.x.rid, j)).isSome) : ∃ said made σ',
    (∀ d l pads {b₀ σ₀}, acts w.g (message j f) b₀ σ₀ = .pure (((w.word o H, q), { cased w.B d l pads with base := base, tail := tail }), σ) →
      acts w.g (plain j f) b₀ σ₀ = .pure ((bytesAt W w.g w.K o H v, { cased w.B d l pads with said := said, made := made, base := base, tail := tail }), σ')) ∧
    (w.fed' said made w.B.dealt base σ' tail).Half m v i (fun k => E k ∧ k ≠ j) ∧ ∀ c, c ≠ (v, j) → said.lookup c = w.B.said.lookup c := by
  obtain ⟨d₁, z, u₁, used⟩ := σ
  obtain ⟨o₀, r, H₀, a₀, -, kn, sn, -, -, ⟨ft, fx, fr⟩, -, fv, fp, sh, -⟩ := h.view v j f fj
  obtain ⟨rfl, rfl⟩ := At.same h.apart.1 h.static.seen a a₀
  let y := w.word o ((r, f.handed, v) :: H₀)
  dsimp only at su
  have sw (x') (c : (w.u.sown.lookup x').isSome) : (u₁.sown.lookup x').isSome := by
    rcases su with rfl | su
    · exact c
    · rw [su.2, List.lookup_append]; simp [c]
  have ok : ∀ y ∈ u₁.sown, y.2 = seeds w.g y.1 ∧ ∃ o, o.x = y.1 ∧ isBatch o.t ∧ w.At y.1.i o y.1.th [] := fun y my => by
    rcases su with rfl | su
    · exact h.static.sown y my
    rw [su.2] at my
    rcases List.mem_append.1 my with my | my
    · exact h.static.sown y my
    · cases List.mem_singleton.1 my; exact ⟨rfl, o, rfl, su.1, a.1.symm ▸ a.root⟩
  obtain ⟨u, sd', eu⟩ := each_shelf (g := w.g) (d := d₁) (z := z) (used := used) (u := u₁) (a := fun c : Fin 64 => if (y.seeds c).isSome then seeds w.g o.x c else 0)
    (p := fun c : Fin 64 => match y.seeds c, q with
      | some d, some (some s) => do aid (.setDither s.1 s.2 c d); aid (.showSeed o.x c)
      | some _, some none => aid (.showSeed o.x c)
      | _, _ => pure 0) (fun c u' eu => by
    rcases hc : y.seeds c with _ | d
    · exact ⟨u', rights_pure .., eu⟩
    have s₁ : w.Sent o ((r, f.handed, v) :: H₀) := sn.resolve_right fun rd => by cases hc.symm.trans ((ready_word rd).2.1 c)
    obtain ⟨bt, rn, -⟩ := seeds_batch a.seated s₁ ((congrArg (·.seeds c) (s₁.word a.2.2.1 a.mem).1).symm.trans hc)
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (sw o.x (kn.2 bt rn))
    have es : s = seeds w.g o.x := (ok _ (lookup_mem hs)).1
    rw [← eu, es] at hs
    rcases q with _ | _ | s
    · cases hq _ _ hc
    · exact ⟨_, aid_show hs c, eu⟩
    · exact ⟨_, (rights_then _ (aid_set ..)).trans (aid_show hs c), eu⟩) rfl
  have ec : (if ready f.seat.proc.memory then {} else faceOf f.seat.proc.memory 0) = OnBytes.Core.faceIn (w.A o ((r, f.handed, v) :: H₀)).2 := by
    rw [OnBytes.Core.faceIn, shade_ready sh, sh.face 0]
  refine ⟨_, _, (d₁, z, u, used), fun d l pads b₀ σ₀ ms => ?_, h.after (y := y) (σ := (d₁, z, u, used))
    (made := let F := OnBytes.Core.faceIn (w.A o ((r, f.handed, v) :: H₀)).2
      if j ∈ F.echo then (List.finRange G.n).map fun k => (o.ring k, j, k, v, W.said F j (y.entry k)) else []) (by rw [show u.sown = _ from eu]; exact sw) e fj a op rfl (by
      dsimp only
      unfold OnBytes.Core.faceIn echoAt
      by_cases rd : ready (w.A o ((r, f.handed, v) :: H₀)).2
      · rw [if_pos rd, if_pos rd]; rfl
      · rw [if_neg rd, if_neg rd, ← OnBytes.Core.face_echo₀])
    (by rw [show u.sown = _ from eu]; exact ok) dl fd, fun c n => lookup_ne n⟩
  unfold plain
  refine (acts_then _ ms).trans ?_
  dsimp only
  refine (acts_then _ (acts_tagged' (K := w.K) (by exact h.static.shown) ..)).trans ?_
  rw [fx]
  refine (acts_then _ (acts_lift _ sd')).trans ((acts_pure ..).trans ?_)
  rw [fv, ec, fr]
  refine congrArg (fun b => PMF.pure ((b, _), _)) ?_
  exact bytes_eq ft fp a.1 (by rw [a.1]) fun c hc => if_pos hc
/-- The run of message in the deposit. -/
theorem Half.deposit (hG : G.Ok) (sd : Sound w.g) (h : w.Half m v i E) (e : E j) (fj : w.B.formed.lookup (.view, v, j) = some f)
    (a : w.At j o v H) (op : w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring) (rd : ready (w.A o H).2)
    (good : ∃ g ∈ guards o.t \ G.corrupt, w.Line g o.x.rid) : ∃ base d₁ z,
    (∀ d l pads, acts w.g (message j f) (cased w.B d l pads) w.σ = .pure (((w.word o H, none), { cased w.B d l pads with base := base }), d₁, z, w.u, w.used)) ∧
    (w.rebased base d₁ z).Half m v i E ∧ (w.rebased base d₁ z).Fed j o v H base (d₁, z, w.u, w.used) ∧ (w.B.dealt.lookup (o.x.rid, j)).isSome := by
  have bt := ready_batch rd
  obtain ⟨o₀, r, H₀, a₀, ps, kn, -, mj, -, fo, -, -, fp, sh, -⟩ := h.view v j f fj
  obtain ⟨rfl, rfl⟩ := At.same h.apart.1 h.static.seen a a₀
  have gj : w.B.Gave .view v j := Option.isSome_iff_exists.2 ⟨_, fj⟩
  rw [guards, if_pos bt] at good
  obtain ⟨base, d₁, z, p, c, root, run, bp, rp, -, -, -, -, mi, tp, -, -, h'⟩ := h.readies hG sd a ps kn bt rd (fun k mk => Open.gave (.inr ⟨gj, op⟩) nofun
    (mem_sdiff.2 ⟨tagging_batch bt _ ▸ OnBytes.Core.Both.signers_taggers (mem_sdiff.1 mk).1, (mem_sdiff.1 mk).2⟩)) good fun _ => rfl
  obtain ⟨-, -, -, -, -, -, c₀, pl, -, -, -, ec, res, -, pty, -⟩ := ready_stage a.2.2.1 a.mem (ps _ _ rfl).2.2.1 rd
  have rf : ready f.seat.proc.memory := shade_ready sh ▸ rd
  have er : f.seat.proc.rid = o.x.rid := by rw [← fo.2.1]; rfl
  obtain ⟨c₁, e₁, lk⟩ : ∃ c₁, f.seat.proc.memory.phases 0 = some c₁ ∧ OnBytes.Core.Like c₀ c₁ := by
    rcases sh.phases 0 with ⟨u, -⟩ | ⟨c, c', u, u', l⟩
    · cases ec.symm.trans u
    · cases ec.symm.trans u; exact ⟨_, u', l⟩
  have ey : w.word o ((r, f.handed, v) :: H₀) = if j ∈ o.t.signers then {} else { sum := p.term + owedAt w.g w.K o c₀ } := by
    unfold Mirror OnBytes.Core.Mirror at mi; rw [show (w.A o ((r, f.handed, v) :: H₀)).2.phases 0 = _ from ec] at mi
    obtain ⟨_, -, a', -, lt, pad, tm⟩ := mi
    obtain ⟨t₁, t₂⟩ := tm pl (by rw [res]; rfl)
    refine (if_pos rd).trans ?_
    rw [← a.1]
    refine if_ctx_congr Iff.rfl (fun _ => rfl) fun n => ?_
    rw [ec, t₂, pty, if_neg n, t₁, pty]
    simp only [Option.elim_some, armed, owedAt, OnBytes.Core.armed, OnBytes.Core.owedAt, update_self, res, Option.join_some]
    rw [pty, lined] at pad
    rw [← pad, OnBytes.Core.deposit_split (o := c₀.own) lt.own]
  refine ⟨base, d₁, z, fun d l pads => ?_, h', .inl ⟨.inr (.inr (.inr ⟨rd, fun p' hp => by cases bp.symm.trans hp; exact ⟨rp, tp⟩⟩)), rfl, rfl, rfl, rfl, rfl⟩,
    a.1 ▸ kn.1 (everyone_batch bt ▸ a.mem)⟩
  refine (acts_then _ (acts_get ..)).trans ((acts_no (fun u => u (by rw [fo.1]; exact isBatch_iff.symm.trans bt))).trans ((acts_yes rf).trans ?_))
  refine (acts_then _ (run f.seat.proc (cased w.B d l pads) er (by rw [fp]; rfl) rfl)).trans ?_
  rw [ey, fo.1]; split_ifs
  · exact acts_pure ..
  refine (acts_then _ (acts_lift (a := owedAt w.g w.K o c₀) (σ' := (d₁, z, w.u, w.used)) _ ?_)).trans (acts_pure ..)
  obtain rfl := a.1
  exact rights_owed (b := cased w.B d l pads) (by exact h.static.shown) fo (y := (c₁, pl)) (p := pl) (by simp [pool, e₁, lk.result, res]) (by rw [res]; rfl)
    (by rw [lk.transcript]) rfl _
/-- An old party of a resharing sends its empty message with no move in the game. -/
theorem Half.idle (h : w.Half m v i E) (e : E j) (fj : w.B.formed.lookup (.view, v, j) = some f) (a : w.At j o v H)
    (op : w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring) (sn : w.Sent o H) (dp : Departs j o.t ∧ 3 ≤ H.length) :
    w.Fed j o v H w.B.base w.σ ∧ (w.B.dealt.lookup (o.x.rid, j)).isSome := by
  obtain ⟨kb, le, dry, ec, -⟩ := sn.old a.2.2.1 a.mem (a.1.symm ▸ dp.1)
  obtain ⟨o₀, r, H₀, a₀, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, tip⟩ := h.view v j f fj
  obtain ⟨rfl, rfl⟩ := At.same h.apart.1 h.static.seen a a₀
  obtain ⟨-, early, dl, tip⟩ := tip op rfl e
  have dl := dl (.inl fun c => by have := dp.2; rw [c] at this; simp at this)
  have nf : w.B.failed.lookup (o.x.rid, j) = none := Option.not_isSome_iff_eq_none.1 fun c => kb (early c).1
  obtain ⟨p, bp⟩ := Option.isSome_iff_exists.1 ((h.dealt _).1 dl)
  have nt : ¬ Trails o.t (H₀.length + 2) := fun u => by have := u.2; rw [List.length_cons] at le; omega
  obtain ⟨-, root, rt, -, tip⟩ := (tip nf sn dry).resolve_left fun u => nt u.1
  refine ⟨.inr ⟨nf, dry, ⟨sn, fun u => nt u.1, fun _ _ _ => .inl rfl, fun _ => ((tip p bp).1.2 kb).cons nt⟩, p, p, root, none, bp, rt, fun k => ?_, rfl, rfl, (tip p bp).1.1, .inl rfl, .refl, ⟨rfl, fun _ u => .inl u⟩, h.static.tidy, rfl, rfl, rfl,
    .inl rfl, .inl rfl, (if_neg kb).mpr (.inl dp), fun u => ?_⟩, dl⟩
  · split_ifs with c
    exacts [c ▸ bp, rfl]
  · rw [(word_key kb).2, (ec (by omega)).1] at u; cases u
/-- Party j opens its message: it gives its reply to the game, reads the shown streams, deposits, or sends an empty message. -/
theorem Half.feed (hG : G.Ok) (sd : Sound w.g) (h : w.Half m v i E) (e : E j) (fj : w.B.formed.lookup (.view, v, j) = some f)
    (a : w.At j o v H) (op : w.B.Out .view v (tagging o.t (H.length + 1)) j o.ring) (good : ∃ g ∈ guards o.t \ G.corrupt, w.Line g o.x.rid) :
    ∃ said made dealt base σ tail,
    (∀ d l pads, acts w.g (plain j f) (cased w.B d l pads) w.σ = .pure ((bytesAt W w.g w.K o H v,
      { cased w.B d l pads with said := said, made := made, dealt := dealt, base := base, tail := tail }), σ)) ∧
    (w.fed' said made dealt base σ tail).Half m v i (fun k => E k ∧ k ≠ j) ∧ ∀ c, c ≠ (v, j) → said.lookup c = w.B.said.lookup c := by
  obtain ⟨o₀, r, H₀, a₀, -, -, sn, -, -, ⟨ft, -⟩, -, -, fp, sh, fw, -, -, -, -, -, -, tip⟩ := h.view v j f fj
  obtain ⟨rfl, rfl⟩ := At.same h.apart.1 h.static.seen a a₀
  rcases sn with sn | rd
  swap
  · obtain ⟨base, d₁, z, ms, h₁, fd, dl⟩ := h.deposit hG sd e fj a op rd good
    obtain ⟨said, made, σ', run, h', sa⟩ := Half.rest (w := w.rebased base d₁ z) (q := none) h₁ e fj a op fd (.inl rfl)
      (fun c d s => by cases s.symm.trans ((ready_word rd).2.1 c)) dl
    exact ⟨said, made, w.B.dealt, base, σ', _, fun d l pads => run d l pads (ms d l pads), h', sa⟩
  have st := a.seated
  have ew : w.word o ((r, f.handed, v) :: H₀) = w.msg o ((r, f.handed, v) :: H₀) := (sn.word st.ok st.mem).1
  by_cases bt : isBatch o.t
  · obtain ⟨base, σ, q, ms, fd, su, hq, dl⟩ := h.batch hG sd e fj a op bt sn
    obtain ⟨said, made, σ', run, h', sa⟩ := h.rest e fj a op fd (su.imp_right fun u => ⟨bt, u⟩) (ew ▸ hq) dl
    exact ⟨said, made, w.B.dealt, base, σ', _, fun d l pads => run d l pads (ew ▸ ms d l pads), h', sa⟩
  have nb : ¬ isBatch f.seat.proc.t := ft ▸ bt
  have hq (c d) (s : (w.word o ((r, f.handed, v) :: H₀)).seeds c = some d) : (none : Option (Option (Sown G × Dig))).isSome := (bt (seeds_batch st sn (ew ▸ s)).1).elim
  have dp : f.seat.proc.depth = H₀.length + 2 := by
    have := (sn.stage st.ok st.mem).2.2.2.2.1
    rcases sh.batch with ⟨u, -⟩ | ⟨_, _, -, u, -⟩
    · rw [show (runAt W w.g w.K o _).2.batch = none from u] at this; cases this
    · simp [Proc.depth, u, fp]
  by_cases old : Departs j o.t ∧ 3 ≤ ((r, f.handed, v) :: H₀ : Path G).length
  · obtain ⟨fd, dl⟩ := h.idle e fj a op sn old
    obtain ⟨said, made, σ', run, h', sa⟩ := h.rest e fj a op fd (.inl rfl) hq dl
    refine ⟨said, made, w.B.dealt, w.B.base, σ', _, fun d l pads => run d l pads (message_key nb ?_), h', sa⟩
    unfold keyMessage
    rw [if_pos (.inr ⟨ft ▸ old.1, by have := old.2; rw [List.length_cons] at this; omega⟩), ew, Both.msg, (sn.old st.ok st.mem (a.1.symm ▸ old.1)).2.2.2.2 old.2]
    exact acts_pure ..
  rcases wr : w.wrote o ((r, f.handed, v) :: H₀) with _ | y
  · obtain ⟨dealt, base₁, σ₁, fr, h₁, dl, eu⟩ := h.seeded hG sd e fj a op bt sn wr
    obtain ⟨base, tail, σ, run₁, fd, eu'⟩ := Half.key (w := w.fed' w.B.said w.B.made dealt base₁ σ₁) hG sd h₁ e fj a op bt wr old dl
    obtain ⟨said, made, σ', run, h', sa⟩ := Half.rest (w := w.fed' w.B.said w.B.made dealt base₁ σ₁) h₁ e fj a op fd (.inl eu') hq dl
    refine ⟨said, made, dealt, base, σ', tail, fun d l pads => run d l pads (message_key nb ?_), h', sa⟩
    unfold keyMessage
    rw [if_neg (not_or.2 ⟨by rw [fw, wr]; nofun, fun u => old ⟨ft ▸ u.1, by have := u.2; rw [List.length_cons]; omega⟩⟩)]
    exact (acts_then _ (fr d l pads)).trans ((run₁ d l pads).trans (by rw [← ew]))
  · obtain ⟨-, len, -, em, -⟩ := key_wrote bt st.ok st.mem ((fd_wrote bt).symm.trans wr)
    have dl := (tip op rfl e).2.2.1 (.inl fun c => by
      subst c; obtain ⟨t, _⟩ := o; cases t <;> simp [writeK] at len)
    obtain ⟨said, made, σ', run, h', sa⟩ := h.rest (base := w.B.base) (σ := w.σ) e fj a op (.inl ⟨.inr (.inl (by rw [wr]; rfl)), rfl, rfl, rfl, rfl, rfl⟩) (.inl rfl) hq dl
    refine ⟨said, made, w.B.dealt, w.B.base, σ', _, fun d l pads => run d l pads (message_key nb ?_), h', sa⟩
    unfold keyMessage
    rw [if_pos (.inl (by rw [fw, wr]; rfl)), ew, Both.msg, msgAt, fd_key bt, em]
    exact acts_pure ..
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
