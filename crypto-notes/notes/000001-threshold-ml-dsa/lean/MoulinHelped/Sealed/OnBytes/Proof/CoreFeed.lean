import MoulinHelped.Sealed.OnBytes.Proof.CoreReady
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i j : Party G} {t : Task G} {x : Sown G} {v : Dig} {r : Broadcast G} {H : Hist G} {f : Formed G} {E : Party G → Prop}
section
variable {g : Fix G} {K : Keys G} {z : GameState G} {u : Shelf G}
theorem aid_show {y} (h : u.sown.lookup x = some y) (c) : rights g (aid (.showSeed x c)) (z, u) =
    .pure (y c, z, { u with released := (x.i, x.rid, c) :: u.released }) := by
  show fixed g ((_ <$> up ((Aid.showSeed x c).serve u)) >>= _) = _
  simp only [Aid.serve, h]; rfl
theorem aid_dither (h : u.sown.lookup x = some (seeds g x)) (salt c) : rights g (aid (.dither x salt c)) (z, u) = .pure (base g (.dither (seeds g x c) x.rid salt x.i c), z, u) := by
  show fixed g ((_ <$> up ((Aid.dither x salt c).under false u)) >>= _) = _
  simp only [Aid.under, h, Bool.false_eq_true, if_false]; rfl
theorem aid_bind (c) : ∃ y u', rights g (aid (.bindSeed x c)) (z, u) = .pure (y, z, u') ∧ (u' = u ∨ u'.sown = u.sown ++ [(x, seeds g x)]) := by
  by_cases fr : u.Free x
  · refine ⟨base g (.bindSeed (seeds g x c) x.nonce x.i c), { u with sown := u.sown ++ [(x, seeds g x)] }, ?_, .inr rfl⟩
    show fixed g ((_ <$> up ((Aid.bindSeed x c).under false u)) >>= _) = _
    simp only [Aid.under, fr, Bool.false_eq_true, not_true, or_self, if_false]; rfl
  · refine ⟨0, u, ?_, .inl rfl⟩
    show fixed g ((_ <$> up ((Aid.bindSeed x c).under false u)) >>= _) = _
    simp only [Aid.under, Aid.serve, fr, not_false_eq_true, or_true, if_true, if_false]; rfl
theorem each_shelf {n : ℕ} {p : Fin n → Calls G α} {a : Fin n → α} {s}
    (h : ∀ c (u : Shelf G), u.sown = s → ∃ u', rights g (p c) (z, u) = .pure (a c, z, u') ∧ u'.sown = s) (e : u.sown = s) :
    ∃ u', rights g (each n p) (z, u) = .pure (a, z, u') ∧ u'.sown = s := by
  induction n generalizing u with
  | zero => exact ⟨u, congrArg (fun v => PMF.pure (v, z, u)) (funext fun j => j.elim0), e⟩
  | succ k ih =>
    obtain ⟨u₁, r₁, e₁⟩ := h 0 u e
    obtain ⟨u₂, r₂, e₂⟩ := ih (fun c => h c.succ) e₁
    exact ⟨u₂, (rights_then _ r₁).trans ((rights_then _ r₂).trans (congrArg (fun v => PMF.pure (v, z, u₂)) (Fin.cons_self_tail a))), e₂⟩
theorem acts_tagged {b : Books D} (shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → b.key i j = K.1 (pairOf i j)) (S : Face G) (y σ) :
    acts g (tagged j v S y) b σ = .pure ((tagsOn D g K j v S y, { b with
      said := ((v, j), y) :: b.said, made := (if j ∈ S.echo then (List.finRange G.n).map fun k => (j, k, v, D.wire.said S j (y.entry k)) else []) ++ b.made }), σ) := by
  unfold tagged tagsOn
  refine (acts_then _ (acts_get ..)).trans ?_
  split_ifs
  · refine (acts_then _ (acts_lift _ (rights_each (v := fun k => echo g K j k v (D.wire.said S j (y.entry k))) fun k => ?_))).trans ((acts_then _ (acts_set ..)).trans (acts_pure ..))
    unfold Books.echo echo; split_ifs with c
    · rw [shown _ _ c]; exact rights_cell ..
    · exact rights_cell ..
  · exact (acts_then _ (acts_pure ..)).trans ((acts_then _ (acts_set ..)).trans (acts_pure ..))
theorem bytes_eq {a b : Proc G} {k y s s' τ τ'} (e₁ : a.t = b.t) (e₂ : a.past = b.past) (e₃ : k = j) (e₄ : τ = τ')
    (e : ∀ c : Fin 64, (y.seeds c).isSome → s c = s' c) : a.bytes j D y s τ = b.bytes k D y s' τ' := by
  have : (fun c : Fin 64 => (y.seeds c).map fun _ => s c) = fun c : Fin 64 => (y.seeds c).map fun _ => s' c := funext fun c => by
    rcases hc : y.seeds c with _ | d
    exacts [rfl, congrArg some (e c (by rw [hc]; rfl))]
  unfold Proc.bytes
  rw [e₁, e₂, e₃, e₄, this]
end
namespace Both
theorem shade_ready {a b : Memory G} (h : Shade a b) : ready b = ready a := by
  unfold ready; rcases h.phases 0 with ⟨u, u'⟩ | ⟨c, c', u, u', l⟩ <;> rw [u, u']
  simp only [Option.any_some, l.result]
theorem shade_echo {a b : Memory G} (h : Shade a b) : echoOf b = echoOf a := by
  have hd {O Q γ : Type} {R : Q → Type} {c c' : Run G O O Q R γ} (l : Like c c') : c'.log.head?.elim ∅ (·.1.echo) = c.log.head?.elim ∅ (·.1.echo) := by
    rcases l.heads with ⟨u, u'⟩ | ⟨_, _, _, u, u'⟩ <;> rw [u, u'] <;> rfl
  unfold echoOf
  rcases h.phases 0 with ⟨u, u'⟩ | ⟨c, c', u, u', l⟩ <;> rw [u, u']
  · rcases h.batch with ⟨u, u'⟩ | ⟨c, c', u, u', l, -⟩ <;> rw [u, u']
    exact hd l
  · exact hd l
theorem rights_known {g : Fix G} {K : Keys G} {b : Books D} (shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → b.key i j = K.1 (pairOf i j)) (S σ) :
    rights g (b.known j v S) σ = .pure (known g K j v S, σ) := by
  unfold Books.known padOf known
  refine rights_map _ (rights_mapM _ fun k _ => rights_map _ ?_)
  dsimp only; split_ifs with c
  · rw [shown _ _ (.inr c)]; exact rights_cell ..
  · exact rights_pure ..
/-- The run of message. -/
theorem Half.message (hG : G.Ok) (sd : Sound w.g) (h : w.Half m v i E) (e : E j) (fj : w.B.formed.lookup (.view, v, j) = some f)
    (a : w.At j t x v H) (o : w.B.Whole .view v (taggers t (H.length + 1))) (sn : w.Sent t x H) : ∃ base z u q,
    (∀ d l pads, acts w.g (message j f) { shell w.B d l with pads := pads } (w.z, w.u) =
      .pure (((w.msg t x H, q), { shell w.B d l with pads := pads, base := base }), z, u)) ∧ w.Fed j t x H base z ∧
    (u = w.u ∨ u.sown = w.u.sown ++ [(x, seeds w.g x)]) ∧ ∀ c d, (w.msg t x H).seeds c = some d → q.isSome := by
  have A := h.apart
  obtain ⟨t₀, x₀, r, H₀, a₀, ps, kn, -, mj, -, ft, fx, -, fp, sh, -, -, -, tip⟩ := h.view v j f fj
  obtain ⟨rfl, rfl, rfl⟩ := At.same A a a₀
  obtain ⟨-, early, tip⟩ := tip o rfl e
  have ad := a.admitted
  have nr : ¬ ready f.1.memory := fun c => (Core.Sent.stage ad sn).2.2.2.1 (shade_ready sh ▸ c)
  have er : f.1.rid = x.rid := by rw [← fx]; rfl
  have hr : f.1.past.headD {} = r := by rw [fp]; rfl
  have reg (c : x.i ∈ t.rounders) : w.u.sown.lookup x = some (seeds w.g x) := by
    obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (kn.2 c)
    rw [u, ← (h.static.sown _ (lookup_mem u)).1]
  rcases nf : w.B.failed.lookup (x.rid, j) with _ | κ
  swap
  · refine ⟨w.B.base, w.z, w.u, some none, fun d l pads => ?_, .inl ⟨.inl (by rw [nf]; rfl), rfl, rfl⟩, .inl rfl, fun _ _ _ => rfl⟩
    have ph : (w.A t x ((r, f.2) :: H₀)).2.phases 0 = none := Option.not_isSome_iff_eq_none.1 fun c => by
      have := (Core.Sent.stage ad sn).1.1 c; have := early (by rw [nf]; rfl); omega
    obtain ⟨b, hb, y, hy, body⟩ := early_body_off ad sn (List.cons_ne_nil _ _) ph (off_lined w.g w.K x.i x.rid)
    obtain ⟨u, -⟩ | ⟨b₁, b', u₁, u₂, lk, rc⟩ := sh.batch
    · rw [u] at hb; cases hb
    cases u₁.symm.trans hb
    obtain ⟨y', hy', ey⟩ : ∃ y', b'.log.head? = some y' ∧ y'.1 = y.1 := by
      have := lk.head; rw [show b.log.head? = some y from hy] at this; exact Option.map_eq_some_iff.1 this
    unfold Sealed.OnBytes.message
    refine (acts_then _ (acts_get ..)).trans ?_
    simp only [er, nf, nr, if_false]
    refine (acts_then _ (acts_lift (a := if x.i ∈ t.rounders then nth (dithers w.g x ((((r, f.2) :: H₀).map Prod.fst).getLastD {}).sid) else 0) (σ' := (w.z, w.u)) _ ?_)).trans ?_
    · rw [ft, fx, fp, ← a.1]; split_ifs with c
      · exact rights_map _ (rights_each fun k => rights_map _ (aid_dither (reg c) ..))
      · exact rights_pure ..
    · rw [u₂, Option.elim_some, hy', Option.elim_some, ey, rc, (h.failed _ _ _ nf).1, ← a.1]
      exact congrArg (fun y => PMF.pure (((y, _), _), _)) body.symm
  obtain ⟨p, bp⟩ := Option.isSome_iff_exists.1 ((h.dealt _).1 kn.1)
  rw [a.1] at bp
  obtain ⟨root, rt, rd, mi, -⟩ := tip nf sn p bp
  rw [← a.1] at mi
  have tb : Tabled w.g w.z t root x.rid := (h.roots _ _ _ rt).2.2.2.2.2
  have hd := h.heard a ps nf rt
  have q := (ps _ _ rfl).2.1
  have hi : x.i ∉ G.corrupt := a.1.symm ▸ a.2.1
  rcases ld : p.load with _ | c
  · obtain ⟨y₀, u₁, r₁, su⟩ := aid_bind (g := w.g) (z := w.z) (u := w.u) (x := x) 0
    obtain ⟨z', fd, pl, tbl, tg⟩ := game_feed (u := u₁) hG sd h.static.good h.static.keep ad hi mi sn q hd tb fun c => by
      rcases su with rfl | su
      · exact reg c
      · rw [su, List.lookup_append, reg c]; rfl
    simp only [ld] at fd
    obtain ⟨mvr, mv, ln, mi'⟩ := fd
    let dr := p.drawn.getD (x, ((((r, f.2) :: H₀).map Prod.fst).getLastD {}).sid)
    let p' : Base G := { p with load := if w.z.2.runs.length < z'.2.runs.length then some w.z.2.runs.length else none, drawn := some dr }
    refine ⟨((x.rid, j), p') :: w.B.base, z', u₁, some (some dr), fun d l pads => ?_, .inr ⟨nf, sn, p, p', root, some p.no, bp, rt, fun k => ?_, rfl, rd, .inr rfl,
      ld ▸ mv, pl, tbl, ?_, a.1 ▸ mi' _, a.1 ▸ tg⟩, su, fun _ _ _ => rfl⟩
    · unfold Sealed.OnBytes.message
      refine (acts_then _ (acts_get ..)).trans ?_
      rw [fx, hr]
      simp only [er, nf, bp, ld, fp, nr, if_false]
      refine (acts_then _ (acts_lift _ r₁)).trans ?_
      refine (acts_then _ (acts_lift (a := (w.z.2.runs.length, (w.A t x ((r, f.2) :: H₀)).1.1, z'.2.runs.length)) (σ' := (z', u₁)) _ ?_)).trans ?_
      · exact (rights_then _ rights_lateRuns).trans ((rights_then _ mvr).trans ((rights_then _ rights_lateRuns).trans (rights_pure ..)))
      exact (acts_then _ (acts_modify ..)).trans (acts_pure ..)
    · split_ifs with c
      exacts [c ▸ lookup_at, lookup_ne c]
    · simp only [p']; split_ifs with c
      exacts [.inr ⟨rfl, c⟩, .inl ld.symm]
  obtain ⟨z', fd, pl, tbl, tg⟩ := game_feed (u := w.u) hG sd h.static.good h.static.keep ad hi mi sn q hd tb reg
  simp only [ld] at fd
  obtain ⟨mvr, mv, ln, mi'⟩ := fd
  refine ⟨w.B.base, z', w.u, none, fun d l pads => ?_, .inr ⟨nf, sn, p, p, root, none, bp, rt, fun k => ?_, rfl, rd, .inl rfl,
    ld ▸ mv, pl, tbl, .inl rfl, a.1 ▸ mi', a.1 ▸ tg⟩, .inl rfl, fun c' d s => ?_⟩
  · unfold Sealed.OnBytes.message
    refine (acts_then _ (acts_get ..)).trans ?_
    rw [hr]
    simp only [er, nf, bp, ld, nr, if_false]
    exact (acts_then (fun y => pure (bodyOf y, none)) (acts_lift _ mvr)).trans (acts_pure ..)
  · split_ifs with c
    exacts [c ▸ bp, rfl]
  · have ph := (seeds_shown ad sn s).2.2
    unfold Mirror at mi'
    rw [ph] at mi'
    split at mi'
    · rw [ld] at mi'; cases mi'.1
    · rename_i u; cases u
    · exact mi'.elim
/-- Party j gives its reply to the game, or reads the shown streams. -/
theorem Half.feed (hG : G.Ok) (sd : Sound w.g) (h : w.Half m v i E) (e : E j) (fj : w.B.formed.lookup (.view, v, j) = some f)
    (a : w.At j t x v H) (o : w.B.Whole .view v (taggers t (H.length + 1))) (good : ∃ g ∈ t.signers \ G.corrupt, w.Line g x.rid) : ∃ said made base z u,
    (∀ d l pads, acts w.g (plain j f) { shell w.B d l with pads := pads } (w.z, w.u) = .pure ((bytesAt D w.g w.K w.S.recs t x H v,
      { shell w.B d l with pads := pads, said := said, made := made, base := base }), z, u)) ∧
    Half { w with B := { w.B with said := said, made := made, base := base }, z := z, u := u } m v i (fun k => E k ∧ k ≠ j) ∧
    ∀ c, c ≠ (v, j) → said.lookup c = w.B.said.lookup c := by
  obtain ⟨t₀, x₀, r, H₀, a₀, ps, kn, sn, -, -, ft, fx, fv, fp, sh, -⟩ := h.view v j f fj
  obtain ⟨rfl, rfl, rfl⟩ := At.same h.apart a a₀
  rcases sn with sn | rd
  swap
  · obtain ⟨base, z, p, c, root, run, bp, rp, -, -, -, -, mi, tp, -, -, h'⟩ := h.readies hG sd a ps kn rd
      (fun k mk => o k (mem_sdiff.2 ⟨signers_taggers (mem_sdiff.1 mk).1, (mem_sdiff.1 mk).2⟩)) good fun _ => rfl
    obtain ⟨-, -, -, -, -, c₀, pool, -, -, -, ec, res, -, pty, -⟩ := ready_stage a.admits (ps _ _ rfl).2.2.1 rd
    let y := w.word t x ((r, f.2) :: H₀)
    have rf : ready f.1.memory := shade_ready sh ▸ rd
    have er : f.1.rid = x.rid := by rw [← fx]; rfl
    obtain ⟨c₁, e₁, lk⟩ : ∃ c₁, f.1.memory.phases 0 = some c₁ ∧ Like c₀ c₁ := by
      rcases sh.phases 0 with ⟨u, -⟩ | ⟨c, c', u, u', l⟩
      · cases ec.symm.trans u
      · cases ec.symm.trans u; exact ⟨_, u', l⟩
    have ey : y = if j ∈ t.signers then {} else { sum := p.term + owedAt w.g w.K t j x.rid c₀ } := by
      unfold Mirror at mi; rw [show (w.A t x ((r, f.2) :: H₀)).2.phases 0 = _ from ec] at mi
      obtain ⟨_, -, a', -, lt, pad, tm⟩ := mi
      obtain ⟨t₁, t₂⟩ := tm pool (by rw [res]; rfl)
      refine (if_pos rd).trans ?_
      rw [a.1]
      refine if_ctx_congr Iff.rfl (fun _ => rfl) fun n => ?_
      rw [show (batchAt D w.g w.K w.S.recs t x ((r, f.2) :: H₀)).2.phases 0 = _ from ec, t₂, pty, a.1, if_neg n, t₁, pty, a.1]
      simp only [Option.elim_some, armed, owedAt, update_self, res, Option.join_some]
      rw [pty, a.1] at pad
      rw [← pad, deposit_split (o := c₀.own) lt.own]
    have ns (c : Fin 64) : y.seeds c = none := by rw [ey]; split_ifs <;> rfl
    refine ⟨_, _, base, z, w.u, fun d l pads => ?_, Half.after (w := w.rebased base z) (y := y) (made := []) (fun _ => id) h' e fj a o rfl
      (by rw [echoAt, if_pos rd]; rfl) h.static.sown (.inl ⟨.inr ⟨rd, fun p' hp => by cases bp.symm.trans hp; exact ⟨rp, tp⟩⟩, rfl, rfl⟩), fun c n => lookup_ne n⟩
    have ms : acts w.g (OnBytes.message j f) { shell w.B d l with pads := pads } (w.z, w.u) =
        .pure (((y, none), { shell w.B d l with pads := pads, base := base }), z, w.u) := by
      unfold OnBytes.message
      refine (acts_then _ (acts_get ..)).trans ?_
      simp only [rf, if_true]
      refine (acts_then _ (run f.1 { shell w.B d l with pads := pads } er (by rw [fp]; rfl) rfl)).trans ?_
      rw [ey, ft]; split_ifs
      · exact acts_pure ..
      refine (acts_then _ (acts_lift (a := owedAt w.g w.K t j x.rid c₀) (σ' := (z, w.u)) _ ?_)).trans (acts_pure ..)
      simp only [Books.owed, OnBytes.pool, e₁, lk.result, res, Option.bind_some, Option.join_some, Option.map_some, Option.elim_some, owedAt, er, ft, lk.transcript]
      refine (rights_then _ (rights_cell ..)).trans ?_
      refine (rights_then _ (rights_known (b := { shell w.B d l with pads := pads }) (K := w.K) (by exact h.static.shown) ..)).trans ?_
      rw [er]; exact rights_pure _ _
    unfold plain
    refine (acts_then _ ms).trans ?_
    dsimp only
    refine (acts_then _ (acts_tagged (K := w.K) (by exact h.static.shown) ..)).trans ?_
    refine (acts_then _ (acts_lift (a := 0) (σ' := (z, w.u)) _ (rights_each fun c => by rw [ns c]; exact rights_pure ..))).trans ((acts_pure ..).trans ?_)
    rw [fv, if_pos rf]
    refine congrArg (fun b => PMF.pure ((b, _), _)) ?_
    exact bytes_eq ft fp a.1 (by rw [faceIn, if_pos rd]; rfl) fun c hc => by rw [ns c] at hc; cases hc
  obtain ⟨base, z, u₁, q, ms, fd, su, hq⟩ := h.message hG sd e fj a o sn
  have nr := (Core.Sent.stage a.admits sn).2.2.2.1
  have nr' : ¬ ready f.1.memory := fun c => nr (shade_ready sh ▸ c)
  have ew : w.word t x ((r, f.2) :: H₀) = w.msg t x ((r, f.2) :: H₀) := if_neg nr
  let y := w.msg t x ((r, f.2) :: H₀)
  have sw (x') (c : (w.u.sown.lookup x').isSome) : (u₁.sown.lookup x').isSome := by
    rcases su with rfl | su
    · exact c
    · rw [su, List.lookup_append]; simp [c]
  have ok : ∀ y ∈ u₁.sown, y.2 = seeds w.g y.1 ∧ ∃ t, Tied w.s.seen t y.1 y.1.th [] := fun y my => by
    rcases su with rfl | su
    · exact h.static.sown y my
    rw [su] at my
    rcases List.mem_append.1 my with my | my
    · exact h.static.sown y my
    · cases List.mem_singleton.1 my; exact ⟨rfl, t, a.2.2.2.root⟩
  obtain ⟨u, sd', eu⟩ := each_shelf (g := w.g) (z := z) (u := u₁) (a := fun c : Fin 64 => if (y.seeds c).isSome then seeds w.g x c else 0)
    (p := fun c : Fin 64 => match y.seeds c, q with
      | some d, some (some o) => do aid (.setDither o.1 o.2 c d); aid (.showSeed x c)
      | some _, some none => aid (.showSeed x c)
      | _, _ => pure 0) (fun c u' eu => by
    rcases hc : y.seeds c with _ | d
    · exact ⟨u', rights_pure .., eu⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (sw x (kn.2 (seeds_shown a.admitted sn hc).1))
    have es : s = seeds w.g x := (ok _ (lookup_mem hs)).1
    rw [← eu, es] at hs
    rcases q with _ | _ | o
    · cases hq _ _ hc
    · exact ⟨_, aid_show hs c, eu⟩
    · exact ⟨_, (rights_then (σ' := (z, u')) _ rfl).trans (aid_show hs c), eu⟩) rfl
  have ec : (if ready f.1.memory then {} else faceOf f.1.memory 0) = faceOf (w.A t x ((r, f.2) :: H₀)).2 0 := by rw [if_neg nr', sh.face 0]
  refine ⟨_, _, base, z, u, fun d l pads => ?_, h.after (y := y) (by rw [eu]; exact sw) e fj a o ew.symm (by rw [echoAt, if_neg nr, ← face_echo₀]) (eu ▸ ok) fd, fun c n => lookup_ne n⟩
  unfold plain
  refine (acts_then _ (ms d l pads)).trans ?_
  dsimp only
  refine (acts_then _ (acts_tagged (K := w.K) (by exact h.static.shown) ..)).trans ?_
  rw [fx]
  refine (acts_then _ (acts_lift _ sd')).trans ((acts_pure ..).trans ?_)
  rw [fv, ec]
  refine congrArg (fun b => PMF.pure ((b, _), _)) ?_
  rw [bytesAt, show wordAt D w.g w.K w.S.recs t x _ = y from ew, faceIn, if_neg nr]
  exact bytes_eq ft fp a.1 (by rw [a.1]) fun c hc => if_pos hc
end Both
end MoulinHelped.Sealed.OnBytes.Core
