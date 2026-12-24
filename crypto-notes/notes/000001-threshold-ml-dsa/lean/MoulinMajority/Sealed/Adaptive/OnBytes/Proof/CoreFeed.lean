import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFeedAfter
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i j : Party G} {t : Task G} {x : Sown G} {v : Dig} {r : Broadcast G} {H : Hist G} {f : Formed G} {N E : Dig → Party G → Prop}
section
variable {g : Fix G} {K : Keys G} {z : GameState G} {u : Shelf G}
theorem aid_show {y} (h : u.sown.lookup x = some y) (c) : rights g (aid (.showSeed x c)) (z, u) =
    .pure (y c, z, { u with released := (x.i, x.rid, c) :: u.released }) := by
  show fixed g ((_ <$> up ((Aid.showSeed x c).serve u)) >>= _) = _
  simp only [Aid.serve, h]; rfl
theorem aid_dither (h : u.sown.lookup x = some (seeds g x)) (salt c) : rights g (aid (.dither x salt c)) (z, u) = .pure (base g (.dither (seeds g x c) x.rid salt x.i c), z, u) := by
  show fixed g ((_ <$> up ((Aid.dither x salt c).under false u)) >>= _) = _
  simp only [Aid.under, h, Bool.false_eq_true, if_false]; rfl
theorem aid_bind (c) : ∃ y u', rights g (aid (.bindSeed x c)) (z, u) = .pure (y, z, u') ∧ (u' = u ∨ u'.sown = u.sown ++ [(x, seeds g x)]) ∧ Grown g u u' := by
  by_cases fr : u.Free x ∧ x.i ∉ u.fallen
  · refine ⟨base g (.bindSeed (seeds g x c) x.nonce x.i c), { u with sown := u.sown ++ [(x, seeds g x)] }, ?_, .inr rfl, ⟨rfl, rfl, List.Subset.refl _, fun _ => .inl⟩⟩
    show fixed g ((_ <$> up ((Aid.bindSeed x c).under false u)) >>= _) = _
    simp only [Aid.under]; rw [if_neg (by simp [fr])]; rfl
  · refine ⟨0, u, ?_, .inl rfl, .refl u⟩
    show fixed g ((_ <$> up ((Aid.bindSeed x c).under false u)) >>= _) = _
    simp only [Aid.under, Aid.serve]; rw [if_pos (.inr fr), if_neg fr]; rfl
theorem each_shelf {n : ℕ} {p : Fin n → Calls G α} {a : Fin n → α} {P : Shelf G → Prop}
    (h : ∀ c (u : Shelf G), P u → ∃ u', rights g (p c) (z, u) = .pure (a c, z, u') ∧ P u') (e : P u) :
    ∃ u', rights g (each n p) (z, u) = .pure (a, z, u') ∧ P u' := by
  induction n generalizing u with
  | zero => exact ⟨u, congrArg (fun v => PMF.pure (v, z, u)) (funext fun j => j.elim0), e⟩
  | succ k ih =>
    obtain ⟨u₁, r₁, e₁⟩ := h 0 u e
    obtain ⟨u₂, r₂, e₂⟩ := ih (fun c => h c.succ) e₁
    exact ⟨u₂, (rights_then _ r₁).trans ((rights_then _ r₂).trans (congrArg (fun v => PMF.pure (v, z, u₂)) (Fin.cons_self_tail a))), e₂⟩
theorem acts_tagged {b : Books D} (_ : b.vault.keys = K) (S : Face G) (y σ) :
    acts g (tagged j v S y) b σ = .pure ((tagsOn D g K j v S y, { b with
      said := ((v, j), y) :: b.said, made := (if j ∈ S.echo then (List.finRange G.n).map fun k => (j, k, v, D.wire.said S j (y.entry k)) else []) ++ b.made }), σ) := by
  unfold tagged tagsOn
  refine (acts_then _ (acts_get ..)).trans ?_
  split_ifs
  · refine (acts_then _ (acts_lift _ (rights_each (v := fun k => echo g K j k v (D.wire.said S j (y.entry k))) fun k => ?_))).trans ((acts_then _ (acts_set ..)).trans (acts_pure ..))
    exact rights_cell ..
  · exact (acts_then _ (acts_pure ..)).trans ((acts_then _ (acts_set ..)).trans (acts_pure ..))
theorem bytes_eq {a b : Proc G} {k y s s' τ τ'} (e₁ : a.t = b.t) (e₂ : a.past = b.past) (e₃ : k = j) (e₄ : τ = τ')
    (e : ∀ c : Fin 64, (y.seeds c).isSome → s c = s' c) : a.bytes j D y s τ = b.bytes k D y s' τ' := by
  have : (fun c : Fin 64 => (y.seeds c).map fun _ => s c) = fun c : Fin 64 => (y.seeds c).map fun _ => s' c := funext fun c => by
    rcases hc : y.seeds c with _ | d
    exacts [rfl, congrArg some (e c (by rw [hc]; rfl))]
  unfold Proc.bytes
  rw [e₁, e₂, e₃, e₄, this]
theorem tagAt.across {r₁ k y} {a b : Memory G} (h : tagAt z r₁ a k y) (e : scriptOf a = scriptOf b) (e' : (a.phases 0).isSome ↔ (b.phases 0).isSome) :
    tagAt z r₁ b k y := by
  unfold tagAt scriptOf at *
  cases ha : a.phases 0 <;> cases hb : b.phases 0 <;> cases ha' : a.batch <;> cases hb' : b.batch <;> simp_all
/-- Before the commit point a message reads streams within the task alone. -/
theorem early_near {recs : Shares G} (ad : Admits x.i (mine recs x.i) t) (s : Sent D g K recs t x H) (ne : H ≠ []) (early : (batchAt D g K recs t x H).2.phases 0 = none)
    {κ} (near : ∀ k ∈ t.parties, κ k = streams g K x.i x.rid k) : ∃ a ∈ (batchAt D g K recs t x H).2.batch, ∃ y ∈ a.log.head?,
      msgAt D g K recs t x H = y.1.body ⟨κ, a.own.received, if x.i ∈ t.rounders then nth (dithers g x ((H.map Prod.fst).getLastD {}).sid) else 0⟩ := by
  obtain ⟨a, ba, y, hy, body⟩ := early_body ad s ne early
  have nr : Light.Near t ⟨streams g K x.i x.rid, a.own.received, if x.i ∈ t.rounders then nth (dithers g x ((H.map Prod.fst).getLastD {}).sid) else 0⟩
      ⟨κ, a.own.received, if x.i ∈ t.rounders then nth (dithers g x ((H.map Prod.fst).getLastD {}).sid) else 0⟩ := by
    obtain ⟨S, key, n, -, -, rfl, -⟩ := after_batched ad.2.1
    exact ⟨fun k mk => (near k (by simpa [Light.seats, Task.receivers] using mk)).symm, rfl, rfl⟩
  refine ⟨a, ba, y, hy, body.trans ?_⟩
  obtain _ | ⟨e, H⟩ := H
  · exact (ne rfl).elim
  obtain ⟨a₀, hb, -, -, fine, -⟩ := (s.tail ad).fine ad
  obtain ⟨-, w₂⟩ := (s.tail ad).waits ad
  have q := s.plain ad
  have h0 : (batchAt D g K recs t x H).2.phases 0 = none := Option.not_isSome_iff_eq_none.1 fun c => by
    have := ((s.tail ad).stage ad).1.1 c; have n := mt (s.stage ad).1.2 (by rw [early]; nofun)
    simp only [List.length_cons] at n; omega
  obtain ⟨k, ⟨s₀, y₀⟩, w, hd⟩ := w₂ h0 a₀ hb
  obtain ⟨bd, sn⟩ := s
  rw [batch_cons q] at sn ba early
  have own : s₀.lists → entries s₀ e.1 e.2 a₀.party = y₀.entry a₀.party := by_contra fun n => by
    rw [calm, before_word hb h0 q (took_fail w hd n)] at sn; cases sn
  obtain ⟨dn, nd⟩ := before_eval (D := D) (o := ora g) (κ := streams g K x.i x.rid) (τ := fun _ _ => 0) (ok := fun _ _ _ => true) (i := x.i) (l := mine recs x.i)
    (c := coinsAt g t x H e.1) (tags := 0) hb h0 q (took_pass w hd own)
  have lc : Light.Local t (k e.1 (entries s₀ e.1 e.2)) := (fine h0).2.2.2 k w e.1 _
  generalize k e.1 (entries s₀ e.1 e.2) = p at dn nd lc
  cases p with
  | done k' =>
    obtain ⟨S, key, n, S', n', bt, at'⟩ := after_batched ad.2.1
    obtain ⟨_, hb', -, task, -⟩ := (Sent.tail ad ⟨bd, by rw [batch_cons q]; exact sn⟩ : Sent D g K recs t x H).fine ad
    cases hb.symm.trans hb'
    rw [calm, dn k' rfl, commit_eval (by rw [Transcript.after_t]; exact (congrArg _ task).trans at')] at early
    simp at early
  | send s₁ k₁ =>
    obtain ⟨tg, v⟩ := nd nofun
    rw [calm, v] at ba; cases ba; cases hy
    exact lc.1 _ _ nr
  | fail => obtain ⟨tg, v⟩ := nd nofun; rw [calm, v] at sn; cases sn
  | ask z _ => exact z.elim
end
namespace Both
theorem Wide.all (h : w.Wide m N E) {k u} (a : w.At j t x u H) (f : (w.B.failed.lookup (x.rid, k)).isSome) (hk : k ∉ G.corrupt) :
    (w.B.failed.lookup (x.rid, j)).isSome := by
  obtain ⟨κ, e⟩ := Option.isSome_iff_exists.1 f
  obtain ⟨t', n', rec, -, -, mk, wh, -⟩ := h.failed _ _ _ e
  obtain ⟨n, -, rec', -⟩ := a.2.2.2.named
  cases Heard.Apart.eq h.apart rec rec'
  obtain ⟨f', e'⟩ := Option.isSome_iff_exists.1 (wh k (mem_sdiff.2 ⟨mk, hk⟩))
  obtain ⟨t', x', v', H', a', er, -, -, -, -, -, -, -, -, -, all⟩ := h.fail _ _ _ hk e'
  obtain ⟨rfl, -⟩ := a'.2.2.2.rid h.apart a.2.2.2 er
  exact all wh j (mem_sdiff.2 ⟨a.2.2.1.2.2.1, a.2.1⟩)
theorem At.admitted (a : w.At j t x v H) : Admits x.i (mine w.S.recs x.i) t := a.1.symm ▸ a.2.2.1
theorem Wide.heard (h : w.Wide m N E) {e root} (a : w.At j t x v (e :: H)) (ps : w.Passed j t x v (e :: H)) (nf : w.B.failed.lookup (x.rid, j) = none)
    (rt : w.B.roots.lookup x.rid = some (t, root)) : Heard' w.z (firstReply root x.rid) (w.A t x H).2 x.i e.1 e.2 := by
  obtain ⟨u, list, tu, ru⟩ := a.2.2.2.tail
  obtain ⟨-, -, sn, p⟩ := ps e H rfl
  intro y my
  obtain ⟨p₁, p₂⟩ := (p u ⟨_, _, ru⟩).2 y my
  rw [a.1]
  refine ⟨p₁, fun k mk hk => ?_⟩
  have md := p₂ k mk hk
  obtain ⟨b, s, eb⟩ := h.tags.said _ _ _ _ md
  rcases h.tags.true _ _ _ hk s with ⟨t', x', H', a', -, sn', -, tg⟩ | ⟨v₀, t', x', th, H', _, ts, msg, X, bg, -, ld, -⟩
  swap; · exact (Led.ne_tied h.apart bg.2.2.2.2.2.2 ld tu).elim
  obtain ⟨rfl, er, -, eH⟩ := a'.2.2.2.across h.apart tu
  obtain ⟨root', rt', tg⟩ := tg (Option.not_isSome_iff_eq_none.1 fun c => by
    have := h.all a (er ▸ c) hk; rw [nf] at this; cases this) (h.tags.echo _ _ _ _ md _ _ _ a')
  rw [er] at rt' tg
  cases rt.symm.trans rt'
  refine ⟨b, tg.across (script_eq a.admitted a'.admitted eH (.inl sn) (.inl sn')) ?_, eb.symm.trans (back_said ..)⟩
  have len : H'.length = H.length := by simpa using congrArg List.length eH
  rw [(Core.Sent.stage a'.admitted sn').1, (Core.Sent.stage a.admitted sn).1, len]
/-- The run of message. -/
theorem Wide.message (hG : G.Ok) (sd : Sound w.g) (h : w.Wide m N E) (e : E v j) (fj : w.B.formed.lookup (.view, v, j) = some f)
    (a : w.At j t x v H) (o : w.B.Whole .view v (taggers t (H.length + 1))) : ∃ base z u q,
    (∀ d l pads, acts w.g (message j f) { shell w.B d l with pads := pads } (w.z, w.u) =
      .pure (((w.msg t x H, q), { shell w.B d l with pads := pads, base := base }), z, u)) ∧ w.Fed j t x H base z ∧
    (u = w.u ∨ u.sown = w.u.sown ++ [(x, seeds w.g x)]) ∧ Grown w.g w.u u ∧ ∀ c d, (w.msg t x H).seeds c = some d → q.isSome := by
  have A := h.apart
  obtain ⟨t₀, x₀, r, H₀, a₀, ps, kn, sn, mj, -, ft, fx, -, fp, sh, -, -, -, tip⟩ := h.view v j f a.2.1 fj
  obtain ⟨rfl, rfl, rfl⟩ := At.same A a a₀
  obtain ⟨-, early, tip⟩ := tip o e
  have ad := a.admitted
  have er : f.1.rid = x.rid := by rw [← fx]; rfl
  have hr : f.1.past.headD {} = r := by rw [fp]; rfl
  have reg (c : x.i ∈ t.rounders) : w.u.sown.lookup x = some (seeds w.g x) := by
    obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (kn.2 c)
    rw [u, ← (h.static.sown _ (lookup_mem u)).1]
  rcases nf : w.B.failed.lookup (x.rid, j) with _ | κ
  swap
  · refine ⟨w.B.base, w.z, w.u, some none, fun d l pads => ?_, .inl ⟨by rw [nf]; rfl, rfl, rfl⟩, .inl rfl, .refl _, fun _ _ _ => rfl⟩
    have ph : (w.A t x ((r, f.2.1) :: H₀)).2.phases 0 = none := Option.not_isSome_iff_eq_none.1 fun c => by
      have := (Core.Sent.stage ad sn).1.1 c; have := early (by rw [nf]; rfl); omega
    obtain ⟨t₁, n₁, r₁, -, -, -, -, nr⟩ := h.failed _ _ _ nf
    obtain ⟨n₂, -, r₂, -⟩ := a.2.2.2.named
    obtain rfl : t = t₁ := (Hashed.rid.inj (A.eq r₂ r₁)).1
    obtain ⟨b, hb, y, hy, body⟩ := early_near ad sn (List.cons_ne_nil _ _) ph (κ := κ) (a.1.symm ▸ nr)
    obtain ⟨u, -⟩ | ⟨b₁, b', u₁, u₂, lk, rc⟩ := sh.batch
    · rw [u] at hb; cases hb
    cases u₁.symm.trans hb
    obtain ⟨y', hy', ey⟩ : ∃ y', b'.log.head? = some y' ∧ y'.1 = y.1 := by
      have := lk.head; rw [show b.log.head? = some y from hy] at this; exact Option.map_eq_some_iff.1 this
    unfold OnBytes.message
    refine (acts_then _ (acts_get ..)).trans ?_
    simp only [er, nf]
    refine (acts_then _ (acts_lift (a := if x.i ∈ t.rounders then nth (dithers w.g x ((((r, f.2.1) :: H₀).map Prod.fst).getLastD {}).sid) else 0) (σ' := (w.z, w.u)) _ ?_)).trans ?_
    · rw [ft, fx, fp, ← a.1]; split_ifs with c
      · exact rights_map _ (rights_each fun k => rights_map _ (aid_dither (reg c) ..))
      · exact rights_pure ..
    · rw [u₂, Option.elim_some, hy', Option.elim_some, ey, rc]
      exact congrArg (fun y => PMF.pure (((y, _), _), _)) body.symm
  obtain ⟨p, bp⟩ := Option.isSome_iff_exists.1 ((h.dealt _).1 kn.1)
  rw [a.1] at bp
  obtain ⟨root, rt, rd, mi, -⟩ := tip nf p bp
  have tb : Tabled w.g w.u w.z t root x.rid := (h.roots _ _ _ rt).2.2.2.2.2.1
  have hd := h.heard a ps nf rt
  have q := (ps _ _ rfl).2.1
  have hi : x.i ∉ G.corrupt := a.1.symm ▸ a.2.1
  rcases ld : p.load with _ | c
  · obtain ⟨y₀, u₁, r₁, su, gr⟩ := aid_bind (g := w.g) (z := w.z) (u := w.u) (x := x) 0
    obtain ⟨z', fd, pl, tbl, tg, sty⟩ := game_feed (u := u₁) hG sd h.static.good h.static.keep ad hi mi.1 sn q hd (fun T mT a b l => tb T mT a b (gr.lists.1 l)) fun c => by
      rcases su with rfl | su
      · exact reg c
      · rw [su, List.lookup_append, reg c]; rfl
    simp only [ld] at fd
    obtain ⟨mvr, mv, ln, mi'⟩ := fd
    let dr := p.drawn.getD (x, ((((r, f.2.1) :: H₀).map Prod.fst).getLastD {}).sid)
    let p' : Base G := { p with load := if w.z.2.runs.length < z'.2.runs.length then some w.z.2.runs.length else none, drawn := some dr }
    refine ⟨((x.rid, j), p') :: w.B.base, z', u₁, some (some dr), fun d l pads => ?_, .inr ⟨nf, p, p', root, some p.no, bp, rt, fun k => ?_, rfl, rd, .inr rfl,
      ld ▸ mv, pl, tbl, ?_, ⟨mi' _, sty ld⟩, a.1 ▸ tg⟩, su, gr, fun _ _ _ => rfl⟩
    · unfold OnBytes.message
      refine (acts_then _ (acts_get ..)).trans ?_
      rw [fx, hr]
      simp only [er, nf, bp, ld, fp]
      refine (acts_then _ (acts_lift _ r₁)).trans ?_
      refine (acts_then _ (acts_lift (a := (w.z.2.runs.length, (w.A t x ((r, f.2.1) :: H₀)).1.1, z'.2.runs.length)) (σ' := (z', u₁)) _ ?_)).trans ?_
      · exact (rights_then _ rights_lateRuns).trans ((rights_then _ mvr).trans ((rights_then _ rights_lateRuns).trans (rights_pure ..)))
      obtain ⟨b, hb⟩ := sn
      rw [show (w.A t x ((r, f.2.1) :: H₀)).1.1 = .sent b from hb]
      exact (acts_then _ (acts_modify ..)).trans ((acts_pure ..).trans (by rw [show w.msg t x ((r, f.2.1) :: H₀) = b from congrArg bodyOf hb]; rfl))
    · split_ifs with c
      exacts [c ▸ lookup_at, lookup_ne c]
    · simp only [p']; split_ifs with c
      exacts [.inr ⟨rfl, c⟩, .inl ld.symm]
  obtain ⟨z', fd, pl, tbl, tg, -⟩ := game_feed (u := w.u) hG sd h.static.good h.static.keep ad hi mi.1 sn q hd tb reg
  simp only [ld] at fd
  obtain ⟨mvr, mv, ln, mi'⟩ := fd
  refine ⟨w.B.base, z', w.u, none, fun d l pads => ?_, .inr ⟨nf, p, p, root, none, bp, rt, fun k => ?_, rfl, rd, .inl rfl,
    ld ▸ mv, pl, tbl, .inl rfl, ⟨mi', fun _ => batch_stays ad (Core.Sent.tail ad sn) q (mi.1.loaded ld) ▸ (mi.2 (mi.1.loaded ld)).kept (mv.early _ nofun) mv.tables⟩,
    a.1 ▸ tg⟩, .inl rfl, .refl _, fun c' d s => ?_⟩
  · unfold OnBytes.message
    refine (acts_then _ (acts_get ..)).trans ?_
    rw [hr]
    simp only [er, nf, bp, ld]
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
theorem Wide.feed (hG : G.Ok) (sd : Sound w.g) (h : w.Wide m N E) (e : E v j) (fj : w.B.formed.lookup (.view, v, j) = some f)
    (a : w.At j t x v H) (o : w.B.Whole .view v (taggers t (H.length + 1))) : ∃ said made base z u,
    (∀ d l pads, acts w.g (plain j f) { shell w.B d l with pads := pads } (w.z, w.u) = .pure ((bytesAt D w.g w.K w.S.recs t x H v,
      { shell w.B d l with pads := pads, said := said, made := made, base := base }), z, u)) ∧
    Wide { w with B := { w.B with said := said, made := made, base := base }, z := z, u := u } m N (fun v' k => E v' k ∧ (v', k) ≠ (v, j)) ∧
    ∀ c, c ≠ (v, j) → said.lookup c = w.B.said.lookup c := by
  obtain ⟨base, z, u₁, q, ms, fd, su, gr, hq⟩ := h.message hG sd e fj a o
  obtain ⟨t₀, x₀, r, H₀, a₀, -, kn, sn, -, -, ft, fx, fv, fp, sh, -⟩ := h.view v j f a.2.1 fj
  obtain ⟨rfl, rfl, rfl⟩ := At.same h.apart a a₀
  let y := w.msg t x ((r, f.2.1) :: H₀)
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
  obtain ⟨u, sd', eu, gu⟩ := each_shelf (g := w.g) (z := z) (u := u₁) (P := fun u' => u'.sown = u₁.sown ∧ Grown w.g w.u u') (a := fun c : Fin 64 => if (y.seeds c).isSome then seeds w.g x c else 0)
    (p := fun c : Fin 64 => match y.seeds c, q with
      | some d, some (some o) => do aid (.setDither o.1 o.2 c d); aid (.showSeed x c)
      | some _, some none => aid (.showSeed x c)
      | _, _ => pure 0) (fun c u' ⟨eu, gu⟩ => by
    rcases hc : y.seeds c with _ | d
    · exact ⟨u', rights_pure .., eu, gu⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (sw x (kn.2 (seeds_shown a.admitted sn hc).1))
    have es : s = seeds w.g x := (ok _ (lookup_mem hs)).1
    rw [← eu, es] at hs
    rcases q with _ | _ | o
    · cases hq _ _ hc
    · exact ⟨_, aid_show hs c, eu, { gu with }⟩
    · exact ⟨_, (rights_then (σ' := (z, u')) _ rfl).trans (aid_show hs c), eu, { gu with }⟩) ⟨rfl, gr⟩
  have ec : faceOf f.1.memory 0 = faceOf (w.A t x ((r, f.2.1) :: H₀)).2 0 := sh.face 0
  refine ⟨_, _, base, z, u, fun d l pads => ?_, h.after (y := y) (by rw [eu]; exact sw) e fj a o rfl (by rw [← face_echo₀]) (eu ▸ ok) fd gu, fun c n => lookup_ne n⟩
  unfold plain
  refine (acts_then _ (ms d l pads)).trans ?_
  dsimp only
  refine (acts_then _ (acts_tagged (K := w.K) (by exact h.static.shown) ..)).trans ?_
  rw [fx]
  refine (acts_then _ (acts_lift _ sd')).trans ((acts_pure ..).trans ?_)
  rw [fv, ec]
  refine congrArg (fun b => PMF.pure ((b, _), _)) ?_
  exact bytes_eq ft fp a.1 (by rw [a.1]) fun c hc => if_pos hc
theorem Wide.congr {E' : Dig → Party G → Prop} (h : w.Wide m N E) (e : ∀ v k, E v k ↔ E' v k) : w.Wide m N E' := by
  rwa [← show E = E' from funext₂ fun v k => propext (e v k)]
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
