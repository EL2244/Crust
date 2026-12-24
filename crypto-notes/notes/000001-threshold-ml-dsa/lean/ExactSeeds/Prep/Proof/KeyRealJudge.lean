import ExactSeeds.Prep.Proof.KeyRealPlay
import ExactSeeds.Prep.Proof.RealJudge
/-! # Key generation: open places and verdicts before a spoil -/
noncomputable section
namespace ExactSeeds.Prep.Key.Sim
open Classical Finset Function KeyBatch
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known pick User Adv Both Hash user adversary func)
open Prep.Proof.Sim (Tame mean_pi_split pi_mem pi_unif pick_plus known_pick pick_pick streams_eq values_hand note_self put_cases)
open ExactSeeds.Proof.Batch (leaves_any mean_kernel)
open scoped BigOperators ENNReal

variable {G : Setting} [G.Chosen] {c g : ℕ} {K : Key.Link G c g} {X : G.Profile} {L : Key.Reading G} {A : Rho → Mat}
  {M : G.Program → G.Matching}
  {t : St G c g} {rid : G.Dg} {y : Page G c g} {R : G.Record} {book : Book G c g} {b : G.Func}
open Prep.Proof.Sim (run_later run_early showing_eq)
open ExactSeeds.Proof.KeyBatch (earlyBy rhoOf keyBy least least_true early_eq opened_eq key_eq)
theorem pub_run {P : G.Program} (hp : Generates K L A P) (hs : P.Shape X) {h : G.Hand} (x e r) (w : Run c g) (κ) (hv : P.Values h)
    (ea : w.expandA = A) (tr : ∀ F, w.True F) (hb : h.t G.plus = K.build P (known h.t) w.ξ κ) (ties : K.Ties P (known h.t) e r w.early)
    (late : P.span ≤ r) : P.pub (P.run h x e r) = fun p => if ∃ how, P.Opens p how then K.read P w.opened p else 0 := funext fun p => by
  have a := (tamed hp).roles p
  unfold Setting.Program.pub
  split
  next S φ how q =>
    have f : P.Formed p := by simp only [Setting.Program.Formed, q]
    have one : 1 ≤ P.round p := by have := (hs.places p).1; rw [Setting.Program.Fitted, q] at this; exact this.1
    have top := (hs.places p).2
    obtain ⟨ρ, e'⟩ : ∃ ρ, P.round p = ρ + 1 := ⟨P.round p - 1, by omega⟩
    rw [if_pos ⟨how, S, φ, q⟩, run_later h x e e'.le (by omega)]
    exact ((if_pos e').trans (if_pos f)).trans ((hp.values h x e ρ w κ hv ea tr hb).1
      (hp.stay _ _ _ _ _ _ (by omega) (fun _ _ => rfl) ties) p how ⟨S, φ, q⟩ e'.le)
  next q => exact (hp.alone.1 _ _ _ _ _ _ q).elim
  next q => rw [q] at a; exact a.elim
  next n _ _ => exact (if_neg fun ⟨how, S, φ, q⟩ => n S φ how q).symm
theorem pub_before (P : G.Program) (r e) : P.pub (P.before r e) = P.before r (P.pub e) := funext fun p => by
  unfold Setting.Program.pub Setting.Program.before
  dsimp only
  split <;> first | rfl | exact (ite_self _).symm
/-- The openings of a page, with seed and `t`. -/
theorem opened_page {z : Rho × Pair} {ξ} (seen : y.seen = some (z.1, Common.image (A z.1) z.2)) (h : Gave y.o z ξ) : (least A ξ).opened =
    ⟨y.o, (y.seen.map (·.1)).getD 0, if y.o.Full then y.seen.map (·.2) else none⟩ ∧
    (least A ξ).key = (y.o.gives z.2).map sharings ∧ (least A ξ).rho = z.1 := by
  refine ⟨?_, (key_eq (least_true A ξ)).trans (congrArg _ h.2.2), h.2.1⟩
  rw [opened_eq (least_true A ξ), show (least A ξ).ξ = ξ from rfl, h.1, h.2.1, h.2.2, seen, Early.close, Early.gives]
  split_ifs <;> rfl

variable (hg : Given K X L A M) (h : At K X A t book b rid y R)
include hg h
omit hg in
/-- The true run of a page. -/
theorem true_run {hid} (hh : hid ∈ (Subgaussian.pi (t.coord K)).support) : let τ := pick (hid rid) (t.s.streams y.R.req.prog rid)
    ∃ ξ κ, ((truly y.R R).hand τ).t G.plus = K.build y.R.req.prog (known ((truly y.R R).hand τ).t) (least A ξ).ξ κ ∧
      K.Ties y.R.req.prog (known ((truly y.R R).hand τ).t) y.R.named y.R.stage (least A ξ).early = y.Ties K t.s rid ∧
      (least A ξ).early = y.o ∧ (y.a = none → ∀ k ∈ t.v rid, Gave y.o k ξ) := by
  intro τ
  obtain ⟨-, ξ, κ, a, e, o⟩ := page_from h.inv h.page h.record hh
  have e' : (least A ξ).early = y.o := (early_eq (least_true A ξ)).trans e
  rw [show known ((truly y.R R).hand τ).t = known (t.s.streams y.R.req.prog rid) from known_pick ..]
  exact ⟨ξ, κ, (pick_plus ..).trans a, by rw [e']; rfl, e', o⟩
theorem fits_show (s : Settled K t.s rid y) (ha : y.a = none) (places) :
    Fits K X L A M t (.show rid places) (unspoiled K M b rid (.show rid places) y >>= tail K b book rid) := fun F F' hF T => by
  let due (p : G.Place) : Prop := p ∈ places ∧ y.R.req.prog.round p ≤ y.R.stage + 1 ∧ ∃ j, (y.R.priv j).isSome
  have answer {t' : St G c g} {w} (h' : At K X A t' book b rid { y with seen := w } R) (e : t'.s = t.s) (ok : t'.v rid ≠ none ∨
      ∀ p how, due p → y.R.req.prog.Opens p how → y.R.req.prog.round p < K.seed y.R.req.prog) :
      t'.mean K (fun s => mean (lawWith G.oracle.answer (adversary M (.show rid places) s) T) fun r => F (r.1.1, r.1.2, r.2)) =
      mean (lawWith (below L A M) (tail K b book rid ((fun p => if due p then Page.values K { y with seen := w } p else 0 : G.Replies),
        { y with seen := w })) ((t'.s, t'.v), T)) fun r => F' (r.1.1, r.1.2, r.2) := by
    refine Eq.trans (mean_congr' rfl fun hid hh => ?_) (h'.rest_tail (e ▸ s) hF T _)
    simp only [adversary, mean_lawWith_pure, (h'.dressed hid).1, (h'.dressed hid).2]
    congr 2
    funext p
    obtain ⟨ξ, κ, hb, ties, early, gave⟩ := true_run h' hh
    obtain ⟨hp, -⟩ := h'.plain hg
    have some' : (∃ j x, R.priv j = some x) ↔ ∃ j, (y.R.priv j).isSome :=
      exists_congr fun j => by rw [← Option.isSome_iff_exists, h.ok.priv]
    have loose : ¬ y.R.req.prog.Loose p := fun ⟨S, φ, w, l⟩ => by have := (tamed hp).roles p; rw [l] at this; exact this
    by_cases u : due p ∧ ∃ how, y.R.req.prog.Opens p how
    · obtain ⟨u, how, o⟩ := u
      rw [dif_pos ⟨h.joined.2, u.1, u.2.1, .inr ⟨how, o⟩, some'.2 u.2.2⟩, if_pos u, Page.values, if_pos ⟨how, o⟩]
      refine ((hp.values _ _ _ _ (least A ξ) κ (h'.values _).1 rfl (least_true A ξ) hb).1 (ties ▸ e ▸ s.1 ha) p how o u.2.1).trans ?_
      cases v : t'.v rid with
      | some z => rw [(opened_page (y := { y with seen := w }) ((h'.ok.seen ha).trans (by rw [v]; rfl)) (gave ha z v)).1]
      | none =>
        rw [show (least A ξ).opened = ⟨y.o, (least A ξ).rho, (least A ξ).opened.t⟩ by rw [← show _ = y.o from early]; rfl]
        exact hp.early _ _ _ _ _ p ((ok.resolve_left (not_not.2 v)) p how u o)
    · rw [dif_neg fun z => u ⟨⟨z.2.1, z.2.2.1, some'.1 z.2.2.2.2⟩, z.2.2.2.1.resolve_left loose⟩]
      split_ifs with z
      exacts [(if_neg fun o => u ⟨z, o⟩).symm, rfl]
  simp only [unspoiled]
  split_ifs with u
  · rw [bind_assoc]
    exact h.step_ask ha _ T _ _ fun t' z h' e v => answer h' e (.inl (by rw [v]; nofun))
  · exact answer h rfl (.inr fun p how a o => not_le.1 fun n => u ⟨p, how, a, o, n⟩)
omit hg in
theorem judge_fail (s : Settled K t.s rid y) {i n r o} (hs : t.s.stand i n = .going rid r)
    (real : ∀ hid ∈ (Subgaussian.pi (t.coord K)).support, adversary M (.judge i n o) (t.dress hid) =
      pure ((), { t.dress hid with stand := Setting.put t.s.stand i n .over })) :
    Fits K X L A M t (.judge i n o) (call (R := Ask.Ans) (.judge i n none) >>= fun _ => tail K b book rid ((), y)) := fun F F' hF T => by
  have mv := h.inv.over i n
  rw [mean_call_pure (a := ((), { t.s with stand := Setting.put t.s.stand i n .over }, t.v)) _ _ _ (by simp only [generating, hs])]
  refine Eq.trans ?_ ((h.side mv rfl rfl).rest_tail s hF T _ :)
  exact mean_congr' mv.2.1 fun hid hh => by rw [real hid hh, mean_lawWith_pure]; rfl
omit hg in
theorem real_fail {i n r d e got z} (hs : t.s.stand i n = .going rid r) (hid)
    (no : ∀ x, R.priv i = some x → ¬ ((truly y.R R).Allows (pick (hid rid) (t.s.streams y.R.req.prog rid)) x e ∧
      R.first.elim (t.s.made d = none) fun a => a.1 = d)) : adversary M (.judge i n (some (d, e, got, z))) (t.dress hid) =
      pure ((), { t.dress hid with stand := Setting.put t.s.stand i n .over }) := by
  simp only [adversary, show (t.dress hid).stand i n = .going rid r from hs, (h.dressed hid).1, (h.dressed hid).2]
  cases px : R.priv i with
  | none => simp only [show (truly y.R R).priv i = none from px]; rfl
  | some x =>
    simp only [show (truly y.R R).priv i = some x from px]
    rw [if_neg fun a => no x px ⟨a.1, h.ok.first ▸ a.2⟩]; rfl
theorem fits_failed (s : Settled K t.s rid y) {i n r} (o) (m : o = none ∨ y.a ≠ none) (hs : t.s.stand i n = .going rid r)
    (bs : b.stand i n = .going rid r) : Fits K X L A M t (.judge i n o) (onPage M b rid (.judge i n o) y >>= tail K b book rid) := by
  have r₂ : (mix b rid y).stand i n = .going rid r := bs
  have close (sim : adversary M (.judge i n o) (mix b rid y) = pure ((), { mix b rid y with stand := Setting.put b.stand i n .over }))
      (real : ∀ hid ∈ (Subgaussian.pi (t.coord K)).support, adversary M (.judge i n o) (t.dress hid) =
        pure ((), { t.dress hid with stand := Setting.put t.s.stand i n .over })) : Fits K X L A M t (.judge i n o) (onPage M b rid (.judge i n o) y >>= tail K b book rid) := by
    rw [onPage_pure sim]
    simp only [hand, h.mixed.1, Option.getD_some]
    exact judge_fail h s hs real
  rcases o with _ | ⟨d, e, got, z⟩
  · exact close (by simp only [adversary, r₂]; rfl) fun hid _ => by
      simp only [adversary, show (t.dress hid).stand i n = .going rid r from hs]; rfl
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (m.resolve_left nofun)
  obtain ⟨-, ξ, κ, ea, eo⟩ := h.ok.mended a ha
  have never {S : G.Record} (e₁ : S = { y.R with las := S.las, priv := S.priv }) (V : y.R.req.prog.Values (S.hand (pick a (t.s.streams y.R.req.prog rid))))
      (x) : ¬ S.Allows (pick a (t.s.streams y.R.req.prog rid)) x e := fun al => by
    rw [e₁] at al V
    have := (((h.plain hg).1.values _ _ y.R.named y.R.stage (least A ξ) κ V rfl (least_true A ξ)
      ((pick_plus ..).trans (ea.trans (by rw [← known_pick a]; rfl)))).2 ((Setting.Program.depth_le_span _).trans al.2.1)).1.1 al.2.2.2.2.2.2.1
    rw [(early_eq (least_true A ξ)).trans eo] at this
    exact (s.2 (by simp [ha])).elim al.1 fun u => u (by rw [Page.Ties, ← known_pick a]; exact this)
  refine close ?_ fun hid hh => real_fail h hs hid fun x _ u => never (S := truly y.R R) rfl (h.values _).1 x
    ((page_from h.inv h.page h.record hh).1 a ha ▸ u.1)
  simp only [adversary, r₂, h.mixed.1, h.mixed.2, ha, Option.getD_some]
  cases y.R.priv i with
  | none => rfl
  | some x => dsimp only; rw [if_neg fun u => never (S := y.R) rfl (h.values _).2 x u.1]; rfl
/-- After the last round and the draw, the test of the simulator is that of the functionality. -/
theorem allows_iff (ha : y.a = none) (ties : y.Ties K t.s rid) (late : y.R.req.prog.span ≤ y.R.stage) {z} (v : t.v rid = some z)
    {hid} (hh : hid ∈ (Subgaussian.pi (t.coord K)).support) (x) : let τ := pick (hid rid) (t.s.streams y.R.req.prog rid)
    y.R.req.prog.pub ((truly y.R R).run τ x) = y.values K ∧
    (y.o.Full → L.shows y.R.req.prog (y.values K) = (z.1, Common.image (A z.1) z.2) ∧ ∀ s o u, y.R.req.prog.out s o = some u →
      y.R.req.prog.wire u.wire none ((truly y.R R).hand τ) ((truly y.R R).run τ x) = L.wire y.R.req.prog (sharings z.2) s o) ∧
    ∀ e, (truly y.R R).Allows τ x e ↔ ¬ y.R.spoiled ∧ y.R.req.prog.pub e = y.values K ∧ y.o.Full ∧
      (∀ j ∈ y.R.req.prog.preparers, j ∉ G.corrupt → ∀ r, 1 ≤ r → r ≤ y.R.req.prog.depth + 1 →
        ∃ e', y.R.given j r = some e' ∧ y.R.req.prog.pub (y.R.req.prog.before r e') = y.R.req.prog.before r (y.values K)) ∧
      ∀ p v, y.R.own p = some v → y.R.named p = v := by
  intro τ
  obtain ⟨ξ, κ, hb, ti, early, gave⟩ := true_run h hh
  obtain ⟨hp, hs⟩ := h.plain hg
  obtain ⟨op, key, rho⟩ := opened_page ((h.ok.seen ha).trans (by rw [v]; rfl)) (gave ha z v)
  have pub : y.R.req.prog.pub ((truly y.R R).run τ x) = y.values K :=
    (pub_run hp hs _ _ _ (least A ξ) κ (h.values τ).1 rfl (least_true A ξ) hb (ti ▸ ties) late).trans (by rw [op]; rfl)
  obtain ⟨gap, more⟩ := (hp.values _ ((truly y.R R).privs x) y.R.named y.R.stage (least A ξ) κ (h.values τ).1 rfl (least_true A ξ) hb).2
    ((Setting.Program.depth_le_span _).trans late)
  obtain ⟨test, outs⟩ := more (ti ▸ ties)
  have pub' : y.R.req.prog.pub (y.R.req.prog.run ((truly y.R R).hand τ) ((truly y.R R).privs x) y.R.named y.R.stage) = _ := pub
  simp only [pub_before _ _ (y.R.req.prog.run _ _ _ _), pub'] at test outs
  refine ⟨pub, fun full => ?_, fun e => ?_⟩
  · obtain ⟨a, w, u⟩ := outs (sharings z.2) (by rw [key, Early.gives, if_pos full]; rfl)
    rw [op, if_pos full, h.ok.seen ha, v] at w
    exact ⟨Prod.ext (a.trans rho) (Option.some.inj w), u⟩
  have own : (∀ p v, y.R.own p = some v → (truly y.R R).run τ x p = v) ↔ ∀ p v, y.R.own p = some v → y.R.named p = v :=
    forall₂_congr fun p w => imp_congr_right fun a => by
      obtain ⟨j, hj, value, q⟩ := h.ok.own p w a
      have one : 1 ≤ y.R.req.prog.round p := by have := (hs.places p).1; rw [Setting.Program.Fitted, q] at this; exact this.1
      have top := (hs.places p).2
      obtain ⟨ρ, e'⟩ : ∃ ρ, y.R.req.prog.round p = ρ + 1 := ⟨y.R.req.prog.round p - 1, by omega⟩
      rw [show (truly y.R R).run τ x p = y.R.named p from (run_later (r := ρ + 1) _ _ _ e'.le (by show _ ≤ y.R.stage; omega)).trans
        ((if_pos e').trans (if_neg (by simp only [Setting.Program.Formed, q, hj, not_not])))]
  unfold Setting.Record.Allows
  simp only [show (truly y.R R).req = y.R.req from rfl, pub_before _ _ ((truly y.R R).run τ x), pub]
  rw [← early, ← test, ← own]
  exact ⟨fun ⟨a₁, _, a₃, a₄, a₅, _, _, a₈⟩ => ⟨a₁, a₃, a₈, a₄, a₅⟩, fun ⟨a₁, a₃, a₈, a₄, a₅⟩ =>
    ⟨a₁, late, a₃, a₄, a₅, fun n j φ q => (nomatch ((tamed hp).claims n).symm.trans q), gap.2 (ti ▸ ties), a₈⟩⟩
theorem fits_judge (s : Settled K t.s rid y) (ha : y.a = none) {i n r} (d e got z) (hs : t.s.stand i n = .going rid r)
    (bm : ∀ d, b.made d = none ↔ t.s.made d = none) : Fits K X L A M t (.judge i n (some (d, e, got, z)))
      (unspoiled K M b rid (.judge i n (some (d, e, got, z))) y >>= tail K b book rid) := by
  simp only [unspoiled]
  split_ifs with late
  swap
  · rw [bind_map_left]
    exact judge_fail h s hs fun hid _ => real_fail h hs hid fun x _ u => late u.1.2.1
  intro F F' hF T
  rw [bind_assoc]
  refine h.step_ask ha _ T _ _ fun t' k h' es v => ?_
  have p := h'.ok
  have hs' := es ▸ hs
  have ties := es ▸ s.1 ha
  have one : (y.R.first.elim (b.made d = none) fun a => a.1 = d) ↔ R.first.elim (t'.s.made d = none) fun a => a.1 = d := by
    rw [h.ok.first, es]; cases R.first; exacts [bm d, Iff.rfl]
  generalize hy : ({ y with seen := some (k.1, Common.image (A k.1) k.2) } : Page G c g) = y' at h' p
  obtain ⟨eR, ea, eo⟩ : y'.R = y.R ∧ y'.a = none ∧ y'.o = y.o := hy ▸ ⟨rfl, ha, rfl⟩
  have ties' : y'.Ties K t'.s rid := hy ▸ ties
  have s' : Settled K t'.s rid y' := ⟨fun _ => ties', fun u => (u ea).elim⟩
  rw [← eR] at late one
  have al {hid} (hh : hid ∈ (Subgaussian.pi (t'.coord K)).support) := allows_iff hg h' ea ties' late v hh
  split_ifs with pass
  swap
  · rw [bind_map_left]
    refine judge_fail h' s' hs' (fun hid hh => real_fail h' hs' hid fun x px u => pass ?_) F F' hF T
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := ((al hh x).2.2 e).1 u.1
    exact ⟨p.priv i ▸ (by rw [px]; rfl), a₁, a₂, a₃, a₄, a₅, one.2 u.2⟩
  obtain ⟨px, a₁, a₂, a₃, a₄, a₅, a₆⟩ := pass
  obtain ⟨x, px⟩ := Option.isSome_iff_exists.1 ((p.priv i).trans px)
  obtain ⟨hid₀, h₀⟩ := (Subgaussian.pi (t'.coord K)).support_nonempty
  let value := L.wire R.req.prog (sharings k.2)
  let y₁ := (R.first.map (·.2)).getD z
  let R' : G.Record := { R with first := some (d, y₁) }
  let y₂ : Page G c g := { y' with R := { y'.R with first := some (d, (y'.R.first.map (·.2)).getD z) } }
  let out : G.Result := ⟨d, y'.values K, fun k o => (R.req.prog.out k o).map fun u => ⟨u.tag.map fun a => ⟨rid, a, u.wire.slot, u.knows⟩,
      (G.kind k).pts.fill ((G.kind k).slot u.wire.slot) G.plus.1 (value k o) (y₁ k o) i, none⟩⟩
  let outs (k o) := (R.req.prog.out k o).map fun u => (u.tag.map fun a => (⟨rid, a, u.wire.slot, u.knows⟩ : G.Address), value k o)
  let s₂ : G.Func := { t'.s.note rid R' with
    stand := Setting.put t'.s.stand i n (.passed out), made := update t'.s.made d (some outs)
    holds := fun j g' => t'.s.holds j g' ∨ (j = i ∧ g' = d) }
  let t₁ : St G c g := ⟨update t'.book rid (some y₂), t'.s.note rid R', t'.v⟩
  have h₁ : At K X A t₁ book b rid y₂ R' := h'.next rfl rfl (fun _ _ => rfl) rfl ⟨p.x, p.req, by simp only [y₂, R', y₁, p.first], p.las,
    p.car, p.joined, p.opened, p.own, p.priv, p.seen, p.key, p.live, fun _ => ⟨late, ea⟩, fun a u => by simp [y₂, ea] at u⟩
  have mv := h₁.inv.keep (s := s₂) rfl rfl (fun _ _ => rfl) (fun _ _ a => .inl a) h'.inv.salt h'.inv.store
    (fun _ _ _ a => (put_cases a).elim (fun a => nomatch a.2.2) (h'.inv.joining _ _ _))
    (fun _ _ _ _ a => (put_cases a).elim (fun a => nomatch a.2.2) (h₁.inv.going _ _ _ _)) h'.inv.went
  have co : t₁.coord K = t'.coord K := funext fun m => by
    by_cases u : m = rid
    · simp only [St.coord, t₁, u, update_self, h'.page]; rfl
    · exact coord_other (t' := t₁) rfl rfl (fun _ _ => rfl) u
  rw [bind_assoc, mean_call_pure (a := ((), s₂, t'.v)) _ _ _ (by
    simp only [generating, hs', h'.record, v]
    rw [if_pos ⟨p.live ea, p.req ▸ ((al h₀ x).2.1 a₃).1, one.1 a₆⟩]), pure_bind]
  refine Eq.trans ?_ ((h₁.side mv rfl rfl).rest_tail ⟨fun _ => ties', fun u => (u ea).elim⟩ hF T _ :)
  refine mean_congr' (mv.2.1.trans co) fun hid hh => ?_
  obtain ⟨pub, val, ok⟩ := al hh x
  have hp := tamed (h'.plain hg).1
  simp only [adversary, show (t'.dress hid).stand i n = .going rid _ from hs', (h'.dressed hid).1, (h'.dressed hid).2,
    show (truly y'.R R).priv i = some x from px, mean_lawWith_pure]
  rw [if_pos ⟨(ok e).2 ⟨a₁, a₂, a₃, a₄, a₅⟩, p.first ▸ one.1 a₆⟩]
  simp only [show (truly y'.R R).req = y'.R.req from rfl]
  generalize pick (hid rid) (t'.s.streams y'.R.req.prog rid) = τ at pub val
  have e₁ : (truly y'.R R).outputs τ x rid = outs := funext fun k => funext fun o => by
    simp only [Setting.Record.outputs, outs, value, show (truly y'.R R).req = y'.R.req from rfl, ← p.req]
    cases q : y'.R.req.prog.out k o
    · rfl
    · simp only [Option.map_some, (val a₃).2 _ _ _ q]
  have e₂ : (truly y'.R R).result τ x rid i d got y₁ = out := by
    simp only [Setting.Record.result, out, value, show (truly y'.R R).req = y'.R.req from rfl, showing_eq hp, pub, ← p.req]
    congr 1
    funext k o
    cases q : y'.R.req.prog.out k o
    · rfl
    · simp only [Option.map_some, (val a₃).2 _ _ _ q, hp.outputs _ _ _ q, notMem_empty, if_false]
  rw [e₁, show (truly y'.R R).first = R.first from p.first, e₂]
  refine congrArg (fun s : G.Func => F ((), { s with stand := s₂.stand, made := s₂.made, holds := s₂.holds }, T))
    (Eq.trans ?_ (dress_at (t := t') (t' := t₁) rfl rfl hid).symm)
  simp only [y₂, p.first]; rfl
end ExactSeeds.Prep.Key.Sim
