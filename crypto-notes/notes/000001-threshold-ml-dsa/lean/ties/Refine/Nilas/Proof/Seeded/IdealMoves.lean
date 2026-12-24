import Refine.Nilas.Proof.Seeded.IdealShow
/-! # Each move in the core on the ideal box, and in the reduction on the game on fresh bytes -/
noncomputable section
namespace Refine.Nilas.Seeded.Ideal
open Aeneas Aeneas.Std Common Common.Hop Rust nilas Classical Function
open Refine.Nilas.Code
variable {Y : Setting} (weak : Bool) (C : Calls Y) (g : Y.Table) (a : Rho × Mat) (ps : List Party) (U : ℕ)

structure Tie (m : ℕ) (c : Core) (dn : Desk × Names) (B : Book) (s : Code.State) : Prop where
  (matrix : c.a = a) (code : c.code = s) (lines : c.lines = B.lines) (names : dn.2 = B.shown)
  (sound : Sound C g a ps s) (booked : Booked Y B.lines s) (room : s.next + m ≤ U)
  (desk : Desked weak dn.1 B.lines s) (noted : Noted weak dn.1 B s.corrupt)
abbrev onLeft {α : Type} (K : ℕ) (p : Over α) (dn : Desk × Names) := p.serve (alone (idealHost weak K)) dn
abbrev onRight {α : Type} (p : Back Y α) (s : Code.State) := p.serve (outer (onCode C g a)) s
def Step (x : Move Y) : Prop := ∀ m c dn B s, (Move.isOffer x).toNat ≤ m → Tie weak C g a ps U m c dn B s →
  Alike (fun r r' => r.1.1 = r'.1.1 ∧ Tie weak C g a ps U (m - (Move.isOffer x).toNat) r.1.2 r.2 r'.1.2 r'.2)
    (onLeft weak (ps.length + U) (coreHost weak C g x c) dn) (onRight C g a (relay weak x B) s)

section Laws
variable {Z α β γ : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
theorem lazyT_draw_pure (b : β) (k : β → Prog Z V α) (T) : lazyT ν (.draw (.pure b) k) T = lazyT ν (k b) T := PMF.pure_bind ..
theorem lazyT_draw_bind (P : PMF γ) (f : γ → PMF β) (k : β → Prog Z V α) (T) :
    lazyT ν (.draw (P.bind f) k) T = lazyT ν (.draw P fun b => .draw (f b) k) T := PMF.bind_bind ..
end Laws
variable {weak C g a ps U}
theorem twin_step {α β : Type} {Rel : α × Desk × Names → β × Code.State → Prop} {K : ℕ} (c : Core) (x : Code.Move Y)
    {f : x.Reply × Code.State → Over α} {f' : x.Reply → Back Y β} {dn : Desk × Names}
    (h : ∀ y ∈ (onCode C g c.a x c.code).support, Alike Rel (onLeft weak K (f y) dn) (onRight C g c.a (f' y.1) y.2)) :
    Alike Rel (onLeft weak K (Prog.bind (step C g c x) f) dn) (onRight C g c.a (Prog.bind (below x) f') c.code) :=
  Twin.left (fun T => (congrArg (lazyT _ · T) (serve_bind' ..)).trans (lazyT_fixed g _ _ _ dn T)) (Twin.draw _ h)
theorem twin_point {α β : Type} {Rel : α → β × Code.State → Prop} (z : Nilas.Point Bytes Y.row.b) {p : Prog Own (fun _ => Fresh) α}
    {f : z.Ans → Back Y β} {s : Code.State} (h : Alike Rel p (onRight C g a (f (g z)) s)) :
    Alike Rel p (onRight C g a (Prog.bind (below (.point z)) f) s) :=
  Twin.right (fun T => lazyT_draw_pure (g z, s) _ T) h

theorem onRun_corrupt (ℓ : ℕ) (s : Code.State) (f : Run → Option (Said × Run)) : (onRun ℓ s f).2.corrupt = s.corrupt := by
  unfold onRun; repeat' split
  all_goals rfl
theorem plain_corrupt (x : Code.Move Y) (hx : Move.Plain x) (s : Code.State) :
    ∀ y ∈ (onCode C g a x s).support, s.corrupt ⊆ y.2.corrupt := by
  intro y hy
  cases x with
  | point z => obtain rfl := mem_fixed_pure g (x := (g z, s)) hy; exact List.Subset.refl _
  | corrupt p =>
    obtain rfl := mem_fixed_pure g hy
    split
    · exact List.subset_cons_self _ _
    · exact List.Subset.refl _
  | other p ctx M =>
    simp only [onCode, Code.host] at hy
    split at hy
    · split at hy
      · obtain ⟨rnd, hy⟩ := mem_fixed_sample g _ _ hy
        obtain rfl := mem_fixed_pure g hy
        split <;> exact List.Subset.refl _
      · obtain rfl := mem_fixed_pure g hy; exact List.Subset.refl _
    · obtain rfl := mem_fixed_pure g hy; exact List.Subset.refl _
  | finish ℓ request =>
    obtain ⟨rnd, hy⟩ := mem_fixed_sample g _ _ hy
    obtain rfl := mem_fixed_pure g hy
    rw [← onRun_corrupt ℓ s (@finish (C.X (C.O g a)) request rnd)]
    split
    · next e _ => rewrite [e]; exact List.Subset.refl _
    · exact List.Subset.refl _
  | reveal ℓ n request ctx M =>
    obtain rfl := mem_fixed_pure g hy
    rw [← onRun_corrupt ℓ s (@reveal (C.X (C.O g a)) n request ctx M)]
    split
    · next e _ => rewrite [e]; exact List.Subset.refl _
    · exact List.Subset.refl _
  | answer ℓ n request => obtain rfl := mem_fixed_pure g hy; rewrite [onRun_corrupt]; exact List.Subset.refl _
  | offer => exact hx.elim
  | «open» => exact hx.elim
  | commit => exact hx.elim
theorem Tie.plain (H : Claim) (ok : Y.Ok) (good : Good C g a ps) {m c dn B s} (t : Tie weak C g a ps U m c dn B s)
    {x : Code.Move Y} (hx : Move.Plain x) {y} (hy : y ∈ (onCode C g a x s).support) :
    Tie weak C g a ps U m { c with code := y.2 } dn B y.2 := by
  obtain ⟨h1, h2, h3, -⟩ := plain_booked C g a ps H ok good t.sound t.booked x hx y hy
  have h4 := plain_corrupt x hx s y hy
  exact ⟨t.matrix, rfl, t.lines, t.names, sound_move C g a ps H ok good x t.sound y hy, h1, h3 ▸ t.room, t.desk.same h2 h4,
    t.noted.along (.refl _) h4⟩

theorem step_stream (z : Spot) : Step weak C g a ps U (.stream z) := by
  rintro m c ⟨d, N⟩ B s - t
  obtain rfl : N = B.shown := t.names
  show Alike _ (Prog.bind (idealHost weak (ps.length + U) (.ask z) (d, B.shown)) _) (Prog.serve _ (Prog.bind _ _) s)
  simp only [idealHost, relay, fromBook]
  generalize e : List.find? _ (B.shown z.1) = o
  rcases o with _ | k
  · exact Twin.ask _ fun v => .ret ⟨rfl, t⟩
  · dsimp only
    rw [← lookup t.desk t.noted ⟨k, List.mem_of_find?_eq_some e, rfl⟩]
    cases B.set.find? _ with
    | none => exact Twin.ask _ fun v => .ret ⟨rfl, t⟩
    | some y => exact .ret ⟨rfl, t⟩

theorem passed_open {X : nilas.Ext} {ℓ request τ} {s : Code.State} (h : passed (onRun ℓ s (@«open» X request τ)).1 = true) :
    ∃ r ∈ s.runs ℓ, ∃ x, r.stage = .offer x := by
  unfold onRun at h
  split at h
  · next r hr =>
    refine ⟨r, hr, ?_⟩
    cases e : r.stage
    case offer x => exact ⟨x, rfl⟩
    all_goals
      rw [show @«open» X request τ r = some (none, r) by simp only [«open», e]] at h
      split at h <;> cases h
  · cases h
theorem step_open (H : Claim) (ok : Y.Ok) (good : Good C g a ps) (ℓ request τ) : Step weak C g a ps U (.code (.open ℓ request τ)) := by
  rintro m c dn B s - t
  obtain rfl := t.matrix
  obtain rfl := t.code
  simp only [coreHost, relay]
  refine twin_step (C := C) (g := g) c (.open ℓ request τ) fun y hy => ?_
  obtain ⟨h1, h2, h3, -, h4⟩ := open_booked C g c.a ps H ok good t.sound t.booked ℓ request τ y hy
  have hs := sound_move C g c.a ps H ok good _ t.sound y hy
  have sub : c.code.corrupt ⊆ y.2.corrupt := h4 ▸ List.Subset.refl _
  show Alike _ (.ret ((y.1, { c with code := y.2, lines := openLines g Y.T c.lines ℓ request τ y.1 }), dn)) _
  rw [t.lines]
  have same : openLines g Y.T B.lines ℓ request τ y.1 = B.lines → Tie weak C g c.a ps U m
      { c with code := y.2, lines := openLines g Y.T B.lines ℓ request τ y.1 } dn B y.2 := fun e =>
    ⟨rfl, rfl, e, t.names, hs, e ▸ h1, h3 ▸ t.room, t.desk.same h2 sub, t.noted.along (.refl _) sub⟩
  unfold openLines at same h1 ⊢
  split
  · next L S ds salt _ e1 e2 =>
    simp only [e1, e2] at same h1 ⊢
    by_cases hp : passed y.1 = true
    · simp only [if_pos hp] at h1 ⊢
      refine twin_point _ (.ret ⟨rfl, rfl, rfl, rfl, t.names, hs, h1, h3 ▸ t.room, (t.desk.kid _ fun L' hL => ?_).same h2 sub,
        t.noted.along (.modify _ _ fun _ => rfl) sub⟩)
      obtain rfl := mem_fixed_pure g hy
      split at hp
      · obtain ⟨r, hr, x, hx⟩ := passed_open hp
        obtain ⟨L'', e, -, -, -, -, k, -⟩ := t.booked.runs ℓ r hr
        cases (show B.lines[ℓ]? = some L' from hL).symm.trans e
        exact k x hx
      · cases hp
    · simp only [if_neg hp] at same ⊢
      exact .ret ⟨rfl, same trivial⟩
  · next no =>
    split
    · next e1 e2 => exact (no _ _ _ _ _ e1 e2).elim
    · split at same
      · next e1 e2 => exact (no _ _ _ _ _ e1 e2).elim
      · exact .ret ⟨rfl, same rfl⟩

theorem cap_small (ok : Y.Ok) : Y.row.cap ≤ 2 ^ 32 := by
  have : ∀ r ∈ ShortLived.rows, r.cap ≤ 2 ^ 32 := by decide
  exact this _ (List.mem_of_find?_eq_some ok)
theorem step_commit (H : Claim) (ok : Y.Ok) (good : Good C g a ps) (ℓ named) : Step weak C g a ps U (.commit ℓ named) := by
  rintro m c ⟨d, N⟩ B s - t
  obtain rfl := t.matrix
  obtain rfl := t.code
  refine Twin.right (fun T => lazyT_draw_bind (unif Dig) _ _ T) (Twin.draw (unif Dig) fun seed _ => ?_)
  refine Twin.right (fun T => lazyT_draw_bind (unif Fresh) _ _ T) ?_
  by_cases live : Live Y c.code ℓ
  · obtain ⟨r, hr, hc, x, hx, hm⟩ := id live
    obtain ⟨L, hL, lp, -, -, -, -, lk, -⟩ := t.booked.runs ℓ r hr
    have hL : B.lines[ℓ]? = some L := hL
    have valid := nonce_valid t.desk hL (lp ▸ hc) ((lk x hx).2 ▸ hm.trans_le (cap_small ok)) named
    simp only [if_pos live]
    rw [t.lines, hL, Option.elim]
    show Alike _ (Prog.bind (idealHost weak (ps.length + U) (.nonce ℓ _) (d, N)) _) _
    simp only [idealHost, if_pos valid]
    refine Twin.draw _ fun D _ => Twin.right (fun T => lazyT_draw_pure _ _ T) ?_
    obtain ⟨p1, p2, p3, L', e, r0, r', q1, q2, q3, q4, q5⟩ := commit_live C g c.a ps H ok good t.sound t.booked live seed D named
    cases hL.symm.trans e
    refine .ret ⟨rfl, rfl, rfl, ?_, ?_, p2, ?_, ?_, ?_, ?_⟩ <;> simp only [p1, if_true, Book.note]
    · exact t.names
    · exact p3
    · rw [q2]; exact t.room
    · rw [q2]; exact t.desk.commit hL valid q1 q4 q5
    · rw [q2]; exact (t.noted.commit t.desk hL (lp ▸ hc) _ D).along (.modify _ _ fun _ => rfl) (List.Subset.refl _)
  · simp only [if_neg live]
    refine Twin.draw _ fun D _ => Twin.right (fun T => lazyT_draw_pure _ _ T) ?_
    obtain ⟨p1, p2, p3, p4, p5, -, p6⟩ := commit_dead C g c.a ps H ok good t.sound t.booked live seed D
    have sub := p6 ▸ List.Subset.refl c.code.corrupt
    refine .ret ⟨rfl, rfl, rfl, ?_, ?_, p2, ?_, p5 ▸ t.room, ?_, ?_⟩ <;> simp only [p1, Bool.false_eq_true, if_false]
    · exact t.lines
    · exact t.names
    · exact p3
    · exact t.desk.same p4 (p6 ▸ List.Subset.refl _)
    · exact p6 ▸ t.noted

theorem step_offer (H : Claim) (ok : Y.Ok) (good : Good C g a ps) (p x i named) : Step weak C g a ps U (.offer p x i named) := by
  rintro m c ⟨d, N⟩ B s hm t
  obtain rfl := t.matrix
  obtain rfl := t.code
  have hm : 1 ≤ m := hm
  have less : Tie weak C g c.a ps U (m - 1) c (d, N) B c.code := { t with room := by have := t.room; omega }
  refine twin_point _ ?_
  simp only [coreHost, t.lines]
  split
  · exact .ret ⟨rfl, less⟩
  next new =>
  obtain ⟨t', m', rel⟩ := t.sound
  split
  · next u lasting id hp =>
    split
    · next cond =>
      have law : onCode C g c.a (.offer p x i) c.code = (unif Dig).bind fun seed => (unif Fresh).bind fun D => PMF.pure
          (match @offer (C.X (drawing (C.O g c.a) seed D)) (C.O g c.a).domain (seed, D) lasting p id x i with
          | some (y, some r) => (y, { c.code with runs := update c.code.runs c.code.next (some r), next := c.code.next + 1 })
          | some (y, none) => (y, c.code)
          | none => (none, { c.code with broke := true })) := by
        simp only [onCode, Code.host, hp, if_pos cond]; rfl
      show Alike _ _ (.draw (onCode C g c.a (.offer p x i) c.code) _)
      rw [law]
      refine Twin.right (fun T => lazyT_draw_bind (unif Dig) _ _ T) (Twin.draw (unif Dig) fun seed _ => ?_)
      refine Twin.right (fun T => lazyT_draw_bind (unif Fresh) _ _ T) ?_
      have len := t.booked.length
      have room := t.room
      have pn : p < ps.length := rel.parties ▸ (List.getElem?_eq_some_iff.1 hp).1
      have valid := share_valid (K := ps.length + U) t.desk (by omega) (by omega) cond.1 (rest_length ..) new
      show Alike _ (Prog.bind (idealHost weak _ (.share (handle weak p c.code.next) _) (d, N)) _) _
      rw [← len]
      simp only [idealHost, if_pos valid]
      refine Twin.draw _ fun D _ => Twin.right (fun T => lazyT_draw_pure _ _ T) ?_
      obtain ⟨y, v, e, -, p2, -, p4, p5⟩ := offer_made C g c.a ps H ok good t.sound t.booked hp cond.1 cond.2 seed D named
      have dk := t.desk.offer len (v := v) valid (congrArg Prod.snd p2)
      rw [← len] at p4 p5 dk
      show Alike _ (.ret _) (.ret _)
      simp only [e]
      exact .ret ⟨rfl, rfl, rfl, rfl, t.names, p4, p5, by show B.lines.length + 1 + (m - 1) ≤ U; omega, dk,
        (t.noted.offer t.desk.length cond.1 _ D).along (.append _ _) (List.Subset.refl _)⟩
    · next cond =>
      refine twin_step c (.offer p x i) fun y hy => ?_
      have hs := sound_move C g c.a ps H ok good _ t.sound y hy
      simp only [onCode, Code.host, hp, if_neg cond] at hy
      obtain rfl := mem_fixed_pure g hy
      exact .ret ⟨rfl, rfl, rfl, rfl, t.names, hs, booked_congr t.booked rfl rfl, less.room, t.desk.same rfl (List.Subset.refl _),
        t.noted⟩
  · next no =>
    have law : onCode C g c.a (.offer p x i) c.code = PMF.pure (none, c.code) := by
      simp only [onCode, Code.host]
      rfl
    show Alike _ _ (.draw (onCode C g c.a (.offer p x i) c.code) _)
    rw [law]
    exact Twin.right (fun T => lazyT_draw_pure _ _ T) (.ret ⟨rfl, less⟩)

theorem step_corrupt (H : Claim) (ok : Y.Ok) (good : Good C g a ps) (p : ℕ) : Step weak C g a ps U (.code (.corrupt p)) := by
  rintro m c ⟨d, N⟩ B s - t
  obtain rfl := t.matrix
  obtain rfl := t.code
  obtain rfl : N = B.shown := t.names
  simp only [coreHost, relay]
  refine twin_step (C := C) (g := g) c (.corrupt p) fun y hy => ?_
  have t1 := t.plain H ok good (x := .corrupt p) trivial hy
  obtain rfl := mem_fixed_pure g hy
  rcases hp : c.code.parties[p]? with _ | u
  · simp only [hp] at t1 ⊢; exact .ret ⟨rfl, t1⟩
  simp only [hp] at t1 ⊢
  rw [t.lines, shown_eq t.booked p]
  obtain ⟨t', m', rel⟩ := t.sound
  have pn : p < ps.length := rel.parties ▸ (List.getElem?_eq_some_iff.1 hp).1
  have len := t.booked.length
  have room := t.room
  have ks : (List.range d.shares.length).filter (d.Under p ·) = (B.lines.zipIdx.filter (·.1.p = p)).map (·.2) ∨ weak = false := by
    cases weak
    · exact .inr rfl
    · refine .inl ?_
      rw [← List.filterMap_eq_filter, t.desk.length, List.range_eq_range']
      refine filterMap_range B.lines (·.p = p) _ id 0 fun i L hL => ?_
      have : d.Under p i ↔ L.p = p := (under_iff t.desk).trans ⟨fun ⟨L', e, q⟩ => by
        cases (show B.lines[i]? = some L from hL).symm.trans e; exact q, fun q => ⟨L, hL, q⟩⟩
      simp [Option.guard, this]
  generalize exs : ((B.lines.zipIdx.filter (·.1.p = p)).map fun x => (x, drawsOf c.code x.2)) = xs
  have hxs : ∀ x, x ∈ xs ↔ B.lines[x.1.2]? = some x.1.1 ∧ x.1.1.p = p ∧ x.2 = drawsOf c.code x.1.2 := fun x => by
    rw [← exs, List.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hz).1, of_decide_eq_true (List.mem_filter.1 hz).2, rfl⟩
    · exact fun h => ⟨x.1, List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 h.1, decide_eq_true h.2.1⟩, Prod.ext rfl h.2.2.symm⟩
  have one : ∀ x ∈ xs, ∀ x' ∈ xs, x.1.2 = x'.1.2 → x = x' := fun x hx x' hx' e => by
    obtain ⟨a1, -, a2⟩ := (hxs x).1 hx
    obtain ⟨b1, -, b2⟩ := (hxs x').1 hx'
    exact Prod.ext (Prod.ext (Option.some.inj (a1.symm.trans (e ▸ b1))) e) (by rw [a2, b2, e])
  have desk : ∀ sh : List ℕ, (∀ h ∈ sh, h ∈ d.shown ∨ (weak ∧ h = p) ∨ ∃ x ∈ xs, (keyX weak x).1 = h) →
      Desked weak { d with shown := sh } B.lines { c.code with corrupt := p :: c.code.corrupt } := fun sh hs =>
    ⟨t.desk.length, t.desk.shares, t.desk.nonces, t.desk.places, t.desk.spots, fun h hh => by
      rcases hs h hh with q | ⟨w, rfl⟩ | ⟨x, hx, rfl⟩
      · exact t1.desk.shown h q
      · subst w; exact List.mem_cons_self
      · obtain ⟨hL, q, -⟩ := (hxs x).1 hx
        cases weak
        · exact ⟨_, hL, q ▸ List.mem_cons_self⟩
        · exact q ▸ List.mem_cons_self⟩
  cases weak
  · have each := show_each false (ps.length + U) xs d B.shown fun x hx => by
      have hL := ((hxs x).1 hx).1
      have lt := (List.getElem?_eq_some_iff.1 hL).1
      refine ⟨by show x.1.2 < _; omega, ?_⟩
      refine (List.filter_congr (q := fun j => decide (j = x.1.2)) fun j _ => decide_eq_decide.2 ((under_iff t.desk).trans
        ⟨fun ⟨_, _, q⟩ => q, fun q => ⟨_, q ▸ hL, q⟩⟩)).trans ?_
      rw [List.filter_eq, List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 (t.desk.length ▸ lt))]
      rfl
    show Alike _ (Prog.serve _ (Prog.bind (xs.mapM (askRun false)) _) _) (Prog.serve _ (Prog.bind (showRuns false xs B) _) _)
    rw [serve_bind', serve_bind']
    refine (each.trans (show_right false _ _ xs B one)).bind fun r r' ⟨N', ⟨⟨l1, l2, sh, l3, l4⟩, _⟩, r1, r2, r3, r4, r5, r6⟩ => ?_
    subst r3
    refine .ret ⟨by rw [l1, r2], rfl, r1.symm, r4.symm, l2, r1 ▸ t1.sound, r1 ▸ r4 ▸ t1.booked, r1 ▸ t1.room, ?_, ?_⟩
    · rw [l3, r1, r4]; exact desk sh fun h hh => (l4 h hh).imp id .inr
    · rw [l3, r1]
      exact t.noted.show t.desk hxs sh r4 r5.1 (fun x hx => (r5.2.1 _ (List.mem_map_of_mem hx)).2)
        (fun j hj => (r5.2.2.1 j hj).imp id fun ⟨k, hk, e⟩ => .inr (let ⟨x, hx, q⟩ := List.mem_map.1 hk; ⟨x, hx, q ▸ e⟩))
        (fun j hj => (r5.2.2.2 j hj).imp id fun ⟨k, hk, e⟩ => let ⟨x, hx, q⟩ := List.mem_map.1 hk; ⟨x, hx, by rw [← e, ← q]; rfl⟩) r6
  · replace ks := ks.resolve_right nofun
    have keys : xs.map (keyX true) = ((List.range d.shares.length).filter (d.Under p ·)).map (p, ·) := by
      rw [ks, ← exs, List.map_map, List.map_map]
      exact List.map_congr_left fun x hx => Prod.ext (of_decide_eq_true (List.mem_filter.1 hx).2) rfl
    show Alike _ (Prog.bind (idealHost true (ps.length + U) (.show p) (d, B.shown)) _) (Prog.serve _ (Prog.bind (B.show false p) _) _)
    rw [serve_show]
    simp only [idealHost, if_pos (show p < ps.length + U by omega)]
    refine (Law.bind_assoc ..).symm ▸ Twin.named _ _ fun n hn => ?_
    have e : update B.shown false n.2 = both n.2 (B.shown true) := by funext b; cases b <;> rfl
    have right := show_right true (onCode C g c.a) { c.code with corrupt := p :: c.code.corrupt } xs { B with shown := both n.2 (B.shown true) } one
    rw [keys, canon_one hn.2.1] at right
    rw [e]
    refine (serve_bind' ..).symm ▸ ?_
    refine Twin.left (p' := Prog.bind (Prog.bind (namedAll _ (B.shown true)) fun l => .ret (both n.2 l)) fun N' =>
      (Prog.bind (xs.mapM (askRun true)) fun out => .ret (some ({ u.kept with lasting := n.1 }, coinsOf p c.code.coins, out),
        { c with code := { c.code with corrupt := p :: c.code.corrupt }, lines := B.lines })).serve
          (alone (idealHost true (ps.length + U))) ({ d with shown := p :: d.shown }, N'))
      (fun T => by rw [Law.bind_assoc]; exact congrArg (lazyT _ · T) (Law.bind_assoc ..)) (right.bind fun N' r' ⟨r1, r2, r3, r4, r5, r6⟩ => ?_)
    subst r3
    have all : ∀ ℓ, d.Under p ℓ → Has (r'.1.2.shown true) ℓ := fun ℓ h => (r5.2.1 (p, ℓ) (List.mem_map_of_mem (List.mem_filter.2
      ⟨List.mem_range.2 (List.getElem?_eq_some_iff.1 h.choose_spec.1).1, decide_eq_true h⟩))).2
    have key : ∀ x ∈ xs, (keyX true x).1 = p := fun x hx => ((hxs x).1 hx).2.1
    have under : ∀ x ∈ xs, d.Under p x.1.2 := fun x hx => (under_iff t.desk).2 ⟨_, ((hxs x).1 hx).1, key x hx⟩
    obtain ⟨r, ⟨l1, l2, sh, l3, l4⟩, er⟩ := show_found true (ps.length + U) xs { d with shown := p :: d.shown } r'.1.2.shown fun x hx => by
      rw [key x hx]; exact ⟨by omega, under x hx, hn.2.1.ext (r5.1 false), all⟩
    rw [serve_bind', er]
    refine .ret ⟨by rw [l1, r2], rfl, r1.symm, r4.symm, l2, r1 ▸ t1.sound, r1 ▸ r4 ▸ t1.booked, r1 ▸ t1.room, ?_, ?_⟩
    · rw [l3, r1, r4]
      exact desk sh fun h hh => (l4 h hh).elim (fun q => (List.mem_cons.1 q).elim (fun q => .inr (.inl ⟨rfl, q⟩)) .inl) fun q => .inr (.inr q)
    · rw [l3, r1]
      refine t.noted.show t.desk hxs sh r4 (fun b => ?_) (fun x hx => all _ (under x hx)) (fun j hj => ?_) (fun j hj => ?_) r6
      · cases b
        · exact hn.1.trans (r5.1 false)
        · exact r5.1 true
      · rcases r5.2.2.1 j hj with q | ⟨k, hk, e⟩
        · exact (hn.2.2.2 j q).imp id fun q => .inl ⟨rfl, q⟩
        · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hk
          exact .inr (.inl ⟨rfl, e.symm⟩)
      · refine (r5.2.2.2 j hj).imp id fun ⟨k, hk, e⟩ => ?_
        rw [← keys] at hk
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
        exact ⟨x, hx, e⟩

theorem steps (H : Claim) (ok : Y.Ok) (good : Good C g a ps) (x : Move Y) : Step weak C g a ps U x := by
  have plain : ∀ x : Code.Move Y, Move.Plain x → (∀ c, coreHost weak C g (.code x) c =
      Prog.bind (step C g c x) fun y => .ret (y.1, { c with code := y.2 })) →
      (∀ B, relay weak (.code x) B = Prog.bind (below x) fun y => .ret (y, B)) → Step weak C g a ps U (.code x) := by
    rintro x hx e e' m c dn B s - t
    obtain rfl := t.matrix
    obtain rfl := t.code
    rw [e, e']
    exact twin_step (C := C) (g := g) c x fun y hy => .ret ⟨rfl, t.plain H ok good hx hy⟩
  rcases x with x | _ | _ | z
  · cases x with
    | offer => exact fun _ _ _ _ _ _ t => .ret ⟨rfl, t⟩
    | commit => exact fun _ _ _ _ _ _ t => .ret ⟨rfl, t⟩
    | «open» => exact step_open H ok good _ _ _
    | corrupt => exact step_corrupt H ok good _
    | _ => exact plain _ trivial (fun _ => rfl) fun _ => rfl
  · exact step_offer H ok good _ _ _ _
  · exact step_commit H ok good _ _
  · exact step_stream z
end Refine.Nilas.Seeded.Ideal
