import Refine.Nilas.Proof.Seeded.RealDraw
/-! # The game on the streams is the core on the real box -/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Hop Rust nilas Classical Function MeasureTheory
open Refine.Nilas.Code
open scoped ENNReal

variable {weak : Bool} {K : ℕ} {u : (c : Cell) → c.Ans} {Y : Setting} {C : Calls Y} {g : Y.Table} {a : Rho × Mat}
  {ps : List Party} {n : ℕ} {s : State} {c : Core} {d : Desk}

theorem Twin.share {s s' : Code.State} (h : Twin C g a ps s s') {ℓ r' x'} (e : s'.runs ℓ = some r') (hx : shareOf r'.stage = some x') :
    ∃ r x, s.runs ℓ = some r ∧ shareOf r.stage = some x ∧ fixed 64 x.kid.val = fixed 64 x'.kid.val ∧ x.made.val = x'.made.val := by
  obtain ⟨gh, t, m, q, q'⟩ := h
  have w := q.runs ℓ
  have w' := q'.runs ℓ
  simp only [dress, e] at w w'
  rcases e1 : s.runs ℓ with _ | r <;> rcases e3 : t.runs ℓ with _ | tt <;>
    rcases e4 : m.runs ℓ with _ | z <;> rw [e1, e3, e4] at w <;> rw [e3, e4] at w' <;> try first | exact w.elim | exact w'.elim
  replace w : RunRel (C.O g a) ps (wear (gh ℓ) r) tt z := w
  replace w' : RunRel (C.O g a) ps (wear (gh ℓ) r') tt z := w'
  rcases share_of w' with ⟨n1, -⟩ | ⟨y', o', y1, st, ho', y2, y3⟩
  · cases hx.symm.trans n1
  cases hx.symm.trans y1
  rcases share_of w with ⟨-, n2⟩ | ⟨x, o, x1, -, ho, x2, x3⟩
  · exact absurd st n2
  cases ho.symm.trans ho'
  exact ⟨r, x, rfl, x1, x2.trans y2.symm, x3.trans y3.symm⟩

theorem goes_commit (H : Claim) (ok : Y.Ok) (hS : Streams C.toOutside) (good : Good C g a ps) (ℓ named)
    (h : Inv weak K u C g a ps n s c d) : Goes weak K u C g a ps n (.commit ℓ named) s c d := by
  obtain rfl := h.at'
  let D : Fresh := ((s.code.runs ℓ).bind (shareOf ·.stage)).elim 0 fun x => u (.inl (true,
    put 64 (fixed 64 x.secret.hedge.val) (rest named (fixed 64 x.kid.val) (Nilas.le 4 x.made.val))))
  have pair := fun seed D' => commit_pair H ok hS h ℓ named seed D D' fun r e x hx => by
    simp only [D, Option.mem_def.1 e, Option.bind_some, Option.mem_def.1 hx, Option.elim_some]
  have e1 : onGame weak u C g c.a (.commit ℓ named) s = PMF.pure
      ((onRun ℓ s.code (@commit (C.X (streams (C.O g c.a) fun z => u (.inl z))) (named, D))).1,
      ⟨(onRun ℓ s.code (@commit (C.X (streams (C.O g c.a) fun z => u (.inl z))) (named, D))).2, s.offered⟩) := rfl
  rw [Goes, e1]
  simp only [onCore, Common.under, coreHost]
  rw [lawWith_sample_seq, PMF.map_bind]
  refine coupled_right _ fun seed => ?_
  by_cases l : Live Y c.code ℓ
  · obtain ⟨r', e', cor, x', hx', lt⟩ := id l
    obtain ⟨r, x, e, hx, x1, x2⟩ := h.twin.share e' hx'
    obtain ⟨L, hL, lp, -, -, -, -, k, gj⟩ := h.booked.runs ℓ r' e'
    obtain ⟨k1, k2⟩ := k x' hx'
    obtain ⟨D₀, sh, nt⟩ := h.noted.shares ℓ L hL
    have hL' : c.lines[ℓ]? = some L := hL
    have valid : d.Nonce ℓ (rest named L.kid (Nilas.le 4 L.seeds.length)) := by
      refine ⟨⟨_, sh, fun q => ?_⟩, by rw [rest_le_length]; omega, fun z hz q => ?_⟩
      · have := h.noted.shown _ q
        cases weak
        · obtain ⟨L', h1, h2⟩ := this
          cases hL'.symm.trans h1
          exact cor (lp ▸ h2)
        · exact cor (lp ▸ this)
      · obtain ⟨L', h1, j, h2, h3⟩ := h.noted.nonces z hz
        obtain ⟨q1, q2⟩ := Prod.mk.inj q
        rw [q1] at h1; cases hL'.symm.trans h1
        rw [q2, rest, List.drop_left' (by simp only [List.length_append, List.length_ofFn])] at h3
        have big : x'.made.val < 256 ^ 4 := x'.made.bv.isLt
        have := Nilas.le_inj (by omega) (by omega) h3
        omega
    have eD : (u (.inl (true, put 64 (hedgeOf (d.bytes ℓ)) (rest named L.kid (Nilas.le 4 L.seeds.length)))) : Fresh) = D := by
      have b : d.bytes ℓ = D₀ := by rw [Desk.bytes, sh]; rfl
      simp only [D, e, Option.bind_some, hx, Option.elim_some]
      rw [b, x1, x2, k1, k2, h.hedged ℓ r e _ (hedgeAt_share hx), (nt r e r' e').1]
    rw [if_pos l, hL', Option.elim_some]
    rw [lawWith_seq, box', lawWith_call, boxAt, realHost, if_pos valid]
    show Coupled _ 1 0 _ (PMF.map _ (PMF.bind (PMF.pure (_, _)) _))
    rw [PMF.pure_bind, eD, lawWith_pure, PMF.pure_map]
    obtain ⟨p1, p2, p3, p4, p5⟩ := pair seed D fun _ => rfl
    obtain ⟨c1, c2, c3, L', hL₂, z, z', c4, c5, c6, c7, c8⟩ := commit_live C g _ ps H ok good h.sound h.booked l seed D named
    cases hL'.symm.trans hL₂
    cases e'.symm.trans c4
    have get : ∀ j : ℕ, (c.lines.modify ℓ fun L => { L with seeds := L.seeds ++ [named] })[j]? =
        if j = ℓ then some { L with seeds := L.seeds ++ [named] } else c.lines[j]? := fun j => by
      rw [List.getElem?_modify]
      by_cases q : j = ℓ
      · subst q; rw [hL', if_pos rfl]; exact congrArg some (if_pos rfl)
      · rw [if_neg q]; cases c.lines[j]?; exacts [rfl, congrArg some (if_neg (Ne.symm q))]
    have bang : c.lines[ℓ]! = L := by rw [List.getElem!_eq_getElem?_getD, hL']; rfl
    refine Coupled.pure ⟨p1, ?_⟩
    dsimp only
    rw [if_pos c1]
    refine ⟨rfl, h.ok, by rw [c5]; exact h.parties, p2, p3 ▸ h.alike, p3 ▸ h.lasting, p4, c2, c3, fun q => (h.offered q).trans ?_,
      by rw [c5]; exact h.room, by rw [List.length_modify]; exact h.noted.length, fun j M hM => ?_, fun j hj => ?_, fun q hq => ?_⟩
    · refine iff_of_eq (congrArg (q ∈ ·) (List.ext_getElem? fun j => ?_))
      rw [List.getElem?_map, List.getElem?_map, get]
      split
      · next q => rw [q, hL']; rfl
      · rfl
    · dsimp only at hM ⊢
      rw [get] at hM
      by_cases q : j = ℓ
      · subst q
        rw [if_pos rfl] at hM; cases hM
        refine ⟨D₀, sh, fun y hy y' hy' => ?_⟩
        obtain ⟨y₀, hy₀, w1, w2⟩ := p5 j y hy
        cases e.symm.trans hy₀
        rw [c5] at hy'
        cases (update_self j (some z') c.code.runs).symm.trans hy'
        rw [if_pos ⟨rfl, p1 ▸ c1⟩, bang] at w2
        obtain ⟨n1, n2⟩ := nt r e r' e'
        rw [w1, w2, c7, c8]
        refine ⟨n1, Prod.ext (congrArg Prod.fst n2 :) (funext fun i => ?_)⟩
        have n3 := congrFun (congrArg Prod.snd n2) i
        by_cases q : i = L.seeds.length
        · subst q; simp [Line.drawn]
        · simp only [Line.drawn, update_of_ne q] at n3 ⊢
          rw [n3]
          rcases q' : r'.nonces i with _ | v
          · rfl
          · have := (gj i).1 (by rw [q']; rfl)
            simp only [Option.map_some, List.getD_append _ _ _ _ this]
      · rw [if_neg q] at hM
        obtain ⟨D₁, w1, w2⟩ := h.noted.shares j M hM
        refine ⟨D₁, w1, fun y hy y' hy' => ?_⟩
        obtain ⟨y₀, hy₀, w3, w4⟩ := p5 j y hy
        rw [c5] at hy'
        rw [w3, w4, if_neg fun k => q k.1]
        exact w2 y₀ hy₀ y' ((update_of_ne q ..).symm.trans hy')
    · have := h.noted.shown j hj
      dsimp only; rw [c5]
      cases weak
      · obtain ⟨M, w1, w2⟩ := this
        by_cases q : j = ℓ
        · subst q; cases hL'.symm.trans w1; exact ⟨_, (get j).trans (if_pos rfl), w2⟩
        · exact ⟨M, (get j).trans ((if_neg q).trans w1), w2⟩
      · exact this
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨_, (get ℓ).trans (if_pos rfl), L.seeds.length, by simp,
          by rw [rest, List.drop_left' (by simp only [List.length_append, List.length_ofFn])]⟩
      · obtain ⟨M, w1, j, w2, w3⟩ := h.noted.nonces q hq
        by_cases k : q.1 = ℓ
        · rw [k] at w1; cases hL'.symm.trans w1
          exact ⟨_, (get _).trans (if_pos k), j, by dsimp only; rw [List.length_append]; omega, w3⟩
        · exact ⟨M, (get _).trans ((if_neg k).trans w1), j, w2, w3⟩
  · simp only [if_neg l]
    rw [lawWith_sample_seq, PMF.map_bind]
    refine coupled_right _ fun D' => ?_
    rw [lawWith_pure, PMF.pure_map]
    obtain ⟨p1, p2, p3, p4, p5⟩ := pair seed D' fun k => absurd k l
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := commit_dead C g _ ps H ok good h.sound h.booked l seed D'
    refine Coupled.pure ⟨p1, ?_⟩
    dsimp only
    rw [if_neg (by rw [c1]; nofun)]
    refine ⟨rfl, h.ok, c6.trans h.parties, p2, p3 ▸ h.alike, p3 ▸ h.lasting, p4, c2, c3, h.offered, c5 ▸ h.room, h.noted.length,
      fun j M hM => ?_, c7 ▸ h.noted.shown, h.noted.nonces⟩
    obtain ⟨D₁, w1, w2⟩ := h.noted.shares j M hM
    refine ⟨D₁, w1, fun y hy y' hy' => ?_⟩
    obtain ⟨y₀, hy₀, w3, w4⟩ := p5 j y hy
    have q := congrFun c4 j
    rw [ghost, ghost, Option.mem_def.1 hy'] at q
    obtain ⟨z', hz', q⟩ := Option.map_eq_some_iff.1 q.symm
    rw [w3, w4, if_neg (fun k => by rw [p1, c1] at k; exact nomatch k.2), ← (Prod.mk.inj q).2]
    exact w2 y₀ hy₀ z' hz'

theorem goes (H : Claim) (ok : Y.Ok) (hS : Streams C.toOutside) (good : Good C g a ps) (x : Move Y) (hn : x.isOffer.toNat ≤ n)
    (h : Inv weak K u C g a ps n s c d) : Goes weak K u C g a ps (n - x.isOffer.toNat) x s c d := by
  have same : ∀ {x : Move Y} (v : x.Reply), onGame weak u C g a x s = PMF.pure (v, s) →
      lawWith (boxAt weak K u) (coreHost weak C g x c) d = PMF.pure ((v, c), d) → Goes weak K u C g a ps n x s c d := fun v e1 e2 => by
    rw [Goes, e1, onCore, Common.under, e2, PMF.pure_map]; exact Coupled.pure ⟨rfl, h⟩
  cases x with
  | stream z => exact same (u (.inl z)) rfl (PMF.pure_bind ..)
  | offer p l i named => obtain _ | n := n; exacts [(nomatch hn), goes_offer H ok hS good p l i named h]
  | commit ℓ named => exact goes_commit H ok hS good ℓ named h
  | code x => cases x with
    | offer => exact same none rfl rfl
    | commit => exact same none rfl rfl
    | «open» ℓ r τ => exact goes_open H ok good ℓ r τ h
    | corrupt p => exact goes_corrupt H ok good p h
    | _ => exact goes_plain H ok good trivial trivial h

theorem Twin.wins [nilas.Ext] {s s' : Code.State} (h : Twin C g a ps s s') (l : Alike s'.parties s.parties) {o}
    (w : wins Y o s) : wins Y o s' := by
  obtain ⟨s1, -, s3, -, b, -⟩ := h.same
  rcases w with w | ⟨w0, w⟩
  · rw [b] at w; cases w
  refine .inr ⟨w0, ?_⟩
  revert w
  split
  · exact id
  · exact id
  refine fun ⟨w1, w2, w3, w4⟩ => ⟨w1, w2, w3, w4.imp_right (Or.imp_right fun ⟨j, hj, p, x, e, k1, k2, k3⟩ => ?_)⟩
  have := l p
  rw [e] at this
  obtain ⟨x', e', q⟩ := Option.map_eq_some_iff.1 this
  exact ⟨j, hj, p, x', e', s1 ▸ k1, by rw [k2, Party.key, Party.key, (Prod.mk.inj q).2], s3 ▸ k3⟩

/-! ## The whole run -/
theorem fixed_serve {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} (t : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (p : Prog Q R α) (s : σ) : Common.fixed t (p.serve h s) = lawWith (fun x s => Common.fixed t (h x s)) p s := by
  induction p generalizing s with
  | ret v => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => exact (Code.fixed_bind ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem law_keeps {α : Type} (ν) (p : Over α) (T) (d : Desk) :
    lawWith (fun x d => Common.fixed u (realHost weak K x d)) (p.serve (keeps ν) T) d =
      (lawWith (boxAt weak K u) p d).map fun r => ((r.1, T), r.2) := by
  induction p generalizing d with
  | ret v => exact (PMF.pure_map (fun r : α × Desk => ((r.1, T), r.2)) (v, d)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b d)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    rcases x with x | e
    · exact (congrArg (PMF.bind (boxAt weak K u (.inl x) d)) (funext fun r => ih r.1 r.2)).trans (PMF.map_bind ..).symm
    · exact e.elim
theorem law_each {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (q : PMF α) (s : σ)
    (e : lawWith h p s = q.map (·, s)) (m : ℕ) : lawWith h (each m fun _ => p) s = (each m fun _ => q).map (·, s) := by
  induction m with
  | zero => exact (PMF.pure_map (·, s) _).symm
  | succ m ih =>
    rw [each_cons, PMF.map_bind, each_succ, lawWith_seq, e, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun x => (lawWith_seq _ _ _ _).trans ?_)
    rw [ih, PMF.bind_map, PMF.map_comp]; rfl
theorem law_pair {Q α β σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : PMF α) (q : PMF β) (s : σ) :
    lawWith h (do let x ← sample p; let y ← sample q; pure (x, y)) s = (p.bind fun x => q.map (x, ·)).map (·, s) := by
  rw [PMF.map_bind]; exact congrArg p.bind (funext fun x => (PMF.map_comp _ q (·, s)).symm)
theorem enrol_alike [nilas.Ext] {set} (cs cs' : List (Coins × Dig)) (e : cs.map (·.1) = cs'.map (·.1)) {ps ps'}
    (h : cs.mapM (enrol set) = some ps) (h' : cs'.mapM (enrol set) = some ps') :
    ps.map (fun x => (x.seed, x.id)) = ps'.map (fun x => (x.seed, x.id)) ∧ ps.map (·.lasting) = cs.map (·.2) := by
  induction cs generalizing cs' ps ps' with
  | nil => cases cs' <;> cases e; cases h; cases h'; exact ⟨rfl, rfl⟩
  | cons v cs ih =>
    rcases cs' with _ | ⟨v', cs'⟩; · cases e
    obtain ⟨e1, e2⟩ := List.cons.inj e
    obtain ⟨v, w⟩ := v
    obtain ⟨v', w'⟩ := v'
    cases e1
    rw [List.mapM_cons] at h h'
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x', hx', h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨l', hl', h'⟩ := Option.bind_eq_some_iff.1 h'
    cases h; cases h'
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨i', hi', rfl⟩ := Option.map_eq_some_iff.1 hx'
    cases hi.symm.trans hi'
    obtain ⟨k1, k2⟩ := ih cs' e2 hl hl'
    exact ⟨by rw [List.map_cons, List.map_cons, k1], by rw [List.map_cons, List.map_cons, k2]⟩

theorem at_tables (H : Claim) (ok : Y.Ok) (hS : Streams C.toOutside) (n U : ℕ) (A : Adversary Y) (hA : ∀ i, (A i).Calls Move.isOffer U) :
    Common.fixed g (game weak u C.toOutside g n A) True ≤ mean (Common.fixed u (play (pure ((), ⟨[], [], []⟩))
      (realHost weak (n + U)) (fun b _ => pure (b && @decide True (propDecidable _))) ((core weak C g n).run A))) indB + n / 2 ^ 256 := by
  rw [← mean_ind_true]
  have fb : ∀ {α β : Type} (p : Nilas.Code Bytes Y.row.b α) (f : α → Nilas.Code Bytes Y.row.b β),
    Common.fixed g (p >>= f) = (Common.fixed g p).bind fun x => Common.fixed g (f x) := fun p f => Code.fixed_bind g p f
  have right : mean (Common.fixed u (play (pure ((), ⟨[], [], []⟩)) (realHost weak (n + U)) (fun b _ => pure (b && @decide True (propDecidable _)))
      ((core weak C g n).run A))) indB = mean (unif (Rho × Mat)) fun a => mean (each n fun _ => coinLaw) fun cs =>
      let made := (List.ofFn cs).mapM (@enrol (C.X (C.O g a)) Y.ids); let ps := made.getD []
      mean (lawWith (onCore weak (n + U) u C g) (A (a, ps.map Party.key))
        (⟨a, made.isSome ∧ Good C g a ps, ⟨ps, [], fun _ => none, 0, [], false, []⟩, []⟩, ⟨[], [], []⟩))
        fun r => indB (decide (r.2.1.ok ∧ @wins Y (C.X (C.O g r.2.1.a)) r.1 r.2.1.code)) := by
    show mean (Common.fixed u (Prog.bind (Prog.serve _ (aside _ _) _) _)) _ = _
    rw [Code.fixed_bind, mean_bind, fixed_serve, aside, mean_lawWith_map]
    refine (congrArg (mean · _) (law_keeps _ _ _ _)).trans ((mean_map ..).trans ?_)
    refine (mean_lawWith_seq _ _ _ _ _).trans ((mean_lawWith_sample_seq _ _ _ _ _).trans (congrArg _ (funext fun a => ?_)))
    refine (mean_lawWith_seq _ _ _ _ _).trans ((congrArg (mean · _) (law_each _ _ coinLaw _ (law_pair _ (unif Coins) (unif Dig) _) n)).trans ((mean_map ..).trans ?_))
    refine congrArg _ (funext fun cs => ?_)
    refine (mean_lawWith_pure _ _ _ _).trans ?_
    refine (mean_lawWith_seq _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans (congrArg _ (funext fun r => ?_)))
    refine (mean_pure ..).trans ((mean_pure ..).trans ?_)
    simp only [decide_true, Bool.and_true]
  have seeds : (each n fun _ => unif Coins) = (each n fun _ => coinLaw).map fun v i => (v i).1 := by
    have one : ∀ {α β : Type} (p : PMF α) (q : PMF β), (p.bind fun s => q.map (s, ·)).map (·.1) = p := fun p q => by
      rw [PMF.map_bind]; simp only [PMF.map_comp, comp_def]
      exact (congrArg p.bind (funext fun s => PMF.map_const q s)).trans (PMF.bind_pure _)
    rw [← each_map', coinLaw, one]
  have drawn : ∀ {α : Type} (p : PMF α), Common.fixed g (sample p : Nilas.Code Bytes Y.row.b _) = p := fun p => PMF.bind_pure p
  rw [right, game, fb, drawn, mean_bind]
  have bad : mean (unif (Rho × Mat)) (fun a => mean (each n fun _ => coinLaw)
      fun cs => ind (∃ i, rhoOf C g (cs i).1 = a.1)) ≤ n / 2 ^ 256 := by
    rw [mean_comm]; exact (mean_mono _ fun cs _ => seed_met _).trans_eq (mean_const _ _)
  refine le_trans ?_ (add_le_add_right bad _)
  rw [← mean_add]
  refine mean_mono _ fun a _ => ?_
  rw [fb, fixed_each]
  simp only [drawn]
  rw [seeds, mean_bind, mean_map, ← mean_add]
  refine mean_mono _ fun cs _ => ?_
  by_cases hb : ∃ i, rhoOf C g (cs i).1 = a.1
  · rw [eq_true hb, ind_true]
    exact (mean_le_one _ fun _ => ind_le_one _).trans le_add_self
  refine le_trans ?_ le_self_add
  obtain ⟨ps, e, -, good⟩ := enrol_all C g a H (List.ofFn cs) fun c hc e => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact hb ⟨i, e⟩
  obtain ⟨ps', e', -, -⟩ := enrol_all C g a H (List.ofFn fun p : Fin n => ((cs p).1, (if weak then u (.inr p.val) else 0 : Dig)))
    fun c hc e => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
      exact hb ⟨i, e⟩
  obtain ⟨k1, k2⟩ := @enrol_alike (C.X (C.O g a)) _ _ _ (by simp only [List.map_ofFn]; rfl) _ _ e' e
  have k3 := (@enrol_alike (C.X (C.O g a)) _ _ _ rfl _ _ e e).2
  have al : Alike ps ps' := fun p => by rw [← List.getElem?_map, ← List.getElem?_map, k1]
  have keys : ps'.map Party.key = ps.map Party.key := by
    have := congrArg (List.map fun v : Coins × Option certificate.Identity => (v.2.map fun i => bytes i.public.val).getD []) k1
    rwa [List.map_map, List.map_map] at this
  have start : Code.Rel (Y := Y) (C.O g a) ps ⟨ps, [], fun _ => none, 0, [], false, []⟩ ⟨[], fun _ => none, 0, []⟩
    ⟨keysOf ps, [], fun _ => none, 0, []⟩ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial, rfl, rfl⟩
  have c := Coupled.run (h := onGame weak u C g a) (h' := onCore weak (n + U) u C g) (c := fun x => x.isOffer.toNat) (κ := 1) (δ := 0)
    (Inv := fun m s t => Inv weak (n + U) u C g a ps m s t.1 t.2) le_rfl
    (fun x s t m hm h => by rw [one_pow, mul_zero]; exact goes H ok hS good x hm h) (Prog.Spent.of_calls (hA (a, ps.map Party.key)))
    (s := ⟨⟨ps', [], fun _ => none, 0, [], false, []⟩, []⟩)
    (t := (⟨a, (some ps).isSome ∧ Good C g a ps, ⟨ps, [], fun _ => none, 0, [], false, []⟩, []⟩, ⟨[], [], []⟩))
    ⟨rfl, ⟨rfl, good⟩, rfl, ⟨fun _ => (0, fun _ => none), _, _, start, start⟩, al, fun p x hx => by
      have := congrArg (·[p]?) k2
      simp only [List.getElem?_map, Option.mem_def.1 hx, Option.map_some, List.getElem?_ofFn] at this
      split at this; exacts [Option.some.inj this, nomatch this],
      nofun, ⟨_, _, start⟩, ⟨rfl, fun _ => by simp, nofun⟩, fun _ => Iff.rfl, by
        have := congrArg List.length k3
        simp only [List.length_map, List.length_ofFn] at this
        dsimp only; omega, rfl, nofun, nofun, nofun⟩
  simp only [e, e', keys, Option.getD_some]
  rw [fb, fixed_serve, mean_bind]
  refine (c _ _ (fun u => mean_le_one _ fun _ => ind_le_one _) fun v v' ⟨r, m, i⟩ => ?_).trans_eq
    (by rw [one_pow, one_mul, mul_zero, add_zero])
  refine (mean_pure ..).trans_le ?_
  by_cases w : @wins Y (C.X (C.O g a)) v.1 v.2.code
  · rw [decide_eq_true ⟨i.ok, by rw [i.at', ← r]; exact @Twin.wins _ _ _ _ _ (C.X _) _ _ i.twin (i.parties ▸ i.alike) _ w⟩]
    exact ind_le_one _
  · rw [ind_neg w]; exact zero_le

theorem realSide (H : Claim) : RealSide := fun Y C weak n U A g ok hS hA => by
  let _ : ∀ c : Cell, MeasurableSpace c.Ans := fun _ => ⊤
  have : ∀ c : Cell, DiscreteMeasurableSpace c.Ans := fun _ => ⟨fun _ => trivial⟩
  have : ∀ c : Cell, Countable c.Ans := fun c => by cases c <;> infer_instance
  refine (lintegral_mono fun u => at_tables (u := u) H ok hS n U A hA).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine add_le_add_left (le_of_eq ?_) _
  have e := (fixes _ _ _ _ _ _ _ Cell.law (pure ((), (⟨[], [], []⟩ : Desk))) (realHost weak (n + U))
    (fun b _ => pure (b && @decide True (propDecidable _))) ((core weak C g n).run A)).2.1
  rw [real, Hop.box, e, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  refine (Common.drawn _ _ _ Cell.law _ indB).symm.trans ?_
  rw [tsum_bool]; simp [indB]
end Refine.Nilas.Seeded
