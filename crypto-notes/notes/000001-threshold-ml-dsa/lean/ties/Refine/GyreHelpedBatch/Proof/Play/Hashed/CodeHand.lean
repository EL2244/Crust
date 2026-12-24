import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeHandMove
import Refine.GyreHelpedBatch.Proof.Play.Hashed.NumbersStep
/-! # A hand-off -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {C' : Cells c} {t t' : Trace c} {B B' : Back c} {n : ℕ} {e : Entry c}
  {o : KeyOut c.p lock slots} {τ : Bool} {st : State c} {b : Bytes}
attribute [local irreducible] Proc.signAt Helper.node helperKey

/-- What every request keeps. -/
def HandNum (D : Lot c) (ω : Table c.p lock) (k k' : Notes c) (t' : Trace c) (B' : Back c) : Prop :=
  Numbered D k' t' ∧ Solid ω B' ∧ (∀ z, Spot.dig z ∈ t'.read → (z, D.u (.dig z)) ∈ k'.seen) ∧
    (∀ y ∈ k'.seen, y.2 = D.u (.dig y.1) ∧ Spot.dig y.1 ∈ t'.read) ∧ (k'.helpers = B'.s.batches.length ∧ k'.nonces = B'.s.nonces.length) ∧ Stable k k'
theorem hand_num {q v} (M : Mirror D ω k t B) (go : Go D.u τ (step ω D.zero q (k, B)) t (v, k', B') t') (nb : ¬ t'.bad) : HandNum D ω k k' t' B' :=
  let h := num_step M go nb; ⟨h.numbered, h.solid, h.noted, h.seen, h.counts, h.stable⟩
theorem hand_quiet (M : Mirror D ω k t B) (N : HandNum D ω k k t' B) (gr : Grows t t') : Mirror D ω k t' B :=
  ⟨N.1, N.2.1, N.2.2.1, N.2.2.2.2.1, N.2.2.2.1, M.cells, fun C' le => let G := M.good C' le
    ⟨G.reach, G.procs, G.labels.frame (fun _ _ => .rfl) rfl rfl (.refl _) (.refl _) (fun _ _ _ _ => rfl) gr, G.signers⟩⟩
/-- The facts on a helper that has passed, under each later table. -/
theorem hand_passed (M : Mirror D ω k t B) (he : k.procs n = some e) (hs : e.y.stage = .passed) : ∃ o, ∃ outs : Fin e.t → Circuit.Out c.k Fq,
    B.s.batches[n]? = some (procOf (D.cor e) D.zero e (o.rho, o.t)) ∧ Joined D k B.T B.C e ∧ (∀ g, g ∈ e.spent ↔ (n, g) ∈ B.s.spent) ∧
    (∃ o₀, e.blank blank D.zero = .pass o₀ ∧ ∀ g, (o₀ g).d = (outs g).d ∧ (o₀ g).void = (outs g).void) ∧ ∀ C', B.C.Le C' →
      helperKey GyreHelped.expand slots (tableOf ω C') B.s e.j e.r = some o ∧
      (procOf (D.cor e) D.zero e (o.rho, o.t)).signAt GyreHelped.expand (tableOf ω C') (procOf (D.cor e) D.zero e (o.rho, o.t)).view = .pass outs := by
  obtain ⟨m, o, h1, h2, h3, -, -, h5, h6, h7⟩ := (M.good _ (.refl _)).procs.ok n e he
  obtain ⟨lv, J⟩ := h5 (.inr hs)
  obtain rfl := lv.eq h3
  have pass {α : Type} {K : Plan c.k Fq α} (h : K.Passed) : ∃ a, K = .pass a := by cases K <;> first | exact ⟨_, rfl⟩ | exact h.elim
  obtain ⟨outs, p⟩ := pass (h6.1 hs)
  refine ⟨o, outs, h1, J, h7, ?_, fun C' le => ⟨?_, ?_⟩⟩
  · have e1 := (blank_skel (O := blank) (key := D.zero) e).trans (sign_skel (O := D.cor e) (key := D.zero) (ω := tableOf ω B.C) e (o.rho, o.t) e.y.view).symm
    rw [show (procOf (D.cor e) D.zero e (o.rho, o.t)).signAt GyreHelped.expand (tableOf ω B.C) e.y.view = .pass outs from p] at e1
    obtain ⟨o₀, e2, e3⟩ := Plan.map_eq_pass e1
    exact ⟨o₀, e2, fun g => ⟨(congrArg (·.d) (congrFun e3 g)).symm, (congrArg (·.void) (congrFun e3 g)).symm⟩⟩
  · rw [← (keyAgree_tableOf (C := B.C) e.r).helperKey_eq GyreHelped.expand slots B.s e.j]; exact h2
  · rw [← (M.solid.filled.same le).signAt h1 rfl rfl]; exact p
theorem hand_host {y} (hx : st.code.procs n = some y) (hb : Small b) {v x'} {p} (call : @act c D.key (calls D.O) ω st.record .plain (.handOff n b) st.code =
    ok (some v, x')) : host D.key D.g ω (.inl ⟨.handOff n b, p⟩) st = (pure (v, { st with code := x' }) : Host c _) := by
  show (pure (ofParty _ _ _ _ _) : Host c _) = _
  rw [hx, ofParty, if_neg (not_not.2 hb), if_pos trivial, perform, some?_ok (show @act c D.key (calls (oraclesOf D.g)) _ _ _ _ _ = _ from call)]
  rfl
theorem hand_ret {α : Type} {a a' : α} (h : (pure a : Host c α) = pure a') : a = a' := Prog.ret.inj h
/-- After the crate's call on a helper that has passed, its parties are those of the new book. -/
theorem hand_parties [Wide] (S : D.Sound) (M : Mirror D ω k t B) (K : Coded D ω k st B) (he : k.procs n = some e) (hb : Small b) (hs : e.y.stage = .passed)
    {outs : Fin e.t → Circuit.Out c.k Fq} (h1 : B.s.batches[n]? = some (procOf (D.cor e) D.zero e (o.rho, o.t))) (J : Joined D k B.T B.C e)
    (all : ∀ C', B.C.Le C' → helperKey GyreHelped.expand slots (tableOf ω C') B.s e.j e.r = some o ∧
      (procOf (D.cor e) D.zero e (o.rho, o.t)).signAt GyreHelped.expand (tableOf ω C') (procOf (D.cor e) D.zero e (o.rho, o.t)).view = .pass outs)
    {v G} (spec : (senderOf D.key e o outs).handOff D.O b = (v, senderOf D.key { e with spent := e.spent ++ G } o outs))
    (sb : Stable k k') (ex : Extends B.s B'.s) (bt : B'.s.batches = B.s.batches) (le : B.T.Le B'.T)
    (k1 : k'.procs = update k.procs n (some { e with spent := e.spent ++ G })) (k2 : k'.signers = k.signers) {p} :
    ∃ x', host D.key D.g ω (.inl ⟨.handOff n b, p⟩) st = (pure (v, { st with code := x' }) : Host c _) ∧
      ∀ C', B.C.Le C' → Parties D (tableOf ω C') k' B'.s B'.T x' := by
  obtain ⟨y, hy, nk⟩ := (K.parties _ (.refl _)).procs n e he _ o h1 (all _ (.refl _)).1
  have hn := (hand_node S M K.cells J (.refl _) (M.good _ (.refl _)).reach h1).trans (all _ (.refl _)).2
  obtain ⟨z, hz, call⟩ := hand_call b hb hs (heq_of_eq (all _ (.refl _)).2) hn hy nk
  rw [spec] at hz call
  refine ⟨_, hand_host hy hb (call _ _ _), fun C' lc => (K.parties C' lc).frame (M.good C' lc) ex sb le (some n) none
    (fun m hm => ?_) (fun _ _ _ => ⟨by rw [k2], rfl⟩) (fun m hm => ?_) nofun⟩
  · have ne : m ≠ n := fun h => hm (h ▸ rfl)
    exact ⟨by rw [k1, update_of_ne ne], update_of_ne ne _ _, fun _ => by rw [bt]⟩
  · obtain rfl : n = m := Option.some.inj hm
    rw [k1, update_self]
    refine ⟨fun e' he' mm o' e2 e3 => ?_, nofun⟩
    cases he'
    obtain rfl := Option.some.inj (h1.symm.trans (bt ▸ e2))
    obtain rfl : o = o' := Option.some.inj ((helperKey_stable _ _ _ ex (fun y hy => ((M.good C' lc).reach.core.key y hy).counted) (all C' lc).1).symm.trans e3)
    exact ⟨_, update_self .., nk.pub, nk.sk, nk.geo, nk.inv, nofun, fun z' hz' => Option.some.inj hz' ▸ ⟨hs, outs, heq_of_eq (all C' lc).2, hz⟩⟩

theorem hand_step [Wide] (D : Lot c) (n : ℕ) (b : Bytes) (p) : Step D (.inl ⟨.handOff n b, p⟩) := by
  intro τ ω k B t v k' B' t' M go nb
  have N := hand_num M go nb
  have gr : Grows t t' := steady_grows.step _ _ _ _ _ _ _ go
  obtain ⟨t₁, t₂, g0, g1, gr₂, -⟩ := go_step go
  obtain ⟨-, rfl⟩ := go_pure.1 g0
  change Go D.u τ (serveT (serve ω (whereOf D.zero k (.inl ⟨.handOff n b, p⟩))) (toParty k (k.procs n) (Small b) (fun _ => True)
    fun e => handOff D.zero n e k b) B) t ((v, k'), B') t₂ at g1
  have quiet {a} (g : Go D.u τ (serveT (serve ω (whereOf D.zero k (.inl ⟨.handOff n b, p⟩))) (pure (a, k)) B) t ((v, k'), B') t₂)
      (code : D.Sound → ∀ st, Coded D ω k st B → ∃ x', host D.key D.g ω (.inl ⟨.handOff n b, p⟩) st = (pure (a, { st with code := x' }) : Host c _) ∧
        ∀ C', B.C.Le C' → Parties D (tableOf ω C') k B.s B.T x') : Mirror D ω k' t' B' ∧ (τ = true → D.Sound → ¬ t'.twice → ∀ st y, Coded D ω k st B →
        host D.key D.g ω (.inl ⟨.handOff n b, p⟩) st = pure y → y.2.void ∨ (y.1 = v ∧ Coded D ω k' y.2 B')) := by
    obtain ⟨e1, rfl, -⟩ := serves_pure.1 g
    cases e1
    refine ⟨hand_quiet M N gr, fun _ S _ st y K hy => ?_⟩
    obtain ⟨x', e1, P⟩ := code S st K
    obtain rfl := hand_ret (e1.symm.trans hy)
    exact .inr ⟨rfl, K.live, K.keys, K.counts, K.coins, K.cells, K.masks, K.pads, ⟨K.logs.taken, K.logs.answered⟩, P⟩
  unfold toParty at g1
  cases he : k.procs n with
  | none =>
    rw [he] at g1
    refine quiet g1 fun _ st K => ⟨st.code, ?_, K.parties⟩
    show (pure (ofParty _ _ _ _ _) : Host c _) = _
    rw [(K.parties _ (.refl _)).noProc n he]; rfl
  | some e =>
  rw [he] at g1
  dsimp only at g1
  have party {st} (K : Coded D ω k st B) : ∃ m o y, st.code.procs n = some y ∧ NodeOk D (tableOf ω B.C) e m o y := by
    obtain ⟨m, o, h1, h2, -⟩ := (M.good _ (.refl _)).procs.ok n e he
    exact let ⟨y, h⟩ := (K.parties _ (.refl _)).procs n e he m o h1 h2; ⟨m, o, y, h⟩
  by_cases hb : Small b
  swap
  · rw [if_pos hb] at g1
    refine quiet g1 fun _ st K => ⟨st.code, ?_, K.parties⟩
    obtain ⟨_, _, y, hy, -⟩ := party K
    show (pure (ofParty _ _ _ _ _) : Host c _) = _
    rw [hy, ofParty, if_pos hb]
  rw [if_neg (not_not.2 hb), if_pos trivial] at g1
  by_cases hs : e.y.stage = .passed
  swap
  · have : handOff D.zero n e k b = pure (.error .Step, k) := by
      unfold handOff; revert hs; cases e.y.stage <;> intro hs <;> first | exact absurd rfl hs | rfl
    rw [this] at g1
    refine quiet g1 fun _ st K => ?_
    obtain ⟨_, _, y, hy, nk⟩ := party K
    exact ⟨st.code, hand_host hy hb (hand_early b hs hy nk _ _ _), K.parties⟩
  obtain ⟨o, outs, h1, J, sp, ⟨o₀, bl, same⟩, all⟩ := hand_passed M he hs
  have refuse {a} (no : (senderOf D.key e o outs).handOff D.O b = (.error a, senderOf D.key e o outs)) (S : D.Sound) (st) (K : Coded D ω k st B) :=
    hand_parties (k' := k) (B' := B) (G := []) (p := p) S M K he hb hs h1 J all (by rw [List.append_nil]; exact no) (.refl _) (.refl _) rfl (.refl _)
      (by rw [List.append_nil]; exact (update_eq_self_iff.2 he.symm).symm) rfl
  unfold handOff at g1
  rw [hs, bl] at g1
  cases hq : readRequest b with
  | none =>
    rw [hq] at g1
    exact quiet g1 (refuse (by unfold Sender.handOff; rw [if_neg (fun h => h rfl), hq]))
  | some q =>
  rw [hq] at g1
  dsimp only at g1
  by_cases t1 : q.Rules (c.setting e.r 0) ∧ e.j ∈ q.A (c.setting e.r 0) ∧ ∀ g ∈ q.groups, g.val < e.t.val ∧ g.val ∉ e.spent
  swap
  · rw [if_pos t1] at g1
    exact quiet g1 (refuse (by
      unfold Sender.handOff; rw [if_neg (fun h => h rfl), hq]
      exact if_neg fun ⟨a, b, d⟩ => t1 ⟨a, b, hand_test.1 d⟩))
  rw [if_neg (not_not.2 t1)] at g1
  obtain ⟨R, me, fr⟩ := t1
  obtain ⟨I, hI, vI⟩ := groups_fin fun g hg => (fr g hg).1
  have gI : q.groups.map (·.val) = I.map (·.val) := by rw [hI, List.map_map]; exact List.map_congr_left vI
  have eo : (q.groups.filterMap fun g => if h : g.val < e.t.val then some (o₀ ⟨_, h⟩) else none) = I.map o₀ := by
    rw [hI, List.filterMap_map, ← List.filterMap_eq_map]
    refine List.filterMap_congr fun i hi => ?_
    have := vI i hi
    rw [Function.comp, dif_pos (by rw [this]; exact i.2)]
    exact congrArg (some ∘ o₀) (Fin.ext this)
  have e1 : ((I.map o₀).flatMap fun z => (readyOf z).shown) = I.flatMap fun i => (readyOf (outs i)).shown := by
    rw [List.flatMap_map]
    exact List.flatMap_congr fun i _ => by simp only [Ready.shown, readyOf, (same i).1, (same i).2]
  have e2 : (I.map o₀).map (pubOf (p := c.p)) = I.map fun i => pubOf (outs i) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => by funext l; simp only [Function.comp, pubOf, (same i).1, (same i).2]
  have ei : handInput D.zero e q = [ofFn (dig e.r), e.y.rid, q.bytes, I.flatMap fun i => (readyOf (outs i)).shown] := by
    unfold handInput; rw [bl]; dsimp only; rw [eo, e1]
  rw [eo, e1, e2] at g1
  generalize hi : [ofFn (dig e.r), e.y.rid, q.bytes, I.flatMap fun i => (readyOf (outs i)).shown] = inp at g1 ei
  have hw : let w := whereOf D.zero k (.inl ⟨.handOff n b, p⟩)
      w.labelIn = some <$> use (.dig (label "label", inp)) ∧ w.S = q.S (c.setting e.r 0) ∧ w.run = some e.r := by
    subst ei; simp only [whereOf, he, hq]; exact ⟨trivial, rfl, trivial⟩
  have W : Steady.Places D.u τ Grows _ := steady_grows.whereOf D.zero k (.inl ⟨.handOff n b, p⟩)
  generalize whereOf D.zero k (.inl ⟨.handOff n b, p⟩) = w at g1 hw W
  obtain ⟨⟨l, k₁⟩, B₁, t₃, g2, g6⟩ := serves_bind.1 g1
  clear g1
  obtain ⟨e3, rfl, rfl⟩ := go_hashed g2
  cases e3
  dsimp only at g6
  have len : q.groups.length = (I.map outs).length := by rw [hI]; simp
  obtain ⟨s1, s2⟩ := shown_lanes (I.map outs) len
  rw [List.flatMap_map] at s1
  rw [List.map_map] at s2
  have st₁ : Stable k { k.list q.nonces with seen := ((label "label", inp), D.u (.dig (label "label", inp))) :: (k.list q.nonces).seen } :=
    Stable.of (List.prefix_append _ _) rfl rfl (fun _ => rfl) List.prefix_rfl (fun _ h => h) List.prefix_rfl (List.subset_cons_self _ _)
  generalize hk₁ : ({ k.list q.nonces with seen := ((label "label", inp), D.u (.dig (label "label", inp))) :: (k.list q.nonces).seen } : Notes c) = k₁ at g6 st₁
  have G₀ := M.good _ (.refl _)
  obtain ⟨z, hz, z1, z2, fresh⟩ : ∃ z : Spoken c, (k.labels.find? (·.1 = inp)).getD (inp, ⟨e.rid, k₁.request e.r q, I.map fun i => pubOf (outs i)⟩) = z ∧
      z.1 = inp ∧ z.2 = ⟨e.rid, k₁.request e.r q, I.map fun i => pubOf (outs i)⟩ ∧ (z ∉ k.labels → inp ∉ k.labels.map (·.1)) := by
    generalize fd : List.find? _ k.labels = fo
    rcases fo with _ | y
    · exact ⟨_, rfl, rfl, rfl, fun _ m => let ⟨y, hy, e⟩ := List.mem_map.1 m; List.find?_eq_none.1 fd y hy (decide_eq_true e)⟩
    have hy := List.mem_of_find?_eq_some fd
    have y1 : y.1 = inp := by simpa using List.find?_some fd
    refine ⟨y, rfl, y1, ?_, fun m => (m hy).elim⟩
    obtain ⟨⟨S, q', rid, lane, f1, f2, f3, -, f5, f6, f7, f8⟩, -⟩ := G₀.labels.formed y hy
    rw [y1, ← hi] at f3
    simp only [List.cons.injEq, and_true] at f3
    obtain ⟨a1, rfl, a3, a4⟩ := f3
    obtain rfl : q = q' := (Request.bytes_inj (a := []) (b := []) (Hand.readRequest_some hq).1 f1 (by simpa using a3)).1
    have rid := hand_rid M f5 J.rid
    obtain rfl := Hand.shownBytes_injective (s1.trans a4)
    obtain ⟨y₁, ρ, rq, pb⟩ := y
    obtain rfl : ρ = e.rid := rid
    obtain rfl : rq = k₁.request e.r q := f7.trans (Notes.request_mono st₁ f2 f1 f6).symm
    obtain rfl : pb = I.map fun i => pubOf (outs i) := f8.trans s2.symm
    rfl
  rw [hz] at g6
  obtain ⟨Tf, B₂, t₄, g3, g7⟩ := serves_bind.1 g6
  clear g6
  obtain ⟨eT, rfl, gr₃⟩ := go_fetch g3
  obtain ⟨out, B₃, t₅, g4, g8⟩ := serves_bind.1 g7
  clear g7
  obtain ⟨e4, rfl, rfl⟩ := serves_pure.1 g8
  obtain ⟨rfl, ek⟩ := Prod.mk.inj e4
  replace g4 := go_play.1 g4
  obtain ⟨-, ex⟩ := M.solid.back g4
  obtain ⟨eC, g5⟩ := (go_back rfl rfl).1 g4
  obtain ⟨le, un⟩ := cached_under g5
  have rq : z.2.req = k₁.request e.r q := by rw [z2]
  have gz : z.2.req.groups = I.map (·.val) := rq ▸ gI
  have free : ∀ g ∈ z.2.req.groups, (n, g) ∉ B₂.s.spent := fun g hg hn => by
    rw [rq] at hg
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hg; exact (fr y hy).2 ((sp _).2 hn)
  have zl : z.2 = ⟨e.rid, z.2.req, I.map fun i => pubOf (outs i)⟩ := by rw [rq, z2]
  obtain ⟨es, msgs⟩ := hand_move (g := 0) h1 (all _ (.refl _)).1 (all _ (.refl _)).2 I gz
    ⟨rq ▸ requestOf_rules R, rq ▸ mem_senders.2 me, free⟩ un z.2 zl
  have fill := hand_fill hw.1 hw.2.1 hw.2.2 (G := z.2.req.groups) (lab := z.2) (a := e.j)
    ((hand_asks h1 (all _ (.refl _)).1 (all _ (.refl _)).2 I gz).mono fun _ ⟨g, hg, j, hj, h⟩ =>
      ⟨g, hg, j, hj, h.trans (congrArg (fun x : Label c.p => (Oracle.stream x g e.j j : Oracle c.p lock)) zl.symm)⟩) g5
  have hj := (counted_of G₀.reach h1).1
  have ne : z.2.req.groups ≠ [] := (rq ▸ requestOf_rules R : z.2.req.Rules).1
  have new (y) (hy : (e.j, y) ∈ k.spoken) : y.2 ≠ z.2 := fun ey => by
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ ne
    exact free g hg (hand_spent G₀.reach h1 (by rw [zl]) (ey ▸ (G₀.labels.spoken _ _ hy).2.1) g hg)
  have other (y) (hy : ∀ lab g a j, y ≠ .stream lab g a j) : B₃.T y = B₂.T y := by
    rcases h : B₃.T y with _ | u
    · rcases h' : B₂.T y with _ | u
      · rfl
      · rw [le _ _ h'] at h; cases h
    · rcases fill y u h with h' | ⟨_, _, _, _, e, -⟩
      exacts [h'.symm, absurd e (hy _ _ _ _)]
  have sb : Stable k k' := N.2.2.2.2.2
  have kp : k'.procs = update k.procs n (some { e with spent := e.spent ++ q.groups.map (·.val) }) := by rw [← ek]
  have kl : k'.labels = if z ∈ k.labels then k.labels else k.labels ++ [z] := by rw [← ek]
  have ks : k'.spoken = (e.j, z) :: k.spoken := by rw [← ek]
  have kr : k'.request e.r q = k₁.request e.r q ∧ k'.strange = k.strange ++ q.nonces ∧ k'.echoes = k.echoes ∧ k'.signers = k.signers ∧
      k'.stored = k.stored ∧ k'.taken = k.taken ∧ k'.helpers = k.helpers ∧ k'.nonces = k.nonces := by
    rw [← ek, ← hk₁]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have formed : Formed D k' z (q.S (c.setting e.r 0)) := by
    have r1 : z.2.rid = e.rid := by rw [zl]
    have r2 : z.2.rid.run = e.r := by rw [r1]; rfl
    refine ⟨q, e.y.rid, fun p => lanesOf' (I.map outs)[p], (Hand.readRequest_some hq).1, r2 ▸ R, by rw [z1, r2, s1, ← hi], by rw [r2],
      r1 ▸ J.rid.mono sb, kr.2.1 ▸ List.subset_append_right _ _, by rw [r2, kr.1, rq], by rw [z2]; exact s2⟩
  have zL : z ∈ k'.labels := by rw [kl]; split_ifs with m; exacts [m, by simp]
  have cached (g) (hg : g ∈ z.2.req.groups) (j) (h : j ∈ z.2.req.signers) (hc : j ∉ c.Cs) : (B₃.T (.stream z.2 g e.j j)).isSome := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (gz ▸ hg)
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hi
    obtain ⟨rs, -, hr⟩ := (List.forall₂_iff_get.1 msgs).2 a ha (msgs.length_eq ▸ ha)
    have := hr j h
    rw [if_neg hc] at this
    exact Option.isSome_iff_exists.2 ⟨_, this⟩
  have sd (a y) : (a, y) ∈ B₃.s.said ↔ (a = e.j ∧ y = .label z.2) ∨ (a, y) ∈ B₂.s.said := by rw [es]; simp
  have labels : Labels D k' B₃.s B₃.T t' := by
    have L := G₀.labels
    refine ⟨?_, fun y hy => ?_, fun a y hy => ?_, fun a y y' h h' ey => ?_, fun a lab hl => ?_, fun lab g a j h => ?_⟩
    · rw [kl]; split_ifs with m
      · exact L.nodup
      · rw [List.map_append]
        exact List.nodup_append.2 ⟨L.nodup, List.nodup_singleton _, fun a ha b hb e => fresh m (by
          rw [← z1, ← show b = z.1 from List.mem_singleton.1 hb, ← e]; exact ha)⟩
    · have old (hy : y ∈ k.labels) := And.imp (fun ⟨S, h⟩ => (⟨S, h.mono sb⟩ : ∃ S, Formed D k' y S)) (gr.read.subset ·) (L.formed y hy)
      rw [kl] at hy; split_ifs at hy
      · exact old hy
      · refine (List.mem_append.1 hy).elim old fun hy => List.mem_singleton.1 hy ▸ ⟨⟨_, formed⟩, ?_⟩
        exact z1 ▸ gr₂.read.subset ((steady_grows.back W _ _ _ _ _ _ g4).read.subset (gr₃.read.subset List.mem_cons_self))
    · rcases List.mem_cons.1 (ks ▸ hy) with h | h
      · cases h; exact ⟨zL, (sd _ _).2 (.inl ⟨rfl, rfl⟩), cached⟩
      · obtain ⟨a1, a2, a3⟩ := L.spoken a y h
        exact ⟨sb.lists.1.subset a1, (sd _ _).2 (.inr a2), fun g hg j hj hc => le.isSome (a3 g hg j hj hc)⟩
    · rcases List.mem_cons.1 (ks ▸ h) with h | h <;> rcases List.mem_cons.1 (ks ▸ h') with h' | h'
      · cases h; cases h'; rfl
      · cases h; exact absurd ey.symm (new _ h')
      · cases h'; exact absurd ey (new _ h)
      · exact L.once a y y' h h' ey
    · rcases (sd _ _).1 hl with ⟨rfl, h⟩ | h
      · cases h
        refine ⟨?_, z, ks ▸ List.mem_cons_self, rfl⟩
        rw [zl]; exact fun e => ne (by rw [gz, List.map_eq_nil_iff.1 e]; rfl)
      · exact let ⟨a1, y, a2, a3⟩ := L.said a lab h; ⟨a1, y, sb.lists.2.1 a2, a3⟩
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
      rcases fill _ u hu with h | ⟨g', hg, j', -, e, -⟩
      · exact let ⟨y, a1, a2⟩ := L.streams lab g a j (by rw [h]; rfl); ⟨y, sb.lists.2.1 a1, a2⟩
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := Oracle.stream.inj e; exact ⟨z, ks ▸ List.mem_cons_self, rfl, hg⟩
  refine ⟨⟨N.1, N.2.1, N.2.2.1, N.2.2.2.2.1, N.2.2.2.1, fun ρ tk u a b h => let ⟨rid, h⟩ := M.cells ρ tk u a b (eC ▸ h); ⟨rid, h.mono sb⟩,
    fun C' lc => ?_⟩, fun ht S _ st y K hy => ?_⟩
  · have G := M.good C' (eC ▸ lc)
    refine ⟨N.2.1.later lc, ⟨fun m e' he' => ?_, fun a rid V => by rw [sd, kr.2.2.1, ← G.procs.echoes]; simp⟩, labels,
      G.signers.frame G.reach ex sb kr.2.2.2.1 kr.2.2.2.2.1 kr.2.2.2.2.2.1 (by rw [es]) (by rw [es]) (by rw [es]) (by rw [es]; exact ⟨rfl, rfl, rfl⟩)⟩
    rw [kp] at he'
    by_cases hm : m = n
    · subst hm
      rw [update_self] at he'
      cases he'
      obtain ⟨mm, o', a1, a2, a3, ⟨b1, b2, b3, b4⟩, a5, a6, a7, a8⟩ := G.procs.ok m e he
      obtain ⟨y, b5, b6⟩ := Option.map_eq_some_iff.1 b4
      refine ⟨mm, o', by rw [es]; exact a1, helperKey_stable _ _ _ ex (fun y hy => (G.reach.core.key y hy).counted) a2, a3,
        ⟨b1, b2, b3, Option.map_eq_some_iff.2 ⟨y, find_prefix sb.lists.2.2.2.1 b5, b6⟩⟩, a5, fun h => ?_,
        ⟨a7.1, fun a b => ex.said.subset (a7.2 a b)⟩, fun g => ?_⟩
      · obtain ⟨l, j⟩ := a6 h
        have j := j.frame sb le (eC ▸ Cells.Le.refl _ : B₂.C.Le B₃.C)
        exact ⟨⟨l.1, l.2, l.3, l.4, l.5, l.6, l.7, l.8, l.9⟩, ⟨j.1, j.2, j.3, j.4, j.5⟩⟩
      · rw [es, List.mem_append, List.mem_append, a8, gI, gz]; simp
    · rw [update_of_ne hm] at he'
      exact (G.procs.ok m e' he').frame G.reach ex (by rw [es]) (fun g => by rw [es]; simp [Ne.symm hm]) sb le (eC ▸ Cells.Le.refl _)
  generalize hl : (D.u (.dig (label "label", inp)) : Dig) = l at *
  have kz (j : Fin c.N) (hc : j ∈ c.Cs) : D.key e.r (.inl e.j) (.inr j) = D.zero e.r (.inl e.j) (.inr j) := S.bad _ _ (.inr j) (.inr hc)
  have value (g : ℕ) (j : Fin c.N) (hc : j ∉ c.Cs) (u : Share c.N) (hu : B₃.T (.stream z.2 g e.j j) = some u) : ∀ i < (c.setting e.r 0).width,
      (u.flat (q.S (c.setting e.r 0))).getD i 0 = GyreHelped.masks D.O (ofFn (D.key e.r (.inl e.j) (.inr j))) e.j j l g i := fun i lt => by
    rcases fill (.stream z.2 g e.j j) u hu with h | ⟨g', -, j', -, e', h⟩
    · obtain ⟨y, a1, a2, -⟩ := G₀.labels.streams _ _ _ _ (by rw [h]; rfl)
      exact absurd a2 (new y a1)
    · cases e'
      rw [eq_of_heq (h ht)]
      exact (congrArg (List.getD · i 0) (hand_shareIn (c := c) R.facts.2.2.2.2.1 _)).trans
        ((hand_flat R _ lt).trans (congrFun (hand_hidMask S hj hc _ _) i))
  replace eT : Tf = D.fetched e.r (handList D e.r e.j (q.S (c.setting e.r 0)) q.groups l) := eT
  have macs (j : Fin c.N) (m : j ∈ q.S (c.setting e.r 0)) : GyreHelped.mac D.O (ofFn (D.key e.r (.inl e.j) (.inr j))) e.j j l =
      GyreHelped.mac (oraclesOf Tf) (ofFn (D.zero e.r (.inl e.j) (.inr j))) e.j j l := eT ▸ hand_mac S hj m
  have vals : (I.flatMap fun i => (senderOf D.key e o outs).sent D.O q l i.val (readyOf (outs i))) = out.flatMap (Share.flat (q.S (c.setting e.r 0))) := by
    refine hand_values rfl R (rq := z.2.req) (by rw [rq]; rfl) (by rw [rq]; rfl) I (List.forall₂_iff_get.2 ⟨msgs.length_eq, fun a a1 a2 => ?_⟩)
    obtain ⟨rs, em, hr⟩ := (List.forall₂_iff_get.1 msgs).2 a a1 a2
    refine ⟨rs, em, fun j m i lt => ?_⟩
    have := hr j (rq ▸ mem_signers.2 m)
    split_ifs at this with hc
    · rw [this]
      refine (hand_flat R _ lt).trans ?_
      rw [kz j hc]
      have gm : ((I.get ⟨a, a1⟩).val : Fq) ∈ q.groups := by rw [hI]; exact List.mem_map_of_mem (List.get_mem ..)
      rw [eT]
      exact congrFun (hand_mask gm m hc) i
    · exact value _ j hc _ this i lt
  have spec := handOff_ok (key := D.key) (o := o) D.O (outs := outs) hq R me fr I hI vI
  dsimp only at spec
  rw [hi, show D.O.digest (label "label") inp = l from hl, vals, List.flatMap_congr macs] at spec
  obtain ⟨x', e5, P⟩ := hand_parties (p := p) S M K he hb hs h1 J all spec sb ex (by rw [es]) le kp kr.2.2.2.1
  obtain rfl := hand_ret (e5.symm.trans hy)
  refine .inr ⟨rfl, K.live, ⟨by rw [es]; exact K.keys.same, fun a y hy => ?_⟩, ⟨K.counts.1.trans kr.2.2.2.2.2.2.1.symm, K.counts.2.trans kr.2.2.2.2.2.2.2.symm⟩,
    K.coins.frame sb le fun _ _ => other _ nofun, eC ▸ K.cells.frame sb, fun lab g a j u hu => ?_,
    K.pads.frame sb ⟨fun _ => other _ nofun, fun _ => other _ nofun, fun _ => other _ nofun, fun _ => other _ nofun⟩,
    K.logs.frame sb (by rw [es]) (by rw [es]) (fun _ h => h) fun _ h => h, fun C' lc => P C' (eC ▸ lc)⟩
  · rw [sd, K.keys.said a y hy]
    exact ⟨.inr, fun h => h.resolve_left fun h => by rw [h.2] at hy; exact hy⟩
  · rcases fill _ u hu with h | ⟨g', hg, j', hc, e', -⟩
    · obtain ⟨y, S', a1, a2, a3, a4, a5⟩ := K.masks lab g a j u h
      exact ⟨y, S', sb.lists.2.1 a1, a2, a3, a4.mono sb, a5⟩
    · cases e'
      have r2 : z.2.rid.run = e.r := by rw [zl]; rfl
      refine ⟨z, _, ks ▸ List.mem_cons_self, rfl, hg, formed, ?_⟩
      rw [r2, labelAt, z1, show D.O.digest (label "label") inp = l from hl]
      exact value _ _ hc u hu
end Refine.GyreHelpedBatch.Play.Hashed
