import Refine.GyreHelpedBatch.Proof.Play.BatchSpeak
import Refine.GyreHelpedBatch.Main.Pack
import Refine.GyreHelpedBatch.Main.Deal
import Refine.GyreHelpedBatch.Main.Check
/-! # One round of a helper: the call and the invariant -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

variable {O key} {ω : Table c.p lock} {n : ℕ} {g : F11} {T : Tab c} {s s' : Rec c} {e : Entry c} {k : Book c} {x : Code c} {b : Bytes}
/-- The oracles of a call of helper `n`. -/
def callO (O : Oracles) (key : Keys c) (ω : Table c.p lock) (n : ℕ) (e : Entry c) (coin : Option (Inp × Engine.Ext Fq))
    (forged : List (Inp × Bytes)) : Oracles :=
  forged.foldl (setMac c) (withCoin O key ω n e (coin.toList.map fun x => (x.1, fun k => (ofFn x.2).getD k 0)))
theorem has_callO (who coin forged) : Has T (ideal O key ω g who (.helper n e coin forged)) (callO O key ω n e coin forged) := has_pure
theorem batch_macs (O : Oracles) (u : List (Inp × Bytes)) :
    (u.foldl (setMac c) O).digest = O.digest ∧ (u.foldl (setMac c) O).values = O.values := by
  induction u generalizing O with
  | nil => exact ⟨rfl, rfl⟩
  | cons x u ih => exact ih _
theorem batch_mac_miss (O : Oracles) {u : List (Inp × Bytes)} {l p} (h : ∀ x ∈ u, x.1 ≠ (l, p)) : (u.foldl (setMac c) O).short l p = O.short l p := by
  induction u generalizing O with
  | nil => rfl
  | cons x u ih =>
    rw [List.foldl_cons, ih _ fun y hy => h y (List.mem_cons_of_mem _ hy)]
    exact if_neg (h x List.mem_cons_self).symm
theorem batch_mac_hit (O : Oracles) {u : List (Inp × Bytes)} {z} (h : z ∈ u) (same : ∀ x ∈ u, x.1 = z.1 → x.2 = z.2) :
    (u.foldl (setMac c) O).short z.1.1 z.1.2 = fix 32 (c.alt z.2) := by
  induction u generalizing O with
  | nil => cases h
  | cons x u ih =>
    rw [List.foldl_cons]
    by_cases later : ∃ y ∈ u, y.1 = z.1
    · obtain ⟨y, hy, e⟩ := later
      obtain rfl : y = z := Prod.ext e (same y (List.mem_cons_of_mem _ hy) e)
      exact ih _ hy fun w hw => same w (List.mem_cons_of_mem _ hw)
    · obtain rfl : z = x := (List.mem_cons.1 h).resolve_right fun m => later ⟨z, m, rfl⟩
      rw [batch_mac_miss _ fun y hy e => later ⟨y, hy, e⟩]
      exact if_pos rfl
theorem callO_serves (hj : e.j ∉ c.Ch) {coin} (hc : ∀ z ∈ coin, z.1.1 ≠ label "deal") (spoil) :
    Serves O key ω n e (callO O key ω n e coin spoil) := by
  have := serves_withCoin (O := O) (key := key) (ω := ω) (n := n) hj (more := coin.toList.map fun x => (x.1, fun k => (ofFn x.2).getD k 0))
    fun z hz => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz; exact hc y (Option.mem_toList.1 hy)
  obtain ⟨e1, e2⟩ := batch_macs (c := c) (withCoin O key ω n e (coin.toList.map fun x => (x.1, fun k => (ofFn x.2).getD k 0))) spoil
  unfold callO
  exact ⟨e1 ▸ this.nonce, e1 ▸ this.batch, e1 ▸ this.common, e2 ▸ this.deal⟩
theorem callO_short (coin) : (callO O key ω n e coin []).short = O.short := foldl_short _ _
theorem callO_coin {coin} (hc : ∀ z ∈ coin, z.1.1 ≠ label "deal") :
    ∀ z ∈ coin, ∀ i : Fin 16, (callO O key ω n e coin []).values z.1.1 z.1.2 i = z.2 i := by
  rintro z rfl i
  have : (callO O key ω n e (some z) []).values z.1.1 z.1.2 = fun k => (ofFn z.2).getD k 0 :=
    foldl_hit _ (List.mem_append_right _ (by simp)) fun y hy same => by
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := mem_dealt.1 hy
        exact absurd (congrArg Prod.fst same).symm (hc z rfl)
      · obtain rfl := List.mem_singleton.1 hy; rfl
  rw [this]; exact getD_fin _ _
theorem callO_forges {u : List (Inp × Bytes)} (h : ∀ z ∈ u, z.2.length = 32 ∧ ∀ z' ∈ u, z'.1 = z.1 → z'.2 = z.2) (coin) :
    Forges O (callO O key ω n e coin u) u := by
  refine ⟨fun z hz => ?_, fun e => e ▸ callO_short _⟩
  rw [callO, batch_mac_hit _ hz (h z hz).2, ofFn_fix _ _ (c.alt_ne _ (h z hz).1).1]
  exact (c.alt_ne _ (h z hz).1).2
theorem sent_eq {r : core.result.Result (alloc.vec.Vec U8) Abort} {v} (h : Gives Sent r v) : sent (bytes ·.val) r = v := by
  cases r <;> cases v <;> first | exact h.elim | exact congrArg _ h
theorem Up.live {pk} (h : Up O key ω n pk s e) (ho : ∀ x f, nodeOf O key ω pk e = .list x f → e.own = x.map (·.1)) :
    Live O key ω e (procOf O key e pk) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h.deals, ho⟩

/-- The end of a round: the crate's call gives the book's reply, and the invariant holds again. -/
theorem round_close [Wide] (G : Good O key ω T k s x) (hk : k.procs n = some e) (hb : Small b) {o}
    (ho : helperKey GyreHelped.expand slots ω s e.j e.r = some o) (rc : Reach ω s' ∧ Extends s s') {L : List (Fin c.M × Rid c.p × List (Engine.Input c.k))}
    (mv : Moved n s s' (L.map fun z => (z.1, .echo z.2.1 z.2.2))) {ns y' own v h O'} (hid : Has T (ideal O key ω g none h) O') (hne : h ≠ .skip)
    (nonce : (partOf key (o.rho, o.t) e).nonce O' = ofFn (nonceAt n e.given.2))
    (pre : e.y.stage = .running ∨ e.y.stage = .passed → Serves O key ω n e O')
    (post : y'.stage = .running ∨ y'.stage = .passed → Serves O key ω n { e with ns := ns, y := y', own := own } O')
    (spec : e.y.round O' (partOf key (o.rho, o.t) e) b = (v, y'))
    (still : e.y.stage = .passed → s' = s ∧ ns = e.ns ∧ y' = e.y ∧ own = e.own)
    (early : y'.stage = .start ∨ y'.stage = .nonces → s' = s ∧ (e.y.stage = .start ∨ e.y.stage = .nonces) ∧ y' = { Helper.new c.g with stage := y'.stage })
    (late : e.y.stage ≠ .passed → y'.stage = .running ∨ y'.stage = .passed → Up O key ω n (o.rho, o.t) s' { e with ns := ns, y := y', own := own } ∧
      (∀ x f, nodeOf O key ω (o.rho, o.t) { e with ns := ns, y := y', own := own } = .list x f → own = x.map (·.1)) ∧
      (y'.stage = .passed → (nodeOf O key ω (o.rho, o.t) { e with ns := ns, y := y', own := own }).Passed) ∧
      ((∃ f, nodeOf O key ω (o.rho, o.t) { e with ns := ns, y := y', own := own } = .echo f) → (e.j, Said.echo ⟨e.r, e.t, ns⟩ y'.view) ∈ s'.said)) :
    Follows' O key ω T x g (.round n b) v h
      { k with procs := update k.procs n (some { e with ns := ns, y := y', own := own }), echoes := L ++ k.echoes } s' := by
  obtain ⟨m, o', h1, h2, h3, h4, h5, h6, h7, h8⟩ := G.procs.ok n e hk
  obtain rfl : o = o' := Option.some.inj (ho.symm.trans h2)
  have hj : e.j ∉ c.Ch := by
    obtain ⟨j, e1, e2, -⟩ := G.reach.basic.batches n _ h1
    exact Sum.inl.inj (h3.1.symm.trans e1) ▸ e2
  obtain ⟨m', g1, gr⟩ := rc.2.batches n m h1
  have good (x' : Code c) (c1 : x'.signers = x.signers) (c2 : ∀ i ≠ n, x'.procs i = x.procs i)
      (c3 : ∀ y ∈ x'.procs n, NodeOk O key ω n { e with ns := ns, y := y', own := own } m' o y) : Good O key ω T
      { k with procs := update k.procs n (some { e with ns := ns, y := y', own := own }), echoes := L ++ k.echoes } s' x' := by
    obtain ⟨m₀, es⟩ := mv
    have sd (a z) : (a, z) ∈ s'.said ↔ (∃ u ∈ L, u.1 = a ∧ Said.echo u.2.1 u.2.2 = z) ∨ (a, z) ∈ s.said := by
      rw [es]; simp only [List.mem_append, List.mem_map, Prod.mk.injEq]
    refine ⟨rc.1, ⟨fun i e₁ he => ?_, fun i hi => ?_, fun a rid V => ?_⟩, G.labels.frame (fun a lab => by simp [sd]) rfl rfl,
      G.signers.frame G.reach rc.2 List.prefix_rfl rfl rfl (by rw [es]) (by rw [es]; exact ⟨rfl, rfl, rfl⟩) c1⟩
    · by_cases hi : i = n
      · subst hi
        obtain rfl : _ = e₁ := by simpa using he
        refine ⟨m', o, g1, helperKey_stable _ _ _ rc.2 (fun y hy => (G.reach.core.key y hy).counted) h2,
          ⟨gr.same.1.trans h3.1, gr.same.2.1.trans h3.2.1, gr.same.2.2.1.trans h3.2.2.1, gr.same.2.2.2.trans h3.2.2.2⟩,
          fun st => ?_, fun st => ?_, ⟨fun st => ?_, fun st => ?_⟩, fun u => by rw [es]; exact h7 u, c3⟩
        · obtain ⟨rfl, f1, f2⟩ := early st
          obtain rfl : m = m' := Option.some.inj (h1.symm.trans g1)
          exact ⟨(h4 f1).1, f2, (h4 f1).2.2⟩
        · by_cases ps : e.y.stage = .passed
          · obtain ⟨rfl, rfl, rfl, rfl⟩ := still ps
            obtain rfl : m = m' := Option.some.inj (h1.symm.trans g1)
            exact h5 st
          · obtain ⟨u, f1, -⟩ := late ps st
            obtain rfl := Option.some.inj (u.proc.symm.trans g1)
            exact u.live f1
        · by_cases ps : e.y.stage = .passed
          · obtain ⟨rfl, rfl, rfl, rfl⟩ := still ps
            obtain rfl : m = m' := Option.some.inj (h1.symm.trans g1)
            exact h6.1 st
          · obtain ⟨u, -, f2, -⟩ := late ps (.inr st)
            obtain rfl := Option.some.inj (u.proc.symm.trans g1)
            exact f2 st
        · by_cases ps : e.y.stage = .passed
          · obtain ⟨rfl, rfl, rfl, rfl⟩ := still ps
            cases ps.symm.trans st
          · obtain ⟨u, -, -, f2⟩ := late ps (.inl st)
            obtain rfl := Option.some.inj (u.proc.symm.trans g1)
            exact f2
      · exact (G.procs.ok i e₁ (by simpa [hi] using he)).frame G.reach rc.2 (by rw [es]; exact List.getElem?_set_ne (Ne.symm hi))
          (fun u => by rw [es]) (c2 i hi)
    · have ne : i ≠ n := fun z => by simp [z] at hi
      rw [c2 i ne]; exact G.procs.none i (by simpa [ne] using hi)
    · rw [sd, G.procs.echoes, List.mem_append]
      refine or_congr ⟨fun ⟨u, hu, e1, e2⟩ => ?_, fun hu => ⟨_, hu, rfl, rfl⟩⟩ Iff.rfl
      obtain ⟨rfl, rfl⟩ := Said.echo.inj e2
      exact e1 ▸ hu
  refine .inr ⟨hne, O', hid, ?_⟩
  rcases hx : x.procs n with _ | y
  · exact ⟨none, x, by simp only [act, hx], by simp, good x rfl (fun _ _ => rfl) (by simp [hx])⟩
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h8 y hx
  obtain ⟨sl, e1, rfl, e3⟩ := slice?_small hb
  have i1 := inv_congr n4 ((serves_base hj).part_nonce.trans nonce.symm) fun st => (serves_base hj).near (pre st)
  obtain ⟨⟨r, z⟩, e4, r1, r2⟩ := WP.spec_imp_exists (@round_spec _ (calls O') O' (draws_calls O') _ _ _ _ _ _ _ _ _ (packs inferInstance).2.1 deals checks n3 i1 sl e3)
  rw [spec] at r1 r2
  refine ⟨some v, { x with procs := update x.procs n (some { y with helper := z }) }, ?_, by simp,
    good _ rfl (fun i hi => by simp [hi]) fun y₁ hy => ?_⟩
  · simp only [act, hx, e1, need, bind_tc_ok]
    erw [e4]
    rw [bind_tc_ok, ← (show _ = v from sent_eq r1)]
    rfl
  · obtain rfl : _ = y₁ := by simpa using hy
    refine ⟨n1, n2, n3, inv_congr r2 (nonce.trans (serves_base (e := { e with ns := ns, y := y', own := own }) hj).part_nonce.symm)
      fun st => (post st).near (serves_base hj), n5, fun u hu => ?_⟩
    obtain ⟨ps, rest⟩ := n6 u hu
    obtain ⟨rfl, rfl, rfl, rfl⟩ := still ps
    obtain rfl : m = m' := Option.some.inj (h1.symm.trans g1)
    exact ⟨ps, rest⟩
end Refine.GyreHelpedBatch.Play
