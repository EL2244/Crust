import Coordinator.DFaceC
import Honest.FPh2
import Honest.FPh1
import Honest.LMask
import Honest.BOut
/-! Strings of tags, the request and the counted opening. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {Q : SP} {i : Place}

theorem fa_cut {G : List Place} {f : Place → Bytes} {n : Nat} (h : ∀ j ∈ G, (f j).length = n) (rest : Bytes) {j : Place} (hj : j ∈ G) :
    cut (G.flatMap f ++ rest) (n * G.idxOf j) n = f j := by
  have hl : G.idxOf j < G.length := List.idxOf_lt_length_of_mem hj
  have := Hon.cut_flatten (l := G.map f) (n := n) (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h a ha) [] rest
    (k := G.idxOf j) (by simpa using hl)
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at this
  rw [List.flatMap_def, this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl, List.getElem_idxOf]; rfl
theorem fa_slab {b x : Bytes} {y n : Nat} (e : cut b y n = x) (l : x.length = n) : slab b y n = x := by
  subst e
  refine List.ext_getElem (by rw [l]; exact PB.Alg.tab_len _ _) fun t h1 h2 => ?_
  have a : y + t < b.length := by simp only [cut, List.length_take, List.length_drop] at h2; omega
  simp only [slab, tab, cut, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem a, Option.getD_some]
theorem fa_mem {u : Place} : u ∈ s.peers i ↔ u ∈ s.S ∧ u ≠ i := by
  unfold Sheet.peers; rw [List.mem_filter, decide_eq_true_iff]
theorem fa_peers (nd : s.S.Nodup) (hi : i ∈ s.S) : (s.peers i).length = s.S.length - 1 := by
  have : s.peers i = s.S.erase i := by
    rw [nd.erase_eq_filter]; exact List.filter_congr fun a _ => by simp only [ne_eq, decide_not, bne, BEq.beq]
  rw [this, List.length_erase_of_mem hi]
theorem fa_octs {G : List Place} {f : Place → Bytes} {n : Nat} (h : ∀ j, Octs n (f j)) : Octs (n * G.length) (G.flatMap f) :=
  ⟨length_flat fun j _ => (h j).1, Hon.ib_flat fun j _ => (h j).2⟩
theorem fa_enc (v : List FP) (l : List (Place × Bytes)) :
    encM (({ ent := ⟨v, []⟩ } : Msg), l) = encP v ++ l.flatMap fun x => x.2.map (· % 256) := by
  have z : (ids.flatMap fun _ : Place => body Vec.nil ++ body Vec.nil) = [] := List.flatMap_eq_nil_iff.2 fun _ _ => rfl
  show body .nil ++ body ⟨v, []⟩ ++ body .nil ++ body .nil ++ ids.flatMap (fun _ : Place => body Vec.nil ++ body Vec.nil) ++ _ = _
  rw [z]
  show [] ++ (encP v ++ []) ++ [] ++ [] ++ [] ++ _ = _
  simp
/-- The process sits at place i among the holders of the sheet. -/
structure FaAt (U : Setup) (s : Sheet) (Q : SP) (i : Place) : Prop where
  kind : Q.hd.kind = .batch
  me : Q.i = i
  S : (U.par Q.hd).S = s.S
  f : (U.par Q.hd).f = s.f
theorem FaAt.G (h : FaAt U s Q i) : (Q.at U).G = s.S := by
  have k : ¬ Q.hd.kind = .reshare := by rw [h.kind]; decide
  show (if Q.hd.kind = .reshare then (U.par Q.hd).N else (U.par Q.hd).S) = _
  rw [if_neg k, h.S]
theorem FaAt.mates (h : FaAt U s Q i) : mates U Q.hd Q.i = s.peers i := by unfold RO.mates Sheet.peers; rw [h.S, h.me]
theorem FaAt.bound (h : FaAt U s Q i) : RO.bound U Q.hd Q.i s.ms = s.bound i := by unfold RO.bound Sheet.bound; rw [h.mates]
theorem FaAt.text (h : FaAt U s Q i) (v : List FP) (th : Y) (nm : Tn) (x : Vec) :
    encM (({ ent := ⟨v, []⟩ } : Msg), tagsFor o U Q th nm fun _ => x) = encP v ++ (s.peers i).flatMap fun u => tag o Q th nm i u u x := by
  rw [fa_enc]
  unfold Spec.tagsFor Spec.mkTags
  rw [h.G, h.me, List.map_map, List.flatMap_map]
  exact congrArg (encP v ++ ·) (Basics.flatMap_congr fun u _ => Hon.mod_octs (n := 32) (Hon.octs_take _ _))
theorem fa_asked {ms r : Bytes} (l : ms.length = 32) : i.val ∈ asked (ms ++ r) ↔ i ∈ inMask ms 16 := by
  unfold asked inMask
  rw [List.mem_filter, List.mem_filter, List.mem_range, decide_eq_true_iff]
  have e : i.val < 128 → (ms ++ r).getD (16 + i.val / 8) 0 = ms.getD (16 + i.val / 8) 0 := fun c => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  exact ⟨fun c => ⟨List.mem_finRange _, c.1, e c.1 ▸ c.2⟩, fun c => ⟨c.2.1, (e c.2.1).symm ▸ c.2.2⟩⟩
theorem fa_small {I : List Nat} (h : Shape I) (p : phNo I < 24) : ∀ c ∈ I, c < 2 ^ 16 := fun c hc => by
  obtain ⟨s1, s2, -, s4, s5, s6, -⟩ := h
  have ne : I ≠ [] := fun z => by rw [z] at s2; simp at s2
  rw [← List.dropLast_concat_getLast ne, List.mem_append] at hc
  rcases hc with hc | hc
  · have := s6 c hc; omega
  · rw [List.mem_singleton] at hc
    have : I.getLastD 0 = I.getLast ne := by rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne]; rfl
    unfold phNo at p; omega
/-- The request is begin on the fields of the sheet, or changes nothing. -/
theorem fa_req {req M pub yp : Bytes} (r : Reads s req M pub yp) (Q : SP) (i : Place) :
    (∀ y cs k, Q.dead = false → Q.rid = some y → Q.cs = some cs → Q.hd.kh = some k →
      serveS o U s (some Q) i (reqB s) = (outOf (begin o U Q cs k (decide (i ∈ inMask s.ms 16)) s.ms s.I s.M).1,
        some (begin o U Q cs k (decide (i ∈ inMask s.ms 16)) s.ms s.I s.M).2.1)) ∧
    ((¬ ∃ y cs k, Q.dead = false ∧ Q.rid = some y ∧ Q.cs = some cs ∧ Q.hd.kh = some k) → (serveS o U s (some Q) i (reqB s)).1 = []) := by
  obtain ⟨l, -, sh, p, em, mn⟩ := r.req
  have ce := Hon.codesOf_enc (fa_small sh p)
  have e : serveS o U s (some Q) i (reqB s) = (fun r : Res => (outOf r.1, some r.2.1)) (call o U Q
      (if i.val ∈ asked (s.ms ++ s.I.flatMap (le 2)) then .begin else .assist) (s.ms ++ s.I.flatMap (le 2)) s.M) := by
    by_cases c : i.val ∈ asked (s.ms ++ s.I.flatMap (le 2)) <;> simp [serveS, entryOf, reqB, c]
  rw [e]
  refine ⟨fun y cs k h0 h1 h2 h3 => ?_, fun n => ?_⟩
  · rw [Hon.p1_req h0 h1 h2 h3 (by have := ce.2; rw [List.length_append, l]; omega) (em ▸ mn), List.take_left' l, List.drop_left' l, ce.1,
      decide_eq_decide.2 (fa_asked l)]
  · have z : ∀ c : Entry, c = .begin ∨ c = .assist → ∀ a m, call o U Q c a m = still Q := fun c hc a m => by
      unfold call
      cases d : Q.dead with
      | true => simp
      | false =>
        rcases hc with rfl | rfl <;>
        · simp only [Bool.false_eq_true, if_false]
          split
          · next a1 a2 a3 => exact absurd ⟨_, _, _, d, a1, a2, a3⟩ n
          · rfl
    rw [z _ (by split <;> simp)]; rfl
theorem fa_call (p r : Nat) (x : Bytes) : serveS o U s (some Q) i (8 :: p :: r :: x) =
    (outOf (call o U Q .phase (p :: r :: x) []).1, some (call o U Q .phase (p :: r :: x) []).2.1) := by
  simp [serveS, entryOf]
theorem fa_tab {n : Nat} (g : Nat → FP) : tab n ((tab n g).getD · 0) = tab n g := (eq_tab (PB.Alg.tab_len _ _)).symm
/-- A reply on the list of the family g is read, and it counts if enough tags are valid. -/
theorem fa_echo (hs : SOk s) (h : FaAt U s Q i) (hi : i ∈ s.S) {g : Nat → FP → FP} (hg : ∀ t, IsPoly (s.f + 1) (g t)) (k : Nat) {key : Nat}
    {τ : Place → Bytes} (hτ : ∀ u, Octs 32 (τ u)) {x : Bytes} (hx : Octs key x) :
    let c := fun y => tab (s.len k) (g · y); let tg := fun u => if u ∈ s.peers i then τ u else []
    (echoPlan U Q (s.len k, 0) key 0).read (echoB s c k τ x i) = some (⟨⟨comB s c k, Hon.noPriv⟩, tg⟩, x, []) ∧
    (valV s.S (comB s c k).ents (s.len k, 0)).p = c 0 ∧ ∀ th nm,
      (Counted (U.par Q.hd) Q.i ⟨c (ptP i), []⟩ (s.len k) (comB s c k) (checks o Q th nm (U.par Q.hd).S (comB s c k).ents tg) ↔
        2 * s.f ≤ ((s.peers i).filter fun u => τ u = tag o Q th nm u i u ⟨c (ptP u), []⟩).length) := by
  intro c tg
  have gr : Hon.Grp s.S s.f := ⟨hs.nodup, hs.dp, hs.dq, hs.f.2.1⟩
  have ce : ∀ u ∈ s.S, (comB s c k).ents u = ⟨c (ptP u), []⟩ := fun u m => (if_pos m).trans (congrArg (Vec.mk · []) (fa_tab _))
  have cn : ∀ u, u ∉ s.S → (comB s c k).ents u = .nil := fun u m => if_neg m
  have ln : ∀ y, Vec.Len ⟨c y, []⟩ (s.len k, 0) := fun y => ⟨PB.Alg.tab_len _ _, rfl⟩
  have fc : Hon.FitVec s.f s.S (comB s c k).ents ⟨c 0, []⟩ := Hon.fitVec_congr (e := fun u => ⟨c (ptP u), []⟩)
    ⟨fun t => by
      simp only [c, PB.Alg.tab_getD]
      split
      · exact ⟨_, hg t, fun _ _ => rfl, rfl⟩
      · exact Fit.const _ _ _ _, fun _ => Fit.const _ _ _ _⟩ ce
  have z : Vec.nil.Len (0, 0) := ⟨rfl, rfl⟩
  have sm : s.len k < 2 ^ 32 := by have := hs.n.2.1; unfold Sheet.len; split; omega; split <;> omega
  refine ⟨?_, by rw [Hon.fitVec_val gr fc (ln 0)], fun th nm => ?_⟩
  · unfold echoB
    rw [Hon.wire_roots (pl := { rc := 0 }) (pl' := echoPlan U Q (s.len k, 0) key 0) rfl]
    refine Hon.read_wire (Hon.small_echo U Q ⟨sm, Nat.two_pow_pos _⟩ key 0) ?_
    refine ⟨z, fun u => absurd u Bool.false_ne_true, rfl, rfl, fun u => ⟨?_, z, z, z, rfl, ?_⟩, rfl, z, hx, rfl⟩
    · show Vec.Len ((comB s c k).ents u) (on (Q.at U).G (s.len k, 0) u)
      rw [h.G]; unfold on
      by_cases m : u ∈ s.S
      · rw [if_pos m, ce u m]; exact ln _
      · rw [if_neg m, cn u m]; exact z
    · have tq : (echoPlan U Q (s.len k, 0) key 0).tag u ↔ u ∈ s.peers i := by
        show (u ∈ (Q.at U).G ∧ u ≠ Q.i) ↔ _
        rw [h.G, h.me, fa_mem]
      by_cases m : u ∈ s.peers i
      · rw [if_pos (tq.2 m)]
        show Octs 32 (if u ∈ s.peers i then τ u else [])
        rw [if_pos m]; exact hτ u
      · rw [if_neg fun v => m (tq.1 v)]
        exact if_neg m
  · have e : s.S.filter (checks o Q th nm s.S (comB s c k).ents tg) = (s.peers i).filter fun u => τ u = tag o Q th nm u i u ⟨c (ptP u), []⟩ := by
      unfold Sheet.peers
      rw [List.filter_filter]
      refine List.filter_congr fun u m => ?_
      unfold Spec.checks
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, h.me, ce u m]
      exact ⟨fun a => ⟨(if_pos (fa_mem.2 ⟨m, a.2.1⟩)).symm.trans a.2.2, a.2.1⟩, fun a => ⟨m, a.2, (if_pos (fa_mem.2 ⟨m, a.2⟩)).trans a.1⟩⟩
    unfold Counted
    rw [h.S, h.f, h.me, e]
    exact ⟨fun a => a.2.2.2.2.2.1, fun a => ⟨cn, z, rfl, fun u m => by rw [ce u m]; exact ln _, ce i hi, a, (Hon.fitVec_open gr fc _).1⟩⟩
variable {rid : Y} {cs : List Common} {k : Key} {φ : RPhase} {t : Nat}
theorem fa_s0 (hs : SOk s) (z : FaAt U s Q i) (eT : s.T = (U.com Q.hd.desc).t) (eN : s.need = (U.com Q.hd.desc).need s.S.length) (r1 : φ.r = 1)
    (ms : φ.ms = s.ms) {τ : Place → Bytes} (hτ : ∀ u, (τ u).length = 64) : let r := steps o U Q rid cs k φ t 0 ((s.peers i).flatMap τ)
    r.2.1 = Q ∧ (∀ u, u ∈ inMask (outOf r.1) 0 ↔ u ∈ s.peers i ∧ τ u = derive o (Q.pk u) (.vtag u i φ.th1 none)) ∧
    if s.Wide i (· ∈ inMask (outOf r.1) 0) then (outOf r.1).length = 80 ∧ (outOf r.1).drop 16 = sumKey o Q φ.th1 none (s.bound i)
    else (outOf r.1).length = 16 := by
  intro r
  obtain ⟨L, hL⟩ : ∃ L, L = (s.peers i).filter fun u => τ u = derive o (Q.pk u) (.vtag u i φ.th1 none) := ⟨_, rfl⟩
  have mm : ∀ r u, u ∈ inMask (maskOf L ++ r) 0 ↔ u ∈ L := fun r u => Hon.mem_mask (hL ▸ (hs.nodup.filter _).filter _)
    (fun j m => hs.low j (fa_mem.1 (List.mem_filter.1 (hL ▸ m)).1).1) [] r u
  have w : ∀ r, s.Wide i (· ∈ inMask (maskOf L ++ r) 0) ↔ Wide U Q.hd Q.i s.ms L := fun r => by
    unfold Sheet.Wide RO.Wide
    dsimp only
    rw [z.S, z.me, ← eT, ← eN]
    refine iff_of_eq (congrArg (fun X : List Place => s.need ≤ X.length ∧ s.T ≤ (X.filter (· ∈ inMask s.ms 16)).length) ?_)
    exact List.filter_congr fun j _ => decide_eq_decide.2 (or_congr Iff.rfl (mm r j))
  have e : r = (.said (maskOf L :: if Wide U Q.hd Q.i s.ms L then [sumKey o Q φ.th1 none (s.bound i)] else []), Q, none) := by
    unfold r steps
    dsimp only
    rw [if_pos rfl, z.mates, if_pos (length_flat fun j _ => hτ j)]
    unfold opening
    dsimp only
    rw [if_neg (fun y => y r1), z.mates, List.filter_congr (q := fun u => decide (τ u = derive o (Q.pk u) (.vtag u i φ.th1 none))) fun u m => by
      have := fa_cut (fun j _ => hτ j) [] m
      rw [List.append_nil] at this
      exact decide_eq_decide.2 (by rw [this, z.me]), ← hL, ms, z.bound]
  have e' : outOf r.1 = maskOf L ++ (if Wide U Q.hd Q.i s.ms L then [sumKey o Q φ.th1 none (s.bound i)] else []).flatten := by rw [e]; rfl
  rw [e']
  refine ⟨by rw [e], fun u => (mm _ u).trans (by rw [hL, List.mem_filter, decide_eq_true_iff]), ?_⟩
  rw [List.length_append, List.drop_left' (Hon.mask_len L), Hon.mask_len]
  by_cases c : Wide U Q.hd Q.i s.ms L
  · rw [if_pos ((w _).2 c), if_pos c, List.flatten_singleton]
    exact ⟨congrArg (16 + ·) (Hon.octs_sumOf fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact Hon.octs_take _ _).1, rfl⟩
  · rw [if_neg fun y => c ((w _).1 y), if_neg c]; rfl
theorem fa_s1 {x sum : Bytes} {y : RReply} (r1 : φ.r = 1) (rd : (echoPlan U Q (10, 0) 64 0).read x = some (y, sum, [])) (sm : sum = Q.psk.getD t [])
    {L : List (Sig.NP Int)} (pk : evalH o.H (picksOf o.E (o.E.xa k.ρ) (U.par Q.hd) cs Q.wh φ.μ (valV (U.par Q.hd).S y.x.com.ents (10, 0)).p φ.I) = some L)
    {v : Vec} (ev : form o.E Q.out Q.share.sec (.v Q.st φ.I (withKits φ.I ((U.par Q.hd).kits cs φ.I) L)) = v) {c : Prop} [Decidable c]
    (ct : Counted (U.par Q.hd) Q.i (form o.E Q.out Q.share.sec (.psi φ.I φ.M)) 10 y.x.com
      (checks o Q φ.th .wListed (U.par Q.hd).S y.x.com.ents y.tags) ↔ c) : let th := pubH o (.view φ.th (bare y.x.com))
    steps o U Q rid cs k φ t 1 x = if c then (.msg { ent := v } (tagsFor o U Q th (.gv L) fun _ => v) [],
      { Q with phases := Q.phases.set t { φ with th := th, r := 2, sent := v, picks := L } }, none) else still Q := by
  have pl : (phasePlan U Q φ).read (x.drop (1 - 1)) = some (y, sum, []) := by unfold phasePlan; rw [if_pos r1]; exact rd
  subst ev
  unfold steps
  dsimp only
  rw [if_neg (by decide), if_neg (by decide), if_neg (by omega), pl]
  dsimp only
  unfold Spec.online
  dsimp only
  rw [if_pos r1]
  by_cases h : c
  · rw [if_neg fun z => z ⟨sm, ct.2 h⟩, if_pos h, pk]
  · rw [if_pos fun z => h (ct.1 z.2), if_neg h]
/-- Without a pair the answer is empty. -/
theorem fa_none {x sum : Bytes} {y : RReply} (r1 : φ.r = 1) (rd : (echoPlan U Q (10, 0) 64 0).read x = some (y, sum, []))
    (pk : evalH o.H (picksOf o.E (o.E.xa k.ρ) (U.par Q.hd) cs Q.wh φ.μ (valV (U.par Q.hd).S y.x.com.ents (10, 0)).p φ.I) = none) :
    outOf (steps o U Q rid cs k φ t 1 x).1 = [] ∧ (steps o U Q rid cs k φ t 1 x).2.1 = Q := by
  have pl : (phasePlan U Q φ).read (x.drop (1 - 1)) = some (y, sum, []) := by unfold phasePlan; rw [if_pos r1]; exact rd
  unfold steps
  dsimp only
  rw [if_neg (by decide), if_neg (by decide), if_neg (by omega), pl]
  dsimp only
  unfold Spec.online
  dsimp only
  rw [if_pos r1, pk]
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨(List.append_nil _).trans (fa_enc [] []), rfl⟩
theorem fa_s2 {x : Bytes} {y : RReply} {lk : Nat} (r2 : φ.r = 2) (rd : (echoPlan U Q (2 * (nonces φ.I).length, 0) 0 0).read x = some (y, [], []))
    (no : ¬ Counted (U.par Q.hd) Q.i φ.sent (2 * (nonces φ.I).length) y.x.com (checks o Q φ.th (.gv φ.picks) (U.par Q.hd).S y.x.com.ents y.tags)) :
    steps o U Q rid cs k φ t 2 (lk :: x) = still Q := by
  have pl : (phasePlan U Q φ).read ((lk :: x).drop (2 - 1)) = some (y, [], []) := by unfold phasePlan; rw [if_neg (by omega)]; exact rd
  unfold steps
  dsimp only
  rw [if_neg (by decide), if_neg (by decide), pl]
  split
  · rfl
  dsimp only
  unfold Spec.online
  dsimp only
  rw [if_neg (by omega), if_pos r2, if_pos no]
end Threshold.Moulin.Out
