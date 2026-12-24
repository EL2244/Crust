import Refine.MoulinMajorityFull.Proof.PackedProgReads
import Refine.MoulinMajorityFull.Proof.PackedProgSend
import Refine.MoulinMajorityFull.Proof.PackedProgSendLand
import Refine.MoulinMajorityFull.Proof.PackedRunFlew
import Refine.MoulinMajorityFull.Proof.PackedRunGiven
import Refine.MoulinMajorityFull.Proof.PackedRunSettle
import Refine.MoulinMajorityFull.Proof.PackedRunShows
import MoulinMajority.Proof.Packed.FlowCausal
open Refine.MoulinMajorityFull.Packed _root_.Rust MoulinMajority MoulinMajority.Packed
open moulin_majority_full.alloc.vec.Vec.Insts moulin_majority_full.field.Fp.Insts moulin_majority_full.link.received moulin_majority_full.packed.reveal moulin_majority_full.program
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {C : Setting G Self S}

def landing {P : Type} (I : prep.Running P) (x : P) (g : packed.prepare.Ground) (shows : alloc.vec.Vec Reveal)
    (c : packed.program.Packed) («at» : Usize) (summed : Bool) (ld : Received) :
    Result (core.result.Result (Received × Usize) End × P × packed.program.Packed) := do
  let p ← if summed then do
      let v2 ← Received.values Moulin_majority_fullFieldScalar ld 0#usize
      Program.receive c.summed (alloc.vec.Vec.deref v2)
    else ok c.summed
  let to_s ← secret.Secret.Insts.CoreDefaultDefault.default (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
    (Moulin_majority_fullSecretWipe field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let to_w ← secret.Secret.Insts.CoreDefaultDefault.default (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
    (Moulin_majority_fullSecretWipe field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let o1 ← I.link x
  let (to_s1, to_w1) ← match o1 with
    | none => ok (to_s, to_w)
    | some link1 => do
      let s5 ← Received.«private» ld «at»
      packed.prepare.given_points g.shape link1.place (alloc.vec.Vec.deref shows) c.layout.k s5 to_s to_w
  let held ← Received.impl.held ld «at»
  let reads1 ← packed.prepare.exchange_packed_loop0 { start := 0#usize, «end» := Slice.len held } held
    (alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) (Slice.len held))
  let v2 ← secret.Secret.Insts.CoreOpsDerefDeref.deref (Moulin_majority_fullSecretWipe field.Fp.Insts.ZeroizeDefaultIsZeroes) to_s1
  let v3 ← secret.Secret.Insts.CoreOpsDerefDeref.deref (Moulin_majority_fullSecretWipe field.Fp.Insts.ZeroizeDefaultIsZeroes) to_w1
  let v4 ← Received.values Moulin_majority_fullFieldScalar ld «at»
  let packed3 ← packed.program.Packed.receive { c with summed := p } (alloc.vec.Vec.deref v2) (alloc.vec.Vec.deref v3)
    (alloc.vec.Vec.deref v4) (alloc.vec.Vec.deref reads1)
  let i6 ← «at» + 1#usize
  ok (core.result.Result.Ok (ld, i6), x, packed3)

omit X in
theorem mem_parties {t : MoulinMajority.Task G} {i : Party G} : (i ∈ holders t false ↔ i ∈ t.parties) ∧ (i ∈ holders t true ↔ i ∈ t.signers) :=
  ⟨Finset.mem_sort _, Finset.mem_sort _⟩
theorem values_after (hC : C.Ok) {n : ℕ} (h3 : 3 ≤ n) {s s' : S} {ld r} (h : LandsAt C.party C.t C.i C.R n ld r (C.p.own s) (C.p.own s') s') :
    (∀ b x, x < place C.t b n → Packed.points C.t C.i (C.p.own s') b x = Packed.points C.t C.i (C.p.own s) b x) ∧
    (C.p.own s').streams = (C.p.own s).streams := by
  cases hm : C.party
  · rw [h.same hm]; exact ⟨fun _ _ _ => rfl, rfl⟩
  · obtain ⟨y, -, -, e⟩ := h.given hm (if n = 7 then 1#usize else 0#usize) (by unfold giveAt; split <;> rfl)
    rw [e]; exact ⟨fun b x hx => points_keep hC.task.packed (by omega) hx, rfl⟩
omit X in
theorem V_zero {s : S} : (C.party = false → C.V s = 0) ∧ (C.keeps = false → C.V s true = 0) := by
  refine ⟨fun h => by simp [Setting.V, valsOf, h], fun h => ?_⟩
  unfold Setting.V valsOf
  split
  · next hm =>
    have : C.i ∉ holders C.t true := fun m => by simp [Setting.keeps, hm, mem_parties.2.1 m] at h
    funext n; simp [vals, Packed.points, this]
  · rfl

theorem taken_spec (hC : C.Ok) {n : ℕ} (h3 : 3 ≤ n) (h11 : n ≤ 11) {x : Self} {s s' : S} {ld r r3} {g : packed.prepare.Ground}
    (hx : (∃ n, C.At n x s') ∨ ∃ ld, C.Mid ld x s') (h : LandsAt C.party C.t C.i C.R n ld r (C.p.own s) (C.p.own s') s')
    (hg : ShapeIs g.shape C.t) {shows : alloc.vec.Vec Reveal} (hs : Packed.flat shows.val = Packed.opensIn C.t r3 n)
    {k a : Usize} (hk : k.val = C.t.slots) (ha : a.val = giveAt n) (u w : alloc.vec.Vec field.Fp) (hu : u.val = []) (hw : w.val = []) :
    C.run.link x ⦃ o => (match o with
      | none => ok (u, w)
      | some link1 => do
        let s5 ← Received.«private» ld a
        packed.prepare.given_points g.shape link1.place (alloc.vec.Vec.deref shows) k s5 u w) ⦃ z =>
      Tab IsP (show alloc.vec.Vec field.Fp from z.1).val (if C.party then gives C.t false n else 0)
        (fun j => C.V s' false (place C.t false n + j)) ∧
      Tab IsP (show alloc.vec.Vec field.Fp from z.2).val (if C.keeps then gives C.t true n else 0)
        fun j => C.V s' true (place C.t true n + j) ⦄ ⦄ := by
  obtain ⟨o, eo, hm, hp⟩ := hC.laws.linked x s' hx
  rw [show C.run.link x = ok o from eo]
  refine (spec_ok _).2 ?_
  cases o with
  | none =>
    have hm : C.party = false := hm.symm
    exact (spec_ok _).2 ⟨by rw [hm, hu]; exact .nil _, by rw [Setting.keeps, hm, hw]; exact .nil _⟩
  | some L =>
    have hm : C.party = true := hm.symm
    obtain ⟨y, ey, fit, e⟩ := h.given hm a ha
    simp only [ey, bind_tc_ok]
    refine spec_mono (given_points_spec hC.wide hC.task h3 h11 hg L.place (hp L rfl) _ (by rw [Audit.deref_val]; exact hs) k hk y fit u w hw)
      fun z ⟨z1, z2⟩ => ⟨?_, ?_⟩
    · rw [hm, if_pos rfl]
      refine z1.congr fun j hj => ?_
      rw [Setting.V, valsOf, hm, if_pos rfl, e]
      exact (points_new (o := C.p.own s) (new := fun b _ => MoulinMajority.placed C.t C.i n (bytes y.val) b) hC.task.packed h3 h11 (mem_parties.1.2 hC.party) hj).symm
    · by_cases hk' : C.i ∈ C.t.signers
      · rw [if_pos hk'] at z2
        rw [if_pos (by simp [Setting.keeps, hm, hk'])]
        refine z2.congr fun j hj => ?_
        rw [Setting.V, valsOf, hm, if_pos rfl, e]
        exact (points_new (o := C.p.own s) (new := fun b _ => MoulinMajority.placed C.t C.i n (bytes y.val) b) hC.task.packed h3 h11 (mem_parties.2.2 hk') hj).symm
      · rw [if_neg hk'] at z2
        rw [if_neg (by simp [Setting.keeps, hk'])]
        exact z2.congr nofun

omit X in
theorem c_pos {t : MoulinMajority.Task G} (h : Ok t) : 0 < polysPerUnit t :=
  Nat.pos_of_ne_zero fun e => by have := (Packed.sizes G t h).units.1; simp [e] at this
omit X in
theorem landW_ready {t : MoulinMajority.Task G} {seat V r n} {mw : Prog} (w : ℕ) : (landW t seat V r n mw).wait w = false := by
  unfold landW
  dsimp only
  split
  · show (if _ then false else false) = false
    exact ite_self _
  · rfl
structure AfterBoard (t : MoulinMajority.Task G) (r3 : Broadcast G) (n : ℕ) (c c₁ : packed.program.Packed) (shows : List Reveal) : Prop where
  (flat : Packed.flat shows = Packed.opensIn t r3 n) (pos : ∀ s ∈ shows, 0 < s.covers.val.length)
  (same : c₁.summed = c.summed ∧ c₁.layout = c.layout ∧ c₁.named = c.named ∧ c₁.reads = c.reads ∧ c₁.wide = c.wide)
  (flying : c₁.in_transit.val.map (·.1.val) = (Packed.placed (placesTo t n) shows).map (·.1))
  (six : n = 6 → ∀ b < t.attempts / 4, ∃ s, (Packed.placed (placesTo t 6) shows)[b]? = some (placesTo t 6 + 44 * polysPerUnit t * b, s))

theorem landing_spec (hC : C.Ok) {n : ℕ} (h3 : 3 ≤ n) (h11 : n ≤ 11) {x : Self} {s s' : S} {γ : ℕ → Broadcast G} {ld r}
    {c c₁ : packed.program.Packed} {mw ms : Prog} {g : packed.prepare.Ground} {shows : alloc.vec.Vec Reveal}
    (hx : (∃ n, C.At n x s') ∨ ∃ ld, C.Mid ld x s') (hk : C.R.Keeps n s s')
    (h : LandsAt C.party C.t C.i C.R n ld r (C.p.own s) (C.p.own s') s')
    (hc : Is c C.t C.party C.keeps (C.V s) (valsQ C.t C.i (C.p.own s)) (covers C.t C.i (C.p.own s)) γ n mw ms)
    (hb : Boardable c C.t C.party (C.V s) γ n mw)
    (hA : Aloft c₁ C.t C.party C.keeps (C.V s) (valsQ C.t C.i (C.p.own s)) (covers C.t C.i (C.p.own s)) γ n mw ms)
    (hB : AfterBoard C.t (γ 3) n c c₁ shows.val) (hg : ShapeIs g.shape C.t)
    (hsix : n = 6 → ∀ e ∈ c.named.val.drop c.next.val, ∃ b < C.t.attempts / 4,
      e.1.val = placesTo C.t 6 + 44 * polysPerUnit C.t * b ∧ e.2.1.covers.val.length = 44 * polysPerUnit C.t)
    (hreads : ∀ e ∈ c.reads.val, e.1.val < placesTo C.t n)
    (hroom : mw.Fits (2 ^ 24) ∧ ms.Fits (2 ^ 24) ∧ ms.kept.length ≤ 2 ^ 30) (hwait : n ≠ 7 → ∀ w, ms.wait w = false)
    (hseven : n = 7 → ms.values = [] ∧ ms.count = 256 * C.t.attempts) {a : Usize} (ha : a.val = giveAt n) :
    landing C.run x g shows c₁ a (decide (n = 7)) ld ⦃ z => ∃ i, z.1 = .Ok (ld, i) ∧ i.val = giveAt n + 1 ∧ z.2.1 = x ∧
      ∃ ms', Flew C n γ s c mw ms r s' z.2.2 ms' ⦄ := by
  have ok' := hC.task
  obtain ⟨pts, keys⟩ := values_after hC h3 h
  have sz := shown_le ok' h3 h11
  have agrees : Agrees C.t n (C.V s) (C.V s') := fun b j hj => by
    unfold Setting.V valsOf; split
    · exact congrArg Prod.fst (pts b j hj)
    · rfl
  unfold landing
  have one : (if decide (n = 7) = true then do
      let v2 ← Received.values Moulin_majority_fullFieldScalar ld 0#usize
      Program.receive c₁.summed (alloc.vec.Vec.deref v2) else Result.ok c₁.summed) ⦃ p =>
      Prog.Is p (landS C.t n r ms) ∧ Ext c.summed p ⦄ := by
    rw [hB.same.1]
    by_cases h7 : n = 7
    · rw [if_pos (by simpa using h7), landS, if_pos h7]
      refine spec_bind (h.seven h7).2.1 fun v hv => ?_
      have e := tab_words.1 hv.deref
      rw [← e.1]
      exact Prog.land_spec hc.summed.1 _ e.2 (by rw [Prog.PreLand, (hseven h7).1, (hseven h7).2, List.length_map, hv.deref.1]; simp)
    · rw [if_neg (by simpa using h7), landS, if_neg h7]
      exact (spec_ok _).2 ⟨hc.summed.1, .refl _⟩
  refine spec_bind one fun p ⟨hp, xp⟩ => ?_
  have lS : (landS C.t n r ms).Fine (ptsS C.t (C.V s)) ∧ Packed.Keeps ms (landS C.t n r ms) ∧ (landS C.t n r ms).Fits (2 ^ 24) ∧
      (landS C.t n r ms).kept = ms.kept ∧ ∀ w, (landS C.t n r ms).wait w = false := by
    unfold landS
    split
    · next h7 => exact ⟨hc.summed.2.1.land (by rw [Prog.PreLand, (hseven h7).1, (hseven h7).2]; simp), .land _ _, hroom.2.1, rfl, fun _ => rfl⟩
    · next h7 => exact ⟨hc.summed.2.1, .of_grows (.refl _ 0), hroom.2.1, rfl, hwait h7⟩
  simp only [secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (taken_spec hC h3 h11 hx h hg hB.flat (hB.same.2.1 ▸ hc.layout.k) ha (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) rfl rfl) fun o ho => ?_
  refine spec_bind ho ?_
  rintro ⟨ts, tw⟩ ⟨hts, htw⟩
  obtain ⟨hd, ehd, hd1, hd2, hd3⟩ := h.held a ha
  simp only [Std.uncurry, ehd, bind_tc_ok]
  refine spec_bind (reads_spec hC.wide hd hd2 _ rfl) fun rd hrd => ?_
  refine spec_bind (h.clear a ha) fun cl hcl => ?_
  have same : ∀ e < n, update γ n r e = γ e := fun e he => update_of_ne (by omega) _ _
  have w1 := tab_words.1 hts.deref; have w2 := tab_words.1 htw.deref; have w3 := tab_words.1 hcl.deref
  refine spec_bind (land_spec hC.wide ((hA.withSummed hp lS.1 lS.2.1).congr same) agrees V_zero.1 V_zero.2 _ _ _ _
    (by rw [w1.1]; cases C.party <;> rfl) (by rw [w2.1]; cases C.keeps <;> rfl)
    (by rw [w3.1]; split
        · next e => subst e; rw [update_self]
        · rfl) ⟨w1.2, w2.2, w3.2⟩
    (fun m => by rw [Audit.deref_val, ← List.length_eq_zero_iff, hrd.length_eq, hd1 m]; rfl)
    (hroom.1.mono (by have := shown_le ok' le_rfl (by omega : 3 ≤ 11); rw [shown_3] at this; unfold roots; omega))
    (lS.2.2.1.mono (by rw [Nat.mul_assoc]; omega)) (by rw [lS.2.2.2.1, Nat.mul_assoc]; have := hroom.2.2; omega)) fun c' ⟨ms', I, gr, qu, wt, kp, x1, x2, cl', nm, rs⟩ => ?_
  have a1 : a.val ≤ 1 := by rw [ha]; unfold giveAt; split <;> omega
  refine spec_bind (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac)) fun i hi => (spec_ok _).2 ?_
  have hi : i.val = a.val + 1 := hi
  have step : placesTo C.t (n + 1) = placesTo C.t n + openedIn C.t n := Finset.sum_Ico_succ_top h3 _
  have nm' : c'.named = c.named := nm.trans hB.same.2.2.1
  have low : (count C.t true).1 ≤ place C.t true n := place_three.ge.trans (place_le_of h3)
  refine ⟨i, rfl, by omega, rfl, ms', hk, agrees, fun j hj => Frame.cx_sight ok' pts h3 hj, ?_,
    ⟨gr.mono (by rw [Nat.mul_assoc]; omega), qu, wt lS.2.2.2.2, by rw [lS.2.2.2.1, Nat.mul_assoc] at kp; omega⟩,
    ⟨hB.same.2.2.2.2 ▸ x1, xp.trans x2⟩, ⟨nm', ?_⟩, ?_, ?_, cl'.trans (by rw [← hB.same.2.2.2.2])⟩
  · rw [Frame.covers_keys keys]
    refine (I.settle landW_ready (wt lS.2.2.2.2)).withQ fun j hj => congrArg Prod.snd (pts true j ?_)
    have := (Packed.sizes G C.t ok').counts.2.2.1; omega
  · by_contra ne
    have lt : c'.next.val < c'.named.val.length := lt_of_le_of_ne I.named.1 ne
    have m : c'.named.val[c'.next.val] ∈ c'.named.val.drop c'.next.val := List.drop_eq_getElem_cons lt ▸ List.mem_cons_self
    have h1 := I.named.2.2.2.2.1 _ m
    have h2 := hc.inWide _ (by rw [← nm']; exact List.mem_of_mem_drop m)
    rw [I.places.1, step] at h1; rw [hb.count, hc.places.2.1] at h2; omega
  · intro e he
    have := List.mem_map_of_mem (f := fun e => (e.1.val, e.2.val)) he
    rw [rs] at this
    rcases List.mem_append.1 this with m | m
    · obtain ⟨e', m', ee⟩ := List.mem_map.1 m
      have := hreads e' (hB.same.2.2.2.1 ▸ m'); have := congrArg Prod.fst ee; dsimp only at this; omega
    · have m := (List.of_mem_zip m).1
      rw [show List.map (·.1.val) ({ c₁ with summed := p } : packed.program.Packed).in_transit.val = _ from hB.flying] at m
      obtain ⟨e', m', ee⟩ := List.mem_map.1 m
      have := placed_lt hB.pos e' m'
      rw [hB.flat, (Packed.sides_round ok' _ h3 h11).2] at this
      omega
  · rintro rfl e he
    refine spec_mono (read_at_spec e.1) fun y hy => ?_
    split
    · next m => rw [hy, I.reads.1 m]; rfl
    next m =>
    obtain ⟨b, hb', e1, e2⟩ := hsix rfl e he
    have c0 : 0 < 44 * polysPerUnit C.t := by have := c_pos ok'; omega
    obtain ⟨hl, eb⟩ := List.getElem?_eq_some_iff.1 (hd3 (by simpa using m) rfl b hb')
    have hl : b < hd.val.length := by simpa [owned] using hl
    have eb : bytes hd.val[b].val = heldOf C.t (C.R.read s') b := by simpa [owned] using eb
    have hl' : b < rd.val.length := hrd.length_eq ▸ hl
    have F := find_at (old := c₁.reads.val.map fun e => (e.1.val, e.2.val)) (ps := c₁.in_transit.val.map (·.1.val))
      (xs := rd.val.map (·.val)) (b := b) (x := rd.val[b].val) c0
      (fun e m => by obtain ⟨e', m', rfl⟩ := List.mem_map.1 m; exact hreads e' (hB.same.2.2.2.1 ▸ m'))
      (fun a ha => by obtain ⟨s, e⟩ := hB.six rfl a (by omega); rw [hB.flying, List.getElem?_map, e]; rfl)
      (by simp [hl'])
    rw [Audit.deref_val] at rs
    rw [← show _ = _ ++ _ from rs, List.find?_map, ← e1] at F
    have : y.val = rd.val[b].val := by
      rw [hy, show (fun e' : Usize × alloc.vec.Vec field.Fp => decide (e'.1 = e.1)) = (fun e' => decide (e'.1 = e.1.val)) ∘
        fun e' : Usize × alloc.vec.Vec field.Fp => (e'.1.val, e'.2.val) from funext fun e' => by simp [UScalar.eq_equiv]]
      obtain ⟨z, ez, e3⟩ := Option.map_eq_some_iff.1 F
      rw [ez]; exact congrArg Prod.snd e3
    have T := List.Forall₂.get hrd hl' hl (C.t.slots * (44 * polysPerUnit C.t)) (by
      have := congrArg List.length eb; rw [heldOf, Byte.pack_length] at this; simpa [bytes] using this)
    rw [this, e2, e1, Nat.add_sub_cancel_left]
    refine T.congr fun j hj => ?_
    rw [show bytes (hd.val.get ⟨b, hl⟩).val = _ from eb, heldOf, Byte.unpack_pack]
    simp [cut, Form.span, span, hj, ofP]
end Refine.MoulinMajorityFull.PackedRun
