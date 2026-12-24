import Refine.MoulinBlock.Proof.Engine.CommitLink
import Refine.MoulinUnaided.Proof.Driver
/-! # src/engine/lattice.rs: the commit step, in the long build -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.long.lattice engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine
namespace Own
/-- The scenes have one string, task and layout. -/
def Like (E D : Scene G) : Prop := E.s = D.s ∧ E.t = D.t ∧ E.L = D.L
variable {E D : Scene G}
theorem Like.symm (h : Like E D) : Like D E := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
theorem Like.coin (h : Like E D) : coin1 E = coin1 D := by cases E; cases D; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
theorem Like.opened (h : Like E D) {S x w b} (o : OpenAre D S x w b) : OpenAre E S x w b := by
  cases E; cases D; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨o.1, o.2, o.3⟩
theorem Like.phases (h : Like E D) {l ph} (o : PhasesAre l D ph) : PhasesAre l E ph := by
  cases E; cases D; obtain ⟨rfl, rfl, rfl⟩ := h; exact o
theorem others {S x w b} (o : OpenAre D S x w b) {i} (hi : i ∈ signers D) (ne : i ∉ S) (e) : w (.rk i e) = 0 := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hi
  have := o.rk.get (i := n) (o.rk.length_eq ▸ hn) hn
  rw [List.get_eq_getElem, List.get_eq_getElem, if_neg ne] at this
  exact this.2 e
theorem nth_add {v : Fin 6 → O} {u : Fin 36 → O} : (∀ k < 6, nth (Fin.append v u) k = nth v k) ∧
    ∀ c : Fin 36, nth (Fin.append v u) (6 + c) = u c :=
  ⟨fun k hk => by rw [nth, dif_pos (by omega), nth, dif_pos hk]; exact Fin.append_left v u ⟨k, hk⟩,
    fun c => by rw [nth, dif_pos (by omega)]; exact Fin.append_right v u c⟩
theorem value_le (m : Modulus) : value m ≤ Q := by
  obtain ⟨a, b, c, d⟩ := value_eq
  cases m <;> simp only [a, b, c, d] <;> norm_num
variable [X : Ext] {H : Calls} {P : Signer G}
theorem Like.place (h : Like E D) (o : InPlace P D) : InPlace P E := by
  cases E; cases D; obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨⟨o.1.1, o.1.2, o.1.3, o.1.4, o.1.5, o.1.6, o.1.7⟩, o.2, o.3, o.4⟩
theorem Like.crs (h : Like E D) {c} (o : CrsIs P D c) : CrsIs P E c := by
  cases E; cases D; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨o.1, o.2, o.3, o.4, o.5, o.6, o.7, o.8⟩
theorem Like.weighed (h : Like E D) {p t w} (o : Weighed H D p t w) : Weighed H E p t w := by
  cases E; cases D; obtain ⟨rfl, rfl, rfl⟩ := h; exact o
theorem weights_eq (hH : Serves H) {t : Wire.Coin} (e : E.c2.1 = linkWeights (t.stream H)) {c r} (hc : c < 12) (hr : r < 256) :
    apart (modOf c) (t.stream H c) r = E.η (.ofNat 36 c) r := by
  have j : 0 ≤ apart (modOf c) (t.stream H c) r ∧ apart (modOf c) (t.stream H c) r < value (modOf c) :=
    (joined_spec (modOf c) fun g _ => kept_lt (prime_zero _) r).1
  have q := value_le (modOf c)
  have ec : (Fin.ofNat 36 c).val = c := Nat.mod_eq_of_lt (by omega)
  rw [Scene.η, nth, dif_pos hr, ec, nth, dif_pos hc, e, linkWeights, Fin.val_ofNat]
  generalize apart (modOf c) (t.stream H c) r = x at j ⊢
  rw [Nat.mod_eq_of_lt (by have : 0 < Q := by norm_num
                           omega)]; omega
theorem write_all (body) {v : alloc.vec.Vec ring.residues.Residues} {y : Fin 36 → O} (hv : v.val.length = 36 ∧
      ∀ c : Fin 36, Holds v.val[c.val]! (modOf c) 128 1 fun _ => y c) {o : alloc.vec.Vec (alloc.vec.Vec U8)} {l} (ho : owned o.val = l)
    (few : l.length ≤ 100) (hs : ∀ (c : Usize) it it' o, nextOf it = ok (some c, it') → body (it, o) = do
      let r ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v c
      let b ← ring.residues.Residues.write r
      let o' ← alloc.vec.Vec.push o b
      ok (.cont (it', o')))
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) = ok (.done o)) : loop body (⟨0#usize, 36#usize⟩, o) ⦃ r =>
      owned r.val = l ++ List.ofFn fun c : Fin 36 => single (modOf c) 128 (pos (Relation.cl (G := G) c).mod (y c)) ⦄ := by
  obtain ⟨T, eT, lT, hT⟩ : ∃ T : List Bytes, (List.ofFn fun c : Fin 36 => single (modOf c) 128 (pos (Relation.cl (G := G) c).mod (y c))) = T ∧
      T.length = 36 ∧ ∀ c : Fin 36, T[c.val]? = some (single (modOf c) 128 (pos (Relation.cl (G := G) c).mod (y c))) :=
    ⟨_, rfl, List.length_ofFn, fun c => by rw [List.getElem?_ofFn, dif_pos c.isLt]⟩
  rw [eT]
  refine index_loop body (fun k (r : alloc.vec.Vec _) => owned r.val = l ++ T.take k) _ _ 36#usize o (by simp) (by simpa using ho) ?_ ?_
  · intro c it it' r hc e hr
    have hc : c.val < 36 := hc
    rw [hs c it it' r e]
    refine spec_bind (At.vec v (by omega)) ?_
    rintro _ rfl
    refine spec_bind (residues_write (hv.2 ⟨c, hc⟩).res (by norm_num)) fun b hb => spec_bind (push_bytes r b hr hb (by simp; omega))
      fun r' e' => spec.ret ⟨_, rfl, ?_⟩
    rw [e', List.take_add_one, hT ⟨c, hc⟩, List.append_assoc, Option.toList_some, single, res]
    refine congrArg (fun x => l ++ (T.take c ++ [x])) (residueBytes_congr fun i hi => ?_)
    rw [coefs, coefs, Nat.div_eq_of_lt (show i < 16384 / 128 by omega), nth, dif_pos one_pos, mod_eq]
    exact (cong_iff _ _ _).1 (cong_pos _ _).symm _
  · intro it it' r e hr
    rw [hd it it' r e]; exact spec.ret ⟨_, rfl, hr.trans (congrArg _ (List.take_of_length_le lT.le))⟩
omit X in
theorem dv {T} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp
/-- The sum of link c on the masks u and the entries v. -/
def linked (E : Scene G) (f : ℕ → ℕ → Stream) (η : ℕ → ℕ → ℤ) (j : Party G) (v : Slot G → O) (u : ℕ → O) (c : ℕ) : O :=
  lifted 128 2 (η c) (fun e => u (2 * (c / 4) + e)) + listSum E η (f (c / 4 + 1)) j v (c / 4) (c % 4)
def Has (y : ℕ → O) (n : ℕ) (o : List ring.residues.Residues) : Prop :=
  o.length = n ∧ ∀ i < n, Holds o[i]! (modOf (4 * i)) 128 4 fun c => y (4 * i + c)
theorem links_all (hH : Serves H) (hP : InPlace P E) {c} (hc : CrsIs P E c) {e ng w mw u v cu cv} (R : Reads P E e ng w mw u v cu cv)
    {k t pr η} (hk : LinksAre k t pr (some η)) :
    commit_loop0 ⟨0#usize, 3#usize⟩ e.setting.seed e.setting.layout e.setting.parties e.setting.place e.own e.errors e.e0 e.e1 e.phases
      e.ym e.committed e.iv e.os e.on e.iv_lk e.iv_fk e.masks.sk e.masks.uk e.masks.rk e.masks.ck e.masks.cn e.masks.lk e.masks.bits
      e.error_masks e.sums e.ct e.ko e.ms e.toss e.links e.openings e.challenge e.claims e.moves e.claim_moves c k ng
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⦃ r => Has (linked E (t.stream H) η P.j u cu) 3 r.1.val ∧
        Has (linked E (t.stream H) η P.j v cv) 3 r.2.val ⦄ := by
  have more {v u n o r o'} (h : Has (linked E (t.stream H) η P.j v u) n o) (e : o' = o ++ [r])
      (hr : Holds r (modOf (4 * n)) 128 4 fun c => lifted 128 2 (η (4 * n + c)) (fun e => u (2 * n + e)) +
        listSum E η (t.stream H (n + 1)) P.j v n c) : Has (linked E (t.stream H) η P.j v u) (n + 1) o' := by
    refine ⟨by simp [e, h.1], fun i hi => ?_⟩
    by_cases z : i = n
    · rw [e, z, show (o ++ [r])[n]! = r by rw [← h.1]; simp]
      exact hr.eq (by simp [Stride]) fun c hc => by simp only [linked, (at_row hc).1, (at_row hc).2]
    · rw [e, getElem!_pos (_ ++ _) i (by simp [h.1]; omega), List.getElem_append_left (by rw [h.1]; omega), ← getElem!_pos]
      exact h.2 i (by omega)
  refine index_loop _ (fun n (r : alloc.vec.Vec _ × alloc.vec.Vec _) => Has (linked E (t.stream H) η P.j u cu) n r.1.val ∧
    Has (linked E (t.stream H) η P.j v cv) n r.2.val) _ _ 3#usize _ (by simp) ⟨⟨rfl, by simp⟩, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi en ⟨hu, hv⟩
    have hi : i.val < 3 := hi
    simp only [commit_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair, residues_clone]
    refine spec_bind (link_own_spec hH hP hc R hk i hi) fun x ⟨b0, b1, b2⟩ => spec_bind (At.vec x (by simp [b0])) ?_
    rintro _ rfl
    refine spec_bind (push_val a _ (by rw [hu.1]; omega)) fun u' eu => spec_bind (At.vec x (by simp [b0])) ?_
    rintro _ rfl
    exact spec_bind (push_val b _ (by rw [hv.1]; omega)) fun v' ev => spec.ret ⟨_, rfl, more hu eu b1, more hv ev b2⟩
  · rintro it it' ⟨a, b⟩ en h
    simp only [commit_loop0.body, en, bind_tc_ok]
    exact spec.ret ⟨_, rfl, h⟩
omit X in
theorem claim_eq {f} (h1 : E.c1 = coin1 E f) (cap : E.L.cts ≤ 656) (few : E.T ≤ 128) (j) (v : Slot G → O) {u : ℕ → O} {ym : Fin 6 → O}
    (eu : ∀ k < 6, u k = nth ym k) (sk : O) (l : Fin 1 → O) (c : Fin 36) :
    (if c.val < 12 then linked E f (fun c => E.η (.ofNat 36 c)) j v u c else
      E.weigh ((c - 12) / 8) ((c - 12) % 8) (E.J sk fun _ => l 0) fun k => -(E.s.a k * sk)) = E.Ξ c ym v sk l := by
  split_ifs with z
  · rw [bridged (η := fun c => E.η (.ofNat 36 c)) h1
      (fun c _ r _ => by rw [show Fin.ofNat 36 c.val = c from Fin.ext (Nat.mod_eq_of_lt c.isLt)]) cap few j c z]
    rw [linked, lifted_congr fun e he => eu _ (by omega)]
  · rw [Scene.Ξ, if_neg z, show (fun _ => l 0) = l from funext fun r => congrArg l (Subsingleton.elim _ _)]
theorem send_lines (hP : InPlace P E) {ng mw} (hng : FieldsAre E {P.j} ng (-mapOf E mw)) {a me} (ha : ErrorsAre a P.j me 7440)
    {o : alloc.vec.Vec (alloc.vec.Vec U8)} {l} (ho : owned o.val = l) (few : l.length ≤ 100) {β} {g : _ → Result β} {post}
    (next : ∀ d, (let x := lines P.j fun y => pos Q0 (E.plain mw y + me y); owned d.val = l ++ x.1 :: x.2) → g d ⦃ post ⦄) :
    (do let r ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) ng.ua P.s.place
        let s0 ← Array.index_usize a 0#usize
        let x0 ← ring.residues.Residues.of .Q3 (alloc.vec.Vec.deref s0)
        let b0 ← engine.long.lattice.sent r x0
        let d1 ← alloc.vec.Vec.push o b0
        let s1 ← Array.index_usize a 1#usize
        let x1 ← ring.residues.Residues.of .Q3 (alloc.vec.Vec.deref s1)
        let b1 ← engine.long.lattice.sent ng.ub x1
        let d2 ← alloc.vec.Vec.push d1 b1
        let s2 ← Array.index_usize a 2#usize
        let x2 ← ring.residues.Residues.of .Q3 (alloc.vec.Vec.deref s2)
        let b2 ← engine.long.lattice.sent ng.ca x2
        let d3 ← alloc.vec.Vec.push d2 b2
        let s3 ← Array.index_usize a 3#usize
        let x3 ← ring.residues.Residues.of .Q3 (alloc.vec.Vec.deref s3)
        let b3 ← engine.long.lattice.sent ng.cb x3
        let d4 ← alloc.vec.Vec.push d3 b3
        g d4) ⦃ post ⦄ := by
  obtain ⟨-, -, v3, -⟩ := value_eq
  refine ua_at hng hP (by simp) fun ua hua => ?_
  step as ⟨s0, h0⟩
  refine sent_error (z := fun i => pos Q0 (E.plain mw (.ua P.j i) + me (.ua P.j i))) (by simp [Stride]) hua (h0 ▸ ha.e2) (by decide)
    (fun k => by simp only [nth, k.2, dif_pos, v3]; exact cong_sent ((sub_neg_eq_add ..).trans (add_comm ..))) fun b0 hb0 =>
    spec_bind (push_bytes _ _ ho hb0 (by omega)) fun d1 e1 => ?_
  step as ⟨s1, h1⟩
  refine sent_error (z := fun g => pos Q0 (E.plain mw (.ub g) + me (.ub g))) (by simp [Stride]) hng.ub (h1 ▸ ha.e3) (by decide)
    (fun k => by simp only [nth, k.2, dif_pos, v3]; exact cong_sent ((sub_neg_eq_add ..).trans (add_comm ..))) fun b1 hb1 =>
    spec_bind (push_bytes _ _ e1 hb1 (by simp; omega)) fun d2 e2 => ?_
  step as ⟨s2, h2⟩
  refine sent_error (z := fun _ => pos Q0 (E.plain mw .ca + me .ca)) (.inl rfl) hng.ca (h2 ▸ ha.e4) (by decide)
    (fun k => by simp only [v3]; exact cong_sent ((sub_neg_eq_add ..).trans (add_comm ..))) fun b2 hb2 =>
    spec_bind (push_bytes _ _ e2 hb2 (by simp; omega)) fun d3 e3 => ?_
  step as ⟨s3, h3⟩
  exact sent_error (z := fun g => pos Q0 (E.plain mw (.cb g) + me (.cb g))) (by simp [Stride]) hng.cb (h3 ▸ ha.e5) (by decide)
    (fun k => by simp only [nth, k.2, dif_pos, v3]; exact cong_sent ((sub_neg_eq_add ..).trans (add_comm ..))) fun b3 hb3 =>
    spec_bind (push_bytes _ _ e3 hb3 (by simp; omega)) fun d4 e4 => next d4 (by simp only [e4, lines, single, List.append_assoc]; rfl)
end Own
open Own
attribute [local irreducible] passed lifted listSum elem chain Engine.interval apart pos strand Moulin.Engine.cut Scene.Ξ
variable [X : Ext] {H : Calls} {P : Signer G} {D : Scene G} (hH : Serves H) (hP : InPlace P D)
include hH hP
theorem commit_step : ∀ e s c t p weigh d f, Is H P D 4 e s → CrsIs P D c → Weighed H D p (coinOf t) weigh → KeyOf d f →
    commit e c t p d ⦃ r => Ends (fun b o => Is H P D 5 r.2 o.1 ∧ owned b.val = o.2) r.1 (s.commit H P.j (coinOf t) f weigh) ⦄ := by
  rintro e s c t p weigh d f ⟨hb, hk, ho, hm, hph, t1, hc1, k, ek, hl⟩ hc hw hd
  have nv := n_val
  unfold KeyOf at hd
  unfold Held.commit
  rw [← hd]
  extract_lets src E dk masks cu ga mw me m
  have like : Like E D := hb.scene
  have hP' := like.place hP
  have hc' := like.crs hc
  have caps := hP'.laid.caps.1
  rw [Option.mem_def] at ek
  simp only [commit, ek, Wire.asks, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, hb.setting]
  refine spec_bind (links_weigh hH hl t) fun k' hl' => ?_
  have hl' : LinksAre k' t1 s.pr (some fun c => E.η (.ofNat 36 c)) := ⟨hl'.toss, hl'.projections, hl'.small, hl'.bw.1,
    fun c hc => Residues.eq (hl'.bw.2 c hc) fun r hr => weights_eq hH rfl hc hr⟩
  refine spec_bind (openings_new hH hP' hc' t (like.weighed hw) rfl (ct := e.ct.deref) (by rw [dv]; exact hk.ct) (ms := e.ms.deref)
    (by rw [dv]; exact ho.ms) (l := alloc.vec.Vec.deref e.phases) (by simpa using like.phases hph)) ?_
  rintro ⟨op, od⟩ ⟨hop, hod, small⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (test_own_spec (iv := alloc.vec.Vec.deref e.iv) (own := alloc.vec.Vec.deref od) (by simpa using hb.iv.1)
    (by simpa using hod) fun c hc => ⟨?_, (small c hc).trans (by norm_num)⟩) fun r hr => ?_
  · rw [nth, dif_pos (show c % 8 < 8 by omega), nth, dif_pos (show c / 8 < 3 by omega)]
    exact (hb.iv.2 _ _).trans_lt (by norm_num)
  have same : (∀ c < 24, Inner (9 * 2 ^ 152) (9 * 2 ^ 136) (nth (nth s.x.cu (c / 8)) (c % 8) +
      co (E.weigh (c / 8) (c % 8) (fun p => E.dot p (s.D.phase s.x) (s.D.phase s.x)) 0) 0)) ↔
      ∀ (i : Fin 3) (a : Fin 8), Inner (9 * 2 ^ 152) (9 * 2 ^ 136) (s.x.cu i a + co (E.weigh i a s.ow 0) 0) := by
    refine ⟨fun z i a => ?_, fun z c hc => ?_⟩
    · have := z (8 * i + a) (by omega)
      rwa [(at_row a.isLt).1, (at_row a.isLt).2, nth, dif_pos a.isLt, nth, dif_pos i.isLt] at this
    · rw [nth, dif_pos (show c % 8 < 8 by omega), nth, dif_pos (show c / 8 < 3 by omega)]; exact z _ _
  rw [propext same] at hr
  generalize Wire.check .OwnTerms _ = q at hr
  match r, q, hr with
  | .Err _, .error _, z => simp only [Wire.asks, bind_tc_ok]; exact spec.ret z
  | .Ok (), .ok (), _ =>
  simp only [Wire.asks, bind_tc_ok, Wire.ok_bind]
  refine spec_bind (draw_values hH hP' d true) ?_
  rintro ⟨x, a⟩ ⟨o1, o2, o3, o4⟩
  simp only [Std.uncurry_apply_pair, if_true] at o1 o2 o3 o4 ⊢
  have iv (v) (hv : v ∈ _) := fun i hi => interval_spec hH (names v hv) 1#usize ring.N (by decide) (by rw [nv]; decide) (d := d)
    (iv := i) (h := 3 * 2 ^ 47) (m := 17 * 2 ^ 15) hi (.inr rfl)
  have tp := tops.2.2.2.2.1
  have nar (v) (hv : v ∈ _) := fun i hi => narrow_spec hH (names v hv) 2#usize ring.N (by decide) (by rw [nv]; decide) (d := d)
    (c := i) (w := 15) (last := 881438214802) hi (tp.trans (by norm_num))
  have bc (v i) : |chain H (bytes d.val) 15 881438214802 v 2 i| ≤ 2 ^ 48 := (chain_le ..).trans (by exact_mod_cast tp.le)
  refine spec_bind intervals.2 fun i0 h0 => spec_bind (iv "lk" (by simp) i0 h0) fun il hil => spec_bind intervals.2 fun i1 h1 =>
    spec_bind (iv "fk" (by simp) i1 h1) fun ik hik => ?_
  rw [nv] at hil hik
  refine spec_bind chains.2.2.2.2.1 fun c0 g0 => spec_bind (nar "lk" (by simp) c0 g0) fun nl hnl =>
    spec_bind (plus_interval_spec (nv ▸ hnl) (iv := alloc.vec.Vec.deref il) (by simpa using hil.1) (bc _)
      fun i => by exact_mod_cast hil.2 i) fun lk hlk => ?_
  refine spec_bind chains.2.2.2.2.1 fun c1 g1 => spec_bind (nar "fk" (by simp) c1 g1) fun nf hnf =>
    spec_bind (plus_interval_spec (nv ▸ hnf) (iv := alloc.vec.Vec.deref ik) (by simpa using hik.1) (bc _)
      fun i => by exact_mod_cast hik.2 i) fun fk hfk => ?_
  have hlk : Short (alloc.vec.Vec.val lk) 1 1 (fun _ => mw (.lk 0)) (2 ^ 50) := hlk
  have hfk : Short (alloc.vec.Vec.val fk) 1 1 (fun _ => me (.ko 0)) (2 ^ 50) := hfk
  have o2 : OpenAre E {P.j} { x with lk := lk } mw 7440 := ⟨o2.1, o2.2, o2.3⟩
  have o3 : GapAre { x with lk := lk } mw 7440 := ⟨o3.1, o3.2, o3.3, o3.4⟩
  refine spec_bind (negated_spec hP' hc' o2 o3) fun ng hng => ?_
  have wrk (i k) : s.w (.rk i k) = s.x.w (.rk i k) := hk.w _ nofun
  have wsk : s.w .sk = s.x.w .sk := hk.w _ nofun
  have zv (i) (hi : i ∈ signers E) (ne : i ≠ P.j) := others o2 hi (by simpa using ne)
  refine spec_bind (links_all hH hP' hc'
    (e := { e with setting := P.s, iv_lk := il, iv_fk := ik, masks := { x with lk := lk }, error_masks := a, links := none })
    (w := s.x.w) (mw := mw) (u := s.own) (v := E.secret mw)
    ⟨rfl, hk.ct.1, ⟨fun i hi ne k => (wrk i k).trans (others (like.opened hb.opened) hi (by simpa using ne) k),
      fun i _ ne k => hb.errors.others i k ne⟩, ⟨zv, fun i hi ne k => by simp [Scene.secret, Scene.plain, zv i hi ne]⟩,
      hb.committed, hng.cm, like.phases hph, fun _ => rfl, hb.gap.sk, o3.sk, hb.gap.uk, o3.uk, hb.e0, hng.ka, hb.e1, hng.kb,
      ⟨like.opened hb.opened, fun k => (wrk _ k).symm⟩, ⟨o2, fun _ => rfl⟩, hb.errors.e2, ⟨_, hng, fun _ => rfl⟩, hb.errors.e3,
      hng.ub⟩ hl') ?_
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  simp only [Std.uncurry_apply_pair]
  have c1 : E.c1 = coin1 E (t1.stream H) := like.coin ▸ hc1
  refine spec_bind (on_spec hop (l := alloc.vec.Vec.deref e.own.lk) (l' := alloc.vec.Vec.deref e.own.sk)
    (by simpa using short_mono hk.lk (by norm_num)) (by simpa using short_mono hb.gap.sk (by norm_num))) fun z0 hz0 => ?_
  refine spec_bind (claims_of_spec (links := u.deref) (by rw [dv]; exact hu) hz0 hb.committed) fun cl hcl => ?_
  refine spec_bind (on_spec hop (l := alloc.vec.Vec.deref lk) (l' := alloc.vec.Vec.deref x.sk)
    (by simpa using short_mono hlk (by norm_num)) (by simpa using short_mono o3.sk (by norm_num))) fun z1 hz1 => ?_
  refine spec_bind (claims_of_spec (links := v.deref) (by rw [dv]; exact hv) hz1 hng.cm) fun mv hmv => ?_
  simp only [counts.2.2.1, bind_tc_ok]
  refine spec_bind (write_all (G := G) _ (y := fun c => E.Ξ c (six s.x.ym) s.own (s.w .sk) (fun r => s.w (.lk r)) + s.x.gm c)
    ⟨hcl.1, fun c => (hcl.2 c c.isLt).eq (by simp [Stride]) fun _ _ => by
      rw [nth_add.2, ← wsk, add_comm, claim_eq c1 caps hP'.parties.2 P.j s.own nth_add.1 _ fun r => s.w (.lk r)]⟩ (l := []) rfl (by simp)
    (fun _ _ _ _ e => by simp only [commit_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair])
    fun _ _ _ e => by simp only [commit_loop1.body, e, bind_tc_ok]; rfl) fun d0 e0 => ?_
  refine send_lines hP' hng o4 e0 (by simp) fun d4 e4 => ?_
  refine spec_bind (key_step_spec hk.sums o3 hlk (l := alloc.vec.Vec.deref fk) (by simpa using hfk)) fun ko hko => ?_
  have cut47 : engine.params.KEY_MASK_CUT.val = 47 := by unfold engine.params.KEY_MASK_CUT; rfl
  refine spec_bind (cut_spec hko _ (.inr cut47)) fun b4 hb4 => spec_bind (push_bytes _ _ e4 hb4 (by simp [lines])) fun d5 e5 => ?_
  refine spec_bind (write_all (G := G) _ (y := fun c => (E.map mw + me) (.cl c))
    ⟨hmv.1, fun c => (hmv.2 c c.isLt).eq (by simp [Stride]) fun _ _ => ?_⟩ e5 (by simp [lines])
    (fun _ _ _ _ e => by simp only [commit_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair])
    fun _ _ _ e => by simp only [commit_loop2.body, e, bind_tc_ok]; rfl) fun d6 e6 => ?_
  · rw [claim_eq c1 caps hP'.parties.2 P.j (E.secret mw) (ym := fun g => -E.hide mw (g.castAdd 36)) (fun k hk => by
      simp only [nth, hk, show k < 42 by omega, dif_pos]; rfl) (mw .sk) (fun r => mw (.lk r)) c, nth, dif_pos (by omega), add_comm]
    rw [Pi.add_apply (E.map mw), show me (.cl c) = 0 from rfl, add_zero, Scene.map, sub_eq_add_neg, Pi.neg_apply, mapOf]
    rfl
  unfold moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
  simp only [moulin_mpc.alloc.vec.Vec.Insts.CoreDefaultDefault, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  have co1 (x : ℕ → ℤ) {j} (hj : j < 16384) : co (elem 1 x 0) j = x j := by
    have := coefs_elem (d := 1) (.inl rfl) x j
    rwa [coefs, Nat.div_one, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, one_mul] at this
  have sz {x : ℕ → ℤ} (h : ∀ i, |x i| ≤ (3 * 2 ^ 47 : ℕ)) : size (elem 1 x 0) ≤ 3 * 2 ^ 47 := Moulin.Engine.size_le_iff.2 fun j => by
    by_cases hj : j < 16384
    · have := h j; rw [co1 _ hj]; rw [abs_le] at this; omega
    · rw [co_eq_zero _ (by omega)]; simp
  refine spec.ret ⟨⟨⟨rfl, hb.scene, hb.bits, hb.opened, hb.gap, hb.errors, hb.e0, hb.e1, hb.committed, hb.iv⟩,
    ⟨hk.w, hk.lk, hk.os, hk.on, hk.sums, hk.ct⟩, ⟨ho.ko, ho.ms⟩, ⟨t1, hc1, ⟨k', rfl, hl'⟩, op, rfl, hop⟩, like.symm.opened o2, o3,
    ⟨_, o4, fun l n1 n2 => ?_, fun l n1 n2 => ?_⟩, ⟨hil.1.1, fun i hi => (hil.1.2 i hi).trans (co1 _ hi).symm⟩,
    ⟨hik.1.1, fun i hi => (hik.1.2 i hi).trans (co1 _ hi).symm⟩, sz hil.2, sz hik.2⟩, ?_⟩
  · refine (Pi.add_apply s.m m _).trans ?_
    rw [hm]
    rcases l with _ | _ | _ | _ | _ | _ <;> first | exact absurd rfl (n1 _) | exact absurd rfl (n2 _) | exact zero_add _
  · refine (Pi.add_apply s.m m _).trans ?_
    rw [hm]
    rcases l with _ | _ | _ | _ | _ | _ <;> first
      | exact absurd rfl (n1 _) | exact absurd rfl (n2 _) | exact (add_zero _).trans (congrArg (pos Q0) (add_zero _))
  · rw [e6, cut47]
    simp only [Engine.sent, lines, List.nil_append, List.append_assoc, List.cons_append]
    rfl
end Refine.MoulinBlock.Engine
