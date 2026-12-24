import HostLayer.NetworkBuildLaws
import LedgerRules.MintLaneCredit
/-! End theorems on the byte instance: mined blocks, any served bytes, any disk. -/
variable [WalletNet.Prims]
namespace WalletNet
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore List
structure Rec where (hd : Hdr) (x : ByteArray) (b : Blk W)      -- header, bytes as served, block as nodes keep it
def tipM (M : List Rec) : W := (M.head?.map (·.hd.id)).getD initId
def hdOf {n : Net} (h : Hdr) : HostCore.Hd (sysOf n) := ⟨h.id, h.parent, h.anc, h.nonce.a.toNat * 15 / 2⟩
variable (d : Dial)
def cutX (x : ByteArray) : ByteArray × ByteArray := if d.builtLane.isSome then (dec x).getD default else (x, .empty)
def bodies (b : Blk W) : List (Body W) := b.flatten.map (·.1)
def rowsL (ys : List (Body W)) : List (Nat × Lane.Out Nat) := ((ys.filter (·.n == 0)).map mintRow).map fun m => (m.2.1, ⟨m.1 / 2 ^ 96, m.2.2.2.toNat, m.1 % 2 ^ 96, m.2.2.1.toNat⟩)
/-- The tree of mined chains. ids: header ids do not collide, and a header has one record. lane: the lane bytes parse, and the true rows
    pass the light test on the opening op (what an honest server sends). -/
structure Mined (Mi : List Rec → Prop) (op : Rec → W × (W × W) × Nat) : Prop where
  nil : Mi []
  down : ∀ {r M}, Mi (r :: M) → Mi M ∧ r.hd.parent = tipM M ∧ ∃ s, spv (netK d) ((netK d).stOf (M.map (·.b))) (r.hd, r.x) = some (s, r.b)
  ids : ∀ {M M'}, Mi M → Mi M' → tipM M = tipM M' → M = M'
  lane : ∀ {r M}, Mi (r :: M) → d.builtLane.isSome → (TransparentLane.wireM.parse (TransparentLane.cutG (cutX d r.x).2.toList).1).isSome ∧
    TransparentLane.lightG FixedLane.prim FixedLane.cz r.hd.laneH (op r).1 (op r).2.1 (op r).2.2 M.length (rowsL (bodies r.b)) = true
open Classical in
noncomputable def tru {n : Net} (Mi : List Rec → Prop) (v : Blk W → n.c.Blk) (i : W) : Option (Ch (sysOf n)) :=
  if h : ∃ M, Mi M ∧ tipM M = i then some (h.choose.map fun r => (hdOf r.hd, v r.b)) else none
variable {d} {Mi : List Rec → Prop} {op} (m : Mined d Mi op)
include m
theorem tru_iff {n : Net} {v i L} : tru (n := n) Mi v i = some L ↔ ∃ M, Mi M ∧ tipM M = i ∧ L = M.map fun r => (hdOf r.hd, v r.b) := by
  unfold tru; split <;> rename_i h
  · refine ⟨fun e => ⟨_, h.choose_spec.1, h.choose_spec.2, (Option.some.inj e).symm⟩, fun ⟨M, a, b, e⟩ => ?_⟩
    rw [e, m.ids h.choose_spec.1 a (h.choose_spec.2.trans b.symm)]
  · exact ⟨nofun, fun ⟨M, a, b, _⟩ => absurd ⟨M, a, b⟩ h⟩
theorem truth {n : Net} (v) : Truth (S := sysOf n) (tru Mi v) := by
  refine ⟨(tru_iff m).2 ⟨[], m.nil, rfl, rfl⟩, fun h => ?_, fun h => ?_⟩ <;> obtain ⟨M, a, rfl, e⟩ := (tru_iff m).1 h <;> cases M <;> cases e
  · exact ⟨rfl, (tru_iff m).2 ⟨_, (m.down a).1, (m.down a).2.1.symm, rfl⟩⟩
  · rfl
theorem sound_of {n : Net} {v r M} (a : Mi (r :: M)) {rd} (h : ∀ b, rd (M.map (v ·.b)) = some b → b = v r.b) : Sound (S := sysOf n) (tru Mi v) (hdOf r.hd, rd) := by
  intro L b t e; obtain ⟨M', a', p, rfl⟩ := (tru_iff m).1 t
  cases m.ids a' (m.down a).1 (p.trans (m.down a).2.1); rw [map_map] at e
  exact (tru_iff m).2 ⟨_, a, rfl, by rw [h b e]; rfl⟩
omit m
theorem spv_inv {s h x y} (e : spv (netK d) s (h, x) = some y) : (d.builtLane.isSome → (lnK d).word (cutX d x).2.toList = h.laneH) ∧
    (netK d).checkB (fun _ _ => true) none s (cutX d x).1 (some (h.anc, h.wtx)) (cutX d x).2 = .ok y := by
  have t {u : Except String _} (h : u.toOption = some y) : u = .ok y := by cases u <;> cases h; rfl
  have k : (netK d).builtLane = d.builtLane := rfl
  have w (b) : (netK d).laneW b = if d.builtLane.isSome then (lnK d).word b.toList else laneW d.o b.toList := rfl
  simp only [spv, k, w, cutX] at e ⊢; cases c : d.builtLane.isSome <;> simp only [c, Bool.false_eq_true, ite_false, ite_true] at e ⊢
  · exact ⟨nofun, t e⟩
  · obtain ⟨z, a, b⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨a, g⟩ := Option.filter_eq_some_iff.1 a
    rw [a]; exact ⟨fun _ => beq_iff_eq.1 g, t b⟩
theorem acc_inv {s x hd lb y} (a : (netK d).checkB (fun _ _ => true) none s x (some hd) lb = .ok y) : let e := d.sel (d.hi (ChainCircuits.St.n s))
    ∃ C r, checkBlock e.P e.o e.hs e.lim lane_ C (s, ()) hd x.toList = .ok r ∧ y = (r.1.1, addM e.o r.2.1 r.2.2 lb) ∧ (lb.size = 0 → r.2.2 = []) := by
  intro e
  have h : (netK0 e).checkB (fun _ _ => true) none s x (some hd) lb = .ok y := by
    refine Eq.trans ?_ a; show (netK0 (d.sel (d.hi (ChainCircuits.St.n s)))).checkB _ _ _ _ _ _ = cond (d.hi (ChainCircuits.St.n s)) ((netK0 (d.sel true)).checkB _ none s x (some hd) lb) ((netK0 (d.sel false)).checkB _ none s x (some hd) lb)
    cases d.hi (ChainCircuits.St.n s) <;> rfl
  have f {ε ε' α} {g : ε → ε'} {u : Except ε α} {v} (h : u.mapError g = .ok v) : u = .ok v := by cases u <;> cases h; rfl
  obtain ⟨r, a, b⟩ := bind_ok.1 (f h); have a := f a
  have b : y = (r.1.1, addM e.o r.2.1 r.2.2 lb) ∧ (lb.size = 0 → r.2.2 = []) := by
    split at b <;> cases b; rename_i c; exact ⟨rfl, fun z => by simpa [z] using c⟩
  dsimp only at a; split at a
  · exact ⟨_, r, ckTop a, b⟩
  · exact ⟨_, r, a, b⟩
def laneD (lb : Bytes) : List HeaderBytes.Cl := (257, [TransparentLane.wordM FixedLane.prim.H (TransparentLane.cutG lb).1, .ofNat (TransparentLane.cutG lb).2.1, .ofNat (TransparentLane.cutG lb).2.2]) :: PS.laneC FixedLane.prim lb
abbrev oL (d : Dial) : Ops W := { d.o with H := FixedLane.prim.H }
/-- one lane word, one list of d values -/
theorem ds_bind {a b : ByteArray} (p : (TransparentLane.wireM.parse (TransparentLane.cutG b.toList).1).isSome) (e : (lnK d).word a.toList = (lnK d).word b.toList)
    (h : HeaderBytes.Apart (oL d) (laneD a.toList) (laneD b.toList)) (z : ∀ c ∈ laneD b.toList, FixedLane.prim.H c.1 c.2 ≠ .z) : FixedLane.ds a = FixedLane.ds b ∧ (FixedLane.wire a).map ({ · with cnt := 0, st := 0 }) = (FixedLane.wire b).map ({ · with cnt := 0, st := 0 }) := by
  have e := (cons.inj (h.hd e)).1; have h := h.tl
  obtain ⟨⟨v, n⟩, q⟩ := Option.isSome_iff_exists.1 p
  cases p : TransparentLane.wireM.parse (TransparentLane.cutG a.toList).1 with
  | none => simp only [TransparentLane.wordM, laneD, PS.laneC, p, q, Option.toList, flatMap_singleton, forall_mem_cons] at e z; exact absurd e.symm z.2.2.1
  | some y =>
    obtain ⟨u, m⟩ := y
    simp only [TransparentLane.wordM, PS.laneC, p, q, Option.toList, flatMap_singleton] at e h
    have ok {x u m} (p : TransparentLane.wireM.parse x = some (u, m)) : TransparentLane.wireM.ok ({ u with cnt := 0, st := 0 }, m) :=
      let ⟨⟨⟨a, b, c, d, e, _⟩, _⟩, g⟩ := (Codec.enc_parse _ p).1
      ⟨⟨⟨a, b, c, d, e, Codec.le_ok.2 (Nat.pow_pos (by decide)), Codec.le_ok.2 (Nat.pow_pos (by decide))⟩, rfl⟩, g⟩
    have e := HeaderBytes.words_inj (h.tl.tl.hd (cons.inj (h.tl.hd e)).1)
    have e := (TransparentLane.wireM.enc_inj (r := []) (s := []) (ok p) (ok q) (by rw [e])).1
    obtain ⟨⟩ := u; obtain ⟨⟩ := v
    simp only [Prod.mk.injEq, TransparentLane.Wire.mk.injEq] at e
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, _⟩, rfl⟩ := e
    simp only [FixedLane.ds, FixedLane.wire, FixedLane.decM, TransparentLane.decB, p, q, Option.filter]
    split <;> exact ⟨rfl, rfl⟩
variable (n : ChainCircuits.NumInj d.o) (ok : ∀ c, (d.sel c).P.Ok)
include m ok
/-- a mined chain is a run of the model's validator; each record is its block and mints -/
theorem good : ∀ {M}, Mi M → ChainS d.o d.P d.hs (schN d) ((M.map (·.b)).map (mb d)) (archM d (M.map (·.b))).st ∧
    ∀ r M', M = r :: M' → let e := d.sel (d.hi M'.length); ∃ C s y, checkBlock e.P e.o e.hs e.lim lane_ C (s, ()) (r.hd.anc, r.hd.wtx) (cutX d r.x).1.toList = .ok y ∧
      r.b = addM d.o y.2.1 y.2.2 (cutX d r.x).2 ∧ (∀ z ∈ y.2.1.flatten, z.1.n ≠ 0) ∧ (d.builtLane.isSome = false → y.2.2 = []) ∧
      ∃ A, (archM d (M.map (·.b))).ancs = (archM d (M'.map (·.b))).ancs ++ [A] ∧ A.word d.o d.P = r.hd.anc
  | [], _ => ⟨.nil, nofun⟩
  | r :: M, a => by
    obtain ⟨a', -, s, e⟩ := m.down a; have i := (good a').1
    have l : (archM d (M.map (·.b))).st.n = M.length := by simpa using (idx_le (fun t => ok _) i).1
    obtain ⟨C, y, c, e, z⟩ := acc_inv (spv_inv e).2
    obtain ⟨c1, c2⟩ := (checkBlock_ok ..).1 c
    obtain ⟨_, -, -, ap, -⟩ := checkBytes_sound _ _ _ _ _ c1
    have ap : applyS d.o d.P d.hs (schN d) (archM d (M.map (·.b))).st (y.2.1, y.2.2.map (mintCm d.o)) = .ok y.1.1 := by
      simp only [applyL, bind_ok, pure, Except.pure, Except.ok.injEq] at ap; obtain ⟨_, _, _, _, _, ap, _, _, q⟩ := ap; rw [← q]; exact ap
    obtain ⟨-, ck, hs, -, nx⟩ := (apply_iff (ok _)).1 ap
    have nz : ∀ z ∈ y.2.1.flatten, z.1.n ≠ 0 := fun z u v => by have := ck z u _ mem_cons_self; simp [v] at this
    have eb : r.b = addM d.o y.2.1 y.2.2 (cutX d r.x).2 := (Prod.mk.inj e).2
    have eb' : mb d r.b = _ := eb ▸ (addM_kept nz).1
    have ch := ChainS.cons i (eb' ▸ ap)
    refine ⟨by rw [archM_eq, map_cons, map_cons, ch.arch.1]; exact ch, ?_⟩
    rintro _ _ ⟨⟩; refine ⟨C, _, y, l ▸ c, eb, nz, fun k => z (by simp [cutX, k]), ?_⟩
    unfold applyS at ap
    rw [map_cons, archM_eq d (r.b :: _), map_cons, archS, ← archM_eq, eb']; simp only [Arch.push, ap]
    refine ⟨_, rfl, ?_⟩; rw [← (Prod.mk.inj c2).1, nx]; rfl
theorem anc_true : ∀ {M}, Mi M → (archM d (M.map (·.b))).ancs.tail.map (·.word d.o d.P) = M.reverse.map (·.hd.anc)
  | [], _ => rfl
  | r :: M, a => by
    obtain ⟨_, _, _, -, -, -, -, A, e, w⟩ := (good m ok a).2 r M rfl; have l := (ancs_n (d := d) (M.map (·.b))).1
    rw [e, tail_append_of_ne_nil (by intro z; simp [z] at l), map_append, anc_true (m.down a).1]; simp [w]
omit m ok in
theorem addM_bodies {b : Blk W} {ms lb} (nz : ∀ y ∈ b.flatten, y.1.n ≠ 0) : let ys := bodies (addM d.o b ms lb)
    ys.filter (·.n != 0) = bodies b ∧ (ys.filter (·.n == 0)).map (mintRow · |>.2) = ms ∧ bodies (keptL d ys) = ys := by
  have a : (bodies b).filter (·.n != 0) = bodies b := filter_eq_self.2 fun y u => by obtain ⟨t, v, rfl⟩ := mem_map.1 u; simpa using nz t v
  have c : (bodies b).filter (·.n == 0) = [] := filter_eq_nil_iff.2 fun y u => by obtain ⟨t, v, rfl⟩ := mem_map.1 u; simpa using nz t v
  obtain ⟨l, e, f⟩ : ∃ l : List (Mint × Nat), bodies (addM d.o b ms lb) = bodies b ++ l.map (fun x => mintBody d.o x.2 x.1) ∧ l.map (·.1) = ms := by
    refine ⟨ms.zip (FixedLane.ds lb ++ ms.map fun _ => 0), ?_, map_fst_zip (by simp)⟩
    unfold addM; split
    · cases ms <;> simp_all
    · simp [bodies, Function.comp_def]
  have p : (l.map fun x => mintBody d.o x.2 x.1).filter (·.n != 0) = [] := filter_eq_nil_iff.2 fun y u => by obtain ⟨t, v, rfl⟩ := mem_map.1 u; simp [mintBody]
  have q : (l.map fun x => mintBody d.o x.2 x.1).filter (·.n == 0) = _ := filter_eq_self.2 fun y u => by obtain ⟨t, v, rfl⟩ := mem_map.1 u; simp [mintBody]
  simp only [e, keptL, filter_append, a, c, p, q, append_nil, nil_append, map_map, Function.comp_def, row_body, f, true_and]
  simp only [bodies, flatten_cons, flatten_nil, append_nil, map_map, Function.comp_def, map_id']
  congr 1; refine map_congr_left fun x _ => ?_; simp only [mintBody, mintRow, headD_cons, W4.ofNat_toNat]
variable (d Mi op) in
/-- what the host passes on: any bytes under a mined header, whose listed calls do not collide with the mined bytes' -/
def ServedF (y : Offer (sysOf (netK d))) : Prop := ∃ r M x, Mi (r :: M) ∧ y = (hdOf r.hd, fun ch => (spv (netK d) ((netK d).stOf ch) (r.hd, x)).map (·.2)) ∧
  (∀ c, ¬Clash d.o (HeaderBytes.calls (d.sel c).P d.o (cutX d x).1.toList) (HeaderBytes.calls (d.sel c).P d.o (cutX d r.x).1.toList)) ∧
  HeaderBytes.Apart (oL d) (laneD (cutX d x).2.toList) (laneD (cutX d r.x).2.toList) ∧ ∀ c ∈ laneD (cutX d r.x).2.toList, FixedLane.prim.H c.1 c.2 ≠ .z
variable (d Mi op) in
/-- what the light host's adoption passes: any opening c, G word g and bodies ys under a mined header -/
def ServedL (y : Offer (sysOf (netL d))) : Prop := ∃ r M c g ys, Mi (r :: M) ∧ y = (hdOf r.hd, lightRd d (r.hd, c) g ys) ∧
  let t := c.2.getLastD []; let P := (d.sel (d.hi M.length)).P
  ¬Clash d.o ((PS.Str.mk (ys.filter (·.n != 0)) (t.drop (if d.builtLane.isSome then 3 else 0)) (((ys.filter (·.n == 0)).map mintRow).map (·.2))).calls P d.o) ((PS.strOf P d.o (cutX d r.x).1.toList).calls P d.o) ∧
  HeaderBytes.Apart (oL d) [(257, [t.getD 0 .z, t.getD 1 .z, t.getD 2 .z])] [(257, [(op r).1, (op r).2.1.1, (op r).2.1.2])] ∧
  ∀ a ∈ TransparentLane.cG FixedLane.cz g M.length (rowsL ys), ∀ b ∈ TransparentLane.cG FixedLane.cz (op r).2.2 M.length (rowsL (bodies r.b)), ∀ w, FixedLane.cz.P.h a.1 a.2 = some w → FixedLane.cz.P.h b.1 b.2 = some w → a = b
include n
theorem sound_full {y} (h : ServedF d Mi y) : Sound (tru (n := netK d) Mi id) y := by
  obtain ⟨r, M, x, a, rfl, c1, c2, c3⟩ := h; refine sound_of m a fun b e => ?_
  obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨-, -, s, t⟩ := m.down a
  have e := spv_inv e'; have t := spv_inv t
  have ds : FixedLane.ds (cutX d x).2 = FixedLane.ds (cutX d r.x).2 := by
    cases k : d.builtLane.isSome
    · simp [cutX, k]
    · exact (ds_bind (m.lane a k).1 ((e.1 k).trans (t.1 k).symm) c2 c3).1
  exact congrArg (·.2) ((checkB_sound n ok ds e.2 t.2).resolve_right fun ⟨c, h⟩ => c1 c h)
theorem sound_light {y} (h : ServedL d Mi op y) : Sound (tru (n := netL d) Mi (keptL d <| bodies ·)) y := by
  obtain ⟨r, M, c, g, ys, a, rfl, c1, c2, c3⟩ := h; refine sound_of m a fun b e => ?_
  obtain ⟨t, e⟩ := Option.ite_none_right_eq_some.1 e; cases e; erw [length_map] at t
  simp only [lightOk, Bool.and_eq_true, Bool.or_eq_true] at t
  obtain ⟨_, _, y, k, eb, nz, z, -⟩ := (good m ok a).2 r M rfl
  obtain ⟨u, v⟩ := (light_sound (s' := y.1) (b := y.2.1) (ms := y.2.2) n (ok _).on (ok _).C.1 k t.1.1.1).resolve_right c1
  obtain ⟨p, q, -⟩ := addM_bodies (d := d) (ms := y.2.2) (lb := (cutX d r.x).2) nz; rw [← eb] at p q
  refine keptL_eq (u.trans p.symm) ?_
  have v : ((ys.filter (·.n == 0)).map mintRow).map (·.2) = (((bodies r.b).filter (·.n == 0)).map mintRow).map (·.2) := v.trans (q.symm.trans (map_map ..).symm)
  cases k3 : d.builtLane.isSome
  · have q := q.trans (z k3); rw [map_eq_nil_iff.1 q] at v ⊢; exact map_eq_nil_iff.1 v
  · have w := (m.lane a k3).2; have t := t.1.1.2.resolve_left (by cases e : d.builtLane <;> simp_all)
    simp only [TransparentLane.lightG, Bool.and_eq_true, beq_iff_eq] at w t
    have j := c2.hd (t.1.trans w.1.symm); simp only [cons.injEq] at j
    have l := (TransparentLane.g_step t.2 (j.2.1 ▸ w.2) c3).2; unfold rowsL at l
    generalize (ys.filter _).map mintRow = A, ((bodies r.b).filter _).map mintRow = B at l v
    clear t w c1 c2 c3; induction A generalizing B <;> cases B <;> simp only [map_cons, cons.injEq, map_nil, reduceCtorEq, Prod.mk.injEq, Lane.Out.mk.injEq] at l v ⊢
    rename_i i _ _; exact ⟨Prod.ext (by omega) v.1, i _ l.2 v.2⟩
omit m n ok
/-- Reach, with the offers of a class -/
inductive Fed {S : Sys} (V : Offer S → Prop) : HostCore.St S → List S.I → Prop
  | empty (k) : Fed V (boot k none) []
  | load {s U} (k) : Fed V s U → (S.tag s.k = S.tag k → s.k = k) → Fed V (boot k (some s.v)) []
  | adopt {s t U f xs g} : Fed V s U → (∀ x ∈ xs, V x) → s.adopt f xs g = some t → Fed V t U
  | act {s U} (r) : Fed V s U → Fed V (s.act r) (r :: U)
  | pass {s t U n r r'} : Fed V s U → s.pass n r r' = some t → Fed V t (r' :: U.erase r)
  | out {s t U now a q an co w} : Fed V s U → s.out now a q an co = some (w, t) → Fed V t U
theorem Fed.reach {S : Sys} {V T s U} (h : ∀ x, V x → Sound (S := S) T x) (r : Fed V s U) : Reach T s U := by
  induction r with
  | empty k => exact .empty k | load k _ a i => exact .load k i a | adopt _ a e i => exact .adopt i (fun x u => h x (a x u)) e
  | act r _ i => exact .act r i | pass _ e i => exact .pass i e | out _ e i => exact .out i e
variable {X : ChainCircuits.Tab W} (st : d.st = some X) {k : PK W × W} {ks : List (PK W × W)}
variable (d X k) in
/-- what is shown is the stateless credit on the mined chain: inside it, and equal (balance too) unless seals of notes found collide -/
def Shows (bs : List (Blk W)) (held : List (Note W)) : Prop := let key := pakV d.o k.1.au k.2; let C := creditF d.o d.P d.hs key (rdN d X k) (archM d bs) bs
  (∀ x ∈ held, x ∈ C) ∧ ∀ D, Safe.NC d.o.H (zero d.o) D → Safe.NumInj d.o → (∀ b ∈ bs, ∀ y ∈ bodies b, ∀ x ∈ rdN d X k y, sealC d.o (key x.1) x.2 ⊆ D) →
    held.Perm C ∧ (held.map (·.v.toNat)).sum = (C.map (·.v.toNat)).sum
include m ok st
theorem shows {n : Net} {v blk nt} {s : HostCore.St (sysOf n)} {U} (I : IsK d.o d.P d.hs (sysOf n) s.k blk nt (pakV d.o k.1.au k.2) (rdN d X k)) (R : Reach (tru Mi v) s U)
    (kp : ∀ b ms lb, (∀ y ∈ List.flatten b, y.1.n ≠ 0) → bodies (blk (v (addM d.o b ms lb))) = bodies (addM d.o b ms lb)) :
    ∃ M, Mi M ∧ tipM M = s.v.tip ∧ s.v = viewOf s.k (M.map fun r => (hdOf r.hd, v r.b)) ∧ Shows d X k (M.map (·.b)) (s.v.held.map fun e => (nt e.x).2) := by
  obtain ⟨L, o⟩ := tip_true (truth m v) R; obtain ⟨M, a, t, rfl⟩ := (tru_iff m).1 o
  refine ⟨M, a, t, (cache (truth m v) R o).1, ?_⟩
  have g : ∀ {M}, Mi M → ∀ r ∈ M, bodies (blk (v r.b)) = bodies r.b ∧ Kept r.b (mb d r.b) ∧ ∀ y ∈ r.b.flatten, y.1.n = 0 → mintCm d.o (mintRow y.1).2 ∈ y.1.leaves := by
    intro M; induction M with
    | nil => exact fun _ => nofun
    | cons r M i =>
      intro a; obtain ⟨_, _, y, -, eb, nz, -⟩ := (good m ok a).2 r M rfl
      exact forall_mem_cons.2 ⟨eb ▸ ⟨kp _ _ _ nz, (addM_kept nz).2⟩, i (m.down a).1⟩
  have fm {α} (f : Body W → List α) (b : Blk W) : b.flatten.flatMap (f ·.1) = (bodies b).flatMap f := by rw [bodies, flatMap_map]
  have kk : ∀ r ∈ M, Kept (blk (v r.b)) (mb d r.b) := fun r u => by
    have := g a r u; unfold Kept prs Blk.leaves at *
    rw [fm (fun y => y.pairs.map (y.x, ·)) (blk _), fm Body.leaves (blk _), this.1, ← fm, ← fm]; exact this.2.1
  have mem {r y} (u : r ∈ M) (w : y ∈ (blk (v r.b)).flatten) : y.1 ∈ bodies r.b := (g a r u).1 ▸ mem_map_of_mem w
  have h := fun D => held_net (D := D) (bs := M.map (·.b)) st k I (truth m v) R o ⟨fun _ => ok _, _, (good m ok a).1⟩
    (by simp only [KeptL, map_map, forall_mem_map, Function.comp_def]; exact ⟨fun r u => ⟨_, mem_map_of_mem u, kk r u⟩, fun r u => ⟨_, mem_map_of_mem u, kk r u⟩⟩)
    (forall_mem_map.2 fun r u y w => by obtain ⟨z, p, e⟩ := mem_map.1 (mem u w); exact e ▸ (g a r u).2.2 z p)
  have e : creditF d.o d.P d.hs (pakV d.o k.1.au k.2) (rdN d X k) (archM d (M.map (·.b))) ((M.map fun r => (hdOf (n := n) r.hd, v r.b)).map (blk ·.2)) =
      creditF d.o d.P d.hs (pakV d.o k.1.au k.2) (rdN d X k) (archM d (M.map (·.b))) (M.map (·.b)) := by
    simp only [creditF, fm, flatMap_map]; rw [flatMap_congr fun r u => by rw [(g a r u).1]]
  simp only [e] at h
  refine ⟨forall_mem_map.2 (h []).1, fun D nc ni sub => (fun p => ⟨p, balance_eq p⟩) ((h D).2 nc ni (forall_mem_map.2 fun r u x w => ?_))⟩
  obtain ⟨y, p, q, -⟩ := mem_scanK.1 (I.scan _ ▸ mem_map_of_mem (f := nt) w); exact sub _ (mem_map_of_mem u) _ (mem u p) _ q
include n
/-- Full host: any disks, any served bytes. The tip is mined; balance, plans and forms are the stateless wallet's on that chain. -/
theorem host_full {s : HostCore.St (sysOf (netK d))} {U} (R : Fed (ServedF d Mi) s U) (e : s.k = k :: ks) : ∃ M, Mi M ∧ tipM M = s.v.tip ∧
    Shows d X k (M.map (·.b)) (s.v.held.map (·.x.2)) ∧ (∀ t a r co, ∀ q ∈ s.build t a r co, (sysOf (netK d)).build () s.k (M.map (·.b)) r co = some q) ∧
    ∀ t a q an co, ∀ w ∈ s.out t a q an co, (sysOf (netK d)).rid q ∈ U ∧ (sysOf (netK d)).prove () s.k (M.map (·.b)) q an co = some w.1 := by
  have R := R.reach fun _ => sound_full m n ok
  obtain ⟨M, a, t, v, h⟩ := shows m ok st (e ▸ isK_full st k ks) R fun _ _ _ _ => rfl
  have c : s.v.chain = M.map (·.b) := by rw [v, viewOf_eq, map_map]; rfl
  exact ⟨M, a, t, h, fun _ _ _ _ _ u => c ▸ (Option.ite_none_right_eq_some.1 u).2, fun _ _ _ _ _ w u =>
    have := out_eq (w := w.1) (t := w.2) u; ⟨(attended (truth m _) R this.1).1, c ▸ this.2.1⟩⟩
/-- Light host: any disks, streams and advice. A form is the pack of the full stateless prove, whenever that answers. -/
theorem host_light {s : HostCore.St (sysOf (netL d))} {U} (R : Fed (ServedL d Mi op) s U) (e : s.k = k :: ks) : ∃ M, Mi M ∧ tipM M = s.v.tip ∧
    Shows d X k (M.map (·.b)) (s.v.held.map (·.x.2)) ∧ s.v.chain = M.map (keptL d <| bodies ·.b) ∧
    ∀ t a q an co, ∀ w ∈ s.out t a q an co, (sysOf (netL d)).rid q ∈ U ∧
      ∀ sg co', ∀ x ∈ (netK d).c.prove (keyF (netL d) s.k) () (M.map (·.b)) q.plan sg [] q.fee (M.length - an) co', w.1.1 = x.1 := by
  have R := R.reach fun _ => sound_light m n ok
  obtain ⟨M, a, t, v, h⟩ := shows m ok st (e ▸ isK_light st k ks) R fun _ _ _ z => (addM_bodies z).2.2
  have c : s.v.chain.length = M.length := by rw [v, viewOf_eq]; simp
  refine ⟨M, a, t, h, by rw [v, viewOf_eq, map_map]; rfl, fun _ _ q an _ w u => ?_⟩
  obtain ⟨g, p, z, A, -⟩ := out_eq (w := w.1) (t := w.2) u
  refine ⟨(attended (truth m _) R g).1, fun sg co' x f => light_full (ch' := M.map (·.b)) (sg := sg) (co' := co') p (c.trans (length_map _).symm) (by erw [length_map]; exact f) ?_⟩
  have A : (M.reverse.map (·.hd.anc))[an - 1]? = some ((netL d).ancOf w.1.1) := by rw [v, viewOf_eq] at A; simpa [hdOf, Function.comp_def] using A
  have l : an ≤ M.length := by have := (List.getElem?_eq_some_iff.1 A).1; simp at this; omega
  have g : (coreA0 (d.sel (d.nb (show Plan W from q.plan).q.hd.branch)) (archM d)).prove (keyF (netL d) s.k) () (M.map (·.b)) q.plan sg [] q.fee (M.length - an) co' = some x := by
    rw [← (show _ = some x from f)]; show _ = cond (d.nb (show Plan W from q.plan).q.hd.branch) (coreA0 (d.sel true) (archM d)).prove (coreA0 (d.sel false) (archM d)).prove _ _ _ _ _ _ _ _ _
    cases d.nb (show Plan W from q.plan).q.hd.branch <;> rfl
  obtain ⟨y, g', rfl⟩ := Option.map_eq_some_iff.1 g; obtain ⟨B, hB, b⟩ := Option.bind_eq_some_iff.1 g'
  erw [length_map, Nat.sub_sub_self l] at hB
  rw [← anc_true m ok a, getElem?_map, getElem?_tail, show an - 1 + 1 = an by omega] at A; erw [hB] at A
  exact (Option.some.inj A).symm.trans (anc_of b).symm
omit n st in
/-- the light host's spent test is the archive's, so its Part is the stateless one, refusals included -/
theorem part_light {M} (a : Mi M) (ks q co) : (coreA d (archL d)).part ks () (M.map (keptL d <| bodies ·.b)) q co = (coreK d).part ks () (M.map (·.b)) q co := by
  have g : ∀ {M}, Mi M → ∀ r ∈ M, ∀ p : Nat × W × W → Bool, ((keptL d (bodies r.b)).flatten.flatMap fun y => y.1.pairs.map fun g => (y.1.x.toNat, g)).all p =
      ((mb d r.b).1.flatten.flatMap fun y => y.1.pairs.map fun g => (y.1.x.toNat, g)).all p := by
    intro M; induction M with
    | nil => exact fun _ => nofun
    | cons r M i =>
      intro a; obtain ⟨_, _, y, -, eb, nz, -⟩ := (good m ok a).2 r M rfl
      refine forall_mem_cons.2 ⟨fun p => ?_, i (m.down a).1⟩
      rw [eb, (addM_kept nz).1, keptL, (addM_bodies nz).1]; simp [bodies, mintBody, all_flatMap, Function.comp_def]
  have lv : (archL d (M.map (keptL d <| bodies ·.b))).live d.o d.P d.hs = (archM d (M.map (·.b))).live d.o d.P d.hs := by
    funext mk; rw [archM_eq]; simp only [Arch.live, (good m ok a).1.arch.2.1, viewsM, archL, length_map, length_reverse, all_map, all_reverse, Function.comp_def, Blk.view]
    exact Bool.eq_iff_iff.2 (by simp only [all_eq_true (l := M)]; exact forall₂_congr fun r u => by rw [g a r u])
  have h (c) : (coreA0 (d.sel c) (archL d)).part ks () (M.map (keptL d <| bodies ·.b)) q co = (coreA0 (d.sel c) (archM d)).part ks () (M.map (·.b)) q co := by
    show Option.map _ (Option.map _ (Option.bind (draft _ _ ((archL d _).live d.o d.P d.hs) _ _ _ _) _)) = Option.map _ (Option.map _ (Option.bind (draft _ _ ((archM d _).live d.o d.P d.hs) _ _ _ _) _))
    erw [lv, length_map, length_map]; rfl
  show cond (d.hi (List.length _)) (coreA0 (d.sel true) (archL d)).part (coreA0 (d.sel false) (archL d)).part _ _ _ _ _ =
    cond (d.hi (List.length _)) (coreA0 (d.sel true) (archM d)).part (coreA0 (d.sel false) (archM d)).part _ _ _ _ _
  erw [length_map, length_map]; cases d.hi M.length <;> exact h _
omit m n ok st
/-- Mined.down from the node's own check (the lane of field builtLane, two lanes of proofs) -/
theorem node_spv {e : Dial} (k3 : e.builtLane.isSome) (two : e.lim.two = true) (cc : e.cc e.P.branch = false) {ck l s x h lb y} (a : (netK0 e).checkB ck (some l) s x (some h) lb = .ok y) (z : l.lb.size > 0) :
    (lnK e).word l.lb.toList = l.w ∧ (netK0 e).checkB (fun _ _ => true) none s x (some h) l.lb = .ok y := by
  have f {ε ε' α} {g : ε → ε'} {u : Except ε α} {v} (h : u.mapError g = .ok v) : u = .ok v := by cases u <;> cases h; rfl
  have a := f a; simp only [k3, cc, Bool.false_eq_true, ite_false, ite_true] at a
  have f2 {ε α β} {g : α → β} {u : Except ε α} {v} (h : u.map g = .ok v) : ∃ r, u = .ok r ∧ v = g r := by cases u <;> cases h; exact ⟨_, rfl, rfl⟩
  obtain ⟨r, a', rfl⟩ := f2 a
  obtain ⟨c, ⟨-, w⟩, -⟩ := (withLane_ok ..).1 a'; refine ⟨w, ?_⟩
  have c1 := ckTop c; unfold checkTop at c; rw [c1] at c; simp only [Except.bind] at c
  show Except.mapError _ (Except.bind (Except.mapError _ ((if e.lim.two then _ else _ : _ → _ → _ → Except _ _) _ _ _)) _) = _
  rw [if_pos two]; unfold checkTop; erw [c1]; simp only [Except.bind]
  rw [if_pos]; · simp [Except.mapError, z, pure, Except.pure]; rfl
  split at c <;> cases c; rename_i c; refine all_eq_true.2 fun q u => ?_
  have := all_eq_true.1 c q u; revert this; cases (dec ⟨q.2.toArray⟩ : Option W) <;> simp
theorem mined_nil (d op) : Mined d (· = []) op := ⟨rfl, nofun, fun a b _ => a.trans b.symm, nofun⟩
/-- ids is met by the prefixes of any one chain whose header ids differ from each other and from initId -/
theorem ids_chain : ∀ {C : List Rec}, (initId :: C.map (·.hd.id)).Nodup → ∀ {M M'}, M <:+ C → M' <:+ C → tipM M = tipM M' → M = M'
  | [], _, _, _, a, b, _ => (eq_nil_of_suffix_nil a).trans (eq_nil_of_suffix_nil b).symm
  | r :: C, h, M, M', a, b, e => by
    have t {M} (a : M <:+ C) : tipM M ≠ r.hd.id := fun e => by
      simp only [map_cons, nodup_cons, mem_cons, not_or] at h
      cases M with | nil => exact h.1.1 e | cons x _ => exact h.2.1 (e ▸ mem_map_of_mem (f := (·.hd.id)) (a.subset mem_cons_self))
    rcases suffix_cons_iff.1 a with rfl | a <;> rcases suffix_cons_iff.1 b with rfl | b
    · rfl
    · exact absurd e.symm (t b)
    · exact absurd e (t a)
    · exact ids_chain (h.sublist ((sublist_cons_self ..).cons_cons _)) a b e
/-- the mined bytes themselves are accepted: an honest server's bytes give a full host the mined block -/
theorem honest_full (m : Mined d Mi op) {r M} (a : Mi (r :: M)) : (spv (netK d) ((netK d).stOf (M.map (·.b))) (r.hd, r.x)).map (·.2) = some r.b :=
  let ⟨_, _, _, e⟩ := m.down a; by rw [e]; rfl
end WalletNet
#print axioms WalletNet.host_full
#print axioms WalletNet.host_light
#print axioms WalletNet.part_light
#print axioms WalletNet.node_spv
