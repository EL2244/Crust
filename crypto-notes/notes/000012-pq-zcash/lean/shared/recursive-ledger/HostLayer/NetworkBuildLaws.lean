import HostLayer.BlockTestSoundness
import HostLayer.LoadAndUserActs
import ByteInstance.LightHost
import LedgerRules.DiversifiedKemBinding
/-! The laws on the byte instance: sysOf (netK d), sysOf (netL d). -/
variable [WalletNet.Prims]
namespace WalletNet
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HostCore List
variable (d : Dial)
def schN : Sched := fun t => ((d.sel (d.hi t)).P, d.hs)
def mb (b : Blk W) : MB W := ((unm b).1, (unm b).2.map (mintCm d.o))
theorem archM_eq : ∀ ch, archM d ch = archS d.o d.P d.hs (schN d) (ch.map (mb d))
  | [] => rfl
  | b :: ch => by rw [map_cons, archS, ← archM_eq ch]; rfl
variable {d} {X : ChainCircuits.Tab W} (st : d.st = some X) (k : PK W × W) (r : List (PK W × W))
def rdN (d : Dial) (X : ChainCircuits.Tab W) (k : PK W × W) (b : Body W) : List (Nat × Note W) :=
  (if b.n == 0 then (X.m.minted d.o d.P k.1.au k.2 (mintRow b)).toList else ((DefaultFormat.all X).flatMap (·.scan d.o (d.sel (d.nb b.branch)).P k.1.au k.2 b)).eraseDups).map fun y => (y.j, y.nt)
theorem rdN_leaf {k b x} (on : ∀ c, d.P.off c = false) (mt : b.n = 0 → mintCm d.o (mintRow b).2 ∈ b.leaves) (h : x ∈ rdN d X k b) : x.2.cm d.o ∈ b.leaves := by
  obtain ⟨g, m, rfl⟩ := mem_map.1 h; split at m <;> rename_i z
  · obtain ⟨rfl, e⟩ := (PS.minted_iff on).1 (Option.mem_toList.1 m)
    have := mt (beq_iff_eq.1 z); rw [mintCm, ← e] at this; exact this
  · obtain ⟨V, -, v⟩ := mem_flatMap.1 (mem_eraseDups.1 m); cases V
    · exact (PS.scan_sound (P := (d.sel (d.nb b.branch)).P) on v).2
    · exact (PD.scan_sound (P := (d.sel (d.nb b.branch)).P) on v).2
include st in
theorem isK_full : IsK d.o d.P d.hs (sysOf (netK d)) (k :: r) id id (pakV d.o k.1.au k.2) (rdN d X k) := by
  obtain ⟨P, H, o, lim, k3, _, up, eo⟩ := d; cases st; exact ⟨fun _ _ => rfl, fun _ => map_id _, fun _ _ => Iff.rfl⟩
include st in
theorem isK_light : IsK d.o d.P d.hs (sysOf (netL d)) (k :: r) id id (pakV d.o k.1.au k.2) (rdN d X k) := by
  obtain ⟨P, H, o, lim, k3, _, up, eo⟩ := d; cases st; exact ⟨fun _ _ => rfl, fun _ => map_id _, fun _ _ => Iff.rfl⟩
/-- what the model's accept says in the byte instance -/
theorem accept_full (ks ch b x) : ((netK d).c.accept ks () ch b x).1 = accept d.o d.P d.hs (archM d ch) (ks x.1) x.2 := rfl
theorem blind_full {T} : Blind (S := sysOf (netK d)) T (·.1) :=
  ⟨fun _ a b => Option.some.inj (a.symm.trans b), fun _ a b _ => congrArg (·.1) (Option.some.inj (a.symm.trans b))⟩
theorem light_inv {a ks ch q an co w} (h : (sysOf (netL d)).prove a ks ch q an co = some w) : let e := d.sel (d.nb (show Plan W from q.plan).q.hd.branch)
    ∃ A f g l, A.n = ch.length - (ch.length - an) ∧ proveWith e.o e.P e.hs A f g l (fun j => (keyF (netL d) ks (0, j)).nk) q.plan [] q.fee = some w := by
  have h := (Option.ite_none_left_eq_some.1 h).2
  obtain ⟨_, h0, rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨A, a1, h2⟩ := Option.bind_eq_some_iff.1 h0; obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.1 h2
  refine ⟨A, _, _, _, ?_, h1⟩
  unfold Adv.anc at a1; split at a1; · cases a1
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 a1; rfl
theorem anc_of {o : Ops W} {P Hs A f g l nk p sg fee w} (h : proveWith o P Hs A f g l nk p sg fee = some w) : (w.1.head?.map (·.2.2)).getD .z = A.word o P := by
  rw [proveWith_eq] at h; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
theorem plan_free {n : Net} {ks ch} (g : Req n.c.Note W → (Nat → W) → Option (n.c.Plan × n.c.Part))
    (e : ∀ a q co, n.c.part (keyF n ks) a ch q co = (g q co).map fun x => (x.1, x.2, a)) (a a' q co) : mkPlan n a ks ch q co = mkPlan n a' ks ch q co := by
  simp only [mkPlan, e, Option.map_map, Option.bind_eq_bind, Option.bind_map, Function.comp_def]
theorem plan_light (a a' ks ch q co) : mkPlan (netL d) a ks ch q co = mkPlan (netL d) a' ks ch q co :=
  plan_free (fun q co => ((coreA d (archL d)).part (keyF (netL d) ks) () ch q co).map fun x => (x.1, x.2.1)) (fun a q co => by
    show Option.map _ ((coreA d (archL d)).part (keyF (netL d) ks) () ch q co) = _; cases (coreA d (archL d)).part (keyF (netL d) ks) () ch q co <;> rfl) ..
/-- for every plan file and any advice -/
theorem blind_light {T} : Blind (S := sysOf (netL d)) T (·.1) := by
  refine ⟨fun _ a b => ?_, fun _ a b e => ?_⟩
  · dsimp only at a b; rw [plan_light] at a; exact Option.some.inj (a.symm.trans b)
  · obtain ⟨_, _, _, _, n, a⟩ := light_inv a; obtain ⟨_, _, _, _, n', b⟩ := light_inv b
    exact prove_blind (n.trans n'.symm) ((anc_of a).symm.trans (e.trans (anc_of b))) a b
theorem ancs_n : ∀ ch, (archM d ch).ancs.length = (archM d ch).st.n + 1 ∧ ∀ (n : Nat) (A : Anc W), (archM d ch).ancs[n]? = some A → A.n = n
  | [] => ⟨rfl, fun | 0, _, h => by cases h; rfl | _ + 1, _, h => by cases h⟩
  | b :: ch => by
    have i := ancs_n ch; rw [archM, foldr_cons, ← archM]; unfold Arch.push; split; · exact i
    rename_i s e; have n : s.n = (archM d ch).st.n + 1 := by
      simp only [apply, bind_ok, pure, Except.pure, Except.ok.injEq] at e; obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := e; rfl
    refine ⟨by simp [i.1, n], fun j A h => ?_⟩
    rw [getElem?_append] at h; split at h; · exact i.2 j A h
    obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h; have := i.1; simp at l ⊢; omega
/-- a light form is the full host's form: equal plan, fee, length, anchor word -/
theorem light_full {a ks ch ch' q an co co' w sg x} (h : (sysOf (netL d)).prove a ks ch q an co = some w) (l : ch.length = ch'.length)
    (f : (netK d).c.prove (keyF (netL d) ks) () ch' q.plan sg [] q.fee (ch'.length - an) co' = some x) (e : (netK d).ancOf w.1 = (netK d).ancOf x.1) : w.1 = x.1 := by
  obtain ⟨_, _, _, _, n, a⟩ := light_inv h
  have g : (coreA0 (d.sel (d.nb (show Plan W from q.plan).q.hd.branch)) (archM d)).prove (keyF (netL d) ks) () ch' q.plan sg [] q.fee (ch'.length - an) co' = some x := by
    rw [← f]; show _ = cond (d.nb (show Plan W from q.plan).q.hd.branch) (coreA0 (d.sel true) (archM d)).prove (coreA0 (d.sel false) (archM d)).prove _ _ _ _ _ _ _ _ _
    cases d.nb (show Plan W from q.plan).q.hd.branch <;> rfl
  obtain ⟨y, g1, rfl⟩ := Option.map_eq_some_iff.1 g; obtain ⟨A, hA, b⟩ := Option.bind_eq_some_iff.1 g1
  exact prove_blind (n.trans (by rw [(ancs_n ch').2 _ _ hA, l]; rfl)) ((anc_of a).symm.trans (e.trans (anc_of b))) a b
theorem lives_raw {p : Plan W} {l} (h : (((netK d).cur p (l + 1) || !(netK d).hi (l + 1)) && (netK d).lives p (l + 1)) = true) :
    (((netK d).cur p l || !(netK d).hi l) && (netK d).lives p l) = true := by
  have m : d.hi l = true → d.hi (l + 1) = true := by unfold Dial.hi; cases d.up <;> simp; omega
  change (((d.hi _ == d.nb p.q.hd.branch) || !d.hi _) && (d.P.win == 0 || !replan d.hs _ p.dr.x1.toNat ([] : List W) [])) = true at h ⊢
  have := lives_anti (W := W) (Hs := d.hs) (x1 := p.dr.x1.toNat) (l := l); grind
theorem lives_full (q l) : (sysOf (netK d)).lives q (l + 1) = true → (sysOf (netK d)).lives q l = true := lives_raw
theorem lives_light (q l) : (sysOf (netL d)).lives q (l + 1) = true → (sysOf (netL d)).lives q l = true := lives_raw
theorem plan_inv {n : Net} {a ks ch r co x} (h : (mkPlan n a ks ch r co).2 = some x) :
    ∃ q y ord, n.c.part (keyF n ks) a ch q (fun i => prg co (2 * i)) = some y ∧ n.c.join (r.lane.elim id n.setLane y.1) [] ord = some x.2.1 := by
  simp only [mkPlan, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, ⟨y, a, b⟩, _, _, rfl⟩ := h; exact ⟨_, y, _, a, b⟩
theorem row_body (o j m) : (mintRow (mintBody o j m)).2 = m := by
  obtain ⟨a, b, c⟩ := m; simp [mintRow, mintBody]
/-- the light host's block is a function of the bodies and mint rows that light_sound and TransparentLane.light_rows bind; keptL_kept shows it is Kept -/
theorem keptL_eq {ys ys'} (a : ys.filter (·.n != 0) = ys'.filter (·.n != 0)) (b : (ys.filter (·.n == 0)).map mintRow = (ys'.filter (·.n == 0)).map mintRow) :
    keptL d ys = keptL d ys' := by
  have := congrArg (map fun m : Nat × Mint => mintBody d.o m.1 m.2) b; simp only [map_map, Function.comp_def] at this; rw [keptL, keptL, a, this]
theorem keptL_kept {ys b ms} (e : ys.filter (·.n != 0) = b.flatten.map (·.1)) (e' : (ys.filter (·.n == 0)).map (mintRow · |>.2) = ms) :
    Kept (keptL d ys) (b, ms.map (mintCm d.o)) ∧ ∀ y ∈ (keptL d ys).flatten, y.1.n = 0 → mintCm d.o (mintRow y.1).2 ∈ y.1.leaves := by
  have m : ∀ y ∈ ys.filter (·.n != 0) ++ (ys.filter (·.n == 0)).map (fun y => mintBody d.o (mintRow y).1 (mintRow y).2), y.n = 0 → y.leaves = [mintCm d.o (mintRow y).2] := by
    intro y u z; rcases mem_append.1 u with u | u
    · simp [z] at u
    · obtain ⟨t, _, rfl⟩ := mem_map.1 u; rw [row_body]; rfl
  have z : ∀ j m, (mintBody d.o j m).n = 0 := fun _ _ => rfl
  refine ⟨kept_light (row := (mintRow · |>.2)) m ?_ ?_, fun y u v => ?_⟩
  · rw [← e]; simp [filter_map, Function.comp_def, z]
  · rw [← e']; simp [filter_map, Function.comp_def, z, row_body]
  · simp only [keptL, flatten_cons, flatten_nil, append_nil] at u; obtain ⟨t, u', rfl⟩ := mem_map.1 u; simp [m t u' v]
/-- the full host's block: the node's own form -/
theorem addM_kept {b : Blk W} {ms lb} (nz : ∀ y ∈ b.flatten, y.1.n ≠ 0) : let B := addM d.o b ms lb
    mb d B = (b, ms.map (mintCm d.o)) ∧ Kept B (mb d B) ∧ ∀ y ∈ B.flatten, y.1.n = 0 → mintCm d.o (mintRow y.1).2 ∈ y.1.leaves := by
  intro B; cases ms with
  | nil =>
    have : unm b = (b, []) := by
      unfold unm; split; rotate_left; · rfl
      rename_i k h; exact ite_eq_right fun t => by obtain ⟨y, m, t⟩ := any_eq_true.1 t; exact nz y (mem_flatten.2 ⟨k, mem_of_getLast? h, m⟩) (beq_iff_eq.1 t)
    have e : mb d B = (b, []) := by show (Prod.fst (unm b), map _ (unm b).2) = _; rw [this]; rfl
    exact ⟨e, e ▸ (kept_full (k := []) nofun).2, fun y m z => absurd z (nz y m)⟩
  | cons m ms =>
    obtain ⟨l, hl, fs⟩ : ∃ l : List (Mint × Nat), B = b ++ [l.map fun x => (mintBody d.o x.2 x.1, 0, x.1.2.1)] ∧ l.map (·.1) = m :: ms :=
      ⟨_, rfl, map_fst_zip (by simp)⟩
    have e : mb d B = (b, (m :: ms).map (mintCm d.o)) := by
      have : unm B = (b, m :: ms) := by
        rw [hl, ← fs]; cases l with | nil => cases fs | cons x l => simp [unm, mintBody]
      rw [mb, this]
    refine ⟨e, ?_, fun y u z => ?_⟩
    · rw [e, hl, ← fs]; have := (kept_full (b := b) (k := l.map fun x => (mintBody d.o x.2 x.1, 0, x.1.2.1)) (fun y u => by obtain ⟨_, _, rfl⟩ := mem_map.1 u; rfl)).1
      rw [map_map] at this ⊢; exact this
    · rw [hl, flatten_append] at u; rcases mem_append.1 u with u | u
      · exact absurd z (nz y u)
      · simp only [flatten_cons, flatten_nil, append_nil] at u; obtain ⟨t, _, rfl⟩ := mem_map.1 u; rw [row_body]; exact mem_cons_self
theorem checkB_inv {e : Dial} {ck s x hd lb y} (h : (netK0 e).checkB ck none s x (some hd) lb = .ok y) :
    ∃ C r, checkBlock e.P e.o e.hs e.lim lane_ C (s, ()) hd x.toList = .ok r ∧ y = (r.1.1, addM e.o r.2.1 r.2.2 lb) := by
  have f {ε ε' α} {g : ε → ε'} {u : Except ε α} {v} (h : u.mapError g = .ok v) : u = .ok v := by cases u <;> cases h; rfl
  obtain ⟨r, a, b⟩ := bind_ok.1 (f h); have a := f a
  have b : y = (r.1.1, addM e.o r.2.1 r.2.2 lb) := by split at b <;> cases b; rfl
  dsimp only at a; split at a
  · exact ⟨_, r, ckTop a, b⟩
  · exact ⟨_, r, a, b⟩
/-- the full host's test (spv's checkB): two answers under one header give one state and block, or calls collide.
    ds: the mints' d values, read from lane bytes under one lane word -/
theorem checkB_sound (n : ChainCircuits.NumInj d.o) (ok : ∀ c, (d.sel c).P.Ok) {ck ck' s x x' hd lb lb' y y'} (ds : FixedLane.ds lb = FixedLane.ds lb')
    (a : (netK d).checkB ck none s x (some hd) lb = .ok y) (b : (netK d).checkB ck' none s x' (some hd) lb' = .ok y') :
    y = y' ∨ ∃ c, Clash d.o (HeaderBytes.calls (d.sel c).P d.o x.toList) (HeaderBytes.calls (d.sel c).P d.o x'.toList) := by
  have g {ck x lb y} (a : (netK d).checkB ck none s x (some hd) lb = .ok y) : (netK0 (d.sel (d.hi (ChainCircuits.St.n s)))).checkB ck none s x (some hd) lb = .ok y := by
    refine Eq.trans ?_ a; show _ = cond (d.hi (ChainCircuits.St.n s)) ((netK0 (d.sel true)).checkB ck none s x (some hd) lb) ((netK0 (d.sel false)).checkB ck none s x (some hd) lb)
    cases d.hi (ChainCircuits.St.n s) <;> rfl
  obtain ⟨_, r, a1, rfl⟩ := checkB_inv (g a); obtain ⟨_, r', b1, rfl⟩ := checkB_inv (g b)
  exact (full_sound n (ok _).on (ok _).C.1 a1 b1).imp (fun e => by rw [e.2, addM, addM, ds]) (⟨_, ·⟩)
/-- a light part is the full host's part -/
theorem part_same {ar ar' ks ch ch' q co x x'} (l : ch.length = ch'.length) (a : (coreA d ar).part ks () ch q co = some x)
    (b : (coreA d ar').part ks () ch' q co = some x') : x = x' := by
  have g {ar ch x} (h : (coreA d ar).part ks () ch q co = some x) : (coreA0 (d.sel (d.hi ch.length)) ar).part ks () ch q co = some x := by
    rw [← h]; show _ = cond (d.hi ch.length) (coreA0 (d.sel true) ar).part (coreA0 (d.sel false) ar).part _ _ _ _ _; cases d.hi ch.length <;> rfl
  have a := g a; have b := g b; erw [l] at a
  obtain ⟨y, a1, rfl⟩ := Option.map_eq_some_iff.1 a; obtain ⟨z, b1, rfl⟩ := Option.map_eq_some_iff.1 b
  cases part_blind l a1 b1; erw [l]; rfl
/-- the true chain bs as nodes keep it: accepted block by block, empty bodies are mints -/
structure Good (d : Dial) (bs : List (Blk W)) : Prop where
  ok : ∀ t, (d.P.re (schN d t).1).Ok
  run : ∃ s, ChainS d.o d.P d.hs (schN d) (bs.map (mb d)) s
include st in
/-- On the byte instance, full or light: at a true tip the notes held are among, and but for a collision are, those that the reader finds
    and the model's accept credits on the archive of the true chain -/
theorem held_net {S} {blk nt} {s : HostCore.St S} {T U L bs D} (I : IsK d.o d.P d.hs S s.k blk nt (pakV d.o k.1.au k.2) (rdN d X k)) (t : Truth T) (R : Reach T s U)
    (o : T s.v.tip = some L) (g : Good d bs) (h : KeptL (L.map (blk ·.2)) (bs.map (mb d)))
    (mt : ∀ z ∈ L, ∀ y ∈ (blk z.2).flatten, y.1.n = 0 → mintCm d.o (mintRow y.1).2 ∈ y.1.leaves) :
    let C := creditF d.o d.P d.hs (pakV d.o k.1.au k.2) (rdN d X k) (archM d bs) (L.map (blk ·.2))
    (∀ e ∈ s.v.held, (nt e.x).2 ∈ C) ∧ (Safe.NC d.o.H (zero d.o) D → Safe.NumInj d.o →
      (∀ z ∈ L, ∀ x ∈ S.scan s.k z.2, sealC d.o (pakV d.o k.1.au k.2 (nt x).1) (nt x).2 ⊆ D) → (s.v.held.map fun e => (nt e.x).2).Perm C) := by
  obtain ⟨_, c⟩ := g.run; have on : ∀ c, d.P.off c = false := (g.ok 0).on
  obtain ⟨a, b⟩ := held_credit I g.ok c L h fun z m y u x v => rdN_leaf on (mt z m y u) v
  rw [archM_eq, (cache t R o).1]; refine ⟨a, fun nc n sub => b fun z m z' m' x u x' u' e => ?_⟩
  have pk {z x} (u : x ∈ S.scan s.k z) := (mem_scanK.1 (I.scan z ▸ mem_map_of_mem (f := nt) u)).choose_spec.2.2.1
  exact same_of_nc nc n on (sub z m x u) (sub z' m' x' u') (pk u) (pk u') e
end WalletNet
#print axioms WalletNet.held_net
#print axioms WalletNet.blind_light
#print axioms WalletNet.light_full
#print axioms WalletNet.checkB_sound
#print axioms WalletNet.addM_kept
