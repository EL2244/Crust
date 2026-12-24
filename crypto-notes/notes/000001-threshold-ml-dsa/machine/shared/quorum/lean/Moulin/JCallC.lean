import Moulin.JCallB
/-! Steps of the model that follow steps of the specification: the judgement, and the rules for tests and messages. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {L : Lim} {Ω : Pt → Big} {E : Env} {U : Setup} {b b' : BK} {P Q : SP} {H : Hs} {s : RWorld K} {h : Nat} {e : Entry} {inp msg : Bytes}

/-- Moves, without the clauses on the store. -/
structure Mv (o : Ops) (U : Setup) (t : RWorld K) (h : Nat) (P : SP) (e : Entry) (inp msg : Bytes) (r : Res) (t' : RWorld K) (b' : BK) : Prop where
  procs : ∃ rp, t'.procs = t.procs.set h rp ∧ Box U b' rp r.2.1
  rest : t'.eks = t.eks ∧ t.appr ⊆ t'.appr ∧ Approved t' r.2.1
  disk : match r.2.2 with
    | none => t'.disk = t.disk
    | some x => ∃ d, t'.disk = E2E.upd t.disk P.p (d :: t.disk P.p) ∧ DiskBox U b' P.p d x
  log : ∀ v, (∀ p a, v ≠ .approved p a) → (v ∈ t'.log ↔ v ∈ logOf o P e inp msg r ∨ v ∈ t.log)
  counts : t'.rids.length ≤ t.rids.length + 1 ∧ t'.blocks ≤ t.blocks + 8 ∧
    t'.kgs.length ≤ t.kgs.length + if P.hd.kind = .keygen ∧ P.cs = none ∧ r.2.1.cs.isSome then 1 else 0
  rid : ∀ rid, P.rid = none → r.2.1.rid = some rid → RidAt U b' P rid inp
/-- s differs from t in approvals and in the list of idle clones only. -/
structure Near (t s : RWorld K) : Prop where
  same : s.procs = t.procs ∧ s.eks = t.eks ∧ s.disk = t.disk ∧ s.rids = t.rids ∧ s.blocks = t.blocks ∧ s.kgs = t.kgs
  appr : t.appr ⊆ s.appr
  log : ∀ v, (∀ p a, v ≠ .approved p a) → (v ∈ s.log ↔ v ∈ t.log)
theorem near_wake (t : RWorld K) (q : RCmd K) : Near t (t.wake q) := by
  cases q <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, List.Subset.refl _, fun _ _ => Iff.rfl⟩
theorem Near.trans {a c d : RWorld K} (x : Near a c) (y : Near c d) : Near a d :=
  have ⟨⟨a1, a2, a3, a4, a5, a6⟩, _, _⟩ := x
  have ⟨⟨c1, c2, c3, c4, c5, c6⟩, _, _⟩ := y
  ⟨⟨c1.trans a1, c2.trans a2, c3.trans a3, c4.trans a4, c5.trans a5, c6.trans a6⟩, x.appr.trans y.appr,
    fun v hv => (y.log v hv).trans (x.log v hv)⟩
theorem Approved.near {t : RWorld K} (_ : Approved t P) (_ : Near t s) : Approved s P := trivial
theorem Mv.moves {t t' : RWorld K} {r : Res} (n : Near t s) (m : Mv (opsOf Ω E) U s h P e inp msg r t' b') (g : Grows b b') (k : Good Ω b') :
    Moves U E Ω t b h P e inp msg r t' b' := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8⟩ := n
  refine ⟨⟨g.ext, g.keys, g.cnt⟩, k, a1 ▸ m.procs, ⟨m.rest.1.trans a2, a7.trans m.rest.2.1, m.rest.2.2⟩, ?_,
    fun v hv => (m.log v hv).trans (or_congr_right (a8 v hv)), by rw [← a4, ← a5, ← a6]; exact m.counts, m.rid⟩
  have := m.disk
  rw [a3] at this
  exact this

/-- T gives the answer of r, and a world and a store with Φ. -/
def Does (L : Lim) (Ω : Pt → Big) (T : RP K) (b : BK) (Φ : Res → RWorld K → BK → Prop) (r : Res) : Prop :=
  Yields L Ω T b fun x b' => x.1 = r.1 ∧ Φ r x.2 b'
variable {Φ : Res → RWorld K → BK → Prop}
theorem does_ite {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {T T' : RP K} {r r' : Res} (hc : c ↔ c') (h1 : c' → Does L Ω T b Φ r)
    (h2 : ¬ c' → Does L Ω T' b Φ r') : Does L Ω (if c then T else T') b Φ (if c' then r else r') := by
  by_cases x : c'
  · rw [if_pos (hc.2 x), if_pos x]; exact h1 x
  · rw [if_neg (x ∘ hc.1), if_neg x]; exact h2 x
theorem does_bind {α : Type} {T : BP K α} {f : α → RP K} {a : α} {r : Res} (h1 : Val L Ω T b a)
    (h2 : ∀ b', Grows b b' → Does L Ω (f a) b' Φ r) : Does L Ω (T.bind f) b Φ r := h1.bindv h2
theorem does_ret {a : RAns K} {t : RWorld K} {P' : SP} {x : Option File} (h1 : Φ (a, P', x) t b) : Does L Ω (.ret (a, t)) b Φ (a, P', x) :=
  .ret ⟨rfl, h1⟩

/-- A step that logs nothing and writes nothing. -/
theorem mv_put {r : Res} {rp : RProc K} (h1 : r.2.2 = none) (h2 : logOf (opsOf Ω E) P e inp msg r = []) (hB : Box U b rp r.2.1) (hA : Approved s r.2.1)
    (h3 : r.2.1.rid = P.rid) : Mv (opsOf Ω E) U s h P e inp msg r (s.put h rp) b :=
  ⟨⟨rp, rfl, hB⟩, ⟨rfl, List.Subset.refl _, hA⟩, by rw [h1]; rfl, fun v _ => by rw [h2]; simp [RWorld.put],
    ⟨Nat.le_succ _, Nat.le_add_right .., Nat.le_add_right ..⟩, fun rid a c => by rw [h3, a] at c; cases c⟩
theorem mv_same (hp : s.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) {a : RAns K}
    (hl : logOf (opsOf Ω E) P e inp msg (a, P, none) = []) : Mv (opsOf Ω E) U s h P e inp msg (a, P, none) s b := by
  have : s.put h (lift P H) = s := by
    obtain ⟨a, c⟩ := List.getElem?_eq_some_iff.1 hp
    unfold RWorld.put; rw [← c, List.set_getElem_self]
  have k := mv_put (Ω := Ω) (E := E) (P := P) (U := U) (s := s) (h := h) (e := e) (inp := inp) (msg := msg) (r := (a, P, none)) rfl hl hB trivial rfl
  rwa [this] at k
theorem mv_still (hp : s.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) (_ : Approved s P) :
    Mv (opsOf Ω E) U s h P e inp msg (Spec.still P) s b := mv_same hp hB rfl
theorem does_still (hp : s.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) (hA : Approved s P) :
    Does L Ω (RO.still s) b (Mv (opsOf Ω E) U s h P e inp msg) (Spec.still P) := does_ret (mv_still hp hB hA)
/-- A silent step to Q. -/
theorem does_quiet (hB : Box U b (lift Q H) Q) (hA : Approved s Q) (h3 : Q.rid = P.rid) :
    Does L Ω (RO.still (s.put h (lift Q H))) b (Mv (opsOf Ω E) U s h P e inp msg) (Spec.still Q) := does_ret (mv_put rfl rfl hB hA h3)
theorem does_refuse (hB : Box U b (lift P H) P) (hA : Approved s P) (j : Option Place) :
    Does L Ω (rrefuse s h (lift P H) j) b (Mv (opsOf Ω E) U s h P e inp msg) (refuse P j) := by
  refine does_ret (mv_put rfl ?_ (hB.alike (Q := { P with dead := true }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl) hA rfl)
  unfold logOf
  cases j with
  | none => rfl
  | some j => by_cases c : (lift P H).hd.kind = .batch <;> simp only [c, if_true, if_false]
theorem does_onOk (hB : Box U b (lift P H) P) (hA : Approved s P) (v : Verdict) {k : (Place → Vec) → RP K} {k' : (Place → Vec) → Res}
    (hk : ∀ x, v = .ok x → Does L Ω (k x) b (Mv (opsOf Ω E) U s h P e inp msg) (k' x)) :
    Does L Ω (ronOk s h (lift P H) v k) b (Mv (opsOf Ω E) U s h P e inp msg) (onOk P v k') := by
  cases v with
  | drop => exact does_refuse hB hA none
  | complain j => exact does_refuse hB hA (some j)
  | ok x => exact hk x rfl
theorem does_echoIn (hB : Box U b (lift P H) P) (hr : P.rid.isSome) (hA : Approved s P) (th : Y) (nm : Tn) (sent : Vec) (len : Nat × Nat)
    (x : RReply) {k : (Place → Vec) → RP K} {k' : (Place → Vec) → Res}
    (hk : ∀ y b', Grows b b' → Does L Ω (k y) b' (Mv (opsOf Ω E) U s h P e inp msg) (k' y)) :
    Does L Ω (RO.echoIn U s h (lift P H) th nm sent len x k) b (Mv (opsOf Ω E) U s h P e inp msg) (Spec.echoIn (opsOf Ω E) U P th nm sent len x k') :=
  does_bind (v_checks (E := E) (hB.keyed hr) th nm (G_sub U P) _ _) fun b1 g =>
    does_ite Iff.rfl (fun _ => does_refuse (hB.grow g.ext) hA none) fun _ => does_onOk (hB.grow g.ext) hA _ fun y _ => hk y b1 g
theorem does_spreadIn (hB : Box U b (lift P H) P) (hr : P.rid.isSome) (hA : Approved s P) (th : Y) (nm : Tn) (sent : Vec)
    (x : RReply) {k : (Place → Vec) → RP K} {k' : (Place → Vec) → Res}
    (hk : ∀ y b', Grows b b' → Does L Ω (k y) b' (Mv (opsOf Ω E) U s h P e inp msg) (k' y)) :
    Does L Ω (RO.spreadIn U s h (lift P H) th nm sent x k) b (Mv (opsOf Ω E) U s h P e inp msg) (Spec.spreadIn (opsOf Ω E) U P th nm sent x k') :=
  does_bind (v_checks (E := E) (hB.keyed hr) th nm (G_sub U P) _ _) fun b1 g =>
    does_ite Iff.rfl (fun _ => does_refuse (hB.grow g.ext) hA none) fun _ => does_onOk (hB.grow g.ext) hA _ fun y _ => hk y b1 g
theorem does_receive (hB : Box U b (lift P H) P) (h2 : 2 ≤ P.round) (hA : Approved s P) (x : RReply) (sum : Bytes) (rc : List Y)
    {k : Common → Y → RP K} {k' : Common → Y → Res}
    (hk : ∀ c th b', Grows b b' → Does L Ω (k c th) b' (Mv (opsOf Ω E) U s h P e inp msg) (k' c th)) :
    Does L Ω (RO.receive U s h (lift P H) x sum rc k) b (Mv (opsOf Ω E) U s h P e inp msg) (Spec.receive (opsOf Ω E) U P x sum rc k') := by
  refine does_bind (v_ro (E := E) _) fun b1 g1 => does_bind (a := decide (sum = if P.round = 2 then [] else P.sk)) ?_ fun b2 g2 => ?_
  · by_cases c : P.round = 2
    · rw [if_pos (show (lift P H).round = 2 from c), if_pos c]; exact .ret rfl
    · rw [if_neg (show ¬ (lift P H).round = 2 from c), if_neg c]
      exact v_sum ((hB.sk (by omega)).ext g1.ext) sum
  · exact does_ite (not_congr (and_congr_right fun _ => and_congr_right fun _ => decide_eq_true_iff))
      (fun _ => does_refuse (hB.grow (g1.trans g2).ext) hA none) fun _ =>
      does_bind (v_hashP (E := E) _) fun b3 g3 => hk _ _ b3 ((g1.trans g2).trans g3)
/-- Q, which P has become, sends a sealed message from the world s', which may hold a new stored share and new counts. -/
theorem does_emit {s' : RWorld K} {rid : Y} (hB : Box U b (lift Q H) Q) (hq : Q.p = P.p ∧ Q.hd = P.hd ∧ Q.i = P.i ∧ Q.rid = P.rid)
    (hr : P.rid = some rid) (he : e ≠ .close ∧ e ≠ .begin ∧ e ≠ .assist) (hA : Approved s Q) (m : Inner) {hs : List Nat} {keys : List Bytes}
    (h1 : ∀ x ∈ hs, x < b.1.vals.length) (h2 : hs.map b.1.val = keys) (file : Option File)
    (w1 : s'.procs = s.procs ∧ s'.eks = s.eks ∧ s'.appr = s.appr ∧ s'.rids = s.rids)
    (w2 : match file with
      | none => s'.disk = s.disk ∧ s'.log = s.log
      | some x => s'.log = .wrote P.hd P.p x.key :: s.log ∧ ∃ d, s'.disk = E2E.upd s.disk P.p (d :: s.disk P.p) ∧ DiskBox U b P.p d x)
    (w3 : s'.blocks ≤ s.blocks + 8 ∧ s'.kgs.length ≤ s.kgs.length + if P.hd.kind = .keygen ∧ P.cs = none ∧ Q.cs.isSome then 1 else 0) :
    Does L Ω (RO.emit U s' h (lift Q H) rid m hs) b (Mv (opsOf Ω E) U s h P e inp msg) (Spec.emit (opsOf Ω E) U Q m keys file) := by
  obtain ⟨q1, q2, q3, q4⟩ := hq
  refine (y_emit (E := E) (hB.keyed (by rw [q4, hr]; rfl)) s' h rid m h1 h2 file).mono ?_
  rintro ⟨a, t⟩ b1 g ⟨e1, sk, e2, e3⟩
  dsimp only at e3
  subst e3
  refine ⟨e1, ⟨_, by rw [← w1.1]; rfl, (hB.grow g.ext).keep (Q := (Spec.emit (opsOf Ω E) U Q m keys file).2.1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ sk (fun _ => e2)⟩,
    ⟨w1.2.1, by rw [← w1.2.2.1]; exact List.Subset.refl _, hA⟩, ?_, fun v _ => ?_,
    ⟨by rw [← w1.2.2.2]; exact Nat.le_succ _, w3.1, w3.2⟩, fun _ c => by rw [hr] at c; cases c⟩
  · cases file with
    | none => exact w2.1
    | some x => exact let ⟨d, d1, d2⟩ := w2.2; ⟨d, d1, d2.grow g.ext⟩
  · have l : logOf (opsOf Ω E) P e inp msg (Spec.emit (opsOf Ω E) U Q m keys file) =
        .tagged P.hd rid P.i (Q.round + 1) Q.th :: (file.map fun x => .wrote P.hd P.p x.key).toList := by
      unfold logOf; rw [hr]; exact (if_neg he.1).trans (if_neg fun c => c.elim he.2.1 he.2.2)
    rw [l, ← q2, ← q3]
    show v ∈ _ :: s'.log ↔ _
    cases file with
    | none => rw [w2.2]; simp
    | some x => rw [w2.1, ← q2]; simp [or_assoc]
/-- The same from the world s itself, without keys and stored share. -/
theorem does_emit₀ {rid : Y} (hB : Box U b (lift Q H) Q) (hq : Q.p = P.p ∧ Q.hd = P.hd ∧ Q.i = P.i ∧ Q.rid = P.rid)
    (hr : P.rid = some rid) (he : e ≠ .close ∧ e ≠ .begin ∧ e ≠ .assist) (hA : Approved s Q) (m : Inner) :
    Does L Ω (RO.emit U s h (lift Q H) rid m) b (Mv (opsOf Ω E) U s h P e inp msg) (Spec.emit (opsOf Ω E) U Q m) :=
  does_emit (hs := []) hB hq hr he hA m nofun rfl none ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨Nat.le_add_right .., Nat.le_add_right ..⟩

/-- One command, and two. -/
theorem play_one {t : RWorld K} {c : RCmd K} {r : Res} (hG : Good Ω b)
    (hd : Does L Ω (rstep U L.cap E L.n false (t.wake c) c) b (Mv (opsOf Ω E) U (t.wake c) h P e inp msg) r) :
    ∃ t' b', Gives Ω (playR codec L U E (give [c]) t b) ((r.1, t'), b') ∧ Moves U E Ω t b h P e inp msg r t' b' := by
  obtain ⟨⟨a, t'⟩, b', h1, h2, h3, h4, h5⟩ := Yields.run hd hG
  dsimp only at h4 h5
  subst h4
  refine ⟨t', b', ?_, h5.moves (near_wake t c) h2 h3⟩
  show Gives Ω (((rctrl U L.cap E L.n false t c).bind fun r => .ret (r.1, r.2)).via _ b) _
  rw [bind_ret]; exact h1
theorem play_none {t : RWorld K} (hG : Good Ω b) (hp : t.procs[h]? = some (lift P H)) (hB : Box U b (lift P H) P) (hA : Approved t P) :
    ∃ t' b', Gives Ω (playR codec L U E (give []) t b) ((RAns.quiet, t'), b') ∧ Moves U E Ω t b h P e inp msg (Spec.still P) t' b' :=
  ⟨t, b, rfl, (mv_still hp hB hA).moves ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, List.Subset.refl _, fun _ _ => Iff.rfl⟩ (.refl b) hG⟩
end Threshold.Moulin
