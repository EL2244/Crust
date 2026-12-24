import Model.AR.Twin
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {cur : Option (RProc K)} {s s' s'' : RWorld K} {x y y' : SB K} {σ σ' σ'' : Sh K} {z z' z'' : RW K}
  {P Q : RProc K} {m : Inner} {hs : List Nat} {ρ : Rec K}

structure Ground (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) : Prop extends Base c s x where
  rids : σ.w.rids = s.rids
  named : ∀ p, ∀ d ∈ s.disk p, (look σ.names d.name).isSome
  two : ∀ Q ∈ σ.two, ∃ P u ρ, Core c s x P u ρ ∧ P.round = 2 ∧ Q = { eraseP P with sk := Q.sk }
theorem DiskOk.named {p d} (h : DiskOk c s x σ z p d) : (look σ.names d.name).isSome := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, a, _⟩ := h
  cases e : look σ.names d.name with
  | none => rw [e] at a; cases a
  | some _ => rfl
theorem Inv0.named (I : Inv0 c cur s x σ z) {p d} (h : d ∈ s.disk p) : (look σ.names d.name).isSome :=
  (I.disk p d h).elim (·.2.1) DiskOk.named
theorem Inv0.ground (I : Inv0 c cur s x σ z) : Ground c s x σ := ⟨I.base, I.rids, fun p d h => I.named h, I.two⟩
theorem Ground.known (B : Ground c s x σ) (h : Static c s x P) : ∀ a, P.name = some a → (look σ.names a).isSome := fun a e => by
  by_cases k : P.hd.kind = .keygen
  · have := h.admit.2.2.2; rw [k] at this; rw [this.2.2.2.1] at e; cases e
  · obtain ⟨_, p, d, u, v⟩ := h.kh k
    rw [e] at v; cases v; exact B.named p d u
theorem Ground.two_lt (B : Ground c s x σ) (h : Q ∈ σ.two) : (∀ j ∈ others c.U Q, Q.pk j < x.1.names.length) ∧
    (∀ e ∈ Q.rk, e.2 < x.1.names.length) ∧ (∀ a ∈ Q.seeds, a < x.1.names.length) ∧ (∀ rid, Q.rid = some rid → rid ∈ s.rids) ∧
    ∀ a, Q.name = some a → (look σ.names a).isSome := by
  obtain ⟨P, u, ρ, co, _, e⟩ := B.two Q h
  have sy := B.toBase.says co
  obtain ⟨r1, r2, _, _, _, _, _, _, sd, _⟩ := sy.rid
  rw [e]
  refine ⟨fun j hj => (sy.pk j hj).1, fun a ha => (sy.rk.2 a ha).1, fun a ha => ?_, fun rid q => ?_, B.known (P := P) sy.static⟩
  · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 ha; exact (sd.2 n a hn).1
  · have : P.rid = some rid := q
    rw [r1] at this; cases this; exact r2

theorem mo_idx {α : Type} [_root_.BEq α] [LawfulBEq α] {l l' : List α} (h : l <+: l') {a : α} (ha : a ∈ l) : l'.idxOf a = l.idxOf a := by
  obtain ⟨t, rfl⟩ := h; rw [List.idxOf_append, if_pos ha]
theorem Ext.refl (s : RWorld K) : Ext s s :=
  ⟨fun _ _ h => h, fun _ _ h => h, List.prefix_rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
theorem Ext.trans (a : Ext s s') (b : Ext s' s'') : Ext s s'' :=
  ⟨fun p d h => b.disk p d (a.disk p d h), fun p d h => b.eks p d (a.eks p d h), a.rids.trans b.rids, fun p h => b.kgs p (a.kgs p h),
    fun p h => b.bats p (a.bats p h), fun p h => b.marks p (a.marks p h), fun p h => b.log p (a.log p h)⟩
theorem Mono.refl (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) : Mono s x σ z s x σ z :=
  ⟨.refl s, .refl x, List.prefix_rfl, fun _ _ h => h, fun _ _ h => h, fun _ h => h, List.prefix_rfl, fun _ _ h => h, fun _ _ h => h,
   fun _ _ h => h, fun _ _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
   fun _ h => h, fun _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ ω p t h => ⟨ω, p, t, h, fun _ h => h⟩, fun _ _ h => ⟨h, rfl⟩,
   fun _ h => h, ⟨fun _ h => h, fun _ h => h⟩, fun _ h => h, fun _ _ h => h, fun _ h => h⟩
theorem Mono.trans (a : Mono s x σ z s' y σ' z') (b : Mono s' y σ' z' s'' y' σ'' z'') : Mono s x σ z s'' y' σ'' z'' where
  ext := a.ext.trans b.ext
  grow := a.grow.trans b.grow
  rids := a.rids.trans b.rids
  names := fun _ _ h => b.names _ _ (a.names _ _ h)
  hs := fun _ _ h => b.hs _ _ (a.hs _ _ h)
  two := fun _ h => b.two _ (a.two _ h)
  alts := a.alts.trans b.alts
  blk := fun _ _ h => b.blk _ _ (a.blk _ _ h)
  recs := fun _ _ h => b.recs _ _ (a.recs _ _ h)
  msgs := fun _ _ h => b.msgs _ _ (a.msgs _ _ h)
  line := fun _ _ h => b.line _ _ (a.line _ _ h)
  fin := fun _ h => b.fin _ (a.fin _ h)
  marked := fun _ h => b.marked _ (a.marked _ h)
  burnt := fun _ h => b.burnt _ (a.burnt _ h)
  shown := fun _ h => b.shown _ (a.shown _ h)
  used := fun _ h => b.used _ (a.used _ h)
  known := fun _ h => b.known _ (a.known _ h)
  runs := fun _ _ h => b.runs _ _ (a.runs _ _ h)
  ptags := fun _ h => b.ptags _ (a.ptags _ h)
  etags := fun n R ω p t h => let ⟨ω', p', t', u, v⟩ := a.etags n R ω p t h; let ⟨ω'', p'', t'', u', v'⟩ := b.etags n R ω' p' t' u
    ⟨ω'', p'', t'', u', fun g hg => v' g (v g hg)⟩
  disk := fun p d h => let ⟨u, v⟩ := a.disk p d h; let ⟨u', v'⟩ := b.disk p d u; ⟨u', v'.trans v⟩
  mark := fun p h => b.mark p (a.mark p h)
  appr := ⟨fun e h => b.appr.1 e (a.appr.1 e h), fun e h => b.appr.2 e (a.appr.2 e h)⟩
  ilog := fun e h => b.ilog e (a.ilog e h)
  precs := fun _ _ h => b.precs _ _ (a.precs _ _ h)
  said := fun _ h => b.said _ (a.said _ h)
theorem Mono.quiet (e : Ext s s') (g : Grow x y) (w : RWorld K) (hw : σ.w.rids <+: w.rids) (l : List (GK K)) (h1 : z'.w.1 = z.w.1)
    (h2 : z'.w.2.1 = z.w.2.1) (h3 : z'.w.2.2.2 = z.w.2.2.2) (hu : ∀ k ∈ z.used, k ∈ z'.used) (hk : ∀ k ∈ z.known, k ∈ z'.known) :
    Mono s x σ z s' y { σ with w := w, shown := l ++ σ.shown } z' :=
  { Mono.refl s x σ z with
    ext := e, grow := g, rids := hw, shown := fun _ h => List.mem_append_right _ h, used := hu, known := hk
    runs := fun _ _ h => h1 ▸ h, ptags := fun _ h => h1 ▸ h, etags := fun _ _ ω p t h => ⟨ω, p, t, h3 ▸ h, fun _ h => h⟩
    disk := fun _ _ h => ⟨h1 ▸ h, by rw [h2]⟩, mark := fun _ h => h1 ▸ h, appr := ⟨fun _ h => h1 ▸ h, fun _ h => h1 ▸ h⟩
    ilog := fun _ h => h1 ▸ h }

theorem mo_peers {U : Setup} {j : Id} {r : Nat} (h : j ∈ peers U P.hd P.i r) : j ∈ others U P := peers_others h
theorem pG_mem {U : Setup} {j : Id} : j ∈ pG U P ↔ j ∈ (U.par P.hd).S ∧ j ≠ P.i := by unfold pG mates; simp
theorem pG_others {U : Setup} {j : Id} (h : j ∈ pG U P) : j ∈ others U P := S_others (pG_mem.1 h).1 (pG_mem.1 h).2
theorem bound_pG {U : Setup} {j : Id} {ms} (h : j ∈ bound U P.hd P.i ms) : j ∈ pG U P := (List.mem_filter.1 h).1
theorem PSent.core {κ th th'} (h : PSent c s x σ P κ th th' m) : ∃ u ρ, Core c s x P u ρ ∧ ρ.rid = κ.1 :=
  let ⟨_, _, ρ, _, a, _, b, _⟩ := h.rdy; let ⟨u, co, _⟩ := a.core; ⟨u, ρ, co, b⟩
theorem PSent.batch {κ th th'} (h : PSent c s x σ P κ th th' m) : P.hd.kind = .batch := let ⟨_, _, _, _, _, _, _, R, _⟩ := h.rdy; R.1
theorem toG_pG {U : Setup} (hb : P.hd.kind = .batch) (nm : Tn) : toG U P nm = (pG U P).map fun j => (nm, j) := by
  unfold toG pG mates RProc.at; simp only [hb, reduceCtorEq, if_false]

namespace Mono
variable (M : Mono s x σ z s' y σ' z')
include M
theorem twoM {rid} (h : Two σ Q rid) : Two σ' Q rid := ⟨M.two _ h.1, h.2⟩
theorem anc (h : Anc σ P) : Anc σ' P := let ⟨Q, a, b⟩ := h; ⟨Q, M.two _ a, b⟩
theorem isSome_names {a} (h : (look σ.names a).isSome) : (look σ'.names a).isSome := twSome (M.names a) h
theorem term {o : Option Y} (h : ∀ a, o = some a → (look σ.names a).isSome) : termOf σ'.names o = termOf σ.names o := by
  cases o with
  | none => rfl
  | some a => obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (h a rfl); simp only [termOf, e, M.names _ _ e]
theorem idx {o : Option Y} (h : ∀ a, o = some a → (look σ.names a).isSome) : idxOf σ'.names o = idxOf σ.names o := by
  cases o with
  | none => rfl
  | some a => obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (h a rfl); simp only [idxOf, e, M.names _ _ e]
theorem proc {rid i} (h : (look σ.hs (rid, i)).isSome) : σ'.proc rid i = σ.proc rid i := by
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 h; simp only [Sh.proc, e, M.hs _ _ e]
theorem logged {n nm i j cs v} (h : Logged z n nm i j cs v) : Logged z' n nm i j cs v := by
  unfold Logged at *; split
  · rename_i e; rw [if_pos e] at h
    obtain ⟨R, ω, p, t, a, b⟩ := h; obtain ⟨ω', p', t', a', b'⟩ := M.etags _ _ _ _ _ a; exact ⟨R, ω', p', t', a', b' _ b⟩
  · rename_i e; rw [if_neg e] at h; exact M.ptags _ h
theorem back {rid a} (h : Back σ rid a) : Back σ' rid a := let ⟨j, I, g, u, b, d⟩ := h; ⟨j, I, g, u, M.said _ b, d⟩
theorem had {hd cs rid a} (h : Had c σ hd cs rid a) : Had c σ' hd cs rid a := h.imp_right M.back
theorem pskOk (h : PskOk c x P) (lt : ∀ j ∈ pG c.U P, P.pk j < x.1.names.length) : PskOk c y P :=
  ⟨h.1, fun t φ e => (h.2 t φ e).grow (fun j hj => lt j (bound_pG hj)) M.grow⟩
variable (B : Ground c s x σ)
include B
theorem num {rid} (h : rid ∈ s.rids) : σ'.num rid = σ.num rid := mo_idx M.rids (B.rids ▸ h)
theorem ridI {hd name rid} (h : rid ∈ s.rids) (hn : ∀ a, name = some a → (look σ.names a).isSome) :
    σ'.rid c.cap hd name rid = σ.rid c.cap hd name rid := by
  simp only [Sh.rid, hdI, M.num B h, M.term hn, M.idx hn]
theorem partyI {rid} (h : rid ∈ s.rids) (hn : ∀ a, P.name = some a → (look σ.names a).isSome) :
    AR.partyI c σ' rid P = AR.partyI c σ rid P := by unfold AR.partyI; rw [M.ridI B h hn]
theorem runAt {rid hd name} (h : RunAt c s σ z rid hd name) : RunAt c s' σ' z' rid hd name :=
  ⟨M.ext.rids.subset h.1, by rw [M.num B h.1, M.ridI B h.1 h.2.2]; exact M.runs _ _ h.2.1, fun a e => M.isSome_names (h.2.2 a e)⟩
theorem alike {rid P'} (h : Alike c σ rid P P') (hr : rid ∈ s.rids) (hn : ∀ a, P.name = some a → (look σ.names a).isSome) :
    Alike c σ' rid P P' := by
  unfold Alike; rw [M.partyI B hr hn, M.ridI B hr hn, M.term hn, M.num B hr]; exact h
theorem pkName {u} (h : Core c s x P u ρ) {j : Id} (hj : j ∈ others c.U P) : y.1.name (P.pk j) = x.1.name (P.pk j) :=
  M.grow.name ((B.toBase.says h).pk j hj).1
theorem pkTwo (h : Q ∈ σ.two) {j : Id} (hj : j ∈ others c.U Q) : y.1.name (Q.pk j) = x.1.name (Q.pk j) :=
  M.grow.name ((B.two_lt h).1 j hj)
theorem sealed {u} (h : Core c s x P u ρ) (hs : Sealed c.U x P) : Sealed c.U y P :=
  SealedAt.grow hs (fun j hj => ((B.toBase.says h).pk j (mo_peers hj)).1) M.grow
theorem reg {n} (h : Reg c s x σ n P m hs ρ) : Reg c s' y σ' n P m hs ρ :=
  let ⟨_, a, _⟩ := h.sent.core
  ⟨h.sent.grow M.ext M.grow, M.sealed B a h.sealed, M.anc h.anc, (M.grow.name h.sealed.lt).trans h.name, M.recs _ _ h.entry⟩
theorem opn (h : Open c s x σ P m ρ) : Open c s' y σ' P m ρ := by
  obtain ⟨⟨hs, r⟩, b⟩ := h
  unfold Open; rw [M.grow.name r.sealed.lt]; exact ⟨⟨hs, M.reg B r⟩, M.msgs _ _ b⟩
theorem knownS {cur'} (cu : cur = none ∨ cur = cur') (h : Known c cur s x σ P m hs ρ) : Known c cur' s' y σ' P m hs ρ := by
  rcases h with h | ⟨h, a, b⟩
  · exact .inl (M.grow.name h.sealed.lt ▸ M.reg B h)
  · exact .inr ⟨cu.elim (fun q => by rw [q] at h; cases h) (· ▸ h), a.grow M.ext M.grow, M.anc b⟩
theorem ent {rid r j v} (h : Ent c s x σ rid r j v) : Ent c s' y σ' rid r j v := let ⟨Q, m, ρ, a, b⟩ := h; ⟨Q, m, ρ, M.opn B a, b⟩
theorem lists {rid hd r G f len e} (h : Lists c s x σ rid hd r G f len e) : Lists c s' y σ' rid hd r G f len e :=
  ⟨fun j hj => M.ent B (h.1 j hj), h.2⟩
theorem last {rid hd cm} (h : Last c s x σ rid hd cm) : Last c s' y σ' rid hd cm := by
  obtain ⟨a, b, d, e, f⟩ := h
  refine ⟨a, b, d, e, ?_⟩
  cases k : hd.kind <;> rw [k] at f <;> dsimp only at f ⊢
  · exact M.lists B f
  · exact M.lists B f
  · exact ⟨M.lists B f.1, M.lists B f.2⟩
theorem aud {rid i a} (h : Aud c s x σ rid i a) : Aud c s' y σ' rid i a := let ⟨Q, m, ρ, u, v⟩ := h; ⟨Q, m, ρ, M.opn B u, v⟩
omit B in
theorem chainB {rid hd cs th} (h : ChainB x c.U rid hd cs th) : ChainB y c.U rid hd cs th :=
  let ⟨a, b, d, e, f⟩ := h; ⟨a, b, d, e, f.grow M.grow⟩
theorem ready {P₀ rid} (h : Ready c s x σ P₀ P rid) (lt : P₀.sk < x.1.names.length) : Ready c s' y σ' P₀ P rid := by
  obtain ⟨a1, a2, a3, a4, cm, a5, a6, a7⟩ := h
  exact ⟨a1, a2, M.fin _ a3, by rw [M.grow.name lt]; exact twSome (M.msgs _) a4, cm, M.last B a5, M.chainB a6, a7⟩
theorem psent {κ th th'} (h : PSent c s x σ P κ th th' m) : PSent c s' y σ' P κ th th' m := by
  obtain ⟨m₀, hs, ρ, R, a1, a2, a3, a4, a5⟩ := h.rdy
  obtain ⟨_, co', _⟩ := a1.core
  refine ⟨⟨m₀, hs, ρ, R, a1.grow M.ext M.grow, M.sealed B co' a2, a3, M.ready B a4 a2.lt, a5⟩,
    ⟨h.ok.1, h.ok.2.1, fun a q => M.had (h.ok.2.2 a q)⟩, ⟨M.ext.log _ h.log.1, fun a q => M.ext.log _ (h.log.2 a q)⟩,
    h.sign.grow M.grow, h.view.grow M.grow, h.ent, h.tags.1, fun e he => ?_⟩
  obtain ⟨u, b1, b2⟩ := h.tags.2 e he
  have q : e.1.2 ∈ pG c.U P := by
    have := (List.of_mem_zip he).1; rw [toG_pG h.batch] at this
    obtain ⟨j, hj, q⟩ := List.mem_map.1 this; rw [← q]; exact hj
  exact ⟨u, by rw [M.pkName B co' (pG_others q)]; exact M.grow.val b1, b2⟩
theorem sends {κ i} (h : Sends c s x σ κ i) : Sends c s' y σ' κ i := let ⟨P, th, th', m, a, b⟩ := h; ⟨P, th, th', m, M.psent B a, b⟩
theorem bound {κ} (h : Bound c s x σ κ) : Bound c s' y σ' κ :=
  let ⟨P, th, th', m, L, a, b, d⟩ := h; ⟨P, th, th', m, L, M.psent B a, b, fun j u v => M.sends B (d j u v)⟩
theorem phReal {rid k cs φ} (h : PhReal c s x σ P rid k cs φ) : PhReal c s' y σ' P rid k cs φ :=
  ⟨M.sends B h.beg, h.len, h.sign.grow M.grow, h.mu.grow M.grow, fun q => (h.one q).grow M.grow,
    fun q => let ⟨⟨cm, a⟩, b, d⟩ := h.two q; ⟨⟨cm, a.grow M.grow⟩, b, M.said _ d⟩⟩
theorem preg {n} {r : PRec K} (h : PReg c s x σ n r m) : PReg c s' y σ' n r m := by
  obtain ⟨P, th, sk, a1, a2, a3, a4, a5, a6⟩ := h
  obtain ⟨_, _, co, _⟩ := a1.core
  exact ⟨P, th, sk, M.psent B a1, a2, a3.grow (fun j hj => ((B.toBase.says co).pk _ (pG_others (bound_pG hj))).1) M.grow,
    (M.grow.name a3.lt).trans a4, M.precs _ _ a5, a6⟩
theorem ptag {i th} (h : PTagged c s x σ i th) : PTagged c s' y σ' i th :=
  let ⟨P, κ, th', m, a, b⟩ := h; ⟨P, κ, th', m, M.psent B a, b.imp_right (M.bound B)⟩
theorem tied {κ th th' k j} (a : PSent c s x σ P κ th th' m) (b : j ∈ pG c.U P) (d : x.1.name (P.pk j) = k) : y.1.name (P.pk j) = k :=
  let ⟨_, _, co, _⟩ := a.core; (M.pkName B co (pG_others b)).trans d
theorem ptied {k i j th} (h : PTied c s x σ k i j th) : PTied c s' y σ' k i j th :=
  let ⟨P, κ, th', m, a, b⟩ := h; ⟨P, κ, th', m, M.psent B a, b.imp (fun q => ⟨q.1, q.2.1, M.tied B a q.2.1 q.2.2⟩) (M.bound B)⟩
theorem aside {k nm i j th v} (h : Aside c s x σ k nm i j th v) : Aside c s' y σ' k nm i j th v := by
  cases nm <;> first | exact h.elim | skip
  · exact let ⟨P, κ, t, m, a, b, d, e, f⟩ := h; ⟨P, κ, t, m, M.psent B a, b, d, e, M.tied B a e f⟩
  · exact let ⟨κ, cm, w, ⟨P, t, t', m, a, a1, a2, a3⟩, b, d, e⟩ := h
      ⟨κ, cm, w, ⟨P, t, t', m, M.psent B a, a1, a2, M.tied B a a2 a3⟩, b.grow M.grow, d, M.said _ e⟩
  · exact Noted.mono h M.ext.disk M.grow
theorem heard (h : Heard c s x σ z) (e : σ'.said = σ.said) (f : z'.w.1.said = z.w.1.said) : Heard c s' y σ' z' :=
  ⟨by rw [f, e, h.same]; exact List.map_congr_left fun a q => by rw [M.num B (h.rids a q)],
    fun a q => M.ext.rids.subset (h.rids a (e ▸ q)), fun r j I u v q => let ⟨κ, a, b⟩ := h.psi r j I u v (e ▸ q); ⟨κ, M.bound B a, b⟩⟩
omit M B in
theorem _root_.E2E.AR.Open.core (h : Open c s x σ P m ρ) : ∃ u, Core c s x P u ρ := let ⟨⟨_, r⟩, _⟩ := h; let ⟨u, a, _⟩ := r.sent.core; ⟨u, a⟩
theorem diskOk {p d} (h : DiskOk c s x σ z p d) : DiskOk c s' y σ' z' p d := by
  have nm := h.named
  obtain ⟨P, ρ, d', a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7⟩ := h
  have sy := B.toBase.says a1
  have e := M.partyI B (P := P) sy.rid.2.1 (B.known sy.static)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 nm
  refine ⟨P, ρ, d', a1.grow M.ext M.grow, a2, a3, M.anc a4, a5, a6, a7, a8, M.fin _ a9, b1, b2, ?_, ?_, ?_, b6, ?_⟩
  · rw [M.names _ _ hv, M.num B sy.rid.2.1, ← hv]; exact b3
  · rw [e]; exact (M.disk _ _ b4).1
  · rw [M.term fun a q => by cases q; exact nm]; exact b5
  · rw [e, (M.disk _ _ b4).2]; exact b7
omit B in
theorem diskWas {p d} (h : DiskWas c σ z p d) : DiskWas c σ' z' p d := by
  obtain ⟨nm, d', b4, b5, b6, b7⟩ := h
  have hn : ∀ a, some d.name = some a → (look σ.names a).isSome := fun a q => by cases q; exact nm
  have e : holderOf c.cap σ' p (some d.name) = holderOf c.cap σ p (some d.name) := by unfold holderOf; rw [M.idx hn]
  exact ⟨M.isSome_names nm, d', by rw [e]; exact (M.disk _ _ b4).1, by rw [M.term hn]; exact b5, b6, by rw [e, (M.disk _ _ b4).2]; exact b7⟩
theorem diskF {p d} (h : (Corrupted c.U p ∧ DiskWas c σ z p d) ∨ DiskOk c s x σ z p d) :
    (Corrupted c.U p ∧ DiskWas c σ' z' p d) ∨ DiskOk c s' y σ' z' p d := h.imp (·.imp_right M.diskWas) (M.diskOk B)
theorem ridok {rid} (h : ∃ hd name nl ω p t, Hs x (.rid hd name nl) rid ∧ RunAt c s σ z rid hd name ∧
    z.w.2.2.2[σ.num rid]? = some (some (c.U.par hd, ω, p, t))) : ∃ hd name nl ω p t, Hs y (.rid hd name nl) rid ∧ RunAt c s' σ' z' rid hd name ∧
    z'.w.2.2.2[σ'.num rid]? = some (some (c.U.par hd, ω, p, t)) :=
  let ⟨hd, name, nl, _, _, _, a, b, d⟩ := h; let ⟨ω, p, t, e, _⟩ := M.etags _ _ _ _ _ d
  ⟨hd, name, nl, ω, p, t, a.grow M.grow, M.runAt B b, M.num B b.1 ▸ e⟩
omit B in
theorem afterCorruption {P' : Proc} (h : ∃ n ns r, P'.run = some (n, ns) ∧ z.w.1.runs[n]? = some r ∧ ((wide c.U c.cap).par r.hd).C P'.i = true) :
    ∃ n ns r, P'.run = some (n, ns) ∧ z'.w.1.runs[n]? = some r ∧ ((wide c.U c.cap).par r.hd).C P'.i = true :=
  let ⟨n, ns, r, a, b, d⟩ := h; ⟨n, ns, r, a, M.runs _ _ b, d⟩
theorem nameAt {a t n} (h : NameAt c s x σ z a t n) : NameAt c s' y σ' z' a t n := by
  obtain ⟨rid, hd, name, nl, l, a1, a2, a3, a5, a6, a8, ⟨cs, cm, a9, b1⟩, r, b2, b3⟩ := h
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 b3
  exact ⟨rid, hd, name, nl, l, a1.grow M.grow, M.chainB a2, a3, M.runAt B a5, by rw [M.num B a5.1]; exact a6,
    by rw [M.ridI B a5.1 a5.2.2, M.term a5.2.2]; exact a8, ⟨cs, cm, a9, M.last B b1⟩, r, b2, List.mem_iff_getElem?.2 ⟨k, M.runs _ _ hk⟩⟩
theorem pinv (h : PInv c s x σ P) : PInv c s' y σ' P := by
  refine ⟨h.static.grow M.ext M.grow, h.idle, fun rid a b d => ?_, h.dead_t⟩
  obtain ⟨P₀, u, ρ, a1, a2, a3, a4, a5⟩ := h.live rid a b d
  refine ⟨P₀, u, ρ, a1.grow M.ext M.grow, a2, M.anc a3, a4.imp_right fun ⟨m, hs, b1, b2, b3⟩ =>
    ⟨m, hs, b1.grow M.ext M.grow, M.sealed B a1 b2, by rw [M.grow.name b2.lt]; exact twSome (M.recs _) b3⟩, a5.imp_right fun ⟨b1, b2, b3⟩ => ?_⟩
  have lt : P₀.sk < x.1.names.length := by
    rcases a4 with q | ⟨_, _, _, q, _⟩
    · have := b1.2.1; omega
    · exact q.lt
  refine ⟨M.ready B b1 lt, ⟨fun a q => M.had (b2.1 a q), M.pskOk b2.2 fun j hj => ?_⟩, fun k e φ hφ => M.phReal B (b3 k e φ hφ)⟩
  obtain ⟨kb, _, _, _, _, _, _, e⟩ := b1
  have q : j ∈ others c.U P₀ := pG_others (by rw [e] at hj; exact hj)
  have : P.pk = P₀.pk := by rw [e]
  rw [this]; exact ((B.toBase.says a1).pk j q).1
end Mono
theorem PS.keep (I : Inv0 c cur s x σ z) (M : Mono s x σ z s' y σ' z') (e : σ'.precs = σ.precs)
    (hv : ∀ th i ids l, .vk th i none ids l ∈ y.1.names → .vk th i none ids l ∈ x.1.names)
    (hp : ∀ d ∈ y.1.pend, isPh d.sk = true → d ∈ x.1.pend)
    (ht : ∀ k i j th v, look y.1.priv (k, .vtag i j th none) = some v → look x.1.priv (k, .vtag i j th none) = some v) : PS c s' y σ' :=
  ⟨fun n r h => (I.ps.recs n r (e ▸ h)).imp (fun ⟨m, a⟩ => ⟨m, M.preg I.ground a⟩) fun q => ⟨q.1.grow M.grow, q.2⟩,
    fun th i ids l h => e ▸ I.ps.vk th i ids l (hv _ _ _ _ h),
    fun d hd q => (I.ps.pend d (hp d hd q) q).imp_right (·.imp (fun ⟨r, b⟩ => ⟨r, M.preg I.ground b⟩) (·.grow M.grow)),
    fun k i j th v h => (I.ps.tag k i j th v (ht _ _ _ _ _ h)).imp (·.grow M.grow) (M.ptied I.ground)⟩
theorem PTied.tagged {k i j th} (h : PTied c s x σ k i j th) : PTagged c s x σ i th :=
  let ⟨P, κ, th', m, a, b⟩ := h; ⟨P, κ, th', m, a, b.imp_left (·.1)⟩

end E2E.AR
