import Model.TR.Twin
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K] {c : Cx} {cur : Option (RProc K)} {s s' s'' : RWorld K} {x y y' : SB K} {σ σ' σ'' : Sh K} {z z' z'' : RW K}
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
theorem Inv0.ground (I : Inv0 c cur s x σ z) : Ground c s x σ := ⟨I.base, I.rids, fun p d h => (I.disk p d h).named, I.two⟩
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
   fun _ _ h => h, fun _ _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, List.prefix_rfl, fun _ _ h => h,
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
  beg := fun _ h => b.beg _ (a.beg _ h)
  lau := a.lau.trans b.lau
  pm := fun _ _ h => b.pm _ _ (a.pm _ _ h)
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
  ret := fun _ h => b.ret _ (a.ret _ h)
theorem Mono.quiet (e : Ext s s') (g : Grow x y) (w : RWorld K) (hw : σ.w.rids <+: w.rids) (l : List (GK K)) (h1 : z'.w.1 = z.w.1)
    (h2 : z'.w.2.1 = z.w.2.1) (h3 : z'.w.2.2.2 = z.w.2.2.2) (hu : ∀ k ∈ z.used, k ∈ z'.used) (hk : ∀ k ∈ z.known, k ∈ z'.known) :
    Mono s x σ z s' y { σ with w := w, shown := l ++ σ.shown } z' :=
  { Mono.refl s x σ z with
    ext := e, grow := g, rids := hw, shown := fun _ h => List.mem_append_right _ h, used := hu, known := hk
    runs := fun _ _ h => h1 ▸ h, ptags := fun _ h => h1 ▸ h, etags := fun _ _ ω p t h => ⟨ω, p, t, h3 ▸ h, fun _ h => h⟩
    disk := fun _ _ h => ⟨h1 ▸ h, by rw [h2]⟩, mark := fun _ h => h1 ▸ h, appr := ⟨fun _ h => h1 ▸ h, fun _ h => h1 ▸ h⟩
    ilog := fun _ h => h1 ▸ h }

theorem mo_peers {U : Setup} {j : Id} {r : Nat} (h : j ∈ peers U P.hd P.i r) : j ∈ others U P := peers_others h
theorem pG_others {U : Setup} {j : Id} (h : j ∈ pG U P) : j ∈ others U P := by
  obtain ⟨a, b⟩ := List.mem_filter.1 h
  refine List.mem_filter.2 ⟨?_, b⟩
  unfold RProc.at at a; dsimp only at a; split at a
  · exact List.mem_append_right _ a
  · exact List.mem_append_left _ a
theorem toG_pG {U : Setup} {nm : Tn} {e : Tn × Id} (h : e ∈ toG U P nm) : e.1 = nm ∧ e.2 ∈ pG U P := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h; exact ⟨rfl, hj⟩
theorem PSent.core {κ k nm th th'} (h : PSent c s x σ P κ k nm th th' m) : ∃ u ρ, Core c s x P u ρ ∧ ρ.rid = κ.1 :=
  let ⟨_, _, ρ, _, a, _, b, _⟩ := h.rdy; let ⟨u, co, _⟩ := a.core; ⟨u, ρ, co, b⟩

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
theorem pent {κ j t v} (h : PEnt σ κ j t v) : PEnt σ' κ j t v := by
  unfold PEnt at *; split
  · rename_i e; rwa [if_pos e] at h
  · rename_i e; rw [if_neg e] at h; obtain ⟨u, a, b⟩ := h; exact ⟨u, M.pm _ _ a, b⟩
theorem acc {hd κ t cm} (h : Acc c σ hd κ t cm) : Acc c σ' hd κ t cm :=
  let ⟨a, b, d, e, f, g⟩ := h; ⟨a, b, d, e, fun j hj => M.pent (f j hj), g⟩
theorem phPub {hd k cs κ μ pcs pk} (h : PhPub c x σ hd k cs κ μ pcs pk) : PhPub c y σ' hd k cs κ μ pcs pk := by
  refine ⟨Again.grow h.mu M.grow, fun t cm e => M.acc (h.acc t cm e), ?_⟩
  have := h.hpick; split
  · rename_i e; rw [if_pos e] at this; exact Again.grow this M.grow
  · rename_i e; rwa [if_neg e] at this
theorem phReal {rid k cs φ} (h : PhReal c x σ P rid k cs φ) : PhReal c y σ' P rid k cs φ :=
  ⟨M.beg _ h.1, fun o => let ⟨pcs, a, b, d, e, f⟩ := h.2 o
    ⟨pcs, a, b, d.grow M.grow, M.phPub e, fun q => ⟨M.pent (f q).1, M.lau.subset (f q).2⟩⟩⟩
theorem had {hd cs rid i a} (h : Had c σ hd cs rid i a) : Had c σ' hd cs rid i a := h.imp_right (M.ret _)
theorem pskOk (h : PskOk c x P) (lt : ∀ j ∈ pG c.U P, P.pk j < x.1.names.length) : PskOk c y P :=
  ⟨h.1, fun t φ e => let ⟨th, a, b⟩ := h.2 t φ e; ⟨th, a.grow M.grow, b.grow lt M.grow⟩⟩
theorem admits {P' : Proc} {u : Bytes} (h : Admits z.w.1 P' u) : Admits z'.w.1 P' u :=
  h.imp (fun ⟨a, b, d⟩ => ⟨a, M.appr.1 _ b, d⟩) fun ⟨a0, d, b, a1, a2, a3⟩ =>
    ⟨M.mark _ a0, d, b, (M.disk _ _ a1).1, M.appr.2 _ a2, a3⟩
theorem phIdeal {P' k cs κ φ} (h : PhIdeal c x σ z P P' k cs κ φ) (hp : ∀ t, look σ'.pm (κ, P.i, t) = look σ.pm (κ, P.i, t)) :
    PhIdeal c y σ' z' P P' k cs κ φ := by
  refine ⟨⟨h.head.1, h.head.2.1, M.beg _ h.head.2.2.1, M.admits h.head.2.2.2⟩, h.len, M.phPub h.pub, M.pent h.sent,
    fun t => by rw [hp]; exact h.kept t, fun t u e => ?_⟩
  obtain ⟨a, b, d⟩ := h.vals t u (hp t ▸ e)
  exact ⟨a, b, fun q => ⟨(d q).1, (d q).2.1, Again.grow (d q).2.2 M.grow⟩⟩
theorem fits {p nm u} (h : Fits s p nm u) : Fits s' p nm u := h.imp_right (M.ext.marks _)
variable (B : Ground c s x σ)
include B
theorem num {rid} (h : rid ∈ s.rids) : σ'.num rid = σ.num rid := mo_idx M.rids (B.rids ▸ h)
theorem ridI {hd name rid} (h : rid ∈ s.rids) (hn : ∀ a, name = some a → (look σ.names a).isSome) :
    σ'.rid c.cap hd name rid = σ.rid c.cap hd name rid := by
  simp only [Sh.rid, hdI, M.num B h, M.term hn, M.idx hn]
theorem partyI {rid} (h : rid ∈ s.rids) (hn : ∀ a, P.name = some a → (look σ.names a).isSome) :
    TR.partyI c σ' rid P = TR.partyI c σ rid P := by unfold TR.partyI; rw [M.ridI B h hn]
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
theorem began {κ i} (h : Began c s x σ κ i) : Began c s' y σ' κ i := by
  obtain ⟨P₀, P, m₀, hs, ρ, nm, th, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b4, b5, b6⟩ := h
  obtain ⟨_, co, _⟩ := a1.core
  exact ⟨P₀, P, m₀, hs, ρ, nm, th, a1.grow M.ext M.grow, M.sealed B co a2, a3, M.ready B a4 a2.lt, a5, a6, a7, M.fits a8,
    a9.grow M.grow, b1, fun a ha => M.had (b4 a ha), M.ext.log _ b5, fun a ha => M.ext.log _ (b6 a ha)⟩
theorem psent {κ k nm th th'} (h : PSent c s x σ P κ k nm th th' m) : PSent c s' y σ' P κ k nm th th' m := by
  obtain ⟨_, _, co, _⟩ := h.core
  obtain ⟨m₀, hs, ρ, R, a1, a2, a3, a4, a5⟩ := h.rdy
  obtain ⟨_, co', _⟩ := a1.core
  exact ⟨⟨m₀, hs, ρ, R, a1.grow M.ext M.grow, M.sealed B co' a2, a3, M.ready B a4 a2.lt, a5⟩, h.key, M.beg _ h.beg,
    let ⟨μ, q⟩ := h.mu; ⟨μ, Again.grow q M.grow⟩, h.sign.grow M.grow, h.view.grow M.grow, h.ent,
    h.tags.grow (fun e he => ((B.toBase.says co).pk _ (pG_others (toG_pG he).2)).1) M.grow⟩
theorem preg {n} {r : PRec K} (h : PReg c s x σ n r m) : PReg c s' y σ' n r m := by
  obtain ⟨P, th, sk, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨_, _, co, _⟩ := a1.core
  exact ⟨P, th, sk, M.psent B a1, a2, a3.grow (fun j hj => ((B.toBase.says co).pk _ (pG_others hj)).1) M.grow,
    (M.grow.name a3.lt).trans a4, M.precs _ _ a5⟩
theorem pecho {k nm i j th v} (h : PEcho c s x σ k nm i j th v) : PEcho c s' y σ' k nm i j th v := by
  obtain ⟨e, P, κ, k', nm', th₁, m, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨_, _, co, _⟩ := a1.core
  exact ⟨e, P, κ, k', nm', th₁, m, M.psent B a1, a2, a3, (M.pkName B co (pG_others a3)).trans a4, a5⟩
theorem ptag {k : KN K} {i j th} (h : ∃ P κ k' nm th' m, PSent c s x σ P κ k' nm th th' m ∧ P.i = i ∧ j ∈ pG c.U P ∧ x.1.name (P.pk j) = k) :
    ∃ P κ k' nm th' m, PSent c s' y σ' P κ k' nm th th' m ∧ P.i = i ∧ j ∈ pG c.U P ∧ y.1.name (P.pk j) = k := by
  obtain ⟨P, κ, k', nm, th', m, a1, a2, a3, a4⟩ := h
  obtain ⟨_, _, co, _⟩ := a1.core
  exact ⟨P, κ, k', nm, th', m, M.psent B a1, a2, a3, (M.pkName B co (pG_others a3)).trans a4⟩
omit M B in
theorem _root_.E2E.TR.Open.core (h : Open c s x σ P m ρ) : ∃ u, Core c s x P u ρ := let ⟨⟨_, r⟩, _⟩ := h; let ⟨u, a, _⟩ := r.sent.core; ⟨u, a⟩
theorem phTag {k nm i j th v} (h : PhTag c s x σ z k nm i j th v) (hl : ∀ κ ∈ σ'.lau, κ ∈ σ.lau) : PhTag c s' y σ' z' k nm i j th v := by
  obtain ⟨P, m₀, ρ, cm, κ, pcs, u, a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7⟩ := h
  obtain ⟨_, co⟩ := a1.core
  have hr : κ.1 ∈ s.rids := a2 ▸ (B.toBase.says co).rid.2.1
  exact ⟨P, m₀, ρ, cm, κ, pcs, u, M.opn B a1, a2, a3, a4, a5, M.last B a6, a7, a8, (M.pkName B co (S_others a7 (a3 ▸ a8))).trans a9,
    b1.grow M.grow, M.beg _ b2, M.pent b3, b4, b5, fun q => M.lau.subset (b6 q),
    fun q => by rw [M.num B hr]; exact M.ptags _ (b7 (hl _ q))⟩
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
theorem nameAt {a t n} (h : NameAt c s x σ z a t n) : NameAt c s' y σ' z' a t n := by
  obtain ⟨P, ρ, a1, a2, a3, a4, a5, a6, a7, a8, ⟨cs, cm, a9, b1⟩, r, b2, b3⟩ := h
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 b3
  exact ⟨P, ρ, a1.grow M.ext M.grow, a2, a3, a4, M.runAt B a5, by rw [M.num B a5.1]; exact a6, M.fin _ a7,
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
  refine ⟨M.ready B b1 lt, ⟨fun a q => M.had (b2.1 a q), M.pskOk b2.2 fun j hj => ?_⟩, fun k e φ hφ => M.phReal (b3 k e φ hφ)⟩
  obtain ⟨_, _, _, _, _, _, _, e⟩ := b1
  have q : j ∈ others c.U P₀ := by have := pG_others hj; rw [e] at this; exact this
  have : P.pk = P₀.pk := by rw [e]
  rw [this]; exact ((B.toBase.says a1).pk j q).1
end Mono
theorem PS.keep (I : Inv0 c cur s x σ z) (M : Mono s x σ z s' y σ' z') (e : σ'.precs = σ.precs)
    (hv : ∀ th i ids l, .vk th i none ids l ∈ y.1.names → .vk th i none ids l ∈ x.1.names)
    (hp : ∀ d ∈ y.1.pend, isPh d.sk = true → d ∈ x.1.pend)
    (ht : ∀ k i j th v, look y.1.priv (k, .vtag i j th none) = some v → look x.1.priv (k, .vtag i j th none) = some v) : PS c s' y σ' :=
  ⟨fun n r h => let ⟨m, a⟩ := I.ps.recs n r (e ▸ h); ⟨m, M.preg I.ground a⟩, fun th i ids l h => e ▸ I.ps.vk th i ids l (hv _ _ _ _ h),
    fun d hd q => let ⟨a, r, b⟩ := I.ps.pend d (hp d hd q) q; ⟨a, r, M.preg I.ground b⟩,
    fun k i j th v h => M.ptag I.ground (I.ps.tag k i j th v (ht _ _ _ _ _ h))⟩

end E2E.TR
