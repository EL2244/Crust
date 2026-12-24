import Model.TR.FmB
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} [Tb K] {c : Cx} {cur cur' : Option (RProc K)} {s s' : RWorld K} {x y : SB K} {σ σ' : Sh K} {z z' : RW K}
  {P Q : RProc K} {m : Inner} {hs : List Nat} {ρ : Rec K}

structure Stay (i : Id) (ω : Om) (p : Pin) (t : RunSt) (ω' : Om) (p' : Pin) (t' : RunSt) : Prop where
  keep : ∀ u, p.s u = true → p'.s u = true ∧ ∀ n, ω'.1 (u.1, u.2.1, u.2.2.1, u.2.2.2, n) = ω.1 (u.1, u.2.1, u.2.2.1, u.2.2.2, n) ∧
    ω'.2.1 (u.1, u.2.1, u.2.2.1, u.2.2.2, n) = ω.2.1 (u.1, u.2.1, u.2.2.1, u.2.2.2, n)
  b : p'.b i = p.b i ∧ (p.b i = true → ∀ a n, ω'.2.2 (i, a, n) = ω.2.2 (i, a, n))
  run : t'.join i = t.join i ∧ t'.tr i = t.tr i ∧ t'.dead i = t.dead i
theorem Stay.refl (i ω p t) : Stay i ω p t ω p t := ⟨fun _ h => ⟨h, fun _ => ⟨rfl, rfl⟩⟩, ⟨rfl, fun _ _ _ => rfl⟩, rfl, rfl, rfl⟩
theorem fm_mix {F : Type} [Field F] (C : Id → Bool) (alt : Id → Alt) (i : Id) (t t' : Ix → F) (kn)
    (h : ∀ u : Kx × Lab × Id × Id, Reads i (fun _ => .inl ()) u → ∀ n, t' (u.1, u.2.1, u.2.2.1, u.2.2.2, n) = t (u.1, u.2.1, u.2.2.1, u.2.2.2, n)) :
    mix C (fun _ => true) alt i t' kn = mix C (fun _ => true) alt i t kn := by
  funext l a b n
  unfold mix; dsimp only
  generalize (if a = i then b else a) = j
  by_cases q : a ≠ i ∧ b ≠ i
  · rw [if_pos q, if_pos q]
  · rw [if_neg q, if_neg q, if_pos rfl]; split
    · rfl
    · unfold rdS; split
      · exact h (.inl (), l, a, b) ⟨by grind, rfl⟩ _
      · rfl
theorem Stay.view {i ω p t ω' p' t'} (h : Stay i ω p t ω' p' t') (C : Id → Bool) {J : Join} (hl : J.link = fun _ => true)
    (hp : ∀ u, Reads i (fun _ => .inl ()) u → p.s u = true) :
    (view C ω' i J).s = (view C ω i J).s ∧ (p.b i = true → (view C ω' i J).blk = (view C ω i J).blk) := by
  refine ⟨?_, fun q => ?_⟩
  · unfold E2E.view; dsimp only; rw [hl]
    rw [fm_mix C _ i ω.1 ω'.1 _ fun u r n => ((h.keep u (hp u r)).2 n).1, fm_mix C _ i ω.2.1 ω'.2.1 _ fun u r n => ((h.keep u (hp u r)).2 n).2]
  · unfold E2E.view; dsimp only; funext a n k; split
    · rw [h.b.2 q]
    · rfl
theorem Mono.curr (M : Mono s x σ z s' y σ' z') (B : Ground c s x σ) {rid P'} (h : Cur c s x σ z P rid P') (hr : rid ∈ s.rids)
    (st : Static c s x P) (hk : z'.w.2.1.key (σ.num rid) P.i = z.w.2.1.key (σ.num rid) P.i)
    (ho : P.cs ≠ none → z'.w.2.1.out (σ.num rid) P.i = z.w.2.1.out (σ.num rid) P.i)
    (he : ∀ R ω p t, z.w.2.2.2[σ.num rid]? = some (some (R, ω, p, t)) → ∃ ω' p' t', z'.w.2.2.2[σ.num rid]? = some (some (R, ω', p', t')) ∧
      Stay P.i ω p t ω' p' t')
    (hf : (rid, P.i) ∈ σ'.fin → (rid, P.i) ∈ σ.fin) (hl : σ'.lau.filter (·.1 = rid) = σ.lau.filter (·.1 = rid))
    (hp : ∀ κ t, κ.1 = rid → look σ'.pm (κ, P.i, t) = look σ.pm (κ, P.i, t))
    (hrt : ∀ a, (rid, P.i, a) ∈ σ'.ret → (rid, P.i, a) ∈ σ.ret) : Cur c s' y σ' z' P rid P' := by
  have en := M.num B hr
  refine ⟨M.alike B h.alike hr (B.known st), by rw [en, hk]; exact h.key, ?_, fun q => by rw [en, ho q]; exact h.out q,
    fun q => h.live fun u => q (M.fin _ u), fun q => ?_⟩
  · obtain ⟨ω, p, t, J, J', a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.eng
    obtain ⟨ω', p', t', b, v⟩ := he _ _ _ _ a1
    have vw := v.view (c.U.par P.hd).C a4 a6
    refine ⟨ω', p', t', J, J', en ▸ b, a2, v.run.1.trans a3, a4, a5, fun u r => (v.keep u (a6 u r)).1, vw.1 ▸ a7, fun q q' => ?_⟩
    obtain ⟨d1, d2, d3⟩ := a8 q fun u => q' (M.fin _ u)
    refine ⟨v.run.2.2.trans d1, v.run.2.1.trans d2, ?_⟩
    split
    · rename_i k; rw [if_pos k] at d3
      refine ⟨v.b.1.trans d3.1, ?_⟩
      unfold BEq; rw [vw.2 d3.1]; exact d3.2
    · rename_i k; rw [if_neg k] at d3; exact v.b.1.trans d3
  · obtain ⟨cm, a1, a2, a3, a4⟩ := h.last (hf q)
    refine ⟨cm, M.last B a1, a2, fun u => a3 (u.imp_left fun u v => u (M.marked _ v)), ?_⟩
    split
    · rename_i k; rw [if_pos k] at a4
      obtain ⟨ky, b1, b2, b3, b4, b5⟩ := a4
      have ml : ∀ κ, κ.1 = rid → (κ ∈ σ'.lau ↔ κ ∈ σ.lau) := fun κ e => by
        have : κ ∈ σ'.lau.filter (·.1 = rid) ↔ κ ∈ σ.lau.filter (·.1 = rid) := by rw [hl]
        simpa [List.mem_filter, e] using this
      refine ⟨ky, b1, b2, fun a => (b3 a).trans (and_congr ⟨M.had, fun u => u.imp_right (hrt a)⟩
        ⟨fun u κ v e => u κ ((ml κ e).1 v) e, fun u κ v e => u κ ((ml κ e).2 v) e⟩), hl ▸ b4, fun t κ φ u v => ?_⟩
      rw [hl] at u
      exact M.phIdeal (b5 t κ φ u v) fun t => hp κ t (by simpa using (List.mem_filter.1 (List.mem_of_getElem? u)).2)
    · rename_i k; rw [if_neg k] at a4
      obtain ⟨b1, ⟨d', b2, b3, b4, b5, b7⟩, b6⟩ := a4
      rw [en]
      exact ⟨b1, ⟨d', (M.disk _ _ b2).1, b3, b4, (M.disk _ _ b2).2.trans b5, M.ilog _ b7⟩, fun j u v => M.ptags _ (b6 j u v)⟩

theorem num_inj (B : Ground c s x σ) {a b : Y} (ha : a ∈ s.rids) (hb : b ∈ s.rids) (e : σ.num a = σ.num b) : a = b := by
  unfold Sh.num at e; rw [B.rids] at e
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha); have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  rw [← h1, ← h2]; simp only [e]
structure Moves (c : Cx) (σ : Sh K) (s s' : RWorld K) (y : SB K) : Prop where
  ext : Ext s s'
  disk : s'.disk = s.disk
  rids : s'.rids = s.rids
  marks : s'.marks = s.marks
  appr : ∀ a ∈ s'.appr, a ∈ s.appr ∨ a.2.M.head? ≠ some 255
  kgs : s'.kgs = s.kgs ∨ (s'.kgs.Nodup ∧ s'.kgs.length ≤ c.cap.kg)
  bats : (s'.bats = s.bats ∧ s'.blocks = s.blocks) ∨ ∃ rid Q, Two σ Q rid ∧ s'.bats = rid :: s.bats ∧ rid ∉ s.bats ∧
    s'.blocks = s.blocks + Q.hd.K / 4 ∧ s'.blocks ≤ c.cap.blk
  stat : ∀ Q ∈ s'.procs, Static c s' y Q
  keep : ∀ Q ∈ s.procs, ∃ Q' ∈ s'.procs, Q'.nonce = Q.nonce ∧ Q'.sv = Q.sv
  cnt : s.procs.countP (·.rid.isSome) ≤ s'.procs.countP (·.rid.isSome)
  wrote : ∀ hd p k, .wrote hd p k ∈ s'.log → .wrote hd p k ∈ s.log
theorem caps_keep (I : Inv0 c cur s x σ z) (M : Mono s x σ z s' y σ' z') (ht : σ'.two = σ.two) (hr : s'.rids = s.rids)
    (hk : s'.kgs = s.kgs ∨ (s'.kgs.Nodup ∧ s'.kgs.length ≤ c.cap.kg))
    (hb : (s'.bats = s.bats ∧ s'.blocks = s.blocks) ∨ ∃ rid Q, Two σ Q rid ∧ s'.bats = rid :: s.bats ∧ rid ∉ s.bats ∧
      s'.blocks = s.blocks + Q.hd.K / 4 ∧ s'.blocks ≤ c.cap.blk)
    (h1 : z'.w.1.kgs = z.w.1.kgs) (h2 : z'.w.1.bats = z.w.1.bats) (h3 : z'.w.1.blocks = z.w.1.blocks) :
    (z'.w.1.kgs.Nodup ∧ s'.kgs.Nodup ∧ s'.kgs.length ≤ c.cap.kg ∧ ∀ n ∈ z'.w.1.kgs, ∃ rid ∈ s'.kgs, rid ∈ s'.rids ∧ n = σ'.num rid) ∧
    (z'.w.1.bats.Nodup ∧ s'.bats.Nodup ∧ s'.blocks ≤ c.cap.blk ∧ (∀ rid ∈ s'.bats, rid ∈ s'.rids) ∧ ∃ kOf : Nat → Nat,
      s'.blocks = (s'.bats.map fun rid => kOf (σ'.num rid)).sum ∧ z'.w.1.blocks = (z'.w.1.bats.map kOf).sum ∧
      (∀ Q rid, Two σ' Q rid → rid ∈ s'.bats → kOf (σ'.num rid) = Q.hd.K / 4) ∧ ∀ n ∈ z'.w.1.bats, ∃ rid ∈ s'.bats, n = σ'.num rid) := by
  have B := I.ground
  have tw : ∀ {Q rid}, Two σ' Q rid → Two σ Q rid := fun h => ⟨ht ▸ h.1, h.2⟩
  refine ⟨⟨h1 ▸ I.kgs.1, hk.elim (· ▸ I.kgs.2.1) (·.1), hk.elim (· ▸ I.kgs.2.2.1) (·.2), fun n hn =>
    let ⟨rid, a, b, d⟩ := I.kgs.2.2.2 n (h1 ▸ hn); ⟨rid, M.ext.kgs _ a, hr ▸ b, by rw [M.num B b]; exact d⟩⟩, ?_⟩
  obtain ⟨b1, b2, b3, b4, kOf, b5, b6, b7, b8⟩ := I.bats
  have nm : ∀ r ∈ s.bats, σ'.num r = σ.num r := fun r h => M.num B (b4 r h)
  rw [h2, h3, hr]
  rcases hb with ⟨e1, e2⟩ | ⟨r, Q, q, e1, e2, e4, e5⟩
  · rw [e1, e2]
    exact ⟨b1, b2, b3, b4, kOf, b5.trans (congrArg _ (List.map_congr_left fun a h => by rw [nm a h])), b6,
      fun Q rid a h => by rw [nm rid h]; exact b7 Q rid (tw a) h, fun n hn => let ⟨rid, u, v⟩ := b8 n hn; ⟨rid, u, by rw [nm rid u]; exact v⟩⟩
  · have rr : r ∈ s.rids := (B.two_lt q.1).2.2.2.1 r q.2
    have same : ∀ a ∈ s.bats, (if σ.num a = σ.num r then Q.hd.K / 4 else kOf (σ.num a)) = kOf (σ.num a) := fun a ha =>
      if_neg fun u => e2 (num_inj B (b4 a ha) rr u ▸ ha)
    refine ⟨b1, e1 ▸ List.nodup_cons.2 ⟨e2, b2⟩, e5, fun a h => ?_, fun n => if n = σ.num r then Q.hd.K / 4 else kOf n, ?_, ?_,
      fun Q' rid a h => ?_, fun n hn => let ⟨rid, u, v⟩ := b8 n hn; ⟨rid, e1 ▸ List.mem_cons_of_mem _ u, by rw [nm rid u]; exact v⟩⟩
    · rw [e1] at h; exact (List.mem_cons.1 h).elim (· ▸ rr) (b4 a)
    · rw [e4, e1, List.map_cons, List.sum_cons, M.num B rr]; dsimp only; rw [if_pos rfl, b5, Nat.add_comm]
      exact congrArg _ (congrArg _ (List.map_congr_left fun a h => by rw [nm a h, same a h]))
    · rw [b6]; exact congrArg _ (List.map_congr_left fun n hn => by obtain ⟨a, u, rfl⟩ := b8 n hn; exact (same a u).symm)
    · rw [e1] at h
      rcases List.mem_cons.1 h with rfl | h
      · rw [M.num B rr]; dsimp only; rw [if_pos rfl, (B.two_task (tw a) q).1]
      · rw [nm rid h]; exact (same rid h).trans (b7 Q' rid (tw a) h)

structure SameI (σ σ' : Sh K) : Prop extends SameG σ σ' where
  names : σ'.names = σ.names
  fin : σ'.fin = σ.fin
  marked : σ'.marked = σ.marked
  beg : σ'.beg = σ.beg
  lau : σ'.lau = σ.lau
  pm : σ'.pm = σ.pm
  ret : σ'.ret = σ.ret
theorem Hold.invI (F : Hold c cur s x σ z s' y σ' z') (E : SameI σ σ') (mv : Moves c σ s s' y) (hw : σ'.w.rids = σ.w.rids)
    (h1 : z'.w.1 = z.w.1) (h2 : z'.w.2.1 = z.w.2.1) (h3 : z'.w.2.2.2 = z.w.2.2.2) : InvI c s' y σ' z' := by
  have I := F.inv; have M := F.mono; have B := I.ground
  have tw : ∀ {Q rid}, Two σ' Q rid → Two σ Q rid := fun h => ⟨E.two ▸ h.1, h.2⟩
  have en : σ'.num = σ.num := by funext r; unfold Sh.num; rw [hw]
  have ep : σ'.proc = σ.proc := by funext r i; unfold Sh.proc; rw [E.hs]
  have ey : TR.partyI c σ' = TR.partyI c σ := by funext r Q; simp only [TR.partyI, Sh.rid, en, E.names]
  have cp := caps_keep I M E.two mv.rids mv.kgs mv.bats (by rw [h1]) (by rw [h1]) (by rw [h1])
  refine { ridok := fun rid h => let ⟨Q, a⟩ := I.ridok rid (mv.rids ▸ h); ⟨Q, M.twoM a⟩
           hs := fun rid i h e => ?_, iproc := by rw [h1, E.hs]; exact I.iproc, top := fun P m ρ t b => ?_, fin := fun rid i h => ?_
           marked := fun rid i h => ?_, runs := by rw [h1, h2, h3, mv.rids]; exact I.runs
           unused := by rw [h3, mv.rids]; exact I.unused, kgs := cp.1, bats := cp.2
           names := fun a t n h => M.nameAt B (I.names a t n (E.names ▸ h)), disk := fun p d h => M.diskOk B (I.disk p d (mv.disk ▸ h))
           idisk := fun p d h => ?_, marks := by rw [mv.marks, mv.disk, h1, E.names]; exact I.marks, quiet := h1 ▸ I.quiet
           appr := fun a h => (mv.appr a h).elim (I.appr a) id, beg := fun κ i h => M.began B (I.beg κ i (E.beg ▸ h))
           lau := ?_, pm := by rw [E.pm, E.lau, E.beg]; exact I.pm, begun := by rw [h1, E.lau, en]; exact I.begun
           wrote := fun hd p k h => by rw [h1]; exact I.wrote hd p k (mv.wrote hd p k h), ptags := ?_
           ret := by rw [E.ret, E.fin]; exact I.ret }
  · obtain ⟨Q, P', a1, a2, a3, a4, a5⟩ := I.hs rid i h (E.hs ▸ e)
    exact ⟨Q, P', M.twoM a1, a2, h1 ▸ a3, M.alike B a4 ((B.two_lt a1.1).2.2.2.1 _ a1.2) (B.two_lt a1.1).2.2.2.2,
      a5.imp (M.burnt _) fun ⟨P, m, ρ, o, u⟩ => ⟨P, m, ρ, F.opn o, u⟩⟩
  · obtain ⟨a, P', d, e⟩ := I.top P m ρ (F.top' t) (E.burnt ▸ b)
    obtain ⟨_, co⟩ := (F.top' t).1.core
    have sy := I.says co
    exact ⟨E.hs ▸ a, P', by rw [h1, ep]; exact d, M.curr B e sy.rid.2.1 sy.static (by rw [h2]) (fun _ => by rw [h2])
      (fun R ω p t u => ⟨ω, p, t, h3 ▸ u, .refl ..⟩) (E.fin ▸ id) (by rw [E.lau]) (fun _ _ _ => by rw [E.pm]) fun _ q => E.ret ▸ q⟩
  · obtain ⟨a, P, m, ρ, b, d⟩ := I.fin rid i (E.fin ▸ h); exact ⟨E.burnt ▸ a, P, m, ρ, F.top b, d⟩
  · obtain ⟨a, b⟩ := I.marked rid i (E.marked ▸ h); exact ⟨E.fin ▸ a, fun Q q e => by rw [h1, ey]; exact b Q (tw q) e⟩
  · obtain ⟨a, b, Q, rid, d, e⟩ := I.idisk p d (h1 ▸ h); exact ⟨a, b, Q, rid, M.twoM d, by rw [E.fin, ey]; exact e⟩
  · rw [E.lau, E.beg]; exact ⟨I.lau.1, I.lau.2.1, fun κ h => let ⟨Q, a, b⟩ := I.lau.2.2 κ h; ⟨Q, M.twoM a, b⟩⟩
  · have := I.ptags
    unfold PTagsOk PEnt at this ⊢; rw [h1, ep, en, E.hs, E.lau, E.pm]; exact this

end E2E.TR
