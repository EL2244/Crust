import Aggregate.Circuit.Proof.Fidelity.Built
import Aggregate.Circuit.Proof.Fidelity.InnerEnd
import Aggregate.Circuit.Proof.Fidelity.ModBuilt
import Aggregate.Circuit.Proof.Fidelity.ModBuiltReg
import Aggregate.Circuit.Proof.Fidelity.ModEnd
import Aggregate.Circuit.Proof.Fidelity.ModInner
import Aggregate.Circuit.Proof.Fidelity.ModPinnedHosts
import Aggregate.Circuit.Proof.Fidelity.ModShown
import Aggregate.Circuit.Proof.Fidelity.ModShownInner
import Aggregate.Circuit.Proof.Fidelity.ModWinOk
import Aggregate.Circuit.Proof.Fidelity.ModWinReads
import Aggregate.Circuit.Proof.Fidelity.Shown
import Aggregate.Outer.Proof.Indices.Top
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.Indices Aggregate.Iop.Mod.Scheme Aggregate.Iop.Oracle Compressed

/-! # Where the outer relation holds: a collision, a false fold or an accepted inner proof -/

section Rows
open Classical Finset
open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.FoldGame hiding foldGame Miss doomedAfter g_congr linked_iff
open Aggregate.Iop.Events (Index Call digOf regDig Bundle Snd Five todo_length)
open Aggregate.Iop.Fidelity.Ran hiding sizes Forces
open Aggregate.Iop.Fidelity.Shown hiding game Play Ruled Ok kindOf_eq head_eq Parsed parsed fold_ok fold_ok_game derived_of sizes_one Got got_all opening_eq FoldShown fold_shown spread sizes_eq trees_labels lists_linked dig_called climb_up FoldShown.accepted
open Aggregate.Iop.InnerGame (Labels nums wordOfCell)
open Aggregate.Iop.Mod.InnerGame (Head Reader trees IsC0 reading foldGame foldTable Miss Serves)
open Aggregate.Iop.Mod.InnerGame.FoldProof (linked_iff g_congr)

namespace Aggregate.Iop.Mod.Fidelity
open Aggregate.Iop.Fields (K E4)
variable {β : Type} {ys : List (Shown.System β)} {d : Doms} {D : DB (Cell sorts) sorts.Val}

/-- Where the rows hold, there is a collision, or the fold has a false input, or the inner verifier accepts. -/
theorem three {eA} {p : Play β} (ok : Tested ys d) (hR : Ruled ys d eA D p) (hM : Shown.Meets p.toPlay)
    (hC : Recorded d D p.toPlay) :
    (game ys d).system.ST D ∨
    (∃ L, FoldShown ys d D p.toPlay L ∧ ∃ j, ¬ ClaimFold.Holds
      (foldTable (foldOf p.toPlay L) fun c => (p.msgList c).map Subtype.val) ((foldOf p.toPlay L).P j, (foldOf p.toPlay L).v j)) ∨
    ((∃ opened, (foldGame (foldReader ys) (game ys d)).Accepted D
        ⟨p.inner, [p.msgList p.c], p.call.word (p.shard p.c), opened⟩) ∧
      p.y.kind.Admits p.inner.start ∧ p.inner.start.salt = p.call.salt ∧
      p.call.com (p.shard p.c) = some (input (p.y.kind.pre.map Fields.word ++
        Shown.cut (p.y.kind.words 0 p.inner.start.msg) p.y.kind.cls.before.length p.y.kind.coms)) ∧
      p.statement = (headAt p.y.kind p.inner.start).on ((p.msgList p.c).map Subtype.val) p.rows ∧
      Cut p.y.kind p.inner) := by
  obtain ⟨hy, hlv, hc⟩ := hR.system
  obtain ⟨hS, -, hln, -, -⟩ := ok.systems _ hy
  obtain ⟨L, L', hL, hF, hP, hv⟩ := fold_shown ok hy hM hC
  have pok : (foldOf p.toPlay L').toPinned.Ok := ((fold_ok_game ok).systems _ (List.mem_map_of_mem hy)).1
  have six := Shown.claim_same (p := p.toPlay) hP hv hc (show 5 < 6 by norm_num)
  have mm := Shown.mm_of_point (hS.2.1.trans hS.2.2.1) hS.2.2.2.1 (congrArg Prod.fst six)
  have mv : (L' p.c).Mv = (L p.c).Mv := congrArg Prod.snd six
  by_cases hm : MM p.y.pinned.ln (Scheme.word ((p.msgList p.c).map Subtype.val)) (L p.c).zo
    (L p.c).zc = (L p.c).Mv
  swap
  · refine .inr (.inl ⟨L', hF, not_forall.1 fun hall => hm ?_⟩)
    rw [← mm, ← mv]
    exact (((Inner.all_true_iff pok _).1 hall p.c hc).1).symm
  obtain ⟨l, hl, h1, h2, ⟨h3, h4⟩, -, h5⟩ := hC
  obtain ⟨l', hl', g⟩ := hL p.c hc
  obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
  have hsalt := said_wide hM.salt
  rcases inner_shown ok hy hsalt g.forces h3 (fun c hc => h5 c (List.mem_append_left _ hc)) h4 _
    (hln ▸ hm) with st | ⟨rows, s⟩
  · exact .inl st
  have kl := climbs_length _ _ _ g.climbs
  rw [List.length_map (as := List.range _), List.length_range] at kl
  obtain ⟨free, f1, f2⟩ := climb_up (ys := ys) (d := d) (top := fun i => p.σ (stmt (9 + i))) hsalt
    (input (l.hashed.map (vk p.σ))) (p.shard p.c) _ [] _ (dig_called hsalt (by norm_num) h1)
    (fun w hw => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw; exact h2 x hx)
    (by rw [kl, List.length_nil, ← List.range_eq_range']; exact g.climbs)
  have hroot : (fun i : Fin 7 => p.σ (stmt (9 + i))) = p.root := funext fun i => by
    have := congrArg (fun l => l[i.1]?) hM.root
    simpa only [said, List.getElem?_map, List.getElem?_range i.2, Option.map_some, List.getElem?_ofFn,
      dif_pos i.2, Option.some.injEq] using this
  rw [hroot] at f2
  have hh := head_eq (d := d) s.kind
  have hcom : input (p.y.kind.pre.map Fields.word ++ Shown.cut (p.y.kind.words 0 p.inner.start.msg)
      p.y.kind.cls.before.length p.y.kind.coms) = input (l.hashed.map (vk p.σ)) := by
    rw [s.com, ← g.hashed]
  have hstmt : p.statement =
      (headAt p.y.kind p.inner.start).on ((p.msgList p.c).map Subtype.val) p.rows := by
    rw [s.head, Play.statement, hl]; rfl
  have adm : (game ys d).inner p.inner.start := fun h => by
    change (innerReader ys d).head _ = none at h
    rw [hh] at h; cases h
  let b : Events.Bundle E4 index Unit :=
    { call := p.call, f := foldOf p.toPlay L', shard := p.shard
      weight := fun c => #(p.y.kind.cls.indices (p.bm c)), msgList := p.msgList, salt := p.call.salt
      root := p.root, dg := p.dg
      acc := Fold.acc (Shown.unit p.u) embAlg p.σ (p.y.pinned.MU + p.y.pinned.M + 6), c := p.c
      com := input (l.hashed.map (vk p.σ)), free := free, inner := p.inner, fold := p.fold
      rows := rows, rest := () }
  let S : Snd E4 index Unit :=
    { rows := fun D' b' => D' = D ∧ b' = b
      valid := fun _ => True
      ok := fun _ => True
      levels := fun _ => p.y.levels
      com := fun st => input (p.y.kind.pre.map Fields.word ++ Shown.cut (p.y.kind.words 0 st.msg)
        p.y.kind.cls.before.length p.y.kind.coms)
      passes := fun b' vals u ρ => Five b' (b'.f.inners b'.c) → ∀ w opened,
        (∀ x ws, b'.rows x = some ws → opened x = some ws) →
        (game ys d).accepts ⟨b'.inner, [ρ], w, opened⟩ vals u
      left := fun b' _ _ => b'.f.inners b'.c }
  have hP : Inner.Premises (game ys d) (foldReader ys) S := by
    refine ⟨?_, ?_, fun _ _ _ _ _ _ _ => trivial⟩
    · rintro _ _ - ⟨rfl, rfl⟩
      refine ⟨⟨s.salt, hF.salt⟩, ⟨by simpa [kl] using f1, f2⟩, ⟨adm, hcom, ?_, ?_, ?_⟩,
        ⟨hF.other, hF.tag, hF.opening, rfl, hF.round, hF.last⟩, s.runs, s.hashed,
        fun u hu => ⟨rfl, fun ρ _ _ hρ five => ?_⟩⟩
      · change ((innerReader ys d).head p.inner.start).elim 0 _ = _
        rw [hh, s.head]; rfl
      · change [(kindOf ys p.inner.start).elim 0 _] = _
        rw [s.kind, Option.elim_some, s.dg, digest_ofFn]
      · refine (if_pos adm).trans ?_
        change ((innerReader ys d).head p.inner.start).elim 0 _ = 2 ^ p.y.pinned.ln - 64
        rw [hh, hln]; rfl
      · refine s.accepts u hu ρ (hln ▸ (mm _).symm.trans (hρ.trans mv)) fun i hi => ?_
        rw [← hln, claim_five _ _ _ _ 0 p.c _ hi, ← Shown.claim_same (p := p.toPlay) hP hv hc (by omega)]
        exact five i hi
    · rintro _ _ - ⟨rfl, rfl⟩ vals u ρ h five com opened - - hr
      exact h five com opened hr
  have hp : Inner.Played (game ys d) D (foldReader ys) S b := by
    refine ⟨hR.entries, ⟨List.mem_map_of_mem hy, rfl, hR.root, hc⟩, hlv,
      ⟨Option.isSome_iff_exists.2 ⟨_, f2⟩, hF.linked, hF.called, s.linked, ?_, ?_⟩, fun _ hk => ?_⟩
    · obtain ⟨v, hv, -⟩ := h5 _ (List.mem_append_left _ (self_mem_prefixes _))
      exact Option.isSome_iff_exists.2 ⟨v, hv⟩
    · intro x ws lab n hr hs
      obtain ⟨dg, ⟨lab', v, e1, e2, -⟩, -⟩ := s.hashed x ws hr
      obtain rfl : lab = lab' := (Prod.mk.inj (Option.some.inj (hs.symm.trans e1))).1
      exact Option.isSome_iff_exists.2 ⟨v, e2⟩
    · exact ⟨derived_of s.kind (hR.reg s.admits hk).2, (hR.reg s.admits hk).1⟩

  by_cases hst : (game ys d).system.ST D
  · exact .inl hst
  by_cases hall : ∀ j, ClaimFold.Holds (foldTable (foldOf p.toPlay L') fun c => (p.msgList c).map Subtype.val)
    ((foldOf p.toPlay L').P j, (foldOf p.toPlay L').v j)
  · obtain ⟨hMv, five⟩ := (Inner.all_true_iff pok _).1 hall p.c hc
    obtain ⟨opened, ha⟩ := Inner.inner_accepted hst index_ok hP hp ⟨rfl, rfl⟩ five hMv
    exact .inr (.inr ⟨⟨opened, ha⟩, s.admits, s.salt,
      hcom ▸ Inner.path_of hst index_ok hp (hP.fidelity D b hp ⟨rfl, rfl⟩), hstmt, s.cuts⟩)
  · exact .inr (.inl ⟨L', hF, not_forall.1 hall⟩)

end Aggregate.Iop.Mod.Fidelity
end Rows

section Passing
open Classical Finset
open Aggregate.Iop.Oracle Aggregate.Iop.Events Aggregate.Iop.Fidelity Aggregate.Iop.Placement Aggregate.Iop.Compile
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Fidelity.Shown (System sorts Doms texts base Recorded Meets)
open Aggregate.Iop.Fidelity.Shown.End (lists_salt bits_num texts_val mt_congr)
open Aggregate.Iop.KeyLists (bitWords)
open Aggregate.Iop.Mod.Compiled (own pinOf)
open Aggregate.Iop.Mod.Scheme (Fixed sysOf statement nv shape closedForm build)

namespace Aggregate.Iop.Mod.Fidelity.End
open Aggregate.Iop.Fields (K E4)

/-- What the outer relation gives the native runs. -/
def Rows {β : Type} (ys : List (Shown.System β)) (d : Doms) (eA : Entries.Expand) (D : DB (Oracle.Cell sorts) sorts.Val) (p : Play β)
    (bm : Finset ℕ) (words : ℕ → BitVec 64) : Prop :=
  let s := p.y.pinned
  Ruled ys d eA D p ∧ Shown.Meets p.toPlay ∧
    ClaimFold.Holds (MessageClaim.table s.MU s.M s.ln s.k s.key fun c => Scheme.word ((p.msgList c).map Subtype.val))
      (Fold.acc (Shown.unit p.u) embAlg p.σ (s.MU + s.M + 6)) ∧
    p.statement.l.bm = bm ∧ ∀ a < 10272, p.statement.l.words a = words a

theorem rows_of {Nw : ℕ} {β : Type} (F₀ : Scheme.Fixed Nw) (sol : Solver) (ys : List (Shown.System β)) (d : Doms)
    (D : DB (Oracle.Cell sorts) sorts.Val) :
    let F := closedForm F₀ sol
    ∀ (l : Lst) ms salt (z : Scheme.Bundle) c ce y R pl call rows leaf fold,
    let keys := l.map Prod.fst
    let com := Scheme.build F l ms salt
    let p := Last.playAt F keys ms com z c ce y pl call rows leaf fold
    16143 ≤ Nw → Tested ys d → y ∈ ys → Last.Hosts F z.cls y R pl →
    Scheme.Passes F com z → ¬ Scheme.Refuses l → c < innerCount z.cls →
    Last.Called F ys d D keys ms com (Scheme.shape z.cls) y call rows →
    (∀ j < y.pinned.k, digOf (game ys d) D call.salt (base d).msgLab ((base d).code (p.msgList j)) =
      some (p.dg j)) → Shown.Recorded d D p.toPlay →
    Rows ys d F.eA D p (z.nm c).1.bm fun a => bitsOfK (z.W (F.clear z.cls c a)) := by
  intro F l ms salt z c ce y R pl call rows leaf fold keys com p hN hok hy H hp hrf hc C hd hr
  obtain ⟨⟨hb, hs, -, hmax⟩, hnm, hH, hrows, hacc⟩ := hp
  have hl : l.length ≤ 16128 := by
    by_contra hn; exact hrf (.inr (not_le.1 hn))
  have hsc : listSize com = l.length := (listSize_build F (by omega) hl ms salt).1
  have hW : (Scheme.sysOf F z.cls (Scheme.statement F com z.cls z.nm z.acc)).Witness z.W := by
    obtain ⟨a, b, c', d'⟩ := hrows
    exact ⟨a, ⟨b, c', fun i hi => (hH i hi).trans (getD_word _ i).symm⟩, d'⟩
  obtain ⟨s1, s2, s3, s4, s5⟩ := H.sizes
  have hold : (Scheme.shape z.cls).Holds (listSize com) := hs ▸ (index_all.1.1 _ hmax).1
  have hln : y.pinned.ln = y.kind.cls.pins.n := ((hok.systems y hy).2.2.1)
  have hN' : y.kind.cls.pins.n = (Scheme.shape z.cls).ln := hln.symm.trans s4
  have nm : ∀ j < y.pinned.k, (Scheme.shape z.cls).Step4 (listSize com) (z.nm j).1 ∧
      (z.nm j).2.length = #(z.nm j).1.bm ∧ ∀ M ∈ (z.nm j).2, M.length ≤ 207 :=
    fun j hj => hnm j (s3 ▸ hj)
  have h7 : 7 ≤ (Scheme.shape z.cls).ln := hold.1
  have posns : ∀ j < y.pinned.k,
      y.kind.cls.indices (inK (bitWords (z.nm j).1.bm y.kind.bms)) = (z.nm j).1.bm := fun j hj =>
    End.indices_bitWords _ _ (by omega) (hN' ▸ (step4_facts hold (nm j hj).1).2)
  have msgList : ∀ j < y.pinned.k, (texts (z.nm j).2).map Subtype.val = (z.nm j).2 :=
    fun j hj => texts_val _ (nm j hj).2.2
  have hck : c < y.pinned.k := s3 ▸ hc
  have h1 : (Scheme.sysOf F z.cls (Scheme.statement F com z.cls z.nm z.acc)).stmt.head? = some 1 := by
    simp [Scheme.sysOf, Pin.sys, Scheme.statement, word_one]
  have hpl : Placed (Scheme.sysOf F z.cls (Scheme.statement F com z.cls z.nm z.acc)) R pl := H.placed
  have m : ∀ i < 2 ^ (pinOf Compiled.own z.cls).ly.sl, asg (Scheme.sysOf F z.cls []) pl z.W (stmt i) =
      (inK (Scheme.statement F com z.cls z.nm z.acc)).getD i 0 :=
    (pull_back _ _ _ _ R pl z.W hpl hW).stmt
  have hg : Fidelity.Good limbs (asg (Scheme.sysOf F z.cls []) pl z.W) y.whole.2 :=
    meets_limbs (Scheme.sysOf F z.cls (Scheme.statement F com z.cls z.nm z.acc)) R pl z.W _ rfl h1 hpl H.within hW
  have hD : y.dims = dimsAt z.cls y.kind.coms y.kind.pre := by
    simp only [System.dims, dimsAt, Shown.Kind.bms, hN', s1, s2, s3, s5, Scheme.nv]
  obtain ⟨r1, r2, r3, r4⟩ := reads F com z.cls z.nm z.acc _ _ _ hb m y.dims hD
  obtain ⟨lf, hlf, -, -, ⟨hL, -⟩, -⟩ := id hr
  have hpy : p.y = y := rfl
  have hpc : p.c = c := rfl
  rw [hpy, hpc] at hlf
  have hlf' : y.whole.1.1[c]? = some lf := Option.mem_def.1 hlf
  have bm : p.statement.l.bm = (z.nm c).1.bm := posns c hck
  have hcl' : Scheme.shape z.cls = classOf keys.length := by
    rw [hs, hsc]; simp [keys]
  have words : ∀ a < 10272, p.statement.l.words a = bitsOfK (z.W (F.clear z.cls c a)) := fun a ha => by
    have key : ((p.y.whole.1.1[p.c]?).map fun l => p.y.ran (Shown.unit p.u) p.σ l.left) =
        some (y.ran limbs (asg (Scheme.sysOf F z.cls []) pl z.W) lf.left) := by
      rw [hpy, hpc, hlf']; rfl
    simp only [Play.statement, key, Option.elim_some, head, InnerGame.Head.on, pinnedInner, bits_num]
    exact congrArg bitsOfK (H.clear z.W c lf hlf' a ha)
  refine ⟨⟨⟨hy, s5.trans C.salt.2.symm, hck⟩, fun j hj => ?_, C.root,
      fun ha hcom => C.words _ _ ha (lists_salt hL) hcom,
      C.derived _ _ _ _ fun i _ => gives_short _ _ _⟩,
    ⟨hg, r1.trans H.name.symm, r2.trans ?_,
      r3.trans C.salt.1.symm, fun j hj => ⟨(r4 j hj).1, (r4 j hj).2.1, (r4 j hj).2.2.trans ?_⟩⟩,
    ?_, bm, words⟩
  · obtain ⟨q, q2, -⟩ := nm j hj
    have e : #(y.kind.cls.indices (inK (bitWords (z.nm j).1.bm y.kind.bms))) = #(z.nm j).1.bm := by
      rw [posns j hj]
    refine ⟨C.salt.2 ▸ (step4_facts hold q).1, C.indices _ ?_, e ▸ card_pos.2 q.2.2.1,
      e ▸ s4 ▸ q.2.2.2, ?_, hd j hj⟩
    · have := q.1
      rw [hsc] at this
      show 0 < (classOf keys.length).keysIn keys.length (z.nm j).1.t
      rw [← hcl', show keys.length = l.length from List.length_map _]; exact this
    · refine Eq.trans ?_ e.symm
      rw [← q2]
      exact (List.length_map _).symm.trans (congrArg List.length (msgList j hj))
  · simp [inK, List.ofFn_succ, List.range_succ]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [inK, digestAt]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have := acc_true F z.cls y _ (asg (Scheme.sysOf F z.cls []) pl z.W) limbs.U _ s1 s2 H.key
      (fun i hi => (m i (by have := room z.cls hb; omega)).trans (getD_word _ i)) hacc
    have e : mtEntries (Scheme.shape z.cls).ln (innerCount z.cls) (fun j => Scheme.word (z.nm j).2) =
        (mtEntries y.pinned.ln y.pinned.k fun j =>
          Scheme.word ((texts (z.nm j).2).map Subtype.val) : List (Entry E4)) := by
      rw [mt_congr _ _ fun j hj => congrArg Scheme.word (msgList j hj), s3, s4]
    rw [e] at this
    exact this

end Aggregate.Iop.Mod.Fidelity.End
end Passing

section Instance
open Classical Finset Aggregate.Circuit
open Aggregate.Iop.Oracle Aggregate.Iop.Placement Aggregate.Iop.Compile Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript
open Aggregate.Iop.Fidelity.Shown (System Doms sorts input label base foldReader texts Agrees unit)
open Aggregate.Iop.Fidelity.PinsTie (Row)
open Aggregate.Iop.Fidelity.Pinned (Rest)
open Aggregate.Iop.Fidelity.Tie (read placement)
open Aggregate.Iop.Fidelity.Built (asked hashed cell indexDig chained agrees_asked shortLog_view shortPath_iff whole_length)
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Entries (Bytes)
open Aggregate.Iop.KeyLists (Lst Salt Solver)
open Aggregate.Iop.Mod.Scheme (Fixed Bundle Refuses build closedForm)
open Aggregate.Iop.Mod.Fidelity.End Aggregate.Iop.Mod.Fidelity.Last

namespace Aggregate.Iop.Mod.Fidelity.End
open Aggregate.Iop.Mod.Fidelity.KeyTable
attribute [local irreducible] Shown.System.whole

theorem lists_solid {X : Model K Q} {s tag ch rs} (h : Shown.Lists X s tag ch rs) (hr : ∀ r ∈ rs, r ≠ []) :
    ∀ c ∈ ch.prefixes, (WalkGame.lastMsg c).1 ≠ [] := by
  induction h with
  | first m r e => simpa [Chain.prefixes, WalkGame.lastMsg, e] using hr
  | next k m r _ _ e ih =>
    rw [List.forall_mem_cons] at hr
    exact List.forall_mem_cons.2 ⟨by simpa [WalkGame.lastMsg, e] using hr.1, ih hr.2⟩

theorem instance_rows {Nw : ℕ} (F₀ : Scheme.Fixed Nw) (file : ℕ → List UInt8) (P : ℕ → Tie.Cert) (sol : Solver)
    (hN : 16143 ≤ Nw) (hP : Passed file P) (hk : Set.InjOn (names F₀) {b | b ∈ bytes}) :
    let F := fixed F₀ file P sol
    let ys := systems (names F₀) file
    Tested ys doms ∧ ∀ (l : Lst) ms σ (z : Scheme.Bundle) c,
      let keys := l.map Prod.fst
      let com := Scheme.build F l ms σ
      Scheme.Passes F com z → ¬ Scheme.Refuses l → c < innerCount z.cls →
      ∃ y ∈ system (names F₀) file z.cls.val, y ∈ ys ∧ y.pinned.ln = (Scheme.shape z.cls).ln ∧ ∀ ch,
        let p := play F keys ms σ com z c ⟨none, 0, 0⟩ y (placement (P z.cls.val) y.whole.2) ch
        let A := regCells limbs F keys ms σ ++ playCells p.toPlay
        Rows ys doms F.eA (asked limbs A) p (z.nm c).1.bm (fun a => bitsOfK (z.W (F.clear z.cls c a))) ∧
          Shown.Recorded doms (asked limbs A) p.toPlay ∧ A.length ≤ 2 ^ 25 ∧
          ∀ c ∈ p.inner.prefixes ++ p.fold.prefixes, (WalkGame.lastMsg c).1 ≠ [] := by
  intro F ys
  obtain ⟨ok, all⟩ := systems_ok (names F₀) file P hP hk
  obtain ⟨f1, f2, f3, f4⟩ := fixed_fields F₀ file P sol
  have hH' := hosts Nw F₀ file P sol
  obtain ⟨G, hG⟩ := fixed_closed F₀ file P sol
  have hF : F = closedForm G sol := hG
  rw [hG] at f1 f2 f3 f4 hH'
  clear_value F
  subst hF
  refine ⟨ok, ?_⟩
  intro l ms σ z c keys com hp hl hc
  obtain ⟨⟨hb, hsh, -, hmax⟩, hnm, -⟩ := id hp
  have hbb := mem_bytes hb
  have hn := ((layout.2.2 Nw (closedForm G sol)).2 l ms σ hN hl).1
  obtain ⟨y, hy, H⟩ := hH' z.cls hP hb
  obtain ⟨y₁, e₁, hys, -⟩ := all _ hbb
  have hy : system (names F₀) file z.cls.val = some y := hy
  obtain rfl : y = y₁ := Option.some.inj (hy.symm.trans e₁)
  obtain ⟨y', x, c1, hx, hkind, hln, hwh, hran⟩ := system_parts hbb hy
  obtain ⟨-, -, s3, s4, -⟩ := H.sizes
  rw [hn] at hsh hmax hnm
  have hck : c < y.pinned.k := s3 ▸ hc
  obtain ⟨lf, hlf⟩ : ∃ lf, y.whole.1.1[c]? = some lf :=
    ⟨_, List.getElem?_eq_getElem (whole_length y ▸ hck)⟩
  refine ⟨y, hy, hys, s4, fun ch => ?_⟩
  intro p A
  let q := (playAt (closedForm G sol) keys ms com z c ⟨none, 0, 0⟩ y (placement (P z.cls.val) y.whole.2)
    (regCall limbs (closedForm G sol) keys ms σ)
    (fun t => (tree (closedForm G sol) keys ms σ t).rows) ch ch).toPlay
  have hq : p.toPlay = chained q := rfl
  have sh : Built.Short q lf := short_of c1 (hP _ hbb).2.2 hwh hran hlf
  have hk4 : y.pinned.k ≤ 4 := by
    have := (ok.systems y hys).1.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
  have C := called_of (F := closedForm G sol) (D := asked limbs A) (ms := ms) (σ := σ)
    (fun i => by rw [f3, regCall_congr f1 f2]) ok hys hx hkind (by rw [← hsh, ← hln, s4]) hN hl
    fun c hc => agrees_asked (List.mem_append_left _ hc)
  rw [← hsh] at C
  have rec' : Shown.Recorded doms (asked limbs A) p.toPlay := by
    rw [recorded_eq, hq]
    exact Built.recorded_of sh fun c hc =>
      agrees_asked (List.mem_append_right _ (by rwa [hq, playCells_eq]))
  have w : Rows ys doms (closedForm G sol).eA (asked limbs A) p (z.nm c).1.bm
      fun a => bitsOfK (z.W ((closedForm G sol).clear z.cls c a)) := by
    refine rows_of G sol ys doms (asked limbs A) l ms σ z c ⟨none, 0, 0⟩ y _ _ _ _
      p.inner p.fold hN ok hys H hp hl hc C (fun j hj => ?_) rec'
    · obtain ⟨q4, q2, q3⟩ := hnm j (s3 ▸ hj)
      refine (digest_of C.salt.1 q3 ?_ (List.mem_append_right _ ?_)).trans ?_
      · have h1 : #(z.nm j).1.bm ≤ 2 ^ (Scheme.shape z.cls).ln - 64 := q4.2.2.2
        have h2 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Indices.class_all.1 _ hmax).2.1
        rw [hsh] at h1; omega
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
      · exact congrArg some (funext fun i => congrArg (fun v : Word => Fields.word v.val)
          (f4 _ _ i).symm)
  refine ⟨w, rec', ?_, fun c' hc' => (List.mem_append.1 hc').elim (fun a => ?_) fun a => ?_⟩
  rotate_left
  · have e : p.inner = _ := Built.chained_inner sh.leaf
    rw [e] at a
    exact lists_solid (Built.lists_chainOf _ _ sh.log).1 sh.log.1 c' a
  · exact lists_solid (Built.lists_chainOf _ 65534 sh.fold).1 sh.fold.1 c' a
  have a := regCells_length limbs (closedForm G sol) keys ms σ
  have b := Built.playCells_length sh hk4
  rw [List.length_append, hq, playCells_eq]
  exact (Nat.add_le_add a b).trans (by norm_num)

end Aggregate.Iop.Mod.Fidelity.End
end Instance
