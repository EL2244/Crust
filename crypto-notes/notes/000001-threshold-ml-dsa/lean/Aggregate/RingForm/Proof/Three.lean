import Aggregate.Circuit.Proof.Fidelity.Shown
import Aggregate.Circuit.Proof.Fidelity.ShownVerifier
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fields Aggregate.Iop.MessageClaim

/-! # Where the rows of the ring form's circuit hold: a collision, a false fold or an accepted inner proof

The proof follows that of the module form. -/

open Classical Finset

namespace Aggregate.Iop.Fidelity.Shown
open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Ran Aggregate.Iop.InnerGame Aggregate.Iop.Events Aggregate.Iop.FoldGame
open Aggregate.Iop.Fields (K E4)

variable {β : Type} {ys : List (System β)} {d : Doms} {D : Compressed.DB (Cell sorts) sorts.Val}

/-- Where the rows hold, there is a collision, or the fold has a false input, or the inner verifier accepts. -/
theorem three {eA} {p : Play β} (ok : Ok ys d) (hR : Ruled ys d eA D p) (hM : Meets p)
    (hC : Recorded d D p) :
    (game ys d).system.ST D ∨
    (∃ L, FoldShown ys d D p L ∧ ∃ j, ¬ ClaimFold.Holds
      ((foldOf p L).g fun c => (p.msgList c).map Subtype.val) ((foldOf p L).P j, (foldOf p L).v j)) ∨
    ((∃ opened, (foldGame (foldReader ys) (game ys d)).Accepted D
        ⟨p.inner, [p.msgList p.c], p.call.word (p.shard p.c), opened⟩) ∧
      p.y.kind.Admits p.inner.start ∧ p.inner.start.salt = p.call.salt ∧
      p.call.com (p.shard p.c) = some (input (p.y.kind.pre.map Fields.word ++
        cut (p.y.kind.words 0 p.inner.start.msg) p.y.kind.cls.before.length p.y.kind.coms)) ∧
      p.digested = (p.y.kind.head p.inner.start).on ((p.msgList p.c).map Subtype.val) p.rows ∧
      Mod.Fidelity.Cut p.y.kind p.inner) := by
  obtain ⟨hy, hlv, hc⟩ := hR.system
  obtain ⟨hS, -, hln, -, -⟩ := ok.systems _ hy
  obtain ⟨L, L', hL, hF, hP, hv⟩ := fold_shown ok hR hM hC
  have pok : (foldOf p L').toPinned.Ok := ((fold_ok_game ok).systems _ (List.mem_map_of_mem hy)).1
  have six := claim_same hP hv hc (show 5 < 6 by norm_num)
  have mm := mm_of_point (hS.2.1.trans hS.2.2.1) hS.2.2.2.1 (congrArg Prod.fst six)
  have mv : (L' p.c).Mv = (L p.c).Mv := congrArg Prod.snd six
  by_cases hm : MM p.y.pinned.ln (MessageClaim.word ((p.msgList p.c).map Subtype.val)) (L p.c).zo
    (L p.c).zc = (L p.c).Mv
  swap
  · refine .inr (.inl ⟨L', hF, not_forall.1 fun hall => hm ?_⟩)
    rw [← mm, ← mv]
    exact (((all_true_iff pok _).1 hall p.c hc).1).symm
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
  have hcom : input (p.y.kind.pre.map Fields.word ++ cut (p.y.kind.words 0 p.inner.start.msg)
      p.y.kind.cls.before.length p.y.kind.coms) = input (l.hashed.map (vk p.σ)) := by
    rw [s.com, ← g.hashed]
  have hstmt : p.digested =
      (p.y.kind.head p.inner.start).on ((p.msgList p.c).map Subtype.val) p.rows := by
    rw [s.head, Play.digested, hl]; rfl
  have adm : (game ys d).inner p.inner.start := fun h => by
    change (innerReader ys d).head _ = none at h
    rw [hh] at h; cases h
  let b : Bundle E4 index Unit :=
    { call := p.call, f := foldOf p L', shard := p.shard
      weight := fun c => #(p.y.kind.cls.indices (p.bm c)), msgList := p.msgList, salt := p.call.salt
      root := p.root, dg := p.dg
      acc := Fold.acc (unit p.u) embAlg p.σ (p.y.pinned.MU + p.y.pinned.M + 6), c := p.c
      com := input (l.hashed.map (vk p.σ)), free := free, inner := p.inner, fold := p.fold
      rows := rows, rest := () }
  let S : Snd E4 index Unit :=
    { rows := fun D' b' => D' = D ∧ b' = b
      valid := fun _ => True
      ok := fun _ => True
      levels := fun _ => p.y.levels
      com := fun st => input (p.y.kind.pre.map Fields.word ++ cut (p.y.kind.words 0 st.msg)
        p.y.kind.cls.before.length p.y.kind.coms)
      passes := fun b' vals u ρ => Five b' (b'.f.inners b'.c) → ∀ w opened,
        (∀ x ws, b'.rows x = some ws → opened x = some ws) →
        (game ys d).accepts ⟨b'.inner, [ρ], w, opened⟩ vals u
      left := fun b' _ _ => b'.f.inners b'.c }
  have hP : Premises (game ys d) (foldReader ys) S := by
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
        change ((innerReader ys d).head p.inner.start).elim 0 _ = 2 ^ p.y.pinned.ln - 16
        rw [hh, hln]; rfl
      · refine s.accepts u hu ρ (hln ▸ (mm _).symm.trans (hρ.trans mv)) fun i hi => ?_
        rw [← hln, claim_five _ _ _ _ 0 p.c _ hi, ← claim_same hP hv hc (by omega)]
        exact five i hi
    · rintro _ _ - ⟨rfl, rfl⟩ vals u ρ h five com opened - - hr
      exact h five com opened hr
  have hp : Played (game ys d) D (foldReader ys) S b := by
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
  by_cases hall : ∀ j, ClaimFold.Holds ((foldOf p L').g fun c => (p.msgList c).map Subtype.val)
    ((foldOf p L').P j, (foldOf p L').v j)
  · obtain ⟨hMv, five⟩ := (all_true_iff pok _).1 hall p.c hc
    obtain ⟨opened, ha⟩ := inner_accepted hst index_ok hP hp ⟨rfl, rfl⟩ five hMv
    exact .inr (.inr ⟨⟨opened, ha⟩, s.admits, s.salt,
      hcom ▸ Events.path_of hst index_ok hp (hP.fidelity D b hp ⟨rfl, rfl⟩), hstmt, s.cuts⟩)
  · exact .inr (.inl ⟨L', hF, not_forall.1 hall⟩)

end Aggregate.Iop.Fidelity.Shown
