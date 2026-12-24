import Rime.BoundSessions.Proof.KeyGeneration.ShellInvLeft
import Rime.BoundSessions.Proof.KeyGeneration.ShellPlainMake
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Fit named)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (serve_bind')
end Rime.BoundSessions.Keygen.Shell
namespace Rime.BoundSessions.Keygen.Shell.Pl
export Rime.Keygen.Shell.Pl (honest_ld)
end Rime.BoundSessions.Keygen.Shell.Pl
noncomputable section
namespace Rime.BoundSessions.Keygen.Shell.Pl
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Shell.On
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S : Kept T} {t : Right T}
theorem seats_eq (hC : Corr g C' ld r S t) : t.1.insts.map (·.1) = S.1.1.runs.map (·.1) :=
  List.ext_getElem? fun m => by
    rw [List.getElem?_map, List.getElem?_map]
    cases a : S.1.1.runs[m]? with
    | none => rw [List.getElem?_eq_none_iff] at a; rw [List.getElem?_eq_none (hC.length ▸ a)]
    | some x => rw [hC.insts m x.1 x.2 a]; rfl
theorem count_eq (hC : Corr g C' ld r S t) (i : Party G) : t.1.insts.countP (·.1 = i) = S.1.1.runs.countP (·.1 = i) := by
  have := congrArg (List.countP (· = i)) (seats_eq hC); rwa [List.countP_map, List.countP_map] at this
theorem places_lt {l : List (Past G)} {m} (h : m ∈ places l) : m < l.length := List.mem_range.1 (List.mem_filter.1 h).1
theorem corr_start (f : Fit T C' ld w) (hI : Inv g S) (hC : Corr g C' ld r S t) {p i x l} (hp : S.1.1.description = some p) {mine : Bool}
    (hm : mine ↔ i = G.W.h ∧ S.1.1.runs.countP (·.1 = i) = r) (hE : Ext S ((started g S.1 p i x).2, l))
    (new : (oneOf (plainly g) p i (g (.inr (.seed i (.run (at' g (.description p)) x))))).nonce ∉ t.2.watched) :
    let e := oneOf (plainly g) p i (g (.inr (.seed i (.run (at' g (.description p)) x)))); let m := S.1.1.runs.length
    Corr g C' ld r ((started g S.1 p i x).2, l) ({ t.1 with
      insts := t.1.insts ++ [(i, some (.one 0 0 e))], firsts := t.1.firsts ++ [(i, e)], mine := if mine then some m else t.1.mine },
      (made g t.2 m i (at' g (.description p)) mine x).2) := by
  intro e m
  set S' : Kept T := ((started g S.1 p i x).2, l)
  have len : S.1.2.past.length = m := by simpa using congrArg List.length hI.seats
  have pa {k} (h : k < m) : S'.1.2.past[k]? = S.1.2.past[k]? := List.getElem?_append_left (len ▸ h)
  have pm : S'.1.2.past[m]? = some ⟨i, _, _, e, []⟩ := len ▸ List.getElem?_concat_length
  have al {k} (h : k ≠ m) : alive S'.1 k = alive S.1 k := by
    rcases h.lt_or_gt with h | h
    · simp only [alive, S', started]; rw [List.getElem?_append_left h]
    · simp only [alive, S', started]; rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none h.le]
  have am : alive S'.1 m = some (.one _ _ e) := congrArg (Option.bind · Prod.snd) List.getElem?_concat_length
  have cnt := places_count hI
  have mi : mineOf r S'.1 = if mine then some m else mineOf r S.1 := by
    show (places (_ ++ [_]))[r]? = if mine then some m else (places S.1.2.past)[r]?
    rw [places_snoc, len]
    by_cases a : i = G.W.h
    · subst a; simp only [true_and] at hm; rw [← cnt] at hm
      simp only [hm, if_true, List.getElem?_append]
      split_ifs with a b b <;> first | omega | rfl | simp [b] | skip
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    · simp [hm, a]
  have old {k} (h : k ∈ t.1.mine) : k < m ∧ ¬ mine := by
    have h : (places S.1.2.past)[r]? = some k := hC.mine.1.symm.trans h
    refine ⟨len ▸ places_lt (List.mem_of_getElem? h), fun a => ?_⟩
    obtain ⟨rfl, a⟩ := hm.1 a
    have := (List.getElem?_eq_some_iff.1 h).1; omega
  have pid {y} (h : t.2.pid = some y) : y = at' g (.description p) := by
    have k := hC.pid; rw [h, hp] at k; split_ifs at k; exact Option.some.inj k
  have lt {R} (a : R ∈ t.1.run) {j} (b : Honest j) : R.ms j < m := by
    obtain ⟨_, _, _, y⟩ := hC.run R a
    obtain ⟨q, k, -⟩ := Option.map_eq_some_iff.1 (y.seat j b)
    exact len ▸ (List.getElem?_eq_some_iff.1 k).1
  refine { hC with
    won := fun a => new (of_decide_eq_true a), once := ?_, length := by simp [S', started, hC.length], insts := fun k j a h => ?_
    firsts := by simp [S', started, hC.firsts, e], mine := ⟨by rw [mi, hC.mine.1], by simp only [made, hC.mine.2]⟩
    pid := by simp [S', started, made, hp], made := fun k q h => ?_, unmade := fun k h => ?_, watched := fun q h => ?_
    roots := fun V a => (hC.roots V a).imp fun _ y => ⟨foreign_mono y.1 hE, y.2⟩, kem := fun k a h => ?_, past := fun k h a c => ?_
    macs := fun x a => later_mono (hC.macs x a) hE, pads := fun x a => later_mono (hC.pads x a) hE
    signers := ⟨hC.signers.1, fun n x y a b => ?_⟩, run := fun R a => ?_, plain := fun a => ⟨{ (hC.plain a).1 with }, fun k h => ?_⟩
    toss := fun a => hC.toss (by by_cases c : mine <;> simp_all) }
  · have := hC.once
    simp only [Twice, not_not, S', started, List.map_append, List.nodup_append] at this ⊢
    refine ⟨this, by simp, fun a h b k c => new ?_⟩
    obtain ⟨q, h', rfl⟩ := List.mem_map.1 h
    obtain rfl : b = _ := by simpa using k
    exact c ▸ hC.watched q h'
  · rcases lt_trichotomy k m with c | rfl | c
    · exact (List.getElem?_append_left (hC.length ▸ c)).trans (hC.insts k j a ((List.getElem?_append_left c).symm.trans h))
    · cases List.getElem?_concat_length.symm.trans h
      show (t.1.insts ++ [_])[S.1.1.runs.length]? = _
      rw [← hC.length]; exact List.getElem?_concat_length
    · simp only [S', started] at h; rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
  · rcases lt_trichotomy k m with c | rfl | c
    · obtain ⟨y, z, a, b, d⟩ := hC.made k q ((pa c).symm.trans h)
      exact ⟨y, _, (update_of_ne c.ne ..).trans a, rfl, pid b ▸ d⟩
    · cases pm.symm.trans h; exact ⟨x, _, update_self .., rfl, rfl⟩
    · simp only [S', started] at h; rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
  · have h : m < k := by simpa [S', started, len] using h
    have := hC.unmade k (by omega)
    exact ⟨(update_of_ne h.ne' ..).trans this.1, this.2⟩
  · rcases List.mem_append.1 h with h | h
    exacts [.tail _ (hC.watched q h), by cases List.mem_singleton.1 h; exact .head _]
  · by_cases c : k = m
    · subst c; cases am.symm.trans h; exact (hC.unmade _ len.le).2.1
    · exact hC.kem k a ((al c).symm.trans h)
  · exact hC.past k h a ((al fun c => (hC.unmade _ len.le).2.2 (c ▸ h)).symm.trans c)
  · have s := hC.signers.2 n x y a b
    rcases y with y | ⟨gid, j⟩
    · exact ⟨s.1, s.2.1, later_mono s.2.2 hE⟩
    · obtain ⟨a, b, c, d, ⟨R, u, v, z⟩, k⟩ := s
      exact ⟨a, b, c, d, ⟨R, u, v, by simp only [rsOf, pa (lt u c)]; exact z⟩, k⟩
  · obtain ⟨y, V, b, z⟩ := hC.run R a
    exact ⟨y, V, pid b ▸ rfl, star_frame z (honest_ld f) hE (fun j c => ⟨pa (lt a c), al (lt a c).ne, by rfl⟩)
      (if_neg (old z.mine).2) (by rfl) R.named z.named f.honest⟩
  · by_cases c : mine
    · obtain rfl : m = k := by simpa [c] using h
      have n : nth S'.1 m 0 = none := by simp only [nth, steps, pm]; rfl
      exact ⟨fun _ => ⟨(hC.toss (Option.eq_none_iff_forall_not_mem.2 fun k h => (old h).2 c)).1, by rw [am]; rfl⟩,
        fun _ _ _ h => by rw [n] at h; cases h⟩
    · have h : k ∈ t.1.mine := by simpa [c] using h
      have n : nth S'.1 k 0 = nth S.1 k 0 := by simp only [nth, steps, pa (old h).1]
      obtain ⟨u, v⟩ := (hC.plain a).2 k h
      rw [n, al (old h).1.ne]
      refine ⟨u, fun y e' z d => (v y e' z d).imp fun j ⟨a, b, c⟩ => ⟨a, fun k => ?_, .tail _ c⟩⟩
      rcases List.mem_append.1 k with k | k
      · exact b k
      · have k : e' j = e := congrArg Prod.snd (List.mem_singleton.1 k)
        exact new (by rwa [k] at c)
theorem start (hk : Keeps) : Steps fun x _ _ => x matches .start _ := by
  intro G T C' ld w g r x S t f _ hx hI hC
  rcases x with _ | _ | i | _ | _ | _ | _ <;> try cases hx
  by_cases h : S.1.1.description = none ∨ ¬ Starts S.1 i
  · refine couple hk f hI (by simp [Call.isOra]) (.pure ()) (fun _ => (none, S.1)) (fun _ => (none, t)) ?_ ?_
      fun _ _ y _ e _ hE => .inr (.inr ⟨congrArg Prod.fst e, ?_⟩)
    · rw [serve_bare hC.fresh (by simp [Call.isOra]) rfl, PMF.pure_map]; exact congrArg _ (hands_full h)
    · rw [PMF.pure_map]; simp only [right, Keygen.serve, hC.params]
      cases k : S.1.1.description with
      | none => rfl
      | some p => simp only []; rw [hC.length, count_eq hC, if_neg (by exact h.resolve_left (by simp [k]))]; rfl
    · obtain ⟨u, s, l⟩ := y
      obtain rfl : s = _ := congrArg Prod.snd e
      exact corr_quiet hC f hE rfl rfl hC.fresh (by rw [← hC.away]) rfl rfl rfl rfl (fun _ => .inl) (fun _ => .inl) fun _ => .inl
  push_neg at h
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 h.1
  have ha := left_start g hC.fresh hI.seed hp h.2
  by_cases c : at' g (.description p) ∈ t.2.roots
  · refine couple' hk f hI _ _ (fun _ => _) ha (PMF.bind_const ..).symm fun x _ hE _ _ => .inl fun F a b d => ?_
    obtain ⟨z, u, v⟩ := hC.roots _ c
    exact root_ne (foreign_mono u (ext_trans hE a)) b (a.params p hp) (a.log (List.mem_append_right _ (.head _))) d.1 _ v
  let m := S.1.1.runs.length
  let mine : Bool := decide (i = G.W.h ∧ S.1.1.runs.countP (·.1 = i) = r)
  let φ (y : Option FirstEntry × Box' T) : Option (Message G) × Right T := (y.1.map .one, { t.1 with
    insts := t.1.insts ++ [(i, y.1.map (.one 0 0))], firsts := t.1.firsts ++ [(i, y.1.getD ⟨0, 0, []⟩)]
    mine := if mine then some m else t.1.mine }, y.2)
  have len : S.1.2.past.length = m := by simpa using congrArg List.length hI.seats
  have free (a : mine) : t.2.mine = none := by
    obtain ⟨rfl, a⟩ := of_decide_eq_true a
    rw [hC.mine.2, hC.mine.1]; exact List.getElem?_eq_none (by rw [← a]; exact (places_count hI).le)
  refine couple' hk f hI _ _ (fun x => let y := made g t.2 m i (at' g (.description p)) mine x
    (fixed g ((afterMake C' (at' g (.description p)) i m mine y.1).run.serve (answer C' ld 0) y.2)).map φ) ha ?_ fun x _ hE y hy => ?_
  · rw [← PMF.map_bind, ← fixed_start ⟨hC.lost, hC.won⟩ ⟨(hC.unmade _ len.le).1, h.2.2.1, c, fun y a => ?_,
      fun a => ⟨free a, (of_decide_eq_true a).1⟩⟩, ← Hop.fixed_map]
    · simp only [right, Keygen.serve, hC.params, hp]
      rw [hC.length, count_eq hC, if_pos (by exact h.2)]
      simp only [map_eq_pure_bind]
      rw [serve_bind', LawfulMonad.bind_assoc]
      simp only [φ, mine, decide_eq_true_eq, hC.params, hp]; rfl
    · have k := hC.pid; rw [Option.mem_def.1 a, hp] at k; split_ifs at k; exact Option.some.inj k
  obtain ⟨y, hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  by_cases n : (made g t.2 m i (at' g (.description p)) mine x).1 ∈ t.2.watched
  · exact .inr (.inl (won_stays _ _ (by simpa [made] using n) y hy'))
  rw [wr_fixed (wr_after f (b := (made g t.2 m i _ mine x).2) _ ⟨hC.lost, by simpa [made] using n⟩ ⟨i, x, _, update_self .., rfl, rfl, rfl⟩ rfl ?_)] at hy'
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy'
    exact .inr (.inr ⟨rfl, corr_start f hI hC hp decide_eq_true_iff hE n⟩)
  · split_ifs with a
    · exact ⟨if_pos a, (of_decide_eq_true a).1⟩
    · intro k
      have k : (places S.1.2.past)[r]? = some m := hC.mine.1.symm.trans (hC.mine.2.symm.trans ((if_neg a).symm.trans k))
      exact (places_lt (List.mem_of_getElem? k)).ne' len
end Rime.BoundSessions.Keygen.Shell.Pl
