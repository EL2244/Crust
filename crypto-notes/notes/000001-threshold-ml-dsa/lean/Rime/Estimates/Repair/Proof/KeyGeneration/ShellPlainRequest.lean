import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainCert
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainLaw
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainStar
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Pl
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S S' F : Kept T} {t : Right T}
theorem calm_key (b : Box' T) (a j) : NoDraw (keyOf C' 0 b a j).run := by
  simp only [keyOf, hidAt_zero, seedsOf, dealOf, drawOf, must, got, up, base, cell, Stem.plain, Nat.reduceLeDiff, if_false]
  repeat' first
    | trivial | exact noDraw_call _ | refine noDraw_optionBind ?_ fun _ => ?_ | refine noDraw_bind ?_ fun _ => ?_
    | refine noDraw_optionMapM fun _ => ?_ | split
theorem calm_must (P : Prop) : NoDraw (must (T := T) P).run := by unfold must; split <;> trivial
theorem common_comm (a j : Party G) : common a j = common j a := by
  simp only [common, held, List.filter_filter]; congr 1; funext C; simp only [Bool.and_comm]
theorem mem_common {a j : Party G} {C : PieceSet G} (h : C ∈ common a j) : a ∉ C.1 ∧ j ∉ C.1 := by
  have := List.mem_filter.1 h; have := List.mem_filter.1 this.1; simp_all
theorem seen_of (f : Fit T C' ld w) (hC : Corr g C' ld r S t) {R} (hR : R ∈ t.1.run) (hn : R.named) {x} (hg : t.2.group = some x) :
    ∃ c, t.2.seen = some (c, x.rho, x.sid, g (.inl (.a x.rho))) := by
  obtain ⟨_, _, _, y⟩ := hC.run R hR
  have k := y.named; rw [if_pos hn] at k
  obtain ⟨gid, V, P, k1, k2, -⟩ := k
  obtain rfl : x = _ := Option.some.inj (hg.symm.trans k2)
  obtain ⟨b, s⟩ := k1 _ f.honest
  obtain ⟨_, _, _, u⟩ := y.sealed _ _ _ _ _ s
  exact (y.four _ _ _ _ _ _ _ f.honest u).2.2.2.2.1
theorem settled_of (hI : Inv g S) (hC : Corr g C' ld r S t) {R} (hR : R ∈ t.1.run) (hs : t.2.seen.isSome) :
    Hop.eval g (settled t.2).run = some () := by
  obtain ⟨_, _, _, y⟩ := hC.run R hR
  simp only [settled, eval_must]
  refine if_pos ⟨hs, R.ms, y.star, fun a ha => ?_⟩
  obtain ⟨q, k, -⟩ := Option.map_eq_some_iff.1 (y.seat a ha)
  obtain ⟨i, x, -, m, -⟩ := made_of hI hC k
  rw [m]; rfl
theorem under_same (gid : Dig) (i : Party G) (x : List (Note G)) (l) :
    under (x.map (gid, i, ·) ++ l) gid = x.map (i, ·) ++ under l gid := by simp [under, List.filter_map, comp_def]
theorem under_other {gid gid' : Dig} (h : gid' ≠ gid) (i : Party G) (x : List (Note G)) (l) :
    under (x.map (gid', i, ·) ++ l) gid = under l gid := by simp [under, List.filter_map, comp_def, h]
theorem room_under (l : List (Dig × Party G × Note G)) (gid : Dig) : let r := room ((under l gid).map (gid, ·)) gid
    { r with offer := (room l gid).offer && r.offer } = room l gid := by
  have u : under ((under l gid).map (gid, ·)) gid = under l gid := by simp [under, List.filter_map, comp_def]
  simp only [room, u, Room.mk.injEq, and_true, Bool.and_eq_left_iff_imp, decide_eq_true_eq]
  refine lt_of_le_of_lt ?_
  simp only [under, List.countP_map, List.countP_filter]
  exact List.countP_mono_left fun x _ => by simp +contextual
theorem serves_eq (f : Fit T C' ld w) (hI : Inv g S) (hC : Corr g C' ld r S t) {R i h k c rho sid A} (hR : R ∈ t.1.run)
    (hs : t.2.seen = some (c, rho, sid, A)) (s : Shared g C' S R t.2 sid i h) (hk : ∀ j, ¬ Honest j → k j = h.pairKeys j) (x : Ask G T.P) :
    fixed g (serves C' 0 t.2 i k x) = fixed g ((h.answer x).via base) := by
  have sd : h.seed = seedOf g C' S R t.2 i := funext s.2.2.2.1
  rcases x with _ | _ | u | ⟨j, u⟩
  · rfl
  · rfl
  · have n : NoDraw (ownF C' 0 t.2 i u).run := noDraw_optionBind (calm_key ..) fun _ => trivial
    simp only [serves]; rw [fixed_map, fixed_eval g n, PMF.pure_map]
    simp only [ownF, Nat.reduceLeDiff, if_false, eval_optionMap, key_of f hI hC hR hs, Held.answer, s.2.2.2.2.1, sd, Option.map_some,
      Option.getD_some]; rw [sd]; rfl
  · by_cases hj : Honest j
    · have n : NoDraw (bothF C' 0 t.2 (min i j) (max i j) u).run :=
        noDraw_optionBind (calm_must _) fun _ => noDraw_optionBind (calm_key ..) fun _ => trivial
      simp only [serves, if_pos hj]; rw [fixed_map, fixed_eval g n, PMF.pure_map]
      refine congrArg PMF.pure ?_
      by_cases e : j = i
      · subst e
        simp [bothF, s.2.2.2.2.2.1, Held.answer]
      have k := s.2.2.2.2.2.2 j hj e
      have ne : min i j ≠ max i j := by
        rcases le_total i j with l | l
        · rw [min_eq_left l, max_eq_right l]; exact Ne.symm e
        · rw [min_eq_right l, max_eq_left l]; exact e
      have key : Hop.eval g (keyOf C' 0 t.2 (min i j) (max i j)).run = some (h.pairKeys j) := by
        rw [key_of f hI hC hR hs, k, sd]
        rcases le_total i j with l | l
        · rw [min_eq_left l, max_eq_right l]
        · rw [min_eq_right l, max_eq_left l, Finset.pair_comm, common_comm]
          congr 3
          refine List.map_congr_left fun C hc => ?_
          obtain ⟨h1, h2⟩ := mem_common hc
          simp only [seedOf, if_neg h1, if_neg h2]
      simp only [bothF, eval_optionBind, eval_must, if_pos (And.intro f.pairs ne), Option.bind_some, Nat.reduceLeDiff, if_false,
        eval_optionMap, key, Option.map_some, Option.getD_some]
    · simp only [serves, if_neg hj, hk j hj]; rfl
theorem request (hk : Keeps) : Steps fun x _ _ => x matches .request .. := by
  intro G T C' ld w g r x S t f _ hx hI hC
  rcases x with _ | _ | _ | _ | _ | ⟨n, l, x⟩ | _ | _ | _ <;> try cases hx
  have sb := serve_bare (x := .request n l x) hC.fresh (by simp [Call.isOra]) rfl
  cases a : S.1.1.signers[n]? with
  | none =>
    have b : t.1.signers[n]? = none := by rw [List.getElem?_eq_none_iff] at a ⊢; exact hC.signers.1 ▸ a
    refine couple hk f hI (by simp [Call.isOra]) (.pure ()) (fun _ => (none, S.1)) (fun _ => (none, t)) ?_ ?_
      fun _ _ y _ e _ hE => .inr (.inr ⟨congrArg Prod.fst e, ?_⟩)
    · rw [sb, PMF.pure_map]; simp only [work', answer₁, Still.answer, a]; rfl
    · rw [PMF.pure_map]; simp only [right, Keygen.serve, b]; rfl
    · obtain ⟨u, s, l⟩ := y
      obtain rfl : s = _ := congrArg Prod.snd e
      exact corr_quiet hC f hE rfl rfl hC.fresh (by rw [← hC.away]) rfl rfl rfl rfl (fun _ => .inl) (fun _ => .inl) fun _ => .inl
  | some z =>
    have lt := (List.getElem?_eq_some_iff.1 a).1
    obtain ⟨y, b⟩ : ∃ y, t.1.signers[n]? = some y := ⟨_, List.getElem?_eq_getElem (hC.signers.1 ▸ lt)⟩
    have s := hC.signers.2 n z y a b
    let p := T.step z.1 z.2.toShare (room S.1.1.log z.1.gid) x (S.1.1.links (n, l))
    let μ := fixed g (p.via fun x => (z.2.answer x).via base)
    let A (o : Option (T.Rep x) × T.Link × List (Note G)) : Option (T.Rep x) × Now T := (o.1, { S.1.1 with
      links := update S.1.1.links (n, l) o.2.1, log := o.2.2.map (z.1.gid, z.2.i, ·) ++ S.1.1.log }, S.1.2)
    have ha : fixed g ((serve (.request n l x) S.1).via signer) = μ.map A := by
      rw [sb]; simp only [work', answer₁, Still.answer, a, Hop.via_map, low_signer, fixed_map, PMF.map_comp, via_via]
      congr 1; exact fixed_via g _ fun x => by cases x <;> rfl
    have logs (o) : ∀ x ∈ (A o).2.1.log, ∃ y ∈ S.1.1.signers, y.1.gid = x.1 := fun x hx => (List.mem_append.1 hx).elim
      (fun k => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 k; exact ⟨z, List.mem_of_getElem? a, rfl⟩) (hC.logs x)
    have ne {m k} (h : S.1.1.signers.length ≤ m) : (m, k) ≠ (n, l) := fun e => by cases e; omega
    rcases y with y | ⟨gid, i⟩
    · obtain ⟨rfl, s1, s2⟩ := s
      refine couple hk f hI (by simp [Call.isOra]) μ A (fun o => (o.1, { t.1 with
        links := update t.1.links (n, l) o.2.1, log := o.2.2.map (z.1.gid, z.2.i, ·) ++ t.1.log }, t.2)) ha ?_ fun o _ y _ e _ hE => ?_
      · simp only [right, Keygen.serve, b, ← Hop.via_map, serve_pub, hC.log, s1]
        simp only [Hop.via_map, via_via, fixed_map, PMF.map_comp]; rfl
      obtain ⟨u, s, lg⟩ := y
      obtain rfl : s = _ := congrArg Prod.snd e
      by_cases d : Dead g r S
      · exact .inl (dead_mono d hE)
      refine .inr (.inr ⟨congrArg Prod.fst e, corr_frame hC f hE rfl rfl hC.fresh rfl (by simp only [A, hC.vk, hC.params, hC.away, hC.log])
        rfl rfl ((t.1.run.map (·.named)).getD false) (by cases t.1.run <;> rfl) (fun _ => .inl) (fun _ => .inl) (fun _ => .inl)
        ⟨hC.signers.1, fun m x y c d => ?_⟩ (fun m k h => ?_) (logs o) (fun R c => ?_) fun c => ⟨(hC.plain c).1.group, (hC.plain c).1.log, (hC.plain c).1.links⟩⟩)
      · have s := hC.signers.2 m x y c d
        rcases y with y | ⟨gid, i⟩
        · exact ⟨s.1, fun k => by simp only [A, update_apply, s.2.1 k], later_mono s.2.2 hE⟩
        · refine ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, fun k => ?_⟩
          have : (m, k) ≠ (n, l) := fun e => by cases e; rw [b] at d; cases d
          simp only [A, update_of_ne this]; exact s.2.2.2.2.2 k
      · simp only [A, update_of_ne (ne h)]; exact hC.links m k h
      · obtain ⟨_, _, _, y⟩ := hC.run R c
        have k := y.named
        rw [Option.mem_def.1 c]
        show if R.named then _ else _
        split_ifs at k ⊢ with c'
        · obtain ⟨gid, V, P, k1, k2, k3⟩ := k
          obtain ⟨F, e1, e2, e3⟩ := live d
          obtain ⟨-, ms, gid', e4⟩ := fine_cert e3 (run_lt hI hC c)
          exact ⟨gid, V, P, k1, k2, by
            rw [k3]; exact (under_other (s2 F ms gid e1 e2 e3 (run_lt hI hC c) (cert_of y e1 e2 e3 (run_lt hI hC c) e4
              fun j a => ⟨V, P, k1 j a⟩)) ..).symm⟩
        · exact k
    · obtain ⟨s1, rfl, s3, s4, ⟨R, s5, s6, s7, -⟩, s8⟩ := s
      obtain ⟨_, _, _, y⟩ := hC.run R s5
      have k := y.named; rw [if_pos s6] at k
      obtain ⟨gid, V, P, k1, k2, k3⟩ := k
      obtain rfl : gid = z.1.gid := by rw [s1] at k2; rw [Option.some.inj k2]
      obtain ⟨k, s9, s10⟩ := s7.2.2.1
      obtain ⟨c, hs⟩ := seen_of f hC s5 s6 s1
      refine couple hk f hI (by simp [Call.isOra]) μ A (fun o => (o.1, { t.1 with log := o.2.2.map (z.1.gid, i, ·) ++ t.1.log },
        { t.2 with links := update t.2.links (i, n, l) o.2.1, log := o.2.2.map (i, ·) ++ t.2.log })) ha ?_ fun o _ y _ e _ hE => ?_
      · have e : fixed g (act C' ld 0 t.2 (.request i (n, l) (room t.1.log z.1.gid).offer x)).run = μ.map fun o => some ((o.1, o.2.2),
            { t.2 with links := update t.2.links (i, n, l) o.2.1, log := o.2.2.map (i, ·) ++ t.2.log }) := by
          simp only [act]
          rw [fixed_then (p := got _) trivial s1, fixed_then (p := got _) trivial s9]
          simp only []
          rw [fixed_then (calm_must _) ((eval_must g _).trans (if_pos s3)),
            fixed_then (p := settled t.2) (by unfold settled; exact calm_must _) (settled_of hI hC s5 (by rw [hs]; rfl)), k3, hC.log, room_under, s8]
          refine (fixed_bind g _ _).trans ?_
          refine (congrArg (PMF.bind · _) ((fixed_map g _ _).trans (congrArg _ (fixed_via g _ (serves_eq f hI hC s5 hs s7 s10))))).trans ?_
          rw [PMF.bind_map, ← s4, ← s7.2.1]; rfl
        have : right C' ld r (.request n l x) t = (fun o : Option (Option (T.Rep x) × List (Note G)) × Box' T => (o.1.bind (·.1),
            { t.1 with log := ((o.1.map (·.2)).getD []).map (z.1.gid, i, ·) ++ t.1.log }, o.2)) <$>
            refuse C' ld 0 t.2 (.request i (n, l) (room t.1.log z.1.gid).offer x) := by
          simp only [right, Keygen.serve, b]
          show _ <$> ((refuse C' ld 0 t.2 _) >>= _) = _
          simp only [map_eq_pure_bind, LawfulMonad.bind_assoc]; rfl
        rw [this, refuse, if_neg (by simp [hC.lost, hC.won]), fixed_map, fixed_map, e, PMF.map_comp, PMF.map_comp]; rfl
      obtain ⟨u, s, lg⟩ := y
      obtain rfl : s = _ := congrArg Prod.snd e
      refine .inr (.inr ⟨congrArg Prod.fst e, corr_frame hC f hE rfl rfl hC.fresh rfl (by simp only [A, hC.vk, hC.params, hC.away, hC.log, s4])
        rfl rfl true (by rw [Option.mem_def.1 s5]; simp [← s6]) (fun _ => .inl) (fun _ => .inl) (fun _ => .inl)
        ⟨hC.signers.1, fun m x y c d => ?_⟩ (fun m k h => ?_) (logs o) (fun R' c => ?_) fun c => by simp [c] at s5⟩)
      · have s := hC.signers.2 m x y c d
        rcases y with y | ⟨gid, j⟩
        · refine ⟨s.1, fun k => ?_, later_mono s.2.2 hE⟩
          have : (m, k) ≠ (n, l) := fun e => by cases e; rw [b] at d; cases d
          simp only [A, update_of_ne this]; exact s.2.1 k
        · refine ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, fun k => ?_⟩
          by_cases e : (m, k) = (n, l)
          · cases e; rw [b] at d; cases d; simp only [A, update_self]
          · simp only [A]; rw [update_of_ne e, update_of_ne fun h => e (congrArg Prod.snd h)]; exact s.2.2.2.2.2 k
      · simp only [A, update_of_ne (ne h)]
        exact ⟨(hC.links m k h).1, (hC.links m k h).2.1, fun j => by rw [update_of_ne fun e => ne h (congrArg Prod.snd e)]; exact (hC.links m k h).2.2 j⟩
      · obtain rfl : R' = R := Option.mem_unique c s5
        exact ⟨_, V, P, k1, k2, by simp only [A, under_same, k3, s4]⟩
end Rime.Estimates.Repair.Still.Keygen.Shell.Pl
