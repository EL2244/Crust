import RimeCapped.Keygen.Proof.ShellPlainLaw
import RimeCapped.Keygen.Proof.ShellPlainStar
open Common.Hop
noncomputable section
namespace RimeCapped.Keygen.Hops.Shell.Pl
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S S' F : Kept T} {t : Right T}
theorem calm_key (b : Box' T) (a) : NoDraw (keyOf 0 b a).run := by
  simp only [keyOf, rootOf, dealOf, drawOf, starOf, must, got, up, base, cell, Nat.reduceLeDiff, if_false]
  repeat' first
    | trivial | exact noDraw_call _ | refine noDraw_optionBind ?_ fun _ => ?_ | refine noDraw_bind ?_ fun _ => ?_ | split
theorem calm_pair (b : Box' T) (a j) : NoDraw (pairKeyOf 0 b a j).run := by
  simp only [pairKeyOf, pairOf, got, up, base, Nat.reduceLeDiff, if_false]
  repeat' first | trivial | exact noDraw_call _ | refine noDraw_optionBind ?_ fun _ => ?_
theorem under_same (gid : Dig) (i : Party G) (x : T.Record) (l) : under (update l (gid, i) x) gid = update (under l gid) i x := by
  funext j; simp only [under, update_apply, Prod.mk.injEq, true_and]
theorem under_other {gid gid' : Dig} (h : gid' ≠ gid) (i : Party G) (x : T.Record) (l) :
    under (update l (gid', i) x) gid = under l gid := by
  funext j; exact update_of_ne (fun e => h (congrArg Prod.fst e).symm) ..
theorem dead_le (hk : Keeps) (f : Fit T C' ld w) (hI : Inv g S) (d : Dead g r S) (x : Call T)
    (F : x.Reply × Kept T → ENNReal) (F' : x.Reply × Right T → ENNReal) (hF : ∀ y y', Inv g y.2 → Tie g C' ld r y y' → F y ≤ F' y') :
    avg (fixed g (left x S)) F ≤ avg (fixed g (right C' ld r x t)) F' := by
  calc _ ≤ avg (fixed g (left x S)) fun _ => ⨅ y', F' y' := avg_le_avg fun y hy => le_iInf fun y' =>
        have k := (hk G T C' ld w g f).2.1 x S hI y hy
        hF _ _ k.1 (.inl (dead_mono d k.2))
    _ = avg (fixed g (right C' ld r x t)) fun _ => ⨅ y', F' y' := by rw [avg_const, avg_const]
    _ ≤ _ := avg_le_avg fun y _ => iInf_le _ y
theorem serves_eq (hI : Inv g S) (hC : Corr g C' ld r S t) {R i h k} (hR : R ∈ t.1.run) (hi : Honest i)
    (s : Shared g (rsOf S.1 (R.ms i)) t.2 i h) (hk : ∀ j, ¬ Honest j → k j = h.pairKeys j) (x : Ask G T.P) :
    fixed g (serves 0 t.2 i k x) = fixed g ((h.answer x).via base) := by
  obtain ⟨_, _, _, y⟩ := hC.run R hR
  rcases x with _ | _ | u | ⟨j, u⟩
  · rfl
  · rfl
  · have n : NoDraw (ownF 0 t.2 i u).run := noDraw_optionBind (calm_key ..) fun _ => trivial
    simp only [serves]; rw [fixed_map, fixed_eval g n, PMF.pure_map]
    simp only [ownF, Nat.reduceLeDiff, if_false, eval_optionMap, key_of hI hC hR hi, ← s.2.2.1]; rfl
  · by_cases hj : Honest j
    · have n : NoDraw (bothF 0 t.2 (min i j) (max i j) u).run :=
        noDraw_optionBind (by unfold must; split <;> trivial) fun _ => noDraw_optionBind (calm_pair ..) fun _ => trivial
      simp only [serves, if_pos hj]; rw [fixed_map, fixed_eval g n, PMF.pure_map]
      have k := s.2.2.2 j hj
      refine congrArg PMF.pure ?_
      split_ifs at k with c
      · obtain ⟨⟨ct, key, V⟩, a, b⟩ := k
        simp [bothF, c.1, pairKeyOf, pairOf, Option.mem_def.1 a, b, at']; rfl
      · rw [k]
        by_cases p : G.pairs
        · obtain rfl : j = i := by simpa [p] using c
          simp [bothF, p, pairKeyOf, y.self]
        · simp [bothF, p]
    · simp only [serves, if_neg hj, hk j hj]; rfl
theorem request (hk : Keeps) : Steps fun x _ _ => x matches .request .. := by
  intro G T C' ld w g r x S t f _ hx hI hC
  rcases x with _ | _ | _ | _ | _ | ⟨n, x⟩ | _ <;> try cases hx
  by_cases d : Dead g r S
  · exact dead_le hk f hI d _
  have sb := serve_bare (x := .request n x) hC.fresh (by simp [Call.isOra]) rfl
  cases a : S.1.1.signers[n]? with
  | none =>
    have b : t.1.signers[n]? = none := by rw [List.getElem?_eq_none_iff] at a ⊢; exact hC.signers.1 ▸ a
    refine couple hk f hI (by simp [Call.isOra]) (.pure ()) (fun _ => (none, S.1)) (fun _ => (none, t)) ?_ ?_
      fun _ _ y _ e _ hE => .inr (.inr ⟨congrArg Prod.fst e, ?_⟩)
    · rw [sb, PMF.pure_map]; simp only [work', answer₁, Keygen.answer, a]; rfl
    · rw [PMF.pure_map]; simp only [right, Hops.serve, b]; rfl
    · obtain ⟨u, s, l⟩ := y
      obtain rfl : s = _ := congrArg Prod.snd e
      exact corr_quiet hC f hE rfl rfl hC.fresh (by rw [← hC.away]) rfl rfl rfl rfl (fun _ => .inl) (fun _ => .inl) fun _ => .inl
  | some z =>
    have lt := (List.getElem?_eq_some_iff.1 a).1
    obtain ⟨y, b⟩ : ∃ y, t.1.signers[n]? = some y := ⟨_, List.getElem?_eq_getElem (hC.signers.1 ▸ lt)⟩
    have s := hC.signers.2 n z y a b
    let p := T.step z.1 z.2.toShare x (S.1.1.records (z.1.gid, z.2.i))
    let μ := fixed g (p.via fun x => (z.2.answer x).via base)
    let A (o : T.Rep x × T.Record) : Option (T.Rep x) × Now T := (some o.1, { S.1.1 with
      records := update S.1.1.records (z.1.gid, z.2.i) o.2 }, S.1.2)
    have ha : fixed g ((serve (.request n x) S.1).via signer) = μ.map A := by
      rw [sb]; simp only [work', answer₁, Keygen.answer, a, Hop.via_map, low_signer, fixed_map, PMF.map_comp, via_via]
      congr 1; exact fixed_via g _ fun x => by cases x <;> rfl
    have logs (o) : ∀ d, (∀ y ∈ S.1.1.signers, y.1.gid ≠ d) → under (A o).2.1.records d = fun _ => T.empty := fun d h =>
      (under_other (h z (List.mem_of_getElem? a)) ..).trans (hC.logs d h)
    rcases y with y | ⟨gid, i⟩
    · obtain ⟨rfl, s2⟩ := s
      have far : ∀ y ∈ t.2.group, y.gid ≠ z.1.gid := fun v hv => by
        cases c : t.1.run with
        | none => rw [(hC.plain c).1.group] at hv; cases hv
        | some R =>
          obtain ⟨_, _, _, y⟩ := hC.run R c
          have k := y.named
          split_ifs at k with c'
          · obtain ⟨gid, V, P, k1, k2, -⟩ := k
            obtain ⟨F, e1, e2, e3⟩ := live d
            obtain ⟨-, ms, gid', e4⟩ := fine_cert e3 (run_lt hI hC c)
            rw [Option.mem_unique hv k2]
            exact (s2 F ms gid e1 e2 e3 (run_lt hI hC c) (cert_of y e1 e2 e3 (run_lt hI hC c) e4 fun j a => ⟨V, P, k1 j a⟩)).symm
          · rw [k.1] at hv; cases hv
      have s1 : t.1.records (z.1.gid, z.2.i) = S.1.1.records (z.1.gid, z.2.i) := congrFun (hC.log _ far) _
      refine couple hk f hI (by simp [Call.isOra]) μ A (fun o => (some o.1, { t.1 with
        records := update t.1.records (z.1.gid, z.2.i) o.2 }, t.2)) ha ?_ fun o _ y _ e _ hE => ?_
      · simp only [right, Hops.serve, b, ← Hop.via_map, serve_pub, s1]
        simp only [Hop.via_map, via_via, fixed_map, PMF.map_comp]; rfl
      obtain ⟨u, s, lg⟩ := y
      obtain rfl : s = _ := congrArg Prod.snd e
      refine .inr (.inr ⟨congrArg Prod.fst e, corr_frame hC f hE rfl rfl hC.fresh rfl (by simp only [A, hC.vk, hC.params, hC.away])
        (fun k h => ?_) rfl rfl ((t.1.run.map (·.named)).getD false) (by cases t.1.run <;> rfl) (fun _ => .inl) (fun _ => .inl) (fun _ => .inl)
        ⟨hC.signers.1, fun m x y c d => signs_frame (hC.signers.2 m x y c d) hE rfl rfl (fun R a b => ⟨R, a, b, rfl⟩) fun _ a => a⟩
        (logs o) (fun R c => ?_) fun c => ⟨(hC.plain c).1.group, (hC.plain c).1.records⟩⟩)
      · by_cases e : z.1.gid = k
        · subst e; simp only [A, under_same, hC.log _ h]
        · simp only [A, under_other e, hC.log _ h]
      · obtain ⟨_, _, _, y⟩ := hC.run R c
        have k := y.named
        rw [Option.mem_def.1 c]
        show if R.named then _ else _
        split_ifs at k ⊢ with c'
        · obtain ⟨gid, V, P, k1, k2, k3⟩ := k
          exact ⟨gid, V, P, k1, k2, by rw [k3]; exact (under_other (far _ k2).symm ..).symm⟩
        · exact k
    · obtain ⟨s1, rfl, s3, s4, R, s5, s6, s7⟩ := s
      obtain ⟨_, _, _, y⟩ := hC.run R s5
      have k := y.named; rw [if_pos s6] at k
      obtain ⟨gid, V, P, k1, k2, k3⟩ := k
      obtain rfl : gid = z.1.gid := by rw [s1] at k2; rw [Option.some.inj k2]
      obtain ⟨k, s9, s10⟩ := s7.2.1
      refine couple hk f hI (by simp [Call.isOra]) μ A (fun o => (some o.1, t.1,
        { t.2 with records := update t.2.records i o.2 })) ha ?_ fun o _ y _ e _ hE => ?_
      · have e : fixed g (act C' ld 0 t.2 (.request i x)).run = μ.map fun o => some (o.1,
            { t.2 with records := update t.2.records i o.2 }) := by
          simp only [act]
          rw [fixed_then (p := got _) trivial s1, fixed_then (p := got _) trivial s9]
          simp only []
          rw [fixed_then (calm_key ..) (key_of hI hC s5 s3), ← s7.2.2.1]
          refine (fixed_bind g _ _).trans ?_
          refine (congrArg (PMF.bind · _) ((fixed_map g _ _).trans (congrArg _ (fixed_via g _ (serves_eq hI hC s5 s3 s7 s10))))).trans ?_
          rw [PMF.bind_map, congrFun k3 i, ← s4]; rfl
        have : right C' ld r (.request n x) t = (fun o : Option (T.Rep x) × Box' T => (o.1, t.1, o.2)) <$>
            refuse C' ld 0 t.2 (.request i x) := by
          simp only [right, Hops.serve, b]
          show _ <$> ((refuse C' ld 0 t.2 _) >>= _) = _
          simp only [map_eq_pure_bind, LawfulMonad.bind_assoc]; rfl
        rw [this, refuse, if_neg (by simp [hC.lost, hC.won]), fixed_map, fixed_map, e, PMF.map_comp, PMF.map_comp]; rfl
      obtain ⟨u, s, lg⟩ := y
      obtain rfl : s = _ := congrArg Prod.snd e
      refine .inr (.inr ⟨congrArg Prod.fst e, corr_frame hC f hE rfl rfl hC.fresh rfl (by simp only [A, hC.vk, hC.params, hC.away])
        (fun k h => (hC.log k h).trans (under_other (h _ s1) ..).symm)
        rfl rfl true (by rw [Option.mem_def.1 s5]; simp [← s6]) (fun _ => .inl) (fun _ => .inl) (fun _ => .inl)
        ⟨hC.signers.1, fun m x y c d => signs_frame (hC.signers.2 m x y c d) hE rfl rfl (fun R a b => ⟨R, a, b, rfl⟩) fun _ a => a⟩
        (logs o) (fun R' c => ?_) fun c => by simp [c] at s5⟩)
      obtain rfl : R' = R := Option.mem_unique c s5
      exact ⟨_, V, P, k1, k2, by simp only [A, under_same, k3, s4]⟩
end RimeCapped.Keygen.Hops.Shell.Pl
