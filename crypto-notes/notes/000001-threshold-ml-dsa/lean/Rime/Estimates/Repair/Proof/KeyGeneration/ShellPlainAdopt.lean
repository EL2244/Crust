import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainOffer
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.Pl
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shell.On
open scoped ENNReal
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld q : Party G} {r w : ℕ}
  {S S' F : Kept T} {t : Right T} {p : Description G} {x : RecoveryData G}
theorem adopt (hk : Keeps) : Steps fun x _ _ => x matches .adopt .. := by
  intro G T C' ld w g r x S t f _ hx hI hC
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | ⟨x, q, l⟩ <;> try cases hx
  cases n : spotted g S.1 (.adopt x q l) with
  | some y => exact tie_one hk f hI (by simp) (left_spot g (by simp [Call.isOra]) hC.fresh n) fun _ _ d => (d (dead_forged rfl)).elim
  | none =>
  have ha := left_hands g (by simp [Call.isOra]) hC.fresh n
  by_cases h : S.1.1.description = none ∨ ¬ (Honest q ∧ l.length ≤ G.n * G.width)
  · rw [hands_unadopted h] at ha
    refine tie_one hk f hI (by simp) ha fun _ hE _ => ?_
    have : Keygen.serve C' ld r (.adopt x q l) t.1 = pure ((false, [], []), t.1) := by
      simp only [Keygen.serve, hC.params]; split
      · rw [if_neg (h.resolve_left (by simp [*]))]
      · rfl
    rw [eval_right, this]
    exact ⟨rfl, corr_quiet hC f hE rfl rfl hC.fresh (by rw [← hC.away]; rfl) rfl rfl rfl rfl (fun _ => .inl) (fun _ => .inl) fun _ => .inl⟩
  push_neg at h
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 h.1
  obtain ⟨nd, hh, hc, hi⟩ := hands_adopted g hp h.2.1 h.2.2 x
  rw [fixed_hands g nd] at ha
  generalize hL : logOf g (asked g (hands (.adopt x q l) S.1)) ++ looked g S (.adopt x q l) = L at ha
  rw [hh] at ha
  refine tie_one hk f hI (by simp) ha fun hI' hE d => ?_
  obtain ⟨F, e1, e2, e3⟩ := live d
  have o : Open t.2 := ⟨hC.lost, hC.won⟩
  have ck := (run_text (g := g) (C' := C') (ld := ld) (i := q) (m := 0) (pub_check p x) G.W.h · |>.trans (by rw [eval_check]))
  have tp := hC.params.trans hp
  rw [eval_right]; simp only [Keygen.serve, tp, if_pos h.2, run_map, Keygen.adopt]
  by_cases c : Checks (reads g G.W.h) p x
  swap
  · simp only [if_neg c, eval_check, Option.elim_none] at ck hE ⊢
    rw [run_stop g C' ld (ck _)]
    exact ⟨rfl, corr_quiet hC f hE rfl rfl hC.fresh (by rw [← hC.away]; rfl) rfl rfl rfl rfl (fun _ => .inl) (fun _ => .inl) fun _ => .inl⟩
  simp only [if_pos c, eval_check, Option.elim_some] at ck hE e1 d ⊢
  have e0 := ext_trans hE e1
  have hd : Held' g S p x := fun j => certified_adopt hI hp (fun _ a => e1.log (hL ▸ List.mem_append_right _ a)) e3.1 n c
  have lk {m} (k : S.1.1.signers.length ≤ m) l := hC.links m l k
  have lg (a) : ∀ z ∈ S.1.1.log, ∃ y ∈ S.1.1.signers ++ a, y.1.gid = z.1 := fun z b =>
    (hC.logs z b).imp fun _ y => ⟨List.mem_append_left _ y.1, y.2⟩
  rw [run_then g C' ld (ck _)]
  by_cases k : ∃ R ∈ t.1.run, ∃ j V P b, R.sealed j = some (gidOf (plainly g) p x.view x.publicValues, V, P, b)
  · obtain ⟨R, hR, j, V, P, b, s⟩ := k
    obtain ⟨k1, k2, k3⟩ := run_claim f hI hC hp e0 e2 e3 hd hR s
    have all := all_sealed hI hC hp (apart_sub e3.1 e0.log) hd hR s
    obtain ⟨_, _, _, y⟩ := hC.run R hR
    have dS : ¬ Dead g r S := fun c => d (dead_mono c hE)
    have hsa (j) (hj : Honest j) : ∃ b, R.sealed j = some ((groupOf (reads g G.W.h) p x).gid, x.view, x.publicValues, b) := ⟨_, all j hj⟩
    have has {v} (hv : v ∈ l.filterMap (S.1.1.value (groupOf (reads g G.W.h) p x).gid)) : Has g F.2 (.pieceKey v.2 x.publicValues.sid v.1) := by
      have s1 : asked g ((tested (T := T) x.publicValues (l.filterMap (S.1.1.value (groupOf (reads g G.W.h) p x).gid))).run.via (Keygen.priv G.W.h)) ⊆
          asked g ((install (T := T) q x.publicValues (l.filterMap (S.1.1.value (groupOf (reads g G.W.h) p x).gid))).via (Keygen.priv G.W.h)) := by
        intro w hw; unfold install; rw [Hop.via_bind, asked_bind]; exact List.mem_append_right _ hw
      have s2 := List.Subset.trans s1 (hi _ (by rw [eval_check, if_pos c]))
      refine (has_of (i := G.W.h) (fun z hz => hL ▸ List.mem_append_left _ (logOf_mono (g := g) s2 hz)) ?_ rfl).mono e1.log
      have ev := eval_tested (g := g) G.W.h x.publicValues (l.filterMap (S.1.1.value (groupOf (reads g G.W.h) p x).gid))
      unfold tested at ev ⊢
      refine asked_mapM (reads g G.W.h) (by rw [ev]; rfl) hv ?_
      simp [seedId]
    have st (v) (hv : v ∈ l.filterMap (S.1.1.value (groupOf (reads g G.W.h) p x).gid)) (ht : testOf (plainly g) x.publicValues v = true)
        (a) (ha : Honest a) (hCa : v.1 ∈ held a) : v.2 = seedOf g C' S R t.2 a v.1 := by
      obtain ⟨h1, h2⟩ := run_seed hI hC hp hR ha (all a ha) hCa
      have e : (at' g (.pieceKey v.2 x.publicValues.sid v.1)).2 = (at' g (.pieceKey (seedOf g C' S R t.2 a v.1) x.publicValues.sid v.1)).2 := by
        have := of_decide_eq_true ht; rw [h2] at this; exact (Option.some.inj this).symm
      exact (Has.seed e3.1 (has hv) (h1.mono e0.log) e).1
    have hm (o) (_ : o ∈ l) := meets_eq f hI hC hp hR hsa dS o fun v e t' a ha hCa =>
      st v (List.mem_filterMap.2 ⟨o, ‹_›, e⟩) t' a ha hCa
    obtain ⟨hq, ei, sh⟩ := install_run hI hC hR h.2.1 (all q h.2.1) (l := l.filterMap (S.1.1.value (groupOf (reads g G.W.h) p x).gid))
      fun v a b c => st v a b q h.2.1 c
    rw [ei] at hE ⊢
    rw [run_then g C' ld (by exact k1)]
    dsimp only
    rw [run_then g C' ld (run_mapM (v := meetsOf (plainly g) t.1 x.publicValues) fun o _ => run_meets ..), run_wpure]
    have hv1 (y : Offer G) (v) (e : S.1.1.value (groupOf (reads g G.W.h) p x).gid y = some v) : v.1 = y.1 := by
      rcases y with ⟨C, w | ⟨n, d'⟩⟩
      · cases e; rfl
      · simp only [State.value] at e; obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
    have mlist := lists_eq (S.1.1.value (groupOf (reads g G.W.h) p x).gid) (testOf (plainly g) x.publicValues) (meetsOf (plainly g) t.1 x.publicValues) l hm
    have ca : (∀ C ∈ held q, ∃ z ∈ l.zip (l.map (meetsOf (plainly g) t.1 x.publicValues)), z.1.1 = C ∧ z.2 = some true) ↔
        ∀ C ∈ held q, ∃ v ∈ (l.filterMap (S.1.1.value (groupOf (reads g G.W.h) p x).gid)).filter (testOf (plainly g) x.publicValues), v.1 = C :=
      forall₂_congr fun C _ => found_iff _ (·.1) hv1 _ _ l hm C
    by_cases c2 : ∀ C ∈ held q, ∃ v ∈ (l.filterMap (S.1.1.value (groupOf (reads g G.W.h) p x).gid)).filter (testOf (plainly g) x.publicValues), v.1 = C
    · simp only [if_pos c2, decide_eq_true (ca.2 c2), if_true, ↓reduceIte, Option.isSome_some, Option.toList_some, List.map_cons,
        List.map_nil] at hE ⊢
      refine ⟨by simp [mlist], corr_frame hC f hE rfl rfl hC.fresh rfl (by simp [hC.vk, hC.away, hC.log, hC.params, hp]) rfl rfl true
        (by rw [Option.mem_def.1 hR]; rfl) (fun _ => .inl) (fun _ => .inl) (fun _ => .inl)
        (signs_snoc ⟨hC.signers.1, fun n x y a b => signs_frame (hC.signers.2 n x y a b) hE rfl rfl (fun R' a _ => ⟨_, rfl, rfl, by
          rw [Option.mem_unique a hR], by rw [Option.mem_unique a hR]⟩) (fun y a => by rw [k3 y a]; try rfl) fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
          rfl ?_ (Nat.le_refl 1))
        (fun m l a => lk (by simp at a; omega) l) (lg _) (fun R' a => ?_) fun a => by simp [a] at hR⟩
      · rintro _ (_ | ⟨_, ⟨⟩⟩) _ (_ | ⟨_, ⟨⟩⟩)
        exact ⟨rfl, rfl, h.2.1, sh.1, ⟨_, rfl, rfl, sh, fun C hC' => seeds_kept (R := R) y h.2.1 (by rw [all q h.2.1]; rfl) sh C hC'⟩,
          fun l => ((lk le_rfl l).2.2 q).trans (lk le_rfl l).1.symm⟩
      · obtain rfl := Option.mem_unique a hR
        exact ⟨_, x.view, x.publicValues, fun j a => ⟨_, all j a⟩, rfl, k2⟩
    · simp only [if_neg c2, decide_eq_false (mt ca.1 c2), if_false, Bool.false_eq_true, ↓reduceIte, Option.isSome_none,
        Option.toList_none, List.map_nil, List.append_nil] at hE ⊢
      refine ⟨by simp [mlist], corr_frame hC f hE rfl rfl hC.fresh rfl (by simp [hC.vk, hC.away, hC.log, hC.params, hp]) rfl rfl true
        (by rw [Option.mem_def.1 hR]; rfl) (fun _ => .inl) (fun _ => .inl) (fun _ => .inl)
        ⟨hC.signers.1, fun n x y a b => signs_frame (hC.signers.2 n x y a b) hE rfl rfl (fun R' a _ => ⟨_, rfl, rfl, by
          rw [Option.mem_unique a hR], by rw [Option.mem_unique a hR]⟩) (fun y a => by rw [k3 y a]; try rfl) fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
        (fun m l a => lk a l) hC.logs (fun R' a => ?_) fun a => by simp [a] at hR⟩
      obtain rfl := Option.mem_unique a hR
      exact ⟨_, x.view, x.publicValues, fun j a => ⟨_, all j a⟩, rfl, k2⟩
  · have nc := not_cert f hI hC hp hd fun R a j V P b s => k ⟨R, a, j, V, P, b, s⟩
    have cl : claim t.1 x (groupOf (reads g G.W.h) p x) = pure none := by
      have : (t.1.run.filter fun R => ∃ j, (R.sealed j).map (·.1) = some (groupOf (reads g G.W.h) p x).gid) = none :=
        Option.filter_eq_none_iff.2 fun R a b => by
          obtain ⟨j, b⟩ := of_decide_eq_true b
          obtain ⟨⟨_, V, P, y⟩, b, rfl⟩ := Option.map_eq_some_iff.1 b
          exact k ⟨R, a, j, V, P, y, b⟩
      simp only [claim, this]
    have other : ∃ n, t.1.insts[n]?.map (·.1) = some G.W.h ∧ t.1.mine ≠ some n := by
      obtain ⟨n, q', b1, b2, b3⟩ := hd _ f.honest
      refine ⟨n, ?_, fun b => ?_⟩
      · rw [← List.getElem?_map, seats_eq hC, ← hI.seats, List.getElem?_map, b1, ← b2]; rfl
      · obtain ⟨R, b4, _, b5⟩ := run_hit f hI hC hp (apart_sub e3.1 e0.log) hd (hC.mine.1.symm.trans b) b3
        exact k ⟨R, b4, _, _, _, _, b5⟩
    have vo : l.filterMap (valueOff t.1 (groupOf (reads g G.W.h) p x).gid) = l.filterMap (S.1.1.value (groupOf (reads g G.W.h) p x).gid) :=
      List.filterMap_congr fun y _ => (value_off f hC k y).symm
    rw [cl, pure_bind]; dsimp only
    rw [run_then g C' ld (run_keep g C' ld (by exact other) _), run_wmap, run_install, vo]
    generalize hv : Hop.eval (reads g G.W.h) (install (T := T) q x.publicValues (l.filterMap (S.1.1.value (groupOf (reads g G.W.h) p x).gid))) = v at hE ⊢
    refine ⟨rfl, ?_⟩
    simp only [Option.map_some, Option.getD_some]
    refine corr_frame hC f hE rfl rfl hC.fresh rfl (by simp [hC.vk, hC.away, hC.log, hC.params, hp]) rfl rfl
      ((t.1.run.map (·.named)).getD false) (by cases t.1.run <;> rfl) (fun _ => .inl) (fun _ => .inl) (fun _ => .inl)
      (signs_snoc ⟨hC.signers.1, fun n x y a b => signs_frame (hC.signers.2 n x y a b) hE rfl rfl (fun R a b => ⟨R, a, b, rfl, rfl⟩)
        (fun _ a => a) fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩ (by simp) (fun y a y' a' => ?_) (by cases v.1 <;> simp))
      (fun m l a => lk (by simp at a; omega) l) (lg _) (fun R a => ?_) fun a => ⟨(hC.plain a).1.group, (hC.plain a).1.log, (hC.plain a).1.links⟩
    · obtain ⟨z', a2, rfl⟩ := List.mem_map.1 a'
      obtain ⟨z, a1, rfl⟩ := List.mem_map.1 a
      exact ⟨by rw [Option.mem_unique (Option.mem_toList.1 a1) (Option.mem_toList.1 a2)], fun l => (lk le_rfl l).2.1.trans (lk le_rfl l).1.symm,
        later_mono nc hE⟩
    · obtain ⟨_, _, _, y⟩ := hC.run R a; rw [Option.mem_def.1 a]; exact y.named
end Rime.Estimates.Repair.Still.Keygen.Shell.Pl
