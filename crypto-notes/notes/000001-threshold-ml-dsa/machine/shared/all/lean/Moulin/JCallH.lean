import Moulin.JCallF
import Model.PA.Open2
/-! Round 1. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {L : Lim} {Ω : Pt → Big} {E : Env} {U : Setup} {b b' : BK} {s : RWorld K} {p : Party} {hd : E2E.Head} {name : Option Y}

theorem rloads_place (h : (rloads s p hd name).isSome) : p.1 = hd.desc ∧ p.2 ∈ hd.S := by
  unfold rloads at h
  split at h
  · assumption
  · cases h
theorem admit_place (A : RAdmit U s p hd name) (h1 : p.2.val < (U.com p.1).N) (h2 : (U.com p.1).cor p.2 = false) {i : Place}
    (ei : i = if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2) :
    (U.par hd).Ok ∧ i ∈ (U.par hd).places ∧ partyAt hd i = p ∧ (U.par hd).C i = false ∧
      (hd.kind ≠ .keygen → i.val < 128 → (rloads s p hd name).isSome ∧ i = oldId p.2) := by
  obtain ⟨a1, a2, a3, a4⟩ := A
  have ok : (U.par hd).Ok := PA.par_ok ⟨a1, a2, a3, fun hk => by rw [hk] at a4; exact a4.2.1, fun hk => by rw [hk] at a4; exact a4.2,
    fun hk e => by rw [hk] at a4; have := a4.2.1; rw [e] at this; exact Nat.lt_irrefl _ this⟩
  have old : p.1 = hd.desc → p.2 ∈ hd.S → i = oldId p.2 → i ∈ (U.par hd).places ∧ partyAt hd i = p ∧ (U.par hd).C i = false :=
    fun e m ei => by
      subst ei
      refine ⟨?_, ?_, by rw [PA.par_C_old, ← e, Cmt.bad, h2, Bool.and_false]⟩
      · by_cases k : hd.kind = .reshare
        · exact S_sub' _ (SK.S_eq U (hd := hd) (by rw [k]; nofun) ▸ List.mem_map_of_mem m)
        · rw [SK.places_old U k]; exact List.mem_map_of_mem m
      · unfold partyAt; rw [dif_pos (show (oldId p.2).val < 128 from p.2.isLt), ← e]; rfl
  refine ⟨ok, ?_⟩
  cases hk : hd.kind <;> rw [hk] at a4 ei
  · rw [if_neg fun q => by cases q.1] at ei
    have := old a4.1 (by rw [a4.2.1, mem_parties, ← a4.1]; exact h1) ei
    exact ⟨this.1, this.2.1, this.2.2, fun q => absurd rfl q⟩
  · rw [if_neg fun q => by cases q.1] at ei
    have := old (rloads_place a4.1).1 (rloads_place a4.1).2 ei
    exact ⟨this.1, this.2.1, this.2.2, fun _ _ => ⟨a4.1, ei⟩⟩
  · by_cases e : p.1 = hd.newDesc
    · rw [if_pos ⟨rfl, e⟩] at ei; subst ei
      have hi : ¬ (newId p.2).val < 128 := by simp [newId]
      have eN : (U.par hd).N = (U.com hd.newDesc).parties.map newId := if_pos hk
      refine ⟨N_sub' _ (eN ▸ List.mem_map_of_mem (mem_parties.2 (e ▸ h1))), ?_,
        by rw [PA.par_C_new, ← e, Cmt.bad, h2, Bool.and_false], fun _ q => absurd q hi⟩
      unfold partyAt; rw [dif_neg hi, ← e]; exact Prod.ext rfl (Fin.ext (by simp [newId]))
    · rw [if_neg fun q => e q.2] at ei
      have l := a4.2.2.resolve_right fun q => e q.1
      have := old (rloads_place l).1 (rloads_place l).2 ei
      exact ⟨this.1, this.2.1, this.2.2, fun _ _ => ⟨l, ei⟩⟩
theorem keyPlaces_sub (R : Par) (i : Place) : (keyPlaces R i).Sublist R.places := by
  unfold keyPlaces
  split
  · exact List.nil_sublist _
  · exact List.filter_sublist.trans (List.sublist_append_left ..)
  · split
    · exact List.sublist_append_right ..
    · exact List.filter_sublist
theorem parties_nodup (ok : (U.par hd).Ok) (h : hd.kind = .reshare → hd.desc ≠ hd.newDesc) (i : Place) :
    ((keyPlaces (U.par hd) i).map (partyAt hd)).Nodup := by
  refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {x y} hx hy ne e => ne ?_) ((ok_nodup ok).sublist (keyPlaces_sub _ i)))
  have lt : hd.kind ≠ .reshare → ∀ z ∈ keyPlaces (U.par hd) i, z.val < 128 := fun k z hz => by
    have := (keyPlaces_sub _ i).subset hz
    rw [SK.places_old U k] at this
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 this
    exact u.isLt
  unfold partyAt at e
  split at e <;> split at e
  · exact Fin.ext (congrArg (·.2.val) e)
  · next c => exact absurd (congrArg (·.1) e) (h (Classical.not_not.1 fun k => c (lt k y hy)))
  · next c _ => exact absurd (congrArg (·.1) e).symm (h (Classical.not_not.1 fun k => c (lt k x hx)))
  · have : x.val - 128 = y.val - 128 := congrArg (·.2.val) e
    exact Fin.ext (by omega)

/-- The ciphertext for place j and its key. -/
noncomputable def ctOf (Ω : Pt → Big) (sv : Bytes) (tk : Tk) (i : Place) (eks : Place → Bytes) (j : Place) : Place × Bytes × Bytes :=
  let x := encI (eks j) (coinsOf (Ω (.ro (.key sv (.coins tk i j (eks j)))))); (j, x.1, bytesOf x.2)
/-- f j encapsulates to the key that the adversary has set for place j. -/
noncomputable def encFor (U : Setup) (f : Place → BP K (Bytes × Nat)) (hd : E2E.Head) (name : Option Y) (sv : Nat) (i j : Place) :
    BP K (Place × Bytes × Nat) :=
  (if (U.par hd).C j then f j else getCt (.enc sv (hd, name) i j (partyAt hd j))).map fun c => (j, c)
theorem gives_then' {α β : Type} {T : BP K α} {f : α → BP K β} {a : α} {r : β × BK} (h1 : Gives Ω (T.via (boxP codec L.k L.r) b) (a, b'))
    (h2 : Gives Ω ((f a).via (boxP codec L.k L.r) b') r) : Gives Ω ((T.bind f).via (boxP codec L.k L.r) b) r := by
  rw [via_bind']; exact h1.bind h2
variable {f : Place → BP K (Bytes × Nat)}
theorem enc_one {sv : Nat} {v : Bytes} (a : At b sv v) (i j : Place) {eks : Place → Bytes} (g : Good Ω b)
    (hf : ∀ j e, s.eks (partyAt hd j) = some e → f j = getCt (.encTo sv (hd, name) i j e))
    (hk : if (U.par hd).C j then s.eks (partyAt hd j) = some (eks j) else ∃ dk, b.2.keys (partyAt hd j) = some (eks j, dk))
    (hc : b.1.cnt (partyAt hd j) < L.r) :
    ∃ b', Gives Ω ((encFor U f hd name sv i j).via (boxP codec L.k L.r) b) ((j, (ctOf Ω v (hd, name) i eks j).2.1, b.1.vals.length), b') ∧
      Ext b b' ∧ b'.2 = b.2 ∧ Good Ω b' ∧ At b' b.1.vals.length (ctOf Ω v (hd, name) i eks j).2.2 ∧
      ∀ q, b'.1.cnt q ≤ b.1.cnt q + if q = partyAt hd j then 1 else 0 := by
  obtain rfl := a.val
  let c : RCall := .key (b.1.val sv) (.coins (hd, name) i j (eks j))
  have same : ∀ b₀ : BK, Grows b₀ (pushed (noted Ω b₀ c) (ctOf Ω (b.1.val sv) (hd, name) i eks j).2.2) := fun _ =>
    (grows_noted c).trans (grows_pushed _)
  unfold encFor
  by_cases z : (U.par hd).C j = true
  · rw [if_pos z] at hk ⊢
    rw [hf j _ hk]
    exact ⟨_, rfl, (same b).ext, rfl, (g.noted c).pushed _, at_pushed (b := noted Ω b c) _, fun q => Nat.le_add_right ..⟩
  rw [if_neg z] at hk ⊢
  obtain ⟨dk, hk⟩ := hk
  by_cases y : (look b.1.ro c).isSome
  · refine ⟨_, ?_, (same b).ext, rfl, (g.noted c).pushed _, at_pushed (b := noted Ω b c) _, fun q => Nat.le_add_right ..⟩
    simp only [getCt, Prog.map, Prog.bind, Prog.via, boxP, keyP, hk]
    rw [if_pos (by exact y)]; rfl
  · let b₀ : BK := ({ b.1 with cnt := E2E.upd b.1.cnt (partyAt hd j) (b.1.cnt (partyAt hd j) + 1) }, b.2)
    have e₀ : Ext b b₀ := ⟨List.prefix_refl _, fun _ _ h => h, fun _ _ h => h⟩
    refine ⟨_, ?_, e₀.trans (same b₀).ext, rfl, ((show Good Ω b₀ from ⟨g.ro, g.keys⟩).noted c).pushed _, at_pushed (b := noted Ω b₀ c) _,
      fun q => ?_⟩
    · simp only [getCt, Prog.map, Prog.bind, Prog.via, boxP, keyP, hk]
      rw [if_neg (by exact y), if_neg (Nat.not_le.2 hc)]; rfl
    · show E2E.upd _ _ _ q ≤ _
      unfold E2E.upd
      split
      · next e => rw [e]
      · exact Nat.le_refl _
theorem enc_each {sv : Nat} {v : Bytes} (i : Place) {eks : Place → Bytes} (l : List Place) (nd : (l.map (partyAt hd)).Nodup) (a : At b sv v)
    (g : Good Ω b) (hf : ∀ j e, s.eks (partyAt hd j) = some e → f j = getCt (.encTo sv (hd, name) i j e))
    (hk : ∀ j ∈ l, if (U.par hd).C j then s.eks (partyAt hd j) = some (eks j) else ∃ dk, b.2.keys (partyAt hd j) = some (eks j, dk))
    (hc : ∀ j ∈ l, b.1.cnt (partyAt hd j) < L.r) :
    ∃ cts b', Gives Ω ((each (encFor U f hd name sv i) l).via (boxP codec L.k L.r) b) (cts, b') ∧ Ext b b' ∧ b'.2 = b.2 ∧ Good Ω b' ∧
      (∀ x ∈ cts, x.2.2 < b'.1.vals.length) ∧ cts.map (fun x => (x.1, x.2.1, b'.1.val x.2.2)) = l.map (ctOf Ω v (hd, name) i eks) ∧
      ∀ q, b'.1.cnt q ≤ b.1.cnt q + if q ∈ l.map (partyAt hd) then 1 else 0 := by
  induction l generalizing b with
  | nil => exact ⟨[], b, rfl, .refl b, rfl, g, nofun, rfl, fun _ => Nat.le_add_right ..⟩
  | cons j l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨b1, h1, h2, h3, h4, h5, h6⟩ := enc_one (L := L) a i j g hf (hk j List.mem_cons_self) (hc j List.mem_cons_self)
    obtain ⟨cts, b2, k1, k2, k3, k4, k5, k6, k7⟩ := ih nd.2 (a.ext h2) h4 (fun x hx => h3 ▸ hk x (List.mem_cons_of_mem _ hx)) fun x hx => by
      have := h6 (partyAt hd x)
      rw [if_neg fun e => nd.1 (by rw [← e]; exact List.mem_map_of_mem hx)] at this
      exact Nat.lt_of_le_of_lt this (hc x (List.mem_cons_of_mem _ hx))
    refine ⟨(j, (ctOf Ω v (hd, name) i eks j).2.1, b.1.vals.length) :: cts, b2, ?_, h2.trans k2, k3.trans h3, k4, List.forall_mem_cons.2 ⟨(h5.ext k2).lt, k5⟩,
      by rw [List.map_cons, List.map_cons, k6]; dsimp only; rw [(h5.ext k2).val]; rfl, fun q => ?_⟩
    · exact gives_then' h1 (gives_then' k1 rfl)
    · have := h6 q; have := k7 q
      by_cases e : q = partyAt hd j
      · subst e; simp only [if_neg nd.1, if_true, List.map_cons, List.mem_cons_self] at *; omega
      · simp only [if_neg e, List.map_cons, List.mem_cons, e, false_or, if_false] at *; omega
theorem v_getEk {x : Bytes × Bytes} (a : b.2.keys p = some x) : Val L Ω (getEk p) b x.1 := by
  refine .of _ b ?_ (.refl b) id fun _ => rfl
  simp only [getEk, Prog.via, boxP, keyP, a]; rfl
theorem y_hedge (p : Party) : Yields L Ω (getH (.hedge p)) b fun y b' => At b' y (bytesOf (Ω (.hedge p)).y) :=
  .of _ (pushed ({ b.1 with hedges := keep b.1.hedges p (Ω (.hedge p)).y }, b.2) _) rfl
    ⟨⟨List.prefix_append .., fun _ _ h => h, fun _ _ h => h⟩, rfl, rfl⟩ (fun g => ⟨g.ro, g.keys⟩)
    fun _ => at_pushed (b := ({ b.1 with hedges := keep b.1.hedges p (Ω (.hedge p)).y }, b.2)) _

theorem rhello_box (per : Nat) (seed : Y) (eks : Place → Bytes) (old : Option File)
    (hG : Good Ω b) (hp : p.2.val < (U.com p.1).N ∧ (U.com p.1).cor p.2 = false) (hA : RAdmit U s p hd name)
    (hn : (hd.kind ≠ .reshare → hd.newDesc = hd.desc) ∧ (hd.kind ≠ .keygen → hd.kh.isSome ∧ name.isSome) ∧ ∀ d, (U.com d).order = d)
    (own : b.2.keys p = some (keysOf (Ω (.key p))))
    (hk : ∀ j ∈ keyPlaces (U.par hd) (if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2),
      if (U.par hd).C j then s.eks (partyAt hd j) = some (eks j) else ∃ dk, b.2.keys (partyAt hd j) = some (eks j, dk))
    (ho : match (if hd.kind = .keygen then none else rloads s p hd name), old with
      | none, none => True
      | some d, some x => DiskBox U b p d x
      | _, _ => False)
    (c2 : hd.kind ≠ .batch → ∀ p, b.1.cnt p < L.r) :
    let r := hello (opsOf Ω E) U p hd name per seed (keysOf (Ω (.key p))).1 (keysOf (Ω (.key p))).2 (bytesOf (Ω (.hedge p)).y) eks old
    ∃ b' rp, Gives Ω ((rhello U s p hd name per seed).via (boxP codec L.k L.r) b) ((r.1, { s with procs := s.procs ++ [rp] }), b') ∧
      Ext b b' ∧ b'.2 = b.2 ∧ (∀ p, b'.1.cnt p ≤ b.1.cnt p + if hd.kind = .batch then 0 else 1) ∧ Good Ω b' ∧ Box U b' rp r.2 ∧ SInv U r.2 ∧
      ∀ coins : Bytes, per = num (coins.drop 64) → seed = yAt coins 0 → NonceAt Ω b' r.2 coins := by
  intro r
  have ei : r.2.i = if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2 := by
    show (if decide _ = true then _ else _) = _
    simp only [decide_eq_true_eq]
  obtain ⟨ok, m1, m2, m3, m4⟩ := admit_place hA hp.1 hp.2 ei
  have lt : hd.kind = .reshare → hd.desc < hd.newDesc := fun k => by
    have := hA.2.2.2; rw [k] at this; have := this.2.1; rwa [hn.2.2, hn.2.2] at this
  rw [← ei] at hk
  let od := if hd.kind = .keygen then none else rloads s p hd name
  obtain ⟨f, hf, he⟩ : ∃ f : Nat → Place → BP K (Bytes × Nat),
      (∀ sv j e, s.eks (partyAt hd j) = some e → f sv j = getCt (.encTo sv (hd, name) r.2.i j e)) ∧
      rhello U s p hd name per seed = (getEk p).bind fun e => (getH (.hedge p)).bind fun h0 =>
        (getH (.derive h0 (.draw hd.byte (decide (hd.kind = .reshare ∧ p.1 = hd.newDesc)) per seed))).bind fun dr =>
        (getH (.derive dr (.sv e per))).bind fun sv => (each (encFor U (f sv) hd name sv r.2.i) (keyPlaces (U.par hd) r.2.i)).bind fun cts =>
        (getBig (.eval dr (.nonce e per))).bind fun z => .ret (RAns.hello z.y (cts.map fun x => (x.1, x.2.1)), { s with procs := s.procs ++ [
          { p := p, hd := hd, name := name, i := r.2.i, nonce := z.y, cts := cts, sv := sv
            share := if r.2.i ∈ (U.par hd).S then (od.map (·.share)).getD .nil else .nil
            old := od.bind (·.old), pk := (od.map (·.pk)).getD fun _ => 0 }] }) := ⟨_, fun _ _ _ e => by simp only [e]; rfl, rfl⟩
  obtain ⟨_, b1, x1, g1, k1, rfl⟩ := (v_getEk (L := L) own).run hG
  obtain ⟨h0, b2, x2, g2, k2, a2⟩ := (y_hedge (L := L) p).run k1
  obtain ⟨dr, b3, x3, g3, k3, a3, l3⟩ := (y_derive (L := L) (E := E) a2
    (.draw hd.byte (decide (hd.kind = .reshare ∧ p.1 = hd.newDesc)) per seed)).run k2
  obtain ⟨sv, b4, x4, g4, k4, a4, -⟩ := (y_derive (L := L) (E := E) a3 (.sv (keysOf (Ω (.key p))).1 per)).run k3
  have g := ((g1.trans g2).trans g3).trans g4
  obtain ⟨cts, b5, x5, e5, s5, k5, t1, t2, t3⟩ := enc_each (L := L) (U := U) r.2.i _
    (parties_nodup ok (fun k => Nat.ne_of_lt (lt k)) r.2.i) a4 k4 (hf sv) (fun j hj => g.keys ▸ hk j hj) fun j hj => by
      rw [g.cnt]
      exact c2 (fun k => by unfold keyPlaces at hj; rw [show (U.par hd).kind = .batch from k] at hj; cases hj) _
  obtain ⟨_, b6, x6, g6, k6, rfl, l6⟩ := (y_eval (L := L) ((a3.ext g4.ext).ext e5) (.nonce (keysOf (Ω (.key p))).1 per)).run k5
  have e6 := (g.ext.trans e5).trans g6.ext
  have hc : r.1 = .hello r.2.nonce (cts.map fun x => (x.1, x.2.1)) := by
    have := congrArg (List.map fun x : Place × Bytes × Bytes => (x.1, x.2.1)) t2
    rw [List.map_map] at this
    exact congrArg _ this.symm
  refine ⟨b6, { lift r.2 ⟨cts, sv, od.bind (·.old), (od.map (·.pk)).getD fun _ => 0, [], [], 0, []⟩ with
      share := if r.2.i ∈ (U.par hd).S then (od.map (·.share)).getD .nil else .nil }, ?_, e6, (g6.keys.trans s5).trans g.keys, fun q => ?_, k6, ?_, ⟨ok, ⟨m1, m2, m3⟩, ?_, ⟨hn.2.1, lt, hn.1, fun k => ?_⟩,
    fun _ => ⟨rfl, rfl, rfl⟩, nofun, nofun, nofun, fun _ => ⟨rfl, rfl⟩, nofun, rfl⟩, ?_⟩
  · rw [hc, he]
    refine gives_then' x1 ?_
    refine gives_then' x2 ?_
    refine gives_then' x3 ?_
    refine gives_then' x4 ?_
    refine gives_then' x5 ?_
    exact gives_then' x6 rfl
  · rw [g6.cnt, ← g.cnt]
    refine Nat.le_trans (t3 q) (Nat.add_le_add_left ?_ _)
    split
    · next c =>
      rw [if_neg fun k => by unfold keyPlaces at c; rw [show (U.par hd).kind = .batch from k] at c; cases c]
    · exact Nat.zero_le _
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨(List.map_congr_left fun x hx => by rw [g6.ext.val (t1 x hx)]).trans t2, fun x hx => g6.ext.lt (t1 x hx)⟩, (a4.ext e5).ext g6.ext,
      fun c => absurd (show 3 ≤ 1 from c) (by decide), ⟨rfl, nofun⟩, ⟨rfl, nofun⟩, fun j j1 j2 j3 => ?_, ⟨_, e6.keys _ _ own⟩, rfl, nofun⟩
    · show (if _ then _ else _) = (if _ then _ else _)
      congr 2
      split at ho
      · next a => rw [show od = _ from a]; rfl
      · next a => rw [show od = _ from a]; exact congrArg some ho.same.2.2
      · exact ho.elim
    · replace j3 : j ∉ keyPlaces (U.par hd) r.2.i := j3.resolve_left nofun
      have z : hd.kind ≠ .keygen ∧ r.2.i.val < 128 ∧ j ∈ hd.S.map oldId := by
        unfold keyPlaces at j3
        cases k : hd.kind <;> rw [show (U.par hd).kind = _ from k] at j3
        · refine (j3 (List.mem_filter.2 ⟨?_, decide_eq_true j2⟩)).elim
          rw [SK.S_eq U (by rw [k]; nofun), ← SK.places_old U (by rw [k]; nofun)]; exact j1
        · have n : hd.kind ≠ .reshare := by rw [k]; nofun
          exact ⟨nofun, by rw [ei, if_neg fun c => n c.1]; exact p.2.isLt, SK.places_old U n ▸ j1⟩
        · dsimp only at j3
          split at j3
          · next c => exact ⟨nofun, ok.S_old _ c, SK.S_old U hd ((List.mem_append.1 j1).resolve_right j3)⟩
          · exact (j3 (List.mem_filter.2 ⟨j1, decide_eq_true j2⟩)).elim
      obtain ⟨w1, w2⟩ := m4 z.1 z.2.1
      obtain ⟨u, u1, rfl⟩ := List.mem_map.1 z.2.2
      obtain ⟨d, w3⟩ := Option.isSome_iff_exists.1 w1
      rw [if_neg z.1, w3] at ho
      cases old with
      | none => exact ho.elim
      | some x =>
        show At b6 ((((if hd.kind = .keygen then none else rloads s p hd name).map (·.pk)).getD fun _ => 0) _) _
        rw [if_neg z.1, w3]
        exact (ho.pk u (by rw [(rloads_place w1).1]; exact hA.2.1 u u1) fun e => j2 (by rw [e]; exact w2.symm)).ext e6
  · show List.map _ (List.map _ _) = _
    rw [List.map_map]; exact List.map_id _
  · have := hA.2.2.2; rw [show hd.kind = .keygen from k] at this; exact this.2.1
  · rintro coins rfl rfl
    exact ⟨_, _, ((g4.ext.trans e5).trans g6.ext).ro _ _ l3, l6, rfl⟩
end Threshold.Moulin
