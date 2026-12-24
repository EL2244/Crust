import AllLive.Proof.Sessions.BoxFlag
/-! # Respond keeps the tie -/
noncomputable section
namespace AllLive.Proof.Boxed
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
open Outer (Side Entry)
open Held (Content)
variable {G : Setting} {α β : Type} {g : Tbl G} {b : Fixed G} {γ : Dig} {s : Front G} {K : Kept G} {E : List (Entry G.r)}
  {cs : List (Content G.r)}

abbrev Sent (G : Setting) := G.Party → Option (Vec 5 Fq × Vec 5 Fq)
def mark (i : G.Party) (row : Sent G) (z : Option (Vec 5 Fq)) (v : Vec 5 Fq) : Sent G := z.elim row fun z => update row i (some (z, v))
/-- Parts that each read and write the record of one attempt are independent. -/
theorem fixed_rows {n : ℕ} {f : Fin n → LK G (Option (Vec 5 Fq))} {e : Fin n → Dig × Fin G.r.K} (he : Injective e) (i : G.Party)
    (law : Fin n → Sent G → PMF (Option (Vec 5 Fq))) (v : Fin n → Vec 5 Fq)
    (h : ∀ j K, fixed g (f j K) = (law j (K.sent (e j))).map fun z => (z, { K with sent := update K.sent (e j) (mark i (K.sent (e j)) z (v j)) }))
    (K : Kept G) : ∃ φ : (Fin n → Option (Vec 5 Fq)) → Dig × Fin G.r.K → Sent G,
      fixed g ((each n f : LK G _) K) = (each n fun j => law j (K.sent (e j))).map (fun z => (z, { K with sent := φ z })) ∧
      ∀ z, (∀ j, φ z (e j) = mark i (K.sent (e j)) (z j) (v j)) ∧ ∀ a, (∀ j, a ≠ e j) → φ z a = K.sent a := by
  induction n generalizing K with
  | zero => exact ⟨fun _ => K.sent, (pure_pair _ K).trans (congrArg (PMF.map · _) rfl), fun _ => ⟨fun j => j.elim0, fun _ _ => rfl⟩⟩
  | succ n ih =>
    choose φ ev sp using fun z₀ => ih (he.comp (Fin.succ_injective n)) (fun j => law j.succ) (fun j => v j.succ) (fun j => h j.succ)
      { K with sent := update K.sent (e 0) (mark i (K.sent (e 0)) z₀ (v 0)) }
    have ne (j : Fin n) : e j.succ ≠ e 0 := fun q => Fin.succ_ne_zero j (he q)
    refine ⟨fun z => φ (z 0) (Fin.tail z), ?_, fun z => ⟨fun j => ?_, fun a ha => ?_⟩⟩
    · rw [each, fixed_then, h 0, PMF.bind_map]
      show _ = PMF.map _ ((law 0 _).bind fun a => (each n fun j => law j.succ (K.sent (e j.succ))).bind fun w => PMF.pure _)
      rw [PMF.map_bind]
      refine congrArg _ (funext fun z₀ => ?_)
      rw [comp_apply, fixed_then]; erw [ev z₀]
      simp only [comp_apply, update_of_ne (ne _), PMF.bind_map, PMF.map_bind, PMF.pure_map]
      rfl
    · cases j using Fin.cases with
      | zero => exact ((sp _ _).2 _ fun j => (ne j).symm).trans (update_self ..)
      | succ j => exact ((sp _ _).1 j).trans (by simp only [comp_apply, update_of_ne (ne _)]; rfl)
    · exact ((sp _ _).2 a fun j => ha j.succ).trans (update_of_ne (ha 0) ..)
theorem run_each' {n : ℕ} {f : Fin n → Outer.Code G α} {law : Fin n → PMF β} {φ : Fin n → β → α} {t : BS G}
    (h : ∀ k, run g (f k) t = (law k).map fun x => (φ k x, t)) :
    run g (each n f) t = (each n law).map fun x => (fun k => φ k (x k), t) := by
  induction n with
  | zero => show PMF.pure _ = PMF.map _ (PMF.pure _); rw [PMF.pure_map]; exact congrArg (fun u => PMF.pure (u, t)) (funext fun i => i.elim0)
  | succ n ih =>
    simp only [each, run_bind, h 0, PMF.bind_map, comp_def, ih fun k => h k.succ, run_pure]
    show _ = PMF.map _ ((law 0).bind fun a => (each n fun i => law i.succ).bind fun v => PMF.pure _)
    simp only [PMF.map_bind, PMF.pure_map]
    refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg (fun u => PMF.pure (u, t)) (funext fun i => ?_)))
    cases i using Fin.cases <;> rfl
/-- The response at one attempt: uniform, or fixed by the responses of the other honest parties. -/
def rowLaw (i : G.Party) (due : Prop) (v : Vec 5 Fq) (row : Sent G) : PMF (Option (Vec 5 Fq)) :=
  if due then (if ∀ j ∈ G.Cᶜ.erase i, (row j).isSome then .pure (v - ∑ j ∈ G.Cᶜ.erase i, (row j).elim 0 fun y => y.1 - y.2)
    else unif _).map some else .pure none
def partAt (g : Tbl G) (b : Fixed G) (i : G.Party) (a : Tok G.r) (lb : Dig) (picks : Fin G.r.K → Option Pick) (k : Fin G.r.K) : Vec 5 Fq :=
  (picks k).elim 0 (part' g b i a lb k)
theorem fixed_answers {i a} {e : Session G.r} {lb picks} {want : Finset (Fin G.r.K)} (hp : ∀ k ∈ want, (picks k).isSome) (k) (K : Kept G) :
    fixed g (answers summed b i a e lb picks want k K) = (rowLaw i (k ∈ want) (partAt g b i a lb picks k) (K.sent (e.ssid, k))).map fun z =>
      (z, { K with sent := update K.sent (e.ssid, k) (mark i (K.sent (e.ssid, k)) z (partAt g b i a lb picks k)) }) := by
  by_cases w : k ∈ want
  · obtain ⟨p, q⟩ := Option.isSome_iff_exists.1 (hp k w)
    simp only [answers, rowLaw, partAt, q, w, if_true, Option.elim_some]
    rw [fixed_then, fixed_known, PMF.pure_bind, map_eq_pure_bind, fixed_then]
    show (fixed g (summed b i e.ssid lb k _ K)).bind _ = _
    rw [summed, fixed_map, PMF.map_comp, PMF.bind_map]
    split_ifs
    · rfl
    · exact (PMF.bind_bind ..).trans (congrArg _ (funext fun z => PMF.pure_bind ..))
  · have : answers summed b i a e lb picks want k = pure none := by unfold answers; split <;> simp only [w, if_false]
    simp only [this, rowLaw, w, if_false, PMF.pure_map, mark, Option.elim_none, update_eq_self]; rfl
def asks (c : Content G.r) (i : G.Party) (want : Finset (Fin G.r.K)) : Content G.r := { c with asked := update c.asked i (some want) }
def sumsAt (b : Fixed G) (c : Content G.r) (want : Finset (Fin G.r.K)) (k : Fin G.r.K) : Option (Vec 5 Fq) :=
  if k ∈ want ∧ c.Released G.C k then (c.picks.bind (· k)).map fun p => ∑ j ∈ G.Cᶜ, bare b c k p j else none
theorem run_respond {m : ℕ} {c i bits want} (hc : cs[m]? = some c) (hf : c.flags i = some bits) (ha : c.asked i = none)
    (w : Wanted bits want) : run g (Outer.inner (.respond m i want)) (below b cs) =
    .pure (some (sumsAt b (asks c i want) want), below b (cs.set m (asks c i want))) := by
  rw [run_inner]
  have hc' : (below b cs).contents[m]? = some c := hc
  simp only [Held.answer, hc']
  erw [if_pos ⟨ha, bits, hf, w⟩]; rfl

section
variable (R : Records g b γ s K) (A : K.Apart) {n : ℕ} {i gid a e lb picks bits x c} {want : Finset (Fin G.r.K)}
  (hs : s.states[n]? = some (i, gid, .flagged a e lb picks bits)) (B : Both g b γ s K x c) (q : x.ssid = e.ssid) (w : Wanted bits want)
include R A hs B q
theorem picks_of {p} (hp : c.picks = some p) : p = picks := by
  obtain ⟨-, -, -, -, o, y, rfl, -⟩ := R.state _ _ _ _ hs
  exact B.picks_eq R A (R.tested _ _ _ _ y).1 q.symm (R.tested _ _ _ _ y).2.1 hp
omit A in
theorem part_eq {k p} (hk : picks k = some p) : partAt g b i a lb picks k = bare b c k p i + knownAt g b i lb k := by
  obtain ⟨-, -, -, -, o, y, -⟩ := R.state _ _ _ _ hs
  simp only [partAt, hk, Option.elim_some, part', bare, (B.opened _ _ _ (R.tested _ _ _ _ y).1 q.symm).2.1]
include w
theorem run_row (k) (t : BS G) : run g (if k ∈ want then do
      let out ← Outer.known (above (b, s, K) E) i lb k
      (fun z => some (z, out)) <$> (sumsAt b (asks c i want) want k).elim (sample (unif _)) fun sum =>
        pure (sum + out + ∑ j ∈ G.Cᶜ.erase i, ((x.sent k j).2 - (x.sent k j).1))
    else pure none) t = (rowLaw i (k ∈ want) (partAt g b i a lb picks k) (K.sent (e.ssid, k))).map fun z =>
      (z.map (·, knownAt g b i lb k), t) := by
  by_cases hk : k ∈ want
  swap
  · simp only [hk, if_false, rowLaw, PMF.pure_map]; rfl
  obtain ⟨hi, -, -, hb, o, y, -⟩ := R.state _ _ _ _ hs
  have rel : (asks c i want).Released G.C k ↔ ∀ j ∈ G.Cᶜ.erase i, (K.sent (e.ssid, k) j).isSome := by
    simp only [Held.Content.Released, asks, mem_erase, mem_compl, ← q, B.sent]
    refine ⟨fun h j hj => by simpa only [update_of_ne hj.1] using h j hj.2, fun h j hj => ?_⟩
    by_cases ji : j = i
    · subst ji; exact ⟨want, update_self .., hk⟩
    · simpa only [update_of_ne ji] using h j ⟨ji, hj⟩
  simp only [hk, if_true, rowLaw, sumsAt, true_and, rel, run_bind, run_known, PMF.pure_bind, run_map, PMF.map_comp]
  split_ifs with all
  · have full : c.picks ≠ none := fun np => by
      obtain ⟨j, hj, nj⟩ := B.waiting np
      have : Tested K j x.ssid := by
        by_cases ji : j = i
        · exact ⟨a, e, o, ji ▸ y, q.symm⟩
        · obtain ⟨_, u, -⟩ := (B.sent j k).1 (q ▸ all j (mem_erase.2 ⟨ji, mem_compl.2 hj⟩))
          exact B.asked j (by rw [Option.mem_def.1 u]; rfl)
      obtain ⟨a', e', o', y', q'⟩ := this
      rw [(B.opened _ _ _ (R.tested _ _ _ _ y').1 q').2.1] at nj; cases nj
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 full
    obtain rfl := picks_of R A hs B q hp
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hb k (w.2.2 k hk))
    have val : ∑ j ∈ G.Cᶜ.erase i, ((K.sent (e.ssid, k) j).elim 0 fun y => y.1 - y.2) =
        ∑ j ∈ G.Cᶜ.erase i, -(bare b c k u j + ((x.sent k j).2 - (x.sent k j).1)) := sum_congr rfl fun j hj => by
      obtain ⟨⟨z, v⟩, hz⟩ := Option.isSome_iff_exists.1 (all j hj)
      obtain ⟨rfl, rfl⟩ := B.value j k z v (q ▸ hz) p hp u hu
      rw [hz, Option.elim_some]; dsimp only; abel
    have sum : ∑ j ∈ G.Cᶜ, bare b (asks c i want) k u j = bare b c k u i + ∑ j ∈ G.Cᶜ.erase i, bare b c k u j :=
      (add_sum_erase _ _ (mem_compl.2 hi)).symm
    simp only [show (asks c i want).picks = some p from hp, Option.bind_some, hu, Option.map_some, Option.elim_some, run_pure, PMF.pure_map,
      comp_apply, val, sum, part_eq R hs B q hu, sum_neg_distrib, sum_add_distrib]
    congr 4; abel
  · simp only [Option.elim_none, run_sample, PMF.map_comp]; rfl
theorem Both.responded {z : Fin G.r.K → Option (Vec 5 Fq)} {σ} (hz : ∀ k, (z k).isSome ↔ k ∈ want)
    (hσ : ∀ k, σ (e.ssid, k) = mark i (K.sent (e.ssid, k)) (z k) (partAt g b i a lb picks k)) :
    Both g b γ (s.put n i gid .spent) { K with sent := σ }
      { x with sent := fun k => update (x.sent k) i (((z k).map (·, knownAt g b i lb k)).getD 0) } (asks c i want) := by
  obtain ⟨-, -, an, -, o, y, -⟩ := R.state _ _ _ _ hs
  obtain ⟨-, new⟩ := B.live _ _ _ _ _ _ _ _ hs q.symm
  have off (k) {j} (ji : j ≠ i) : σ (x.ssid, k) j = K.sent (x.ssid, k) j := by
    rw [q, hσ, mark]; cases z k
    exacts [rfl, update_of_ne ji ..]
  have mine (k) : σ (x.ssid, k) i = (z k).map (·, partAt g b i a lb picks k) := by
    have : K.sent (x.ssid, k) i = none := by simpa [new] using B.sent i k
    rw [q, hσ, mark]; cases z k
    exacts [q ▸ this, update_self ..]
  refine ⟨B.opened, B.bound, B.made, B.picks, B.waiting, B.spoilt, B.flags, fun j f => ?_, fun n' j gd a' e' lb' p' bits' h q' => ?_,
    fun j k => ?_, fun j k z' v h p hp u hu => ?_⟩
  · by_cases ji : j = i
    · exact ⟨a, e, o, ji ▸ y, q.symm⟩
    · exact B.asked j (by simpa only [asks, update_of_ne ji] using f)
  · obtain ⟨ne, h⟩ := (put_cases (s := s) h).resolve_left fun y => nomatch y.2
    have ji : j ≠ i := fun ji => by
      obtain ⟨-, -, an', -, o', y', -⟩ := R.state _ _ _ _ h
      obtain ⟨rfl, -⟩ := R.once A (ji ▸ (R.tested _ _ _ _ y').1) (R.tested _ _ _ _ y).1 (q'.trans q)
      exact ne (an'.symm.trans an)
    exact ⟨(B.live _ _ _ _ _ _ _ _ h q').1, (update_of_ne ji ..).trans (B.live _ _ _ _ _ _ _ _ h q').2⟩
  · by_cases ji : j = i
    · subst ji; simp [mine, asks, hz]
    · simp only [off k ji, asks, update_of_ne ji]; exact B.sent j k
  · by_cases ji : j = i
    · subst ji
      obtain rfl := picks_of R A hs B q hp
      have h : σ (x.ssid, k) j = some (z', v) := h
      rw [mine] at h
      obtain ⟨z₀, hz₀, e₀⟩ := Option.map_eq_some_iff.1 h
      cases e₀
      simp only [update_self, hz₀, Option.map_some, Option.getD_some, true_and]
      exact part_eq R hs B q hu
    · simp only [update_of_ne ji]; exact B.value j k z' v ((off k ji).symm.trans h) p hp u hu
end
theorem asked_respond (n want) : Asked g (.respond n want) := fun b s K E cs F F' l t _ le => by
  have idle : avg (PMF.pure ((none, s), K)) (fun y => F (y.1.1, b, y.1.2, y.2)) ≤
      avg (PMF.pure ((none, above (b, s, K) E), below b cs)) fun y => F' (y.1.1, y.1.2, y.2) := sure_le (le _ _ _ _ _ fun _ => t)
  rcases hs : s.states[n]? with _ | ⟨i, gid, _ | _ | ⟨a, e, lb, picks, bits⟩ | _⟩
  case none => simp only [step, Outer.answer, hs, above_none hs]; exact idle
  case some.flagged =>
    simp only [Outer.answer, above_state hs, view]
    by_cases w : Wanted bits want
    swap
    · simp only [step, hs, w, if_false]
      exact sure_le ((le _ _ _ _ _ fun _ => t.drop (.refl g K) n i gid).trans_eq (by rw [above_drop (.refl g K)]))
    have R : Records g b (gidOf g s) s K := l.1.records
    have A : K.Apart := l.2.1
    obtain ⟨-, -, -, hb, o, y, -⟩ := R.state _ _ _ _ hs
    obtain ⟨x, c, q, hx, hc⟩ := t.find (t.cover i e.ssid ⟨a, e, (R.tested _ _ _ _ y).1, rfl⟩)
    have B := t.both _ _ _ hx hc
    obtain ⟨fl, new⟩ := B.live _ _ _ _ _ _ _ _ hs q.symm
    obtain ⟨φ, ev, sp⟩ := fixed_rows (g := g) (e := fun k => (e.ssid, k)) (fun _ _ h => (Prod.mk.inj h).2) i
      (fun k => rowLaw i (k ∈ want) (partAt g b i a lb picks k)) (partAt g b i a lb picks)
      (fixed_answers (a := a) (lb := lb) fun k hk => hb k (w.2.2 k hk)) K
    have gx : (above (b, s, K) E).entries.getD (E.findIdx (·.ssid = e.ssid)) ⟨0, 0, 0⟩ = x := by
      rw [List.getD_eq_getElem?_getD]; exact congrArg (Option.getD · (⟨0, 0, 0⟩ : Entry G.r)) hx
    rw [respond_eq _ b hs w, fixed_then, ev, if_pos w, gx, run_bind, run_respond hc fl new w, PMF.pure_bind, Option.elim_some, run_bind,
      run_each' fun k => run_row R A hs B q w k _]
    simp only [avg_bind', avg_map', PMF.bind_map, comp_def, run_pure, avg_pure]
    refine avg_le_avg fun z hz => (avg_pure _ _).trans_le ?_
    have due (k) : (z k).isSome ↔ k ∈ want := by
      have : z k ∈ (rowLaw i (k ∈ want) (partAt g b i a lb picks k) (K.sent (e.ssid, k))).support := fun h => hz (by
        rw [each_apply]; exact prod_eq_zero (mem_univ k) h)
      unfold rowLaw at this
      by_cases hk : k ∈ want
      · rw [if_pos hk] at this; obtain ⟨u, -, hu⟩ := (PMF.mem_support_map_iff _ _ _).1 this; simp [← hu, hk]
      · rw [if_neg hk] at this; simp [(PMF.mem_support_pure_iff _ _).1 this, hk]
    have B' := B.responded R A hs q w due (sp z).1
    have far {d k} (h : d ≠ e.ssid) : φ z (d, k) = K.sent (d, k) := (sp z).2 _ fun _ u => h (Prod.mk.inj u).1
    have ids := map_set_ssid (e' := { x with sent := fun k => update (x.sent k) i (((z k).map (·, knownAt g b i lb k)).getD 0) }) hx rfl
    refine (le _ _ _ (E.set _ _) (cs.set (E.findIdx (·.ssid = e.ssid)) (asks c i want)) fun _ => ⟨by simp only [List.length_set, t.length], ids ▸ t.once, ids ▸ t.cover,
      fun d k j h => ?_, fun j => ?_, fun m' x' c' hx' hc' => ?_⟩).trans_eq ?_
    · by_cases u : d = e.ssid
      · obtain ⟨_, v, -⟩ := (B'.sent j k).1 (q ▸ u ▸ h)
        exact u ▸ q ▸ B'.asked j (by rw [Option.mem_def.1 v]; rfl)
      · exact t.sent d k j (far u ▸ h)
    · have := countP_set (y := asks c i want) (fun c => (c.y j).isSome) hc
      simp only [asks] at this ⊢
      exact le_of_eq_of_le (by omega) (t.room j)
    · rcases set_cases hx' with ⟨rfl, rfl⟩ | ⟨ne, hx'⟩
      · obtain rfl := ((set_cases hc').resolve_right fun y => y.1 rfl).2
        exact B'
      · exact (t.both _ _ _ hx' ((set_cases hc').resolve_left fun y => ne y.1).2).more rfl
          (fun _ => far fun u => ne (place_eq t.once hx' hx (u.trans q.symm))) (fun _ => id) fun _ _ _ _ _ _ _ _ h _ =>
            (put_cases (s := s) h).elim (fun y => nomatch y.2) (·.2)
    · simp only [above, view_set hx (e' := { x with sent := fun k => update (x.sent k) i (((z k).map (·, knownAt g b i lb k)).getD 0) }) rfl,
        Front.put, List.map_set, Option.map_map, comp_def, Option.map_id']
      rfl
  all_goals simp only [step, Outer.answer, hs, above_state hs, view]; exact idle
end AllLive.Proof.Boxed
