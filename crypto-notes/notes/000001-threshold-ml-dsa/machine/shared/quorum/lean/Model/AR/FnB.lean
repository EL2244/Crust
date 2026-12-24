import Model.AR.FnA
import Model.AR.Burn
import Model.AR.Rules
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ : Sh K} {z v : RW K} {P Q Q' : RProc K} {rid : Y}

theorem fn_kin (I : Inv0 c none s x σ z) (t : Two σ Q rid) (t' : Two σ Q' rid) (ei : Q.i = Q'.i) (k : Q.hd.kind = .batch) :
    Kin c.U x.1 Q Q' ∧ Q'.hd = Q.hd ∧ Q'.seeds.length = Q.seeds.length := by
  obtain ⟨P, _, _, co, _, er, e⟩ := I.two_core t
  obtain ⟨P', _, _, co', _, er', e'⟩ := I.two_core t'
  have eh := (I.ground.two_task t t').1
  have i1 : P.i = P'.i := by rw [e, e'] at ei; exact ei
  have k1 : P.hd.kind = .batch := by rw [e] at k; exact k
  have kn := (I.base.one_place co co' (er.trans er'.symm) i1).2.2.2.2 k1
  obtain ⟨_, _, _, _, _, _, _, _, sd, _⟩ := (I.says co).rid
  obtain ⟨_, _, _, _, _, _, _, _, sd', _⟩ := (I.says co').rid
  have h1 : P.hd = P'.hd := by rw [e, e'] at eh; exact eh
  refine ⟨by rw [e, e']; exact ⟨kn.pk, kn.sv, kn.rk⟩, eh.symm, ?_⟩
  rw [e, e']; show P'.seeds.length = P.seeds.length; rw [sd.1, sd'.1, h1, i1]
theorem fn_key (I : Inv0 c none s x σ z) (t : Two σ Q rid) {j} (hj : j ∈ others c.U Q) : KeyAt x (Q.pk j) ((c.U.par Q.hd).C j) := by
  obtain ⟨P, _, _, co, _, _, e⟩ := I.two_core t
  rw [e] at hj ⊢; exact (I.says co).pk j hj
theorem fn_cold (I : Inv0 c none s x σ z) (t : Two σ Q rid) {j} (hj : j ∈ others c.U Q) (o : (c.U.par Q.hd).C j = false) :
    Cold x (x.1.name (Q.pk j)) := by
  obtain ⟨P, _, _, co, _, _, e⟩ := I.two_core t
  rw [e] at hj o ⊢; exact (I.says co).cold j hj o
theorem fn_warm (I : Inv0 c none s x σ z) (t : Two σ Q rid) {a w k} (sl : SealedAt x Q a w (others c.U Q) k) : ¬ Gone x (x.1.name k) := by
  obtain ⟨P, _, _, co, _, _, e⟩ := I.two_core t
  obtain ⟨j, h1, h2⟩ := co.static.mate 0
  have hj : j ∈ others c.U Q := by rw [e]; exact peers_others (P := P) h1
  exact sl.not_gone hj (fn_cold I t hj (by rw [e]; exact h2))
theorem fn_hon (I : Inv0 c none s x σ z) (t : Two σ Q rid) {hd name nl} (h : Hs x (.rid hd name nl) rid) : (c.U.par hd).C Q.i = false := by
  obtain ⟨P, _, _, co, _, er, e⟩ := I.two_core t
  obtain ⟨_, _, _, _, h1, _⟩ := (I.says co).rid
  rw [er] at h1
  rw [(PCall.rid.inj (h.inj I.sound h1)).1, e]; exact co.static.hon
def AllFailed (c : Cx) (s : RWorld K) (σ : Sh K) (hd : Head) (rid : Y) : Prop :=
  ∀ i ∈ (c.U.par hd).hon (c.U.par hd).places, .failed hd rid i ∈ s.log ∧ ∃ Q', Two σ Q' rid ∧ Q'.i = i
theorem fn_all (I : Inv0 c none s x σ z) (t : Two σ Q rid) (self : .failed Q.hd rid Q.i ∈ s.log)
    (h : ∀ j ∈ others c.U Q, (Hot x (x.1.name (Q.pk j)) ∨ (look x.1.priv (x.1.name (Q.pk j), .vtag j Q.i rid true)).isSome) ∨
      (.failed Q.hd rid j ∈ s.log ∧ ∃ Q', Two σ Q' rid ∧ Q'.i = j)) : AllFailed c s σ Q.hd rid := fun i hi => by
  have hi := tw_mem_hon.1 hi
  by_cases e : i = Q.i
  · exact e ▸ ⟨self, Q, t, rfl⟩
  have o : i ∈ others c.U Q := List.mem_filter.2 ⟨hi.1, by simpa using e⟩
  rcases h i o with (a | a) | a
  · exact (a.not_cold (fn_cold I t o hi.2)).elim
  · obtain ⟨u, a⟩ := Option.isSome_iff_exists.1 a
    obtain ⟨Q', t', b, _, _, _, d⟩ := (I.ftag _ _ _ _ _ a).resolve_left (·.not_cold (fn_cold I t o hi.2))
    exact ⟨(I.ground.two_task t t').1 ▸ d, Q', t', b⟩
  · exact a
def Taken' (x : SB K) (σ : Sh K) : Prop :=
  ∀ th i ids l, (look σ.msgs (.vk th i false ids l)).isSome ↔ (look x.1.opened (.vk th i false ids l)).isSome
theorem fn_line (I : Inv0 c none s x σ z) (hm : Taken' x σ) (t : Two σ Q rid) (a : AllFailed c s σ Q.hd rid) :
    look σ.line (rid, (c.U.par Q.hd).k + 8) = none ∨ Doom c.U s := by
  cases e : look σ.line (rid, (c.U.par Q.hd).k + 8) with
  | none => exact .inl rfl
  | some th =>
    obtain ⟨P, m, ρ, o, ne, er, r, et⟩ := (I.line _ _ _).1 e
    obtain ⟨hs, st, sl, an⟩ := o.sent
    obtain ⟨_, co⟩ := st.core'
    obtain ⟨ids, l, n, _⟩ := SealedAt.isVk sl
    have op : (look x.1.opened (x.1.name P.sk)).isSome := by rw [n]; exact (hm ..).1 (by rw [← n, o.2]; rfl)
    have pa := I.partners co (SealedAt.allTags I.sound sl op)
    have tg := tagged_all I.sound st ne fun j hj hc => by
      have := pa j hj; rw [if_neg (by simp [hc])] at this
      obtain ⟨Q', m', hs', ρ', k, b, d, _⟩ := this; exact ⟨Q', m', hs', ρ', k.sent.1, b, d⟩
    obtain ⟨Q₀, t₀, _, eh, _⟩ := I.two_of co an
    have : P.hd = Q.hd := eh.symm.trans (I.ground.two_task (er ▸ t₀) t).1
    have ok := co.static.ok
    rw [this, er, r] at tg; rw [this] at ok
    exact .inr (doom_burn (this ▸ co.static.supports) ok tg.1 (fun i hi => tg.2 i (bearers_listed ok _ hi)) fun i hi => (a i hi).1)

theorem fn_burn (I : Inv0 c none s x σ z) (hm : Taken' x σ) (t : Two σ Q rid) (k : Q.hd.kind = .batch) (a : AllFailed c s σ Q.hd rid) :
    Doom c.U s ∨ Tri c No (.ret ()) (burn c.U c.cap σ rid Q.hd) x z fun _ y σ' v => y = x ∧ Burnt c none s x σ z rid σ' v :=
  (fn_line I hm t a).elim (fun l => .inr (burn_tri K c s x σ z Q rid I t k hm a l)) .inl

theorem fn_secret (I : Inv0 c none s x σ z) (t : Two σ Q rid) {k : Nat} {a : KN K} (h : (secretsOf x.1 Q)[k]? = some a) :
    (k < Q.seeds.length ∧ SeedOf x σ a rid Q.i k) ∨ (Q.seeds.length ≤ k ∧ (isVal a = true ∨ ∃ n l u, a = .der n (.run rid l u)) ∧
      ((Q.rk.map fun e => (e.1, x.1.name e.2))[k - Q.seeds.length]?).map (·.2) = some a) := by
  unfold secretsOf at h
  rw [List.getElem?_map] at h
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
  by_cases l : k < Q.seeds.length
  · rw [List.getElem?_append_left l] at hd; exact .inl ⟨l, Q, d, t, rfl, hd, rfl⟩
  · have l := Nat.le_of_not_lt l
    rw [List.getElem?_append_right l, List.getElem?_map] at hd
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hd
    refine .inr ⟨l, ?_, by rw [List.getElem?_map, he]; rfl⟩
    obtain ⟨P, _, _, co, _, er, eq⟩ := I.two_core t
    have := ((I.says co).rk.2 e (by have := List.mem_of_getElem? he; rw [eq] at this; exact this)).2
    unfold DerN at this; split at this
    · obtain ⟨_, _, q⟩ := this; exact .inl (by rw [q]; rfl)
    · exact .inr ⟨_, _, _, er ▸ this⟩
theorem fn_cls_eq (I : Inv0 c none s x σ z) {a n : KN K} (h : a.opens ≠ some .seed) (e : Cls x.1 a n) : n = a := by
  have sd : ∀ {n r}, look x.1.link n = some r → n.opens = some .seed ∧ r.1.opens = some .seed := fun q => by
    rcases seed_mem I (bx_mem q) with ⟨_, _, _, _, _, _, _, _, _, a, b⟩ | ⟨_, _, _, a, b⟩
    · dsimp only at a b; rw [a, b]; exact ⟨rfl, rfl⟩
    · exact ⟨a.opens I, b.opens I⟩
  unfold Cls ISt.root at e
  cases q : look x.1.link a with
  | some r => exact absurd (sd q).1 h
  | none =>
    rw [q] at e
    cases q' : look x.1.link n with
    | none => rw [q'] at e; exact e
    | some r => rw [q'] at e; exact absurd ((show r.1 = a from e) ▸ (sd q').2) h
theorem fn_expo (I : Inv0 c none s x σ z) (t : Two σ Q rid) (b : rid ∈ σ.burnt) {a n : KN K} (ha : a ∈ secretsOf x.1 Q) (e : Cls x.1 a n)
    (k : n.opens = some .seed ∨ n.opens = some .run) :
    (∃ rid ∈ σ.burnt, ∃ k l h, n = .der k (.run rid l h)) ∨ ∃ rid i a, SeedOf x σ n rid i a ∧ (rid ∈ σ.burnt ∨ Aud c s x σ rid i a) := by
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 ha
  rcases fn_secret I t hp with ⟨_, g⟩ | ⟨_, g | ⟨m, l, u, g⟩, _⟩
  · exact .inr ⟨rid, _, _, g.cls I e, .inl b⟩
  · have o : a.opens = none := by cases a <;> first | rfl | cases g
    rw [fn_cls_eq I (by rw [o]; nofun) e, o] at k; rcases k with k | k <;> cases k
  · exact .inl ⟨rid, b, m, l, u, (fn_cls_eq I (by rw [g]; nofun) e).trans g⟩
theorem fn_pos (I : Inv0 c none s x σ z) (t : Two σ Q rid) (t' : Two σ Q' rid) (ei : Q.i = Q'.i) (k : Q.hd.kind = .batch) :
    (secretsOf x.1 Q').length = (secretsOf x.1 Q).length ∧ ∀ (p : Nat) a b, (secretsOf x.1 Q')[p]? = some a → (secretsOf x.1 Q)[p]? = some b →
      a = b ∨ (SeedOf x σ a rid Q.i p ∧ SeedOf x σ b rid Q.i p) := by
  obtain ⟨kn, _, ls⟩ := fn_kin I t t' ei k
  have lr := congrArg List.length kn.rk
  simp only [List.length_map] at lr
  refine ⟨by simp [secretsOf, ls, lr], fun p a b ha hb => ?_⟩
  rcases fn_secret I t' ha with ⟨l, g⟩ | ⟨l, _, g⟩ <;> rcases fn_secret I t hb with ⟨l', g'⟩ | ⟨l', _, g'⟩
  · exact .inr ⟨ei ▸ g, g'⟩
  · omega
  · omega
  · rw [ls, ← kn.rk, g'] at g; exact .inl (Option.some.inj g).symm
theorem SeedOf.pos (I : Inv0 c none s x σ z) {n i a} (h : SeedOf x σ n rid i a) : seedPos n = some a := by
  obtain ⟨_, _, _, _, e, _⟩ := h.form I; rw [e]; rfl
theorem fn_same (I : Inv0 c none s x σ z) (t : Two σ Q rid) {rid'} (t' : Two σ Q' rid') (k : Q.hd.kind = .batch) {p : Nat} {b : KN K}
    (hb : (secretsOf x.1 Q)[p]? = some b) (sb : SeedOf x σ b rid Q.i p) (h' : b ∈ secretsOf x.1 Q') :
    rid' = rid ∧ Q'.i = Q.i ∧ secretsOf x.1 Q' = secretsOf x.1 Q := by
  obtain ⟨p', hp⟩ := List.mem_iff_getElem?.1 h'
  have so := sb.opens I
  rcases fn_secret I t' hp with ⟨l', g⟩ | ⟨_, g | ⟨_, _, _, g⟩, _⟩
  · obtain ⟨rfl, ei, rfl⟩ := g.fn I sb
    refine ⟨rfl, ei, ?_⟩
    obtain ⟨kn, _, ls⟩ := fn_kin I t t' ei.symm k
    obtain ⟨P, _, _, co, _, _, e⟩ := I.two_core t
    obtain ⟨P', _, _, co', _, _, e'⟩ := I.two_core t'
    obtain ⟨_, _, _, th, _, _, _, _, sd, _⟩ := (I.says co).rid
    obtain ⟨_, _, _, th', _, _, _, _, sd', _⟩ := (I.says co').rid
    have s1 : Q.seeds = P.seeds := by rw [e]; rfl
    have s2 : Q'.seeds = P'.seeds := by rw [e']; rfl
    have v1 : Q.sv = P.sv := by rw [e]; rfl
    have v2 : Q'.sv = P'.sv := by rw [e']; rfl
    have i1 : Q.i = P.i := by rw [e]; rfl
    have i2 : Q'.i = P'.i := by rw [e']; rfl
    have l : p' < Q.seeds.length := ls ▸ l'
    have a1 : x.1.name Q.seeds[p'] = b := by
      unfold secretsOf at hb; rw [List.getElem?_map, List.getElem?_append_left l, List.getElem?_eq_getElem l] at hb
      exact Option.some.inj hb
    have a2 : x.1.name Q'.seeds[p'] = b := by
      unfold secretsOf at hp; rw [List.getElem?_map, List.getElem?_append_left l', List.getElem?_eq_getElem l'] at hp
      exact Option.some.inj hp
    have b1 := (sd.2 p' Q.seeds[p'] (by rw [← s1]; exact List.getElem?_eq_getElem l)).2
    have b2 := (sd'.2 p' Q'.seeds[p'] (by rw [← s2]; exact List.getElem?_eq_getElem l')).2
    have et : th' = th := by
      have := b2.symm.trans (a2.trans (a1.symm.trans b1)); injection this with _ q; injection q
    unfold secretsOf
    rw [List.map_append, List.map_append]
    congr 1
    · refine List.ext_getElem (by simp [ls]) fun n h1 h2 => ?_
      simp only [List.length_map] at h1 h2
      simp only [List.getElem_map]
      rw [(sd.2 n Q.seeds[n] (by rw [← s1]; exact List.getElem?_eq_getElem h2)).2,
        (sd'.2 n Q'.seeds[n] (by rw [← s2]; exact List.getElem?_eq_getElem h1)).2, et, ← v1, ← v2, kn.sv,
        ← i1, ← i2, ei]
    · have := congrArg (List.map (·.2)) kn.rk
      simp only [List.map_map] at this ⊢; exact this.symm
  · cases b <;> first | cases so | cases g
  · rw [g] at so; cases so

end E2E.AR
