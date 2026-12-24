import Model.AR.Mono
import Model.AR.SlDefs
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {cur : Option (RProc K)} {s s' : RWorld K} {x y : SB K} {σ σ' : Sh K} {z z' : RW K} {P Q : RProc K}
  {m : Inner} {hs : List Nat} {ρ : Rec K} {u : Msg}

def SeedOf (x : SB K) (σ : Sh K) (n : KN K) (rid : Y) (i : Id) (a : Nat) : Prop :=
  ∃ (Q : RProc K) (d : Nat), Two σ Q rid ∧ Q.i = i ∧ Q.seeds[a]? = some d ∧ x.1.name d = n
theorem SeedOf.form (I : Inv0 c cur s x σ z) {n rid i a} (h : SeedOf x σ n rid i a) :
    ∃ k th nl rc, n = .der k (.seed th i a) ∧ Hs x (.first rid nl rc) th := by
  obtain ⟨Q, d, t, e1, e2, e3⟩ := h
  obtain ⟨P, u, ρ, co, _, er, e⟩ := I.two_core t
  obtain ⟨_, _, ns, th, _, _, _, h1, sd, _⟩ := (I.says co).rid
  have e4 : P.seeds[a]? = some d := by rw [e] at e2; exact e2
  have e5 : P.i = i := by rw [e] at e1; exact e1
  exact ⟨_, th, _, _, by rw [← e3, (sd.2 a d e4).2, e5], er ▸ h1⟩
theorem SeedOf.fn (I : Inv0 c cur s x σ z) {n rid i a rid' i' a'} (h : SeedOf x σ n rid i a) (h' : SeedOf x σ n rid' i' a') :
    rid = rid' ∧ i = i' ∧ a = a' := by
  obtain ⟨_, th, _, _, e, g⟩ := h.form I; obtain ⟨_, th', _, _, e', g'⟩ := h'.form I
  rw [e] at e'; injection e' with _ e'; injection e' with e1 e2 e3
  subst e1
  exact ⟨(PCall.first.inj (g.inj I.sound g')).1, e2, e3⟩
theorem SeedOf.opens (I : Inv0 c cur s x σ z) {n rid i a} (h : SeedOf x σ n rid i a) : n.opens = some .seed := by
  obtain ⟨_, _, _, _, e, _⟩ := h.form I; rw [e]; rfl
theorem SeedOf.not_hot (I : Inv0 c cur s x σ z) {n rid i a} (h : SeedOf x σ n rid i a) : ¬ Hot x n := fun q => by
  obtain ⟨Q, d, t, e1, e2, e3⟩ := h
  obtain ⟨P, u, ρ, co, _, er, e⟩ := I.two_core t
  obtain ⟨_, _, ns, th, _, _, _, h1, sd, _⟩ := (I.says co).rid
  have e4 : P.seeds[a]? = some d := by rw [e] at e2; exact e2
  obtain ⟨_, _, _, _, _, _, sv, _⟩ := co.static.draw
  rw [← e3, (sd.2 a d e4).2, sv] at q
  have := I.felt _ q
  exact absurd (co.static.slot.2.symm.trans this) nofun
theorem seed_mem (I : Inv0 c cur s x σ z) {e} (h : e ∈ x.1.link) :
    (Hot x e.1 ∧ Hot x e.2.1 ∧ ∃ k k' t t' i i' a, e.1 = .der k (.seed t i a) ∧ e.2.1 = .der k' (.seed t' i' a)) ∨
      ∃ rid i a, SeedOf x σ e.1 rid i a ∧ SeedOf x σ e.2.1 rid i a :=
  (I.link _ h).imp (fun q => ⟨q.1.hot, q.2.1.hot, q.2.2⟩) fun ⟨Q, Q', rid, k, a, a', t, t', ei, e1, e2, e3, e4⟩ =>
    ⟨rid, Q.i, k, ⟨Q, a, t, rfl, e1, e3.symm⟩, ⟨Q', a', t', ei.symm, e2, e4.symm⟩⟩
theorem seed_link (I : Inv0 c cur s x σ z) {n : KN K} {r} (h : look x.1.link n = some r) (nh : ¬ Hot x n ∨ ¬ Hot x r.1) :
    ∃ rid i a, SeedOf x σ n rid i a ∧ SeedOf x σ r.1 rid i a :=
  (seed_mem I (bx_mem h)).resolve_left fun q => nh.elim (· q.1) (· q.2.1)
theorem hot_root (I : Inv0 c cur s x σ z) (n : KN K) : Hot x (x.1.root n).1 ↔ Hot x n := by
  unfold ISt.root
  cases e : look x.1.link n with
  | none => exact Iff.rfl
  | some r =>
    rcases seed_mem I (bx_mem e) with q | ⟨_, _, _, a, b⟩
    · exact ⟨fun _ => q.1, fun _ => q.2.1⟩
    · exact ⟨fun q => absurd q (b.not_hot I), fun q => absurd q (a.not_hot I)⟩
theorem hot_cls (I : Inv0 c cur s x σ z) {a n : KN K} (h : Hot x a) (e : Cls x.1 a n) : Hot x n :=
  (hot_root I n).1 (by unfold Cls at e; rw [e]; exact (hot_root I a).2 h)
theorem SeedOf.root (I : Inv0 c cur s x σ z) {n rid i a} (h : SeedOf x σ n rid i a) : SeedOf x σ (x.1.root n).1 rid i a := by
  unfold ISt.root
  cases e : look x.1.link n with
  | none => exact h
  | some r =>
    obtain ⟨_, _, _, g, g'⟩ := seed_link I e (.inl (h.not_hot I))
    obtain ⟨rfl, rfl, rfl⟩ := h.fn I g; exact g'
theorem SeedOf.of_root (I : Inv0 c cur s x σ z) {n rid i a} (h : SeedOf x σ (x.1.root n).1 rid i a) : SeedOf x σ n rid i a := by
  unfold ISt.root at h
  cases e : look x.1.link n with
  | none => rwa [e] at h
  | some r =>
    rw [e] at h
    obtain ⟨_, _, _, g, g'⟩ := seed_link I e (.inr (SeedOf.not_hot I h))
    obtain ⟨rfl, rfl, rfl⟩ := SeedOf.fn I h g'; exact g
theorem SeedOf.cls (I : Inv0 c cur s x σ z) {a n rid i k} (h : SeedOf x σ a rid i k) (e : Cls x.1 a n) : SeedOf x σ n rid i k :=
  SeedOf.of_root I (by unfold Cls at e; rw [e]; exact h.root I)
theorem SeedOf.mono (B : Ground c s x σ) (M : Mono s x σ z s' y σ' z') {n rid i a} (h : SeedOf x σ n rid i a) : SeedOf y σ' n rid i a :=
  let ⟨Q, d, t, e1, e2, e3⟩ := h
  ⟨Q, d, M.twoM t, e1, e2, (M.grow.name ((B.two_lt t.1).2.2.1 d (List.mem_of_getElem? e2))).trans e3⟩

theorem hs_spec (B : Base c s x) (h : Core c s x P u ρ) {d : Nat} (hd : d ∈ hsOf c P u) : P.hd.kind = .batch ∧ P.round = 4 ∧
    ∃ a ∈ audOf (c.U.par P.hd) (csOf P), P.seeds[a]? = some d := by
  have sy := B.says h
  unfold hsOf audited at hd
  split at hd
  · cases hd
  rename_i ne
  have pre : P.cs = none := by
    cases h with
    | first _ id _ _ _ _ _ _ _ e => rw [e]; exact id.2.2.2.1
    | run _ tk _ _ e => rw [e]; exact tk.pre
    | pass => exact absurd (by split <;> rfl) ne
    | seed | tz | tee | loaded | storedK | storedR => exact absurd rfl ne
  obtain ⟨J, _, _, _, _, g⟩ := sy.join
  rw [(g pre).1] at ne
  obtain ⟨k, hD, l, _⟩ := (send_seeds _ _).resolve_left ne
  obtain ⟨_, _, _, _, _, _, _, _, sd, _⟩ := sy.rid
  have cs : csOf P = (P.t.tr P.i).map Reply.com := by unfold csOf; rw [pre]; rfl
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
  have lt := audOf_lt _ _ a ha
  have ln : P.seeds.length = nPairs (c.U.par P.hd) := by rw [sd.1, if_pos ⟨k, hD⟩]
  refine ⟨k, by rw [sy.round, cs, List.length_map, l], a, cs ▸ ha, ?_⟩
  have lt' : a < P.seeds.length := by rw [ln]; exact lt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt']; rfl

theorem Sent.seedOf (I : Inv0 c cur s x σ z) (h : Sent c s x P m hs ρ) (A : Anc σ P) {d : Nat} (hd : d ∈ hs) :
    ∃ a, SeedOf x σ (x.1.name d) ρ.rid P.i a ∧ P.hd.kind = .batch ∧ P.round = 4 ∧ a ∈ audOf (c.U.par P.hd) (csOf P) := by
  obtain ⟨u, co, _, e⟩ := h.core
  obtain ⟨k, r, a, ha, g⟩ := hs_spec I.base co (e ▸ hd)
  obtain ⟨Q, t, _, _, _, ei, _, _, _, es⟩ := I.two_of co A
  exact ⟨a, ⟨Q, d, t, ei, es ▸ g, rfl⟩, k, r, ha⟩
theorem expo_step (I : Inv0 c cur s x σ z) (M : Mono s x σ z s' y σ' z')
    (h : ∀ n, (look y.1.opened n).isSome → n.opens = some .seed ∨ n.opens = some .run → ¬ Hot y n → (look x.1.opened n).isSome ∨
      ∃ P m hs ρ Q m' ρ', Sent c s x P m hs ρ ∧ Anc σ P ∧ Open c s' y σ' Q m' ρ' ∧ ρ'.rid = ρ.rid ∧ Q.i = P.i ∧ Q.hd = P.hd ∧
        Q.round = P.round ∧ csOf Q = csOf P ∧ ∃ d ∈ hs, Cls x.1 (x.1.name d) n) :
    ∀ n, (look y.1.opened n).isSome → Hot y n ∨ (n.opens = some .run → ∃ rid ∈ σ'.burnt, ∃ k l h, n = .der k (.run rid l h)) ∧
      (n.opens = some .seed → ∃ (Q : RProc K) (rid : Y) (a d : Nat), Two σ' Q rid ∧ Q.seeds[a]? = some d ∧ y.1.name d = n ∧
        (rid ∈ σ'.burnt ∨ Aud c s' y σ' rid Q.i a)) := fun n o => by
  have B := I.ground
  refine (Classical.em (Hot y n)).imp_right fun nh => ?_
  have old := fun g => (I.expo n g).resolve_left fun q => nh (q.grow M.grow)
  have new : n.opens = some .seed ∨ n.opens = some .run → (look x.1.opened n).isSome ∨
      ∃ rid i a, SeedOf x σ n rid i a ∧ Aud c s' y σ' rid i a := fun k => (h n o k nh).imp_right
    fun ⟨P, m, hs, ρ, Q, m', ρ', a1, a2, a3, a4, a5, a6, a7, a8, d, hd, cl⟩ =>
      let ⟨a, b1, b2, b3, b4⟩ := a1.seedOf I a2 hd
      ⟨_, _, a, b1.cls I cl, Q, m', ρ', a3, a4, a5, a7.trans b3, a6 ▸ b2, by rw [a6, a8]; exact b4⟩
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rcases new (.inr k) with g | ⟨_, _, _, g, _⟩
    · obtain ⟨rid, a, b⟩ := (old g).1 k; exact ⟨rid, M.burnt _ a, b⟩
    · rw [g.opens I] at k; cases k
  · rcases new (.inl k) with g | ⟨rid, i, a, g, au⟩
    · obtain ⟨Q, rid, a, d, t, e1, e2, e3⟩ := (old g).2 k
      obtain ⟨Q', d', t', f1, f2, f3⟩ := SeedOf.mono B M (⟨Q, d, t, rfl, e1, e2⟩ : SeedOf x σ n rid Q.i a)
      exact ⟨Q', rid, a, d', t', f2, f3, f1 ▸ e3.imp (M.burnt _) (M.aud B)⟩
    · obtain ⟨Q', d', t', f1, f2, f3⟩ := g.mono B M
      exact ⟨Q', rid, a, d', t', f2, f3, .inr (f1 ▸ au)⟩

theorem em_warm (B : Base c s x) (S : Sent c s x P m hs ρ) (sl : Sealed c.U x P) : ¬ Gone x (x.1.name P.sk) :=
  let ⟨_, co⟩ := S.core'; B.not_gone co sl
theorem em_regwarm (B : Base c s x) {n} (r : Reg c s x σ n P m hs ρ) : ¬ Gone x n := r.name ▸ em_warm B r.sent r.sealed
theorem em_shape {h b} (k : KeyAt x h b) : h < x.1.names.length ∧ (isVal (x.1.name h) = true ∨ isPair (x.1.name h) = true) :=
  ⟨k.1, k.2.2.imp_right fun ⟨_, _, _, _, _, _, _, e⟩ => by rw [e]; rfl⟩

end E2E.AR
