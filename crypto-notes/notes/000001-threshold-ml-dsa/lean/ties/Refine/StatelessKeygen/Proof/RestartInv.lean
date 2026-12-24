import Refine.StatelessKeygen.Proof.RestartGather
/-! # The invariant of a party's state, and the writes of the final state -/
noncomputable section
namespace Refine.StatelessKeygen.Restart
open Common Rust Classical
open nunatak_stateless (Abort)

variable (C : Calls) (j : ℕ) (u : Purpose) (sk : Bytes)
structure Base (p : Party) : Prop where
  fixed : j < 4 ∧ C.Serves u ∧ C.secretName sk = some (C.nameOf u.ids[j]!) ∧ p.disk.rules = u.rules ∧
    p.disk.π = C.digest u ∧ p.disk.me = j
  own : p.sk = sk ∧ p.disk.draw < 4 ∧ p.disk.σ.length = 64
  named : p.disk.named.length ≤ 64 ∧ Each 64 p.disk.named
  parts : PartsFit j p.disk.parts
  mark : ∀ m ∈ p.disk.mark, Full (C.env u) j m.1 m.2.1 ∧ m.2.2.Fits ∧
    (C.env u).Certifies p.disk.named ((C.env u).lambda m.1) m.2.2
  commits : ∀ m ∈ p.disk.commits, Full (C.env u) j m.1 m.2.1 ∧ m.2.2.Fits ∧
    (C.env u).Enough 3 "commit" ((C.env u).lambda m.1) m.2.2
  view : ∀ v ∈ p.view, Full (C.env u) j v.list v.bytes ∧ (v.cubes ≠ [] ∨ v.t ≠ [] → p.disk.commits ≠ none)
def SetsFit (E : Setting) (j : ℕ) (kd : Bytes) (s : Sets) : Prop :=
  ∀ W g, ∀ x ∈ s W g, W ∈ others j j ∧ g ∈ others j W ∧ IsSet x.1 ∧ E.setHash kd j W x.1 = x.2
def SigsFit (j : ℕ) (s : Sigs) : Prop := s.Distinct ∧ (∀ x ∈ s, x.2.length = 3309) ∧ j ∈ s.map (·.1)
structure Ended (E : Setting) (j : ℕ) (Λ : Bytes) (l : Last) (f : Final) : Prop where
  fit : RepliesFit l.replies ∧ (∃ g, factors (l.replies[2]!.take 5635) = .ok g) ∧ f.kd = E.kd Λ l.replies
  on : ∃ r, E.EndsOn Λ r f
  finals : SigsFit j l.finals ∧ (l.ended → 3 ≤ l.finals.length)
  sets : SetsFit E j f.kd l.sets
structure Inv (p : Party) : Prop where
  base : Base C j u sk p
  both : p.final.isSome ↔ p.disk.last.isSome
  ended : ∀ l ∈ p.disk.last, ∀ f ∈ p.final, ∃ m ∈ p.disk.commits, Ended (C.env u) j ((C.env u).lambda m.1) l f
/-- The final state is the one of the stored replies, and each held signature is on it. -/
def Agree (E : Setting) (p : Party) : Prop := ∀ l ∈ p.disk.last, ∀ f ∈ p.final,
  f.ρ = rhoOf (l.replies[2]!.drop 5635) ∧ f.t = l.replies[3]! ∧ ∀ x ∈ l.finals, E.Signed x.1 "final" (E.body f) x.2
structure Good (p q : Party) : Prop where
  inv : Inv C j u sk q
  commits : ∀ m ∈ p.disk.commits, m ∈ q.disk.commits
  kd : ∀ f ∈ p.final, ∀ g ∈ q.final, g.kd = f.kd
  agree : Agree (C.env u) p → Calm p q → Agree (C.env u) q
variable {C j u sk}
theorem Good.quiet {p q : Party} (h : Inv C j u sk p) (b : Base C j u sk q) (c : ∀ m ∈ p.disk.commits, m ∈ q.disk.commits)
    (f : q.final = p.final) (l : q.disk.last = p.disk.last) : Good C j u sk p q :=
  ⟨⟨b, by rw [f, l]; exact h.both, fun x hx y hy => let ⟨m, hm, g⟩ := h.ended x (l ▸ hx) y (f ▸ hy); ⟨m, c m hm, g⟩⟩, c,
    fun x hx y hy => by rw [f, hx] at hy; cases hy; rfl, fun a _ => by unfold Agree; rw [f, l]; exact a⟩
theorem Good.refl {p : Party} (h : Inv C j u sk p) : Good C j u sk p p := .quiet h h.base (fun _ => id) rfl rfl
theorem Good.after {p q r : Party} (a : Good C j u sk p q) (f : q.final = p.final) (b : Good C j u sk q r) :
    Good C j u sk p r :=
  ⟨b.inv, fun m h => b.commits m (a.commits m h), f ▸ b.kd, fun g c =>
    b.agree (a.agree g fun x hx y hy => by rw [f, hx] at hy; cases hy; exact ⟨rfl, rfl⟩) (by unfold Calm at c ⊢; rw [f]; exact c)⟩

variable {E : Setting}
theorem addFinals_fit {body : Bytes} {held shown : Sigs} (P : ℕ × Bytes → Prop) (h : SigsFit j held) (s : shown.Fits)
    (a : ∀ x ∈ held, P x) (b : ∀ x, E.Signed x.1 "final" body x.2 → P x) : SigsFit j (E.addFinals body held shown) ∧
      held.length ≤ (E.addFinals body held shown).length ∧ ∀ x ∈ E.addFinals body held shown, P x := by
  refine fold_keeps (fun z : Sigs => SigsFit j z ∧ held.length ≤ z.length ∧ ∀ x ∈ z, P x) _ _ (fun z x m g => ?_) _
    ⟨h, le_rfl, a⟩
  split_ifs with c
  · obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, g5, g6⟩ := g
    refine ⟨⟨⟨?_, ?_⟩, ?_, by simp only [List.map_append, List.mem_append]; exact .inl g4⟩, by simp; omega, ?_⟩
    · simpa only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq] using ⟨g1, c.2.1⟩
    · rw [List.map_append]
      exact List.nodup_append.2 ⟨g2, by simp, fun a ha b hb e => c.1 (by simp at hb; rw [← hb, ← e]; exact ha)⟩
    · simpa only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq] using ⟨g3, (s.2 x m).2⟩
    · simpa only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq] using ⟨g6, b x c.2⟩
  · exact g
theorem SetsFit.put {kd s W g x} (h : SetsFit E j kd s)
    (a : W ∈ others j j ∧ g ∈ others j W ∧ IsSet x.1 ∧ E.setHash kd j W x.1 = x.2) : SetsFit E j kd (s.put W g x) :=
  fun w i y e => by
    unfold Sets.put at e
    split_ifs at e with c
    · obtain ⟨rfl, rfl⟩ := c; cases e; exact a
    · exact h w i y e
theorem takeTags_fit {d : Disk} (hj : d.me < 4) (f given s) (h : SetsFit E d.me f.kd s) :
    SetsFit E d.me f.kd (E.takeTags d f given s) := by
  have set {W g} (m : W ∈ others d.me d.me) (n : g ∈ others d.me W) (s x) (h : SetsFit E d.me f.kd s) :
      SetsFit E d.me f.kd (E.takeSet d f W g s x) := by
    unfold Setting.takeSet
    split
    · split_ifs with c
      exacts [h.put ⟨m, n, c.2.2.2.2, rfl⟩, h]
    · exact h
  have hash {W g o} (m : W ∈ others d.me d.me) (n : g ∈ others d.me W) (s x) (h : SetsFit E d.me f.kd s) :
      SetsFit E d.me f.kd (E.takeHash d f W g o s x) := by
    unfold Setting.takeHash
    split
    · split_ifs
      exacts [h.put ⟨m, n, (h W o _ ‹_›).2.2⟩, h]
    · exact h
  refine fold_keeps _ _ _ (fun s W m h => ?_) _ h
  obtain ⟨a, b⟩ := givers_mem hj m
  exact fold_keeps _ _ _ (fun s x _ h => hash m b _ _ (hash m a _ _ h)) _ (fold_keeps _ _ _ (fun s x _ h => set m b _ _ (set m a _ _ h)) _ h)
theorem derived {L b r f} (e : E.derive L b r = .ok f) :
    E.EndsOn (E.lambda L) r f ∧ ∃ g, factors (r[2]!.take 5635) = .ok g := by
  unfold Setting.derive at e
  split_ifs at e with c
  cases g : factors (r[2]!.take 5635) <;> simp only [g, Except.map] at e <;> cases e
  exact ⟨⟨c, rfl, rfl, rfl⟩, _, rfl⟩
theorem body_eq {f g : Final} (a : g.kd = f.kd) (b : g.ρ = f.ρ ∧ g.t = f.t) : E.body g = E.body f := by
  simp only [Setting.body, a, b]
theorem Good.ending (S : C.Sound j u sk) {p : Party} (h : Inv C j u sk p) {L b r f s} (e : (C.env u).derive L b r = .ok f)
    (c : ∃ m ∈ p.disk.commits, (C.env u).lambda m.1 = (C.env u).lambda L) (hs : Sigs.Fits s) :
    Good C j u sk p ((C.env u).ending p f r s).2 := by
  obtain ⟨on, fac⟩ := derived e
  obtain ⟨m, hm, eΛ⟩ := c
  unfold Setting.ending
  dsimp only
  split_ifs with k
  · exact .refl h
  split
  · exact .refl h
  rename_i σ eσ
  have me := h.base.fixed.2.2.2.2.2
  have own : σ.length = 3309 ∧ (C.env u).Signed j "final" ((C.env u).body f) σ := by
    unfold Setting.sig at eσ
    rw [h.base.own.1, me] at eσ
    cases g : (C.env u).sign sk (C.env u).ids[j]! ((C.env u).covered j "final" ((C.env u).body f)) <;> rw [g] at eσ <;> cases eσ
    exact ⟨(S.signs _ _ g).1, h.base.fixed.1, (S.signs _ _ g).2⟩
  have kd : ∀ g ∈ p.final, f.kd = g.kd := fun g hg => by_contra fun n => k ⟨g, hg, Ne.symm n⟩
  subst me
  cases el : p.disk.last with
  | none =>
    have fit := addFinals_fit (E := C.env u) (body := (C.env u).body f) (held := [(p.disk.me, σ)])
      (fun x => (C.env u).Signed x.1 "final" ((C.env u).body f) x.2)
      (j := p.disk.me) ⟨⟨by simpa using h.base.fixed.1, by simp⟩, by simpa using own.1, by simp⟩ hs (by simpa using own.2) fun _ => id
    refine ⟨⟨{ h.base with }, by simp, ?_⟩, fun _ => id, fun g hg _ e => by cases e; exact kd g hg, fun _ _ => ?_⟩
    · rintro _ ⟨⟩ _ ⟨⟩
      exact ⟨m, hm, eΛ ▸ ⟨⟨on.1, fac, on.2.1⟩, ⟨r, on⟩, ⟨fit.1, nofun⟩, nofun⟩⟩
    · rintro _ ⟨⟩ _ ⟨⟩
      exact ⟨on.2.2.1, on.2.2.2, fit.2.2⟩
  | some l =>
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (h.both.2 (by simp [el]))
    obtain ⟨m', hm', old⟩ := h.ended l el g hg
    obtain rfl : m' = m := Option.some.inj (hm'.symm.trans hm)
    have fit (P) := addFinals_fit (E := C.env u) (body := (C.env u).body f) P old.finals.1 hs
    have a := fit (fun _ => True) (fun _ _ => trivial) fun _ _ => trivial
    refine ⟨⟨{ h.base with }, by simp, ?_⟩, fun _ => id, fun g hg _ e => by cases e; exact kd g hg, fun ag calm => ?_⟩
    · rintro _ ⟨⟩ _ ⟨⟩
      exact ⟨m', hm, ⟨old.fit.1, old.fit.2.1, (kd g hg).trans old.fit.2.2⟩, ⟨r, eΛ ▸ on⟩,
        ⟨a.1, fun x => (old.finals.2 x).trans a.2.1⟩, kd g hg ▸ old.sets⟩
    · rintro _ ⟨⟩ _ ⟨⟩
      have same := calm g hg f rfl
      obtain ⟨a1, a2, a3⟩ := ag l el g hg
      exact ⟨same.1.trans a1, same.2.trans a2, (fit _ (by rw [body_eq (kd g hg) same]; exact a3) fun _ => id).2.2⟩
theorem Good.finish {p : Party} (h : Inv C j u sk p) (x) : Good C j u sk p ((C.env u).finish p x).2 := by
  unfold Setting.finish
  split
  · exact .refl h
  swap
  · exact .refl h
  rename_i y f l ey hf hl
  obtain ⟨m, hm, old⟩ := h.ended l hl f hf
  have me := h.base.fixed.2.2.2.2.2
  have fit (P) := addFinals_fit (E := C.env u) (body := (C.env u).body f) P old.finals.1 (y_delivery.all ey)
  have a := fit (fun _ => True) (fun _ _ => trivial) fun _ _ => trivial
  have k (b : Bool) (hb : b → 3 ≤ ((C.env u).addFinals ((C.env u).body f) l.finals y.finals).length) :
      Good C j u sk p { p with disk.last := some { l with
        finals := (C.env u).addFinals ((C.env u).body f) l.finals y.finals,
        sets := (C.env u).takeTags p.disk f y.given l.sets, ended := b } } := by
    refine ⟨⟨{ h.base with }, by simp [hf], ?_⟩, fun _ => id, fun g hg g' e => ?_, fun ag _ => ?_⟩
    · rintro _ ⟨⟩ g hg
      cases hf.symm.trans hg
      exact ⟨m, hm, old.fit, old.on, ⟨a.1, hb⟩, me ▸ takeTags_fit (me ▸ h.base.fixed.1) f _ _ (me ▸ old.sets)⟩
    · cases hg.symm.trans e; rfl
    · rintro _ ⟨⟩ g hg
      cases hf.symm.trans hg
      obtain ⟨a1, a2, a3⟩ := ag l hl f hf
      exact ⟨a1, a2, (fit _ a3 fun _ => id).2.2⟩
  dsimp only
  split_ifs with c
  exacts [k _ fun e => (old.finals.2 e).trans a.2.1, k _ fun e => (old.finals.2 e).trans a.2.1, k true fun _ => not_lt.1 c]
theorem Good.named (S : C.Sound j u sk) {p : Party} (h : Inv C j u sk p) (x) :
    Good C j u sk p ((C.env u).nameCoordinator p x).2 := by
  unfold Setting.nameCoordinator
  split_ifs with c1 c2 c3
  iterate 3 exact .refl h
  refine .quiet h { h.base with named := ⟨by simp; omega, fun y m => ?_⟩, mark := fun m hm => ?_ } (fun _ => id) rfl rfl
  · rcases List.mem_append.1 m with m | m
    exacts [h.base.named.2 y m, List.mem_singleton.1 m ▸ S.names _ (not_not.1 c1)]
  · obtain ⟨a, b, c, d⟩ := h.base.mark m hm
    exact ⟨a, b, List.mem_append_left _ c, d⟩

end Refine.StatelessKeygen.Restart
