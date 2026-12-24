import Gyre.Links.Proof.HashMono
/-! # Moves that extend a transcript -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {g : Tables p π} {z z' : Seeds p.N π} {enc : Text p π → Bytes} {enc₀ : Links.Text p π.bare → Bytes}
  {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
variable {s : State p π} {b : Book p.N π} {r : Rec p π} {d : Desk p π} {t : Links.State p π.bare} {b₀ : Book p.N π.bare}

theorem hash_get (hK : Keeps) (h : Good g r) (x : Node p π) (nb : ¬ (r.next g (.hash x)).2.bad) :
    ∃ k γ, (r.next g (.hash x)).1.get (g.2 (.hash x)) = ((r.next g (.hash x)).1.sized k).meaning γ (.hash x) := by
  obtain ⟨k, hk⟩ := logged h x
  exact ⟨k, means_now (next_good hK h _ nb) hk⟩
theorem hash_body (hK : Keeps) (h : Good g r) (v) (nb : ¬ (r.next g (.hash (.body v))).2.bad) :
    (r.next g (.hash (.body v))).1.body (g.2 (.hash (.body v))) = some v := by
  obtain ⟨k, γ, e⟩ := hash_get hK h _ nb
  rw [Core.body, e]; rfl
theorem hash_parcel (hK : Keeps) (h : Good g r) (v) (nb : ¬ (r.next g (.hash (.parcel v))).2.bad) :
    (r.next g (.hash (.parcel v))).1.wire (g.2 (.hash (.parcel v))) = some v := by
  obtain ⟨k, γ, e⟩ := hash_get hK h _ nb
  rw [Core.wire, e]; rfl
theorem hash_next (hK : Keeps) (h : Good g r) {V a W} (hV : r.1.script V = some (a, W)) (v) (nb : ¬ (r.next g (.hash (.next V v))).2.bad) :
    (r.next g (.hash (.next V v))).1.script (g.2 (.hash (.next V v))) = some (a, W.push v) := by
  obtain ⟨k, γ, e⟩ := hash_get hK h _ nb
  have := (next_grows (g := g) hK r (.hash (.next V v))).script hV
  rw [script_get, e]
  show Option.map _ (Core.script _ V) = _
  rw [show (Core.sized _ k).script V = _ from this]; rfl
theorem hash_name (hK : Keeps) (h : Good g r) {sid V a W} (hb : r.1.batch sid = some a) (ha : a.1 = .keygen)
    (hV : r.1.script V = some (a, W)) (rho tt) (nb : ¬ (r.next g (.hash (.name sid V rho tt))).2.bad) :
    (r.next g (.hash (.name sid V rho tt))).1.label (g.2 (.hash (.name sid V rho tt))) = some ⟨a.2, W, rho, tt⟩ := by
  obtain ⟨k, γ, e⟩ := hash_get hK h _ nb
  have G := next_grows (g := g) hK r (.hash (.name sid V rho tt))
  have h₁ : (Core.sized _ k).batch sid = _ := G.batch hb
  have h₂ : (Core.sized _ k).within a V = _ := within_eq (G.script hV)
  rw [Core.label, e]
  simp [Core.meaning, h₁, h₂, ha]
theorem law2_hash (F : Fine z z' enc enc₀) {c₀} (B : Books g z enc enc₀ c₀ b d.book b₀) (e : d.core = r.1) (x w) :
    law2 g z enc₀ Γ H E (own z' (hash x)) d w = .pure ((g.2 (.hash x), { d with core := (r.next g (.hash x)).1 }), w) :=
  law2_own F (calm_hash x) B e w
theorem Rel.hash (hK : Keeps) (h : Rel g z enc enc₀ s (b, r) d t b₀) (x : Node p π) (nb : ¬ (r.next g (.hash x)).2.bad) :
    Rel g z enc enc₀ s (b, r.next g (.hash x)) { d with core := (r.next g (.hash x)).1 } t b₀ := h.ev hK (calm_hash (o := false) x) nb
/-- Once the record is bad, nothing more is asked. -/
theorem bad_alike (hK : Keeps) (nb : r.2.bad) (c : Code p π (α × State p π)) (q) : Coupled (Alike g z enc enc₀) 1 0 (law1 g z c (b, r)) q := by
  intro φ φ' _ hφ
  have := lawWith_inv (h := host1 g z) (Inv := fun u => u.2.2.bad) (fun x u hu a ha => by
    rcases x with x | x
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha; exact hu
    · rw [host1, PMF.mem_support_pure_iff] at ha; subst ha; exact next_bad hK _ _ hu) c (s := (b, r)) nb
  rw [one_mul, add_zero, ← mean_const q (mean _ φ)]
  exact mean_mono _ fun a' _ => mean_le _ fun a ha => hφ a a' (.inl (this a ha))
theorem alike_pure {o o' : α} {s' r' d' t' b' b₀'} (h : ¬ r'.2.bad → o = o' ∧ Rel g z enc enc₀ s' (b', r') d' t' b₀') :
    Coupled (Alike g z enc enc₀) 1 0 (PMF.pure ((o, s'), b', r')) (PMF.pure ((o', d'), t', b₀')) :=
  Coupled.pure (by by_cases nb : r'.2.bad; exacts [.inl nb, .inr (h nb)])

/-- The extractor's last steps after a calm move below: the digests of the new transcript and of the new name. -/
def tail (g : Tables p π) (n : ℕ) (f : Face p π) (sid : Digest) (d : Desk p π) (r : Rec p π) (e : Option (Event p))
    (a : Option (Label p π.bare)) : Desk p π × Rec p π := match e with
  | none => ({ d with core := r.1 }, r)
  | some e =>
    let v := g.2 (.hash (.next f.V e)); let r₁ := r.next g (.hash (.next f.V e))
    let r₂ := a.elim r₁ fun a => r₁.next g (.hash (.name sid v a.rho a.t))
    ({ d with core := r₂.1, faces := d.faces.set n { f with V := v } }, r₂)
theorem law2_follow (F : Fine z z' enc enc₀) {c₀} (B : Books g z enc enc₀ c₀ b d.book b₀) (e : d.core = r.1) {n f sid old mv body o t' y' W W'}
    (hc : lawR g z (Links.drive enc₀ Γ H E mv t) b₀ = .pure ((o, t'), b₀)) (hy : t'.procs[n]? = some y')
    (hW : old.script = some W) (hW' : y'.script = some W') :
    law2 g z enc₀ Γ H E (follow z' n f sid old mv body) d (t, b₀) = .pure ((plain o, (tail g n f sid d
      (if body then r.next g (.hash (.body o.values)) else r) W'.rest[W.rest.length]?
      ((t'.disk.filter (·.1 = y'.party)).map (·.2.1))[old.names.length]?).1), t', b₀) := by
  have last : ∀ (d : Desk p π) (r : Rec p π), Books g z enc enc₀ c₀ b d.book b₀ → d.core = r.1 → ∀ (names : List (Label p π.bare)),
      law2 g z enc₀ Γ H E (match W'.rest[W.rest.length]? with
        | some e => do
          let v ← own z' (hash (.next f.V e))
          setFace n { f with V := v }
          match names[old.names.length]? with
          | some a => do let _ ← own z' (hash (.name sid v a.rho a.t)); pure (plain o)
          | _ => pure (plain o)
        | _ => pure (plain o)) d (t', b₀) = .pure ((plain o, (tail g n f sid d r W'.rest[W.rest.length]? names[old.names.length]?).1), t', b₀) := by
    intro d r B e names
    unfold tail
    cases W'.rest[W.rest.length]? with
    | none => cases d; cases e; rfl
    | some ev =>
      dsimp only
      rw [law2_bind, law2_hash F B e, PMF.pure_bind, law2_bind, law2_setFace, PMF.pure_bind]
      cases names[old.names.length]? with
      | none => rfl
      | some a => dsimp only; rw [law2_bind, law2_hash F (r := r.next g (.hash (.next f.V ev))) (by exact B) rfl, PMF.pure_bind]; rfl
  unfold follow
  rw [law2_bind, law2_move, hc, PMF.pure_map, PMF.pure_bind, law2_bind, law2_status hy, PMF.pure_bind]
  simp only [hW, hW']
  cases body
  · exact last d r B e _
  · simp only [if_true]
    rw [law2_bind, law2_hash F B e, PMF.pure_bind]
    exact last _ _ (by exact B) rfl _
theorem Twins.push {c : Core p π} {n x y f sid M a V W v e} (T : Twins g c n x y f) (hb : x.batch = some (sid, M)) (J : Joined g c x y f sid M a)
    (hV : x.seen = some V) (hW : y.script = some W) (hv : c.script v = some (a, W.push e)) :
    Twins g c n { x with seen := some ⟨V.D, V.rest ++ [e], v⟩ } { y with script := some (W.push e) } { f with V := v } := by
  obtain ⟨h, -⟩ | ⟨V', W', h₁, h₂, -, hD, hr, -⟩ := J.seen
  · rw [hV] at h; cases h
  rw [hV] at h₁; rw [hW] at h₂; cases h₁; cases h₂
  refine ⟨T.1, T.2, T.job, T.nonce, T.face, T.same, T.objected, fun h => by simp [hb] at h, fun s' M' h => ?_⟩
  cases hb.symm.trans h
  exact ⟨a, J.batch, J.job, J.members, J.listed, J.own, .inr ⟨_, _, rfl, rfl, hv, hD, by simp [Links.Script.push, hr], rfl⟩, J.said⟩
theorem Joined.say {c : Core p π} {x y f sid M a w w₀ l} (J : Joined g c x y f sid M a) (hw : c.claim a w = some w₀)
    (hl : ∀ W, w₀ = .vouch W → W.rest = l) : Joined g c { x with said := (w, l) :: x.said } { y with said := w₀ :: y.said } f sid M a :=
  ⟨J.batch, J.job, J.members, J.listed, J.own, J.seen, .cons ⟨hw, hl⟩ J.said⟩
theorem Twins.say {c : Core p π} {n x y f sid M a w w₀ l} (T : Twins g c n x y f) (hb : x.batch = some (sid, M)) (J : Joined g c x y f sid M a)
    (hw : c.claim a w = some w₀) (hl : ∀ W, w₀ = .vouch W → W.rest = l) :
    Twins g c n { x with said := (w, l) :: x.said } { y with said := w₀ :: y.said } f :=
  ⟨T.1, T.2, T.job, T.nonce, T.face, T.same, T.objected, fun h => by simp [hb] at h, fun s' M' h => by
    cases hb.symm.trans h; exact ⟨a, J.say hw hl⟩⟩
/-- What is known of a process that runs its program. -/
structure Active (g : Tables p π) (r : Rec p π) (s : State p π) (d : Desk p π) (t : Links.State p π.bare) (n : ℕ) (x : Proc p π)
    (y : Links.Proc p π.bare) (f : Face p π) (sid M M₀ sp V W) : Prop where
  hx : s.procs[n]? = some x
  hy : t.procs[n]? = some y
  hf : d.faces[n]? = some f
  twins : Twins g r.1 n x y f
  batch : x.batch = some (sid, M)
  joined : Joined g r.1 x y f sid M (y.job, M₀)
  members : y.members = some (M₀, sp)
  live : x.halted = false ∧ y.halted = false
  seen : x.seen = some V ∧ y.script = some W
  script : r.1.script V.V = some ((y.job, M₀), W)
  same : W.D = V.D ∧ W.rest = V.rest ∧ f.V = V.V
def runs : Move p π → Prop
  | .parts .. | .sums .. | .coin _ | .vouch _ | .pass .. | .release _ | .take .. | .message .. => True
  | _ => False
theorem active (h : Rel g z enc enc₀ s (b, r) d t b₀) {mv : Move p π} (hm : runs mv)
    (step : ∀ x y f sid M M₀ sp V W, Active g r s d t mv.proc x y f sid M M₀ sp V W →
      Coupled (Alike g z enc enc₀) 1 0 (law1 g z (step enc Γ H E mv.proc x sid M mv s) (b, r)) (law2 g z enc₀ Γ H E (act z' enc mv.proc f sid M
        { script := some W, halted := false, names := (t.disk.filter (·.1 = y.party)).map (·.2.1) } mv) d (t, b₀))) :
    Coupled (Alike g z enc enc₀) 1 0 (law1 g z (drive enc Γ H E mv s) (b, r)) (law2 g z enc₀ Γ H E (mimic z' enc mv) d (t, b₀)) := by
  refine enter h (by rintro _ _ _ rfl; exact hm) (by rintro _ _ rfl; exact hm) (by rintro _ _ _ _ rfl; exact hm)
    fun x y f sid M a hx hy hf T hb J => ?_
  have stay : Coupled (Alike g z enc enc₀) 1 0 (law1 g z (pure (({} : Sent p π), s)) (b, r)) (law2 g z enc₀ Γ H E (pure {}) d (t, b₀)) :=
    Coupled.pure (.inr ⟨rfl, h⟩)
  have hh := T.same.2.2.2.2.2.2
  obtain ⟨sp, hs, -⟩ := J.members
  obtain ⟨j, M₀⟩ := a
  obtain rfl : j = y.job := J.job
  rcases hl : x.halted with _ | _
  · rcases J.seen with ⟨e, e'⟩ | ⟨V, W, e, e', k, q⟩
    · cases mv <;> first | exact hm.elim | (simp only [Hashed.step, act, hl, e, e', Option.isNone_none, or_true, if_true]; exact stay)
    · rw [e', hh, hl]
      exact step x y f sid M M₀ sp V W ⟨hx, hy, hf, T, hb, J, hs, ⟨hl, hh.trans hl⟩, ⟨e, e'⟩, k, q⟩
  · cases mv <;> first | exact hm.elim | (simp only [Hashed.step, act, hl, hh, true_or, if_true]; exact stay)
variable {n : ℕ} {x : Proc p π} {y : Links.Proc p π.bare} {f : Face p π} {sid M M₀ sp V W}
theorem none_after {γ : Type} (l : List γ) : l[l.length]? = none := by simp
/-- The process stays where it is. -/
theorem stays (F : Fine z z' enc enc₀) (h : Rel g z enc enc₀ s (b, r) d t b₀) (A : Active g r s d t n x y f sid M M₀ sp V W) {mv}
    (hc : lawR g z (Links.drive enc₀ Γ H E mv t) b₀ = .pure (({}, t), b₀)) :
    Coupled (Alike g z enc enc₀) 1 0 (.pure (({}, s), b, r)) (law2 g z enc₀ Γ H E (follow z' n f sid
      { script := some W, halted := false, names := (t.disk.filter (·.1 = y.party)).map (·.2.1) } mv) d (t, b₀)) := by
  rw [law2_follow F h.books h.core hc A.hy rfl A.seen.2, none_after]
  refine alike_pure fun _ => ⟨rfl, ?_⟩
  have : d = { d with core := r.1 } := by cases d; cases h.core; rfl
  exact this ▸ h
/-- The process takes in one event. -/
theorem goes (F : Fine z z' enc enc₀) (h : Rel g z enc enc₀ s (b, r) d t b₀) (A : Active g r s d t n x y f sid M M₀ sp V W) {mv e}
    (hc : lawR g z (Links.drive enc₀ Γ H E mv t) b₀ = .pure (({}, { t with procs := t.procs.set n { y with script := some (W.push e) } }), b₀)) :
    Coupled (Alike g z enc enc₀) 1 0 (.pure (({},
      { s with procs := s.procs.set n { x with seen := some ⟨V.D, V.rest ++ [e], g.2 (.hash (.next V.V e))⟩ } }),
      b, r.next g (.hash (.next V.V e))))
      (law2 g z enc₀ Γ H E (follow z' n f sid
        { script := some W, halted := false, names := (t.disk.filter (·.1 = y.party)).map (·.2.1) } mv) d (t, b₀)) := by
  rw [law2_follow F h.books h.core hc (List.getElem?_set_self (List.getElem?_eq_some_iff.1 A.hy).1) rfl rfl]
  simp only [Links.Script.push, List.getElem?_concat_length, none_after, tail, Option.elim_none, Bool.false_eq_true, if_false]
  rw [A.same.2.2]
  refine alike_pure fun nb => ⟨rfl, ?_⟩
  have G := next_grows (g := g) F.keeps r (.hash (.next V.V e))
  exact (h.ev F.keeps (calm_hash (o := false) (.next V.V e)) nb).set A.hx
    ((A.twins.mono G).push A.batch (A.joined.mono G) A.seen.1 A.seen.2 (hash_next F.keeps h.good A.script e nb))
theorem law1_go (k : Digest → α) (w : Node p π) : law1 g z (k <$> hash w) (b, r) = .pure (k (g.2 (.hash w)), b, r.next g (.hash w)) :=
  law1_calm (o := false) (.map _ (calm_hash w)) b r
end Gyre.Links.Hashed
