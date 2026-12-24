import Model.PA.Mono
namespace E2E.PA
open Lean.Grind MM Fields Classical Skel
open MM.Share (groups)

variable {U : Setup} {E : Env} {cap : Caps} {s : World} {h : VH} {t n : Nat} {ns : Id → Nat}

abbrev Wins (cap : Caps) : Bool → VH → Prop := fun x h => x = true → ∃ j, j < cap.kg ∧ Won j h

theorem safe_askBit {q : VQ} (hl : Legal E h cap q) (hw : ∃ j, j < cap.kg ∧ Won j ((q, .bit true) :: h)) :
    Safe E cap (askBit q) h (Wins cap) := by
  unfold askBit
  refine And.intro hl fun a _ => ?_
  cases a with
  | bit b => intro hb; cases hb; exact hw
  | _ => exact safe_fail

theorem Inv.index (I : Inv U E s h cap) {r i c} (hr : s.runs[n]? = some r) (hk : r.hd.kind = .keygen) (hp : h.Passed n i c) :
    ∃ j, j < cap.kg ∧ (h.firsts .keygen)[j]? = some n := by
  have m : n ∈ h.firsts .keygen := hk ▸ mem_firsts hp (I.1.par hr)
  obtain ⟨j, e⟩ := List.mem_iff_getElem?.1 m
  exact ⟨j, Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 e).1 I.general.2.2, e⟩

theorem Core.diskFact (I : Core U E s h) {m j p k d} (x : h.Stored m j p k d) : DiskFact U E s h m j p k d :=
  let ⟨_, y⟩ := x; I.calls _ y
theorem Core.formFact (I : Core U E s h) {i w v} (x : h.Formed n i w v) : FormFact U s n i w := (I.calls _ x).2

theorem Core.key_unique (I : Core U E s h) {r i p k d i' p' k' d'} (hr : s.runs[n]? = some r) (hk : r.hd.kind = .keygen)
    (x : h.Stored n i p k d) (y : h.Stored n i' p' k' d') : k = k' := by
  obtain ⟨_, r1, _, _, _, e1, _, _, _, c1, _⟩ := I.diskFact x
  obtain ⟨_, r2, _, _, _, e2, _, _, _, c2, _⟩ := I.diskFact y
  rw [hr] at e1 e2; cases e1; cases e2
  rcases c1 with ⟨_, _, _, e, tt, a1, l1, t1⟩ | ⟨c, _⟩
  · rcases c2 with ⟨_, _, _, e', tt', a2, l2, t2⟩ | ⟨c, _⟩
    · have ok := par_ok (I.heads r (List.mem_of_getElem? hr))
      obtain ⟨j, hj⟩ := hon_exists ok
      obtain ⟨P1, cs1, ⟨u, ns, p1, p2, p3⟩, q1, _, ρ1, d1⟩ := I.formFact (a1 j hj)
      obtain ⟨P2, cs2, at2, q2, _, ρ2, d2⟩ := I.formFact (a2 j hj)
      cases I.atRun_unique p1 p2 (p3 ▸ at2)
      rw [q1] at q2; cases q2
      have eρ : k.ρ = k'.ρ := ρ1.trans ρ2.symm
      have ed : d = d' := d1.trans d2.symm
      subst ed
      rw [← eρ] at a2
      cases LongQ.unique ok l1 l2 fun j hj => I.once _ _ (.tz k.ρ d) _ _ True.intro (a1 j hj) (a2 j hj)
      obtain ⟨a, b⟩ := k
      obtain ⟨a', b'⟩ := k'
      cases eρ
      exact congrArg _ (t1.trans t2.symm)
    · rw [hk] at c; cases c
  · rw [hk] at c; cases c

theorem Core.root_key (I : Core U E s h) {m : Nat} (x : h.Root m n) : ∀ r, s.runs[m]? = some r →
    m = n ∨ (r.hd.kind ≠ .keygen ∧ ∃ k, r.hd.kh = some k ∧ ∃ i p d, h.Stored n i p k d) := by
  induction x with
  | self _ _ => exact fun _ _ => Or.inl rfl
  | step hp _ ih =>
    intro r hr
    obtain ⟨nk, kh, j, p, dk, ⟨_, r1, _, _, _, e1, _, _, _, c, _⟩, _⟩ := I.parent hr hp
    refine Or.inr ⟨nk, _, kh, ?_⟩
    rcases ih r1 e1 with rfl | ⟨nk1, k1, kh1, st⟩
    · obtain ⟨_, p', j', _, st⟩ := hp; exact ⟨j', p', _, st⟩
    · rcases c with ⟨c, _⟩ | ⟨_, _, _, c⟩
      · exact absurd c nk1
      · rw [c] at kh1; cases kh1; exact st

theorem safe_forged (I : Inv U E s h cap) (o) : Safe E cap (forged (Signed U) o s) h (Wins cap) := by
  unfold forged
  split
  · next n e =>
    have b0 := List.find?_some e
    have b : Born s n o.1 := of_decide_eq_true b0
    obtain ⟨⟨p, hw⟩, r, hr, hk⟩ := b
    obtain ⟨i, d, st⟩ : ∃ i d, h.Stored n i p o.1 d := I.1.log _ hw
    split
    · intro x; cases x
    · next ns =>
      obtain ⟨_, _, _, _, _, _, _, _, ⟨c0, hp⟩, _⟩ := I.1.diskFact st
      have g := I.general
      refine safe_askBit ⟨g.1, g.2.1, g.2.2, ⟨i, p, d, st⟩, .self (I.1.par hr) hk, fun m j J M v rt fm eM => ns ?_⟩
        (I.index hr hk hp)
      obtain ⟨r', c, hr', kb, ab⟩ := I.1.formFact fm
      rcases I.1.root_key rt r' hr' with rfl | ⟨_, k', kh, i', p', d', st'⟩
      · rw [hr] at hr'; cases hr'; rw [hk] at kb; cases kb
      · cases I.1.key_unique hr hk st st'
        exact ⟨m, r', _, j, J, c, hr', kb, kh, rfl, eM ▸ ab⟩
  · intro x; cases x

theorem safe_guessed (I : Inv U E s h cap) (o) : Safe E cap (guessed o s) h (Wins cap) := by
  unfold guessed
  split
  · next n e =>
    obtain ⟨r, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨dk, e3, e4⟩ := Option.bind_eq_some_iff.1 e1
    obtain ⟨hn, e5, _⟩ := List.idxOf?_eq_some_iff.1 e2
    have hr : s.runs[n]? = some r := List.getElem?_eq_some_iff.2 ⟨hn, e5⟩
    obtain ⟨m, j, d, st⟩ := I.1.disk _ _ e3
    obtain ⟨dk', _, _, f1, _, _, _, _, _, _, n', r', f2, f3, rt, hk, i, c, hp⟩ := I.1.diskFact st
    rw [e3] at f1; cases f1
    rw [e4] at f2; cases f2
    cases (List.getElem?_inj hn I.1.nodup).1 (hr.trans f3.symm)
    have g := I.general
    exact safe_askBit ⟨g.1, g.2.1, g.2.2, m, j, _, d, st, rt, fun x => absurd rfl x⟩ (I.index hr hk hp)
  · intro x; cases x

end E2E.PA
