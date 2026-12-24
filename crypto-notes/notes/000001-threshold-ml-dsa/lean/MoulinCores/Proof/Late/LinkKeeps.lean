import MoulinCores.Proof.Late.LinkRel

/-! # The relation after a call that draws or changes a secret -/
noncomputable section
namespace MoulinCores.Late
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {N : Counts} {key : Key}

theorem noiseCell_congr {s s' : Pub p} {a : Name} (h1 : s'.seen.plan a = s.seen.plan a) (h2 : s'.seen.moves a = s.seen.moves a)
    (h3 : s'.base a = s.base a) : s'.noiseCell a = s.noiseCell a := by
  funext x U cs; simp only [Pub.noiseCell, h1, h2, h3]
theorem gap_congr {s s' : Pub p} {a : Name} (h1 : s'.seen.plan a = s.seen.plan a) (h2 : s'.seen.turn a = s.seen.turn a)
    (h3 : s'.grid a = s.grid a)
    (h4 : ∀ b, s'.seen.births ((s.seen.plan a).born b, b) = s.seen.births ((s.seen.plan a).born b, b)) : s'.gap a = s.gap a := by
  funext cs i; simp only [Pub.gap, h1, h2, h3, Plan.block, h4]
theorem kept_congr {s s' : Pub p} {V V' : Vault p} {a : Name} (h1 : s'.seen.plan a = s.seen.plan a)
    (h2 : ∀ b, V'.cores ((s.seen.plan a).born b, b) = V.cores ((s.seen.plan a).born b, b)) : kept s' V' a = kept s V a := by
  funext b; simp only [kept, h1, h2]
theorem off {T : Cells p} {z y : Cell p} {v} (h : y ≠ z) : update T z v y = T y := update_of_ne h _ _
theorem noiseCell_ne {s : Pub p} {a x U cs} {z : Cell p} (h : ∀ π u x Ω, Cell.noi a π u x Ω ≠ z) : s.noiseCell a x U cs ≠ z := h _ _ _ _

namespace Link
variable {s : Pub p} {V : Vault p} {T : Cells p} (h : Link key s V T)
include h
theorem keepsNonce {n known} (al : s.seen.Allows N (.nonce n known)) (x : Vec 5 ℤ) (e r : Fin 256 → Short)
    (hr : r = (fun i => (cross x key.2.1 i : Short)) - ∑ U, known U - e) :
    Link key (s.note (.nonce n known) e) { V with nonces := update V.nonces n ⟨⟨known, e⟩, x, r⟩ } (update T (.x n) (some { x := x })) where
  sound := h.sound.note al e
  nonce m c hm := by
    by_cases em : m = n
    · subst em
      obtain rfl : (⟨known, e⟩ : Cover) = c := by simpa [Pub.note, Seen.note] using hm
      simp [hr]
    · have := h.nonce m c (by simpa [Pub.note, Seen.note, update_of_ne em] using hm)
      rw [off (by simpa using em)]; simp only [update_of_ne em]; exact this
  noNonce m hm := by
    have em : m ≠ n := by rintro rfl; simp [Pub.note, Seen.note] at hm
    rw [off (by simpa using em)]; exact h.noNonce m (by simpa [Pub.note, Seen.note, update_of_ne em] using hm)
  kit κ kn hκ := by rw [off (by simp), off (by simp)]; exact h.kit κ kn hκ
  noKit κ hκ := by rw [off (by simp), off (by simp)]; exact h.noKit κ hκ
  core b v hb := by rw [off (by simp)]; exact h.core b v hb
  noCore b v hb := by rw [off (by simp)]; exact h.noCore b v hb
  plan a ha := by rw [off (by simp)]; exact h.plan a ha
  noPlan a ha := by rw [off (by simp)]; exact h.noPlan a ha
  noNoise a ha π u x Ω := by rw [off (by simp)]; exact h.noNoise a ha π u x Ω
  terms := h.terms
  noise a ha he := by
    have ne : (s.seen.plan a).nonce ≠ n := fun e => (h.sound.planned a ha).1 (e ▸ al)
    rw [off (noiseCell_ne (by simp))]
    show T (s.noiseCell a (update V.nonces n _ (s.seen.plan a).nonce).x _ _) = _
    rw [update_of_ne ne]; exact h.noise a ha he
  round := h.round

theorem keepsKit {κ known} (al : s.seen.Allows N (.kit κ known)) (f : Fp) (E : ℕ) :
    Link key (s.note (.kit κ known) ()) { V with kits := update V.kits κ ⟨known, f, E⟩ }
      (update (update T (.hid κ) (some { f := f })) (.coin κ) (some { n := E })) where
  sound := h.sound.note al ()
  nonce m c hm := by rw [off (by simp), off (by simp)]; exact h.nonce m c hm
  noNonce m hm := by rw [off (by simp), off (by simp)]; exact h.noNonce m hm
  kit m kn hm := by
    by_cases em : m = κ
    · subst em
      obtain rfl : known = kn := by simpa [Pub.note, Seen.note] using hm
      rw [off (by simp)]; simp
    · have := h.kit m kn (by simpa [Pub.note, Seen.note, update_of_ne em] using hm)
      rw [off (by simp), off (by simpa using em), off (by simpa using em), off (by simp)]; simp only [update_of_ne em]; exact this
  noKit m hm := by
    have em : m ≠ κ := by rintro rfl; simp [Pub.note, Seen.note] at hm
    rw [off (by simp), off (by simpa using em), off (by simpa using em), off (by simp)]
    exact h.noKit m (by simpa [Pub.note, Seen.note, update_of_ne em] using hm)
  core b v hb := by rw [off (by simp), off (by simp)]; exact h.core b v hb
  noCore b v hb := by rw [off (by simp), off (by simp)]; exact h.noCore b v hb
  plan a ha := by rw [off (by simp), off (by simp)]; exact h.plan a ha
  noPlan a ha := by rw [off (by simp), off (by simp)]; exact h.noPlan a ha
  noNoise a ha π u x Ω := by rw [off (by simp), off (by simp)]; exact h.noNoise a ha π u x Ω
  terms := h.terms
  noise a ha he := by rw [off (noiseCell_ne (by simp)), off (noiseCell_ne (by simp))]; exact h.noise a ha he
  round := h.round

theorem keepsBlock {b v} (al : s.seen.Allows N (.block b v)) (c : Vec 6 Fq × p.Coins) :
    Link key (s.note (.block b v) ()) { V with cores := update V.cores b ⟨v, c.1, c.2⟩ } (update T (.core b v) (some { core := c })) := by
  have ne {a} (ha : s.seen.plans a ≠ none) (l) : ((s.seen.plan a).born l, l) ≠ b := fun e => (h.sound.planned a ha).2.1 l (e ▸ al)
  have same {a} (ha : s.seen.plans a ≠ none) :
      kept (s.note (.block b v) ()) { V with cores := update V.cores b ⟨v, c.1, c.2⟩ } a = kept s V a :=
    kept_congr rfl fun l => update_of_ne (ne ha l) _ _
  exact {
    sound := h.sound.note al ()
    nonce m c hm := by rw [off (by simp)]; exact h.nonce m c hm
    noNonce m hm := by rw [off (by simp)]; exact h.noNonce m hm
    kit κ kn hκ := by rw [off (by simp), off (by simp)]; exact h.kit κ kn hκ
    noKit κ hκ := by rw [off (by simp), off (by simp)]; exact h.noKit κ hκ
    core m w hm := by
      by_cases em : m = b
      · subst em
        obtain rfl : v = w := by simpa [Pub.note, Seen.note] using hm
        simp [coreVal]
      · have := h.core m w (by simpa [Pub.note, Seen.note, update_of_ne em] using hm)
        rw [off (by simp [em])]; simp only [update_of_ne em]; exact this
    noCore m w hm := by
      have em : m ≠ b := by rintro rfl; simp [Pub.note, Seen.note] at hm
      rw [off (by simp [em])]; exact h.noCore m w (by simpa [Pub.note, Seen.note, update_of_ne em] using hm)
    plan a ha := by rw [off (by simp)]; exact h.plan a ha
    noPlan a ha := by rw [off (by simp)]; exact h.noPlan a ha
    noNoise a ha π u x Ω := by rw [off (by simp)]; exact h.noNoise a ha π u x Ω
    terms := h.terms
    noise a ha he := by rw [off (noiseCell_ne (by simp)), same ha]; exact h.noise a ha he
    round a ha := by
      have pl := h.sound.plan_of_turn ha
      rw [same pl, gap_congr (s := s) (s' := s.note (.block b v) ()) (a := a) rfl rfl rfl fun l => update_of_ne (ne pl l) _ _]; exact h.round a ha }

theorem keepsStart {a π} (al : s.seen.Allows N (.start a π)) (U : Dither) :
    Link key (s.note (.start a π) ()) { V with tries := update V.tries a { plan := π, dither := U } } (update T (.dit a) (some { w := U })) := by
  have so := h.sound.note al ()
  have u := h.sound.unplanned a al.1
  have self : (s.note (.start a π) ()).seen.plan a = π := plan_start_self
  have opn : (s.note (.start a π) ()).seen.entered a ≠ ((s.note (.start a π) ()).seen.plan a).honest := by
    have := (so.planned a (by simp [Pub.note, Seen.note])).2.2
    exact fun e => this.ne_empty (e.symm.trans u.1)
  have other {b} (e : b ≠ a) : (s.note (.start a π) ()).seen.plan b = s.seen.plan b ∧
      (s.note (.start a π) ()).seen.plans b = s.seen.plans b := ⟨plan_start e, update_of_ne e _ _⟩
  have kp {b} (e : b ≠ a) : kept (s.note (.start a π) ()) { V with tries := update V.tries a { plan := π, dither := U } } b = kept s V b :=
    kept_congr (other e).1 fun _ => rfl
  exact {
    sound := so
    nonce m c hm := by rw [off (by simp)]; exact h.nonce m c hm
    noNonce m hm := by rw [off (by simp)]; exact h.noNonce m hm
    kit κ kn hκ := by rw [off (by simp), off (by simp)]; exact h.kit κ kn hκ
    noKit κ hκ := by rw [off (by simp), off (by simp)]; exact h.noKit κ hκ
    core b v hb := by rw [off (by simp)]; exact h.core b v hb
    noCore b v hb := by rw [off (by simp)]; exact h.noCore b v hb
    plan b hb := by
      by_cases e : b = a
      · subst e; rw [self]; simp only [update_self, true_and, and_true]; exact u.1.symm
      · rw [off (by simpa using e), (other e).1]; simp only [update_of_ne e]; exact h.plan b ((other e).2 ▸ hb)
    noPlan b hb := by
      have e : b ≠ a := by rintro rfl; simp [Pub.note, Seen.note] at hb
      rw [off (by simpa using e)]; exact h.noPlan b ((other e).2 ▸ hb)
    noNoise b hb π u x Ω := by
      rw [off (by simp)]
      by_cases e : b = a
      · exact h.noNoise b (.inl (e ▸ al.1)) π u x Ω
      · rw [(other e).1, (other e).2] at hb; exact h.noNoise b hb π u x Ω
    terms b hb he := by
      by_cases e : b = a
      · subst e; simp only [update_self]; exact u.2.1.symm
      · rw [(other e).1] at he; simp only [update_of_ne e]; exact h.terms b ((other e).2 ▸ hb) he
    noise b hb he := by
      have e : b ≠ a := by rintro rfl; exact opn he
      rw [off (noiseCell_ne (by simp)), noiseCell_congr (s := s) (other e).1 rfl rfl, kp e,
        (other e).1]
      rw [(other e).1] at he
      simp only [update_of_ne e]; exact h.noise b ((other e).2 ▸ hb) he
    round b hb := by
      have e : b ≠ a := by rintro rfl; exact hb u.2.2.1
      rw [gap_congr (s := s) (other e).1 rfl rfl fun _ => rfl, kp e]
      simp only [update_of_ne e]; exact h.round b hb }

theorem keepsRound {a J υ v} (al : s.seen.Allows N (.round a J υ v)) (x : Vec 6 Fq) (w : High)
    (hx : x = fun i => (V.cores ((V.tries a).plan.block i)).residue i + 16 * p.moved J i)
    (hw : w = fun i => (V.tries a).dither i + υ i - p.lift (V.cores ((V.tries a).plan.block i)).named v J
      (V.cores ((V.tries a).plan.block i)).residue (V.cores ((V.tries a).plan.block i)).coins i) :
    Link key (s.note (.round a J υ v) ()) { V with tries := update V.tries a { V.tries a with point := x, arc := w } } T := by
  refine { h with sound := h.sound.note al (), plan := fun b hb => ?_, terms := fun b hb he => ?_, noise := fun b hb he => ?_
                  round := fun b hb => ?_ }
  · by_cases e : b = a
    · subst e; simp only [update_self]; exact h.plan b hb
    · simp only [update_of_ne e]; exact h.plan b hb
  · have e : b ≠ a := by rintro rfl; exact he al.2.1
    simpa [Pub.note, Seen.note, update_of_ne e] using h.terms b hb he
  · by_cases e : b = a
    · subst e; simp only [update_self]; exact h.noise b hb he
    · simp only [update_of_ne e]; exact h.noise b hb he
  · by_cases e : b = a
    · subst e
      simp only [update_self, hx, hw, (h.plan b al.1).1]
      refine ⟨funext fun i => by simp [Pub.note, Pub.residue, kept, coreVal, Plan.block, Seen.note, Seen.plan], funext fun i => ?_⟩
      have := (h.block ((h.sound.planned b al.1).2.1 (p.slot i))).2
      simp only [Plan.block, this, Pi.add_apply, Pub.gap, add_sub_assoc]
      simp [Pub.note, kept, coreVal, Seen.note, Seen.plan]
    · have t : s.seen.turn b ≠ none := by simpa [Pub.note, Seen.note, update_of_ne e] using hb
      have g : (s.note (.round a J υ v) ()).grid b = s.grid b := update_of_ne e _ _
      rw [gap_congr (s := s) (s' := s.note (.round a J υ v) ()) (a := b) rfl (update_of_ne e _ _) g fun _ => rfl, g]
      simp only [update_of_ne e]; exact h.round b t

/-- An entry. The table may gain cells for the noise of this attempt. -/
theorem keepsEnter {a j R u} (al : s.seen.Allows N (.enter a j R u)) (d : Vec 6 Fq) (y : Pair) (T' : Cells p)
    (same : ∀ z, (∀ π u x Ω, z ≠ .noi a π u x Ω) → T' z = T z)
    (opn : insert j (s.seen.entered a) ≠ (s.seen.plan a).honest → T' = T)
    (shut : insert j (s.seen.entered a) = (s.seen.plan a).honest → T' ((s.note (.enter a j R u) d).noiseCell a
      (V.nonces (s.seen.plan a).nonce).x (V.tries a).dither (kept s V a)) = some { y := y }) :
    Link key (s.note (.enter a j R u) d) { V with tries := update V.tries a { V.tries a with
      entered := insert j (V.tries a).entered, noise := y, terms := (V.tries a).terms + d } } T' := by
  have pl := h.sound.plan_of_honest al.1
  have ne : s.seen.entered a ≠ (s.seen.plan a).honest := fun e => al.2 (e ▸ al.1)
  have ent : (s.note (.enter a j R u) d).seen.entered a = insert j (s.seen.entered a) := update_self ..
  have other {b} (e : b ≠ a) : (s.note (.enter a j R u) d).seen.entered b = s.seen.entered b := update_of_ne e _ _
  exact {
    sound := h.sound.note al d
    nonce m c hm := by rw [same _ (by simp)]; exact h.nonce m c hm
    noNonce m hm := by rw [same _ (by simp)]; exact h.noNonce m hm
    kit κ kn hκ := by rw [same _ (by simp), same _ (by simp)]; exact h.kit κ kn hκ
    noKit κ hκ := by rw [same _ (by simp), same _ (by simp)]; exact h.noKit κ hκ
    core b v hb := by rw [same _ (by simp)]; exact h.core b v hb
    noCore b v hb := by rw [same _ (by simp)]; exact h.noCore b v hb
    plan b hb := by
      rw [same _ (by simp)]
      by_cases e : b = a
      · subst e; have := h.plan b hb
        simp only [update_self, ent]; exact ⟨this.1, by rw [this.2.1], this.2.2⟩
      · rw [other e]; simp only [update_of_ne e]; exact h.plan b hb
    noPlan b hb := by rw [same _ (by simp)]; exact h.noPlan b hb
    noNoise b hb π u x Ω := by
      by_cases e : b = a
      · subst e
        rw [opn (ent ▸ hb.resolve_left pl)]; exact h.noNoise b (.inr ne) π u x Ω
      · rw [same _ (by simp [e])]; rw [other e] at hb; exact h.noNoise b hb π u x Ω
    terms b hb he := by
      by_cases e : b = a
      · subst e
        rw [ent] at he
        have he : insert j (s.seen.entered b) ≠ (s.seen.plan b).honest := he
        simp [Pub.note, Seen.note, he, h.terms b hb ne]
      · rw [other e] at he
        simpa [Pub.note, Seen.note, update_of_ne e] using h.terms b hb he
    noise b hb he := by
      by_cases e : b = a
      · subst e; simp only [update_self]; exact shut (ent ▸ he)
      · rw [other e] at he
        rw [same _ fun _ _ _ _ => noiseCell_ne (by simp [e]),
          noiseCell_congr (s := s) (s' := s.note (.enter a j R u) d) (a := b) rfl (update_of_ne e _ _) (update_of_ne e _ _)]
        simp only [update_of_ne e]; exact h.noise b hb he
    round b hb := by
      have e : b ≠ a := by rintro rfl; exact hb (h.sound.turn_of_enter al.1 al.2)
      simp only [update_of_ne e]; exact h.round b hb }
end Link

end MoulinCores.Late
