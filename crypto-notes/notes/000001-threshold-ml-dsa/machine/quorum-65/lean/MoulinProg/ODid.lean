import MoulinProg.OPhase0
/-! Steps that keep the process alive in state 4. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle) {o : Ops} {W : Num → Com} {U : Setup} {P : SP} {rid : Y} {pub sec hd sx ks : Vec} {V I : List Nat} {e x t : Nat} {φ : RPhase}

/-- A live process that is ready. -/
structure Up (W : Num → Com) (U : Setup) (o : Ops) (P : SP) (rid : Y) (pub sec : Vec) : Prop where
  st : St4 eng W U P pub sec
  live : Live U P pub sec
  keyed : Keyed U P rid pub sec
  ready : Ready o U P rid pub sec 75048
/-- A procedure has done the step r of the entry a: reveals, the reply of l bytes in out, and the new store. -/
def Did (W : Num → Com) (U : Setup) (o : Ops) (a : Moulin.Entry) (r : Spec.Res) (pub pub' sec' : Vec) (l : Nat) (ms : Events) : Prop :=
  (∃ rv : List (List Nat), ms = rv.map .reveal ∧ rv <+: shown a r.1) ∧ l = (outOf r.1).length ∧ Has pub' (104704 + word pub 6832) (outOf r.1) ∧
    r.2.2 = none ∧ (∀ d n k y, r.1 ≠ .report d n k y) ∧ rd pub' 0 = 4 ∧ word pub' 6832 = word pub 6832 ∧
    Rep eng W U o (some r.2.1) (pub'.toList, sec'.toList)
theorem Did.acts {a : Moulin.Entry} {r : Spec.Res} {pub' sec' : Vec} {l : Nat} {ms : Events} (h : Did W U o a r pub pub' sec' l ms) :
    Acts W (Rep eng W U o) a (pub.toList, sec.toList) r
      (ms ++ [.commit (pub'.toList, sec'.toList), .reply (slice pub' (104704 + word pub 6832) l).toList []]) := by
  obtain ⟨⟨rv, rfl, h1⟩, rfl, h3, h4, h5, h6, -, h8⟩ := h
  rw [h3.slice]
  exact acts_of rv h1 (by rw [h4]) (fun x e => by rw [h4] at e; cases e) h8 (fun d n k y e => absurd e (h5 d n k y))
    fun pk c => absurd c (not_born (by rw [h6]; decide) pk)
/-- Only out has changed, or the room of the challenges of an entry that has none yet. -/
theorem Up.same (h : Up W U o P rid pub sec) {pub' : Vec} (hp : pub'.size = pub.size ∧ Bnd pub' 256)
    (k : ∀ z, z < 104704 + word pub 6832 → rd pub' z = rd pub z ∨ ∃ t φ, P.phases[t]? = some φ ∧ φ.r = 1 ∧ data t ≤ z ∧ z < data t + 1536) :
    Up W U o P rid pub' sec := by
  obtain ⟨b, cs, k0, e1, e2, e3, sh, hw, hx⟩ := h.ready.batch
  have sz := h.st.sizes
  obtain ⟨c1, c2, c3⟩ := sh.count sz.1
  have z1 := sz.1
  have z2 := sz.2.1
  have lt : ∀ {t φ}, P.phases[t]? = some φ → t < 24 := fun e => by
    have := (List.getElem?_eq_some_iff.1 e).1
    rw [sh.phases.1] at this; omega
  have e : ∀ z, z < 104704 + 219168 → (∀ t, t < 24 → z < data t ∨ data t + 1536 ≤ z) → rd pub' z = rd pub z := fun z a g =>
    (k z (by omega)).elim id fun ⟨t, φ, m, _, x⟩ => by have := g t (lt m); omega
  have lo : ∀ z, z < 22784 → rd pub' z = rd pub z := fun z a => e z (by omega) fun t _ => by unfold data; omega
  have y : ∀ z : Y, (bytesOf z).length = 64 := fun z => by simp [bytesOf]
  have s' : Shown U P ((U.par P.hd).valid cs) pub' := by
    refine ⟨⟨sh.valid.1.keep hp.1 fun z _ _ => lo z (by omega), sh.valid.2⟩, fun c hc => (lo _ (by omega)).trans (sh.codes c hc),
      ⟨sh.phases.1.trans (lo _ (by omega)).symm, fun t φ hφ => ?_⟩, sh.apart, fun t φ hφ => ?_, fun p hp => ?_⟩
    · have a := sh.phases.2 t φ hφ
      have l := lt hφ
      have hI := (sh.apart.shape φ (List.mem_of_getElem? hφ)).1
      have n1 := length_nonces φ.I
      have n4 := hI.2.2.1
      have en : entry t + 256 ≤ 22784 := by unfold entry; omega
      refine ⟨(lo _ (by omega)).trans a.over, a.same hI hp.1 fun z _ _ => lo z (by omega), fun c => ?_⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a.live c
      refine ⟨(lo _ (by omega)).trans a1, a2.keep hp.1 fun z _ h2 => lo z (by rw [y] at h2; omega),
        a3.keep hp.1 fun z _ h2 => lo z (by rw [y] at h2; omega), fun r => ⟨(a4 r).1, (a4 r).2.1.keep hp.1 fun z h1 h2 => ?_, (a4 r).2.2⟩,
        fun r => ⟨(a5 r).1, (a5 r).2.keep hp.1 fun z h1 h2 => ?_⟩, fun r => ⟨(a6 r).1, (a6 r).2.1.keep hp.1 fun z _ h2 =>
          lo z (by rw [(a6 r).1] at h2; omega), (a6 r).2.2.keep hp.1 fun z h1 h2 => ?_⟩⟩
      · have := (a4 r).1
        rw [length_chals] at h2
        refine (k z (by unfold data at h2; omega)).elim id fun ⟨s, ψ, m, r1, x⟩ => ?_
        obtain rfl : s = t := by unfold data at x h1 h2; omega
        cases hφ.symm.trans m
        omega
      · have := (a4 (by omega)).1
        rw [length_body, (a5 r).1.1, (a5 r).1.2, lenP] at h2
        dsimp only at h2
        unfold data at h1 h2
        exact e z (by omega) fun s _ => by unfold data; omega
      · rw [y] at h2
        unfold data at h1 h2
        exact e z (by omega) fun s _ => by unfold data; omega
    · have := (sh.apart.shape φ (List.mem_of_getElem? hφ)).2.1
      exact (lo _ (by omega)).trans (sh.index.1 t φ hφ)
    · rw [lo _ (by omega)]; exact sh.index.2 p hp
  have l := h.live
  have g := h.keyed
  exact ⟨h.st.keep P.phases P.unused P.psk P.dead hp ⟨rfl, h.st.base.bnd.2⟩ (fun z _ _ => lo z (by omega)) (fun _ _ => rfl) fun _ _ _ => rfl,
    ⟨l.alive, (lo _ (by omega)).trans l.round, l.share⟩,
    ⟨⟨g.rid_eq.1, g.rid_eq.2.keep hp.1 fun z _ h2 => lo z (by rw [y] at h2; omega)⟩, g.th.keep hp.1 fun z _ h2 => lo z (by rw [y] at h2; omega), g.pk, g.sk⟩,
    ⟨⟨b, cs, k0, e1, e2, e3, s', hw.keep hp.1 fun z _ _ => e z (by omega) fun s _ => by unfold data; omega, hx⟩, h.ready.priv, h.ready.atts, h.ready.sums⟩⟩
theorem Up.rep (h : Up W U o P rid pub sec) : Rep eng W U o (some P) (pub.toList, sec.toList) := 
  h.st.live h.live h.keyed P.phases P.unused P.psk ⟨rfl, h.st.base.bnd.1⟩ ⟨rfl, h.st.base.bnd.2⟩ (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) h.ready
/-- A step sets phase t to φ' and the unused items to un. -/
theorem Up.set (h : Up W U o P rid pub sec) {pub' sec' : Vec} {φ' : RPhase} {cs : List Common} {as ts ns un : List Nat} (hc : P.cs = some cs)
    (hφ : P.phases[t]? = some φ ∧ φ.over = false) (hI : φ'.I = φ.I ∧ (φ'.over = false → φ.r < φ'.r))
    (hu : ∀ c ∈ un, c ∈ P.unused ∨ (c < 1024 ∧ c % 32 ∈ nonces φ.I))
    (ha : ∀ a ∈ as, a ∈ nonces φ.I ∧ φ'.over = true ∧ ∀ c ∈ un, c < 1024 → c % 32 ≠ a)
    (ht : (∀ u ∈ ts, u ∈ kitsOf ((U.par P.hd).valid cs) φ.I) ∧ (∀ n ∈ ns, n = phNo φ.I) ∧ ((ts = [] ∧ ns = []) ∨ φ'.over = true ∨ φ'.r = 3))
    (a : PhAfter U P { P with phases := P.phases.set t φ', unused := un } ((U.par P.hd).valid cs) as ts ns pub sec pub' sec') :
    Rep eng W U o (some { P with phases := P.phases.set t φ', unused := un }) (pub'.toList, sec'.toList) ∧ rd pub' 0 = 4 ∧
      word pub' 6832 = word pub 6832 := by
  obtain ⟨b, cs', k0, e1, e2, e3, sh, hw, hx⟩ := h.ready.batch
  cases hc.symm.trans e1
  have sz := h.st.sizes
  have ok := h.st.base.adm.ok
  have et := (sh.place sz.1 ⟨h.st.base.size.1, h.st.base.bnd.1⟩ hφ.1).2.2.2.2.small
  exact ⟨h.st.live h.live h.keyed _ un P.psk a.hp a.hs (fun z _ _ => a.head z (by omega)) a.keys
    (a.room ok b sz (fun x hx => et.1 x (ha x hx).1) (fun x hx => et.2.1 x (ht.1 x hx)) fun x hx => by rw [ht.2.1 x hx]; exact et.2.2)
    (ready_set h.ready ok sz hc hφ hI hu ha ht a), (a.head 0 (by omega)).trans h.st.four, word_keep fun z _ _ => a.head z (by omega)⟩
/-- A step that leaves the state of the specification alone and has no reply. -/
theorem Up.idle (h : Up W U o P rid pub sec) {pub₀ : Vec} {a : Moulin.Entry} {m : RAns K} {rv : List (List Nat)} (hw : word pub 6832 = word pub₀ 6832)
    (h1 : rv <+: shown a m) (h2 : outOf m = []) (h3 : ∀ d n k y, m ≠ .report d n k y) : Did W U o a (m, P, none) pub₀ pub sec 0 (rv.map .reveal) := by
  have := h.st.sizes.2.2.1
  refine ⟨⟨rv, rfl, h1⟩, ?_, ?_, rfl, h3, h.st.four, hw, h.rep⟩ <;> dsimp only <;> rw [h2]
  · rfl
  · exact has_iff.2 ⟨by rw [← hw, List.length_nil]; omega, nofun⟩
theorem St4.heads (h : St4 eng W U P pub sec) : rd (hdOf pub) 344 = (U.com P.hd.desc).t ∧ rd (hdOf pub) 347 = (U.com P.hd.desc).b ∧
    (U.com P.hd.desc).T = 2 * (U.par P.hd).f + 1 := by
  have g := h.base.head
  have c : U.com P.hd.desc = cmtOf (W (Fin.ofNat _ P.p.1)) P.p.1 := by rw [← h.base.adm.desc h.batch.1, h.base.adm.com]; rfl
  have l : (Moulin.head W (Fin.ofNat _ P.p.1) ++ [P.p.2.val]).length = 13 := by simp [Moulin.head]
  have f : (U.par P.hd).f = ((U.com P.hd.desc).T - 1) / 2 := rfl
  rw [rd_hdOf (by omega), rd_hdOf (by omega), f, c]
  refine ⟨g.get (k := 8) (by omega), g.get (k := 11) (by omega), ?_⟩
  simp only [cmtOf]; omega
theorem at_some {n : Nat} {x : RPhase × Nat} (e : phaseAt P n = some x) : P.phases[x.2]? = some x.1 ∧ x.1.over = false ∧ phNo x.1.I = n := by
  have a := List.find?_some e
  have b := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some e)
  simp only [decide_eq_true_eq, Bool.not_eq_true] at a
  exact ⟨b, a.2, a.1⟩
theorem at_none {n : Nat} (e : phaseAt P n = none) (hφ : P.phases[t]? = some φ) (hn : phNo φ.I = n) : φ.over = true := by
  have a := List.find?_eq_none.1 e (φ, t) (List.mem_zipIdx_iff_getElem?.2 hφ)
  simpa [hn] using a
theorem find_facts (h : Shown U P V pub) (hK : P.hd.K ≤ 32) (hs : 104704 ≤ pub.size ∧ Bnd pub 256) (n : Nat) :
    let X := ((phaseAt P n).map (·.2 + 1)).getD 0; let u := rd pub (14464 + n)
    (24 ≤ n → X = 0) ∧ (n < 24 → u ≤ rd pub 6571 ∧ u ≤ 24 ∧ (u = 0 → X = 0) ∧ (u ≠ 0 → rd pub (14339 + 256 * u) = n ∧
      (rd pub (14337 + 256 * u) ≠ 0 → X = 0) ∧ (rd pub (14337 + 256 * u) = 0 → X = u))) := by
  have one : ∀ {t φ}, P.phases[t]? = some φ → phNo φ.I = n → n < 24 ∧ rd pub (14464 + n) = t + 1 ∧ t < rd pub 6571 ∧ t < 24 ∧
      rd pub (14339 + 256 * (t + 1)) = n ∧ rd pub (14337 + 256 * (t + 1)) = φ.over.toNat := fun {t φ} m e => by
    obtain ⟨a, b, -, -, c⟩ := h.place hK hs m
    refine ⟨e ▸ c.small.2.2, e ▸ h.index.1 t φ m, a, b, ?_, ?_⟩
    · rw [show 14339 + 256 * (t + 1) = entry t + 3 by unfold entry; omega, c.set.2.1, e]
    · rw [show 14337 + 256 * (t + 1) = entry t + 1 by unfold entry; omega, (h.phases.2 t φ m).over]
  dsimp only
  cases e : phaseAt P n with
  | some x =>
    obtain ⟨a, b, c⟩ := at_some e
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := one a c
    rw [b] at q6
    rw [q2, q5, q6]
    exact ⟨fun _ => by omega, fun _ => ⟨q3, q4, nofun, fun _ => ⟨rfl, fun g => absurd rfl g, fun _ => rfl⟩⟩⟩
  | none =>
    refine ⟨fun _ => rfl, fun g => ?_⟩
    rcases h.index.2 n g with z | ⟨φ, m, c⟩
    · rw [z]; exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ => rfl, fun g => absurd rfl g⟩
    · obtain ⟨t, a⟩ := List.getElem?_of_mem m
      obtain ⟨q1, q2, q3, q4, q5, q6⟩ := one a c
      rw [at_none e a c] at q6
      rw [q2, q5, q6]
      exact ⟨q3, q4, fun _ => rfl, fun _ => ⟨rfl, fun _ => rfl, nofun⟩⟩
theorem find_spec {inp : Vec} (h : Shown U P V pub) (hK : P.hd.K ≤ 32) (hs : 104704 ≤ pub.size ∧ Bnd pub 256) (h4 : rd pub 0 = 4) (bi : Bnd inp 256) :
    j_find.Does O [] [pub, inp] fun r _ => r = if 3 ≤ inp.size then ((phaseAt P (rd inp 0)).map (·.2 + 1)).getD 0 else 0 := by
  obtain ⟨f1, f2⟩ := find_facts h hK hs (rd inp 0)
  generalize ((phaseAt P (rd inp 0)).map (·.2 + 1)).getD 0 = X at *
  obtain ⟨s, b⟩ := hs
  have c := (h.count hK).2.1
  vc_start
  iterate 6 (all_goals (try vc); all_goals (try vc_split))
  all_goals (try vc)
  all_goals (subst_vars; first | omega | (split <;> omega) | skip)
theorem find_other {inp : Vec} (h4 : rd pub 0 ≠ 4) : j_find.Does O [] [pub, inp] fun r _ => r = 0 := by
  vc_start
  iterate 6 (all_goals (try vc); all_goals (try vc_split))
  all_goals (try vc)
  all_goals (subst_vars; first | rfl | omega | skip)
end Threshold.JPf
