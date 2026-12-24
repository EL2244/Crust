import Model.AR.EzA
set_option linter.unusedSimpArgs false
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {x y : SB K} {z z' : RW K} {σ : Sh K} {s s' : RWorld K} {P : RProc K}
attribute [local irreducible] unifT

theorem ez_lt {n : KN K} (g : Gives x y n) : x.1.names.length < y.1.names.length := by rw [g.2]; simp
theorem ez_name {n : KN K} (g : Gives x y n) : y.1.name x.1.names.length = n := by unfold ISt.name; rw [g.2]; simp
theorem post_nonce {h : Nat} {e : K.EK} {l : Nat} (hv : isVal (x.1.name h) = false) :
    Post c (getBig (.eval h (.nonce e l))) x fun v y => look y.1.priv (x.1.name h, .nonce e l) = some v ∧
      NewP x y (· = (x.1.name h, .nonce e l)) := Post.getBig (by trivial) fun b y o => by
  obtain ⟨_, _, _, v, e1, e2, e3, _⟩ := o
  cases e1
  exact ⟨(ans_sec _ hv _).symm.trans e2, e3.mono fun k q => q.1.trans (gkey_sec _ hv _)⟩
theorem post_der {h : Nat} {u : KCall K} {n : KN K} (so : Sound x) (e : x.1.name h = n) (hv : isVal n = false) (hu : noOwn u = true)
    (hn : ∀ i j th w, u ≠ .vtag i j th w) :
    Post c (getH (.derive h u)) x fun d y => d < y.1.names.length ∧ y.1.name d = .der n u ∧ y.1.priv = x.1.priv ∧ Grow x y ∧ Sound y :=
  Post.getH (by trivial) fun d y o => by
    obtain ⟨ev, m, g, e1, _, _, f⟩ := o
    cases e1
    have d := (f hu).2 hn
    rw [e] at d
    refine ⟨ez_lt g, (ez_name g).trans ?_, (f hu).1, ev.1, ev.2 so⟩
    revert hv d; cases n <;> intro hv d <;> first | exact d | (cases hv; done)
noncomputable def hello (U : Setup) (s : RWorld K) (p : Party) (hd : Head) (name : Option Y) (nc : Y) (cts : List (Id × K.CT × Nat)) (sv : Nat) : RProc K :=
  let old := if hd.kind = .keygen then none else rloads s p hd name
  let i := if decide (hd.kind = .reshare ∧ p.1 = hd.newDesc) then newId p.2 else oldId p.2
  { p := p, hd := hd, name := name, i := i, nonce := nc, cts := cts, sv := sv
    share := if i ∈ (U.par hd).S then (old.map (·.share)).getD .nil else .nil, old := old.bind (·.old), pk := (old.map (·.pk)).getD fun _ => 0 }
def Drew (c : Cx) (s : RWorld K) (x y : SB K) (per : Nat) (seed : Y) (P : RProc K) : Prop :=
  ∃ (k : K.EK × K.DK) (v : Big), y.2.keys P.p = some k ∧
    let dr : KN K := .der (.hedge P.p) (.draw P.hd.byte (decide (P.hd.kind = .reshare ∧ P.p.1 = P.hd.newDesc)) per seed)
    P.cts.map (·.1) = keyPlaces (c.U.par P.hd) P.i ∧ P.sv < y.1.names.length ∧ y.1.name P.sv = .der dr (.sv k.1 per) ∧
    look y.1.priv (dr, .nonce k.1 per) = some v ∧ v.y = P.nonce ∧
    (∀ e ∈ P.cts, e.2.2 < y.1.names.length ∧
      ∃ tg, look y.1.encs ((y.1.name P.sv, P.hd, P.name), P.i, e.1, tg) = some (e.2.1, y.1.name e.2.2) ∧
      look y.2.L.mk' e.2.2 = some (y.1.name e.2.2) ∧
      (tg = .inl (partyAt P.hd e.1) ∨ ((c.U.par P.hd).C e.1 = true ∧ ∃ ek, s.eks (partyAt P.hd e.1) = some ek ∧ tg = .inr ek))) ∧
    NewP x y (· = (dr, .nonce k.1 per))
theorem ez_fst {δ : Type} {l : List Id} {r : List (Id × δ)} (h : r.length = l.length) (hz : ∀ e ∈ l.zip r, e.2.1 = e.1) : r.map (·.1) = l := by
  induction l generalizing r with
  | nil => cases r with
    | nil => rfl
    | cons => cases h
  | cons a l ih => cases r with
    | nil => cases h
    | cons b r => rw [List.map_cons, ih (by simpa using h) fun e he => hz e (List.mem_cons_of_mem _ he), hz (a, b) List.mem_cons_self]
theorem ez_zip {δ ε : Type} {l : List δ} {r : List ε} (h : r.length = l.length) {e : ε} (he : e ∈ r) : ∃ a, (a, e) ∈ l.zip r := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
  exact ⟨l[n]'(h ▸ hn), List.mem_iff_getElem.2 ⟨n, by simp; omega, by simp⟩⟩
theorem less_C {U : Setup} {l hd j} (h : ((U.less l).par hd).C j = true) : (U.par hd).C j = true := by
  rw [C_eq] at h ⊢
  have : (decide ((partyAt hd j).2.val < (U.com (partyAt hd j).1).N) &&
    (decide (((partyAt hd j).1, (partyAt hd j).2) ∉ l) && (U.com (partyAt hd j).1).cor (partyAt hd j).2)) = true := h
  unfold Cmt.bad; simp only [Bool.and_eq_true] at this ⊢; exact ⟨this.1, this.2.2⟩
theorem along_hello (hs : Same x z) (so : Sound x) (l p hd name per seed) :
    Alongs c σ (rhello (c.U.less l) s p hd name per seed) x z fun r y => ∃ nc cts sv,
    r.2 = { s with procs := s.procs ++ [hello c.U s p hd name nc cts sv] } ∧ Drew c s x y per seed (hello c.U s p hd name nc cts sv) := by
  unfold rhello hello
  dsimp only
  generalize (if decide (hd.kind = .reshare ∧ p.1 = hd.newDesc) = true then newId p.2 else oldId p.2) = i
  generalize (if hd.kind = Kind.keygen then none else rloads s p hd name) = old
  refine (Alongs.plain (.getEk (by trivial)) hs so Post.getEk).bind fun e x1 z1 B1 ⟨p1, k, k1, k2⟩ => ?_
  subst k2
  refine (Alongs.plain (.getH (by trivial)) B1.same B1.sound
    (Post.getH (Q := fun h y => h < y.1.names.length ∧ y.1.name h = .hedge p ∧ y.1.priv = x1.1.priv)
    (by trivial) fun h y o => by obtain ⟨_, g, e, q⟩ := o; cases e; exact ⟨ez_lt g, ez_name g, q⟩)).bind fun h0 x2 z2 B2 ⟨_, a2, p2⟩ => ?_
  refine (Alongs.plain (.getH (by rfl)) B2.same B2.sound (post_der B2.sound a2 rfl rfl fun _ _ _ _ q => by cases q)).bind
    fun dr x4 z4 B4 ⟨l4, a4, p4, g4, s4⟩ =>
    (Alongs.plain (.getH (by rfl)) B4.same s4 (post_der s4 a4 rfl rfl fun _ _ _ _ q => by cases q)).bind fun sv x6 z6 B6 ⟨l6, a6, p6, g6, s6⟩ => ?_
  have tr : SB.isTree (K := K) (.der (.der (.hedge p) (.draw hd.byte (decide (hd.kind = .reshare ∧ p.1 = hd.newDesc)) per seed)) (.sv k.1 per)) :=
    ⟨⟨trivial, by trivial⟩, by trivial⟩
  generalize hdr : KN.der (K := K) (.hedge p) (.draw hd.byte (decide (hd.kind = .reshare ∧ p.1 = hd.newDesc)) per seed) = dn at a4 a6 tr
  refine (Alongs.each (I := fun j (e : Id × K.CT × Nat) y => e.1 = j ∧
      e.2.2 < y.1.names.length ∧ ∃ tg, look y.1.encs ((.der dn (.sv k.1 per), hd, name), i, j, tg) = some (e.2.1, y.1.name e.2.2) ∧
      look y.2.L.mk' e.2.2 = some (y.1.name e.2.2) ∧
      (tg = .inl (partyAt hd j) ∨ ((c.U.par hd).C j = true ∧ ∃ ek, s.eks (partyAt hd j) = some ek ∧ tg = .inr ek)))
    (fun j e y y' ⟨a, b, tg, d, f, o⟩ g => ⟨a, g.lt b, tg, by rw [g.name b]; exact g.encs _ _ d, by rw [g.name b]; exact g.lg.keep _ _ f, o⟩)
    (fun y => sv < y.1.names.length ∧ y.1.name sv = .der dn (.sv k.1 per) ∧ y.1.priv = x6.1.priv) _ B6.same s6
    ⟨l6, a6, rfl⟩ fun j y v sm sy hy => ?_).bind fun cts x7 z7 B7 ⟨⟨_, _, p7⟩, q1, q2⟩ => ?_
  · have one : ∀ (tg : Party ⊕ K.EK), (∀ q, tg = .inl q → q = partyAt hd j) → Alongs c σ
        (getCt (match tg with | .inl q => .enc sv (hd, name) i j q | .inr e => .encTo sv (hd, name) i j e)) y v fun u w =>
        (sv < w.1.names.length ∧ w.1.name sv = .der dn (.sv k.1 per) ∧ w.1.priv = x6.1.priv) ∧ u.2 < w.1.names.length ∧
        look w.1.encs ((.der dn (.sv k.1 per), hd, name), i, j, tg) = some (u.1, w.1.name u.2) ∧ look w.2.L.mk' u.2 = some (w.1.name u.2) :=
      fun tg ht => by
      have en := Tri.enc (c := c) (σ := σ) (D := No) (i := i) (tk := (hd, name)) (tg := tg) sm sy ⟨hy.1, by rw [hy.2.1]; exact tr⟩ ht
      cases tg <;> exact Tri.mono en (fun u w b t q =>
        ⟨q.1, q.2.1, ⟨q.2.1.grow.lt hy.1, (q.2.1.grow.name hy.1).trans hy.2.1, q.2.2.2.1.trans hy.2.2⟩, q.2.2.2.2.1,
          by rw [← hy.2.1]; exact q.2.2.2.2.2.1, q.2.2.2.2.2.2⟩) fun _ _ d => d
    split
    · rename_i hc; split
      · rename_i ek he
        exact (one (.inr ek) nofun).bind fun u w t B q => .ret B.same B.sound
          ⟨⟨rfl, q.2.1, _, q.2.2.1, q.2.2.2, .inr ⟨less_C hc, ek, he, rfl⟩⟩, q.1⟩
      · rw [ez_fail]; exact Tri.fail
    · exact (one (.inl (partyAt hd j)) fun _ e => by cases e; rfl).bind fun u w t B q => .ret B.same B.sound
        ⟨⟨rfl, q.2.1, _, q.2.2.1, q.2.2.2, .inl rfl⟩, q.1⟩
  have g7 := B7.grow
  have a7 : x7.1.name dr = dn := ((g6.trans g7).name l4).trans a4
  have pp : x7.1.priv = x.1.priv := by rw [p7, p6, p4, p2, p1]
  refine (Alongs.plain (.getBig (by rfl)) B7.same B7.sound (post_nonce (by rw [a7, ← hdr]; rfl))).bind fun v y t B ⟨b1, b3⟩ =>
    .ret B.same B.sound ⟨_, _, _, rfl, k, v, ((((B2.grow.trans g4).trans g6).trans g7).trans B.grow).keys _ _ k1, ?_⟩
  have ev := B.grow
  rw [a7] at b1 b3
  dsimp only; rw [hdr]
  have sv' := ((g7.trans ev).name l6).trans a6
  refine ⟨ez_fst q1 fun e he => (q2 e he).1, (g7.trans ev).lt l6, sv', b1, rfl, fun e he => ?_, fun k v q => (b3 k v q).imp_left (pp ▸ ·)⟩
  obtain ⟨j, hj⟩ := ez_zip q1 he
  obtain ⟨a, b, tg, d, f, o⟩ := q2 _ hj
  dsimp only at a b d f o; subst a
  exact ⟨ev.lt b, tg, by rw [ev.name b, sv']; exact ev.encs _ _ d, by rw [ev.name b]; exact ev.lg.keep _ _ f, o⟩

theorem ez_old (ok : (c.U.par P.hd).Ok) (pl : P.i ∈ (c.U.par P.hd).places) {j : Id} (hj : j ∈ others c.U P)
    (hk : j ∉ keyPlaces (c.U.par P.hd) P.i) : Old P ∧ ∃ j0 ∈ P.hd.S, j = oldId j0 := by
  have hj' := List.mem_filter.1 hj
  unfold keyPlaces at hk
  cases k : P.hd.kind
  · have k' : (c.U.par P.hd).kind = .keygen := k
    rw [k'] at hk
    have := hj'.1; unfold Par.places at this
    rw [ok.N_nil (by rw [k']; decide) (fun p => by have := p.1; rw [k'] at this; cases this), List.append_nil] at this
    exact absurd (List.mem_filter.2 ⟨this, hj'.2⟩) hk
  · have nr : P.hd.kind ≠ .reshare := by rw [k]; decide
    have := hj'.1; rw [places_old' c.U nr] at this pl
    obtain ⟨j0, h0, e⟩ := List.mem_map.1 this
    obtain ⟨i0, _, e'⟩ := List.mem_map.1 pl
    exact ⟨⟨by rw [k]; decide, e' ▸ i0.isLt⟩, j0, h0, e.symm⟩
  · have k' : (c.U.par P.hd).kind = .reshare := k
    rw [k'] at hk; dsimp only at hk
    split at hk
    · rename_i o
      obtain ⟨j0, h0, e⟩ := List.mem_map.1 ((List.mem_append.1 hj'.1).resolve_right hk)
      exact ⟨⟨by rw [k]; decide, ok.S_old _ o⟩, j0, (W_pre _).subset h0, e.symm⟩
    · exact absurd hj hk
theorem hello_static (B : Base c s x) (g : Grow x y) {p hd name nc cts sv per seed} (A : RAdmit c.U s p hd name)
    (h1 : p.2.val < (c.U.com p.1).N) (h2 : (c.U.com p.1).cor p.2 = false) (hk : hd.kind = .reshare → p.1 = hd.newDesc → hd.kh.isSome)
    (D : Drew c s x y per seed (hello c.U s p hd name nc cts sv)) : Static c s y (hello c.U s p hd name nc cts sv) := by
  have ei : (hello c.U s p hd name nc cts sv).i = if hd.kind = .reshare ∧ p.1 = hd.newDesc then newId p.2 else oldId p.2 := by
    simp only [hello, decide_eq_true_eq]
  obtain ⟨a1, a2, a3, a4, a5⟩ := radmit_place A h1 h2 ei
  obtain ⟨k, v, d1, d2, d3, d4, d5, d6, d7, _⟩ := D
  have old : Old (hello c.U s p hd name nc cts sv) → ∃ d ∈ s.disk p, (if hd.kind = .keygen then none else rloads s p hd name) = some d ∧
      some d.name = name ∧ hd.kh = some d.key ∧ p.1 = hd.desc := fun o => by
    obtain ⟨b1, _, d, b3, b4, b5, b6⟩ := rloads_spec ((a5 o.1).1 o.2)
    exact ⟨d, b3, (if_neg o.1).trans b4, b5, b6, b1⟩
  have new : ¬ Old (hello c.U s p hd name nc cts sv) → (if hd.kind = .keygen then none else rloads s p hd name) = none := fun o => by
    split
    · rfl
    · rename_i q
      cases e : rloads s p hd name with
      | none => rfl
      | some d => exact absurd ⟨q, (a5 q).2 (by rw [e]; rfl)⟩ o
  refine ⟨a1, a2, a3, a4, ⟨h1, h2⟩, ei, A, fun q => ?_, ?_, fun j hj hn => ?_, d2, ⟨per, seed, k, v, d1, d3, d4, d5, d6, d7⟩,
    fun o => by simp only [hello, new o]; rfl⟩
  · by_cases o : Old (hello c.U s p hd name nc cts sv)
    · obtain ⟨d, b1, _, b3, b4, _⟩ := old o
      exact ⟨by show hd.kh.isSome; rw [b4]; rfl, p, d, b1, b3⟩
    · have e : ¬ (rloads s p hd name).isSome := fun u => o ⟨q, (a5 q).2 u⟩
      have A4 := A.2.2.2
      cases kd : hd.kind <;> rw [kd] at A4
      · exact absurd kd q
      · exact absurd A4.1 e
      · obtain ⟨u, p', d, b⟩ := A4.2.2.resolve_left e; exact ⟨hk kd u, p', d, b⟩
  · refine twIte.2 ⟨fun o => ?_, fun o => by simp only [hello, new o]; exact ite_self _⟩
    obtain ⟨d, b1, b2, b3, b4, _⟩ := old o
    exact ⟨d, b1, b3, b4, by simp only [hello, b2]; rfl, by simp only [hello, b2]; rfl, fun _ _ => by simp only [hello, b2]; rfl⟩
  · obtain ⟨o, j0, h0, rfl⟩ := ez_old a1 a2 hj hn
    obtain ⟨d, b1, b2, _, _, b5⟩ := old o
    have : (hello c.U s p hd name nc cts sv).pk (oldId j0) = d.pk (oldId j0) := by simp only [hello, b2]; rfl
    rw [this]
    refine g.lt (B.keys p (fun q => by rw [show (c.U.com p.1).cor p.2 = true from q] at h2; cases h2) d b1 j0 (b5 ▸ A.2.1 j0 h0) fun e => ?_).1
    have ne : oldId j0 ≠ (hello c.U s p hd name nc cts sv).i := by simpa using (List.mem_filter.1 hj).2
    refine ne (Fin.ext ?_)
    have := congrArg (fun u : Party => u.2.val) a4
    simp only [partyAt, dif_pos o.2] at this
    rw [e]; exact this

end E2E.AR
