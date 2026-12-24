import Model.AK.TwoRead
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1} {s : NSt K} {t : Tab (Slot K)} {u : List (Slot K)} {o : OSt K} {nk cm : Nat} {cd : Codec}
  {l : LSt K} {x : XH K} {b : ISt K} {k : KX K} {g y : BH K}

theorem wk_bare (k : RO.KSt K.toKem) (p : Party) (Ψ : RO.KSt K.toKem × (K.EK × K.DK) → Rat) :
    (SB.wk nk { k with made := [] } p).E Ψ = (SB.wk nk k p).E fun z => Ψ ({ z.1 with made := [] }, z.2) := by
  unfold SB.wk withKey; dsimp only
  cases e : k.keys p with
  | some x => simp only [E_pure]
  | none => by_cases c : nk ≤ k.nk <;> simp only [c, if_true, if_false, E_zero_dist, E_bind, E_pure]
theorem wk_has {k : RO.KSt K.toKem} {p : Party} {z} (h : (SB.wk nk k p).Supp z) :
    z.1.made = k.made ∧ z.1.keys p = some z.2 ∧ ∀ q, k.keys q ≠ none → z.1.keys q ≠ none := by
  unfold SB.wk withKey at h; split at h
  · rename_i x hx; rw [supp_pure h]; exact ⟨rfl, hx, fun _ a => a⟩
  · split at h
    · obtain ⟨w, hw, _⟩ := h; simp [Dist.zero] at hw
    · obtain ⟨x, _, h⟩ := supp_bind h
      rw [supp_pure h]
      refine ⟨rfl, by simp [E2E.upd], fun q a => ?_⟩
      simp only [E2E.upd]; split
      · nofun
      · exact a
theorem wk_old {k : RO.KSt K.toKem} {p : Party} {z} (h : k.keys p = some z) (Ψ : RO.KSt K.toKem × (K.EK × K.DK) → Rat) :
    (SB.wk nk k p).E Ψ = Ψ (k, z) := by unfold SB.wk withKey; rw [h]; simp only [E_pure]
theorem Rel2.keyed (R : Rel2 g s t u o l y b k) {p z} (h : (SB.wk nk k.1 p).Supp z) :
    Rel2 g s t u { o with k := { z.1 with made := [] } } l y b (z.1, k.2) :=
  { R with km := { R.km with
      keys := by rw [show (z.1, k.2).1.made = k.1.made from (wk_has h).1]; exact R.km.keys
      idx := ⟨fun e he => ⟨(R.km.idx.1 e he).1, (wk_has h).2.2 _ (R.km.idx.1 e he).2⟩, R.km.idx.2⟩
      kst := rfl } }
theorem two_ek (p : Party) : Step2 (K := K) cd nk cm (.q (.ek p)) := fun h F G C s t u o l x b k R => by
  simp only [boxN, boxL]
  rw [W_kask, X_q (q := .ek p) trivial nofun nofun nofun, R_ek]
  simp only [ko, kemO]
  rw [SB.E_withKey, R.km.kst, wk_bare]
  refine E_mono_supp fun z hz => ?_
  simp only [E_pure, W_ret, X_ret]
  exact C.ih _ _ _ _ _ _ ((.q (.ek p), .a (.ek z.2.1)) :: x) _ _ ((R.keyed hz).same rfl (R.hs.both (cd := cd) trivial nofun))
theorem Carries.decd {n ct c} (h : Carries s n ct) : Carries { s with decd := c :: s.decd } n ct :=
  h.imp id fun z => ⟨z.1, List.mem_cons_of_mem _ z.2⟩
theorem Rel2.decd (R : Rel2 g s t u o l y b k) (c : K.CT) : Rel2 g { s with decd := c :: s.decd } t u o l y { b with decd := c :: b.decd } k :=
  { R with
    tb := { R.tb with half := fun a d z => let ⟨p, ct, q, r, w⟩ := R.tb.half a d z; ⟨p, ct, q, r.decd, w⟩ }
    nr := { R.nr with car := fun a ct z => ⟨(R.nr.car a ct z).1, (R.nr.car a ct z).2.decd⟩ }
    km := { R.km with decd := fun d z => (List.mem_cons.1 z).elim (fun e => e ▸ List.mem_cons_self) fun e => List.mem_cons_of_mem _ (R.km.decd d e) }
    en := { R.en with } }
theorem Rel2.dec (R : Rel2 g s t u o l y b k) (cd : Codec) {p ct n} (hn : Carries s n ct) :
    Rel2 ((.dec p ct, .h s.names.length) :: g) (s.push n) t u o { l with mk' := (s.names.length, n) :: l.mk' }
      ((.dec p ct, .h s.names.length) :: y) (b.push (.val (iv t n))) k := by
  have v : isVal n ∨ isBase n := hn.elim (fun ⟨_, _, e, _⟩ => .inr (e ▸ trivial)) fun e => .inl e.1
  refine ⟨R.toRel0.push (.inl rfl) (R.hs.both (cd := cd) trivial nofun) (R.tb.old fun z => ?_) (fun kd e => ?_) nofun nofun
    (if_pos (.inr (.inl rfl))).symm (fun i c z => ?_) fun m e => ?_, R.en.push R.nr.hf.len rfl nofun nofun⟩
  · cases n <;> first | exact z.elim | exact v.elim False.elim False.elim
  · cases e; exact ⟨v, by cases n <;> first | exact (if_neg id).symm | exact v.elim False.elim False.elim⟩
  · rcases car_one z with e | ⟨⟨_, e⟩, _⟩ <;> cases e; exact hn
  · subst e; exact hn.elim (fun ⟨_, _, e, w⟩ => ⟨_, w, by cases e; rfl⟩) fun e => e.1.elim
theorem two_dec (p : Party) (ct : K.CT) : Step2 cd nk cm (.q (.dec p ct)) := fun h F G C s t u o l x b k R => by
  simp only [boxN, boxL, lowH]
  rw [W_kask, X_q (q := .dec p ct) trivial nofun nofun nofun, R_dec]
  simp only [ko, kemO]
  rw [SB.E_withKey, R.km.kst, wk_bare]
  refine E_mono_supp fun z hz => ?_
  simp only [E_pure, pushN]
  rw [X_key, wk_old (wk_has hz).2.1, show l.n.made = s.made by rw [R.nr.lists], R.nr.len]
  have e := congrArg (List.find? fun e : Party × K.CT × Bytes => e.1 = p ∧ e.2.1 = ct) R.km.keys
  rw [List.find?_map, List.find?_map, ← (wk_has hz).1] at e
  have R' := (R.keyed hz).decd ct
  unfold decKey
  simp only [Function.comp_def] at e
  cases c : s.made.find? fun e => e.1 = p ∧ e.2.1 = ct with
  | some m =>
    obtain ⟨m', e1, e2⟩ := Option.map_eq_some_iff.1 (c ▸ e)
    have a := List.find?_some c; have a := of_decide_eq_true a
    simp only [e1, NSt.give, W_ret, X_ret, (Prod.mk.inj (Prod.mk.inj e2).2).2]
    exact C.ih _ _ _ _ _ _ (_ :: (.q (.dec p ct), .a (.h s.names.length)) :: x) _ _
      (R'.dec cd (.inl ⟨m.1, m.2.2, rfl, a.2 ▸ List.mem_of_find?_eq_some c⟩))
  | none =>
    rw [c] at e
    simp only [Option.map_eq_none_iff.1 e, X_ret]
    by_cases w : ∃ e ∈ o.shut, e.p = p ∧ e.ct = ct
    · simp only [if_pos w, W_fail]; exact C.nn _
    · simp only [if_neg w, NSt.give, W_ret]
      exact C.ih _ _ _ _ _ _ (_ :: (.q (.dec p ct), .a (.h s.names.length)) :: x) _ _
        (R'.dec cd (n := .val (bytesOf (K.dec z.2.2 ct))) (.inr ⟨trivial, List.mem_cons_self⟩))

end E2E.AK
