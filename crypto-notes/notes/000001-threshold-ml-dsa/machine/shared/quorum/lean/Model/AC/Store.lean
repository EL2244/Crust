import Model.AC.Low
/-! The store with labels as a store for the parties. -/
namespace E2E.AC
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AK E2E.AX E2E.SB E2E.SK E2E.SK.N E2E.SC
variable {K : Kem1} {α β : Type} {cd : Codec} {nk cm : Nat} {s₀ s t : ISt K} {F : List Party}

abbrev SL (K : Kem1) := ISt K × LSt K × KX K
noncomputable def stA (cd : Codec) (nk cm : Nat) : Step (SL K) (BQA K) (BAA K) := fun σ q =>
  ((boxL σ.2.1 q).run (stX cd nk cm) (σ.1, σ.2.2)).map fun r => (r.1.1, r.2.1, r.1.2, r.2.2)
noncomputable def stL (cd : Codec) (nk cm : Nat) : Step (SL K) (BQ K) (BA K) := fun σ q =>
  (stA cd nk cm σ (.q q)).map fun r => (match r.1 with | .a y => y | _ => .bit false, r.2)
theorem supp_map_of {d : Dist α} {x : α} (h : d.Supp x) (f : α → β) : (d.map f).Supp (f x) :=
  PB.supp_bind_of h ⟨1, by simp [Dist.pure], by decide⟩
variable {σ : SL K}
theorem hr_up {p : α → SL K → Prop} {T : BP K α} (h : Hr (stL cd nk cm) p T σ) : Hr (stA cd nk cm) p (up T) σ := by
  induction T generalizing σ with
  | ret x => rw [up]; exact h
  | coin d k ih => rw [up]; exact fun b => ih b (h b)
  | ask q k ih =>
    rw [up]
    intro ⟨a, u⟩ hr
    cases a <;> first | exact ih _ (h _ (supp_map_of hr _)) | exact fun b => b.elim
theorem hr_box {p : α → SL K → Prop} {T : AP K α} {u : LSt K × ISt K × KX K} (h : Hr (stA cd nk cm) p T (u.2.1, u.1, u.2.2)) :
    Hr (boxLE K cd nk cm).step (fun x u => p x (u.2.1, u.1, u.2.2)) T u := by
  induction T generalizing u with
  | ret x => exact h
  | coin d k ih => exact fun b => ih b (h b)
  | ask q k ih =>
    intro r hr
    obtain ⟨z, hz, rfl⟩ := supp_map hr
    exact ih _ (h _ (supp_map_of hz _))
theorem wk_true (T : XP K α) : Wk (fun _ => True) (fun _ => True) T := by
  induction T with
  | ret x => trivial
  | ask q k ih => exact ⟨trivial, ih⟩
  | coin d k ih => exact ih
theorem stA_aft {q r} (h : Aft s₀ σ.1) (hr : (stA cd nk cm σ q).Supp r) : Aft s₀ r.2.1 := by
  obtain ⟨z, hz, rfl⟩ := supp_map hr
  exact ((wk_true _).run (I := fun u => Aft s₀ u.1) (fun _ _ _ _ => stX_aft) h hz).2
theorem stA_li {q r} (h : LI F σ.2.1) (hr : (stA cd nk cm σ q).Supp r) : LI (corruptedA F q) r.2.2.1 := by
  obtain ⟨z, hz, rfl⟩ := supp_map hr
  exact ((boxL_wk h q).run (I := fun _ => True) (fun _ _ _ _ _ _ => trivial) trivial hz).1
theorem stA_kp {q r} (n : nonA q = 0) (h : Kp s₀ σ.1) (hr : (stA cd nk cm σ q).Supp r) : Kp s₀ r.2.1 := by
  obtain ⟨z, hz, rfl⟩ := supp_map hr
  exact ((boxL_wk (lb_any _) q).run (I := fun u => Kp s₀ u.1) (fun _ _ _ a => stX_kp (n ▸ a)) h hz).2
/-- New nonces stand under draws of parties in F. -/
structure Kq (F : List Party) (s₀ t : ISt K) : Prop where
  non : ∀ n e l y, Non t n e l y → Non s₀ n e l y ∨ Ex F n
  seen : s₀.seen ⊆ t.seen
theorem kq_of (h : Kp s₀ t) : Kq F s₀ t := ⟨fun _ _ _ _ a => .inl (h.non _ _ _ _ a), h.seen⟩
theorem nonce_kq {h e l} (x : Ex F (s.name h)) : AllS (Kq F s ·.2) (early (boxI cd true) s (.eval h (.nonce e l))) := by
  rw [early, if_neg fun u => nomatch u.1]
  simp only [boxI]; split
  · exact SC.call_all (Kp.refl s) _ fun _ _ a _ => kq_of a
  · next z _ => cases z
  · split
    · exact kq_of (Kp.refl s)
    · intro y _; dsimp only; split
      · exact AllS.fail _
      · refine ⟨fun m _ _ _ ⟨z, a, d⟩ => ?_, List.subset_cons_self ..⟩
        dsimp only at a; rw [look_cons] at a; split at a
        · next v => cases v; exact .inr x
        · exact .inl ⟨z, a, d⟩
  · next n => exact absurd rfl (n e l)
theorem ex_idx {L : LSt K} (I : LI F L) {e : KN K × Bytes} (m : e ∈ L.n.lab) (d : isDer True e.1) :
    Ex F (s.name (((s.names.map fun n => if isTree n then n else .val []).zipIdx.map fun x => (look L.mk' x.2).getD x.1).idxOf e.1)) := by
  generalize hl : ((s.names.map fun n => if isTree n then n else .val []).zipIdx.map fun x => (look L.mk' x.2).getD x.1) = l
  have len : l.length = s.names.length := by rw [← hl]; simp
  by_cases c : l.idxOf e.1 < l.length
  · have a : l[l.idxOf e.1]? = some e.1 := by rw [List.getElem?_eq_getElem c, List.getElem_idxOf c]
    generalize l.idxOf e.1 = h at a c
    rw [← hl, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_map, List.getElem?_eq_getElem (len ▸ c)] at a
    have a := Option.some.inj a
    rw [ISt.name, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (len ▸ c), Option.getD_some]
    dsimp only at a
    cases v : look L.mk' (0 + h) <;> rw [v] at a
    · rw [Option.getD_none] at a; split at a
      · exact a ▸ I.lab e m trivial
      · rw [← a] at d; exact d.elim
    · rw [← a] at d; exact absurd d (I.made _ (look_mem v))
  · rw [ISt.name, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact nofun
theorem adv_kq {c r} (I : LI F σ.2.1) (hr : (stA cd nk cm σ (.adv c)).Supp r) : Kq F σ.1 r.2.1 := by
  by_cases n : nonA (.adv c) = 0
  · exact kq_of (stA_kp n (Kp.refl _) hr)
  obtain ⟨v, e, l, rfl⟩ : ∃ v e l, c = .key v (.nonce e l) := by
    rcases c with _ | ⟨v, d⟩
    · exact absurd rfl n
    · cases d <;> first | exact absurd rfl n | exact ⟨_, _, _, rfl⟩
  obtain ⟨z, hz, rfl⟩ := supp_map hr
  have pad : ∀ (t : LSt K) (b : Big), Wk (nonX · ≤ 0) (fun _ => True) (lowH (K := K) .pad fun h => .ret (BAA.adv (K := K) b h, t)) :=
    fun _ _ => wk_lowH (Nat.le_refl _) fun _ => trivial
  simp only [boxL] at hz; split at hz
  · next y m =>
    have d : isDer True y.1 := by
      have := List.find?_some m
      have := (of_decide_eq_true this).2.1
      cases c : y.1 <;> rw [c] at this <;> first | trivial | cases this
    obtain ⟨a, ha, hz⟩ := supp_bind hz
    cases supp_pure ha
    dsimp only at hz
    rw [if_neg (c := runCall _ ∨ seedCall _) (fun u => u.elim id id), if_pos (show KCall.kind (.nonce e l) ≠ none from nofun)] at hz
    obtain ⟨a, ha, hz⟩ := supp_bind hz
    obtain ⟨x, e1, e2⟩ := stX_q (nonce_kq (ex_idx I (List.mem_of_find?_eq_some m) d)) ha
    have k := ((show Wk (nonX · ≤ 0) (fun _ => True) _ by rw [e1]; cases x <;> first | exact wk_fail | exact pad _ _).run
      (I := fun u => Kp a.2.1 u.1) (fun _ _ _ => stX_kp) (Kp.refl _) hz).2
    exact ⟨fun _ _ _ _ b => e2.non _ _ _ _ (k.non _ _ _ _ b), List.Subset.trans e2.seen k.seen⟩
  · rw [if_neg (c := pairCall _) id] at hz
    exact kq_of ((wk_lowB (Nat.le_refl _) (pad _)).run (I := fun u => Kp σ.1 u.1) (fun _ _ _ => stX_kp) (Kp.refl _) hz).2
/-- Calls that reach the ideal store as they are. -/
def Bare : BQ K → Prop | .ro _ | .hedge _ | .derive .. | .mention _ | .eval _ (.nonce ..) => True | _ => False
theorem box_supp {q : BQ K} {r} {p : BA K × ISt K → Prop} (h : AllS p (boxI cd true σ.1 q)) (hr : (stL cd nk cm σ q).Supp r)
    (b : Bare q := by trivial) : p (r.1, r.2.1) := by
  have e : boxL σ.2.1 (.q q) = AK.low (.q q) (fun a => .ret (.a a, σ.2.1)) ∧ early (boxI cd true) σ.1 q = boxI cd true σ.1 q := by
    cases q <;> first | exact b.elim | exact ⟨rfl, rfl⟩ | skip
    next c => cases c <;> first | exact b.elim | exact ⟨rfl, if_neg fun u => nomatch u.1⟩
  obtain ⟨_, hy, rfl⟩ := supp_map hr
  obtain ⟨z, hz, rfl⟩ := supp_map hy
  rw [e.1] at hz
  obtain ⟨a, ha, hz⟩ := supp_bind hz
  obtain ⟨x, e1, e2⟩ := stX_q (e.2 ▸ h) ha
  rw [e1] at hz
  cases supp_pure hz
  exact e2
theorem lift {p : α → Prop} {X : BP K α} (a : All p X) (b : Aft s₀ σ.1) : Hr (stL cd nk cm) (fun x u => p x ∧ Aft s₀ u.1) X σ :=
  Hr.of_all (I := fun u : SL K => Aft s₀ u.1) (fun _ _ _ x y => by obtain ⟨z, hz, rfl⟩ := supp_map y; exact stA_aft x hz) a b
theorem ne_hr {X : BP K α} (a : NE X) (b : Kp s₀ σ.1) : Hr (stL cd nk cm) (fun _ u => Kp s₀ u.1) X σ := by
  induction X generalizing σ with
  | ret x => exact b
  | ask q k ih => exact fun r hr => ih r.1 (a.2 r.1) (by obtain ⟨z, hz, rfl⟩ := supp_map hr; exact stA_kp (q := .q q) a.1 b hz)
  | coin d k ih => exact fun x => ih x (a x) b
theorem li_hr (X : BP K α) (b : LI F σ.2.1) : Hr (stL cd nk cm) (fun _ u => True ∧ LI F u.2.1) X σ :=
  Hr.of_all (I := fun u : SL K => LI F u.2.1) (fun _ _ _ x y => by obtain ⟨z, hz, rfl⟩ := supp_map y; exact stA_li x hz) (All.triv X) b

end E2E.AC
