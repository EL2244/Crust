import Model.AR.BxLc
set_option linter.unusedSimpArgs false
/-! Programs of the labels, call by call. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} {c : Cx} {α β : Type} {x y w : SB K} {r : α × SB K} {L : AK.LSt K}
attribute [local irreducible] unifT

def SX (c : Cx) (T : AK.XP K α) (x : SB K) (r : α × SB K) : Prop := (T.run (kx (RO.early (boxI c.cd true)) c.nk c.cm) x).Supp r
theorem sx_st {q : BQ K} {r : BA K × SB K} (h : (c.st K x q).Supp r) : ∃ L y, SX c (AK.boxL x.2.L (.q q)) x ((.a r.1, L), y) ∧ r.2 = setL y L := by
  obtain ⟨u, hu, h⟩ := supp_bind h
  obtain ⟨⟨⟨a, L⟩, y⟩, hv, rfl⟩ := supp_map hu
  cases a with
  | a a => rw [supp_pure h]; exact ⟨L, y, hv, rfl⟩
  | _ => obtain ⟨_, h, _⟩ := h; cases h
theorem sx_ret {a : α} (h : SX c (.ret a) x r) : r = (a, x) := supp_pure h
theorem sx_ask {q k} (h : SX c (.ask q k) x r) : ∃ u : AK.BAX K × ISt K × AK.KX K,
    ((AK.boxX (RO.early (boxI c.cd true)) c.nk c.cm).step (x.1, x.2.toKSt, x.2.log) q).Supp u ∧
      SX c (k u.1) (u.2.1, { x.2 with toKSt := u.2.2.1, log := u.2.2.2 }) r := by
  obtain ⟨u, hu, h⟩ := supp_bind h
  obtain ⟨v, hv, rfl⟩ := supp_map hu
  exact ⟨v, hv, h⟩
noncomputable def namesL (L : AK.LSt K) (s : ISt K) : List (KN K) :=
  (s.names.map fun n => if SB.isTree n then n else .val []).zipIdx.map fun a => (look L.mk' a.2).getD a.1
theorem sx_named {f} (h : SX c (AK.named L f) x r) : SX c (f (namesL L x.1)) x r := by
  obtain ⟨u, hu, h⟩ := sx_ask h; rw [supp_pure hu] at h; exact h
theorem sx_log {k} (h : SX c (.ask .log k) x r) : SX c (k (.log x.2.log)) x r := by
  obtain ⟨u, hu, h⟩ := sx_ask h; rw [supp_pure hu] at h; exact h
theorem sx_key {p k} (h : SX c (.ask (.key p) k) x r) : ∃ t u, t.keys p = some u ∧ KUp x.2.toKSt t ∧
    SX c (k (.key u.1 u.2)) (x.1, { x.2 with toKSt := t }) r := by
  obtain ⟨u, hu, h⟩ := sx_ask h
  obtain ⟨t, v, a, b, hu⟩ := supp_wk hu
  rw [supp_pure hu] at h; exact ⟨t, v, a, b, h⟩
theorem sx_give {v f} (h : SX c (AK.lowH (.give v) f) x r) : SX c (f x.1.names.length) (x.1.push (.val v), x.2) r := by
  obtain ⟨u, hu, h⟩ := sx_ask h
  obtain ⟨v, hv, rfl⟩ := supp_map hu
  rw [supp_pure hv] at h; exact h
theorem sx_dup {a f} (h : SX c (AK.lowH (.dup a) f) x r) : SX c (f x.1.names.length) (x.1.push (x.1.name a), x.2) r := by
  obtain ⟨u, hu, h⟩ := sx_ask h
  obtain ⟨v, hv, rfl⟩ := supp_map hu
  rw [supp_pure hv] at h; exact h
theorem sx_own {j f} (h : SX c (AK.own L j f) x r) : ∃ t v, look t j = some v ∧ (∀ k u, look L.t k = some u → look t k = some u) ∧
    SX c (f { L with t := t } v) x r := by
  obtain ⟨u, hu, h⟩ := supp_bind h
  refine ⟨u.2, u.1, ?_, fun k v q => ?_, h⟩ <;> rcases bx_lazy hu with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b]
  · exact a
  · exact bx_self
  · exact q
  · exact bx_keep a q
theorem sx_half {u d f} (h : SX c (AK.halfL L u d f) x r) : ∃ t o v, (∀ k u, look L.t k = some u → look t k = some u) ∧
    SX c (f { L with n := { L.n with rows := o }, t := t } v) x r := by
  unfold AK.halfL at h; split at h
  · exact ⟨_, _, _, fun _ _ q => q, h⟩
  · obtain ⟨t, v, _, b, h⟩ := sx_own h; exact ⟨t, _, _, b, h⟩
theorem sx_plant {sv tk i j e m f} (h : SX c (AK.low (.plant sv tk i j e m) f) x r) :
    (∀ p, look x.1.encs ((x.1.name sv, tk), i, j, .inl p) = none) ∧
    ((∃ d, look x.1.encs ((x.1.name sv, tk), i, j, .inr e) = some d ∧ SX c (f (.ct d.1 x.1.names.length)) (x.1.push d.2, x.2) r) ∨
     (look x.1.encs ((x.1.name sv, tk), i, j, .inr e) = none ∧ SX c (f (.ct (K.encI e m).1 x.1.names.length))
      (ISt.push { x.1 with encs := (((x.1.name sv, tk), i, j, .inr e), ((K.encI e m).1, .val (bytesOf (K.encI e m).2))) :: x.1.encs }
        (.val (bytesOf (K.encI e m).2)), x.2) r)) := by
  obtain ⟨u, hu, h⟩ := sx_ask h
  simp only [AK.boxX] at hu
  split at hu
  · obtain ⟨_, q, _⟩ := hu; cases q
  rename_i g
  refine ⟨fun p => byContradiction fun q => g ⟨p, q⟩, ?_⟩
  split at hu <;> rename_i q <;> obtain ⟨v, hv, rfl⟩ := supp_map hu <;> rw [supp_pure hv] at h
  · exact .inl ⟨_, q, h⟩
  · exact .inr ⟨q, h⟩
theorem sx_enc {sv tk i j p f} (h : SX c (AK.low (.q (.enc sv tk i j p)) f) x r) :
    (∀ e, look x.1.encs ((x.1.name sv, tk), i, j, .inr e) = none) ∧
    ((∃ d, look x.1.encs ((x.1.name sv, tk), i, j, .inl p) = some d ∧ SX c (f (.ct d.1 x.1.names.length)) (x.1.push d.2, x.2) r) ∨
     (look x.1.encs ((x.1.name sv, tk), i, j, .inl p) = none ∧ ∃ (t t' : RO.KSt K.toKem) (u : AK.Made K) (κ : AK.Ky), KUp x.2.toKSt t ∧
      t'.keys = t.keys ∧ t'.made = (p, u.ct, κ) :: t.made ∧ ¬ (u.ct ∈ x.1.made.map (·.2.1) ∨ u.ct ∈ x.1.decd) ∧
      SX c (f (.ct u.ct x.1.names.length)) (ISt.push { x.1 with
        encs := (((x.1.name sv, tk), i, j, .inl p), (u.ct, .base x.1.names.length)) :: x.1.encs
        made := (p, u.ct, .base x.1.names.length) :: x.1.made } (.base x.1.names.length), { x.2 with toKSt := t', log := u :: x.2.log }) r)) := by
  obtain ⟨u, hu, h⟩ := sx_ask h
  simp only [AK.boxX] at hu
  split at hu
  · obtain ⟨_, q, _⟩ := hu; cases q
  rename_i g
  refine ⟨fun p => byContradiction fun q => g ⟨p, q⟩, ?_⟩
  obtain ⟨v, hv, rfl⟩ := supp_map hu
  simp only [RO.early, boxI] at hv
  split at hv <;> rename_i q
  · rw [supp_pure hv] at h; exact .inl ⟨_, q, h⟩
  · obtain ⟨a, ha, hv⟩ := supp_bind hv
    obtain ⟨t, k, _, up, ha⟩ := supp_wk ha
    split at ha
    · obtain ⟨_, q, _⟩ := ha; cases q
    obtain ⟨m, _, ha⟩ := supp_bind ha
    obtain ⟨κ, _, rfl⟩ := supp_map ha
    dsimp only at hv
    split at hv
    · obtain ⟨b, _⟩ := supp_bind hv; exact b.elim
    · rename_i d; rw [supp_pure hv] at h
      simp only [if_true] at h
      exact .inr ⟨q, t, { t with cnt := upd t.cnt p (t.cnt p + 1), made := (p, (K.encI k.1 m).1, κ) :: t.made }, ⟨p, (K.encI k.1 m).1, m, (K.encI k.1 m).2⟩, κ, up, rfl, rfl, d, h⟩
theorem sx_dec {p ct f} (so : Sound0 x) (h : SX c (AK.lowH (.q (.dec p ct)) f) x r) : ∃ t u n, t.keys p = some u ∧ KUp x.2.toKSt t ∧
    decN (x.1, { x.2 with toKSt := t }) p ct = some n ∧
    SX c (f x.1.names.length) (ISt.push { x.1 with decd := ct :: x.1.decd } n, { x.2 with toKSt := t }) r := by
  obtain ⟨u, hu, h⟩ := sx_ask h
  obtain ⟨v, hv, rfl⟩ := supp_map hu
  obtain ⟨a, ha, hv⟩ := supp_bind hv
  obtain ⟨t, k, e, up, ha⟩ := supp_wk ha
  rw [supp_pure ha] at hv
  simp only [true_and] at hv
  cases q : x.1.made.find? fun e => e.1 = p ∧ e.2.1 = ct with
  | some d =>
    rw [q] at hv; rw [supp_pure hv] at h
    exact ⟨t, k, _, e, up, by simp only [decN, q], h⟩
  | none =>
    have q' : (t.made.find? fun e => e.1 = p ∧ e.2.1 = ct) = none := List.find?_eq_none.2 fun d hd o => by
      obtain ⟨n, m⟩ := so.kem d (up.2 ▸ hd)
      exact List.find?_eq_none.1 q _ m o
    rw [q, q'] at hv; rw [supp_pure hv] at h
    exact ⟨t, k, _, e, up, by simp only [decN, q, e, Option.map_some], h⟩
theorem sx_pair {a b i j cx lo hi f} (h : SX c (AK.lowH (.q (.pair a b i j cx lo hi)) f) x r) : ∃ o n, Ek x ({ x.1 with ro := o }, x.2) ∧
    HidEq x.1 { x.1 with ro := o } ∧ PairN ({ x.1 with ro := o }, x.2) (x.1.name a) (x.1.name b) i j cx lo hi n ∧
    SX c (f x.1.names.length) (ISt.push { x.1 with ro := o } n, x.2) r := by
  obtain ⟨u, hu, h⟩ := sx_ask h
  obtain ⟨v, hv, rfl⟩ := supp_map hu
  simp only [RO.early, boxI] at hv
  obtain ⟨o, u1, e1, h1, n1, hv⟩ := supp_half x _ hv
  obtain ⟨o', u2, e2, h2, n2, hv⟩ := supp_half ({ x.1 with ro := o }, x.2) _ hv
  refine ⟨o', _, e1.trans e2, h1.trans h2, ⟨u1, u2, n1.grow e2.1, n2, rfl⟩, ?_⟩
  cases u1 <;> cases u2 <;> (rw [supp_pure hv] at h; exact h)
theorem namesL_get (L : AK.LSt K) (s : ISt K) {h : Nat} (l : h < s.names.length) :
    (namesL L s)[h]? = some ((look L.mk' h).getD (if SB.isTree (s.name h) then s.name h else .val [])) := by
  simp [namesL, ISt.name, List.getElem?_zipIdx, List.getElem?_eq_getElem l]
theorem namesL_tree (l : Lbl x) {h : Nat} (a : h < x.1.names.length ∧ SB.isTree (x.1.name h)) :
    (namesL x.2.L x.1).getD h (.val []) = x.1.name h := by
  rw [List.getD_eq_getElem?_getD, namesL_get _ _ a.1, if_pos a.2]
  cases q : look x.2.L.mk' h with
  | none => rfl
  | some n => exact ((l.fits h n q).2.tree a.2).elim
theorem namesL_idx (L : AK.LSt K) (s : ISt K) {h : Nat} {n : KN K} (l : h < s.names.length) (q : look L.mk' h = some n) (p : isPair n = true) :
    look L.mk' ((namesL L s).idxOf n) = some n := by
  have m : n ∈ namesL L s := List.mem_iff_getElem?.2 ⟨h, by rw [namesL_get _ _ l, q]; rfl⟩
  have lt := List.idxOf_lt_length_of_mem m
  have e := namesL_get L s (h := (namesL L s).idxOf n) (by simpa [namesL] using lt)
  rw [List.getElem?_eq_getElem lt, List.getElem_idxOf] at e
  cases o : look L.mk' ((namesL L s).idxOf n) with
  | some u => rw [o] at e; exact e.symm
  | none =>
    rw [o, Option.getD_none] at e
    have e := Option.some.inj e
    split at e
    · rename_i t; rw [← e] at t; cases n <;> first | (cases p; done) | exact t.elim
    · rw [e] at p; cases p

end E2E.AR
