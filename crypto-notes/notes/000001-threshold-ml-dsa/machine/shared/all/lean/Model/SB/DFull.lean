import Model.SB.DMove
namespace E2E.SB.D
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
variable {K : Kem1}

def ShJ (kd : HK) (n : KN K) : Prop := if treeK kd then isTree n else ∃ v, n = .val v
def nc : Nat → KN K → Option (Party × List (KCall K))
  | _ + 1, .hedge p => some (p, [])
  | f + 1, .der n c => (nc f n).map fun x => (x.1, c :: x.2)
  | _, _ => none
def ekOf (k : KS K) : Party ⊕ K.EK → Option K.EK | .inl p => (k.keys p).map (·.1) | .inr e => some e
def encQ (cv : Nat) (tk : Tk) (i j : Id) : Party ⊕ K.EK → BQ K | .inl p => .enc cv tk i j p | .inr e => .encTo cv tk i j e
def encOf (e : K.EK) (b : Big) : K.CT × KN K := ((K.encI e (coinsOf b)).1, .val (bytesOf (K.encI e (coinsOf b)).2))
def Par' (h : BH K) (s : ISt K) (a : Nat) : Prop :=
  (∃ p, (makers h)[a]? = some (.hedge p) ∧ s.name a = .hedge p) ∨
    ∃ b c, (makers h)[a]? = some (.derive b c) ∧ b < s.names.length ∧ s.name a = .der (s.name b) c
structure Full (nk cm : Nat) (h : BH K) (s : ISt K) (g : Gh K) (k : KS K) (c e : Nat) : Prop where
  inv : Inv s g
  hf : HF ShJ h s.names
  par : ∀ a, a < s.names.length → isTree (s.name a) → Par' h s a
  e1 : ∀ n tk i j t x, look s.encs ((n, tk), i, j, t) = some x → ∃ e b, ekOf k t = some e ∧ look g.rev (n, .coins tk i j e) = some b ∧ x = encOf e b
  e3 : ∀ n tk i j e, look g.rev (n, .coins tk i j e) ≠ none → ∃ t, ekOf k t = some e ∧ look s.encs ((n, tk), i, j, t) ≠ none
  eh : ∀ n tk i j t, look s.encs ((n, tk), i, j, t) ≠ none → ∃ cv a, cv < s.names.length ∧ s.name cv = n ∧ (encQ cv tk i j t, a) ∈ h
  cn : s.names.length ≤ c
  ck : g.ks.length ≤ c
  cd : s.decd.length ≤ e
  keys : ∀ p x, k.keys p = some x → K.gen.Supp x
  made0 : k.made = []
  cap : ∃ ps : List Party, ps.length = k.nk ∧ k.nk ≤ nk ∧ (∀ p x, k.keys p = some x → p ∈ ps) ∧
    s.made.length ≤ (ps.map k.cnt).sum ∧ ∀ p, k.cnt p ≤ cm

variable {nk cm : Nat} {h : BH K} {s s' : ISt K} {g g' : Gh K} {k k' : KS K} {c e c' e' : Nat} {q : BQ K} {a : BA K}
theorem Full.chain (H : Full nk cm h s g k c e) (f : Nat) : ∀ a, a < s.names.length → isTree (s.name a) →
    chain (makers h) f a = nc f (s.name a) := by
  induction f with
  | zero => intro a _ _; cases s.name a <;> rfl
  | succ f ih =>
    intro a ha ht
    rcases H.par a ha ht with ⟨p, e1, e2⟩ | ⟨b, c, e1, hb, e2⟩
    · simp only [RO.chain, e1, e2, nc]
    · simp only [RO.chain, e1, e2, nc]; rw [ih b hb (by rw [e2] at ht; exact ht.1)]
theorem Full.mid (H : Full nk cm h s g k c e) (hi : Inv s' g') (h1 : s'.names = s.names) (h2 : s'.encs = s.encs) (h3 : s'.made = s.made)
    (h4 : g'.rev = g.rev) (hc : c ≤ c') (ck : g'.ks.length ≤ c') (cd : s'.decd.length ≤ e') : Full nk cm h s' g' k c' e' := by
  have nm : ∀ a, s'.name a = s.name a := fun a => by unfold ISt.name; rw [h1]
  refine ⟨hi, h1 ▸ H.hf, fun a ha ht => ?_, h2 ▸ h4 ▸ H.e1, h2 ▸ h4 ▸ H.e3, fun n tk i j t x => ?_, h1 ▸ Nat.le_trans H.cn hc, ck, cd,
    H.keys, H.made0, h3 ▸ H.cap⟩
  · unfold Par'; simp only [nm, h1] at ha ht ⊢; exact H.par a ha ht
  · simp only [nm, h1, h2] at x ⊢; exact H.eh n tk i j t x
theorem Full.same (H : Full nk cm h s g k c e) (ha : isH a = false) : Full nk cm ((q, a) :: h) s g k c e := by
  have m : makers ((q, a) :: h) = makers h := by rw [makers_cons, ha]; exact List.append_nil _
  exact ⟨H.inv, H.hf.same ha, fun x hx ht => by unfold Par'; rw [m]; exact H.par x hx ht, H.e1, H.e3, fun n tk i j t x =>
    let ⟨cv, y, z⟩ := H.eh n tk i j t x; ⟨cv, y, z.1, z.2.1, List.mem_cons_of_mem _ z.2.2⟩, H.cn, H.ck, H.cd, H.keys, H.made0, H.cap⟩
theorem name_push {n : KN K} {x : Nat} (hx : x < s.names.length) : (push s n).name x = s.name x := by
  unfold ISt.name push; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hx]
theorem name_new (n : KN K) : (push s n).name s.names.length = n := by unfold ISt.name push; simp
theorem Full.one' {n : KN K} (hi : Inv (push s n) g) (hf : HF ShJ h s.names) (par : ∀ a, a < s.names.length → isTree (s.name a) → Par' h s a)
    (e1 : ∀ n tk i j t x, look s.encs ((n, tk), i, j, t) = some x → ∃ e b, ekOf k t = some e ∧ look g.rev (n, .coins tk i j e) = some b ∧ x = encOf e b)
    (e3 : ∀ n tk i j e, look g.rev (n, .coins tk i j e) ≠ none → ∃ t, ekOf k t = some e ∧ look s.encs ((n, tk), i, j, t) ≠ none)
    (eh : ∀ n tk i j t, look s.encs ((n, tk), i, j, t) ≠ none → ∃ cv x, cv < s.names.length ∧ s.name cv = n ∧ (encQ cv tk i j t, x) ∈ (q, a) :: h)
    (cn : s.names.length + 1 ≤ c) (ck : g.ks.length ≤ c) (cd : s.decd.length ≤ e) (keys : ∀ p x, k.keys p = some x → K.gen.Supp x)
    (m0 : k.made = []) (cap : ∃ ps : List Party, ps.length = k.nk ∧ k.nk ≤ nk ∧ (∀ p x, k.keys p = some x → p ∈ ps) ∧
      s.made.length ≤ (ps.map k.cnt).sum ∧ ∀ p, k.cnt p ≤ cm) (ha : isH a = true) (hs : ∀ kd, q.hk = some kd → ShJ kd n)
    (hp : isTree n → (∃ p, q = .hedge p ∧ n = .hedge p) ∨ ∃ b c, q = .derive b c ∧ b < s.names.length ∧ n = .der (s.name b) c) :
    Full nk cm ((q, a) :: h) (push s n) g k c e := by
  have m : makers ((q, a) :: h) = makers h ++ [q] := by rw [makers_cons, ha]; rfl
  have l : (push s n).names.length = s.names.length + 1 := by simp [push]
  have hl := hf.len
  refine ⟨hi, hf.one ha hs, fun x hx ht => ?_, e1, e3, fun n' tk i j t x => ?_, l ▸ cn, ck, cd, keys, m0, cap⟩
  · unfold Par'; rw [m, l]
    by_cases c : x < s.names.length
    · rw [name_push c] at ht ⊢; rw [List.getElem?_append_left (by omega)]
      rcases par x c ht with z | ⟨b, c, z1, z2, z3⟩
      · exact .inl z
      · exact .inr ⟨b, c, z1, by omega, by rw [name_push z2]; exact z3⟩
    · have : x = s.names.length := by omega
      subst this
      rw [name_new] at ht ⊢; rw [← hl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hl]
      rcases hp ht with ⟨p, z1, z2⟩ | ⟨b, c, z1, z2, z3⟩
      · exact .inl ⟨p, congrArg some z1, z2⟩
      · exact .inr ⟨b, c, congrArg some z1, by omega, by rw [name_push z2]; exact z3⟩
  · obtain ⟨cv, y, z1, z2, z3⟩ := eh n' tk i j t x
    exact ⟨cv, y, by omega, by rw [name_push z1]; exact z2, z3⟩
theorem Full.one (H : Full nk cm h s g k c e) {n : KN K} (hi : Inv (push s n) g') (h4 : g'.rev = g.rev) (h5 : g'.ks = g.ks)
    (cn : s.names.length + 1 ≤ c') (hc : c ≤ c') (he : e ≤ e') (ha : isH a = true) (hs : ∀ kd, q.hk = some kd → ShJ kd n)
    (hp : isTree n → (∃ p, q = .hedge p ∧ n = .hedge p) ∨ ∃ b c, q = .derive b c ∧ b < s.names.length ∧ n = .der (s.name b) c) :
    Full nk cm ((q, a) :: h) (push s n) g' k c' e' :=
  Full.one' hi H.hf H.par (h4 ▸ H.e1) (h4 ▸ H.e3) (fun n tk i j t x =>
    let ⟨cv, y, z⟩ := H.eh n tk i j t x; ⟨cv, y, z.1, z.2.1, List.mem_cons_of_mem _ z.2.2⟩) cn (h5 ▸ Nat.le_trans H.ck hc)
    (Nat.le_trans H.cd he) H.keys H.made0 H.cap ha hs hp

noncomputable def wk (nk : Nat) (k : KS K) (p : Party) : Dist (KS K × (K.EK × K.DK)) := withKey K.toKem nk k p fun s x => .pure (s, x)
theorem E_withKey {α : Type} (k : KS K) (p : Party) (f : KS K → K.EK × K.DK → Dist α) (Ψ : α → Rat) :
    (withKey K.toKem nk k p f).E Ψ = (wk nk k p).E fun y => (f y.1 y.2).E Ψ := by
  unfold wk withKey; split
  · simp
  · split <;> simp
theorem wk_kOf (k : KS K) (p : Party) (Ψ : KS K × (K.EK × K.DK) → Rat) :
    (wk nk (kOf k) p).E Ψ = (wk nk k p).E fun y => Ψ (kOf y.1, y.2) := by
  have h1 : (kOf k).keys = k.keys := rfl
  have h2 : (kOf k).nk = k.nk := rfl
  unfold wk withKey
  rw [h1, h2]
  cases k.keys p with
  | some x => simp only [E_pure]
  | none => by_cases c : nk ≤ k.nk <;> simp only [c, if_true, if_false, E_zero_dist, E_bind, E_pure]; rfl
theorem wk_some {p : Party} {x : K.EK × K.DK} (hx : k.keys p = some x) (Ψ : KS K × (K.EK × K.DK) → Rat) :
    (wk nk k p).E Ψ = Ψ (k, x) := by unfold wk withKey; rw [hx]; simp only [E_pure]
theorem Full.key (H : Full nk cm h s g k c e) {p : Party} {y : KS K × (K.EK × K.DK)} (hy : (wk nk k p).Supp y) :
    Full nk cm h s g y.1 c e ∧ y.1.keys p = some y.2 ∧ y.1.cnt = k.cnt := by
  unfold wk withKey at hy; split at hy
  · rename_i x hx; rw [supp_pure hy]; exact ⟨H, hx, rfl⟩
  · rename_i hx
    split at hy
    · obtain ⟨w, hw, _⟩ := hy; simp [Dist.zero] at hw
    · rename_i hn
      obtain ⟨x, sx, hy⟩ := supp_bind hy
      rw [supp_pure hy]
      have mono : ∀ t e, ekOf k t = some e → ekOf { k with keys := E2E.upd k.keys p (some x), nk := k.nk + 1 } t = some e := fun t e z => by
        cases t with
        | inr _ => exact z
        | inl p' =>
          simp only [ekOf, E2E.upd] at z ⊢; split
          · rename_i w; rw [w, hx] at z; cases z
          · exact z
      obtain ⟨ps, c1, c2, c3, c4, c5⟩ := H.cap
      refine ⟨⟨H.inv, H.hf, H.par, fun n tk i j t x z => ?_, fun n tk i j e z => ?_, H.eh, H.cn, H.ck, H.cd, fun p' x' z => ?_, H.made0,
        p :: ps, by simp [c1], by show k.nk + 1 ≤ nk; omega, fun p' x' z => ?_, by simp only [List.map_cons, List.sum_cons]; omega, c5⟩,
        by simp [E2E.upd], rfl⟩
      · obtain ⟨e, b, z1, z2⟩ := H.e1 n tk i j t x z; exact ⟨e, b, mono _ _ z1, z2⟩
      · obtain ⟨t, z1, z2⟩ := H.e3 n tk i j e z; exact ⟨t, mono _ _ z1, z2⟩
      · simp only [E2E.upd] at z; split at z
        · exact Option.some.inj z ▸ sx
        · exact H.keys p' x' z
      · simp only [E2E.upd] at z; split at z
        · rename_i w; exact w ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (c3 p' x' z)
def bump (k : KS K) (p : Party) : KS K := { k with cnt := E2E.upd k.cnt p (k.cnt p + 1) }
theorem sum_cap {f : Party → Nat} (hf : ∀ p, f p ≤ cm) (ps : List Party) : (ps.map f).sum ≤ ps.length * cm := by
  induction ps with
  | nil => simp
  | cons x l ih => have := hf x; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]; omega
theorem sum_bump (f : Party → Nat) (p : Party) (ps : List Party) :
    (ps.map f).sum + (if p ∈ ps then 1 else 0) ≤ (ps.map (E2E.upd f p (f p + 1))).sum := by
  induction ps with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, E2E.upd] at ih ⊢
    by_cases c : x = p
    · subst c; simp only [true_or, if_true]; split at ih <;> omega
    · have c' : ¬ p = x := fun z => c z.symm
      simp only [c, c', false_or, if_false]; omega
section steps
variable {cm' : Nat}
noncomputable def kst (K : Kem1) (nk cm : Nat) : Step (KS K) (KemQ K.toKem) (KemA K.toKem) := (kemSys K.toKem nk cm true).step
theorem K_ek (k : KS K) (p : Party) (Ψ) : (kst K nk cm' k (.ek p)).E Ψ = (wk nk k p).E fun y => Ψ (.ek y.2.1, y.1) := by
  show (withKey K.toKem nk k p _).E Ψ = _; rw [E_withKey]; simp
theorem K_dec (k : KS K) (hm : k.made = []) (p : Party) (ct) (Ψ) : (kst K nk cm' k (.dec p ct)).E Ψ =
    (wk nk k p).E fun y => Ψ (.key (K.dec y.2.2 ct), y.1) := by
  show (withKey K.toKem nk k p _).E Ψ = _
  unfold wk withKey; split
  · simp only [E_pure, hm, List.find?_nil]
  · split <;> simp only [E_zero_dist, E_bind, E_pure, hm, List.find?_nil]
theorem K_enc (k : KS K) (p : Party) (Ψ) : (kst K nk cm' k (.enc p)).E Ψ = (wk nk k p).E fun y =>
    if cm' ≤ y.1.cnt p then 0 else (K.enc y.2.1).E fun r => Ψ (.ct r.1 r.2, bump y.1 p) := by
  show (withKey K.toKem nk k p _).E Ψ = _; rw [E_withKey]
  exact E_congr _ fun y => by split <;> simp [bump]
end steps
theorem E_enc (e : K.EK) (X : K.CT × (Fin 32 → Fin 256) → Rat) : (K.enc e).E X = (unifT Big).E fun b => X (K.encI e (coinsOf b)) := by
  rw [K.enc_eq, E_map]; exact (E_pre 32 (by decide) fun y => X (K.encI e y)).symm

theorem Full.fresh (H : Full nk cm h s g k c e) {cd : Codec} {cv : Nat} {tk : Tk} {i j : Id} {t : Party ⊕ K.EK} (hf : Fair cd h (encQ cv tk i j t))
    (hn : look s.encs ((s.name cv, tk), i, j, t) = none) {ek : K.EK} (he : ekOf k t = some ek) : look g.rev (s.name cv, .coins tk i j ek) = none := by
  apply Classical.byContradiction; intro z
  obtain ⟨t', z1, z2⟩ := H.e3 _ _ _ _ _ z
  obtain ⟨cv', a, l', nm, hm⟩ := H.eh _ _ _ _ _ z2
  have kd : kindAt h cv = some .sv := by cases t <;> exact hf.1
  have ht : isTree (s.name cv) := H.hf.shape cv _ kd
  have ch : RO.chain (makers h) 4 cv' = RO.chain (makers h) 4 cv := by
    rw [H.chain 4 cv' l' (nm ▸ ht), H.chain 4 cv (H.hf.lt kd) ht, nm]
  cases t with
  | inl p => cases t' with
    | inl p' => rw [hf.2.2 cv' p' a hm ch] at z2; exact z2 hn
    | inr e' => exact hf.2.1 cv' e' a hm ch
  | inr e0 => cases t' with
    | inl p' => exact hf.2.2 cv' p' a hm ch
    | inr e' => cases he; cases z1; exact z2 hn

end E2E.SB.D
