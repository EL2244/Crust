import Potluck.BlackBox.V3Pure
/-! The routing is injective and stable, so the routed oracle is again a random oracle. -/
namespace Faest.BlackBox.V3
open Prog hiding pure bind
open Single (SignerQ SignerSig)
variable {C : Ctx} {α : Type} {N e w : Nat} {P : Fin N → C.Presig}

def asked : Log C N → List Query
  | [] => []
  | .ro q _ :: l => q :: asked l
  | .fin _ _ :: l => asked l

theorem mem_asked {l : Log C N} {q a} (h : Event.ro q a ∈ l) : q ∈ asked l := by
  induction h with
  | head => exact List.mem_cons_self
  | tail e _ ih => cases e; exact List.mem_cons_of_mem _ ih; exact ih

theorem mem_tried {l : Log C N} {st q} : q ∈ tried C st l ↔ hasStem C st q = true ∧ q ∈ asked l := by
  induction l with
  | nil => simp [tried, asked]
  | cons e l ih =>
    cases e
    · simp only [tried, asked]; grind
    · exact ih

theorem self_tried {l : Log C N} {q : Query} (t : q.tag = .H23) (h : q ∈ asked l) : q ∈ tried C (stemOf C q) l :=
  mem_tried.2 ⟨by simp [hasStem, t], h⟩

theorem stemOf_point (ch2 a mu c) : stemOf C (point C ch2 a mu c) = toBits ch2 ++ bitsK a.toList := by
  simp only [stemOf, point, Ctx.z3']
  rw [List.append_assoc, List.take_left' (by simp; omega)]

/-- A stem was hashed before its signature was issued. -/
def Soon (P : Fin N → C.Presig) : Log C N → Prop
  | [] => False
  | .ro _ _ :: l => Soon P l
  | .fin j _ :: l => tried C (stem C (P j)) l ≠ [] ∨ Soon P l

def Ok (P : Fin N → C.Presig) (l : Log C N) : Prop := ¬ Soon P l ∧ Once l
def Apart (P : Fin N → C.Presig) : Prop := ∀ i j, stem C (P i) = stem C (P j) → i = j

theorem Ok.tail {x l} (h : Ok P (x :: l)) : Ok P l := by
  cases x; exact h; exact ⟨fun s => h.1 (.inr s), (List.nodup_cons.1 h.2).2⟩

abbrev plain (P : Fin N → C.Presig) := parsed P fun _ => 0

def Written (P : Fin N → C.Presig) (l : Log C N) (q : Query) : Prop :=
  (source C (plain P) q l).isSome ∧ (fieldCtr C q).toNat < 2 ^ 31
def Known (P : Fin N → C.Presig) (l : Log C N) (q : Query) : Prop := q ∈ asked l ∨ Written P l q

theorem Written.elim {l q} (h : Written P l q) : ∃ j mu, (j, mu) ∈ fins l ∧
    q = point C (P j).pub.ch2 (P j).a mu (fieldCtr C q) ∧ stemOf C q = stem C (P j) := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h.1
  obtain ⟨mu, m, e⟩ := source_some hj
  exact ⟨j, mu, mem_fins m, e, (congrArg (stemOf C) e).trans (stemOf_point ..)⟩

theorem route_ro {l : Log C N} {x a q} (h : q = x ∨ Known P l q) :
    route C e w (plain P) (.ro x a :: l) q = route C e w (plain P) l q := by
  by_cases t : q.tag = .H23
  case neg => simp only [route, ite_eq_right t]
  by_cases hw : Written P l q
  · simp only [route, counter, source, hw.1, hw.2, and_self, ite_true]
  have : rank C (.ro x a :: l) q = rank C l q := by
    simp only [rank, tried]; split
    · rw [List.idxOf_append]; split
      · rfl
      · next n =>
        obtain rfl := h.resolve_right fun k => n (self_tried t (k.resolve_right hw))
        simp [List.idxOf_eq_length n]
    · rfl
  unfold route counter; rw [this]; rfl

theorem stable {l : Log C N} {x q} (ok : Ok P (x :: l)) (h : Known P l q) :
    Known P (x :: l) q ∧ route C e w (plain P) (x :: l) q = route C e w (plain P) l q := by
  cases x with
  | ro x a => exact ⟨h.imp_left (List.mem_cons_of_mem _), route_ro (.inr h)⟩
  | fin j mu =>
    have s : (source C (plain P) q (.fin j mu :: l)).isSome = (source C (plain P) q l).isSome := by
      rw [source]; split
      · next e =>
        refine (h.resolve_left fun a => ok.1 (.inl (List.ne_nil_of_mem (a := q) ?_))).1.symm
        have := self_tried (congrArg Query.tag e) a
        rwa [congrArg (stemOf C) e, stemOf_point] at this
      · rfl
    exact ⟨by unfold Known Written; rwa [s], by unfold route counter; rw [s]; rfl⟩

theorem half_ge (e : Nat) : 2 ^ 31 ≤ 2 ^ (31 + e) := Nat.pow_le_pow_right (by decide) (by omega)

theorem counter_some {l : Log C N} {q c} (h : counter C e w (plain P) l q = some c) : c < 2 * 2 ^ (31 + e) ∧
    (Written P l q ∧ c = (fieldCtr C q).toNat ∨
      ¬ Written P l q ∧ 2 ^ (31 + e) ≤ c ∧ rank C l q + 2 ^ (31 + e) = 2 ^ (31 + e) * w + c) := by
  have := half_ge e
  unfold counter at h
  generalize 2 ^ (31 + e) = half at *
  split at h <;> rename_i hw
  · cases h; exact ⟨by have := hw.2; omega, .inl ⟨hw, rfl⟩⟩
  split at h <;> cases h
  subst w
  have := Nat.div_add_mod (rank C l q) half
  have := Nat.mod_lt (rank C l q) (y := half) (by omega)
  exact ⟨by omega, .inr ⟨hw, by omega, by omega⟩⟩

theorem high_toNat {c} (h : c < 2 * 2 ^ (31 + e)) : (BitVec.ofNat e (c / 2 ^ 32)).toNat = c / 2 ^ 32 := by
  rw [Nat.pow_add] at h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem wide_inj {s s' c c'} (h : c < 2 * 2 ^ (31 + e)) (h' : c' < 2 * 2 ^ (31 + e)) (x : widePoint e s c = widePoint e s' c') :
    s = s' ∧ c = c' := by
  obtain ⟨x, hi⟩ := List.append_inj' (Query.mk.inj x).2 (by simp)
  obtain ⟨x, lo⟩ := List.append_inj' x (by simp)
  have a := congrArg BitVec.toNat (toBits_injective hi)
  have b := congrArg BitVec.toNat (toBits_injective lo)
  rw [high_toNat h, high_toNat h'] at a
  simp only [BitVec.toNat_ofNat] at b
  exact ⟨x, by omega⟩

theorem route_tag (T) (l : Log C N) (q) : (route C e w T l q).tag = q.tag := by
  unfold route; split
  · next t => cases counter C e w T l q; rfl; exact t.symm
  · split <;> rfl

theorem route_other (T) (l : Log C N) {q : Query} (a : q.tag ≠ .H23) (b : q.tag ≠ .H3) : route C e w T l q = q := by
  rw [route, ite_eq_right a, ite_eq_right b]

theorem fst_unique {β γ : Type} {l : List (β × γ)} (h : (l.map (·.1)).Nodup) {j a b} (x : (j, a) ∈ l) (y : (j, b) ∈ l) : a = b := by
  induction l <;> grind

theorem route_inj (ap : Apart P) {l : Log C N} {q q'} (ok : Ok P l) (h : Known P l q) (h' : Known P l q')
    (x : route C e w (plain P) l q = route C e w (plain P) l q') : q = q' := by
  have t := congrArg Query.tag x
  rw [route_tag, route_tag] at t
  have aw (x : away C e q = away C e q') : q = q' := by cases q; cases q'; simpa [away] using x
  have ne q q' c : away C e q ≠ widePoint e (stemOf C q') c := fun x => by
    have := congrArg (·.inp.length) x
    simp [away, widePoint, stemOf] at this; omega
  rw [route, route, ← t] at x
  split at x
  case isFalse => split at x; exact aw x; exact x
  rename_i t23
  cases c : counter C e w (plain P) l q <;> cases c' : counter C e w (plain P) l q' <;> simp only [c, c', Option.elim] at x
  · exact aw x
  · exact absurd x (ne _ _ _)
  · exact absurd x.symm (ne _ _ _)
  obtain ⟨st, rfl⟩ := wide_inj (counter_some c).1 (counter_some c').1 x
  have := half_ge e
  rcases (counter_some c).2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases (counter_some c').2 with ⟨a', b'⟩ | ⟨a', b'⟩
  · obtain ⟨j, mu, m, y, s⟩ := a.elim
    obtain ⟨j', mu', m', y', s'⟩ := a'.elim
    obtain rfl := ap j j' (by rw [← s, ← s', st])
    rw [y, BitVec.eq_of_toNat_eq (b.symm.trans b'), fst_unique ok.2 m m', ← y']
  · have := a.2; omega
  · have := a'.2; omega
  · have r : rank C l q = rank C l q' := by omega
    have m := self_tried t23 (h.resolve_right a)
    have m' := self_tried (t ▸ t23) (h'.resolve_right a')
    rw [rank, rank] at r; rw [st] at r m
    generalize tried C _ l = L at r m m'
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem m), ← List.getElem_idxOf (List.idxOf_lt_length_of_mem m')]
    simp only [r]

/-- The points of `H₃` that the v3 signer reads. -/
def Own (C : Ctx) (q : Query) : Prop := ∃ x k mu rho, q = ⟨.H3, C.zH3 x k mu rho⟩

theorem not_own (T) (l : Log C N) (q) : ¬ Own C (route C e w T l q) := fun ⟨x, k, mu, rho, h⟩ => by
  have t : q.tag = .H3 := (route_tag ..).symm.trans (congrArg Query.tag h)
  have := congrArg (·.inp.length) h
  cases s : C.skWithX <;> simp [route, t, away, Ctx.zH3, Ctx.skPrefix, s] at this <;> omega

variable (e w P) in
structure Iso (l : Log C N) (c d : Cache C.P.M) : Prop where
  ok : Ok P l
  agree : ∀ q, Known P l q → c.lookup q = d.lookup (route C e w (plain P) l q)
  left : ∀ q, ¬ Known P l q → c.lookup q = none
  right : ∀ x ∈ d, Own C x.1 ∨ ∃ q, Known P l q ∧ x.1 = route C e w (plain P) l q

theorem Iso.cons (ap : Apart P) {l c d x} (h : Iso e w P l c d) (ok : Ok P (x :: l)) : Iso e w P (x :: l) c d := by
  have s q := stable (e := e) (w := w) (q := q) ok
  refine ⟨ok, fun q hq => ?_, fun q n => h.left q fun k => n (s q k).1,
    fun y hy => (h.right y hy).imp_right fun ⟨q, k, r⟩ => ⟨q, (s q k).1, r.trans (s q k).2.symm⟩⟩
  by_cases k : Known P l q
  · rw [(s q k).2]; exact h.agree q k
  refine (h.left q k).trans (lookup_eq_none_iff'.2 fun a ha => (h.right _ ha).elim (not_own _ _ _) fun ⟨q', k', r⟩ => k ?_).symm
  rwa [route_inj ap ok hq (s q' k').1 (r.trans (s q' k').2.symm)]

theorem Iso.ask (ap : Apart P) {l c d q x} (h : Iso e w P l c d) (hq : Known P l q) (hx : route C e w (plain P) l q = x)
    {f g : C.Ans × Cache C.P.M → Rat} (hfg : ∀ a c d, Iso e w P l c d → f (a, c) ≤ g (a, d)) :
    wp (ask (S := C.O) q) c f ≤ wp (ask (S := C.O) x) d g := by
  subst hx
  cases e : c.lookup q with
  | some a => rw [wp_ask_hit e, wp_ask_hit ((h.agree q hq).symm.trans e)]; exact hfg _ _ _ h
  | none =>
    rw [wp_ask_miss e, wp_ask_miss ((h.agree q hq).symm.trans e)]
    refine avg_mono fun a => hfg _ _ _ ⟨h.ok, fun x hx => ?_, fun x n => ?_, List.forall_mem_cons.2 ⟨.inr ⟨q, hq, rfl⟩, h.right⟩⟩
    · by_cases e : x = q
      · rw [e, lookup_cons_self, lookup_cons_self]
      · rw [lookup_cons_ne e, lookup_cons_ne fun e' => e (route_inj ap h.ok hx hq e')]; exact h.agree x hx
    · rw [lookup_cons_ne (by rintro rfl; exact n hq)]; exact h.left x n

def low (e : Nat) (st : Bits) (c : BitVec 32) : Query := widePoint e st c.toNat

theorem Iso.grind (ap : Apart P) {l j mu c d} (h : Iso e w P (.fin j mu :: l) c d) {f g : Option (C.Key × BitVec 32) × Cache C.P.M → Rat}
    (hfg : ∀ a c d, Iso e w P (.fin j mu :: l) c d → f (a, c) ≤ g (a, d)) :
    wp (short C (point C (P j).pub.ch2 (P j).a mu)) c f ≤ wp (short C (low e (stem C (P j)))) d g := by
  suffices ∀ n i, i + n ≤ 2 ^ 31 → wp (search C (point C (P j).pub.ch2 (P j).a mu) n i) c f ≤ wp (search C (low e (stem C (P j))) n i) d g by
    unfold short; exact this _ _ (by decide)
  intro n
  induction n generalizing c d with
  | zero => exact fun _ _ => hfg _ c d h
  | succ n ih =>
    intro i hi
    have x (q) (k : C.Ans → Prog C.O (Option (C.Key × BitVec 32))) : Prog.query (S := C.O) q k = (Prog.ask (S := C.O) q).bind k := rfl
    rw [search, search, x, x, wp_bind, wp_bind]
    have s : Written P (.fin j mu :: l) (point C (P j).pub.ch2 (P j).a mu (.ofNat 32 i)) := by
      simp only [Written, source, fieldCtr_point, plain, parsed, ite_true, BitVec.toNat_ofNat]; exact ⟨rfl, by omega⟩
    refine h.ask ap (.inr s) ?_ fun a c d h => ?_
    · rw [route, ite_eq_left (by rfl), counter, ite_eq_left ⟨s.1, s.2⟩, fieldCtr_point, stemOf_point]; rfl
    dsimp only
    split
    · exact hfg _ c d h
    · exact ih h _ (by omega)

variable [NeZero N]

def shortHand (H₀ : Hash C.P.M) (P : Fin N → C.Presig) (ρ : Log C N → Query → Query) (pt : Fin N → C.Mu → BitVec 32 → Query) :
    Handler (SignerSig C (Fin N)) C.O (Nat × Log C N) :=
  pool C (P · |>.pub) (fun l q => if isRandom q.tag then ask (S := C.O) (ρ l q) else .pure (H₀ q))
    fun j mu => (short C (pt j mu)).bind fun x => .pure ((P j).a, x.map fun x => mask C mu (bare (P j) x))

abbrev direct (H₀ : Hash C.P.M) (P : Fin N → C.Presig) := shortHand H₀ P (fun _ q => q) fun j => point C (P j).pub.ch2 (P j).a
abbrev routed (e w : Nat) (H₀ : Hash C.P.M) (P : Fin N → C.Presig) :=
  shortHand H₀ P (route C e w (plain P)) fun j _ => low e (stem C (P j))

theorem reroute (ap : Apart P) (H₀) {W : α × Nat × Log C N → Prop} (hW : ∀ r, W r → Ok P r.2.2)
    (X : Prog (SignerSig C (Fin N)) α) : ∀ s c d, Iso e w P s.2 c d →
    wp (X.simulate (direct H₀ P) s) c (fun r => ind (W r.1)) ≤ wp (X.simulate (routed e w H₀ P) s) d fun r => ind (W r.1) := by
  have lost (X : Prog (SignerSig C (Fin N)) α) (s : Nat × Log C N) (c) (h : ¬ Ok P s.2) :
      wp (X.simulate (direct H₀ P) s) c (fun r => ind (W r.1)) ≤ 0 :=
    expect_le_on ((pool_mono (B := fun l => ¬ Ok P l) (fun _ _ n o => n o.tail) _ _ _ X h).simulate _ _)
      fun r hr => by rw [ind_false fun w => hr (hW _ w)]; exact Rat.le_refl
  generalize hr : direct H₀ P = h₁ at lost
  generalize hm : routed e w H₀ P = h₂
  induction X with
  | pure a => exact fun _ _ _ _ => Rat.le_refl
  | unif n k ih => intro s c d h; simp only [simulate_unif, wp_unif]; exact avg_mono fun i => ih i s c d h
  | query q k ih =>
    intro s c d h
    rw [simulate_query, simulate_query, ← congrFun hr q, ← congrFun hm q]
    cases q with
    | pre => exact ih _ _ c d h
    | ro q =>
      simp only [shortHand, pool, wp_bind, wp_pure]
      split
      · exact (h.cons ap (x := .ro q 0) h.ok).ask ap (.inl List.mem_cons_self) (route_ro (.inl rfl))
          fun a c d h => ih a (s.1, .ro q a :: s.2) c d ⟨h.1, h.2, h.3, h.4⟩
      · exact ih _ (s.1, .ro q _ :: s.2) c d (h.cons ap h.ok)
    | fin j mu =>
      rw [direct, routed, shortHand, shortHand, wp_pool_fin, wp_pool_fin]
      by_cases ok : Ok P (.fin j mu :: s.2)
      · simp only [wp_bind, wp_pure]
        refine (h.cons ap ok).grind ap fun a c d h => ?_
        dsimp only
        generalize Option.map _ a = σ
        exact ih ((P j).a, σ) (s.1, .fin j mu :: s.2) c d h
      · exact Rat.le_trans (wp_le _ _ fun r => lost (k r.1) (s.1, .fin j mu :: s.2) r.2 ok)
          (wp_nonneg _ _ fun _ => wp_nonneg _ _ fun _ => ind_nonneg _)

theorem fix_short (H₀ H : Hash C.P.M) (P : Fin N → C.Presig) {ρ : Log C N → Query → Query} (pt)
    (h1 : ∀ l q, (ρ l q).tag = q.tag) (h2 : ∀ l q, q.tag ≠ .H23 → q.tag ≠ .H3 → ρ l q = q) (X : Prog (SignerSig C (Fin N)) α) (s) :
    fix H (X.simulate (shortHand H₀ P ρ pt) s) = X.simulate (purePool (P · |>.pub) (fun l q => merge H₀ H (ρ l q))
      fun j mu => ((P j).a, (ev H (short C (pt j mu))).map fun x => mask C mu (bare (P j) x))) s := by
  unfold shortHand
  refine fix_pool (fun l q => ?_) (fun j mu => ?_) X s
  · simp only [merge, h1]
    split
    · rfl
    · next h => rw [h2 l q (fun e => h (by rw [e]; rfl)) fun e => h (by rw [e]; rfl)]; rfl
  · rw [fix_bind, fix_det H (any_short _), pure_bind', fix_pure]

end Faest.BlackBox.V3
