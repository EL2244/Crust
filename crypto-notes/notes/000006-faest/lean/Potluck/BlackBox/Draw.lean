import Potluck.BlackBox.Start
import Faest.Proof.SufMisc
/-! The signatures on random messages have uniform digests and coins; clashes and collisions are rare. -/
namespace Faest.BlackBox
open Prog hiding pure bind
open Single (SignerQ SignerSig play)
open Single.Detach (Det q3 q3_inj wp_hash_miss)
variable {C : Ctx} {α β ι : Type} {N : Nat} (k : C.Key) (pk : PK C.P)

/-- A random message and its digest, and the coins of its signature. -/
abbrev Dummy (C : Ctx) := (C.Mu × C.Mu) × Seeds C

def step (det : Bool) : Prog C.O (Dummy C) :=
  (bits (2 * C.P.lam)).bind fun m => (C.pickRho det).bind fun rho => (C.digest pk (toBits m)).bind fun mu =>
  (C.hash .H3 (toBits C.vid ++ C.zH3 pk.x k mu rho) (3 * C.P.lam)).bind fun rs =>
  (C.hash .H7 (toBits (rs.extractLsb' C.P.lam (2 * C.P.lam)) ++ toBits mu) 128).bind fun iv =>
  .pure ((m, mu), rs.extractLsb' 0 _, iv)

inductive HidOf (x : C.Mu × C.Mu) (q : Query) : Prop where
  | h20 : q = ⟨.H20, C.z0 pk (toBits x.1)⟩ → HidOf x q
  | h3 (rho) : q = q3 k pk (x.2, rho) → HidOf x q
  | h7 (s : C.Mu) : q = ⟨.H7, toBits s ++ toBits x.2⟩ → HidOf x q
  | h23 (ch2 a ctr) : q = point C ch2 a x.2 ctr → HidOf x q

variable {k pk}

theorem HidOf.random {x q} (h : HidOf k pk x q) : isRandom q.tag = true := by cases h <;> subst q <;> rfl

theorem HidOf.unique {x y q} (h : HidOf k pk x q) (h' : HidOf k pk y q) : if q.tag = .H20 then x.1 = y.1 else x.2 = y.2 := by
  rcases h with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rcases h' with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, _, _, e⟩ <;>
    try exact Tag.noConfusion (Query.mk.inj e).1
  all_goals first
    | exact toBits_injective (Ctx.z0_inj (Query.mk.inj e).2).2
    | exact congrArg Prod.fst (q3_inj e)
    | exact (point_inj e).2.2.1
    | exact toBits_injective (toBits_append_inj (Query.mk.inj e).2).2

/-- `1 / 2^(2λ)` -/
def unit (C : Ctx) : Rat := 1 / 2 ^ (2 * C.P.lam)

theorem div_unit (x : Rat) : x / 2 ^ (2 * C.P.lam) = x * unit C := by simp only [unit, Rat.div_def, Rat.one_mul]
theorem unit_nonneg : 0 ≤ unit C := by
  simpa [Rat.div_def, unit] using div_le_div_right' (Single.Detach.two_pow_nonneg (2 * C.P.lam)) (show (0 : Rat) ≤ 1 by decide)

theorem avg_eq_unit (v : C.Mu) : avg (fun x : C.Mu => ind (x = v)) = unit C := by
  rw [avg_ind_eq, card_bitVec]; simp [unit]

theorem hid_le (q : Query) : avg (fun x : C.Mu × C.Mu => ind (HidOf k pk x q)) ≤ if isRandom q.tag then unit C else 0 := by
  by_cases h : ∃ y, HidOf k pk y q
  · obtain ⟨y, hy⟩ := h
    rw [ite_eq_left hy.random]
    refine Rat.le_trans (avg_mono fun x => ind_mono fun hx => hx.unique hy) ?_
    by_cases e : q.tag = .H20 <;> simp only [e, ite_true, ite_false, avg_prod, avg_const, avg_eq_unit, Rat.le_refl]
  · refine avg_le fun x => ?_
    rw [ind_false fun hx => h ⟨x, hx⟩]; split
    · exact unit_nonneg
    · exact Rat.le_refl

def randomAsks (l : Log C N) : Nat := asks .H20 l + asks .H23 l + asks .H3 l + asks .H7 l

variable (k pk) in
def Hidden (u : Fin N → C.Mu × C.Mu) (q : Query) : Prop := ∃ j, HidOf k pk (u j) q

theorem touch_le (l : Log C N) :
    avg (fun u : Fin N → C.Mu × C.Mu => ind (Touch (Hidden k pk u) l)) ≤ (N * randomAsks l : Nat) * unit C := by
  induction l with
  | nil => exact avg_le fun u => by rw [ind_false fun ⟨_, _, h, _⟩ => nomatch h]; simp [randomAsks, asks]
  | cons e l ih =>
    cases e with
    | fin j mu => exact Rat.le_trans (avg_mono fun u => ind_mono fun ⟨q, a, h, h'⟩ => ⟨q, a, by simpa using h, h'⟩) ih
    | ro q a =>
      have h1 := avg_ind_exists_le_mul (List.finRange N) (fun j (u : Fin N → C.Mu × C.Mu) => HidOf k pk (u j) q)
        (ε := if isRandom q.tag then unit C else 0) fun j _ => by
          rw [avg_upd j]; simp only [upd_same, avg_const]; exact hid_le q
      have h2 : randomAsks (.ro q a :: l) = randomAsks l + if isRandom q.tag then 1 else 0 := by
        simp only [randomAsks, asks]; cases q.tag <;> simp [isRandom] <;> omega
      refine Rat.le_trans (avg_mono fun u => ind_mono (q := (∃ j ∈ List.finRange N, HidOf k pk (u j) q) ∨ Touch (Hidden k pk u) l) ?_)
        (Rat.le_trans (avg_ind_or_le _ _) ?_)
      · rintro ⟨q', a', h, j, h'⟩
        rcases List.mem_cons.1 h with h | h
        · cases h; exact .inl ⟨j, List.mem_finRange j, h'⟩
        · exact .inr ⟨q', a', h, j, h'⟩
      refine Rat.le_trans (Rat.add_le_add_left.2 ih) (Rat.le_trans (Rat.add_le_add_right.2 h1) ?_)
      rw [h2]; clear h1 h2 ih
      split <;> simp [Nat.mul_add, Rat.add_mul, Rat.add_comm]

/-! ### Drawing the dummies -/

variable (k pk) in
def Clean (L : List (Dummy C)) (d : Cache C.P.M) : Prop :=
  (L.map (·.1.1)).Nodup ∧ ∀ e ∈ d, e.1.tag ≠ .H23 ∧ ∃ x ∈ L, HidOf k pk x.1 e.1

theorem step_le (hP : Ctx.ParamsOK C.P) (det) {L d} (hd : Clean k pk L d) {G : Dummy C → Rat} {F} (hG : ∀ x, G x ≤ 1)
    (hF : ∀ r, 0 ≤ F r) (h : ∀ x d, Clean k pk (L ++ [x]) d → G x ≤ F (x, d)) :
    avg G ≤ wp (step k pk det) d F + (2 * L.length : Nat) * unit C := by
  have hl := hP.lam_ge
  let G' (m mu : C.Mu) : Rat := if m ∈ L.map (·.1.1) ∨ mu ∈ L.map (·.1.2) then 0 else avg fun s => G ((m, mu), s)
  have h1 : avg G ≤ (avg fun m => avg fun mu => G' m mu) + (2 * L.length : Nat) * unit C := by
    rw [avg_prod, avg_prod]
    refine Rat.le_trans (avg_mono fun m => avg_mono
      (g := fun mu => G' m mu + (ind (m ∈ L.map (·.1.1)) + ind (mu ∈ L.map (·.1.2)))) fun mu => ?_) ?_
    · refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (ind_or_le _ _))
      dsimp only [G']; split
      · next e => rw [ind_true e, Rat.zero_add]; exact avg_le fun _ => hG _
      · next e => rw [ind_false e, Rat.add_zero]; exact Rat.le_refl
    simp only [avg_add, avg_const]
    refine Rat.add_le_add_left.2 (Rat.le_trans (Rat.add_le_add_left.2 (Single.Detach.avg_mem _))
      (Rat.le_trans (Rat.add_le_add_right.2 (Single.Detach.avg_mem _)) ?_))
    simp only [div_unit, List.length_map, Nat.two_mul L.length, Rat.natCast_add, Rat.add_mul, Rat.le_refl]
  refine Rat.le_trans h1 (Rat.add_le_add_right.2 ?_)
  rw [step, wp_bind, wp_bits]
  refine avg_mono fun m => ?_
  by_cases hm : m ∈ L.map (·.1.1)
  · exact avg_le fun mu => by dsimp only [G']; rw [ite_eq_left (.inl hm)]; exact wp_nonneg _ _ hF
  have rho {x : Rat} {g : C.Key → Prog C.O (Dummy C)} (h : ∀ r, x ≤ wp (g r) d F) : x ≤ wp ((C.pickRho det).bind g) d F := by
    cases det
    · show x ≤ wp ((bits _).bind g) d F
      rw [wp_bind, wp_bits]; exact le_avg h
    · exact h 0
  refine rho fun rho => ?_
  have new {x : C.Mu × C.Mu} {q} (hq : HidOf k pk x q) (h : if q.tag = .H20 then x.1 ∉ L.map (·.1.1) else x.2 ∉ L.map (·.1.2)) :
      d.lookup q = none := lookup_eq_none_iff'.2 fun a ha => by
    obtain ⟨y, hy, e⟩ := (hd.2 _ ha).2
    have := e.unique hq
    split at h <;> rename_i t <;> simp only [t, ite_true, ite_false] at this <;> exact h (List.mem_map.2 ⟨y, hy, this⟩)
  rw [wp_bind, Ctx.digest, wp_hash_miss (new (x := (m, 0)) (.h20 rfl) hm),
    ← Reg.setWidth (m := C.P.M) (n := 2 * C.P.lam) (by unfold Params.M; omega)]
  refine avg_mono fun a₀ => ?_
  dsimp only [G']
  generalize a₀.setWidth _ = mu
  split
  · exact wp_nonneg _ _ hF
  rename_i hmu
  replace hmu : mu ∉ L.map (·.1.2) := fun e => hmu (.inr e)
  have ne {t t' x y} (h : t ≠ t') : (⟨t, x⟩ : Query) ≠ ⟨t', y⟩ := fun e => h (Query.mk.inj e).1
  rw [wp_bind, wp_hash_miss ((lookup_cons_ne (ne (by decide)) _ _).trans (new (x := (m, mu)) (.h3 rho rfl) hmu)), avg_prod,
    ← (Reg.extract (m := 3 * C.P.lam) 0 C.P.lam (by omega)).comp (Reg.setWidth (m := C.P.M) (by unfold Params.M; omega))]
  refine avg_mono fun a₁ => ?_
  dsimp only
  rw [wp_bind, wp_hash_miss ((lookup_cons_ne (ne (by decide)) _ _).trans ((lookup_cons_ne (ne (by decide)) _ _).trans
    (new (x := (m, mu)) (.h7 _ rfl) hmu))), ← Reg.setWidth (m := C.P.M) (n := 128) (by unfold Params.M; omega)]
  refine avg_mono fun a₂ => h _ _ ⟨?_, fun e he => ?_⟩
  · rw [List.map_append]
    exact List.nodup_append.2 ⟨hd.1, by simp, fun a ha b hb e => hm (by simp at hb; rwa [← hb, ← e])⟩
  · have me {x : Dummy C} : x ∈ L ++ [x] := by simp
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | rfl | he
    · exact ⟨nofun, _, me, .h7 _ rfl⟩
    · exact ⟨nofun, _, me, .h3 _ rfl⟩
    · exact ⟨nofun, _, me, .h20 rfl⟩
    · exact (hd.2 e he).imp id (Exists.imp fun _ => And.imp_left (List.mem_append_left _))

theorem draw_le (hP : Ctx.ParamsOK C.P) (det) (n : Nat) {G : Vector (Dummy C) n → Rat} {F} (hG : ∀ v, G v ≤ 1)
    (hF : ∀ r, 0 ≤ F r) (h : ∀ v d, Clean k pk v.toList d → G v ≤ F (v, d)) :
    avg G ≤ wp (vec (step k pk det) n) [] F + (n * n : Nat) * unit C := by
  induction n with
  | zero => simpa [avg_vec_zero, vec, Rat.add_zero] using h #v[] [] ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | succ n ih =>
    rw [avg_vec_succ]
    simp only [vec, wp_bind, wp_pure]
    refine Rat.le_trans (ih (F := fun r => wp (step k pk det) r.2 (fun x => F (r.1.push x.1, x.2)) + (2 * n : Nat) * unit C)
      (fun _ => avg_le fun _ => hG _)
      (fun _ => Rat.add_nonneg (wp_nonneg _ _ fun _ => hF _) (Rat.mul_nonneg Rat.natCast_nonneg unit_nonneg)) fun v d hd => ?_) ?_
    · have := step_le hP det hd (G := fun x => G (v.push x)) (F := fun x => F (v.push x.1, x.2)) (fun _ => hG _) (fun _ => hF _)
        fun x d hd => h _ _ (by rwa [Vector.toList_push])
      rwa [Vector.length_toList] at this
    · rw [wp_add, wp_const, Rat.add_assoc, ← Rat.add_mul, ← Rat.natCast_add]
      exact Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2
        (by simp only [Nat.succ_mul n, Nat.mul_succ]; omega)) unit_nonneg)

/-! ### Collisions of the message digest -/

def Collides (l : Log C N) : Prop := ∃ x y a b, Event.ro ⟨.H20, x⟩ a ∈ l ∧ Event.ro ⟨.H20, y⟩ b ∈ l ∧ x ≠ y ∧
  a.setWidth (2 * C.P.lam) = b.setWidth _

theorem det_none {m P} {p : Prog (RO m) α} (h : Det P p) {b : Query → Bool} (hb : ∀ q, P q → b q = false) :
    AtMost (S := RO m) b p 0 := by
  induction p with
  | pure a => trivial
  | unif n k _ => exact False.elim h
  | query q k ih =>
    exact atMost_query.2 ⟨fun e => by simp [hb q h.1] at e, fun r => (ih r (h.2 r)).mono (Nat.zero_le _)⟩

theorem pool_atMost [NeZero N] {S : Sig} {b : S.Q → Bool} {ro fin t c n m} (pub)
    (h1 : ∀ l (q : Query), AtMost b (ro l q) (if q.tag = t then 1 else 0)) (h2 : ∀ j mu, AtMost b (fin j mu) c)
    {X : Prog (SignerSig C (Fin N)) α} (hn : X.AtMost (SignerQ.isRO t) n) (hm : X.AtMost SignerQ.isFin m) (s) :
    AtMost b (X.simulate (pool C pub ro fin) s) (n + c * m) :=
  (atMost_simulate₂ (h := pool C pub ro fin) (c₁ := 1) (c₂ := c) (fun q s => by
    cases q
    · exact ((h1 _ _).map _).mono (by simp [SignerQ.isRO])
    · trivial
    · exact ((h2 _ _).map _).mono (by simp [SignerQ.isFin])) hn hm s).mono (by omega)

theorem exists_bound {m} (p : Prog (RO m) α) (b) : AtMost (S := RO m) b p (Transfer.queries p).length := by
  have le {ι} {l : List ι} {i} (h : i ∈ l) (f : ι → List Query) : (f i).length ≤ (l.flatMap f).length :=
    (List.sublist_flatten_of_mem (List.mem_map_of_mem h)).length_le
  induction p with
  | pure a => trivial
  | unif n k ih => exact fun i => (ih i).mono (le (List.mem_finRange i) fun i => Transfer.queries (k i))
  | query q k ih =>
    refine atMost_query.2 ⟨fun _ => Nat.succ_pos _, fun r => (ih r).mono ?_⟩
    have := le (Enum.complete r) fun i => Transfer.queries (k i)
    split
    · exact this
    · exact Nat.le_succ_of_le this

theorem collides_le [NeZero N] (H₀ P) {X : Prog (SignerSig C (Fin N)) α} {n m} (hn : X.AtMost (SignerQ.isRO .H20) n)
    (hm : X.AtMost SignerQ.isFin m) :
    ex (X.simulate (realHand H₀ P) (0, [])) (fun r => ind (Collides r.2.2)) ≤ (n * n : Nat) * unit C := by
  have h1 : AtMost (S := C.O) (fun q : Query => q.tag = .H20) (X.simulate (realHand H₀ P) (0, [])) (n + 0 * m) := by
    unfold realHand hand
    refine pool_atMost _ (fun _ q => ?_) (fun j mu => by
      have := random_challenge (P j).pub.ch2 (P j).a mu
      generalize C.challenge _ _ _ = p at this ⊢
      exact (det_none this fun _ e => by simp [e]).map _) hn hm _
    split
    · simpa using atMost_ask (S := C.O) (p := fun q : Query => q.tag = .H20) q
    · trivial
  have h2 := all_nested (h := realHand H₀ P) (g := lazyRO)
    (I := fun s (c : Cache C.P.M) => ∀ x a, Event.ro ⟨.H20, x⟩ a ∈ s.2 → (⟨.H20, x⟩, a) ∈ c) (fun q s c h => by
      cases q with
      | pre => exact h
      | fin j mu =>
        simp only [hand, pool]
        generalize C.challenge _ _ _ = p
        exact all_run_bind.2 ((run_suffix _ c).mono fun r hr => all_pure.2 fun x a e => hr.1.subset (h x a (by simpa using e)))
      | ro q =>
        simp only [hand, pool]
        split
        · refine all_run_bind.2 (all_run_ask (fun b hb => all_pure.2 fun x a e => ?_) fun _ b => all_pure.2 fun x a e => ?_) <;>
            rcases List.mem_cons.1 e with e | e
          · cases e; exact mem_of_lookup hb
          · exact h x a e
          · cases e; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h x a e)
        · next t => exact fun x a e => (List.mem_cons.1 e).elim (fun e => by cases e; exact absurd rfl t) (h x a))
    X (s := (0, [])) (t := []) fun _ _ h => absurd h List.not_mem_nil
  generalize X.simulate _ _ = p at h1 h2
  have := Ctx.collT_bound (C := C) .H20 (n := 2 * C.P.lam) (by unfold Params.M; omega) (p := p)
    (h := fun t => if t = .H20 then n else (Transfer.queries p).length) fun t => by
      dsimp only; split
      · subst t; simpa using h1
      · exact exists_bound ..
  rw [ite_eq_left rfl, div_unit, ← Rat.natCast_mul] at this
  exact Rat.le_trans (wp_mono_on h2 fun r hr => ind_mono fun ⟨x, y, a, b, e1, e2, ne, e⟩ =>
    ⟨_, hr _ _ e1, _, hr _ _ e2, rfl, rfl, fun e => ne (Query.mk.inj e).2, e⟩) this

end Faest.BlackBox
