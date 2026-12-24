import MoulinCores.Witness.Engine.Layouts
import MoulinCores.Witness.Engine.Words
import SeedEngine.Witness.Packs

/-! # Layouts that pack all kept and open places

Places of one kind, round and slot are counted through, and each run of `w` of them shares a slot of one bundle, along a basis of the points. -/
noncomputable section
namespace MoulinCores.Run.Witness
open Common Finset Function Classical Module SeedEngine SeedEngine.Setting SeedEngine.Witness Frame

/-! ## Ways into bundles -/
/-- A ring for messages, with `w` ways into it and back. -/
structure Packer {H σ : Type} (k : Kind H σ) (w : ℕ) where
  (carrier : Carrier H σ) (pack : Fin w → k.Pack carrier) (back : Fin w → carrier.T →+ k.V)
/-- Each way back reads its own value and no other. -/
def Packer.Reads {H σ : Type} {k : Kind H σ} {w : ℕ} (P : Packer k w) : Prop :=
  ∀ c c' v, P.back c ((P.pack c').map (k.up v)) = if c = c' then v else 0

section Rings
variable {H σ E K : Type} [Field E] [Field K] {n : ℕ}
/-- The rank of a ring of points is the degree of its residue field. -/
theorem Cover.rank [CharP E 2] (G : Cover n E) : 2 ^ Fintype.card G.ι = Nat.card E := by
  let g (v : G.ι → ZMod 2) : G.R := ∑ i, ((v i).val : ZMod (2 ^ (n + 1))) • G.basis i
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  have cast (m : ℕ) : ((m : ZMod 2).val : E) = m := by
    conv_rhs => rw [← Nat.mod_add_div m 2]
    rw [ZMod.val_natCast]; push_cast; rw [two]; simp
  have red (c : G.ι → ℕ) : G.red (∑ i, (c i : ZMod (2 ^ (n + 1))) • G.basis i) = ∑ i, (c i : E) * G.red (G.basis i) := by
    simp only [map_sum, Algebra.smul_def, map_natCast, map_mul]
  have bij : Bijective fun v => G.red (g v) := by
    refine ⟨fun v v' h => funext fun i => ?_, fun z => ?_⟩
    · obtain ⟨y, hy⟩ := G.ker (g v - g v') (by rw [map_sub, sub_eq_zero]; exact h)
      have := congrArg (fun a => ZMod.castHom (dvd_pow_self 2 n.succ_ne_zero) (ZMod 2) (G.basis.repr a i)) hy
      simp only [map_sub, Finsupp.sub_apply, g, congrFun (G.basis.repr_sum_self _) i, map_natCast, ZMod.natCast_zmod_val] at this
      rw [show (2 : G.R) * y = (2 : ZMod (2 ^ (n + 1))) • y by rw [Algebra.smul_def, map_ofNat], map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
        map_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul, sub_eq_zero] at this
      exact this
    · obtain ⟨y, rfl⟩ := G.onto z
      refine ⟨fun i => (G.basis.repr y i).val, ?_⟩
      conv_rhs => rw [← G.basis.sum_repr y]
      have := red fun i => (G.basis.repr y i).val
      simp only [ZMod.natCast_zmod_val] at this
      simp only [g, red, cast, this]
  rw [← Nat.card_eq_of_bijective _ bij, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]

/-- **Values modulo `2^(m + 1)`** travel in the ring of points modulo `2^(m + 1)`, along its basis. -/
theorem Tower.packs [CharP E 2] (T : Tower n E K) (s : Spots H σ E) (h : 15 ≤ Nat.card K) {w : ℕ} (hw : Nat.card E = 2 ^ w) (m : Fin (n + 1)) :
    ∃ P : Packer ((T.words s h).kind m) w, P.Reads := by
  let G := T.low
  have e : Fin w ≃ G.ι := (Fintype.equivFinOfCardEq (Nat.pow_right_injective le_rfl (G.rank.trans hw))).symm
  let I : Ideal G.R := Ideal.span {(2 : G.R) ^ (m.val + 1)}
  let π := ZMod.castHom (pow_dvd_pow 2 (by omega : m.val + 1 ≤ n + 1)) (ZMod (2 ^ (m.val + 1)))
  let ρ : G.R →+* G.R ⧸ I := Ideal.Quotient.mk I
  let f (c : Fin w) : G.R →+ ZMod (2 ^ (m.val + 1)) := π.toAddMonoidHom.comp (G.basis.coord (e c)).toAddMonoidHom
  have kill (c) : ∀ y ∈ I.toAddSubgroup, f c y = 0 := fun y hy => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (show y ∈ I from hy)
    change π (G.basis.repr _ (e c)) = 0
    rw [show (2 : G.R) ^ (m.val + 1) * z = ((2 : ZMod (2 ^ (n + 1))) ^ (m.val + 1)) • z by rw [Algebra.smul_def, map_pow, map_ofNat], map_smul,
      Finsupp.smul_apply, smul_eq_mul, map_mul, map_pow, map_ofNat]
    exact mul_eq_zero_of_left (by exact_mod_cast ZMod.natCast_self (2 ^ (m.val + 1))) _
  have fin : Fintype (G.R ⧸ I) := Fintype.ofFinite _
  let t := (G.spots s).map ρ
  refine ⟨⟨⟨G.R ⧸ I, t.points, t.slots⟩, fun c => packOfHom ρ (fun _ => rfl) (fun _ => rfl) ?_ (ρ (G.basis (e c))),
    fun c => QuotientAddGroup.lift I.toAddSubgroup (f c) (kill c)⟩, fun c c' v => ?_⟩
  · rintro _ ⟨c, rfl⟩ z
    change π ((T.words s h).pr ((T.words s h).alg c)) = 0 at z
    rw [Words.pr_alg, ← ZMod.natCast_zmod_val c, map_natCast, ZMod.natCast_eq_zero_iff] at z
    obtain ⟨d, hd⟩ := z
    refine (Ideal.Quotient.eq_zero_iff_mem (I := I)).2 (Ideal.mem_span_singleton.2 ⟨d, ?_⟩)
    rw [← ZMod.natCast_zmod_val c, hd, map_natCast]; push_cast; rfl
  · change f c (G.basis (e c') * algebraMap (ZMod (2 ^ (n + 1))) G.R (v.val : ℕ)) = _
    change π (G.basis.repr _ (e c)) = _
    rw [mul_comm, ← Algebra.smul_def, map_smul, G.basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases z : c = c'
    · simp [z]
    · simp [z, Ne.symm z]
end Rings

/-! ## Counting places through -/
section Rank
variable {α β : Type} [Fintype α] (key : α → β)
/-- The number of earlier elements with the same key. -/
def rank (x : α) : ℕ := #{y | key y = key x ∧ Fintype.equivFin α y < Fintype.equivFin α x}
theorem rank_le (x : α) : rank key x ≤ Fintype.card α := card_le_univ _
theorem rank_lt {x y : α} (k : key x = key y) (h : Fintype.equivFin α x < Fintype.equivFin α y) : rank key x < rank key y :=
  card_lt_card ⟨fun z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.1.trans k, (mem_filter.1 hz).2.2.trans h⟩,
    fun s => lt_irrefl _ (mem_filter.1 (s (mem_filter.2 ⟨mem_univ _, k, h⟩))).2.2⟩
theorem rank_inj {x y : α} (k : key x = key y) (h : rank key x = rank key y) : x = y := by
  rcases lt_trichotomy (Fintype.equivFin α x) (Fintype.equivFin α y) with l | l | l
  exacts [absurd h (rank_lt key k l).ne, (Fintype.equivFin α).injective l, absurd h (rank_lt key k.symm l).ne']
end Rank

/-! ## The layout -/
theorem when_bundle {G : Setting} (P : G.Program) {x b} (h : P.bundle x = some b) (all : ∀ y, P.bundle y = some b → P.round y = P.round x) :
    P.round x = P.when (.bundle b) :=
  le_antisymm (le_sup (f := P.round) (mem_filter.2 ⟨mem_univ x, h⟩)) (Finset.sup_le fun y hy => (all y (mem_filter.1 hy).2).le)
theorem joined_back {G : Setting} (P : G.Program) {β : Type} [AddCommMonoid β] {x b} (f : (G.carrier b).T →+ β) (y) (h : P.bundle x = some b)
    (off : ∀ z ≠ x, P.bundle z = some b → P.maskSlot z = P.maskSlot x → f ((P.pack z b).map (y z)) = 0) :
    f (P.joined b y (P.maskSlot x)) = f ((P.pack x b).map (y x)) := by
  rw [Program.joined, map_sum]
  exact sum_eq_single_of_mem x (mem_filter.2 ⟨mem_univ _, h, rfl⟩) fun z hz ne => off z ne (mem_filter.1 hz).2.1 (mem_filter.1 hz).2.2
variable {p : Profile} {w : ℕ} [NeZero w]
/-- The frame whose bundles are named by a kind, a round and a number. -/
@[reducible] def repack (F : Frame p) (K : ∀ s, Packer (F.kind s) w) (n : ℕ) : Frame p :=
  { F with Bundle := Sort' × Fin n × Fin n, bundles := inferInstance, carrier := fun b => (K b.1).carrier }
variable {F : Frame p} {K : ∀ s, Packer (F.kind s) w} {n : ℕ} {C : Finset p.Party} {C' : Sets p.Party p.f}
  (e : ((repack F K n).setting C C').Line ↪ F.A × F.B) (o : (repack F K n).Order)
/-- The number of a place among those of its kind, round and slot. -/
def count : (repack F K n).Spot → ℕ := rank fun x => (x.sort, o.round x, o.slot x)
/-- The bundles of a request. -/
def bundles : Bundles (repack F K n) :=
  (fun x => if h : (o.program' (layout e o)).Checked x ∧ o.round x < n ∧ count o x / w < n then some (x.sort, ⟨_, h.2.1⟩, ⟨_, h.2.2⟩) else none,
    fun x b => if h : x.sort = b.1 then (h ▸ (K x.sort).pack (.ofNat w (count o x)) : (F.kind x.sort).Pack (K b.1).carrier) else default)
/-- The program with these bundles. -/
abbrev full := o.program' (packed e (bundles e o) o)
variable {e o}
theorem checked_iff (x) : (full e o).Checked x ↔ (o.program' (layout e o)).Checked x := by
  have : (full e o).role x = (o.program' (layout e o)).role x := by cases x <;> rfl
  simp only [Program.Checked, Program.Opens, this]
theorem round_checked {x} (h : (full e o).Checked x) : (full e o).round x = o.round x := by
  rcases h with ⟨S, φ, h⟩ | ⟨_, S, φ, h⟩ <;> simp only [Order.program'] at h ⊢ <;> rw [h]
theorem bundle_spec {x b} (h : (full e o).bundle x = some b) :
    (full e o).Checked x ∧ x.sort = b.1 ∧ o.round x = b.2.1 ∧ count o x / w = b.2.2 := by
  change dite _ _ _ = _ at h
  split_ifs at h with z
  cases h
  exact ⟨(checked_iff x).2 z.1, rfl, rfl, rfl⟩
theorem round_bundle {x b} (h : (full e o).bundle x = some b) : (full e o).round x = (full e o).when (.bundle b) := by
  have r {y} (hy : (full e o).bundle y = some b) := (round_checked (bundle_spec hy).1).trans (bundle_spec hy).2.2.1
  exact when_bundle _ h fun y hy => (r hy).trans (r h).symm
/-- With enough names, each kept or open place is packed. -/
theorem all_packed (ok : F.Ok) (many : Fintype.card F.Spot < n)
    (long : F.core.make.depth + F.core.carry.depth + F.nonce.gates.depth + F.kit.toss.depth + F.kit.add.depth + 3 < n)
    (soon : ∀ b, F.wait b ≤ 1) {x}
    (h : (full e o).Checked x) : ((full e o).bundle x).isSome := by
  have c : Nat.card (repack F K n).Spot = Nat.card F.Spot :=
    (Nat.card_congr (proxy_equiv% (repack F K n).Spot).symm).trans (Nat.card_congr (proxy_equiv% F.Spot))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at c
  have a : count o x / w < n := (Nat.div_le_self _ _).trans_lt (((rank_le _ x).trans c.le).trans_lt many)
  obtain ⟨⟨⟨l₁, l₂⟩, -⟩, ⟨l₃, -⟩, l₄, l₅, -⟩ := ok.circuits
  have s : o.sends ≤ 2 := Nat.succ_le_succ (soon _)
  have s' : o.ready ≤ F.core.make.depth + 2 := max_le (by split_ifs <;> simp) (by omega)
  have b : o.round x < n := by
    rcases x with _ | ⟨_, _, x⟩ | _ | _ | ⟨_, _, x⟩ | ⟨_, _, x⟩ | _ | _ | _ | _ | ⟨_, x⟩ | _ | _ | ⟨_, x⟩ | _ | _ <;> simp only [Order.round] <;>
      first | omega | (have := (l₁ x).2.1; omega) | (have := (l₂ x).2.1; omega) | (have := (l₃ x).2.1; omega) | (have := (l₄ x).2.1; omega)
            | (have := (l₅ x).2.1; omega)
  exact (congrArg Option.isSome (dif_pos ⟨(checked_iff x).1 h, b, a⟩)).trans rfl
/-- The values of packed places read back from the element of their slot. -/
theorem reads_back (reads : ∀ s, s ≠ .terms → s ≠ .residue → s ≠ .wide → s ≠ .low → s ≠ .high → (K s).Reads) :
    ∃ back : (x : (repack F K n).Spot) → (b : (repack F K n).Bundle) → (K b.1).carrier.T → (F.kind x.sort).V,
      ∀ x b, (full e o).bundle x = some b → ∀ τ : (repack F K n).Values,
        back x b ((full e o).joined b (fun y => (F.kind _).up (τ y)) ((full e o).maskSlot x)) = τ x := by
  refine ⟨fun x b y => if h : b.1 = x.sort then h ▸ (K b.1).back (.ofNat w (count o x)) y else 0, fun x ⟨s, r⟩ hx τ => ?_⟩
  obtain ⟨cx, rfl, rx, nx⟩ := bundle_spec hx
  have rd : (K x.sort).Reads := reads _ (fun z => by
    cases x <;> try cases z
    rcases cx with ⟨S, φ, h⟩ | ⟨_, S, φ, h⟩ <;> (change ite _ _ _ = _ at h; split_ifs at h)) (by cases x <;> nofun) (by cases x <;> nofun)
    (fun z => by cases x <;> try cases z
                 rcases cx with ⟨S, φ, h⟩ | ⟨_, S, φ, h⟩ <;> (change ite _ _ _ = _ at h; split_ifs at h <;> cases h))
    fun z => by cases x <;> try cases z
                rcases cx with ⟨S, φ, h⟩ | ⟨_, S, φ, h⟩ <;> (change ite _ _ _ = _ at h; split_ifs at h <;> cases h)
  have off (s s' : Sort') (h : s' = s) (rd : (K s).Reads) (c c' v) (ne : c ≠ c') :
      (K s).back c ((h ▸ (K s').pack c' : (F.kind s').Pack (K s).carrier).map ((F.kind s').up v)) = 0 := by subst h; exact (rd c c' v).trans (if_neg ne)
  refine (dif_pos rfl).trans ((joined_back (full e o) ((K x.sort).back (.ofNat w (count o x))) _ hx fun y ne hy sy => ?_).trans ?_)
  swap
  · exact (congrArg (fun a : (F.kind x.sort).Pack (K x.sort).carrier => (K x.sort).back _ (a.map _)) (dif_pos rfl)).trans ((rd _ _ _).trans (if_pos rfl))
  · obtain ⟨-, ky, ry, ny⟩ := bundle_spec hy
    refine (congrArg (fun a : (F.kind y.sort).Pack (K x.sort).carrier => (K x.sort).back _ (a.map _)) (dif_pos ky)).trans
      (off _ _ ky rd _ _ _ fun z => ne (rank_inj (fun x : (repack F K n).Spot => (x.sort, o.round x, o.slot x)) (Prod.ext ky (Prod.ext (ry.trans rx.symm) sy)) ?_))
    have m : count o x % w = count o y % w := congrArg Fin.val z
    change count o y = count o x
    rw [← Nat.div_add_mod (count o y) w, ← Nat.div_add_mod (count o x) w, ny, nx, m]

end MoulinCores.Run.Witness
