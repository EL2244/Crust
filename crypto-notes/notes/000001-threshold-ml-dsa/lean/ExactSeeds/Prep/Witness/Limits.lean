import ExactSeeds.Prep.Witness.Nine
import ExactSeeds.Prep.Proof.Top
/-! # Limits of the claims, and the test of addresses at work -/
noncomputable section
namespace ExactSeeds.Prep.Witness
open Classical Finset Function Batch Design
open Common hiding shown
open SeedEngine (Setting)
open SeedEngine.Witness (Digest)

/-- The design among nine holders with no line for nonces or digits. -/
@[reducible] def Key.dry (κ : Key) : Design 9 := Proof.Table.tabled { κ.bare with lines := fun _ => 0, digits := fun _ _ => 0 }
instance (κ : Key) : κ.dry.setting.Chosen := ⟨κ.plus⟩
/-- **The premises do not give output.** -/
theorem no_lines (κ : Key) : κ.dry.Ok ∧ ∀ (o : Opened) r P i, ¬ o.Gives κ.dry.batch 0 r P i := by
  have h := κ.design_ok
  have a := h.setting
  refine ⟨⟨⟨a.one, a.within, a.field, a.char, a.order, a.pointE, a.slotE, a.pointQ, a.slotQ, a.free, a.sizes⟩, h.rows, h.unit,
    h.most, h.cover, h.times, Proof.Table.tabled_computes _⟩, fun o r P i g => g.1.2.1 false 0 (κ.dry.lay P).pos ?_⟩
  unfold digitAt
  split_ifs <;> rfl
/-- **The adversary names the digest and the public values.** The first pass of a batch takes any digest that is not in use, and any
public values that name the parts of the draw. -/
theorem any_digest {G : Setting} [G.Chosen] {N : ℕ} (M : G.Program → G.Matching) (L : Reading G N) (B : Batch.Program N) (A : Mat)
    (ρ : Rule) (s : G.Func) (v) (i n rid r R h) (g : G.Dg) (shown : G.Replies) (y : G.Outs) (going : s.stand i n = .going rid r)
    (record : s.records rid = some R) (drawn : v rid = some (h, L.gives R.req.prog shown)) (live : ¬ R.spoiled)
    (first : R.first = none) (free : s.made g = none) :
    ∃ s', preparing M L B A ρ (.judge i n (some (g, shown, y))) (s, v) = pure ((), s', v) ∧
      ∃ out, s'.stand i n = .passed out ∧ out.digest = g ∧ out.shown = shown := by
  refine ⟨_, rfl, ?_⟩
  simp only [going, record, drawn, live, first, free, Option.elim, not_false_eq_true, true_and, if_true, Setting.put, update_self]
  exact ⟨_, rfl, rfl, rfl⟩
/-- **Short parts are 0 and keep their addresses.** The public values 0 name no kept part, and a kept part that is made and gives no
output still has outputs with an address and the value 0. -/
theorem short_parts {N : ℕ} (D : Design N) (π : D.Picker) : (∀ P i, ¬ π.reading.gives P 0 .kept i) ∧
    ∀ (y : D.Order) (w : Handed) gives (i : Fin D.n) (t : Fin 768), i < y.r.kept → ¬ gives .kept i →
      (∃ u, (program y).out .large (.part false i t) = some u ∧ u.tag = some (.part false i t)) ∧
      D.value (w.cut D.batch y.r gives) .large (.part false i t) = 0 := by
  refine ⟨fun P i => ?_, fun y w gives i t made h => ⟨⟨_, congrArg (Option.map _) (if_pos made), rfl⟩, ?_⟩⟩
  · simp only [Picker.reading]
    cases π.get P with
    | none => exact id
    | some y =>
      refine fun h => h.1.2.2 (by decide) 0 (by decide) ?_
      have top : (seen y 0).top = 0 := by
        funext l
        simp only [seen, Design.decode, Design.at']
        split_ifs
        · simp [pub, Design.bits, Lines.num]
        · rfl
      unfold lineAt
      split_ifs
      · simp [pick, top]
      · rfl
  · simp [Design.value, Handed.cut, h]

variable (κ : Key) (rid : Digest)
/-- The addresses of the outputs of the first order, under the name `rid` and each digest. -/
def Key.addresses : Digest → (s : Ring) → Out 4096 → Option κ.design.setting.Address := fun _ s o =>
  ((program (κ.order false rid)).out s o).bind fun u => u.tag.map fun a => ⟨rid, a, u.wire.slot, u.knows⟩
/-- **The test of addresses lets a made part pass and refuses the others.** Against the outputs of the first order, each holder takes
the second request, which carries kept part 1. No holder takes a request that carries a kept part from 2 on. -/
theorem addresses_tested (salt : Fin 9 → Digest) (g : Digest) (i : Fin 9) (t : κ.design.setting.Store) :
    (∃ z, κ.profile.parse (salt, some (rid, g)) = some z ∧ z.prog.reads .large (0, 0) ≠ none ∧
      z.Fits i (some (salt i)) () (κ.addresses rid) t) ∧
    ∀ (z : κ.design.setting.Request) c a j k, z.prog.reads .large c = some a → a.tag = .part false j k → 2 ≤ j.val →
      ∀ ν, ¬ z.Fits i ν () (κ.addresses rid) t := by
  have shape (s) (c : Fin 4096 × Fin 1280) (e : ((program (κ.order true rid)).reads s c).isSome) :
      s = .large ∧ ∃ t : Fin 1280, t.val < 768 ∧ c = (0, t) := by
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 e
    obtain ⟨⟨hs, one, new⟩, -⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨a, t⟩ := c
    obtain rfl : a = 0 := Fin.ext (Nat.lt_one_iff.1 one)
    exact ⟨hs, t, by_contra fun ht => new (if_neg ht), rfl⟩
  have source {t : Fin 1280} (ht : t.val < 768) : (((address (κ.order true rid) (0, t)).map (·.tag)).getD (.gate 0) : Out 4096) =
      .part false 1 ⟨t % 768, Nat.mod_lt _ (by decide)⟩ := by rw [κ.address_second rid ht]; rfl
  refine ⟨⟨_, rfl, ?_, mem_univ _, rfl, trivial, fun _ l => l.elim, ?_, ?_⟩, fun z c a j k reads tag far ν fits => ?_⟩
  · exact (κ.reads_second rid (t := 0) (by decide)).trans_ne nofun
  · intro s c a e
    obtain ⟨rfl, t, ht, rfl⟩ := shape s c (e ▸ rfl)
    obtain rfl := Option.some.inj ((κ.reads_second rid ht).symm.trans e)
    refine (congrArg (κ.addresses rid g .large) (source ht)).trans ?_
    refine (congrArg (Option.bind · _) (congrArg (Option.map _) (if_pos (by decide : 1 < 2)))).trans ?_
    exact congrArg (fun s => some (⟨rid, _, s, ∅⟩ : κ.design.setting.Address)) (Subsingleton.elim (α := Fin 1) _ _)
  · intro s c c' e e' same
    obtain ⟨rfl, t, ht, rfl⟩ := shape s c e
    obtain ⟨-, t', ht', rfl⟩ := shape _ c' e'
    have := congrArg Fin.val (Out.part.inj ((source ht).symm.trans ((congrArg Prod.snd same).trans (source ht')))).2.2
    exact congrArg (Prod.mk _) (Fin.ext (by dsimp only at this; omega))
  · have := Proof.carriedMade _ _ (κ.order false rid) z i ν () _ t .large c a fits reads fun o b e => by
      obtain ⟨u, hu, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨u, hu, ha⟩
    rw [tag] at this
    exact far.not_gt this
end ExactSeeds.Prep.Witness
