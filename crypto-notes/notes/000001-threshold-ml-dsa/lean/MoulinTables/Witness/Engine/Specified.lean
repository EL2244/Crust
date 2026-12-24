import MoulinTables.Statement.Engine.Specified
import MoulinTables.Witness.Engine.Opened
import MoulinTables.Witness.Engine.Smaller
import MoulinTables.Witness.Engine.Chained

/-! # The premises of the claims on the engine as specified are met, in three rounds -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Opened.Witness
open _root_.MoulinTables.Run.Frame
open MoulinCores (bits)
open MoulinTables.Witness (large rows_ok chains_met)

set_option exponentiation.threshold 300 in
/-- The pieces and masks under one seed take at most `2^32` bits. -/
theorem stream_bits {p : Profile} (F : Frame p) (n : p.N ≤ 25) (z : Sized F) (c : F.wide.drawn ≤ 55 ∧ F.narrow.drawn ≤ 63 ∧ F.kit.drawn ≤ 200)
    (r : Fintype.card F.Spot ≤ 34000000) : Bits (F.Sources × F.Values) (2 ^ 32) := by
  have i : Fintype.card F.Index ≤ 128 := (Fintype.card_fin _).trans_le z.most.le
  have j : Fintype.card p.Party ≤ 25 := (Fintype.card_fin _).trans_le n
  have fin {k m : ℕ} (h : k ≤ m) : Fintype.card (Fin k) ≤ m := (Fintype.card_fin _).trans_le h
  have ring (k : Fin 22) : Bits (ZMod (2 ^ (k.val + 1))) 22 := .zmod _ (Nat.pow_le_pow_right two_pos k.2)
  have bit : Bits (ZMod 2) 1 := .zmod _ le_rfl
  have K : Bits F.R.K 256 := .of_card z.fields.1.le
  have L : Bits F.R.L 294 := .of_card (z.fields.2.2.1.trans_le (by norm_num))
  have P : Bits Fp 49 := .zmod _ (by norm_num)
  have Q : Bits Fq 23 := .zmod _ (by norm_num [Common.q])
  have roots : Fintype.card F.Root ≤ 34000000 := (Fintype.card_le_of_injective Spot.square fun _ _ e => by cases e; rfl).trans r
  have part : Fintype.card (Part p) ≤ 77 := by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
  have a := (Bits.pi (fun r : F.Root => ring r.size) roots).prod <|
    (Bits.pi (fun _ => Bits.pi (fun _ : Fin (5 * 256) => Bits.pi (fun _ => bit) (fin c.1)) (fin le_rfl)) i).prod <|
    (Bits.pi (fun _ => Bits.pi (fun _ : Fin (6 * 256) => Bits.pi (fun _ => bit) (fin c.2.1)) (fin le_rfl)) i).prod <|
    (Bits.pi (fun _ => Bits.pi (fun _ => bit) (fin c.2.2)) i).prod <| (Bits.pi (fun _ => Bits.pi (fun _ : Fin 256 => ring 16) (fin le_rfl)) i).prod <|
    (Bits.pi (fun _ => Bits.pi (fun _ : Fin (5 * 256) => Q) (fin le_rfl)) i).prod <| (Bits.pi (fun _ => P) i).prod <| (Bits.pi (fun _ => P) i).prod <|
    (Bits.pi (fun _ => Bits.pi (fun _ => Bits.pi (fun _ : Bool => K) Fintype.card_bool.le) j) i).prod <|
    (Bits.pi (fun _ => Bits.pi (fun _ => Bits.pi (fun _ : Bool => L) Fintype.card_bool.le) j) i).prod (Bits.pi (fun _ => Bits.pi (fun _ => K) part) i)
  have s : Bits F.Sources _ := .of_inj (fun s : F.Sources => (s.root, s.wide, s.narrow, s.coin, s.r, s.μ, s.mask, s.round, s.seed, s.guard, s.toss)) (by
    rintro ⟨_, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e; rfl) a
  have one (x : F.Spot) : Bits (F.kind x.sort).V 22 := by
    have b : Bits (ZMod 2) 22 := bit.mono (by norm_num)
    cases x
    exacts [ring _, b, b, b, b, b, ring 16, ring 21]
  have v : Bits F.Values _ := Bits.pi one r
  exact (s.prod v).mono (by norm_num)

/-- What is shown of a deployment: it is in bounds and reads each reply that was written, and under each pair of sets it has a build on a KEM and one on a dealer, with the
pages, keys and fresh bytes of the specification, with values and streams within `2^-300` and at most `4 n` pages under a label. The number `n` is a cap and fixes no length. -/
def Built {p : Profile} {F : Frame p} (D : F.Deployment) (n : ℕ) : Prop := D.Ok (2 ^ 256) (bits 256) ∧ ∀ C C', C ⊆ C'.1 → let X := D.rules C C'
  Joined X (2 ^ 256) (bits 256) ∧ (∃ write : _ → F.Str, ∀ P r m, (∀ b, m (.coin b) = 0) → X.read P r (write m) = some m) ∧
  ∀ kem, ∃ V : Build (F.setting C C'), onKem V.O = kem ∧ AsSpecified V ∧ V.Ok X.profile ⟨2 ^ 256, 0, 1, 4, 1 / 2 ^ 300, 1 / 2 ^ 300⟩ (4 * n)
theorem built {p : Profile} {F : Frame p} {n : ℕ} (hn : 2 ^ 17 ≤ n) (join : (reach 1 n).Pages Page ≃ F.Tail) (N : p.f + 2 ≤ p.N ∧ p.N ≤ 25) (z : Sized F)
    (c : F.wide.drawn ≤ 55 ∧ F.narrow.drawn ≤ 63 ∧ F.kit.drawn ≤ 200) (r : Fintype.card F.Spot ≤ 34000000) (top : F.top ≤ 13) (slots : Fintype.card F.R.Slot ≤ 9)
    (A : Fintype.card F.A ≤ 5900) (B : Fintype.card F.B ≤ 5900) (ring : ∀ c, Bits (F.check c).Λ 5632) (family : ∀ B ∈ F.family, 2 ≤ #B)
    {plan : F.Order → F.Plan} (ok : ∀ read, Deployment.Ok ⟨plan, read⟩ (2 ^ 256) (bits 256)) :
    ∃ D : F.Deployment, Built D n ∧ (∀ o, (D.plan o).bundle = (plan o).bundle) ∧ ∃ φ, D.plan = fun o => { plan o with coins := φ } := by
  have coins : Bits F.Coins _ := Bits.pi (fun c => ((Bits.pi (fun _ : F.A => ring c) A).prod (Bits.pi (fun _ : F.B => ring c) B)).prod (ring c)) (k := 3) (by simp)
  obtain ⟨φ, short, few, fair, same⟩ := paged_reader F.Coins F.Tail join coins (by omega)
  obtain ⟨read, rd⟩ := deployed_reads F z.strings.some
  have h := ok read
  have ok : Deployment.Ok (F := F) ⟨fun o => { plan o with coins := fun _ => φ }, read⟩ (2 ^ 256) (bits 256) :=
    ⟨h.profile, h.rings, h.frame, h.one, fun o f => let q := h.plans o f; ⟨q.panels, q.rows, q.blocks, q.folds, q.groups, q.bundles, fun _ => fair, q.sizes⟩, h.fields⟩
  refine ⟨_, ⟨ok, fun C C' h => ⟨(deploys _ _ _ _ _ ok).1 C C' h, rd _ C C', fun kem => ?_⟩⟩, fun _ => rfl, _, rfl⟩
  have one : Subsingleton (F.setting C C').Expansion := ⟨fun _ _ => Prod.ext (funext fun t => t.1.elim) (funext fun t => t.1.elim)⟩
  have : IsEmpty (F.setting C C').Mod := inferInstanceAs (IsEmpty Empty)
  obtain ⟨V, a, b, c⟩ := exists_build (F.setting C C') n _ join (N.1.trans_eq (Fintype.card_fin _).symm) family
    (seeded_bits _ (stream_bits F N.2 z c r) rfl top
      (Fintype.card_le_of_surjective (ringAt C C') (by rintro (_ | m | b); exacts [⟨none, rfl⟩, m.elim, ⟨some b, rfl⟩]) |>.trans (by simp))
      slots ((Fintype.card_fin _).trans_le N.2) (by rintro (_ | m | b); exacts [ring none, m.elim, ring (some b)])) (by omega) kem
  refine ⟨V, a, b, c _ _ _ _ ⟨short, few, fun x y hy t ht => ?_⟩⟩
  rcases x with o | x
  · simp only [Rules.profile] at hy
    split_ifs at hy; cases hy
    exact ⟨fun r u => congrArg (Coins.at C C') (same t ht _ _), fun _ _ => Subsingleton.elim ..⟩
  · cases hy

/-- The frame with 13 levels, 5,900 weights a side and `n` pages in an answer of the hash. -/
@[reducible] def paged (κ : ℕ) [Fact (κ ≤ 8)] (σ : ℝ × ℝ) (n : ℕ) : Frame { large with dev := σ } :=
  { resize (frameAt (frame κ counted) σ) 13 5900 with Tail := (reach 1 n).Pages Page, tail := inferInstance, tail' := inferInstance }
/-- The ways into bundles on nine slots. -/
def packing (σ : ℝ × ℝ) (n : ℕ) : ∀ s, MoulinCores.Run.Witness.Packer ((paged 8 σ n).kind s) 8 := let K := packer counted 13 5900
  fun | .bit => K .bit | .ring m => K (.ring m) | .zero => K .zero | .lane s => K (.lane s) | .wide => K .wide | .key => K .key | .toss => K .toss | .guard => K .guard
theorem high_bits : Bits tower.high.R 5632 := by
  have ι : Fintype.card tower.high.ι = 256 := Nat.pow_right_injective le_rfl ((card_basis tower.high).trans MoulinCores.Run.Witness.Nine.card_big)
  exact ⟨inferInstance, (card_ring tower.high).trans_le (by rw [ι, ← pow_mul])⟩

/-- **The premises and the sizes hold together.** On the row 17 of 25 beside 8, at the widths of chains that fit, such a deployment exists with counted circuits on one slot with no
bundle, and on nine slots with each place in use packed, for each number of pages from `2^17` on. -/
theorem row_as_specified (n : ℕ) (hn : 2 ^ 17 ≤ n) : ∃ d : Chains, ChainsFit d ∧ let p : Profile := { large with dev := devs 17 d }
    p.dev = devs 17 d ∧ p.N = 25 ∧ ∀ κ ∈ [1, 9], ∃ F : Frame p, (F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) ∧ Sized F ∧
      Fintype.card F.R.Slot = κ ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Built D n ∧ ∀ o x, o.Has x.item → (((D.plan o).bundle x).isSome ↔ κ = 9) := by
  obtain ⟨d, fit, pok⟩ := chains_met large (by simp)
  let g := counted
  have cnt : g.wide.Counted 55 70 60 ∧ g.narrow.Counted 63 95 70 ∧ g.kit.Counted :=
    ⟨circuitsCounted.1.choose_spec.2, circuitsCounted.2.1.choose_spec.2, circuitsCounted.2.2.choose_spec.2⟩
  have base (κ : ℕ) [Fact (κ ≤ 8)] : let F := paged κ (devs 17 d) n
      Roomy F ∧ Sized F ∧ F.Ok ∧ F.R.Ok (bits 256) ∧ Fintype.card F.Spot ≤ 34000000 ∧ ∀ c, Bits (F.check c).Λ 5632 := by
    have s := Sizes.sizes (resize (frame κ g) 13 5900) rfl cnt
    have z := sized κ g 13 5900
    have f := frame_ok κ g 13 5900
    have r := rings_ok κ
    refine ⟨⟨s.1.trans (by simp), (Nat.mul_le_mul s.1 s.2.1).trans_lt (by norm_num : 34000000 * 3456 < 8 ^ 13)⟩, ⟨z.most, z.hash, z.fields, z.strings⟩,
      ⟨f.1, f.2, f.3, f.4, f.5, f.6, f.7⟩, ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8⟩, (card_spots _).trans ((Nat.le_add_right ..).trans s.1), ?_⟩
    rintro (_ | _ | _)
    exacts [(Bits.of_card cardK.le).mono (by norm_num), high_bits, high_bits]
  refine ⟨d, fit, rfl, rfl, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_⟩
  · obtain ⟨room, z, fo, r, s, ring⟩ := base 0
    obtain ⟨e⟩ := Plain.exists_pairs room
    obtain ⟨D, a, b, -⟩ := built hn (.refl _) ⟨(by decide : 8 + 2 ≤ 25), le_rfl⟩ z ⟨cnt.1.1, cnt.2.1.1, cnt.2.2.1⟩ s le_rfl ((Fintype.card_fin 1).trans_le (by norm_num))
      (Fintype.card_fin _).le (Fintype.card_fin _).le ring covers_few.2 (plan := fun _ => Plain.plan e (bare _)) fun read =>
      ⟨pok, r, fo, (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok fo.preparers room e _ o nofun, Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩
    exact ⟨_, cnt, z, Fintype.card_fin 1, covers_few.1, D, a, fun o x _ => by rw [b]; exact iff_of_false nofun (by norm_num)⟩
  · obtain ⟨room, z, fo, r, s, ring⟩ := base 8
    let F := paged 8 (devs 17 d) n
    let m := Fintype.card (Tag F) + F.depth + 1
    let G := repack F (packing _ n) m
    have room' : Roomy G := ⟨room.pairs, room.levels⟩
    obtain ⟨e⟩ := Plain.exists_pairs room'
    obtain ⟨u, -, hu⟩ := exists_subset_card_eq (s := (univ : Finset large.Party)) (n := large.f) (by decide)
    obtain ⟨e'⟩ := exists_pairs room' ∅ ⟨u, hu⟩
    obtain ⟨e₀⟩ := exists_pairs (F := nine g 13 5900 m) ⟨room.pairs, room.levels⟩ ∅ ⟨u, hu⟩
    have sp : G.Spare := spare g 13 5900 m (full e₀ ⟨0, 0, 0, 0⟩) rfl
    have z' : Sized G := ⟨z.most, z.hash, z.fields, z.strings⟩
    obtain ⟨D, a, b, -⟩ := built (F := G) hn (.refl _) ⟨(by decide : 8 + 2 ≤ 25), le_rfl⟩ z' ⟨cnt.1.1, cnt.2.1.1, cnt.2.2.1⟩ ((card_spots G).trans ((Nat.le_add_right ..).trans
      (Sizes.sizes (resize (frame 8 g) 13 5900) rfl cnt).1)) le_rfl (Fintype.card_fin 9).le (Fintype.card_fin _).le (Fintype.card_fin _).le
      (by rintro (_ | _ | _); exacts [ring none, ring (some false), ring (some true)]) covers_few.2 (plan := fun o => Plain.plan e (bundles o)) fun read =>
      ⟨pok, r, ⟨fo.1, fo.2, fo.3, fo.4, fo.5, fo.6, fo.7⟩, (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok fo.preparers room' e _ o fun x b h =>
        ⟨sp, (bundle_spec (e := e') h).1, fun y hy => (bundle_spec (e := e') hy).2.2.1.trans (bundle_spec (e := e') h).2.2.1.symm⟩,
        Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩
    exact ⟨G, cnt, z', Fintype.card_fin 9, covers_few.1, D, a, fun o x h => by
      rw [b]
      exact iff_of_true (all_packed (F := F) (e := e') g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega) ((checked_iff x).2 h)) trivial⟩

end MoulinTables.Run.Witness
