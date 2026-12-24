import MoulinTables.Witness.Engine.Top.Plan
import MoulinTables.Witness.Engine.Top.Onto
import MoulinTables.Witness.Engine.Digested
import MoulinTables.Witness.Engine.Passes

/-! # The premises of a signing run in the topmost game are met, in three rounds -/
noncomputable section
namespace MoulinTables.Run.Top
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Opened.Witness Layer.Witness
open _root_.MoulinTables.Run.Frame MoulinTables.Top Run.Witness
open MoulinCores (bits)
open MoulinTables.Witness (large rows_ok chains_met)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f}

theorem layers_read (V : Build (F.setting ∅ C')) (h : AsSpecified V) (N : p.N ≤ 25) {d : Chains} (fit : ChainsFit d) : ∃ L : Layers V, Nonempty (Digests L) ∧
    (Nat.card L.Secret = 2 ^ 256 ∧ Nat.card L.Fresh = 2 ^ 384 ∧ Nat.card L.Seed = 2 ^ 512) ∧ L.Near (drawn 17 d) (1 / 2 ^ 300) ∧ Reads L (drawn 17 d) := by
  obtain ⟨x, hx⟩ := h.layer
  obtain ⟨f, e⟩ := drawn_bytes 17 fit
  let n := Fintype.card (Vec 5 Fq × Vec 6 Fq) + Fintype.card (F.R.K × F.R.K) + Fintype.card (Wire.Terms F.R)
  refine ⟨{
    label := x, Raw := fun _ => Fin (2 ^ (Nat.clog 2 n + 300)), pad := fun l => modulo (l.Msg F.R) _
    Fresh := Fin 48 → Fin 256, Seed := Fin 64 → Fin 256, Streams := Fin 516096 → Fin 256, noise := f },
    ⟨⟨Fin (2 ^ (Nat.clog 2 n + 300)), fun _ => .refl _⟩⟩, ⟨hx, card_bytes 48, card_bytes 64⟩, ⟨fun l => ?_, fun a => ?_⟩, drawn_from e,
    N.trans (le_of_le_of_eq ((by norm_num : 25 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right two_pos (by norm_num))) (card_bytes 64).symm)⟩
  · cases l
    exacts [longer_near (Vec 5 Fq × Vec 6 Fq) (by omega), longer_near (F.R.K × F.R.K) (by omega), longer_near (Wire.Terms F.R) (by omega)]
  · exact (statDist_eq_zero.2 (e a)).trans_le (by positivity)

/-- The deployment is in bounds. Under each set `C⁺`, on a dealer and on the toy KEM, some build, layers and digests at the sizes of the specification meet the premises of
`JoinedOnDigests` at `2^-300`, and with no corrupt party the written run signs with positive chance, for each set of `T` signers, each message and all terms. -/
def Plays (D : F.Deployment) (n : ℕ) (c : Chains) : Prop := D.Ok (2 ^ 256) (bits 256) ∧ ∀ C' kem, let X := D.rules ∅ C'
  Joined X (2 ^ 256) (bits 256) ∧ ∃ V : Build (F.setting ∅ C'), onKem V.O = kem ∧ AsSpecified V ∧
    V.Ok X.profile ⟨2 ^ 256, 0, 1, 4, 1 / 2 ^ 300, 1 / 2 ^ 300⟩ (4 * n) ∧ ∃ (L : Layers V) (G : Digests L),
      (Nat.card L.Secret = 2 ^ 256 ∧ Nat.card L.Fresh = 2 ^ 384 ∧ Nat.card L.Seed = 2 ^ 512) ∧ L.Near (drawn 17 c) (1 / 2 ^ 300) ∧
      ∃ write τ run, ∀ d, ∃ back, ∀ S : Finset p.Party, #S = p.T → ∀ lead msg (terms : List (Vec 6 Fq)), terms.length + 1 = p.T₂ →
        0 < V.chance X.profile (signing G 1 (coordinator G X write lead back τ run terms 1 12 S d msg) msg)
theorem plays (w : Signs) {n : ℕ} (hn : 2 ^ 17 ≤ n) (join : (reach 1 n).Pages Page ≃ F.Tail) (N : p.f + 2 ≤ p.N ∧ p.N ≤ 25) (z : Sized F)
    (c : F.wide.drawn ≤ 55 ∧ F.narrow.drawn ≤ 63 ∧ F.kit.drawn ≤ 200) (r : Fintype.card F.Spot ≤ 34000000) (top : F.top = 13) (slots : Fintype.card F.R.Slot ≤ 9)
    (A : Fintype.card F.A ≤ 5900) (B : Fintype.card F.B ≤ 5900) (ring : ∀ c, Bits (F.check c).Λ 5632) (family : ∀ B ∈ F.family, 2 ≤ #B)
    {plan : F.Order → F.Plan} (ok : ∀ read, Deployment.Ok ⟨plan, read⟩ (2 ^ 256) (bits 256)) (salts : ∀ (o : F.Order) ν, plan { o with salt := ν } = plan o)
    (bk : ∀ C' (o : F.Order) φ, let P := o.program (Plan.at ∅ C' { plan o with coins := φ }); ∃ back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V,
      ∀ x b, P.bundle x = some b → ∀ τ : F.Values, back x b (P.joined b (fun y => (F.kind _).up (τ y)) (P.maskSlot x)) = τ x)
    (sl : F.nonceSlot 0 = default ∧ F.kitSlot 0 = default) (all : p.preparers = univ) (rk : p.rank = Moulin.ranked) (hT : p.T₂ ≤ 25)
    {d : Chains} (fit : ChainsFit d) (dev : p.dev = devs 17 d) : ∃ D : F.Deployment, Plays D n d ∧ ∀ o, (D.plan o).bundle = (plan o).bundle := by
  have coins : Bits F.Coins _ := Bits.pi (fun c => ((Bits.pi (fun _ : F.A => ring c) A).prod (Bits.pi (fun _ : F.B => ring c) B)).prod (ring c)) (k := 3) (by simp)
  obtain ⟨φ, short, few, fair, same⟩ := paged_reader F.Coins F.Tail join coins (by omega)
  obtain ⟨read, rd⟩ := deployed_reads F z.strings.some
  have h := ok read
  have ok : Deployment.Ok (F := F) ⟨fun o => { plan o with coins := fun _ => φ }, read⟩ (2 ^ 256) (bits 256) :=
    ⟨h.profile, h.rings, h.frame, h.one, fun o f => let q := h.plans o f; ⟨q.panels, q.rows, q.blocks, q.folds, q.groups, q.bundles, fun _ => fair, q.sizes⟩, h.fields⟩
  refine ⟨_, ⟨ok, fun C' kem => ?_⟩, fun _ => rfl⟩
  have J := (deploys _ _ _ _ _ ok).1 ∅ C' (empty_subset _)
  have one : Subsingleton (F.setting ∅ C').Expansion := ⟨fun _ _ => Prod.ext (funext fun t => t.1.elim) (funext fun t => t.1.elim)⟩
  have : IsEmpty (F.setting ∅ C').Mod := inferInstanceAs (IsEmpty Empty)
  obtain ⟨V, a, onto, b, c⟩ := exists_onto (F.setting ∅ C') n _ join (N.1.trans_eq (Fintype.card_fin _).symm) family
    (seeded_bits _ (stream_bits F N.2 z c r) rfl top.le
      (Fintype.card_le_of_surjective (ringAt ∅ C') (by rintro (_ | m | b); exacts [⟨none, rfl⟩, m.elim, ⟨some b, rfl⟩]) |>.trans (by simp))
      slots ((Fintype.card_fin _).trans_le N.2) (by rintro (_ | m | b); exacts [ring none, m.elim, ring (some b)])) (by omega) kem
  have vo := c (Deployment.rules (F := F) ∅ C' ⟨fun o => { plan o with coins := fun _ => φ }, read⟩).profile (2 ^ 256) 0 (1 / 2 ^ 300) ⟨short, few, fun x y hy t ht => by
    rcases x with o | x
    · simp only [Rules.profile] at hy
      split_ifs at hy; cases hy
      exact ⟨fun r u => congrArg (Coins.at ∅ C') (same t ht _ _), fun _ _ => Subsingleton.elim ..⟩
    · cases hy⟩
  obtain ⟨L, ⟨G⟩, cards, near, reads⟩ := layers_read V b N.2 fit
  obtain ⟨write, hw⟩ := rd (fun o => { plan o with coins := fun _ => φ }) ∅ C'
  obtain ⟨τ, ft⟩ := b.runs.terms
  obtain ⟨run, inj⟩ := b.runs.ids
  refine ⟨J, V, a, b, vo, L, G, cards, near, fun _ => write, τ, run, fun g => ?_⟩
  obtain ⟨back, hb⟩ := bk C' (Honest.order fun _ => g) fun _ => φ
  have most : 0 < F.most := z.most ▸ by norm_num
  exact ⟨back, fun S hS lead msg terms len => w p F C' _ V L G _ _ 1 12 _ S g msg terms _ lead back τ run d J vo most sl.1 sl.2 (all ▸ subset_univ _) hS le_rfl rk
    (by norm_num) hT len (fun ν => congrArg (fun u : F.Plan => Plan.at ∅ C' { u with coins := fun _ => φ }) (salts (Honest.order fun _ => g) ν)) (fun P r m hm => hw P r m hm) hb
    (chance_small (Passes.node_small z top _ ok _ ⟨most, most, most⟩)) b.runs.plain ft inj (loss_small b.runs ((Fintype.card_fin _).trans_le N.2)) onto
    ((sets_few N.2).trans_eq z.hash.1.symm) fit dev reads⟩

/-- **A run signs in the topmost game** on the row 17 of 25 beside 8, at the widths of chains that fit, with counted circuits, on one slot with no bundle and on nine slots with each place
in use packed, for each number of pages from `2^17` on. One point shows the signing, and luck would meet it too. Streams are read as numbers modulo the number of values, which is not
the sampler of the specification, the KEM is a toy, strings are numbered by choice, and on slots the frame names very many bundles. -/
theorem row_signs_of (w : Signs) (n : ℕ) (hn : 2 ^ 17 ≤ n) : ∃ d : Chains, ChainsFit d ∧ let p : Profile := { large with dev := devs 17 d }
    p.dev = devs 17 d ∧ ∀ κ ∈ [1, 9], ∃ F : Frame p, (F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted) ∧ Sized F ∧
      Fintype.card F.R.Slot = κ ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Plays D n d ∧ ∀ o x, o.Has x.item → (((D.plan o).bundle x).isSome ↔ κ = 9) := by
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
  have rk : large.rank = Moulin.ranked := by rw [large, MoulinTables.Witness.row]
  refine ⟨d, fit, rfl, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_⟩
  · obtain ⟨room, z, fo, r, s, ring⟩ := base 0
    obtain ⟨e⟩ := Plain.exists_pairs room
    have one : Subsingleton (paged 0 (devs 17 d) n).R.Slot := Fintype.card_le_one_iff_subsingleton.1 (Fintype.card_fin 1).le
    obtain ⟨D, a, b⟩ := plays w hn (.refl _) ⟨(by decide : 8 + 2 ≤ 25), le_rfl⟩ z ⟨cnt.1.1, cnt.2.1.1, cnt.2.2.1⟩ s rfl ((Fintype.card_fin 1).trans_le (by norm_num))
      (Fintype.card_fin _).le (Fintype.card_fin _).le ring covers_few.2 (plan := fun _ => Plain.plan e (Witness.bare _)) (fun read =>
      ⟨pok, r, fo, (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok fo.preparers room e _ o nofun, Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩)
      (fun _ _ => rfl) (fun _ _ _ => ⟨fun _ b => Empty.elim b, fun _ b => Empty.elim b⟩) ⟨Subsingleton.elim .., Subsingleton.elim ..⟩ rfl rk (show 17 ≤ 25 by decide) fit rfl
    exact ⟨_, cnt, z, Fintype.card_fin 1, covers_few.1, D, a, fun o x _ => by rw [b]; exact iff_of_false nofun (by norm_num)⟩
  · obtain ⟨room, z, fo, r, s, ring⟩ := base 8
    let F := paged 8 (devs 17 d) n
    let m := Fintype.card (Witness.Tag F) + F.depth + 1
    let G := repack F (packing _ n) m
    have room' : Roomy G := ⟨room.pairs, room.levels⟩
    obtain ⟨e⟩ := Plain.exists_pairs room'
    obtain ⟨u, -, hu⟩ := exists_subset_card_eq (s := (univ : Finset large.Party)) (n := large.f) (by decide)
    obtain ⟨e'⟩ := exists_pairs room' ∅ ⟨u, hu⟩
    obtain ⟨e₀⟩ := exists_pairs (F := nine g 13 5900 m) ⟨room.pairs, room.levels⟩ ∅ ⟨u, hu⟩
    have sp : G.Spare := spare g 13 5900 m (full e₀ ⟨0, 0, 0, 0⟩) rfl
    have z' : Sized G := ⟨z.most, z.hash, z.fields, z.strings⟩
    obtain ⟨D, a, b⟩ := plays (F := G) w hn (.refl _) ⟨(by decide : 8 + 2 ≤ 25), le_rfl⟩ z' ⟨cnt.1.1, cnt.2.1.1, cnt.2.2.1⟩ ((card_spots G).trans ((Nat.le_add_right ..).trans
      (Sizes.sizes (resize (frame 8 g) 13 5900) rfl cnt).1)) rfl (Fintype.card_fin 9).le (Fintype.card_fin _).le (Fintype.card_fin _).le
      (by rintro (_ | _ | _); exacts [ring none, ring (some false), ring (some true)]) covers_few.2 (plan := fun o => Plain.plan e (bundles o)) (fun read =>
      ⟨pok, r, ⟨fo.1, fo.2, fo.3, fo.4, fo.5, fo.6, fo.7⟩, (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok fo.preparers room' e _ o fun x b h =>
        ⟨sp, (bundle_spec (e := e') h).1, fun y hy => (bundle_spec (e := e') hy).2.2.1.trans (bundle_spec (e := e') h).2.2.1.symm⟩,
        Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩) (fun _ _ => rfl) (fun C' o _ => by
          obtain ⟨e''⟩ := exists_pairs room' ∅ C'
          exact reads_back (F := F) (K := packing _ n) (e := e'') (o := o) (bits_packs g 13 5900).choose_spec
            fun m => (tower.packs (small 8) MoulinCores.Run.Witness.Nine.fifteen MoulinCores.Run.Witness.Nine.card_small m).choose_spec)
      ⟨rfl, rfl⟩ rfl rk (show 17 ≤ 25 by decide) fit rfl
    exact ⟨G, cnt, z', Fintype.card_fin 9, covers_few.1, D, a, fun o x h => by
      rw [b]
      exact iff_of_true (all_packed (F := F) (e := e') g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega) ((checked_iff x).2 h)) trivial⟩

end MoulinTables.Run.Top
