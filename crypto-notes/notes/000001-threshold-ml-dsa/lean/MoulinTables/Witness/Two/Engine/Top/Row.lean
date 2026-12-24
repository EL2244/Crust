import MoulinTables.Witness.Two.Engine.Top.Plan
import MoulinTables.Witness.Engine.Top.Onto
import MoulinTables.Witness.Two.Engine.Digested
import MoulinTables.Witness.Two.Engine.Specified
import MoulinTables.Witness.Two.Engine.Passes

/-! # The premises of a signing run in the topmost game are met, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Top
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Opened.Witness Layer.Witness
open _root_.MoulinTables.Two.Run.Frame MoulinTables.Top _root_.MoulinTables.Two.Run.Witness
open MoulinCores (bits)
open MoulinTables.Witness (chains_serve)
open MoulinTables.Two.Witness (large middle rows_ok)
open MoulinTables.Run.Witness (card_bytes long_near longer_near)
open MoulinCores.Run.Witness.Nine (card_small fifteen)
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f}

theorem layers_read (V : Build (F.setting ∅ C')) (h : AsSpecified V) (N : p.N ≤ 25) {d : Chains} (fit : ChainsFit d) : ∃ L : Layers V, Nonempty (Digests L) ∧
    (Nat.card L.Secret = 2 ^ 256 ∧ Nat.card L.Fresh = 2 ^ 384 ∧ Nat.card L.Seed = 2 ^ 512) ∧ L.Near (drawn p.row.n d) (1 / 2 ^ 300) ∧ Reads L (drawn p.row.n d) := by
  obtain ⟨x, hx⟩ := h.layer
  obtain ⟨f, e⟩ := drawn_bytes p.row.n fit
  let T₁ := Vec 5 Fq × Vec 6 Fq × Two.Wire.Rows F.R; let T₂ := F.R.K × F.R.K; let T₃ := (p.Party → F.R.K) × (Fin 16 → Two.Wire.Body F.R)
  let n := Fintype.card T₁ + Fintype.card T₂ + Fintype.card T₃
  let T := (Fin 64 → Fin 256) × Two.Wire.Own F.R
  refine ⟨{
    label := x, Raw := fun _ => Fin (2 ^ (Nat.clog 2 n + 300)), pad := fun l => modulo (l.Msg F.R) _
    Fresh := Fin 48 → Fin 256, First := Fin (2 ^ (Nat.clog 2 (Fintype.card T) + 300)), Seed := Fin 64 → Fin 256, Streams := Fin 516096 → Fin 256
    short := fun v => (modulo T _ v).1, draws := fun v => (modulo T _ v).2, noise := f },
    ⟨⟨Fin (2 ^ (Nat.clog 2 n + 300)), fun _ => .refl _⟩⟩, ⟨hx, card_bytes 48, card_bytes 64⟩, ⟨fun l => ?_, long_near T, fun a => ?_⟩, drawn_from e,
    modulo_onto (V := T) ?_, N.trans (le_of_le_of_eq ((by norm_num : 25 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right two_pos (by norm_num))) (card_bytes 64).symm)⟩
  · cases l
    exacts [longer_near T₁ (by omega), longer_near T₂ (by omega), longer_near T₃ (by omega)]
  · exact (statDist_eq_zero.2 (e a)).trans_le (by positivity)
  · rw [Fintype.card_fin]
    exact (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..))

/-- The deployment is in bounds. Under each set `C⁺`, on a dealer and on the toy KEM, some build, layers and digests at the sizes of the specification meet the premises of
`JoinedOnDigests` at `2^-300`, and with no corrupt party the written run signs with positive chance, for each set of `T` signers, each message and all terms. -/
def Plays (D : F.Deployment) (n : ℕ) (c : Chains) : Prop := D.Ok (2 ^ 256) (bits 256) ∧ ∀ C' kem, let X := D.rules ∅ C'
  Joined X (2 ^ 256) (bits 256) ∧ ∃ V : Build (F.setting ∅ C'), onKem V.O = kem ∧ AsSpecified V ∧
    V.Ok X.profile ⟨2 ^ 256, 0, 1, 4, 1 / 2 ^ 300, 1 / 2 ^ 300⟩ (4 * n) ∧ ∃ (L : Layers V) (G : Digests L),
      (Nat.card L.Secret = 2 ^ 256 ∧ Nat.card L.Fresh = 2 ^ 384 ∧ Nat.card L.Seed = 2 ^ 512) ∧ L.Near (drawn p.row.n c) (1 / 2 ^ 300) ∧
      ∃ write τ run, ∀ d, ∃ back, ∀ S : Finset p.Party, #S = p.T → ∀ lead msg (terms : List (Vec 6 Fq)), terms.length + 1 = p.T₂ →
        0 < V.chance X.profile (signing G 1 (coordinator G X write lead back τ run terms 1 12 S d msg) msg)
theorem plays (w : Signs) {n : ℕ} (hn : 2 ^ 17 ≤ n) (join : (reach 1 n).Pages Page ≃ F.Tail) (N : p.f + 2 ≤ p.N ∧ p.N ≤ 25) {κ} (z : Sized F κ)
    (c : F.wide.drawn ≤ 55 ∧ F.narrow.drawn ≤ 63 ∧ F.kit.drawn ≤ 200) (r : Fintype.card F.Spot ≤ 34000000) (top : F.top = 13) (slots : κ ≤ 9)
    (A : Fintype.card F.A ≤ 5900) (B : Fintype.card F.B ≤ 5900) (ring : ∀ c, Bits (F.check c).Λ 5632) (family : ∀ B ∈ F.family, 2 ≤ #B)
    {plan : F.Order → F.Plan} (ok : ∀ read, Deployment.Ok ⟨plan, read⟩ (2 ^ 256) (bits 256)) (salts : ∀ (o : F.Order) ν, plan { o with salt := ν } = plan o)
    (bk : ∀ C' (o : F.Order) φ, let P := o.program (Plan.at ∅ C' { plan o with coins := φ }); ∃ back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V,
      ∀ x b, P.bundle x = some b → ∀ τ : F.Values, back x b (P.joined b (fun y => (F.kind _).up (τ y)) (P.maskSlot x)) = τ x)
    (fold : ∀ o, (plan o).blocks (some true) = []) (sl : F.slot 0 = default) (all : p.preparers = univ) (rk : p.rank = Moulin.ranked) (hT : p.T₂ ≤ 25)
    {d : Chains} (fit : ChainsFit d) (dev : p.dev = devs p.row.n d) : ∃ D : F.Deployment, Plays D n d ∧ ∀ o, (D.plan o).bundle = (plan o).bundle := by
  have coins : Bits F.Coins _ := Bits.pi (fun c => ((Bits.pi (fun _ : F.A => ring c) A).prod (Bits.pi (fun _ : F.B => ring c) B)).prod (ring c)) (k := 3) (by simp)
  obtain ⟨φ, short, few, fair, same⟩ := paged_reader F.Coins F.Tail join coins (by omega)
  obtain ⟨read, rd⟩ := deployed_reads F z.strings.some
  have h := ok read
  have ok : Deployment.Ok (F := F) ⟨fun o => { plan o with coins := fun _ => φ }, read⟩ (2 ^ 256) (bits 256) :=
    ⟨h.profile, h.rings, h.frame, h.one, fun o f => let q := h.plans o f; ⟨q.panels, q.rows, q.blocks, q.folds, q.groups, q.bundles, fun _ => fair⟩, h.fields⟩
  refine ⟨_, ⟨ok, fun C' kem => ?_⟩, fun _ => rfl⟩
  have J := (deploys _ _ _ _ _ ok).1 ∅ C' (empty_subset _)
  have one : Subsingleton (F.setting ∅ C').Expansion := ⟨fun _ _ => Prod.ext (funext fun t => t.1.elim) (funext fun t => t.1.elim)⟩
  have : IsEmpty (F.setting ∅ C').Mod := inferInstanceAs (IsEmpty Empty)
  obtain ⟨V, a, onto, b, c⟩ := exists_onto (F.setting ∅ C') n _ join (N.1.trans_eq (Fintype.card_fin _).symm) family
    (seeded_bits _ (stream_bits F N.2 z c r) rfl top.le
      (Fintype.card_le_of_surjective (ringAt ∅ C') (by rintro (_ | m | b); exacts [⟨none, rfl⟩, m.elim, ⟨some b, rfl⟩]) |>.trans (by simp))
      (z.slots.1.trans_le slots) ((Fintype.card_fin _).trans_le N.2) (by rintro (_ | m | b); exacts [ring none, m.elim, ring (some b)])) (by omega) kem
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
  exact ⟨back, fun S hS lead msg terms len => w p F C' _ V L G _ _ 1 12 _ S g msg terms _ lead back τ run d J vo most sl (all ▸ subset_univ _) hS le_rfl rk
    (by norm_num) hT len (fun ν => congrArg (fun u : F.Plan => Plan.at ∅ C' { u with coins := fun _ => φ }) (salts (Honest.order fun _ => g) ν)) (fun P r m hm => hw P r m hm) hb
    (chance_small (Passes.node_small z top _ ok _ ⟨most, most⟩ (fold _))) b.runs.plain ft inj (loss_small b.runs ((Fintype.card_fin _).trans_le N.2)) onto
    ((sets_few N.2).trans_eq z.hash.1.symm) fit dev reads
    (le_of_le_of_eq ((by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos (by norm_num))) z.hash.1.symm)⟩

section Rows
variable (w : Signs) {κ n : ℕ} (h : Site p κ) (r : p.row ≠ .three) (hn : 2 ^ 17 ≤ n) (N : p.f + 2 ≤ p.N ∧ p.N ≤ 25) (rk : p.rank = Moulin.ranked) (hT : p.T₂ ≤ 25)
  {d : Chains} (fit : ChainsFit d) (dev : p.dev = devs p.row.n d)
include w h r hn N rk hT fit dev
theorem plain_plays : ∃ F : Frame p, Capped F ∧ Sized F (κ + 1) ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Plays D n d ∧ ∀ o x, (D.plan o).bundle x = none := by
  obtain ⟨room, z, fo, c, s, ring⟩ := base h ∅ r n
  obtain ⟨e⟩ := exists_pairs room
  obtain ⟨D, a, b⟩ := plays w hn (.refl _) N z ⟨c.1.1, c.2.1.1, c.2.2.1⟩ s rfl (Nat.succ_le_succ h.sizes.2.2) (Fintype.card_fin _).le (Fintype.card_fin _).le ring
    (fun _ x => (notMem_empty _ x).elim) (plan := fun _ => Witness.plan e (Witness.bare _))
    (fun read => ⟨h.ok, rings_ok h, fo, h.one, fun o _ => plan_ok h.many room e _ o nofun, z.large⟩) (fun _ _ => rfl)
    (fun _ _ _ => ⟨fun _ b => Empty.elim b, fun _ b => Empty.elim b⟩) (fun _ => by simp [Witness.plan]) rfl h.all rk hT fit dev
  exact ⟨_, c, z, Nat.zero_le _, D, a, fun o x => congrFun (b o) x⟩
theorem packed_plays {Φ} (spare : (frame h Φ (counted r)).Spare) (few : #Φ ≤ 2 ^ 16 ∧ ∀ B ∈ Φ, 2 ≤ #B) : ∃ F : Frame p, Capped F ∧ Sized F (κ + 1) ∧
    #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Plays D n d ∧ ∀ o x, ((D.plan o).bundle x).isSome ↔ o.Has x.index ∧ x.ring ≠ some true := by
  obtain ⟨room, z, fo, c, -, ring⟩ := base h Φ r n
  let g := counted r
  let F := paged h Φ r n
  let m := Fintype.card (Witness.Tag F) + F.depth + 1
  let G := repack F (packer h Φ g 13 5900) m
  have room' : Roomy G := ⟨room.pairs, room.levels⟩
  obtain ⟨e⟩ := exists_pairs room'
  have z' : Sized G (κ + 1) := ⟨z.most, z.hash, z.fields, z.strings, z.text, z.slots⟩
  obtain ⟨D, a, b⟩ := plays (F := G) w hn (.refl _) N z' ⟨c.1.1, c.2.1.1, c.2.2.1⟩ ((card_spots G).trans ((Nat.le_add_right ..).trans (Sizes.sizes G rfl c).1)) rfl
    (Nat.succ_le_succ h.sizes.2.2) (Fintype.card_fin _).le (Fintype.card_fin _).le (by rintro (_ | _ | _); exacts [ring none, ring (some false), ring (some true)])
    few.2 (plan := fun o => Witness.plan e (bundles o)) (fun read => ⟨h.ok, rings_ok h, ⟨fo.1, fo.2, fo.3, fo.4, fo.5, fo.6, fo.7, fo.8⟩, h.one,
      fun o _ => plan_ok (F := G) h.many room' e _ o (bundles_ok spare), z'.large⟩) (fun _ _ => rfl)
    (fun C' o _ => reads_back (F := F) (K := packer h Φ g 13 5900) (o := o) (bits_packs h Φ g 13 5900).choose_spec
      (fun m => (tower.packs (small h) fifteen card_small m).choose_spec) e ∅ C') (fun _ => by simp [Witness.plan]) rfl h.all rk hT fit dev
  exact ⟨G, c, z', few.1, D, a, fun o x => by
    rw [b o]; exact all_packed (F := F) g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega) x⟩
end Rows

/-- **A run signs in the topmost game** on the rows 17 of 25 beside 8 and 7 of 10 beside 3, at the widths of chains that fit, with counted circuits, on one slot with no bundle and on nine or
four slots with each place in use packed but the residues modulo `P`, for each number of pages from `2^17` on. One point shows the signing, and luck would meet it too. Streams are read as
numbers modulo the number of values, which is not the sampler of the specification, the KEM is a toy, strings are numbered by choice, and on slots the frame names very many bundles. -/
theorem rows_sign_of (w : Signs) (n : ℕ) (hn : 2 ^ 17 ≤ n) : ∀ x ∈ [(large, 9), (middle, 4)], ∃ d : Chains, ChainsFit d ∧ let p : Profile := { x.1 with dev := devs x.1.row.n d }
    p.dev = devs p.row.n d ∧
    (∃ F : Frame p, Capped F ∧ Sized F 1 ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Plays D n d ∧ ∀ o x, (D.plan o).bundle x = none) ∧
    ∃ F : Frame p, Capped F ∧ Sized F x.2 ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Plays D n d ∧
      ∀ o y, ((D.plan o).bundle y).isSome ↔ o.Has y.index ∧ y.ring ≠ some true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_⟩
  · obtain ⟨d, fit, ok⟩ := chains_serve.2 large rows_ok.1
    have h := site_large _ ok le_rfl
    have N : large.f + 2 ≤ large.N ∧ large.N ≤ 25 := ⟨(by decide : 8 + 2 ≤ 25), le_rfl⟩
    exact ⟨d, fit, trivial, plain_plays w (site_large _ ok (Nat.zero_le _)) nofun hn N rfl (show 17 ≤ 25 by decide) fit rfl,
      packed_plays w h nofun hn N rfl (show 17 ≤ 25 by decide) fit rfl (spare_large h _) covers_few⟩
  · obtain ⟨d, fit, ok⟩ := chains_serve.2 middle rows_ok.2.1
    have h := site_middle _ ok (by norm_num : 3 ≤ 8)
    have N : middle.f + 2 ≤ middle.N ∧ middle.N ≤ 25 := ⟨(by decide : 3 + 2 ≤ 10), (by decide : 10 ≤ 25)⟩
    refine ⟨d, fit, trivial, plain_plays w (site_middle _ ok (Nat.zero_le _)) nofun hn N rfl (show 7 ≤ 25 by decide) fit rfl,
      packed_plays w h nofun hn N rfl (show 7 ≤ 25 by decide) fit rfl (spare_all h _ (by decide : 2 * 3 + (3 + 1) ≤ 10) le_rfl)
        ⟨?_, fun B b => (mem_powersetCard.1 b).2 ▸ by norm_num⟩⟩
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact (by decide : Nat.choose 10 5 ≤ 2 ^ 16)

end MoulinTables.Two.Run.Top
