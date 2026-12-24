import MoulinTables.Statement.Two.Engine.Specified
import MoulinTables.Witness.Engine.Opened
import MoulinTables.Witness.Engine.Smaller.Tools
import MoulinTables.Witness.Two.Engine.Sizes
import MoulinTables.Witness.Two.Engine.Chained

/-! # The premises of the claims on the engine as specified are met, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Opened.Witness
open _root_.MoulinTables.Two.Run.Frame
open MoulinCores (bits)
open MoulinTables.Witness (chains_serve)
open MoulinTables.Two.Witness (large middle rows_ok)
open MoulinTables.Run.Witness (card_ring card_basis)

set_option exponentiation.threshold 300 in
/-- The pieces and masks under one seed take at most `2^32` bits. -/
theorem stream_bits {p : Profile} (F : Frame p) (n : p.N ≤ 25) {κ} (z : Sized F κ) (c : F.wide.drawn ≤ 55 ∧ F.narrow.drawn ≤ 63 ∧ F.kit.drawn ≤ 200)
    (r : Fintype.card F.Spot ≤ 34000000) : Bits (F.Sources × F.Values) (2 ^ 32) := by
  have i : Fintype.card F.Index ≤ 128 := (Fintype.card_fin _).trans_le z.most.le
  have j : Fintype.card p.Party ≤ 25 := (Fintype.card_fin _).trans_le n
  have fin {k m : ℕ} (h : k ≤ m) : Fintype.card (Fin k) ≤ m := (Fintype.card_fin _).trans_le h
  have ring (k : Fin 22) : Bits (ZMod (2 ^ (k.val + 1))) 22 := .zmod _ (Nat.pow_le_pow_right two_pos k.2)
  have bit : Bits (ZMod 2) 1 := .zmod _ le_rfl
  have K : Bits F.R.K 256 := .of_card z.fields.1.le
  have P : Bits Fp 49 := .zmod _ (by norm_num)
  have Q : Bits Fq 23 := .zmod _ (by norm_num [Common.q])
  have M : Bits (Fm p.seeds) 28 := .zmod _ (by unfold modulus primes; split <;> decide)
  have res (i : Fin 5) : Bits (Wire.Res p i) 6 := .zmod _ (by unfold primes; split <;> fin_cases i <;> norm_num)
  have len (i : Fin 5) : F.R.len i ≤ 256 := by
    rw [z.text.labels.1 i]
    exact (Nat.clog_anti_left one_lt_two (Wire.Witness.primes_facts _ i).1.two_le).trans_eq (Nat.clog_pow 2 256 one_lt_two)
  have piece : Bits (Piece p.row p.seeds) _ := (Bits.pi (fun _ : Fin 256 => Bits.zmod (n := 22) _ (Nat.pow_le_pow_right two_pos (n_le p.row))) (fin le_rfl)).prod
    ((Bits.pi (fun _ : Fin 128 => P) (fin le_rfl)).prod M)
  have label : Bits (Wire.Labels F.R) _ := Bits.pi (fun i => Bits.pi (fun _ => res i) (fin (len i))) (fin le_rfl)
  have roots : Fintype.card F.Root ≤ 34000000 := (Fintype.card_le_of_injective Spot.square fun _ _ e => by cases e; rfl).trans r
  have part : Fintype.card (Part p) ≤ 77 := by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
  have a := (Bits.pi (fun r : F.Root => ring r.size) roots).prod <|
    (Bits.pi (fun _ => Bits.pi (fun _ : Fin (5 * 256) => Bits.pi (fun _ => bit) (fin c.1)) (fin le_rfl)) i).prod <|
    (Bits.pi (fun _ => Bits.pi (fun _ : Fin (6 * 256) => Bits.pi (fun _ => bit) (fin c.2.1)) (fin le_rfl)) i).prod <|
    (Bits.pi (fun _ => Bits.pi (fun _ => bit) (fin c.2.2)) i).prod <| (Bits.pi (fun _ => piece) i).prod <| (Bits.pi (fun _ => piece) i).prod <|
    (Bits.pi (fun _ => Bits.pi (fun _ : Fin (5 * 256) => Q) (fin le_rfl)) i).prod <|
    (Bits.pi (fun _ => Bits.pi (fun _ => Bits.pi (fun _ : Bool => K) Fintype.card_bool.le) j) i).prod <|
    (Bits.pi (fun _ => Bits.pi (fun _ => label) j) i).prod <| (Bits.pi (fun _ => label) j).prod (Bits.pi (fun _ => Bits.pi (fun _ => K) part) i)
  have s : Bits F.Sources _ := .of_inj (fun s : F.Sources => (s.root, s.wide, s.narrow, s.coin, s.piece, s.round, s.μ, s.seed, s.label, s.delta, s.toss)) (by
    rintro ⟨_, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e; rfl) a
  have one (x : F.Spot) : Bits (F.kind x.sort).V 49 := by
    have b : Bits (ZMod 2) 49 := bit.mono (by norm_num)
    have w (k) := (ring k).mono (by norm_num : 22 ≤ 49)
    cases x
    exacts [w _, b, b, b, b, b, w _, w 21, P]
  have v : Bits F.Values _ := Bits.pi one r
  exact (s.prod v).mono (by norm_num)

/-- What is shown of a deployment: it is in bounds and reads each reply that was written, and under each pair of sets it has a build on a KEM and one on a dealer, with the
pages, keys and fresh bytes of the specification, with values and streams within `2^-300` and at most `4 n` pages under a label. The number `n` is a cap and fixes no length. -/
def Built {p : Profile} {F : Frame p} (D : F.Deployment) (n : ℕ) : Prop := D.Ok (2 ^ 256) (bits 256) ∧ ∀ C C', C ⊆ C'.1 → let X := D.rules C C'
  Joined X (2 ^ 256) (bits 256) ∧ (∃ write : _ → F.Str, ∀ P r m, (∀ b, m (.coin b) = 0) → X.read P r (write m) = some m) ∧
  ∀ kem, ∃ V : Build (F.setting C C'), onKem V.O = kem ∧ AsSpecified V ∧ V.Ok X.profile ⟨2 ^ 256, 0, 1, 4, 1 / 2 ^ 300, 1 / 2 ^ 300⟩ (4 * n)
theorem built {p : Profile} {F : Frame p} {n : ℕ} (hn : 2 ^ 17 ≤ n) (join : (reach 1 n).Pages Page ≃ F.Tail) (N : p.f + 2 ≤ p.N ∧ p.N ≤ 25) {κ} (z : Sized F κ)
    (c : F.wide.drawn ≤ 55 ∧ F.narrow.drawn ≤ 63 ∧ F.kit.drawn ≤ 200) (r : Fintype.card F.Spot ≤ 34000000) (top : F.top ≤ 13) (slots : κ ≤ 9)
    (A : Fintype.card F.A ≤ 5900) (B : Fintype.card F.B ≤ 5900) (ring : ∀ c, Bits (F.check c).Λ 5632) (family : ∀ B ∈ F.family, 2 ≤ #B)
    {plan : F.Order → F.Plan} (ok : ∀ read, Deployment.Ok ⟨plan, read⟩ (2 ^ 256) (bits 256)) :
    ∃ D : F.Deployment, Built D n ∧ (∀ o, (D.plan o).bundle = (plan o).bundle) ∧ ∃ φ, D.plan = fun o => { plan o with coins := φ } := by
  have coins : Bits F.Coins _ := Bits.pi (fun c => ((Bits.pi (fun _ : F.A => ring c) A).prod (Bits.pi (fun _ : F.B => ring c) B)).prod (ring c)) (k := 3) (by simp)
  obtain ⟨φ, short, few, fair, same⟩ := paged_reader F.Coins F.Tail join coins (by omega)
  obtain ⟨read, rd⟩ := deployed_reads F z.strings.some
  have h := ok read
  have ok : Deployment.Ok (F := F) ⟨fun o => { plan o with coins := fun _ => φ }, read⟩ (2 ^ 256) (bits 256) :=
    ⟨h.profile, h.rings, h.frame, h.one, fun o f => let q := h.plans o f; ⟨q.panels, q.rows, q.blocks, q.folds, q.groups, q.bundles, fun _ => fair⟩, h.fields⟩
  refine ⟨_, ⟨ok, fun C C' h => ⟨(deploys _ _ _ _ _ ok).1 C C' h, rd _ C C', fun kem => ?_⟩⟩, fun _ => rfl, _, rfl⟩
  have one : Subsingleton (F.setting C C').Expansion := ⟨fun _ _ => Prod.ext (funext fun t => t.1.elim) (funext fun t => t.1.elim)⟩
  have : IsEmpty (F.setting C C').Mod := inferInstanceAs (IsEmpty Empty)
  obtain ⟨V, a, b, c⟩ := exists_build (F.setting C C') n _ join (N.1.trans_eq (Fintype.card_fin _).symm) family
    (seeded_bits _ (stream_bits F N.2 z c r) rfl top
      (Fintype.card_le_of_surjective (ringAt C C') (by rintro (_ | m | b); exacts [⟨none, rfl⟩, m.elim, ⟨some b, rfl⟩]) |>.trans (by simp))
      (z.slots.1.trans_le slots) ((Fintype.card_fin _).trans_le N.2) (by rintro (_ | m | b); exacts [ring none, m.elim, ring (some b)])) (by omega) kem
  refine ⟨V, a, b, c _ _ _ _ ⟨short, few, fun x y hy t ht => ?_⟩⟩
  rcases x with o | x
  · simp only [Rules.profile] at hy
    split_ifs at hy; cases hy
    exact ⟨fun r u => congrArg (Coins.at C C') (same t ht _ _), fun _ _ => Subsingleton.elim ..⟩
  · cases hy

variable {p : Profile} {κ : ℕ} (h : Site p κ) (Φ : Finset (Finset p.Party)) (r : p.row ≠ .three) (n : ℕ)
/-- The frame with 13 levels, 5,900 weights a side and `n` pages in an answer of the hash. -/
@[reducible] def paged : Frame p :=
  { resize (frame h Φ (counted r)) 13 5900 with Tail := (reach 1 n).Pages Page, tail := inferInstance, tail' := inferInstance }
set_option exponentiation.threshold 300 in
theorem base : let F := paged h Φ r n
    Roomy F ∧ Sized F (κ + 1) ∧ F.Ok ∧ Capped F ∧ Fintype.card F.Spot ≤ 34000000 ∧ ∀ c, Bits (F.check c).Λ 5632 := by
  have c : Capped (resize (frame h Φ (counted r)) 13 5900) := capped (h := r) ⟨rfl, rfl, rfl⟩
  have room := Sizes.roomy h Φ r (le_refl 13)
  have z := sized h Φ (counted r) 13 5900
  have f := frame_ok h Φ (counted r) 13 5900
  have ι : Fintype.card tower.high.ι = 256 := Nat.pow_right_injective le_rfl ((card_basis tower.high).trans MoulinCores.Run.Witness.Nine.card_big)
  refine ⟨⟨room.pairs, room.levels⟩, ⟨z.most, z.hash, z.fields, z.strings, z.text, z.slots⟩, ⟨f.1, f.2, f.3, f.4, f.5, f.6, f.7, f.8⟩, c,
    (card_spots _).trans ((Nat.le_add_right ..).trans (Sizes.sizes _ rfl c).1), ?_⟩
  rintro (_ | _ | _)
  exacts [(Bits.of_card cardK.le).mono (by norm_num), ⟨inferInstance, (card_ring tower.high).trans_le (by rw [ι, ← pow_mul])⟩,
    (Bits.of_card (n := 294) (cardL.trans_le (by norm_num))).mono (by norm_num)]
variable {n} (hn : 2 ^ 17 ≤ n) (N : p.f + 2 ≤ p.N ∧ p.N ≤ 25)
include h r hn N
theorem plain_built : ∃ F : Frame p, Capped F ∧ Sized F (κ + 1) ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Built D n ∧ ∀ o x, (D.plan o).bundle x = none := by
  obtain ⟨room, z, fo, c, s, ring⟩ := base h ∅ r n
  obtain ⟨e⟩ := exists_pairs room
  obtain ⟨D, a, b, -⟩ := built hn (.refl _) N z ⟨c.1.1, c.2.1.1, c.2.2.1⟩ s le_rfl (Nat.succ_le_succ h.sizes.2.2) (Fintype.card_fin _).le (Fintype.card_fin _).le ring
    (fun _ x => (notMem_empty _ x).elim) (plan := fun _ => plan e (bare _)) fun read => ⟨h.ok, rings_ok h, fo, h.one, fun o _ => plan_ok h.many room e _ o nofun, z.large⟩
  exact ⟨_, c, z, Nat.zero_le _, D, a, fun o x => congrFun (b o) x⟩
theorem packed_built (spare : (frame h Φ (counted r)).Spare) (few : #Φ ≤ 2 ^ 16 ∧ ∀ B ∈ Φ, 2 ≤ #B) : ∃ F : Frame p, Capped F ∧ Sized F (κ + 1) ∧
    #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Built D n ∧ ∀ o x, ((D.plan o).bundle x).isSome ↔ o.Has x.index ∧ x.ring ≠ some true := by
  obtain ⟨room, z, fo, c, -, ring⟩ := base h Φ r n
  let g := counted r
  let F := paged h Φ r n
  let m := Fintype.card (Tag F) + F.depth + 1
  let G := repack F (packer h Φ g 13 5900) m
  have room' : Roomy G := ⟨room.pairs, room.levels⟩
  obtain ⟨e⟩ := exists_pairs room'
  have z' : Sized G (κ + 1) := ⟨z.most, z.hash, z.fields, z.strings, z.text, z.slots⟩
  obtain ⟨D, a, b, -⟩ := built (F := G) hn (.refl _) N z' ⟨c.1.1, c.2.1.1, c.2.2.1⟩ ((card_spots G).trans ((Nat.le_add_right ..).trans (Sizes.sizes G rfl c).1)) le_rfl
    (Nat.succ_le_succ h.sizes.2.2) (Fintype.card_fin _).le (Fintype.card_fin _).le (by rintro (_ | _ | _); exacts [ring none, ring (some false), ring (some true)])
    few.2 (plan := fun o => plan e (bundles o)) fun read => ⟨h.ok, rings_ok h, ⟨fo.1, fo.2, fo.3, fo.4, fo.5, fo.6, fo.7, fo.8⟩, h.one,
      fun o _ => plan_ok (F := G) h.many room' e _ o (bundles_ok spare), z'.large⟩
  exact ⟨G, c, z', few.1, D, a, fun o x => by
    rw [b o]; exact all_packed (F := F) g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega) x⟩
omit h r N

/-- **The premises and the sizes hold together.** On the rows 17 of 25 beside 8 and 7 of 10 beside 3, at the widths of chains that fit, such a deployment exists with counted
circuits on one slot with no bundle, and on nine or four slots with each place in use packed but the residues modulo `P`, for each number of pages from `2^17` on. -/
theorem rows_as_specified : ∀ x ∈ [(large, 9), (middle, 4)], ∃ d : Chains, ChainsFit d ∧ let p : Profile := { x.1 with dev := devs x.1.row.n d }
    p.dev = devs p.row.n d ∧ p.N ≤ 25 ∧
    (∃ F : Frame p, Capped F ∧ Sized F 1 ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Built D n ∧ ∀ o x, (D.plan o).bundle x = none) ∧
    ∃ F : Frame p, Capped F ∧ Sized F x.2 ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Built D n ∧
      ∀ o y, ((D.plan o).bundle y).isSome ↔ o.Has y.index ∧ y.ring ≠ some true := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_⟩
  · obtain ⟨d, fit, ok⟩ := chains_serve.2 large rows_ok.1
    have h := site_large _ ok le_rfl
    have N : large.f + 2 ≤ large.N ∧ large.N ≤ 25 := ⟨(by decide : 8 + 2 ≤ 25), le_rfl⟩
    exact ⟨d, fit, trivial, N.2, plain_built (site_large _ ok (Nat.zero_le _)) nofun hn N, packed_built h _ nofun hn N (spare_large h _) covers_few⟩
  · obtain ⟨d, fit, ok⟩ := chains_serve.2 middle rows_ok.2.1
    have h := site_middle _ ok (by norm_num : 3 ≤ 8)
    have N : middle.f + 2 ≤ middle.N ∧ middle.N ≤ 25 := ⟨(by decide : 3 + 2 ≤ 10), (by decide : 10 ≤ 25)⟩
    refine ⟨d, fit, trivial, N.2, plain_built (site_middle _ ok (Nat.zero_le _)) nofun hn N,
      packed_built h _ nofun hn N (spare_all h _ (by decide : 2 * 3 + (3 + 1) ≤ 10) le_rfl) ⟨?_, fun B b => (mem_powersetCard.1 b).2 ▸ by norm_num⟩⟩
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact (by decide : Nat.choose 10 5 ≤ 2 ^ 16)

end MoulinTables.Two.Run.Witness
