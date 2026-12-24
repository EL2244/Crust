import Refine.Glaze.Crate
import Refine.Glaze.Proof.InBytes
import Refine.Glaze.Witness.AsCode
/-! # The premises of the link to the code, at each row of Table 1 -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function glaze
open Common (Bytes)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Coder
set_option maxRecDepth 8000
attribute [local irreducible] readProof writeProof
/-- Each prover whose proofs have under 2^29 bytes meets the premises of AsCode on SHAKE256 and the prover, with functions that read no table. -/
theorem anyProver (Y : Setup) (Z : Prover) (n : ℕ) (hn : n ≤ 2 ^ 29) (h : ∀ st x r s s', ∀ y ∈ (Z.prove st x r s s').join, y.length < n) :
    ∃ F : Funs Y, ∀ H T B, let X := (F.crate.over H).X T B
      X.shake = Fips204.real.H ∧ X.blockCommit = Z.blockCommit ∧ X.leaf = Z.leaf ∧ X.prove = Z.prove := by
  refine ⟨⟨longForm n hn, fun _ _ => ⟨cshake, Fips204.real.H, fun _ _ _ => none, Z.blockCommit, Z.leaf, fun _ _ _ _ => [], Z.prove, fun _ _ _ => none⟩⟩,
    fun H T B => ⟨rfl, rfl, rfl, ?_⟩⟩
  funext st x r s s'
  show (Z.prove st x r s s').map (·.map (longForm n hn).toCrate) = _
  have := h st x r s s'
  rcases e : Z.prove st x r s s' with _ | _ | y
  · rfl
  · rfl
  · have l := this y (by rw [e]; rfl)
    show some (some (((longForm n hn).dec y).elim y _)) = _
    rw [show (longForm n hn).dec y = none from if_neg (by omega)]; rfl
end Refine.Glaze.Play

namespace Refine.Glaze.Play.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical Witness
open _root_.Glaze.Game (rows Party Deal Dealer Row)
open Common (Bytes)
def leak (x : Before) : Bytes := (x.kappa.flatMap fun v => le 8 (v % 2 ^ 64).toNat).take 1024
theorem leak_short (x : Before) : (leak x).length ≤ 1024 := by simp [leak]
@[reducible] def leaky : Ext := { zeros with
  proof_prove _ _ x _ _ _ := ok (.Ok (.from (unbytes (leak (Refine.Glaze.before x))) (by have := big; have := leak_short (Refine.Glaze.before x); simp only [unbytes, List.length_map]; omega))) }
def telling : Prover := { prover with prove _ x _ _ _ := some (some (leak x)) }
theorem telling_proves (p) : @Proves leaky p telling := by
  have z := proves p
  refine @Proves.mk leaky _ _ (@Proves.blockCommit zeros p prover z) (@Proves.leaf zeros p prover z) (fun _ _ _ _ _ _ _ => Runs.ok ?_)
    ⟨(@Proves.lengths zeros p prover z).1, ?_⟩
  · show bytes (alloc.vec.Vec.from _ _).val = _
    rw [alloc.vec.Vec.from_val, bytes_unbytes]
  · intro st x r s s' y hy
    have e : leak x = y := Option.some.inj hy
    have := leak_short x
    rw [← e]; omega
theorem lcm_small : ∀ m ≤ 7, 1 ≤ (Finset.Icc 1 m).lcm id ∧ (Finset.Icc 1 m).lcm id ≤ 420 := fun m hm => by
  have d : (Finset.Icc 1 m).lcm id ∣ 420 := Finset.lcm_dvd fun b hb => by
    have := Finset.mem_Icc.1 hb
    have h7 : b ≤ 7 := by omega
    have h1 : 1 ≤ b := this.1
    show b ∣ 420
    interval_cases b <;> decide
  exact ⟨Nat.pos_of_dvd_of_pos d (by decide), Nat.le_of_dvd (by decide) d⟩
theorem word (x : ℕ) (h : x ≤ 420) : ∃ c : I64, c.val = (x : ℤ) :=
  ⟨IScalar.ofIntCore (ty := .I64) (x : ℤ) (by simp only [IScalarTy.numBits]; omega), by simp⟩
theorem first_parties (N T : ℕ) (h : T ≤ N) :
    ((List.finRange N).filter (· ∈ Finset.univ.filter fun j : Fin N => j.val < T)).map (·.val) = List.range T := by
  have e : (List.finRange N).filter (· ∈ Finset.univ.filter fun j : Fin N => j.val < T) =
      (List.finRange N).filter ((fun n => decide (n < T)) ∘ Fin.val) :=
    List.filter_congr fun j _ => decide_eq_decide.2 ⟨fun m => (Finset.mem_filter.1 m).2, fun m => Finset.mem_filter.2 ⟨Finset.mem_univ _, m⟩⟩
  rw [e, ← List.filter_map, List.map_coe_finRange_eq_range]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.filter_append, List.filter_eq_self.2 (fun a m => decide_eq_true (List.mem_range.1 m)),
    List.filter_eq_nil_iff.2 (fun a m => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 m; simp), List.append_nil]

theorem allRows : AllRows := by
  intro a ea r hr f
  have row : IsRow r := .inl ⟨a, ea, hr⟩
  obtain ⟨g, A, K, w, -, share, pairs', pk, kappa, -, rest, -⟩ := plain r row Argument.level192 (by simp [Argument.levels])
  let _ := leaky
  obtain ⟨d, ed, D, S⟩ := spec_imp_exists (rowsHold.1 r row)
  have m := w.made
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := w.made
  have gr := w.row.1
  have pb : g.row.per_block.val ≤ 2 ^ 10 := by rw [gr]; have := S.sizes.2.2.1; omega
  have gf : g.row.format = .MlDsa65 := by rw [gr, f]
  have t0 : (Mldsa.par (setOf g.row.format)).k ≤ six.length ∧ ∀ x ∈ six.val, Refine.Glaze.Small 40 (ip x) :=
    ⟨by show _ ≤ six.val.length; rw [gf, six_val]; decide, fun x hx => by
      rw [six_val] at hx
      rw [(List.mem_replicate.1 hx).2]; exact small_none _⟩
  have cell : 0 ≤ g.derived.cell.val ∧ g.derived.cell.val < 2 ^ 14 := by
    rcases @Made.cell zeros _ _ _ m with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [c] <;> decide
  have sz := S.sizes
  obtain ⟨T, eT, -⟩ := spec_imp_exists (steers_at { g.public with t0 := six } g.row.format m3.1.format A g.row.dev2 g.derived.cell
    m3.1.matrix t0 ⟨by rw [gr]; omega, by rw [gr]; omega⟩ cell)
  rw [f] at pk share
  have same := sameRows a ea r hr
  rw [ed, spec_ok] at same
  obtain ⟨ρ₀, h₀, sizes, -⟩ := same
  have T₀ : ρ₀.T = r.signers.val := congrArg (·.1) sizes
  have N₀ : ρ₀.N = r.n.val := congrArg (·.2.1) sizes
  have facts : ∀ ρ ∈ rows, 0 < ρ.T ∧ ρ.T ≤ ρ.N ∧ ρ.N - ρ.T + 1 ≤ 7 := by simp [rows]
  have dd := lcm_small _ (facts _ h₀).2.2
  obtain ⟨c, ec⟩ := word _ dd.2
  let g' : session.Group := { g with per_block := g.row.per_block, «public» := { g.public with t0 := six }, steering := T }
  let K' : session.Key := { K with list := none, scale := c, tested := { K.tested with rest := { K.tested.rest with scale := c }, inverse := .repeat _ 0#i128, phi := .repeat _ 0#i128 } }
  have pub : PublicIs g' A := by
    have := m3.1
    exact { this with }
  have made : Made g' A Argument.level192 := ⟨m1, m2, ⟨pub, t0⟩, eT, m5, m6, pb, m8⟩
  have c1 : 1 ≤ c.val ∧ c.val ≤ 420 := by omega
  have fit : (keyOf K').Fits (own g' A Argument.level192 K' telling) (setting g') := by
    have old := w.fits
    rw [Key.Fits, own, setting, keyOf] at old ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, -, -, -, b3⟩ := old
    refine ⟨a1, a2, a3, a4, a5, a6, a7, rfl, show 0 < c.val by omega, show c.val < (8380417 : ℕ) by omega,
      show g.row.number.val = 0 by rw [gr]; exact (rows_plain row).2.2.1, b3⟩
  have wz : Nonce.wideOf (.repeat _ 0#i128) = Vector.replicate 256 0 := Vector.ext fun i hi => by
    rw [Nonce.wideOf, Vector.getElem_ofFn, Std.Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact hi),
      List.getElem_replicate, Vector.getElem_replicate]; rfl
  have ex : (Nonce.restOf K'.tested).x = .replicate (5 + 6) (Vector.replicate 256 0) :=
    .trans (b := K.tested.rest.x.val.map ip) rfl (rest.trans share)
  have lk : (setting g').l + (setting g').k = 5 + 6 := by
    show (Mldsa.par (setOf g.row.format)).l + (Mldsa.par (setOf g.row.format)).k = _
    rw [gf]; rfl
  have inside : Nonce.KeyIn (setting g').l (setting g').k (Nonce.restOf K'.tested) := by
    obtain ⟨i1, -, i3, i4, -, -, -, -, i9⟩ := w.inside
    rw [Nonce.restOf, setting] at i1 i3 i9
    rw [Nonce.restOf] at i4
    refine ⟨by rwa [Nonce.restOf, setting], show 1 ≤ c.val ∧ c.val < 2 ^ 23 by omega, by rwa [Nonce.restOf, setting],
      by rwa [Nonce.restOf], fun j hj => ?_, ?_, ?_, ?_, by rwa [Nonce.restOf, setting]⟩
    · rw [ex, getElem!_pos _ j (by rw [List.length_replicate]; omega), List.getElem_replicate, sq_none]
      exact ⟨by simp only [zero_mul]; positivity, by positivity⟩
    · refine (Finset.sum_eq_zero fun j hj => ?_).trans_le (by positivity)
      rw [ex, getElem!_pos _ j (by rw [List.length_replicate]; have := Finset.mem_range.1 hj; omega), List.getElem_replicate, sq_none]
      simp
    · show _ * sq (Nonce.wideOf _).toList ≤ _
      rw [wz, sq_none]; simp
    · show _ * sq (Nonce.wideOf _).toList ≤ _
      rw [wz, sq_none]; simp
  have ok : (keyOf K').Ok := by
    obtain ⟨o1, o2⟩ := w.ok
    exact ⟨show ∀ x ∈ K.share.val.map ip, Refine.Glaze.Small 40 x from o1, show Refine.Glaze.Small 31 (ip K.tested.kappa) from o2⟩
  have hr' : g'.row ∈ a.val := gr ▸ hr
  refine ⟨leaky, g', A, K', telling, gr, fun _ _ _ _ _ => ⟨_, rfl⟩, made, ok, inside, telling_proves _, rfl, fit, ?_⟩
  obtain ⟨ρ, hρ, A', eA, -, h⟩ := sameAsOwn g' A K' telling a made ea hr' rfl fit
  let shape : Shape := fun _ _ => ((Nonce.restOf K'.tested).inverse, (Nonce.restOf K'.tested).phi)
  let k : Common.KeyOnly.Public := ((0, fun r s x => (Fips204.intt (A'[r])[s])[x]), 0)
  have pk' : (setting g').pk = k.pk.encode := pk.trans (zero_key _)
  have ts : (setting g').signers = r.signers.val := show g.row.signers.val = _ by rw [gr]
  have ns : (setting g').n = r.n.val := show g.row.n.val = _ by rw [gr]
  have fρ := facts _ hρ
  have pos : 0 < ρ.N := by omega
  have num := (h (dealer ρ) (.spec 8 0) (setup ρ shape).heavy shape 0 ∅ (.proved 0 0 0 0) 0 outer (k, {}, { key := ⟨0, 0⟩, pair := fun j => pairAt j })
    ⟨0, pos⟩ ∅ (fun _ => 0) rfl rfl pk').1
  have t : ρ.T = (setting g').signers := (congrArg Setting.signers num).symm
  have n : ρ.N = (setting g').n := (congrArg Setting.n num).symm
  obtain ⟨F, hF⟩ := anyProver (setup ρ shape) telling 2048 (by norm_num) fun st x r s s' y hy => by
    have e : leak x = y := Option.some.inj hy
    have := leak_short x
    rw [← e]; omega
  let TT : (setup ρ shape).Tables := fun z => (Glaze.Game.Streams.oracles (setup ρ shape).N z).support_nonempty.some
  let X := (F.crate.over (Function.uncurry cshake)).X TT 0
  have hX := hF (Function.uncurry cshake) TT 0
  have hH : X.H = cshake := by simp only [X, Funs.over, Outer.over, Function.curry_uncurry]
  let U : Finset (Party ρ) := Finset.univ.filter fun j => j.val < ρ.T
  have across' := first_parties ρ.N ρ.T fρ.2.1
  have card : U.card = ρ.T := by
    have := congrArg List.length across'
    rw [List.length_map, List.length_range] at this
    rw [← this, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext j; simp [U]
  have none (j : Party ρ) : (dealer ρ).rest ⟨0, 0⟩ U j = 0 := by simp [dealer, Dealer.rest, Deal.share, Deal.heldBy]
  have zero (p n : ℕ) (h : p < 11) : ((keyOf K).share[p]!)[n % 256]! = 0 := by
    rw [share, getElem!_pos (List.replicate _ _) _ (by rw [List.length_replicate]; exact h), List.getElem_replicate,
      getElem!_pos (Vector.replicate 256 (0 : ℤ)) (n % 256) (Nat.mod_lt _ (by norm_num)), Vector.getElem_replicate]
  refine ⟨ρ, hρ, t, n, A', eA, dealer ρ, .spec 8 0, (setup ρ shape).heavy, shape, 0, ∅, .proved 0 0 0 0, 0, F, TT, 0,
    (k, {}, { key := ⟨0, 0⟩, pair := fun j => pairAt j }), ⟨0, pos⟩, U,
    ⟨Finset.notMem_empty _, Finset.mem_filter.2 ⟨Finset.mem_univ _, fρ.1⟩, card, trivial⟩, hX.1, hX.2, pk', fun _ _ _ => rfl, six_low, ?_, ?_, rfl⟩
  · refine (h (dealer ρ) (.spec 8 0) (setup ρ shape).heavy shape 0 ∅ (.proved 0 0 0 0) 0 X (k, {}, { key := ⟨0, 0⟩, pair := fun j => pairAt j }) _ _
      (fun _ => 0) hH hX.1 pk').2.2.2.2.2.2.2.2.2.1 ?_
    refine Prod.ext (congrArg UScalar.val w.party.1) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl pairs'.2))))))
    · refine share.trans (polys_zero.symm.trans (congrArg polys ?_))
      simp [Deal.share]
    · show c.val = ((Finset.Icc 1 (ρ.N - ρ.T + 1)).lcm id : ℕ)
      rw [ec, N₀, T₀, n, t, ts, ns]
    · refine kappa.trans (Vector.ext fun j hj => ?_)
      show _ = (Vector.ofFn _)[j]
      rw [Vector.getElem_replicate, Vector.getElem_ofFn, Glaze.Game.selfAdjoint]
      split_ifs <;> rfl
    · refine pairs'.1.trans (List.ext_getElem (by simp [keyFor, n, ns]) fun j _ _ => ?_)
      simp only [keyFor, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact (pairAt_ofFn _).symm
    · refine w.party.2.trans ?_
      rw [← ts, ← t]
      exact across'.symm
  · show Flat (Nonce.restOf K.tested).x ((dealer ρ).rest ⟨0, 0⟩ U _)
    rw [none, rest]
    exact ⟨fun x => (zero _ _ (by have := x.isLt; omega)).symm, fun x => (zero _ _ (by have := x.isLt; omega)).symm⟩
end Refine.Glaze.Play.Link
