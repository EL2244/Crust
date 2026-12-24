import Refine.GlazeLevers.Statement.Met
import Refine.GlazeSamples.Witness.Load
import Refine.GlazeLevers.Proof.Pool.Start
import Refine.GlazeLevers.Main
import Refine.GlazeSamples.Witness.Signer
/-! # A group, a key, a store and a start at each row -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Sign (Premises group_met encode_short slice_of tossing)
open Glaze (Words64 cshake strs digest)
open GlazeJoined hiding Layout LayoutIs Premises need

/-- What a layout of one block and one group asks of a row. -/
def Narrow (per chain index masks : ℕ) : Prop := 1 ≤ per ∧ per ≤ 306 ∧ 4 ≤ chain ∧ chain ≤ 23 ∧ (index = 6 ∨ index = 7) ∧ masks / 2 ≤ chain + index
instance (a b c d : ℕ) : Decidable (Narrow a b c d) := by unfold Narrow; infer_instance
theorem rows_fit : ∀ x ∈ allRows, Narrow x.1[17]!.toNat x.1[16]!.toNat x.1[18]!.toNat.log2 (Coin.asked x.1[16]!.toNat x.1[18]!.toNat.log2 false).sum := by
  have e (n d r) : (GlazeLasting.Coin.products n d false 0 r).length = (GlazeLasting.Coin.productCells n d false r).length := by
    rw [← GlazeLasting.Coin.products_cells n d false 0 r, List.length_map]
  simp only [Coin.asked, Coin.rounds, GlazeLasting.Coin.rounds, ← List.map_tail, List.map_map, Function.comp_def, e]
  decide +kernel
theorem fits_one {per chain index x} (h : Narrow per chain index (List.sum x)) : Layout.Fits ⟨per, 1, 1, chain, index, false, .C, x⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  generalize eL : (⟨per, 1, 1, chain, index, false, .C, x⟩ : Layout) = L
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ : L.per = per ∧ L.blocks = 1 ∧ L.groups = 1 ∧ L.chain = chain ∧ L.index = index ∧ L.masks = x.sum ∧ cap L.cls = 65536 := by
    subst eL; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have p : L.pairs ≤ 22 := by
    have := List.length_filter_le (fun i => @decide (L.Ends i) (Classical.propDecidable _)) (List.range' 1 (L.chain - 1))
    simp only [Layout.pairs, Layout.units, List.length_cons, List.length_map, List.length_range'] at this ⊢; omega
  have c : L.coins = per := by rw [Layout.coins, e1, e2, mul_one]
  have s : L.squares + 1 ≤ 92 := by unfold Layout.squares Layout.sources; omega
  have a := Nat.mul_le_mul h2 p; have b := Nat.mul_le_mul (show per + 5 * 1 ≤ 311 by omega) s
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, by unfold Layout.sources; omega⟩
  rw [e7, Layout.samples, Layout.values, Layout.fours, c, e2, e3]; omega
theorem holds [glaze_lasting_levers.Ext] {S C O g A Φ K L l q a task count u x} (signs : Signs S C O) (P : Premises g A Φ K) (hL : IsLoaded L l)
    (fine : (Ask.start q a task count u).Ok (setting g A Φ)) (party : l.store.party = K.id.val)
    (ex : Pool.start (setting g A Φ) (keyOf g A K) l a (bytes task.val) count.val (bytes u.val) = .ok x) :
    ∃ s σ, SignerIs g A Φ K s σ ∧ σ.pool ≠ none ∧ σ.On (keyOf g A K) l := by
  obtain ⟨new, step⟩ := signs g A Φ K P
  obtain ⟨s, -, hs⟩ := spec_imp_exists new
  have run := (step s _ hs).2.2 L l hL (fun _ h => by cases h) _ fine
  simp only [Ask.call', Signer.step, ex, Glaze.Runs] at run
  obtain ⟨y, -, -, hy, -⟩ := spec_imp_exists run
  exact ⟨_, _, hy, by simp [Signer.holding], fun _ _ _ _ => party⟩
theorem met : Met := by
  refine fun w => ⟨fun r hr hf => ?_, ?_⟩
  · let X : glaze_lasting_levers.Ext := @glaze_lasting_levers.Ext.mk (@glaze_lasting_samples.Ext.mk (@glaze_lasting.Ext.mk tossing (ok ⟨0⟩)))
    obtain ⟨⟨_, _⟩, -⟩ := GlazeLasting.Main.field; obtain ⟨-, -, S, -⟩ := GlazeLasting.Main.streamed w; obtain ⟨_, -⟩ := GlazeLasting.Main.ringed w
    have Y := Main.laid.1 w
    have kind := (GlazeSamples.Pool.plain_iff _).2 hf
    have hp : Bare r.form := ⟨.inl (congrArg Prod.fst kind), congrArg Prod.snd kind⟩
    obtain ⟨g, A, Φ, K, rfl, B, sv, T, k0, kf, kg, kk, ks, kp⟩ := group_met w hr hp
    obtain ⟨s1, s2, s3, s4, -⟩ := (row_sizes hr).signers
    let μ : Member := ⟨bytes K.group.val, K.id.val, g.row.core.t.val, strs K.pairs.val⟩
    have lp : μ.pairs.length = g.row.core.n.val := by simp [μ, kp]
    have sz : μ.Sized := by unfold Member.Sized; rw [lp]; simp only [μ, k0]; simp; omega
    have em : Member.of (setting g A Φ) (keyOf g A K) = .ok μ := by
      simp only [Member.of, need_then]
      rw [if_pos sv, if_pos (by exact sz), if_pos]; · rfl
      show zeros 32 ∉ strs K.pairs.val ∧ (strs K.pairs.val).Nodup
      rw [kp]
      refine ⟨fun m => ?_, .map_on (fun a ha b hb e => ?_) List.nodup_range⟩
      · obtain ⟨j, hj, e⟩ := List.mem_map.1 m
        have := List.mem_range.1 hj
        have := congrArg Fin.val (List.replicate_inj.1 e |>.2.resolve_left (by decide))
        simp at this; omega
      · have := List.mem_range.1 ha; have := List.mem_range.1 hb
        have := congrArg Fin.val (List.replicate_inj.1 e |>.2.resolve_left (by decide))
        simp at this; omega
    obtain ⟨m', e1, hm⟩ := spec_imp_exists (GlazeSamples.Pool.members.1 g A Φ K _ B hf)
    rw [show keyWith K _ = keyOf g A K from rfl, em] at hm
    obtain m | _ := m'
    swap; · cases hm
    obtain ⟨σ, hσ, -⟩ := GlazeSamples.Load.some_store μ sz (by simp [μ])
    have e0 := GlazeSamples.Load.meaning.1 GlazeLasting.Ring.text σ μ 0 hσ 0 (by norm_num)
    have len : σ.listed.length < 2 ^ 32 := by
      by_contra c
      simp only [GlazeSamples.Loaded.of, GlazeSamples.Store.read, need_then] at e0
      rw [if_pos (by omega)] at e0
      split at e0
      · rw [if_neg (by rw [lp, GlazeSamples.Store.size]; omega)] at e0; cases e0
      · cases e0
    obtain ⟨b, eb, -⟩ := slice_of σ.listed len
    obtain ⟨marks, ek, -⟩ := slice_of (σ.record 0) (by rw [GlazeSamples.Load.record_length]; norm_num)
    obtain ⟨L', e2, hL⟩ := spec_imp_exists ((GlazeSamples.Load.loads GlazeLasting.Ring.text).load (fresh := ⟨0⟩) b marks hm rfl)
    rw [eb, ek, e0] at hL
    obtain L | _ := L'
    swap; · cases hL
    have fit := rows_fit _ hr.1
    obtain ⟨x, y, e⟩ : ∃ a b, ints g.row.core.widths.val = [a, b] := List.length_eq_two.1 (by simp [ints])
    simp only [columns, e, List.cons_append, List.nil_append, List.getElem!_cons_zero, List.getElem!_cons_succ, Int.toNat_natCast] at fit
    let Ly : Layout := ⟨g.row.core.per_block.val, 1, 1, g.row.core.chain.val, g.row.comb.val.log2, false, .C, Coin.asked g.row.core.chain.val g.row.comb.val.log2 false⟩
    have eL : Layout.of g.row.core.per_block.val 1 1 g.row.core.chain.val g.row.comb.val false .C = some Ly :=
      if_pos ⟨(row_sizes hr).pool.2.2.symm, fits_one fit⟩
    obtain ⟨o, -, ho⟩ := spec_imp_exists (Y.new g.row.core.per_block 1#usize 1#usize g.row.core.chain g.row.comb false .C)
    rw [show (1#usize).val = 1 from rfl, eL] at ho
    obtain ⟨ly, hl⟩ : ∃ ly, LayoutIs ly Ly := by cases ho; exact ⟨_, ‹_›⟩
    obtain ⟨p, -, hp'⟩ := spec_imp_exists (Y.plan hl)
    obtain ⟨nb, -, hnb⟩ := spec_imp_exists (Pool.numbers_spec B)
    have taken := GlazeSamples.Sign.row_taken B
    let a : Pool.Ask := ⟨nats K.set.val, Ly, rowOf (setting g A Φ), g.follows.far.val, false, bytes g.digest.val, bytes g.«name».val, σ.name, glaze_lasting_samples.params.Form.SAMPLES⟩
    have up : (nats K.set.val).Pairwise (· < ·) := T.set.1
    have ln : (nats K.set.val).length = g.row.core.signers.val := by rw [ks, List.length_range]
    have low : ∀ i ∈ nats K.set.val, i < g.row.core.signers.val := fun i m => List.mem_range.1 (ks ▸ m)
    have ea : Pool.Ask.of g (rowOf (setting g A Φ)) σ.name glaze_lasting_samples.params.Form.SAMPLES (nats K.set.val) 1 1 ⟨.C, false, false⟩ = .ok a := by
      simp only [Pool.Ask.of, need_then, eL]
      rw [if_pos ⟨hf, ln, taken, by omega, by omega, by omega, up, fun i m => by have := low i m; omega⟩]; exact if_pos nofun
    have hq : Pool.RequestIs ⟨K.set, ly, p, nb, g.follows.far, false, g.digest, g.«name», L.store.«name», glaze_lasting_samples.params.Form.SAMPLES⟩ a :=
      ⟨rfl, hl, by simp [planOf, Pool.Ask.plan, Pool.Layout.plan, hp', a], hnb, rfl, rfl, rfl, rfl, hL.store.strings.2.1, rfl,
        by simp only [a]; omega, by simp only [a]; omega, up, fun i m => by have := low i m; omega, hl.fits.1,
        by show g.follows.far.val < _; rw [B.follows.widened.2.2.2]; exact Nat.mod_lt _ (by decide), taken⟩
    have bd : (MoulinUnaided.Wire.encode (a.task cshake)).length < 2 ^ 32 := (encode_short _ fun q m => by
      simp only [Pool.Ask.task, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [a, MoulinUnaided.Wire.ascii, digest, Mldsa.read, Pool.Ask.indices, List.length_flatMap]
      rw [show ((fun _ => 2) ∘ fun x : ℕ => x + 1) = fun _ => 2 from rfl, List.map_const', List.sum_replicate, ln]; simp; omega).trans_lt (by simp [Pool.Ask.task])
    obtain ⟨task, et, lt⟩ := slice_of _ bd
    have short : task.length < 2 ^ 32 := lt ▸ bd
    have P : Premises g A Φ K := ⟨B, fun _ => by
      have : K.id.val ∈ nats K.set.val := by rw [ks, k0]; simp; omega
      obtain ⟨i, hi, e⟩ := List.mem_map.1 this
      exact UScalar.eq_of_val_eq e ▸ hi, fun _ => T⟩
    have fine : (Ask.start _ a task 0#u64 (.repeat _ 1#u8)).Ok (setting g A Φ) := ⟨hq, fun _ => rfl, short⟩
    refine ⟨X, g, A, Φ, K, m, b, marks, L, _, _, a, task, 0#u64, .repeat _ 1#u8, rfl, P, e1, e2, hL, hσ.member.2.1, ea, fine,
      (fun h : _ ∧ (_ → _) => ⟨h.1, h.2 h.1⟩) ⟨?_, fun ⟨x, ex⟩ S C O signs => holds signs P hL fine hσ.member.2.1 ex⟩⟩
    · have pass {α β} (x : α) (f : α → Except glaze_lasting.error.Abort β) : Except.ok x >>= f = f x := rfl
      simp only [Pool.start, em, need_then]
      rw [pass, if_pos et, if_pos ⟨congrArg (bytes ·.val) kg.symm, rfl, rfl, rfl, rfl, (congrArg formOf kf).trans kind⟩, if_pos rfl, if_pos rfl,
        GlazeSamples.Load.admits_ok.2 ⟨rfl, by simp, fun j m => ⟨by have := low j m; have := hσ.member.2.2.2.1; dsimp only; omega, by simp⟩⟩, pass,
        if_pos ⟨1, by rw [Std.Array.repeat_val]; exact List.mem_map.2 ⟨1#u8, List.mem_replicate.2 ⟨by decide, rfl⟩, rfl⟩, by decide⟩]
      exact ⟨_, rfl⟩
  · have kind := (GlazeSamples.Pool.plain_iff _).2 (rfl : glaze_joined.form.Form.PLAIN = _)
    have one (n : U8) (x) (m : x ∈ table) (e : x.head? = some (n.val : ℤ)) : ∃ r, IsRow r ∧ r.form = glaze_joined.form.Form.PLAIN ∧ r.core.number.val = n.val := by
      obtain ⟨o, -, h1, h2⟩ := spec_imp_exists (rowsHold.1 n glaze_joined.form.Form.PLAIN)
      cases o with
      | none => exact (h2.1 rfl (x, [0, 0]) (List.mem_append_left _ (List.mem_map.2 ⟨x, m, rfl⟩)) e
          ⟨by unfold Known; simp [show glaze_joined.form.Form.PLAIN.kind.val = 1 from congrArg Prod.fst kind,
            show glaze_joined.form.Form.PLAIN.level.val = 192 from congrArg Prod.snd kind], fun h => absurd h (lt_irrefl (0 : ℤ))⟩).elim
      | some r => obtain ⟨a, b, c⟩ := h1 r rfl; exact ⟨r, a, c, by rw [b]⟩
    exact List.forall_mem_cons.2 ⟨one 201#u8 table[0]! (by decide +kernel) rfl, List.forall_mem_singleton.2 (one 211#u8 table[7]! (by decide +kernel) rfl)⟩
/-- The premises of Marks are met in the text, at 2 of 2 with a proof that fails. -/
theorem marked (O₀ : GlazeSamples.Prover.Fns) (x : O₀.Read) (Γ₀ : Setting) (p₀ : Pool) (σ₀ : Sess) (l₀ : Loaded) (checked : GlazeSamples.Check.Read) :
    ∃ (O : GlazeSamples.Prover.Fns) (y : O.Read) (Γ : Setting) (p : Pool) (σ : Sess) (l : Loaded) (failed : List Bool) (r : _),
      p.run.place < p.run.size ∧ Γ.T ≤ p.run.size ∧ σ.pairs.set = p.run.ask.set ∧ σ.pairs.place = p.run.place ∧
      p.verdicts O l (verified p.run.place p.run.size Γ.T) [y] = some failed ∧ Check.test σ l checked failed = .ok r ∧
      ((verified p.run.place p.run.size Γ.T).zip [y])[0]? = some (1, y) ∧ O.fails y p.run.party 0 (l.partner p.run.ask.set[1]!) = some true := by
  let σ : Sess := { σ₀ with pairs := { σ₀.pairs with set := [0, 1], place := 0 }, load := 0 }
  let l : Loaded := { l₀ with owed := false, marks := 0, load := 0, store := { l₀.store with n := 2 } }
  have a : σ.admitted l = .ok () := by simp [Sess.admitted, GlazeSamples.Loaded.admits, need, σ, l]
  obtain ⟨r, hr⟩ : ∃ r, Check.test σ l checked [true] = .ok r := by
    simp only [Check.test, a, need, if_pos (show [true].length = σ.partners.length from rfl)]; exact ⟨_, rfl⟩
  exact ⟨{ O₀ with fails := fun _ _ _ _ => some true }, x, { Γ₀ with T := 2 }, { p₀ with run := { p₀.run with place := 0, ask := { p₀.run.ask with set := [0, 1] } } },
    σ, l, [true], r, by simp [Pool.Run.size], by simp [Pool.Run.size], rfl, rfl, rfl, hr, rfl, rfl⟩
end Refine.GlazeLevers.Sign
