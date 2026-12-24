import Refine.ChainFields.Witness
import Refine.Seed.Proof.Bridge.Held
/-! # The premises of Genuine can be met

The state of the game is made by hand, with pads and values of zero. No state that a play reaches is shown. -/
noncomputable section
namespace Refine.ChainFields
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_fields Spec Classical
open Common (Bytes)

attribute [local irreducible] Refine.Seed.Session.rising
open Refine.Seed Refine.Seed.Bridge Refine.Seed.Witness _root_.Seed.Session _root_.Seed.Session.Real in
/-- The premises of Genuine are met together, on a state made by hand in which all pads and values are zero. -/
theorem genuine_met (w64 : Words64) (K : varve_keys.Ext) (st : varve.setup.Setup) (hs : SetupOk st) {Pr G Col : Type} [Fintype Pr] {A k}
    (w : Frame (Session.model st) Pr A Key G Col k) (hl : w.base.low = Session.low) (ct : A.Ct → List ℕ)
    (inj : Function.Injective ct) (hb : ∀ c, ∀ y ∈ ct c, y < 256) (hc : ∀ c, (ct c).length ≤ 1568)
    (z₀ : Draws w Dig Key) (d : Dealing (F := F) (τ w Dig)) :
    ∃ (X : Ext) (x : varve.table.Table) (z : Draws w Dig Key) (σ : State w Dig), ∃ O t c v h,
      Final O ct z σ X.toVarveKeys.toExt t x ∧ ¬OtherOpening ct z σ ∧
      votes.Side.verify ⟨0#u64, st.n, .Table ⟨⟨⟨st⟩, x⟩⟩ h⟩ 0#u64 1#u64 c = ok (some (some v)) ∧ ∀ a, a ∈ σ.asked := by
  have w' : Usize.max = 2 ^ 64 - 1 := w64
  have n4 : 4 ≤ st.n.val := hs.1
  have n128 : st.n.val ≤ 128 := hs.2.1
  let z : Draws w Dig Key := { z₀ with pad := fun _ _ _ _ _ => 0 }
  let D : Record w Dig := (fun _ => some d, fun _ => none)
  let r : w.τ.Run := ((), fun _ => none)
  obtain ⟨all, hall⟩ : ∃ all : Finset (Dig × Session.Rows st × F × F × Key), ∀ a, a ∈ all :=
    ⟨(Set.toFinite Set.univ).toFinset, fun a => (Set.Finite.mem_toFinset _).2 (Set.mem_univ a)⟩
  let σ₀ : State w Dig := { record := fun _ => some D, asked := all }
  let t : Tab w Dig := trueTable z σ₀ r D
  let σ : State w Dig := { σ₀ with fixed := [(t, true)] }
  have tr : ∀ (s : State w Dig) i x, truth s r D i x = 0 := fun s i x => by
    have : family s r i d = fun _ => 0 := by
      funext l; simp [family, fitted, heldAt, r]
    simp [truth, D, this, at']
  have col : ∀ (s : State w Dig) j x, Real.column s r D j x = 0 := fun s j x => by simp [Real.column, tr, _root_.Seed.through]
  have val : ∀ (s : State w Dig) v j, value s r D v j = 0 := fun s v j => by simp [value, col]
  have ent : ∀ v j h, t.entry v j h = 0 := fun v j h => by
    simp [t, trueTable, val, tr, col, tag, D]
    split_ifs <;> rfl
  have coin : t.coin = 0 := by simp [t, trueTable, tr]
  have same : trueTable z σ r D = t := rfl
  have dl : t.dealers = (Session.model st).committee () := Finset.filter_true_of_mem fun _ _ => rfl
  have ls : t.listed = ∅ := Finset.filter_false_of_mem fun _ _ => by simp [D]
  have ot : Session.others (down ct t) = ∅ := by
    show _ \ t.dealers = ∅
    rw [dl, Finset.sdiff_self]
  have ht : Formed (down ct t) := by
    refine ⟨dl.le, by show t.listed ⊆ _; simp [ls], ?_, by rw [if_pos ot]; show t.listed.card = 0; simp [ls],
      fun v j _ => congrArg Prod.fst (ent v j 0), fun j hj => by simp [ot] at hj⟩
    show _ ≤ t.dealers.card
    rw [dl]
    rw [Session.Proof.card_committee n128]; have := hs.2.2.2.1; omega
  obtain ⟨X, O, x, id, fin, -⟩ := Bridge.Proof.held st hs Pr G Col A k w ct z σ t ⟨0, by decide⟩ inj hb List.mem_cons_self ht
  have no : ¬OtherOpening ct z σ := fun o => by
    rcases (Bridge.Proof.events st hs Pr G Col A k w ct z σ hl hc).1 o with ⟨t', m, v, sg, J, ks, -, -, -, ne⟩ | ⟨t', m, ne⟩
    · obtain rfl : t' = t := by simpa [σ] using m
      refine ne ⟨r, D, ⟨rfl, rfl, rfl⟩, ?_⟩
      rw [val]
      simp [Table.opened, Table.read, ent, z, _root_.Seed.through]
    · obtain rfl : t' = t := by simpa [σ] using m
      exact ne ⟨r, D, ⟨rfl, rfl, rfl⟩, rfl⟩
  let E := withCodec { K with toExt := X }
  let p : votes.Prepared := ⟨⟨st⟩, x⟩
  have hx := fin.2.2.2.1
  obtain ⟨hA, sd, row, made', -⟩ := tables w64 E O p (down ct t) fin.1 hs ht hx fin.2.2.2.2
  obtain ⟨_, -, hh', rfl, hH'⟩ := spec_imp_exists made'
  generalize eA : answers O (down ct t) p.table.head = B at hA sd
  obtain ⟨n, hn⟩ : ∃ n, st.n.val = n := ⟨_, rfl⟩
  let s : votes.Side := ⟨0#u64, st.n, .Table ⟨p⟩ hh'⟩
  let S : Side := ⟨0, n, .table B⟩
  have An : B.n = n := hA.1.trans hn
  have is : Is s S := ⟨rfl, hn.symm, by show 1 ≤ n; omega, by show n ≤ 1024; omega, B, rfl, hA, An, hH'⟩
  obtain ⟨-, -, vf, asm⟩ := sides w64 s S is
  have tb : S.table 1 = some B := by
    obtain ⟨o, e, ho, -⟩ := spec_imp_exists (hA.2.2.2.2.2 1#u64)
    obtain rfl : o = some 0#usize := by simpa [row] using e.symm
    simp [S, Side.table, show B.seeded 1 = true from ho.symm]
  have each : ∀ i : Fin n, ∃ b : alloc.vec.Vec U8, b.length = 40 ∧ S.Passes 0 1 i.val (Rust.bytes b.val) := fun i => by
    have jv : (u16 (i.val + 1)).val = i.val + 1 := val_u16 (by omega)
    have pj := Bridge.Proof.Play.party_mem hs (j := u16 (i.val + 1)) (by omega) (by omega)
    have deals : pt (u16 (i.val + 1)) ∈ (down ct t).dealers := dl ▸ pj
    have deals' : pt (u16 (i.val + 1)) ∈ t.dealers := deals
    obtain ⟨l, fl, sh⟩ := (Bridge.Proof.fields O st _ x (rowAt st 1) (u16 (i.val + 1)) (fun _ => 0) hs ht hx (by omega)).2 pj
      ⟨{0}, (Bridge.Proof.Play.passes_down fin.2.1).2 ⟨by simp [Table.places, deals'], by simp [deals'], fun h _ => by
        simp [ent, coin, z, tag]⟩⟩
    have kl : l = Session.keyBytes 0 := by
      have := fl; rw [Bridge.fieldOf, if_pos deals] at this; exact (Option.some.inj this).symm
    have len : (l.map (Fin.ofNat 256)).length = 32 := by simp [kl, Session.keyBytes]
    have fd : ∃ b, field 40 1 (l.map (Fin.ofNat 256)) = some b := ⟨_, if_pos (by omega)⟩
    obtain ⟨b, fd⟩ := fd
    obtain ⟨l40, -, -, pass⟩ := signed.1 40 1 _ b (by omega) fd
    have vb : (vecOf b).val = Rust.unbytes b := vecOf_val (by omega)
    refine ⟨vecOf b, by simp [alloc.vec.Vec.length, vb, l40], by rw [vb, Rust.bytes_unbytes]; exact (pass S B i.val tb i.isLt (by
      rw [len, Table.len, if_pos]
      rw [hA.2.2.2.2.1, show Rust.nats p.table.head.dealers.val = Session.numbers (down ct t).dealers from
        congrArg (·.2.2.1) hx.1]
      exact List.mem_map.2 ⟨pt (u16 (i.val + 1)), Session.Proof.mem_rising.2 deals, by
        rw [pt, fv, jv]; exact ZMod.val_cast_of_lt (by omega)⟩)).2 (by
      rw [← eA]
      refine sh _ ?_
      rw [kl]; exact nats_key _)⟩
  choose b hb using each
  let l : Slice (U32 × Option bytes.bytes.Bytes) :=
    .from (List.ofFn fun i : Fin n => (⟨BitVec.ofNat 32 i.val⟩, some (b i).slice)) (by simp; omega)
  have iv : ∀ i : Fin n, (⟨BitVec.ofNat 32 i.val⟩ : U32).val = i.val := fun i => Nat.mod_eq_of_lt (by have := i.isLt; omega)
  obtain ⟨c, e1, fits, e2, -⟩ := assembled S 1 (List.ofFn fun i : Fin n => (i.val, Rust.bytes (b i).val))
    (fun A' e => by cases e; exact ⟨sd, An⟩) (by show 1 ≤ n; omega)
    (by rw [List.map_ofFn]; exact List.nodup_ofFn.2 Fin.val_injective) (by simp [S, quorum])
    fun x hx => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx; exact (hb i).2
  obtain ⟨q, er, hr⟩ := spec_imp_exists (asm l fun x hx y hy => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 (by simpa [l] using hx)
    obtain rfl := Option.some.inj hy
    show 8 ≤ (b i).length
    have := (hb i).1; omega)
  have el : (l.val.map fun x => (x.1.val, x.2.map (Rust.bytes ·.val))) =
      (List.ofFn fun i : Fin n => (i.val, Rust.bytes (b i).val)).map fun x => (x.1, some x.2) := by
    simp only [l, Slice.from_val, List.map_ofFn, Function.comp_def, iv]; rfl
  rw [el, e1] at hr
  cases q with
  | Err e => cases hr
  | Ok y =>
    obtain ⟨c', view⟩ := y
    obtain ⟨rfl, hv⟩ := Prod.mk.inj (Except.ok.inj hr)
    obtain ⟨o, eo, ho⟩ := spec_imp_exists (vf s.epoch 1#u64 c')
    have e2' := e2
    obtain ⟨keys, x', hx', -⟩ := (verified S 1 B _ tb sd (by
      have : faults n ≤ 42 := by unfold faults; omega
      have : faults n * (16 + 32 * faults n) ≤ 42 * (16 + 32 * 42) := Nat.mul_le_mul this (by omega)
      have := fits.2.2.2
      unfold maxFields at this
      dsimp only [S] at this ⊢; omega) _).1 e2
    rw [show S.verify s.epoch.val (1#u64 : U64).val (toCert c') = _ from e2', hx'] at ho
    obtain ⟨y, rfl, hy⟩ := Option.map_eq_some_iff.1 ho
    obtain ⟨v, rfl, -⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨E, x, z, σ, O, t, c', v, hh', fin, no, eo, hall⟩

open Refine.Seed _root_.Seed.Session in
/-- A game whose objects hold nothing. -/
abbrev A0 : Kinds := { L := Unit, Sd := Unit, Cn := Unit, EK := Unit, DK := Unit, Ct := Unit }
open Refine.Seed _root_.Seed.Session in
def w0 (st : varve.setup.Setup) : Frame (Session.model st) Unit A0 Key Unit Unit 0 where
  attempt _ := ()
  point _ := 0
  seed _ := ()
  lasting _ := 0
  coins _ _ _ _ := ()
  base := { run := Prod.mk, part := id, id := fun r i d => (r, i, d), counted := Prod.mk
            fileId := fun c h x => (c, h, x), echoed := Prod.mk, slice := id, root := id
            kem := ⟨fun _ => ((), ()), fun _ _ => ((), 0), fun _ _ => 0⟩, longKey := fun _ => (), check := fun _ => 0
            streamed := fun _ _ _ => ∅, low := Session.low, decCoin := fun _ _ => none
            decShown := fun _ _ _ => none, decCol := fun _ _ _ => none, flat := fun _ _ => 0
            unflat := fun _ _ _ => 0 }
open Refine.Seed Refine.Seed.Bridge _root_.Seed.Session _root_.Seed.Session.Real in
/-- For each size of committee the premises of Genuine are met together. -/
theorem genuine_closed (w64 : Words64) (n : ℕ) (n4 : 4 ≤ n) (n128 : n ≤ 128) (pl) (hp : PlanOk pl) :
    ∃ st : varve.setup.Setup, st.n.val = n ∧
    ∃ (X : Ext) (x : varve.table.Table) (z : Draws (w0 st) Dig Key) (σ : State (w0 st) Dig), ∃ O t c v h,
      Final O (fun _ => []) z σ X.toVarveKeys.toExt t x ∧ ¬OtherOpening (fun _ => []) z σ ∧
      votes.Side.verify ⟨0#u64, st.n, .Table ⟨⟨⟨st⟩, x⟩⟩ h⟩ 0#u64 1#u64 c = ok (some (some v)) ∧ ∀ a, a ∈ σ.asked := by
  obtain ⟨X, p, id, -, hn, -, ⟨O, t, -, hs, -⟩, -⟩ := honest w64 n n4 n128 pl hp
  exact ⟨p.setup.val, hn, genuine_met w64 X.toVarveKeys _ hs (w0 _) rfl (fun _ => []) (fun _ _ _ => rfl) (by simp) (by simp)
    ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ _ _ => 0, fun _ _ _ _ _ => 0, fun _ _ _ _ => 0, fun _ _ _ => (),
      fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩ ⟨fun _ => 0, fun _ => 0⟩⟩

end Refine.ChainFields
