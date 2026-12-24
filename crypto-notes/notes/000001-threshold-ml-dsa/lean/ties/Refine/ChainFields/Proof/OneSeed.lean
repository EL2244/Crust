import Refine.ChainFields.Statement.OneSeed
import Refine.ChainFields.Proof.Reaches
import Refine.ChainFields.Proof.Sides
import Refine.ChainFields.Proof.Twins
import Refine.Seed.Proof.Bridge.Games
/-! # One seed and one leader: the proofs -/
namespace Refine.ChainFields
open Aeneas Aeneas.Std Aeneas.Std.WP chain_fields Spec Classical
open Refine.Seed Refine.Seed.Bridge

theorem seed_inj {a b : Array U8 32#usize} (h : key a = key b) : a = b := by
  have la : a.val.length = 32 := a.property
  have lb : b.val.length = 32 := b.property
  refine Aeneas.Std.Array.ext _ _ (List.ext_getElem (la.trans lb.symm) fun i h1 h2 => ?_)
  have := Rust.byte_injective (congrFun h ⟨i, la ▸ h1⟩)
  rwa [getElem!_pos a.val i h1, getElem!_pos b.val i h2] at this

open _root_.Seed.Session _root_.Seed.Session.Real in
theorem two_seeds {st : varve.setup.Setup} {Pr G Col : Type} [Fintype Pr] {A : Kinds} {k : ℕ}
    {w : Frame (Session.model st) Pr A Key G Col k} {ct : A.Ct → List ℕ} {z : Draws w Dig Key} {σ : State w Dig}
    (h : TwoSeeds ct z σ) : OtherOpening ct z σ ∨ Twins z σ := by
  obtain ⟨X, O, t, x, x', epoch, members, view, c, c', fin, fin', ⟨⟨h, e, v, a⟩, ha⟩, ⟨⟨h', e', v', b⟩, hb⟩, ne⟩ := h
  by_contra no
  obtain ⟨no, one⟩ := not_or.1 no
  obtain ⟨r, D, o, s, -⟩ := genuine X ⟨⟨st⟩, x⟩ Pr G Col A k w ct z σ O t epoch members h e view c v fin no a ha
  obtain ⟨r', D', o', s', -⟩ := genuine X ⟨⟨st⟩, x'⟩ Pr G Col A k w ct z σ O t epoch members h' e' view c' v' fin' no b hb
  have er : r = r' := by by_contra hne; exact one ⟨r, r', D, D', hne, o.2.1.trans o'.2.1.symm, o.2.2, o'.2.2⟩
  subst er
  have eD : D = D' := Option.some.inj (o.2.2.symm.trans o'.2.2)
  subst eD
  have ev : v.1 = v'.1 := seed_inj (s.trans s'.symm)
  obtain ⟨_, _, -, _, -, _, _, y, -, -, -, e1, e2, -⟩ := reaches _ e view c v a
  obtain ⟨_, _, -, _, -, _, _, y', -, -, -, e1', e2', -⟩ := reaches _ e' view c' v' b
  exact ne (by rw [e2, e2', ← e1, ← e1', ev])

open _root_.Seed.Session _root_.Seed.Session.Real in
theorem oneSeed : OneSeed := by
  intro st hs Pr G Col L Sd Cn EK DK Ct k _ _ _ _ _ _ _ _ _ _ _ w kem ct N B ε η γ hl hc hok hsp hN hP hC real 𝒜 q c n l
    h1 h2 h3 h4
  have a := (Bridge.Proof.bounds st hs Pr G Col L Sd Cn EK DK Ct k w kem ct N B ε η γ hl hc hok hsp hN hP hC real 𝒜 q c n l
    h1 h2 h3 h4).1
  have b := twins_kem (Y := Key) (Dg := Dig) (real := real) hok hsp hN (Bridge.Proof.Play.card_le_any hP)
    (Bridge.Proof.Play.card_le_any hC) 𝒜 h1
    (Bridge.Proof.Play.calls_congr h2 fun x => by rcases x with x | _ | _ | _ | _ <;> (try cases x) <;> rfl)
  have u : kPlay real kem 𝒜 (fun _ _ z σ => TwoSeeds ct z σ) ≤ kPlay real kem 𝒜 (fun _ _ z σ => OtherOpening ct z σ) +
      kPlay real kem 𝒜 (fun _ _ z σ => Twins z σ) :=
    Bridge.Proof.Play.chance_or _ _ _ fun _ _ _ h => two_seeds h
  linarith

theorem oneLeader : OneLeader := fun _ _ _ _ _ _ => by simp only [votes.elect]

theorem arr_inj {a b : Array U8 32#usize} (h : Rust.bytes a.val = Rust.bytes b.val) : a = b :=
  Aeneas.Std.Array.ext _ _ (Rust.bytes_inj.1 h)

theorem bare [Ext] : Bare := by
  intro s S is epoch view c
  refine spec_mono (verify_spec is epoch view c) fun r hr => ?_
  unfold Side.verify at hr
  by_cases he : epoch.val = S.epoch
  swap
  · rw [if_pos he] at hr
    obtain rfl : r = none := by simpa using hr
    have : epoch ≠ s.epoch := fun z => he (by rw [z, is.1])
    simp [this]
  have ee : epoch = s.epoch := UScalar.eq_of_val_eq (he.trans is.1)
  rw [if_neg (not_not.2 he)] at hr
  refine ⟨fun _ => ee, fun ns => ?_, fun ns o ho => ?_⟩
  · cases ht : S.table view.val with
    | none =>
      simp only [ht, ns, false_or] at hr
      split_ifs at hr with hc
      · rcases r with _ | _ | _ <;> simp_all
      · rcases r with _ | _ | _ <;> simp_all
    | some A =>
      simp only [ht] at hr
      refine ⟨fun z => ?_, fun z => by simp at z⟩
      subst z
      split_ifs at hr
      · obtain ⟨v, -, hv⟩ := Option.bind_eq_some_iff.1 hr.symm
        split_ifs at hv; simp at hv
      · simp at hr
  · obtain rfl : r = some o := ho
    cases ht : S.table view.val with
    | none =>
      simp only [ht, ns, false_or] at hr
      split_ifs at hr with hc
      · have h1 : (toCert c).seed = none := by rw [hc]
        cases o with
        | none => simpa [toCert] using h1
        | some v => simp at hr
      · simp at hr
    | some A =>
      simp only [ht] at hr
      split_ifs at hr
      · obtain ⟨v, -, hv⟩ := Option.bind_eq_some_iff.1 hr.symm
        split_ifs at hv with hs
        cases o with
        | none => simp at hv
        | some x =>
          have hx : v = toValue x := by simpa using hv
          obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 (show c.seed.map (Rust.bytes ·.val) = some v.1 from hs.1)
          rw [hy, arr_inj (a := y) (b := x.1) (e.trans (by rw [hx]; rfl))]; rfl
      · simp at hr

theorem releases (w : Words64) [Ext] : Releases := by
  intro s S is size voter own epoch view ow
  refine spec_mono (sign_spec w is size voter own epoch view ow) fun r hr b hb => ?_
  rw [hr] at hb
  unfold Side.sign at hb
  split_ifs at hb with he
  · refine ⟨UScalar.eq_of_val_eq (he.trans is.1), _, hb, ?_⟩
    cases S.table view.val with
    | none => simp
    | some A => cases own view.val <;> simp
  · simp at hb

end Refine.ChainFields
