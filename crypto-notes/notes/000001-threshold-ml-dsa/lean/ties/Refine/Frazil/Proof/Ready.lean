import Refine.Frazil.Statement.Ready
import Refine.Frazil.Proof.Round
import Refine.Frazil.Proof.Honest
import Fips204.Main
/-! # Before and after an honest list -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Desk
open Refine.Frazil.Proof.Lists (pure_some pure_ok must_ok must_error drawn_some drawn_ok throw_some)
open Common (Bytes Vec)
open seed_engine (Abort)
open Refine.SeedEngine.Large (P Fp unpackP pointP)
open Fips204 (ml65 real ofVec)

theorem mapM_forall₂ {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → List.Forall₂ (fun a b => f a = some b) l r
  | [], r, e => by cases e; exact .nil
  | x :: l, r, e => by
    rw [List.mapM_cons] at e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨y, e1, r', e2, rfl⟩ := e
    exact .cons e1 (mapM_forall₂ e2)
theorem resumes_holds : Resumes := by
  intro g b S μ out b' task suits e
  unfold Board.resume at e
  split at e
  swap
  · cases e
  rename_i S' μ' t _
  cases task.symm.trans t
  dsimp only at e
  split at e
  · cases e
  rename_i coin hc
  split at e
  · cases e
  rename_i digests hd
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨c1, c2⟩ := Option.filter_eq_some_iff.1 hc
  refine ⟨coin, _, digests, by rw [← e2], lt_of_lt_of_le suits.2.1 (by simpa using c2), (List.length_take_le ..).trans suits.2.2.2.1,
    by rw [← e2]; rfl, by rw [← e2]; rfl, by rw [← e2]; rfl, fun j hj => by
      rw [← e2]
      simp only [Board.send, Board.taken, afterPaying, getElem!_def, List.getElem?_mapIdx, (mem_members.1 hj).2, if_true]
      cases b.owed[j]? <;> simp [unpaid, default],
    (Next.list.inj (Except.ok.inj e1)).symm,
    (mapM_forall₂ hd).imp fun x y h => ?_, List.mem_of_mem_head? c1, fun x hx => ?_⟩
  · obtain ⟨k, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, k, e, rfl⟩
  · have hx := List.mem_of_mem_take hx
    refine ⟨(List.of_mem_zip hx).1, ?_⟩
    split <;> rename_i c
    · rw [if_pos c] at hx; exact (List.of_mem_zip hx).2
    · rw [if_neg c] at hx
      obtain ⟨n, _, rfl⟩ := List.getElem_of_mem hx
      simp

/-- The keys that the walk reads depend on the sums alone. -/
theorem read_exists (g : key.Group) (x : Ident) (T : Garbled) (sums : ℕ → Option (ℕ × List (List ℕ))) (Q : ℕ → List Bytes × List Bytes → Prop)
    (h : ∀ terms w, sumTerms g.profile terms = sums w → ∃ y, openKeys g x T terms = some (some y) ∧ Q w y) :
    ∃ read : ℕ → List Bytes × List Bytes, ∀ terms w, sumTerms g.profile terms = sums w → openKeys g x T terms = some (some (read w)) ∧ Q w (read w) := by
  have fixed : ∀ w, ∃ y, ∀ terms, sumTerms g.profile terms = sums w → openKeys g x T terms = some (some y) ∧ Q w y := fun w => by
    by_cases c : ∃ t, sumTerms g.profile t = sums w
    · obtain ⟨t, c⟩ := c
      obtain ⟨y, e, q⟩ := h t w c
      exact ⟨y, fun terms k => ⟨by rw [← e, openKeys, openKeys, k, c], q⟩⟩
    · exact ⟨([], []), fun terms k => absurd ⟨terms, k⟩ c⟩
  choose read hr using fixed
  exact ⟨read, fun terms w => hr w terms⟩
theorem sharesM_of {m d S S' n l : ℕ} [NeZero m] {y : ℕ → ℕ} (v : ℕ → ZMod m) (hl : l < n) (sub : members S ⊆ members S')
    (h : SharesN (pointM m) 0 d S' y (v l)) : SharesM m d S y ((List.range n).map fun i => (v i).val)[l]! :=
  (h.subset sub).congr (fun _ _ => rfl) (by simp [hl])

theorem sharesM_cast {m m' d S v : ℕ} {y : ℕ → ℕ} (e : m = m') (h : SharesM m' d S y v) : SharesM m d S y v := e ▸ h

theorem supplies_holds : Supplies := by
  intro x m i rid o L shown B made rid' o' L' shown' B' made' γ y γ' z held β fresh p k G all all' hS pos hy hz fit kept bits form
  have row := all.row.1
  have sz := row.sizes
  have : NeZero (m₀ p) := ⟨by have := m₀_le p; omega⟩
  have : NeZero (M₀ p) := ⟨by have := M₀_le p; omega⟩
  have lt : ∀ j ∈ members x.S, j < p.n.val := fun j => member_lt hS
  have sub : members x.S ⊆ members (everyone p) := fun j hj => by
    rw [mem_members, everyone, Nat.testBit_two_pow_sub_one]; have := lt j hj; simp; omega
  have order : ∀ j < p.n.val, (made j).order = o ∧ (made' j).order = o' := fun j hj =>
    ⟨let ⟨a, _, _, _, _, e⟩ := all.each j hj; e.names.1.trans a, let ⟨a, _, _, _, _, e⟩ := all'.each j hj; e.names.1.trans a⟩
  have some {α : Type} {l : ℕ → List α} {n : ℕ} (h : ∀ j < p.n.val, n < (l j).length) : ∃ f : ℕ → α, ∀ j < p.n.val, (l j)[n]? = some (f j) :=
    ⟨fun j => if c : j < p.n.val then (l j)[n]'(h j c) else (l 0)[n]'(h 0 (by omega)), fun j hj => by simp [hj]⟩
  obtain ⟨X, hX⟩ := some (l := fun j => (made j).nonces.val) (n := y) fun j hj => by rw [(fit j hj).1.nonces.1, (order j hj).1]; exact hy
  obtain ⟨Z, hZ⟩ := some (l := fun j => (made j).attempts.val) (n := y) fun j hj => by rw [(fit j hj).1.attempts.1, (order j hj).1]; exact hy
  obtain ⟨K, hK⟩ := some (l := fun j => (made' j).kits.val) (n := z) fun j hj => by rw [(fit j hj).2.1.kits.1, (order j hj).2]; exact hz
  have slot : ∀ n, n % p.slots.val < p.slots.val ∧ n % p.slots.val ≤ n := fun n => ⟨Nat.mod_lt _ (by omega), Nat.mod_le _ _⟩
  obtain ⟨m1, m2, -⟩ := madeShared_holds _ _ _ _ _ _ _ _ _ _ all
  obtain ⟨-, ⟨μ, μ1, μ2⟩, u, two⟩ := m1 y X Z fun j hj => ⟨hX j hj, hZ j hj⟩
  have u := u _ (List.getElem?_eq_getElem (show y % p.slots.val < _ by rw [all.row.2.2.2.slots.1]; have := slot y; omega))
  have mask := ((madeShared_holds _ _ _ _ _ _ _ _ _ _ all').2.2 z K hK _
    (List.getElem?_eq_getElem (show z % p.slots.val < _ by rw [all'.row.2.2.2.slots.2.1]; have := slot z; omega))).1
  have each : ∀ j ∈ members x.S, ∃ a : stock.Ready, ((m j).attempt (γ, y)).map (fun h => (h.1, h.2.turn.val, nats h.2.steps.val.val)) =
      Option.some (a, o.turn.val, nats (made j).steps.val) ∧ IsDigits a.w.val held.w ∧ a.data = Z j ∧
      if Three p then a.kit = none else a.kit = (made j).kits.val[y]?.map ({ · with bits := .new U8 }) ∧ asKeys a.keys.val = (G j).keys[y]! := fun j hj => by
    obtain ⟨h, st, a, ea, a', e1, e2, e3, e4, e5⟩ := kept j hj
    obtain ⟨a₀, q1, q2, -, -, -, q3⟩ := st.attempts.2 y _ (hZ j (lt j hj))
    cases ea.symm.trans q1
    rw [(fit j (lt j hj)).2.2.1] at e1
    refine ⟨a'.1, by rw [Option.mem_def.1 e1, Option.map_some, e3, e4, st.names.2.2.1, st.names.2.2.2, (order j (lt j hj)).1], e5, by rw [e2]; exact q2, ?_⟩
    rw [e2]; split <;> rename_i c
    · rw [if_pos c] at q3; exact q3.1
    · rwa [if_neg c] at q3
  have : Nonempty stock.Ready := ⟨⟨Z 0, none, Array.repeat _ (Array.repeat _ 0#u8), .new _, Array.repeat _ 0#u8, .Free⟩⟩
  choose! a a1 a2 a3 a4 using each
  by_cases c : Three p
  · rw [if_pos c] at form
    obtain ⟨t1, t2, t3⟩ := form
    choose! Γ hΓ using t3
    have m0 : m₀ p = P := if_pos c
    refine ⟨⟨held, (List.range 256).map fun l => (_ : ZMod (m₀ p)).val, (List.range 128).map fun l => (Γ l).val, (_ : ZMod (m₀ p)).val,
      fun l => mu (ofBatch x.aes x.all rid) p _ l, β, rid',
      z % p.slots.val, o.turn.val, fun _ => [], fun _ => [], fun _ => ([], [])⟩, rfl, rfl, fun _ => rfl, a, K, fun j => nats (made j).steps.val, μ,
      fun j hj => ⟨by rw [pos]; exact a1 j hj, a2 j hj, by rw [a3 j hj]; exact μ2 j (lt j hj)⟩,
      fun l hl => (sharesM_of _ hl sub (u l hl)).congr (fun j hj => by beta_reduce; rw [a3 j hj]) rfl, fun l hl => ?_,
      (mask.subset sub).congr (fun _ _ => rfl) (ZMod.natCast_zmod_val _).symm, fun l => (μ1 l).subset sub, ?_⟩
    · exact sharesM_cast m0 <| (sharesM_of Γ hl (fun _ h => h) (hΓ l hl)).congr (fun j _ => by simp only [if_pos (show Three x.p from c)]) rfl
    · rw [if_pos c]
      refine ⟨t1, (slot z).1, fun j hj => ⟨by have := a4 j hj; rwa [if_pos c] at this, ?_, ?_⟩,
        fun n hn => ((bits n hn).subset sub).congr (fun j hj => by simp only [hK j (lt j hj), Option.map_some, Option.getD_some]; rfl) rfl⟩
      · obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 (hK j (lt j hj))
        rw [← e]; exact ((fit j (lt j hj)).2.1.kits.2 z h).2
      · obtain ⟨t, e1, e2, e3⟩ := t2 j hj
        rw [pos, Option.mem_def.1 e1, Option.map_some, e3, (fit j (lt j hj)).2.2.2, Option.some.inj ((hK j (lt j hj)).symm.trans e2)]
  · rw [if_neg c] at form
    obtain ⟨rfl, rfl, parts, T, keep, t1, t2⟩ := form
    have m0 : m₀ p = M₀ p := if_neg c
    obtain ⟨γs, labels⟩ := two c
    have γs := γs _ (List.getElem?_eq_getElem (show z < _ by rw [all.row.2.2.2.slots.2.2, ifTwo, if_neg c]; exact hy))
    obtain ⟨Γ, γs⟩ : ∃ Γ : ℕ → ZMod (M₀ p), ∀ l < 128, SharesN (pointM (M₀ p)) 0 p.f.val (everyone p) (fun j => (nats (Z j).gamma.val)[l]!) (Γ l) := ⟨_, γs⟩
    let R := rising (garblers p o.turn.val z)
    have inR : ∀ n ≤ p.f.val, R[n]! < p.n.val := fun n hn => by
      have l : R.length = _ := (length_garblers row.toLoose o.turn.val z).1
      rw [getElem!_pos R n (by omega)]
      exact rising_lt (garblers_lt row.toLoose ..) (List.getElem_mem _)
    obtain ⟨read, walk⟩ := read_exists x.g (γ, z) T _ _ (walks_holds.2 x.aes x.g x.all k rid γ o.turn.val z G parts T β ⟨row, c⟩ all.row.2.1 all.keys keep
      (fun j hj => ⟨(t2 j hj).1, (t2 j hj).2.1, rfl, rfl, (fit j hj).2.2.1, by show (made' j).order.turn.val = _; rw [(order j hj).1], (fit j hj).1,
        by show z < (made' j).order.attempts.val; rw [(order j hj).1]; exact hy, (t2 j hj).2.2⟩) bits).2
    refine ⟨⟨held, (List.range 256).map fun l => (_ : ZMod (m₀ p)).val, (List.range 128).map fun l => (Γ l).val, (_ : ZMod (m₀ p)).val,
      fun l => mu (ofBatch x.aes x.all rid) p _ l, β, rid',
      0, o.turn.val, fun n => ((made' R[n]!).nonces.val[z]?.map (nats ·.own.val)).getD [], fun n => nats (made' R[n]!).own_step.val, read⟩, rfl, rfl, fun _ => rfl,
      a, fun j => { K j with bits := .new U8 }, fun j => nats (made' j).steps.val, μ,
      fun j hj => ⟨by rw [pos]; exact a1 j hj, a2 j hj, by rw [a3 j hj]; exact μ2 j (lt j hj)⟩,
      fun l hl => (sharesM_of _ hl sub (u l hl)).congr (fun j hj => by beta_reduce; rw [a3 j hj]) rfl, fun l hl => ?_,
      (mask.subset sub).congr (fun _ _ => rfl) (ZMod.natCast_zmod_val _).symm, fun l => (μ1 l).subset sub, ?_⟩
    · exact sharesM_cast m0 <| (sharesM_of _ hl sub (γs l hl)).congr (fun j hj => by simp only [if_neg (show ¬ Three x.p from c), a3 j hj]) rfl
    · rw [if_neg c, pos]
      have a4 := fun j hj => (if_neg c).mp (a4 j hj)
      refine ⟨fun j hj => by rw [(a4 j hj).1, hK j (lt j hj)]; rfl, fun n hn l hl => ⟨?_, ?_⟩, T, t1, fun terms w e => ⟨(walk terms w e).1, fun j hj => ?_⟩⟩
      · obtain ⟨q1, q2⟩ := labels n hn l hl
        refine (q1.subset sub).congr (fun j hj => by beta_reduce; rw [a3 j hj]) (q2.symm.trans ?_)
        simp only [hX _ (inR n hn), Option.map_some, Option.getD_some]; rfl
      · obtain ⟨q1, q2⟩ := m2 c _ (inR n hn) l hl
        exact (q1.subset sub).congr (fun _ _ => rfl) q2.symm
      · have keys : (G j).keys[z]! = [(G j).key z 0, (G j).key z 1] := by
          have : z < (G j).made.order.attempts.val := by show z < (made' j).order.attempts.val; rw [(order j (lt j hj)).1]; exact hy
          simp [Garbling.keys, this]
        have e := (a4 j hj).2.trans keys
        have len : (a j).keys.val.length = 2 := by simp
        have k := (walk terms w ‹_›).2
        show (if β (arcOf x.g.profile (endOf x.g.profile w)) = true then (read w).2 else (read w).1)[j]! =
          bytes ((a j).keys.val[(β (arcOf x.g.profile (endOf x.g.profile w))).toNat]!).val
        rw [k]
        have hj : j < x.g.profile.n.val := lt j hj
        match hk : (a j).keys.val, len with
        | [k₀, k₁], _ =>
          rw [hk] at e
          simp only [asKeys, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
          cases β (arcOf x.g.profile (endOf x.g.profile w)) <;> simp [hj, e.1, e.2]

theorem cells_encode (w : Vec 6 (ZMod 16)) : Fips204.w1Encode ml65 (ofVec fun i => ((w i).val : ℤ)) = Common.w1Encode w := by
  have f : (q - 1) / (2 * ml65.gamma2) - 1 = 15 := rfl
  have f4 : Fips204.bitlen 15 = 4 := Fips204.bitlens.2.2.2.2.2.2.2.2.2.1
  rw [Fips204.w1Encode, f, Common.w1Encode_form, ← Fips204.flatMap_bitPack 4 _ fun _ => ZMod.val_lt _, ofVec, Vector.toList_ofFn, List.ofFn_eq_map,
    List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  rw [Fips204.simpleBitPack_eq _ _ fun j => by
    rw [f4]; simp only [Fin.getElem_fin, Vector.getElem_ofFn, Int.toNat_natCast]; exact ZMod.val_lt _, f4]
  exact congrArg _ (funext fun j => by simp only [Fin.getElem_fin, Vector.getElem_ofFn, Int.toNat_natCast]; rfl)
theorem filter_all {α : Type} {q : α → Bool} : ∀ {o : Option α}, (∀ a, o = some a → q a = true) → o.filter q = o
  | none, _ => rfl
  | some a, h => by rw [Option.filter_some, if_pos (h a rfl)]
theorem chosen_hash {A μ w s y} (e : chosen A μ w s = some y) : y.pick.ct = real.h (μ ++ Common.w1Encode y.w₁) 48 := by
  obtain ⟨x, ex, e1⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨j, -, e2⟩ := Option.map_eq_some_iff.1 ex
  rw [← Fips204.take_out (X := real) _ (by norm_num), ← e1, ← e2, show real.out = H from rfl]
  simp only [Moulin.hashPoint]
theorem assembles_holds : Assembles := by
  intro g μ w s y z fit e v w₁
  have same : signature g μ z y = Fips204.assemble ml65 real Mldsa.used (bytes g.pk.val) y.pick.ct v w₁ := filter_all fun sig h =>
    decide_eq_true (Fips204.assembleSound ml65 (.inr (.inl rfl)) _ _ _ μ _ _ _ sig (by rw [bytes_length, fit.pk.1]; rfl)
      (by rw [cells_encode]; exact chosen_hash e) h)
  have ball : y.pick.c = Common.sampleInBall (real.out y.pick.ct) := by
    obtain ⟨x, ex, e1⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨j, -, e2⟩ := Option.map_eq_some_iff.1 ex
    rw [← e1, ← e2, show real.out = H from rfl]
  refine ⟨same, fun e c hc => ⟨ball.trans (Fips204.ball_out (by decide) hc), fun short gap near few => ?_⟩⟩
  rw [same, fit.pk.2]
  refine Fips204.assembleSucceeds ml65 (.inr (.inl rfl)) _ _ _ _ _ _ w₁ c v e (by simp [rho, fit.pk.1]) (fun a b => ?_) fit.matrix.1 hc (fun a b => ?_)
    short gap near few
  · have := Fips204.power2Round_spec (tOf g)[a][b]
    simp only [Fin.getElem_fin, Vector.getElem_map] at this ⊢
    omega
  · simp only [w₁, ofVec, Fin.getElem_fin, Vector.getElem_ofFn, show ((Fips204.q - 1) / (2 * ml65.gamma2) : ℕ) = 16 from rfl]
    generalize y.w₁ _ = u
    have := ZMod.val_lt u
    omega

end Refine.Frazil.Honest
