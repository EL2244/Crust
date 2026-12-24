import NistP.Small.Aeneas.Extra.Some
/-! # `Further` and the contract of the machine for public numbers refuse wrong stand-ins; what a false claim needs to pass -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase Dump Expect
variable {C : Curve} {K : Kit C} {run : Mach}
set_option maxRecDepth 100000

def asWords (l : List ℕ) : List U64 := l.map fun n => ⟨.ofNat 64 n⟩
/-- The constants, then the numbers x -/
def holding (D : Dump) (x : List ℕ) : List U64 := asWords (D.constants ++ x.flatMap (fun v => (List.range 10).map fun j => v / 2 ^ (64 * j) % 2 ^ 64) ++ .replicate (7534 - 10 * x.length) 0)
def holds (D : Dump) (x p : List ℕ) : Bool := (holding D x).length == 7704 && D.constants.isPrefixOf (nl (holding D x)) && ((holding D x)[119]!).val < 16 &&
  nl (asWords p) == p && p.length ≤ 2 ^ 20 && x.length ≤ 11 && (List.range x.length).all fun i => num (((holding D x).drop (10 * (17 + i))).take 9) == x.getD i 0

theorem held {D x p} (free) (h : holds D x p) : ∃ (m : machine.Memory) (q : Slice U64), Constant D m free ∧ p <+: nl q.val ∧ ∀ i < x.length, slotOf m (17 + i) = x.getD i 0 := by
  simp only [holds, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPrefixOf_iff_prefix, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨a, ⟨t, b⟩⟩, c⟩, d⟩, e⟩, l⟩, s⟩ := h
  have v := Std.Array.from_val (holding D x) (n := 7704#usize) a
  refine ⟨.from (holding D x) a, .from (asWords p) (by simp only [asWords, List.length_map]; scalar_tac), ⟨fun c h _ => ?_, Nat.div_eq_of_lt (v.symm ▸ c)⟩, by rw [Slice.from_val, d], fun i hi => ?_⟩
  · erw [v]; rw [← b, List.getElem?_append_left h]
  · rw [slot_eq _ (by omega)]; erw [v]; exact s i hi

theorem opened_refuses (t : K.D.has 6) (f : holds K.D [0, 1, 1, 0, 0, 0, 0, 0, C.gx, C.gy, 1] (K.D.programs.getD 21 [])) (R : Runs C K.D K.X run K.free 18) :
    (¬ ∀ p m t i out, run p m t i out = .div) ∧ ¬ ∀ p m t i out, run p m t i out = .ok (true, m, out) := by
  letI := Routines.none
  obtain ⟨m, q, hc, hp, s⟩ := held K.free f
  have s1 : slotOf m 18 = 1 := s 1 (by simp); have s2 : slotOf m 19 = 1 := s 2 (by simp); have s6 : slotOf m 23 = 0 := s 6 (by simp)
  have sx : slotOf m 25 = C.gx := s 8 (by simp); have sy : slotOf m 26 = C.gy := s 9 (by simp); have sz : slotOf m 27 = 1 := s 10 (by simp)
  let ι := laid [(11, [slotOf m 18]), (12, [slotOf m 19]), (16, [slotOf m 25]), (17, [slotOf m 26])] fun _ => [slotOf m 27]
  have one := C.n_prime.one_lt
  have S {v} (s : Says C K.D.consts ι 18 v) := (if_pos (c := K.D.consts.opens = true) t).mp s C.G _ _ ⟨_, _, rfl, rfl, sx ▸ C.gx_lt, sy ▸ C.gy_lt, by rw [sx, sy]; exact C.G_isAff⟩ (congrArg ([·]) sz) rfl rfl (s2 ▸ one) (s1 ▸ one) (by omega) (by omega)
  have M : Meets C K.D.consts ι 18 := fun s => by obtain ⟨_, _, _, _, _, _, z, -⟩ := S (s []); cases z
  have e : K.D.run 18 = { K.D.make 18 [.number 1, .number 2, .point 0, .point 1, .point 2] [.work 0, .work 1, .work 2, .point 0, .point 1, .point 2] none 0 0 0 false with
      keeps := ([Item.number 0] ++ Dump.both).flatMap K.D.cells } := by simp only [Dump.run, Dump.plain, t, if_true]; rfl
  have h := run_items (tb := .new _) (a := .new _) (b := .new _) (out := .new _) R e (by simpa [Dump.make, Dump.place, t] using hp) ι hc
    (by simp [ι, In, laid, List.lookup]) nofun (.inl rfl) (.inl rfl) rfl (.inl M) (zero_high (by decide)) (by simp) id (fun _ _ _ _ => rfl) fun _ => id
  refine ⟨fun d => (total _ .panic).2 (d .. ▸ h), fun d => ?_⟩
  rw [d, spec_ok] at h
  obtain ⟨_, ⟨_, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, rfl⟩, s⟩ := h.2.2.2.1 M
  obtain ⟨a, b, G, d, e, E, z, ⟨_, _, _, n, _⟩, _⟩ := S s
  have : slotOf m 23 = G.val := by simp [Slice.new_val, bl, shown] at z; exact z.2.2.2.1
  exact n ((ZMod.val_eq_zero G).1 (this.symm.trans s6))

/-- STATUS: the contract of the machine for public numbers refuses a stand-in that does not return or leaves the memory as it is. -/
theorem open_refuses (R : Runs P384 (kit384 65570 .Avx2384).D (kit384 65570 .Avx2384).X run (kit384 65570 .Avx2384).free 18) :
    (¬ ∀ p m t i out, run p m t i out = .div) ∧ ¬ ∀ p m t i out, run p m t i out = .ok (true, m, out) := opened_refuses (K := kit384 65570 .Avx2384) (by decide +kernel) (by decide +kernel) R

theorem further_refuses' (f : holds K.D [] (({ K.D with stride := 1 } : Dump).run 98).prog) (one : ∀ l u v, K.X.rep 0 l u → K.X.rep 0 l v → u = v) (o : Further C K.D K.X run K.free) :
    (¬ ∀ p m t i out, run p m t i out = .div) ∧ ¬ ∀ p m t a a' b out, run p m t (a, b) out = run p m t (a', b) out := by
  letI := Routines.none
  obtain ⟨m, q, hc, hp, -⟩ := held K.free f
  let K' : Kit C := { K with D := { K.D with stride := 1 } }
  have n := C.n_prime.one_lt
  have sz : 1 ≤ C.bytes := by have := C.bits_le; have := C.bits_large; omega
  have h (x : U8) (hx : x.val ≤ 1) : run q m (.new _) (.from (.replicate 8 x) (by scalar_tac), .new _) (.new _) ⦃ y => El K (cool y.2.1) 0 568 (x.val : ℕ) ⦄ := by
    generalize ea : Slice.from (.replicate 8 x) _ = a
    have v : a.val = .replicate 8 x := ea ▸ Slice.from_val ..
    have p (i) (hi : i < 8) : beNat ((part 1 (bl a.val) i).take C.bytes) = x.val := by
      rw [List.take_of_length_le (by simp [part]; omega), v]; interval_cases i <;> simp [part, bl, beNat, List.replicate]
    have S {v} (s : Says C K'.D.consts (fun _ => values (bl a.val)) 98 v) := s _ rfl (by rw [bl, List.length_map, ‹a.val = _›]; rfl) fun i hi => by show beNat ((part 1 _ i).take _) < _; rw [p i hi]; omega
    refine spec_mono (further_items (K := K') (o.digests 1 (by decide)) (bef := []) (aft := digested) (cmb := none) (ks := List.range (slot 17) ++ []) rfl (fun _ => values (bl a.val)) hp hc nofun (Nat.zero_le _) nofun
      (.inr ⟨show a.val.length = 8 * 1 by rw [v]; rfl, rfl⟩) (.inl rfl) rfl fun s => by cases S (s [])) ?_
    rintro y ⟨l0, -, -, w, ⟨u, _, rfl, hu, -⟩, s⟩
    have z := (List.cons.inj (S s)).2
    rw [List.eq_nil_of_length_eq_zero l0] at z
    have : u.val = beNat ((part 1 (bl a.val) 0).take C.bytes) % C.n := List.singleton_injective (List.cons.inj z).1
    rw [p 0 (by decide), Nat.mod_eq_of_lt (by omega)] at this
    rwa [← this, ZMod.natCast_zmod_val]
  refine ⟨fun d => (total _ .panic).2 (d .. ▸ h 0#u8 (by decide)), fun d => ?_⟩
  obtain ⟨y, e0, q0⟩ := spec_imp_exists (h 0#u8 (by decide))
  obtain ⟨z, e1, q1⟩ := spec_imp_exists (h 1#u8 (by decide))
  obtain rfl := Result.ok_injective (e0.symm.trans ((d ..).trans e1))
  simpa using one _ _ _ q0 q1

/-- STATUS: `Further` refuses a stand-in that does not return or ignores its first input, shown for one field. -/
theorem further_refuses (o : Further P521 (kit521 1 .Ifma521).D (kit521 1 .Ifma521).X run (kit521 1 .Ifma521).free) :
    (¬ ∀ p m t i out, run p m t i out = .div) ∧ ¬ ∀ p m t a a' b out, run p m t (a, b) out = run p m t (a', b) out :=
  further_refuses' (K := kit521 1 .Ifma521) (by decide +kernel) (fun _ _ _ a b => (And.right a).symm.trans (And.right b)) o

/-- STATUS: if check_claims passes, the random strings of each group, read as numbers below 2^128, meet the equation that `weighted_rare` bounds where the group has a false claim. -/
theorem passed_false {L room} {claims : List (curve.public.Claim L)} {random} (h : Checked C room claims random (.Ok ())) : ∀ j < (claims.length + 82) / 83,
    ∃ r : Fin (group claims j).length → Fin (2 ^ 128), (∀ i, ((group random j)[i.val]?).map (fun z => beNat (bl z.val)) = some (r i).val) ∧
      Weighted C (group claims j) fun i => if h : i < (group claims j).length then r ⟨i, h⟩ else 0 := by
  unfold Checked at h
  split at h <;> rename_i c; swap; · cases h
  intro j hj
  have l : (group random j).length = (group claims j).length := by simp [group, c.2]
  obtain ⟨A, R, f, s⟩ := h.2 rfl j hj
  refine ⟨fun i => ⟨beNat (bl ((group random j)[i.val]'(i.2.trans_eq l.symm)).val), by simpa [bl_length] using beNat_lt (bl ((group random j)[i.val]'(i.2.trans_eq l.symm)).val)⟩,
    fun i => by simp [l], A, R, f, Eq.trans (Finset.sum_congr rfl fun i _ => by simp [l]) s⟩

end NistP.Small.Aeneas
