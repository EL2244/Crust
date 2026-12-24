import RimeCapped.Keygen.Witness.FinishRun
/-! # The certification and Recover of an honest run -/
noncomputable section
namespace RimeCapped.Keygen.Finish
open Classical Finset Function Common Common.Hop Hops.Shell Hops.Shell.Four
attribute [local irreducible] piece
variable {ρ : Row} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ}
theorem xor_ne {x y : Bytes} (l : x ≠ []) (h : y.head? ≠ some 0) (n : y ≠ []) : xorBytes x y ≠ x := by
  rcases x with _ | ⟨a, x⟩; · exact (l rfl).elim
  rcases y with _ | ⟨b, y⟩; · exact (n rfl).elim
  intro e
  have e := congrArg Fin.val (List.cons.inj e).1
  simp only [Fin.ofNat, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) a.2 b.2)] at e
  have : a.val ^^^ (a.val ^^^ b.val) = 0 := by rw [e, Nat.xor_self]
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
  exact h (congrArg some (Fin.ext this))
namespace Rite
variable (d : Rite S W D) (i j : Party (setting S W))
def key : Key := d.g (.h (.pairKey (if j < i then d.give j i else d.give i j)))
def pub : Public (setting S W) := ⟨d.toss.1, d.toss.2, fun j => ((d.e₃ j).rootId, (d.e₃ j).pairIds, (d.e₃ j).sessionKey), d.im⟩
def vw₄ : Dig := viewOf d.g d.vw₃ 4 fun j => .four (d.e₄ j)
def gid : Dig := d.g (.h (.group d.pid d.vw₄ (d.g (.h (.publicValues d.pub)))))
def secret : Bytes := packed (d.root i :: (others i).map (d.key i)) ((held i).map fun C => (d.seedOf C, (d.N C).1.1))
def mac : Dig := d.g (.h (.mac (d.seed i) d.gid (number i) (d.secret i)))
def box : Box := (xorBytes (d.secret i) (B.bytes (d.g (.h (.box (d.seed i) (d.mac i))))), d.mac i)
def certified : Dig × Key := (d.g (.h (.certify d.gid (number i) (d.box i))), d.g (.h (.draw (d.run i) d.vw₄ .sig)))
theorem kept_eq : d.g (.h (.pairKey (d.kept i j))) = d.key i j ∨ j = i := by
  refine or_iff_not_imp_right.2 fun h => congrArg (fun y => d.g (.h (.pairKey y))) ?_
  rw [kept, taken, List.getElem?_map, below_eq]
  split
  · rfl
  · next l => rw [upper, map_at _ (mem_above.2 (lt_of_le_of_ne (not_lt.1 l) (Ne.symm h)))]; rfl
theorem secret_length : (d.secret i).length = secretSize i := by
  have := i.pos
  rw [secret, packed_length]; simp only [secretSize, secretLength, List.length_cons, List.length_map, others_length, if_true]; omega
theorem secret_fits : (d.secret i).length ≤ 33 * (setting S W).width := by
  have : 0 < ρ.T := i.pos
  have l : (held i).length ≤ (pieceSets (setting S W)).length := List.length_filter_le ..
  rw [secret_length]; simp only [secretSize, secretLength, if_true, Setting.width]; omega
theorem opened : xorBytes (d.box i).1 (B.bytes (d.g (.h (.box (d.seed i) (d.box i).2)))) = d.secret i :=
  xor_twice _ _ (by simpa [B.bytes] using d.secret_fits i)
theorem unbox_eq : eval d.g (unbox (d.seed i) d.gid (number i) (d.box i)).run = some (d.secret i) := by
  rw [eval_unbox, opened]; exact if_pos rfl
theorem load_eq (c : Clean d.g) : ∃ h, eval d.g (load d.pub i (d.secret i)).run = some h ∧ ∀ C ∈ held i, h.E C = (d.N C).2 := by
  have o := others_length i
  have p := i.pos
  have s₀ : (keys (d.secret i)).getD 0 0 = d.root i := keys_packed _ _ _ (by simp)
  have s₁ (j) (h : j ∈ others i) : (keys (d.secret i)).getD (1 + (others i).idxOf j) 0 = d.key i j := by
    have := List.idxOf_lt_length_of_mem h
    rw [secret, keys_packed _ _ _ (by simp; omega), Nat.add_comm, List.cons_append, List.getD_cons_succ,
      List.getD_append _ _ _ _ (by simpa using this), List.getD_eq_getElem?_getD, map_at _ h]; rfl
  have s₂ (C) (h : C ∈ held i) : (keys (d.secret i)).getD (1 + (ρ.T - 1) + (held i).idxOf C) 0 = d.seedOf C := by
    have := List.idxOf_lt_length_of_mem h
    rw [secret, keys_packed _ _ _ (by simp [o]; omega), List.getD_append_right _ _ _ _ (by simp [o]; omega),
      show 1 + (ρ.T - 1) + (held i).idxOf C - (d.root i :: (others i).map (d.key i)).length = (held i).idxOf C by simp [o]; omega,
      List.map_map, List.getD_eq_getElem?_getD, map_at _ h]; rfl
  have s₃ (C) (h : C ∈ held i) : (d.secret i).getD (32 * secretLength i + (held i).idxOf C) 0 = (d.N C).1.1.castLE (by decide) := by
    have := tail_packed (d.root i :: (others i).map (d.key i)) ((held i).map fun C => (d.seedOf C, (d.N C).1.1)) ((held i).idxOf C)
    rw [map_at _ h] at this
    refine Eq.trans (congrArg ((d.secret i).getD · 0) ?_) this
    simp [secretLength, o]; omega
  have e (C) (h : C ∈ held i) : (((held i).map fun C => (d.N C).2)[(held i).idxOf C]?).getD 0 = (d.N C).2 := by rw [map_at _ h]; rfl
  simp only [load, eval_optionBind, eval_H, eval_expand, Option.bind_some, eval_test, eval_keyId, if_true, eval_all, eval_optionPure, bind_test,
    eval_optionMapM]
  rw [mapM_of (fun C => (d.N C).2) fun C hC => by rw [s₂ C hC, s₃ C hC]; exact piece_at (d.drawn c C)]
  refine ⟨_, step ⟨congrArg (fun x => idOf d.g (d.g (.h (.rootKey x))).1 d.toss.2 i i) s₀, fun n => (n trivial).elim⟩ (step (fun j hj => if_pos ?_) (step (fun C hC => congrArg _ (e C hC)) rfl)), e⟩
  have ne := mem_others.1 hj
  rw [if_pos ⟨trivial, ne⟩, s₁ j hj]
  rcases lt_or_gt_of_ne ne with l | l
  · rw [min_eq_right l.le, max_eq_left l.le]
    refine (map_at _ (mem_above.2 l)).trans ?_
    rw [key, if_pos l, idOf, idOf, pairNumber, pairNumber, min_comm, max_comm]; rfl
  · rw [min_eq_left l.le, max_eq_right l.le]
    refine (map_at _ (mem_above.2 l)).trans ?_
    rw [key, if_neg l.not_gt]; rfl
theorem four_eq (c : Clean d.g) {s} (a : d.Signed "certify" d.certified s) :
    eval d.g ((d.a₄ i).step d.p (d.seed i) i (.four d.e₄)).run = some (.certification d.vw₄ d.pub (d.box i, s i), none) := by
  let pads (j : Party (setting S W)) : List Wide := if dealtBy j = [] then [] else List.ofFn (d.cover j).2
  have img (C : PieceSet (setting S W)) : (do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (d.e₃ j).images).2[k]?) (← (← ((parties (setting S W)).map pads)[j.val]?)[k]?))) = some (d.im C) := by
    obtain ⟨j, hj⟩ := lead_some i C
    have m := lead_led.2 hj
    have l := List.idxOf_lt_length_of_mem m
    have q : ((parties (setting S W)).map pads)[j.val]? = some (pads j) := by rw [List.getElem?_map]; simp [parties]
    simp only [hj, Option.bind_eq_bind, Option.bind_some, q]
    simp [e₃, List.ne_nil_of_mem m, pads, l]
  simp only [a₄, Run.step, eval_optionBind, eval_H, eval_test, eval_view, Option.bind_some, eval_optionPure, bind_test, eval_optionMapM, if_true,
    eval_discard]
  refine step ⟨trivial, fun j => by rw [e₄]; split <;> simp [*]⟩ ?_
  rw [mapM_of pads fun j _ => by
    rw [e₄]; unfold pads; split
    · rfl
    · next h =>
      simp only [Option.elim_some, eval_optionBind, eval_H, Option.bind_some, eval_test, e₃, if_neg h, Option.map_some, eval_optionPure, bind_test]
      exact step rfl rfl]
  have himg := funext fun C => congrArg (Option.getD · 0) (img C)
  beta_reduce at himg
  rw [Option.bind_some, himg]
  simp only [img, Option.isSome_some, implies_true, if_true, Option.getD_some]
  rw [mapM_of (d.key i) fun j hj => by exact congrArg some ((d.kept_eq i j).resolve_right (mem_others.1 hj)), Option.bind_some,
    mapM_of (fun C => (d.seedOf C, (d.N C).1.1)) fun C hC => ?_, Option.bind_some]
  · obtain ⟨h, e, -⟩ := d.load_eq i c
    refine (congrArg (Option.bind · _) (d.unbox_eq i)).trans ((congrArg (fun x => Option.bind (Option.map _ x) _) e).trans (step ?_ ?_))
    · refine xor_ne (List.ne_nil_of_length_pos ?_) (c.box _ _) (List.ne_nil_of_length_pos ?_)
      · exact (d.secret_length i).symm ▸ (by simp only [secretSize, secretLength]; omega)
      · have : 0 < ρ.T := i.pos
        rw [B.bytes, List.length_ofFn]; exact Nat.mul_pos (by decide) (Nat.add_pos_left this _)
    · exact (congrArg (Option.bind · _) ((eval_hostSign ..).trans (a i).1)).trans rfl
  have := d.drawn c C
  have e := lead_held (mem_held.1 hC)
  simp only [seedOf, e, Option.elim_some] at this ⊢
  simp only [if_true, eval_optionBind, eval_H, Option.bind_some]
  exact (congrArg (Option.bind · _) this).trans rfl
theorem recover_eq (c : Clean d.g) {s} (a : d.Signed "certify" d.certified s) : ∃ y,
    eval d.g (recover d.p (d.seed i) i ⟨d.vw₄, d.pub, fun j => (d.box j, s j)⟩).run = some y ∧ ∀ C ∈ held i, y.2.E C = (d.N C).2 := by
  obtain ⟨h, e, f⟩ := d.load_eq i c
  simp only [recover, check, eval_optionBind, eval_H, eval_test, eval_all, eval_expand, eval_optionPure, Option.bind_some, bind_test]
  rw [if_pos fun j => ⟨(d.shaped j).2.1, by simpa [box, xorBytes, B.bytes, ← d.secret_length j] using d.secret_fits j⟩,
    if_pos fun j _ => by exact if_pos (a j).2]
  exact ⟨(_, h), (congrArg (Option.bind · _) (d.unbox_eq i)).trans (congrArg (Option.bind · _) e), f⟩
end Rite
end RimeCapped.Keygen.Finish
