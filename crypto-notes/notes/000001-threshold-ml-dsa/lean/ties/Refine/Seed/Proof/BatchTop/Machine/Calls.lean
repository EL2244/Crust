import Refine.Seed.Proof.BatchTop.Machine.Defs

/-! # The code's outside calls give the game's digests and draws -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Plan Env Member Body Ctx Step Inbox Got Post Part Point Dealing Slot Host Scene Act active nameOf
  runOf frameOf countedOf seedOf context view under catchUp recorded seedsIn joinsIn trueDeal trueShare trueSlices trueRead
  keyPair capsule streamTo sharing parts dealing checked nodes valuesOf maskedOf extract slices note late)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (Wide rising parties present following packF unpackF setOfPoints words octets numbers sourceOf)
open _root_.Refine.Seed.SessionTop (Block ofBlock toBlock Posts fit vec ringOf ran Ct Vk Msg ctBytes tabled decoded)
open _root_.Refine.Seed.SessionTop.Proof.Machine (Bytes)
open _root_.Refine.Seed.Batch.Proof (Inv Core Many Joined Noted Under)
attribute [local irreducible] rising ofBlock toBlock List.ofFn vec keysWidth ranks squaresList

variable {st : setup.Setup} {G : Given st} {T : Posts} {Nm : Names st} {y : Y G}

/-! ## The game's plan -/

theorem q_committee : (host y).plan.committee = committee st := rfl
theorem q_T : (host y).plan.T = st.t.val := rfl
theorem q_timely : (host y).plan.timely = st.plan.timely := rfl
theorem q_name (b X) : (host y).plan.name b X = (b, X) := rfl
theorem q_run (n J) : (host y).plan.run n J = y.2.2.1 (.run (n, J)) := rfl
theorem q_part (p) : (host y).plan.part p = y.2.2.1 (.part p) := rfl
theorem q_id (r i d) : (host y).plan.id r i d = y.2.2.1 (.id (r, i, d)) := rfl
theorem q_counted (r x) : (host y).plan.counted r x = y.2.2.1 (.counted (r, x)) := rfl
theorem q_slice (z) : (host y).plan.slice z = y.2.2.1 (.slice z) := rfl
theorem q_go (c u) : (host y).plan.go c u = y.2.2.1 (.go (c, u)) := rfl
theorem q_junky (d) : (host y).plan.junky d = (d = y.2.2.1 (.slice none)) := rfl
theorem q_blank : (host y).plan.blank = (0 : Key) := rfl
theorem q_check : (host y).plan.check = check st := rfl
theorem q_streamed (M d i) : (host y).plan.streamed M d i = (following d M i).toFinset := rfl
theorem q_place (M v) : (host y).plan.place M v = placeOf st false M v.val := rfl
theorem q_mask : (host y).plan.mask = mask st := rfl
theorem q_square : (host y).plan.square = square st := rfl
theorem q_digit : (host y).plan.digit = digit st := rfl
theorem q_decDigits : (host y).plan.decDigits = decDigits st := rfl
theorem q_decCol : (host y).plan.decCol = decCol st := rfl
theorem q_active (m : Member F (τ G)) : active (host y).plan m = committee st \ m.out :=
  Finset.ext fun _ => by simp [active, q_committee]
theorem q_nameOf (m : Member F (τ G)) : nameOf (host y).plan m = (m.batch, m.out) := rfl
theorem e_me (j) : ((host y).env j).me = j := rfl
theorem e_seed (j n) : ((host y).env j).seed n = y.1.1 n j := rfl

/-! ## Lists, blocks and points -/

section Tools
open _root_.Refine.Seed.SessionTop.Proof.Machine (fit_length fit_self ofBlock_length ofBlock_toBlock nats_bytes nats_block from_val)
open _root_.Refine.Seed.Session.Proof _root_.Refine.Seed.Batch.Proof

theorem fit_getD {n c : ℕ} (l : List F) (h : c < n) : (fit n l).getD c 0 = l.getD c 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [fit_length]; exact h)]
  simp only [fit, List.getElem_map, List.getElem_range]
theorem ofFn_getD {n : ℕ} (g : Fin n → F) (c : Fin n) : (List.ofFn g).getD c.val 0 = g c := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
theorem toBlock_append {n : ℕ} (x : Block n) (l : List ℕ) : toBlock n (ofBlock x ++ l) = x := by
  refine .trans ?_ (_root_.Refine.Seed.SessionTop.Proof.Machine.toBlock_ofBlock x)
  unfold toBlock
  funext i
  rw [List.getD_append _ _ _ _ (by rw [ofBlock_length]; exact i.isLt)]
theorem ctBytes_some (x : Block 1568) : ctBytes (some x) = ofBlock x := rfl
theorem pointList_cut (a : ℕ) (κ : Bool) (p : Point F (τ G)) :
    pointList (len st κ a) (cutPoint a κ p) = pointList (st := st) (len st κ a) p := by
  unfold pointList
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_take, List.length_ofFn] at h1
  simp only [List.getElem_take, List.getElem_ofFn, cutPoint, cut]
  rw [if_pos (by omega)]
theorem pointOf_cut (a : ℕ) (κ : Bool) (p : Point F (τ G)) :
    pointOf st (len st κ a) (pointList (len st κ a) p) = cutPoint a κ p := by
  rw [← pointList_cut]
  exact pointOf_pointList (Nat.le_succ_of_le (len_le κ a)) _ fun c hc => if_neg (not_lt.2 hc)
theorem unpack_none {b : List ℕ} {n : ℕ} (h : b.length ≠ packedLen n) : unpackF b n = none := by
  rw [unpackF, unpack12, if_neg fun c => h c.1]; rfl
theorem unpack_length {b : List ℕ} {n : ℕ} {l : List F} (h : unpackF b n = some l) : b.length = packedLen n := by
  by_contra c
  rw [unpack_none c] at h
  cases h
theorem parsed_none {a : ℕ} {b : List ℕ} (h : b.length ∉ [1568, 1568 + packedLen (len st false a + 36),
    1568 + packedLen (len st false a + 36) + packedLen (len st true a + 36)]) : parsed G a b = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold parsed
  dsimp only
  rw [if_neg h.1, if_neg h.2.1, if_neg fun c => h.2.2 c.1]
/-- The bytes of a dealt part have one of three lengths, and they read as the part without the places not sent. -/
theorem parsed_down {a : ℕ} {p : Part F (τ G)} (h1 : p.1.isSome) (h2 : p.2 false = none → p.2 true = none) :
    (partBytes a (some (partDown a p))).length ∈ [1568, 1568 + packedLen (len st false a + 36),
      1568 + packedLen (len st false a + 36) + packedLen (len st true a + 36)] ∧
    parsed G a (partBytes a (some (partDown a p))) = some (cutPart a p) := by
  obtain ⟨c, r⟩ := p
  obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 h1
  have lx := ofBlock_length x
  have pl : ∀ κ (u : Point F (τ G)), (packF (pointList (len st κ a) (cutPoint a κ u))).length = packedLen (len st κ a + 36) :=
    fun κ u => by rw [packF_length, pointList_length (Nat.le_succ_of_le (len_le κ a))]
  have back : ∀ κ (u : Point F (τ G)), (unpackF (packF (pointList (len st κ a) (cutPoint a κ u))) (len st κ a + 36)).map
      (pointOf st (len st κ a)) = some (cutPoint a κ u) := fun κ u => by
    rw [unpackF_packF' (pointList_length (Nat.le_succ_of_le (len_le κ a)) _), Option.map_some, pointList_cut, pointOf_cut]
  have pos : ∀ κ, 0 < packedLen (len st κ a + 36) := fun κ => by unfold packedLen; omega
  have eb : partBytes a (some (partDown a (some x, r))) = ofBlock x ++
      ((((r false).map (cutPoint a false)).map fun u => packF (pointList (len st false a) u)).getD [] ++
        (((r true).map (cutPoint a true)).map fun u => packF (pointList (len st true a) u)).getD []) := by
    rw [partDown, partBytes, ctBytes_some, if_pos lx]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [eb]
  dsimp only at h2
  unfold parsed cutPart
  dsimp only
  rw [toBlock_append]
  rcases e0 : r false with _ | u0
  · rw [h2 e0]
    simp only [Option.map_none, Option.getD_none, List.append_nil, lx, if_true, List.mem_cons, true_or, true_and]
    refine congrArg (fun k => some (some x, k)) (funext fun κ => ?_)
    cases κ
    · rw [e0]; rfl
    · rw [h2 e0]; rfl
  have p0 := pos false
  rcases e1 : r true with _ | u1
  · simp only [Option.map_none, Option.getD_none, List.append_nil, Option.map_some, Option.getD_some]
    have hl : (ofBlock x ++ packF (pointList (len st false a) (cutPoint a false u0))).length =
        1568 + packedLen (len st false a + 36) := by rw [List.length_append, lx, pl]
    refine ⟨by simp [hl], ?_⟩
    rw [if_neg (by omega), if_pos hl]
    simp only [Bool.false_eq_true, if_false, Nat.add_zero]
    rw [List.drop_left' lx, List.take_of_length_le (pl false u0).le, back, Option.map_some]
    refine congrArg (fun k => some (some x, k)) (funext fun κ => ?_)
    cases κ
    · rw [e0]; rfl
    · rw [e1]; rfl
  have p1 := pos true
  simp only [Option.map_some, Option.getD_some]
  generalize h0 : packF (pointList (len st false a) (cutPoint a false u0)) = b0
  generalize h1' : packF (pointList (len st true a) (cutPoint a true u1)) = b1
  have l0 : b0.length = packedLen (len st false a + 36) := h0 ▸ pl false u0
  have l1 : b1.length = packedLen (len st true a + 36) := h1' ▸ pl true u1
  have hl : (ofBlock x ++ (b0 ++ b1)).length =
      1568 + packedLen (len st false a + 36) + packedLen (len st true a + 36) := by
    rw [List.length_append, List.length_append, lx, l0, l1, Nat.add_assoc]
  have rest : ∀ κ : Bool, (unpackF (((ofBlock x ++ (b0 ++ b1)).drop
      (1568 + if κ then packedLen (len st false a + 36) else 0)).take (packedLen (len st κ a + 36))) (len st κ a + 36)).map
        (pointOf st (len st κ a)) = (r κ).map fun u => (cut a κ u.1, u.2) := fun κ => by
    rw [← List.drop_drop, List.drop_left' lx]
    cases κ
    · simp only [Bool.false_eq_true, if_false, List.drop_zero]
      rw [List.take_left' l0, ← h0, back, e0]; rfl
    · simp only [if_true]
      rw [List.drop_left' l0, List.take_of_length_le l1.le, ← h1', back, e1]; rfl
  refine ⟨by simp [hl], ?_⟩
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hl, fun κ => by
    rw [rest κ]; cases κ
    · rw [e0]; rfl
    · rw [e1]; rfl⟩]
  exact congrArg (fun k => some (some x, k)) (funext rest)

/-- The check reads its matrix at the places in use alone. -/
theorem check_congr {A : Finset F} {κ : Bool} {g g' : Fin (keys st * 8268 + 36) → F}
    (h : ∀ c : Fin (keys st * 8268 + 36), c.val < len st κ #A + 35 → g c = g' c) (x : Batch.Places st → F) :
    check st A κ g x = check st A κ g' x := by
  funext row
  simp only [check, hankel, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply]
  refine Finset.sum_congr rfl fun col _ => ?_
  by_cases hc : col.val < len st κ #A
  · congr 1
    split
    · exact h _ (by have := row.isLt; show row.val + col.val < _; omega)
    · rfl
  · rw [if_neg hc, LinearMap.zero_apply, mul_zero, mul_zero]

variable (ok : Ok G)
include ok
theorem fits {n : ℕ} (h : n ≤ 2 ^ 20) : n ≤ Usize.max := h.trans ((by norm_num : 2 ^ 20 ≤ 2 ^ 63).trans ok.1)
theorem kemKey_bytes (s : Wide) : Bytes (G.base.S.kemKey s) := by
  have h := (ok.2.2.2.2.2.2.1 _ (like_testing (T := fun _ => 0))).1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Rust.arr 64#usize fun i => s ⟨i.val, by have := i.isLt; simp at this; omega⟩)
  have e : Session.wide (Rust.arr 64#usize fun i => s ⟨i.val, by have := i.isLt; simp at this; omega⟩) = s :=
    funext fun i => Refine.Seed.Proof.Games.byte_arr 64#usize _ ⟨i.val, by simp⟩
  obtain ⟨k, -, hk⟩ := WP.spec_imp_exists h
  rw [e] at hk
  exact (show _ = G.base.S.kemKey s from hk) ▸ nats_bytes _
theorem encaps_bytes (ek : Block 1568) (c : Key) (v : G.base.S.kemValid (ofBlock ek)) :
    Bytes (G.base.S.encaps (ofBlock ek) c).1 := by
  have hl : (Rust.unbytes (List.ofFn ek)).length ≤ Usize.max := by
    rw [Rust.unbytes_length, List.length_ofFn]; exact fits ok (by norm_num)
  have e : Rust.nats (Slice.from _ hl).val = ofBlock ek := by rw [from_val, nats_block]
  have h := (ok.2.2.2.2.2.2.1 _ (like_testing (T := fun _ => 0))).1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Slice.from _ hl) (keyArr c) (e ▸ v)
  obtain ⟨r, -, hr⟩ := WP.spec_imp_exists h
  rw [e, Refine.Seed.Proof.Games.key_keyArr] at hr
  obtain ⟨a, -, ha⟩ := Option.map_eq_some_iff.1 hr
  exact (show _ = (G.base.S.encaps (ofBlock ek) c).1 from congrArg Prod.fst ha) ▸ nats_bytes _
theorem kemKey_block (s : Wide) : ofBlock (toBlock 1568 (G.base.S.kemKey s)) = G.base.S.kemKey s :=
  ofBlock_toBlock (kemKey_bytes ok s) (ok.2.2.2.2.1.1 s).1
theorem lengths {A : Finset F} (hA : Many st A) : packedLen (width st) ∉ [1568, 1568 + packedLen (len st false #A + 36),
    1568 + packedLen (len st false #A + 36) + packedLen (len st true #A + 36)] :=
  ok.2.2.2.1 _ (hA.sizes ok.2.1).1 (hA.sizes ok.2.1).2.1
end Tools

open _root_.Refine.Seed.SessionTop.Proof.Machine (fit_length fit_self ofBlock_length ofBlock_toBlock ofBlock_inj decoded_eq)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
open _root_.Refine.Seed.Batch.Proof

variable {K : List (Part F (τ G))} {μ : Member F (τ G)} {J : F → Option (Block 1568)} {ρ : Dig} {jk : F → Option Dig}
  {sk : Key} {j : F} {H : Calls} (e : H = callsOf T Nm K μ y J ρ jk sk j) {a w : ℕ}
include e

/-! ## What the calls share with the base -/

theorem like_calls : Like G.base H := by
  subst e
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨fun _ _ _ _ _ => fit_length .., fun _ _ _ _ _ => fit_length ..,
    fun _ _ _ _ _ => fit_length .., fun _ _ _ _ => fit_length ..⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem part_in (b : List ℕ) : H.S.part b = y.2.2.1
    (if b = [] ∨ μ.last = some .join ∨ μ.last = some .deal then .part (partUp K (#(committee st \ μ.out)) b)
    else if μ.last = some .reveal then (unpackF b (width st)).elim (.part (partUp K (#(committee st \ μ.out)) b))
      fun l => .slice (some (columns st l))
    else (unpackF b (if μ.went then keysWidth (st := st) (μ.squares.getD 0) else width st)).elim
      (.part (some (failing G))) fun l => .slice (some (columns st l))) := by subst e; rfl
theorem part_nil : H.S.part [] = y.2.2.1 (.part none) := by
  rw [part_in e, if_pos (.inl rfl), partUp, if_pos rfl]
theorem toCalls_is : H.S.toCalls = (reading y.2.2.1 T K μ).S.toCalls := by subst e; rfl
theorem valid_is : H.S.kemValid = G.base.S.kemValid := by subst e; rfl
theorem lin_is : (plan H st (ground G) a w).lin = (host y).plan.lin := by subst e; rfl
theorem const_is : (plan H st (ground G) a w).const = (host y).plan.const := by subst e; rfl
theorem root_is : (plan H st (ground G) a w).root = (host y).plan.root := by subst e; rfl
theorem read_is (c x) : (plan H st (ground G) a w).read c x = ρ := by subst e; rfl
theorem signer_is : signer H st (proc G j) = (G.base.S.phasePair sk).map (·.1) := by subst e; rfl
theorem tails_is (ok : Ok G) : (env H st (proc G j)).tails = ((host y).env j).tails := by
  have k := ok.2.2.1
  have b : ((host y).env j).tails = if j ∈ G.holds then some (G.tail j) else none := by
    by_cases c : j ∈ G.holds
    · exact (if_pos c).trans (if_pos c).symm
    · exact (if_neg c).trans (if_neg c).symm
  rw [b]
  unfold env proc
  dsimp only
  by_cases c : j ∈ G.holds
  · simp only [if_pos c]
    rw [if_neg fun c => by have := congrArg List.length c; simp at this; omega]
    exact congrArg some (funext (ofFn_getD _))
  · simp only [if_neg c, if_true]
theorem me_is : (env H st (proc G j)).me = j := ZMod.natCast_zmod_val j
theorem seed_is (n) : (env H st (proc G j)).seed n = y.1.1 (μ.batch, μ.out) j := by
  subst e
  show y.1.1 (μ.batch, μ.out) ((j.val : ℕ) : F) = _
  rw [ZMod.natCast_zmod_val]
theorem hedge_is (s n k) : H.S.drawKey s (proc G j).me n 9 k = G.hedge j μ.batch.val k := by subst e; rfl
/-- With distinct marks and a ring of expanded keys, the calls are ready. -/
theorem ready_of (ok : Ok G) (hm : (marks y.2.2.1).Nodup) (hA : μ.last ≠ none → Many st (committee st \ μ.out))
    {R : setup.Keyring} (hR : Log.KeysOk R) : Ready H { st with keys := R } := by
  have wp := width_pos ok.2.2.1
  simp only [marks, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
  have one : ∀ n, unpackF [0] n = none := fun n => unpack_none (by unfold packedLen; simp; omega)
  have zero : H.S.part [0] = y.2.2.1 (.part (some (failing G))) := by
    have u : partUp K (#(committee st \ μ.out)) [0] = some (failing G) := by
      rw [partUp, if_neg (by simp), parsed_none (by simp; omega)]; rfl
    rw [part_in e]
    simp only [u, one, Option.elim_none, ite_self]
  have lz : (packF (List.replicate (width st) 0)).length = packedLen (width st) := by rw [packF_length, List.length_replicate]
  have uz : unpackF (packF (List.replicate (width st) 0)) (width st) = some (List.replicate (width st) 0) :=
    unpackF_packF' List.length_replicate
  have cz : columns st (List.replicate (width st) 0) = 0 := funext fun c => by simp [columns]
  have nz : packF (List.replicate (width st) 0) ≠ [] := fun c => by
    rw [c] at lz; unfold packedLen at lz; simp at lz; omega
  have zeros : H.S.part (packF (List.replicate (width st) 0)) = y.2.2.1 (.part (some (failing G))) ∨
      H.S.part (packF (List.replicate (width st) 0)) = y.2.2.1 (.slice (some 0)) := by
    rw [part_in e]
    split
    · rename_i c
      have l : μ.last ≠ none := fun n => by simp [n, nz] at c
      rw [partUp, if_neg nz, parsed_none (lz ▸ lengths ok (hA l))]
      exact .inl rfl
    split
    · rw [uz, Option.elim_some, cz]; exact .inr rfl
    generalize (if μ.went then keysWidth (st := st) (μ.squares.getD 0) else width st) = v
    rcases u : unpackF (packF (List.replicate (width st) 0)) v with _ | l
    · exact .inl rfl
    · have : v = width st := by have := unpack_length u; rw [lz] at this; unfold packedLen at this; omega
      rw [this, uz] at u
      rw [← Option.some.inj u, Option.elim_some, cz]; exact .inr rfl
  refine ⟨ok.1, ok.2.1, hR, by subst e; exact ok.2.2.2.2.1, by subst e; exact ok.2.2.2.2.2.1, ?_, ?_⟩
  · rw [part_nil e, zero]; exact hm.1.1
  · show H.S.part [] ≠ H.S.part (packF (List.replicate (width st) 0))
    rw [part_nil e]
    rcases zeros with z | z <;> rw [z]
    exacts [hm.1.1, hm.1.2.2]

/-! ## Digests -/

theorem name_is (ok : Ok G) (b : Fin (st.f.val + 2)) {X : Finset F} (hX : X ⊆ committee st) :
    (plan H st (ground G) a w).name b X = Nm (b, X) := by
  subst e
  obtain ⟨h1, h2⟩ := epsilon_spec (p := fun Z : Finset F => Z ⊆ committee st ∧ setOfPoints Z = setOfPoints X) ⟨X, hX, rfl⟩
  show Nm (.ofNat _ (b.val + 1 - 1), epsilon fun Z => Z ⊆ committee st ∧ setOfPoints Z = setOfPoints X) = _
  rw [(_root_.Refine.Seed.Batch.Proof.one_to_one st ok.2.1).1 _ _ h1 hX h2, Nat.add_sub_cancel, Fin.ofNat_val_eq_self]
theorem run_is (ok : Ok G) (n : Dig) {L : F → Option (Block 1568)} (hL : ∀ l ∉ parties st, L l = none) :
    ((plan H st (ground G) a w).run n (joinsDown L)).1 = y.2.2.1 (.run ((μ.batch, μ.out), L)) := by
  subst e
  refine congrArg (fun L => y.2.2.1 (.run ((μ.batch, μ.out), L))) (decoded_eq (x := L) hL (fun _ _ _ => trivial) ?_)
  intro L' e _ l hl
  have len : ∀ L : F → Option (Block 1568), ∀ l, ∀ k ∈ joinsDown L l, k.length = 1568 := fun L l k hk => by
    obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact ofBlock_length _
  exact Option.map_injective (fun _ _ => ofBlock_inj) ((_root_.Refine.Seed.Batch.Proof.one_to_one st ok.2.1).2.1 _ _ (len L') (len L) e l hl)
theorem id_is (ok : Ok G) (hA : Many st (committee st \ μ.out)) {i : F} (hi : i ∈ committee st \ μ.out) (r : Dig)
    {d : Dealing F (τ G)} (hd : Canon y.2.2.1 (committee st \ μ.out) i d) :
    (plan H st (ground G) a w).id (r, committee st \ μ.out) i d = y.2.2.1 (.id (r, i, d)) := by
  subst e
  generalize hb : packF (responses (st := st) (committee st \ μ.out) i d).flatten = b
  have l : ((parties st).map d.1).length = st.n.val := by rw [List.length_map, parties_length]
  have e0 : (parties st).flatMap (fun j => Log.bytesOf (d.1 j)) = ((parties st).map d.1).flatMap Log.bytesOf := by
    rw [List.flatMap_map]
  have e1 := Log.Proof.digestsIn_flat 18 st.n.val ((parties st).map d.1) b
  have e2 := Log.Proof.flat_length ((parties st).map d.1)
  rw [l] at e1 e2
  show ((postIn y.2.2.1 μ r i.val ([18, st.n.val] ++ (parties st).flatMap (fun j => Log.bytesOf (d.1 j)) ++
    packF (responses (st := st) (committee st \ μ.out) i d).flatten)).map y.2.2.1).getD _ = _
  rw [hb, e0]
  generalize ((parties st).map d.1).flatMap Log.bytesOf = u at e1 e2
  have e3 : ([18, st.n.val] ++ u ++ b).drop (2 + 48 * st.n.val) = b := List.drop_left' (by simp [e2]; omega)
  have e4 : ([18, st.n.val] ++ u ++ b).getD 1 0 = st.n.val := rfl
  have e5 : 2 + 48 * st.n.val ≤ ([18, st.n.val] ++ u ++ b).length := by simp [e2]; omega
  have e6 := read_deal (H := { G.base with S := { G.base.S with part := fun _ => y.2.2.1 (.part none) } }) (π := proc G 0)
    (m := bare μ) (i := i) ok.2.1 d hd.1 hd.2 ⟨0, (parties st).map d.1, b, [], none, false⟩ rfl hb.symm
  unfold postIn
  simp only [e4, e1, e3, ZMod.natCast_zmod_val]
  rw [if_pos ⟨e5, rfl⟩, e6]
  rfl
theorem counted_is (ok : Ok G) (r : Dig × Finset F) {x : F → Option Dig} (hx : ∀ l ∉ parties st, x l = none) :
    (plan H st (ground G) a w).counted r x = y.2.2.1 (.counted (r.1, fun i => (x i).map fun d =>
      if jk i = some d then (host y).plan.junk r.1 i (short d) else d)) := by
  subst e
  have d := decoded_eq (st := st) (enc := fun x : F → Option Dig => (present (parties st) x).flatMap
    fun z => z.1.val :: Log.bytesOf z.2) (fine := fun _ => True) hx (fun _ _ _ => trivial)
    fun x' e _ => (encodings st ok.2.1).2.2.1 _ _ e
  exact congrArg (fun x : F → Option Dig => y.2.2.1 (.counted (r.1, fun i => (x i).map fun d =>
    if jk i = some d then (host y).plan.junk r.1 i (short d) else d))) d
theorem go_is (ok : Ok G) (c : Dig) {u : Slot (types st) → F} (hu : ∀ s, square st s = none → u s = 0) :
    (plan H st (ground G) a w).go c u = y.2.2.1 (.go (c, u)) := by
  subst e
  have l : (squaresList u).length = keys st * 8224 := by unfold squaresList listAt; simp
  refine congrArg (fun u => y.2.2.1 (.go (c, u))) (funext fun s => ?_)
  show (if (square st s).isSome then ((unpackF (packF (squaresList u)) (keys st * 8224)).getD []).getD
    (s.1.val * width st + s.2.val) 0 else 0) = u s
  rcases hv : square st s with _ | v
  · exact (hu s hv).symm
  obtain ⟨v1, v2⟩ := square_some hv
  have d : v.val / width st = s.1.val := by
    rw [v1, Nat.add_comm, Nat.add_mul_div_right _ _ s.2.pos, Nat.div_eq_of_lt s.2.isLt, Nat.zero_add]
  have m : v.val % width st = s.2.val := by rw [v1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.2.isLt]
  rw [if_pos Option.isSome_some, unpackF_packF' l, Option.getD_some, ← v1, List.getD_eq_getElem?_getD]
  unfold squaresList listAt
  rw [List.getElem?_map, List.getElem?_range v2, Option.map_some, dif_pos ⟨d ▸ s.1.isLt, m ▸ s.2.isLt⟩]
  exact congrArg u (Prod.ext (Fin.ext d) (Fin.ext m))
/-- In the rounds that make and read dealings, bytes hold a part. -/
theorem part_early (hl : μ.last = some .join ∨ μ.last = some .deal) (b : List ℕ) :
    H.S.part b = y.2.2.1 (.part (partUp K (#(committee st \ μ.out)) b)) := by
  rw [part_in e, if_pos (.inr hl)]
/-- The bytes of a dealt part stand for it, if it is the first known part that they fit. -/
theorem part_made (ok : Ok G) (hA : Many st (committee st \ μ.out))
    (hl : μ.last = some .join ∨ μ.last = some .deal ∨ μ.last = some .reveal) {p : Part F (τ G)} (h1 : p.1.isSome)
    (h2 : p.2 false = none → p.2 true = none)
    (h3 : K.find? (cutPart (#(committee st \ μ.out)) · = cutPart (#(committee st \ μ.out)) p) = some p) :
    H.S.part (partBytes (#(committee st \ μ.out)) (some (partDown (#(committee st \ μ.out)) p))) =
      y.2.2.1 (.part (some p)) := by
  obtain ⟨l, g⟩ := parsed_down (a := #(committee st \ μ.out)) h1 h2
  generalize partBytes (#(committee st \ μ.out)) (some (partDown (#(committee st \ μ.out)) p)) = b at l g
  have nb : b ≠ [] := fun c => by rw [c] at l; simp at l
  have u : partUp K (#(committee st \ μ.out)) b = some p := by
    rw [partUp, if_neg nb, g, Option.map_some, h3]; rfl
  rw [part_in e, u]
  split
  · rfl
  rename_i c
  have k : b.length ≠ packedLen (width st) := fun k => lengths ok hA (by rw [← k]; exact l)
  rw [if_pos (((hl.resolve_left fun k => c (.inr (.inl k))).resolve_left fun k => c (.inr (.inr k)))), unpack_none k]
  rfl
/-- After them, bytes hold a slice if they unpack. -/
theorem part_late (hl : μ.last ≠ some .join ∧ μ.last ≠ some .deal ∧ μ.last ≠ some .reveal) (b : List ℕ) :
    H.S.part b = y.2.2.1 (if b = [] then .part none else
      (unpackF b (if μ.went then keysWidth (st := st) (μ.squares.getD 0) else width st)).elim (.part (some (failing G)))
        fun l => .slice (some (columns st l))) := by
  rw [part_in e]
  by_cases c : b = []
  · rw [if_pos (.inl c), if_pos c, partUp, if_pos c]
  · rw [if_neg (by simp [c, hl.1, hl.2.1]), if_neg hl.2.2, if_neg c]
theorem slice_is (ok : Ok G) (hl : μ.last ≠ some .join ∧ μ.last ≠ some .deal)
    (hw : w = if μ.went then keysWidth (st := st) (μ.squares.getD 0) else width st) (h0 : 0 < w)
    (hr : μ.last = some .reveal → μ.went = false) {z : Columns st → F} (hz : ∀ c, w ≤ c.val → z c = 0) :
    H.S.part (sliceBytes w (some z)) = y.2.2.1 (.slice (some z)) := by
  have hle : w ≤ width st := by rw [hw]; split; exacts [keysWidth_le _, le_rfl]
  have u := unpack_sliceBytes hle z
  have nb : sliceBytes w (some z) ≠ [] := fun c => by
    have := unpack_length u; rw [c] at this; unfold packedLen at this; simp at this; omega
  rw [part_in e, if_neg (by simp [nb, hl.1, hl.2])]
  split
  · rename_i c
    have : w = width st := by rw [hw, hr c]; rfl
    rw [← this, u, Option.elim_some, columns_take z hz]
  · rw [← hw, u, Option.elim_some, columns_take z hz]

/-! ## Tables, for the batch of μ with the joins J -/

theorem key_is (ok : Ok G) (n : Dig) (i : F) (s : Key) : (keyPair (plan H st (ground G) a w) (tables H st) n i s).1 =
    ofBlock (keyPair (host y).plan ((host y).tables (μ.batch, μ.out) J) (μ.batch, μ.out) i s).1 := by
  subst e
  show G.base.S.kemKey (y.1.2.1 ((μ.batch, μ.out), ((i.val : ℕ) : F), s)) =
    ofBlock (toBlock 1568 (G.base.S.kemKey (y.1.2.1 ((μ.batch, μ.out), i, s))))
  rw [ZMod.natCast_zmod_val, kemKey_block ok]
theorem decaps_is (n : Dig) (i : F) (s : Key) (x : Block 1568) :
    (plan H st (ground G) a w).kem.decaps (keyPair (plan H st (ground G) a w) (tables H st) n i s).2 (ofBlock x) =
      (host y).plan.kem.decaps (keyPair (host y).plan ((host y).tables (μ.batch, μ.out) J) (μ.batch, μ.out) i s).2
        (some x) := by
  subst e
  show G.base.S.decaps (G.base.S.kemExpanded (y.1.2.1 ((μ.batch, μ.out), ((i.val : ℕ) : F), s))) (ofBlock x) =
    G.base.S.decaps (G.base.S.kemExpanded (y.1.2.1 ((μ.batch, μ.out), i, s))) (ofBlock x)
  rw [ZMod.natCast_zmod_val]
theorem encaps_is (ok : Ok G) (r : Dig × Finset F) (r' : Dig) (i l : F) (s : Key) {ek : Block 1568}
    (hv : G.base.S.kemValid (ofBlock ek)) :
    let u := (host y).plan.kem.encaps ek (((host y).tables (μ.batch, μ.out) J).coins r' i s l)
    u.1.isSome ∧ (plan H st (ground G) a w).kem.encaps (ofBlock ek) ((tables H st).coins r i s l) = (ctBytes u.1, u.2) := by
  subst e
  have u : (host y).plan.kem.encaps ek (((host y).tables (μ.batch, μ.out) J).coins r' i s l) =
      (some (toBlock 1568 (G.base.S.encaps (ofBlock ek) (y.1.2.2 (((μ.batch, μ.out), J), i, s, l))).1),
        (G.base.S.encaps (ofBlock ek) (y.1.2.2 (((μ.batch, μ.out), J), i, s, l))).2) := if_pos hv
  dsimp only
  rw [u]
  refine ⟨rfl, ?_⟩
  show G.base.S.encaps (ofBlock ek) (y.1.2.2 (((μ.batch, μ.out), J), ((i.val : ℕ) : F), s, ((l.val : ℕ) : F))) = _
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ctBytes_some,
    ofBlock_toBlock (encaps_bytes ok ek _ hv) (ok.2.2.2.2.1.2.1 _ _ hv)]
theorem values_is (r r' : Dig) (i : F) (s : Key) :
    (tables H st).values (r, committee st \ μ.out) i s =
      cut (#(committee st \ μ.out)) false (((host y).tables (μ.batch, μ.out) J).values r' i s) ∧
    (tables H st).blind (r, committee st \ μ.out) i s = ((host y).tables (μ.batch, μ.out) J).blind r' i s := by
  subst e
  refine ⟨funext fun c => ?_, funext fun c => ?_⟩
  · show (if c.val < len st false #(committee st \ μ.out) then (fit (len st false #(committee st \ μ.out))
      (List.ofFn (y.2.1.1 ((μ.batch, μ.out), J) ((i.val : ℕ) : F) s))).getD c.val 0 else 0) =
      if c.val < len st false #(committee st \ μ.out) then y.2.1.1 ((μ.batch, μ.out), J) i s c else 0
    split
    · rw [fit_getD _ ‹_›, ofFn_getD, ZMod.natCast_zmod_val]
    · rfl
  · show (fit 36 (List.ofFn (n := 36) (y.2.1.2 ((μ.batch, μ.out), J) ((i.val : ℕ) : F) s))).getD c.val 0 =
      y.2.1.2 ((μ.batch, μ.out), J) i s c
    rw [fit_getD _ c.isLt, ofFn_getD, ZMod.natCast_zmod_val]
theorem stream_is (r : Dig) (κ : Bool) (i l : F) (k : Key) :
    (tables H st).stream (r, committee st \ μ.out) κ i l k =
      cutPoint (#(committee st \ μ.out)) κ (((host y).tables (μ.batch, μ.out) J).stream r κ i l k) := by
  subst e
  have k : decide (κ.toNat = 1) = κ := by cases κ <;> rfl
  show pointOf st (len st κ #(committee st \ μ.out)) (fit (len st κ #(committee st \ μ.out) + 36)
    (pointList (len st (decide (κ.toNat = 1)) #(committee st \ μ.out))
      (y.2.2.2.1 r (decide (κ.toNat = 1)) ((i.val : ℕ) : F) ((l.val : ℕ) : F) _))) = _
  rw [k, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, fit_self (pointList_length (Nat.le_succ_of_le (len_le ..)) _)]
  exact pointOf_cut (G := G) _ κ _
theorem weigh_is (ok : Ok G) (r : Dig) (κ : Bool) (i : F) (d : F → Dig) (x : Batch.Places st → F) :
    check st (committee st \ μ.out) κ ((tables H st).weigh (r, committee st \ μ.out) κ i d) x =
      check st (committee st \ μ.out) κ (((host y).tables (μ.batch, μ.out) J).weigh r κ i d) x := by
  subst e
  have k : decide (κ.toNat = 1) = κ := by cases κ <;> rfl
  have ds : (_root_.Seed.Phase.Real.cut (w := (frame G).toCore) fun l : F => ((parties st).map d).getD (l.val - 1) 0) =
      _root_.Seed.Phase.Real.cut (w := (frame G).toCore) d := funext fun l => by
    unfold _root_.Seed.Phase.Real.cut
    split
    · rename_i c
      exact congrArg some (parties_getD ok.2.1.2.1 d 0 ((mem_parties ok.2.1.2.1).1 (List.mem_toFinset.1 c)))
    · rfl
  have g : ∀ c : Fin (keys st * 8268 + 36), c.val < len st κ #(committee st \ μ.out) + 35 →
      (tables (callsOf T Nm K μ y J ρ jk sk j) st).weigh (r, committee st \ μ.out) κ i d c =
        ((host y).tables (μ.batch, μ.out) J).weigh r κ i d c := fun c hc => by
    show (fit (len st κ #(committee st \ μ.out) + 35) (List.ofFn (y.2.2.2.2 r (decide (κ.toNat = 1)) ((i.val : ℕ) : F)
      (_root_.Seed.Phase.Real.cut (w := (frame G).toCore) fun l : F => ((parties st).map d).getD (l.val - 1) 0)))).getD c.val 0 = _
    rw [fit_getD _ hc, ofFn_getD, k, ZMod.natCast_zmod_val, ds]
    rfl
  exact check_congr g x
omit e in
theorem check_cut (A : Finset F) (κ : Bool) (g) (x : Batch.Places st → F) :
    check st A κ g (cut (#A) κ x) = check st A κ g x := by
  refine congrArg (hankel 36 g) (funext fun c => ?_)
  rw [LinearMap.pi_apply, LinearMap.pi_apply]
  split
  · exact if_pos ‹_›
  · rfl

end Refine.Seed.BatchTop.Proof.Machine
